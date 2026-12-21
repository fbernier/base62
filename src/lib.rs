/*!
`base62` is a `no_std` crate that provides base62 encoding and decoding functionality.

With the `alloc` feature (enabled by default), it provides functions for converting
between `u128` values and base62 strings using both standard (0-9, A-Z, a-z) and
alternative (0-9, a-z, A-Z) alphabets.

Without default features, use [`Buffer`] to format integers as borrowed strings
or the core encoding and decoding functions that operate on byte slices.

For usage with the standard library's IO traits, enable the `std` feature.

[![Build status](https://github.com/fbernier/base62/workflows/ci/badge.svg)](https://github.com/fbernier/base62/actions)
[![Crates.io](https://img.shields.io/crates/v/base62.svg)](https://crates.io/crates/base62)
[![Docs](https://docs.rs/base62/badge.svg)](https://docs.rs/base62)
*/

#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(feature = "std")]
extern crate std;

use core::{fmt, num::NonZeroU128};

const BASE: u64 = 62;
const BASE_TO_2: u64 = BASE * BASE;
const BASE_TO_3: u64 = BASE_TO_2 * BASE;
const BASE_TO_4: u64 = BASE_TO_3 * BASE;
const BASE_TO_5: u64 = BASE_TO_4 * BASE;
const BASE_TO_6: u64 = BASE_TO_5 * BASE;
const BASE_TO_7: u64 = BASE_TO_6 * BASE;
const BASE_TO_8: u64 = BASE_TO_7 * BASE;
const BASE_TO_9: u64 = BASE_TO_8 * BASE;
const BASE_TO_10: u128 = (BASE_TO_9 * BASE) as u128;
const BASE_TO_11: u128 = BASE_TO_10 * BASE as u128;
const BASE_TO_12: u128 = BASE_TO_11 * BASE as u128;
const BASE_TO_13: u128 = BASE_TO_12 * BASE as u128;
const BASE_TO_14: u128 = BASE_TO_13 * BASE as u128;
const BASE_TO_15: u128 = BASE_TO_14 * BASE as u128;
const BASE_TO_16: u128 = BASE_TO_15 * BASE as u128;
const BASE_TO_17: u128 = BASE_TO_16 * BASE as u128;
const BASE_TO_18: u128 = BASE_TO_17 * BASE as u128;
const BASE_TO_19: u128 = BASE_TO_18 * BASE as u128;
const BASE_TO_20: u128 = BASE_TO_19 * BASE as u128;
const BASE_TO_21: u128 = BASE_TO_20 * BASE as u128;

// Rust does not apply strength reduction to integer division by u128s, instead it uses the very slow __udivti3 intrinsic.
// This multiply and shift is equivalent to dividing by BASE_TO_10.
const DIV_BASE_TO_10_MULTIPLY: u128 = 233718071534448225491982379416108680074;
const DIV_BASE_TO_10_SHIFT: u8 = 59;

const STANDARD_ALPHABET: &[u8; 62] =
    b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
const ALTERNATIVE_ALPHABET: &[u8; 62] =
    b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";

const fn encode_pairs(alphabet: &[u8; 62]) -> [[u8; 2]; BASE_TO_2 as usize] {
    let mut pairs = [[0; 2]; BASE_TO_2 as usize];
    let mut i = 0;
    while i < pairs.len() {
        pairs[i] = [alphabet[i / 62], alphabet[i % 62]];
        i += 1;
    }
    pairs
}

const INVALID_DIGIT: u8 = 255;
const _: () = assert!(INVALID_DIGIT & 0x80 != 0 && (BASE - 1) & 0x80 == 0);

const fn decode_table(alphabet: &[u8; 62]) -> [u8; 256] {
    let mut table = [INVALID_DIGIT; 256];
    let mut i = 0;
    while i < alphabet.len() {
        table[alphabet[i] as usize] = i as u8;
        i += 1;
    }
    table
}

// Keep directions separate so decode-only users do not retain the pair tables.
static STANDARD_ENCODE_PAIRS: [[u8; 2]; BASE_TO_2 as usize] = encode_pairs(STANDARD_ALPHABET);
static ALTERNATIVE_ENCODE_PAIRS: [[u8; 2]; BASE_TO_2 as usize] = encode_pairs(ALTERNATIVE_ALPHABET);
static STANDARD_DECODE: [u8; 256] = decode_table(STANDARD_ALPHABET);
static ALTERNATIVE_DECODE: [u8; 256] = decode_table(ALTERNATIVE_ALPHABET);

/// Indicates the cause of a decoding failure in base62 decoding operations.
#[derive(Copy, Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum DecodeError {
    /// The decoded number cannot fit into a [`u128`].
    ArithmeticOverflow,
    /// The encoded input is an empty string.
    EmptyInput,
    /// The encoded input contains the given invalid byte at the given index.
    InvalidBase62Byte(u8, usize),
}

/// Indicates the cause of an encoding failure in encoding operations.
#[derive(Copy, Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum EncodeError {
    BufferTooSmall,
}

impl fmt::Display for DecodeError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match *self {
            DecodeError::ArithmeticOverflow => {
                f.write_str("Decoded number cannot fit into a `u128`")
            }
            DecodeError::EmptyInput => f.write_str("Encoded input is an empty string"),
            DecodeError::InvalidBase62Byte(ch, idx) => {
                use fmt::Write;
                f.write_str("Encoded input contains the invalid byte b'")?;
                for char_in_escape in core::ascii::escape_default(ch) {
                    f.write_char(char::from(char_in_escape))?;
                }
                write!(f, "' at index {idx}")
            }
        }
    }
}

// For DecodeError
#[cfg(not(feature = "std"))]
impl core::error::Error for DecodeError {}

#[cfg(feature = "std")]
impl std::error::Error for DecodeError {}

// For EncodeError
#[cfg(not(feature = "std"))]
impl core::error::Error for EncodeError {}

#[cfg(feature = "std")]
impl std::error::Error for EncodeError {}

impl fmt::Display for EncodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EncodeError::BufferTooSmall => write!(f, "Buffer too small to encode the number"),
        }
    }
}

/// Reusable storage for formatting any unsigned integer up to `u128` without allocation.
///
/// The returned string borrows the buffer. Reuse the buffer once the string is no longer needed.
/// Pass narrow integers directly, without converting to `u128`, to let the compiler
/// eliminate the wide-integer path.
///
/// ```
/// let mut buf = base62::Buffer::new();
/// assert_eq!(buf.format(1337_u64), "LZ");
/// assert_eq!(buf.format_alternative(1337_u64), "lz");
/// assert_eq!(buf.format(0_u8), "0");
/// ```
pub struct Buffer {
    pairs: [core::mem::MaybeUninit<[u8; 2]>; 11],
}

impl Clone for Buffer {
    fn clone(&self) -> Self {
        // Scratch bytes have no observable state between calls.
        Self::new()
    }
}

impl fmt::Debug for Buffer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Buffer").finish_non_exhaustive()
    }
}

impl Default for Buffer {
    fn default() -> Self {
        Self::new()
    }
}

impl Buffer {
    /// Creates a buffer large enough for every base62 representation of a `u128`.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            pairs: [core::mem::MaybeUninit::uninit(); 11],
        }
    }

    /// Formats `num` using the standard alphabet (0-9, A-Z, a-z).
    #[must_use]
    pub fn format<T: Into<u128>>(&mut self, num: T) -> &str {
        self.format_inner(num.into(), &STANDARD_ENCODE_PAIRS)
    }

    /// Formats `num` using the alternative alphabet (0-9, a-z, A-Z).
    #[must_use]
    pub fn format_alternative<T: Into<u128>>(&mut self, num: T) -> &str {
        self.format_inner(num.into(), &ALTERNATIVE_ENCODE_PAIRS)
    }

    // A plain inline hint still emits the wide dispatch for narrow callers on rustc 1.98.
    #[inline(always)]
    fn format_inner(&mut self, num: u128, pairs: &[[u8; 2]; BASE_TO_2 as usize]) -> &str {
        if num > u64::MAX as u128 {
            return self.format_wide(num, pairs);
        }
        let num = num as u64;
        let start = if num < BASE_TO_9 {
            self.write_prefix(num, 11, pairs)
        } else {
            let ptr = self.pairs.as_mut_ptr().cast::<u8>();
            // SAFETY: a u64 fits eleven digits; skip the padding digit for ten-digit values.
            unsafe { encode_impl_u64(num, 11, ptr.add(11), pairs) };
            11 + usize::from(num < BASE_TO_10 as u64)
        };
        // SAFETY: both paths initialize the suffix with ASCII from the pair table.
        unsafe { self.suffix(start) }
    }

    fn format_wide(&mut self, num: u128, pairs: &[[u8; 2]; BASE_TO_2 as usize]) -> &str {
        let (hi, lo) = div_base_to_10(num);
        let start = if hi < BASE_TO_9 as u128 {
            let ptr = self.pairs.as_mut_ptr().cast::<u8>();
            // SAFETY: lo fits ten digits and the suffix has ten bytes.
            unsafe { encode_impl_u64_10_digits(lo, ptr.add(12), pairs) };
            self.write_prefix(hi as u64, 6, pairs)
        } else {
            let (start, mid) = if hi < BASE_TO_10 {
                (2, hi as u64)
            } else {
                let (leading, mid) = split_high_chunk(hi);
                self.pairs[0].write(pairs[leading as usize]);
                (usize::from(leading < BASE), mid)
            };
            let ptr = self.pairs.as_mut_ptr().cast::<u8>();
            // SAFETY: both halves fit ten digits and the suffix has 20 bytes.
            unsafe { encode_impl_20_digits(mid, lo, ptr.add(2), pairs) };
            start
        };
        // SAFETY: the prefix and fixed-width chunks initialize contiguous ASCII through byte 22.
        unsafe { self.suffix(start) }
    }

    /// # Safety
    /// `start..22` must be in bounds and contain initialized ASCII bytes.
    #[inline]
    unsafe fn suffix(&self, start: usize) -> &str {
        let ptr = self.pairs.as_ptr().cast::<u8>();
        unsafe {
            core::str::from_utf8_unchecked(core::slice::from_raw_parts(ptr.add(start), 22 - start))
        }
    }

    // Expose the constant end position and numerator bound to eliminate bounds checks.
    #[inline]
    fn write_prefix(
        &mut self,
        mut num: u64,
        mut end: usize,
        pairs: &[[u8; 2]; BASE_TO_2 as usize],
    ) -> usize {
        while num >= BASE_TO_2 {
            end -= 1;
            self.pairs[end].write(pairs[(num % BASE_TO_2) as usize]);
            num /= BASE_TO_2;
        }
        end -= 1;
        self.pairs[end].write(pairs[num as usize]);
        2 * end + usize::from(num < BASE)
    }
}

struct Fmt(u128);

impl fmt::Display for Fmt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(Buffer::new().format(self.0))
    }
}

/// Writes the base62 representation of a number using the standard alphabet to any fmt::Write destination.
///
/// # Example
/// ```rust
/// use core::fmt::Write;
///
/// let mut output = String::new();
/// write!(output, "{}", base62::encode_fmt(1337_u32));
/// assert_eq!(output, "LZ");
/// ```
pub fn encode_fmt<T: Into<u128>>(num: T) -> impl fmt::Display {
    Fmt(num.into())
}

struct FmtAlternative(u128);

impl fmt::Display for FmtAlternative {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(Buffer::new().format_alternative(self.0))
    }
}

/// Writes the base62 representation of a number using the alternative alphabet to any fmt::Write destination.
///
/// # Example
/// ```rust
/// use core::fmt::Write;
///
/// let mut output = String::new();
/// write!(output, "{}", base62::encode_fmt_alt(1337_u32));
/// assert_eq!(output, "lz");
/// ```
pub fn encode_fmt_alt<T: Into<u128>>(num: T) -> impl fmt::Display {
    FmtAlternative(num.into())
}

/// Writes the base62 representation of a number using the standard alphabet to any io::Write destination.
///
/// This function is only available when the `std` feature is enabled.
///
/// # Example
/// ```rust
/// # use std::io::Write;
/// let mut output = Vec::new();
/// base62::encode_io(1337_u32, &mut output).unwrap();
/// assert_eq!(output, b"LZ");
/// ```
#[cfg(feature = "std")]
pub fn encode_io<T: Into<u128>, W: std::io::Write + ?Sized>(
    num: T,
    w: &mut W,
) -> std::io::Result<()> {
    w.write_all(Buffer::new().format(num).as_bytes())
}

/// Writes the base62 representation of a number using the alternative alphabet (0 to 9, then a to z, then A to Z)
/// to any io::Write destination.
///
/// This function is only available when the `std` feature is enabled.
///
/// # Example
/// ```rust
/// # use std::io::Write;
/// let mut output = Vec::new();
/// base62::encode_alternative_io(1337_u32, &mut output).unwrap();
/// assert_eq!(output, b"lz");
/// ```
#[cfg(feature = "std")]
pub fn encode_alternative_io<T: Into<u128>, W: std::io::Write + ?Sized>(
    num: T,
    w: &mut W,
) -> std::io::Result<()> {
    w.write_all(Buffer::new().format_alternative(num).as_bytes())
}

// Expose the input type's upper bound to the logarithm and threshold calculation.
#[inline]
pub(crate) fn digit_count(n: u128) -> usize {
    const THRESHOLDS: [u128; 23] = [
        0,
        BASE as u128 - 1,
        BASE_TO_2 as u128 - 1,
        BASE_TO_3 as u128 - 1,
        BASE_TO_4 as u128 - 1,
        BASE_TO_5 as u128 - 1,
        BASE_TO_6 as u128 - 1,
        BASE_TO_7 as u128 - 1,
        BASE_TO_8 as u128 - 1,
        BASE_TO_9 as u128 - 1,
        BASE_TO_10 - 1,
        BASE_TO_11 - 1,
        BASE_TO_12 - 1,
        BASE_TO_13 - 1,
        BASE_TO_14 - 1,
        BASE_TO_15 - 1,
        BASE_TO_16 - 1,
        BASE_TO_17 - 1,
        BASE_TO_18 - 1,
        BASE_TO_19 - 1,
        BASE_TO_20 - 1,
        BASE_TO_21 - 1,
        u128::MAX, // sentinel, u128 cannot be larger than this value
    ];

    let Some(n) = NonZeroU128::new(n) else {
        return 1;
    };
    // We want to find floor(log62(n)) + 1 = floor(log2(n) / log2(62)) + 1
    // First, approximate log2(n) with ilog2 = floor(log2(n)), underestimating by 0 <= err < 1
    let ilog2 = n.ilog2() as usize;

    // Next, we find floor(ilog2/log2(62)), which is exactly equal to floor(ilog2 * 43/256) for all ilog2 in [0, 127]
    // The result is an underestimate by up to 1, purely because ilog2 is an underestimate
    let estimate = ((ilog2 * 43) >> 8) + 1;

    // SAFETY: estimate is in [1,22] since ilog2 is in [0,127] and (127*43)>>8 + 1 = 22
    let threshold = unsafe { *THRESHOLDS.get_unchecked(estimate) };
    let bump = (n.get() > threshold) as usize;
    estimate + bump
}

#[cold]
#[inline(never)]
fn find_invalid_byte(chunk: &[u8], base_idx: usize, decode_table: &[u8; 256]) -> DecodeError {
    for (offset, &ch) in chunk.iter().enumerate() {
        if decode_table[ch as usize] == INVALID_DIGIT {
            return DecodeError::InvalidBase62Byte(ch, base_idx + offset);
        }
    }
    unreachable!()
}

/// Decodes a variable-length slice of 1..=9 bytes into a `u64` using pairwise accumulation.
#[inline]
fn decode_chunk_var(mut chunk: &[u8], decode_table: &[u8; 256]) -> Option<u64> {
    let mut acc = 0_u64;
    let mut err = 0_u8;

    if (chunk.len() & 1) != 0 {
        let d0 = decode_table[chunk[0] as usize];
        err |= d0;
        acc = d0 as u64;
        chunk = &chunk[1..];
    }

    while let [b0, b1, ref rest @ ..] = *chunk {
        let d0 = decode_table[b0 as usize];
        let d1 = decode_table[b1 as usize];
        err |= d0 | d1;
        acc = acc
            .wrapping_mul(BASE_TO_2)
            .wrapping_add(d0 as u64 * BASE + d1 as u64);
        chunk = rest;
    }

    // Only invalid bytes set the high bit.
    if err >= 128 {
        None
    } else {
        Some(acc)
    }
}

/// Decodes an exact 10-byte chunk into a `u64` using 5 pairs.
#[inline]
fn decode_chunk_10(chunk: &[u8; 10], decode_table: &[u8; 256]) -> Option<u64> {
    let d0 = decode_table[chunk[0] as usize];
    let d1 = decode_table[chunk[1] as usize];
    let d2 = decode_table[chunk[2] as usize];
    let d3 = decode_table[chunk[3] as usize];
    let d4 = decode_table[chunk[4] as usize];
    let d5 = decode_table[chunk[5] as usize];
    let d6 = decode_table[chunk[6] as usize];
    let d7 = decode_table[chunk[7] as usize];
    let d8 = decode_table[chunk[8] as usize];
    let d9 = decode_table[chunk[9] as usize];

    // Only invalid bytes set the high bit.
    let err = (d0 | d1) | (d2 | d3) | (d4 | d5) | (d6 | d7) | (d8 | d9);
    if err >= 128 {
        return None;
    }

    let p0 = d0 as u64 * BASE + d1 as u64;
    let p1 = d2 as u64 * BASE + d3 as u64;
    let p2 = d4 as u64 * BASE + d5 as u64;
    let p3 = d6 as u64 * BASE + d7 as u64;
    let p4 = d8 as u64 * BASE + d9 as u64;

    let q0 = p0 * BASE_TO_2 + p1;
    let q1 = p2 * BASE_TO_2 + p3;
    Some((q0 * BASE_TO_4 + q1) * BASE_TO_2 + p4)
}

// Common decoding function
#[inline]
fn decode_impl(mut input: &[u8], decode_table: &[u8; 256]) -> Result<u128, DecodeError> {
    if input.is_empty() {
        return Err(DecodeError::EmptyInput);
    }

    // Fast-path: most inputs do not start with '0'
    let mut chopped_count = 0;
    if input[0] == b'0' {
        match input[1..].iter().position(|&ch| ch != b'0') {
            Some(n) => {
                chopped_count = n + 1;
                input = &input[chopped_count..];
            }
            None => return Ok(0),
        }
    }

    if let Some((first, rest)) = input.split_first_chunk::<10>() {
        return decode_impl_10_or_more(first, rest, chopped_count, decode_table);
    }
    match decode_chunk_var(input, decode_table) {
        Some(v) => Ok(v as u128),
        None => Err(find_invalid_byte(input, chopped_count, decode_table)),
    }
}

fn decode_impl_10_or_more(
    first_10: &[u8; 10],
    rest: &[u8],
    chopped_count: usize,
    decode_table: &[u8; 256],
) -> Result<u128, DecodeError> {
    if rest.len() > 12 {
        return Err(DecodeError::ArithmeticOverflow);
    }
    let Some(result_a) = decode_chunk_10(first_10, decode_table) else {
        return Err(find_invalid_byte(first_10, chopped_count, decode_table));
    };
    if rest.is_empty() {
        return Ok(result_a as u128);
    }
    let Some((second_10, rem)) = rest.split_first_chunk::<10>() else {
        const POWERS: [u64; 10] = [
            1, BASE, BASE_TO_2, BASE_TO_3, BASE_TO_4, BASE_TO_5, BASE_TO_6, BASE_TO_7, BASE_TO_8,
            BASE_TO_9,
        ];
        let power = POWERS[rest.len()] as u128;
        let Some(tail_val) = decode_chunk_var(rest, decode_table) else {
            return Err(find_invalid_byte(rest, chopped_count + 10, decode_table));
        };
        // Max value for 19 digits is 62^19 - 1 < 2^114 < u128::MAX; cannot overflow.
        return Ok((result_a as u128) * power + (tail_val as u128));
    };

    // Only 22-digit inputs can overflow u128 (62^21 - 1 < 2^126 < u128::MAX).
    // Check overflow first; eager '&' avoids LLVM duplicating the second chunk on x86-64.
    if (rem.len() == 2) & (result_a as u128 > u128::MAX / BASE_TO_12) {
        return Err(DecodeError::ArithmeticOverflow);
    }

    let Some(result_b) = decode_chunk_10(second_10, decode_table) else {
        return Err(find_invalid_byte(
            second_10,
            chopped_count + 10,
            decode_table,
        ));
    };

    match *rem {
        [] => Ok((result_a as u128) * BASE_TO_10 + (result_b as u128)),
        [b20] => {
            let d20 = decode_table[b20 as usize];
            if d20 >= 128 {
                return Err(DecodeError::InvalidBase62Byte(b20, chopped_count + 20));
            }
            // Max value for 21 digits is 62^21 - 1 < 2^126 < u128::MAX; cannot overflow.
            Ok((result_a as u128) * BASE_TO_11
                + (result_b as u128) * (BASE as u128)
                + (d20 as u128))
        }
        [b20, b21] => {
            let d20 = decode_table[b20 as usize];
            let d21 = decode_table[b21 as usize];
            if (d20 | d21) >= 128 {
                return Err(find_invalid_byte(rem, chopped_count + 20, decode_table));
            }
            let result_c = d20 as u64 * BASE + d21 as u64;
            let weighted_a = (result_a as u128).wrapping_mul(BASE_TO_12);
            let tail = (result_b as u128)
                .wrapping_mul(BASE_TO_2 as u128)
                .wrapping_add(result_c as u128);
            weighted_a
                .checked_add(tail)
                .ok_or(DecodeError::ArithmeticOverflow)
        }
        _ => unreachable!(),
    }
}

/// Encodes an unsigned integer into base62, using the standard digit ordering
/// (0 to 9, then A to Z, then a to z), and writes it to the passed buffer.
///
/// The return value is the number of bytes written to the buffer. The remaining
/// end of the buffer is left untouched; the caller can zero it using the returned
/// length if desired.
///
/// # Errors
/// Returns [`EncodeError::BufferTooSmall`] if `buf` is too small to hold the encoded digits.
/// To encode all possible values of `u128`, the buffer must be at least 22 bytes long. However,
/// a smaller buffer may be used if the value to be encoded is known to be smaller.
///
/// # Example
///
/// ```rust
/// let mut buf = [0; 22];
/// let len = base62::encode_bytes(1337_u32, &mut buf).unwrap();
/// assert_eq!(&buf[..len], b"LZ");
/// ```
pub fn encode_bytes<T: Into<u128>>(num: T, buf: &mut [u8]) -> Result<usize, EncodeError> {
    let num = num.into();
    let digits = digit_count(num);

    if buf.len() < digits {
        return Err(EncodeError::BufferTooSmall);
    }

    unsafe {
        _encode_buf(num, digits, buf.as_mut_ptr());
    }

    Ok(digits)
}

/// Encodes an unsigned integer into base62, using the alternative digit ordering
/// (0 to 9, then a to z, then A to Z), and writes it to the passed buffer.
///
/// The return value is the number of bytes written to the buffer. The remaining
/// end of the buffer is left untouched; the caller can zero it using the returned
/// length if desired.
///
/// # Errors
/// Returns [`EncodeError::BufferTooSmall`] if `buf` is too small to hold the encoded digits.
/// To encode all possible values of `u128`, the buffer must be at least 22 bytes long. However,
/// a smaller buffer may be used if the value to be encoded is known to be smaller.
///
/// # Example
///
/// ```rust
/// let mut buf = [0; 22];
/// let len = base62::encode_alternative_bytes(1337_u32, &mut buf).unwrap();
/// assert_eq!(&buf[..len], b"lz");
/// ```
pub fn encode_alternative_bytes<T: Into<u128>>(
    num: T,
    buf: &mut [u8],
) -> Result<usize, EncodeError> {
    let num = num.into();
    let digits = digit_count(num);

    if buf.len() < digits {
        return Err(EncodeError::BufferTooSmall);
    }

    unsafe {
        _encode_alternative_buf(num, digits, buf.as_mut_ptr());
    }

    Ok(digits)
}

/// Decodes a base62 byte slice or an equivalent, like a `String`,
/// using the standard digit ordering (0 to 9, then A to Z, then a to z).
///
/// Returns a [`Result`] containing the decoded
/// [`u128`] or a [`DecodeError`].
///
/// # Examples
///
/// ```rust
/// extern crate base62;
///
/// let value = base62::decode("rustlang").unwrap();
/// assert_eq!(value, 189876682536016);
/// ```
pub fn decode<T: AsRef<[u8]>>(input: T) -> Result<u128, DecodeError> {
    decode_impl(input.as_ref(), &STANDARD_DECODE)
}

/// Decodes a base62 byte slice or an equivalent, like a `String`,
/// using the alternative digit ordering (0 to 9, then a to z, then A to Z) with lowercase
/// letters before uppercase letters.
///
/// Returns a [`Result`] containing the decoded
/// [`u128`] or a [`DecodeError`].
///
/// # Examples
///
/// ```rust
/// extern crate base62;
///
/// let value = base62::decode_alternative("rustlang").unwrap();
/// assert_eq!(value, 96813686712946);
/// ```
pub fn decode_alternative<T: AsRef<[u8]>>(input: T) -> Result<u128, DecodeError> {
    decode_impl(input.as_ref(), &ALTERNATIVE_DECODE)
}

// Common encoding function
/// # Safety
///
/// - `digits` must equal `digit_count(num)` (in `1..=22`).
/// - `ptr` must point to at least `digits` writable bytes.
#[inline]
unsafe fn encode_impl(
    num: u128,
    digits: usize,
    ptr: *mut u8,
    encode_pairs: &[[u8; 2]; BASE_TO_2 as usize],
) {
    unsafe {
        if num <= u64::MAX as u128 {
            encode_impl_u64(num as u64, digits, ptr, encode_pairs)
        } else if digits > 20 {
            encode_impl_over_20_digits(num, digits, ptr, encode_pairs)
        } else if digits == 20 {
            // (AAAAAAAAAA, BBBBBBBBBB)
            let (first_u64, second_u64) = div_base_to_10(num);
            encode_impl_20_digits(first_u64 as u64, second_u64, ptr, encode_pairs)
        } else {
            // digits between 11 and 19 (10 digits would always fit into a u64, which we checked first)
            encode_impl_over_10_under_20_digits(num, digits, ptr, encode_pairs)
        }
    }
}

/// # Safety
///
/// - `digits` must be `21` or `22`, and `num` must have `digits` base62 digits.
/// - `buf` must point to at least `digits` writable bytes.
unsafe fn encode_impl_over_20_digits(
    num: u128,
    digits: usize,
    buf: *mut u8,
    encode_pairs: &[[u8; 2]; BASE_TO_2 as usize],
) {
    let (hi, third_u64) = div_base_to_10(num);
    let (first_u64, second_u64) = split_high_chunk(hi);

    // Branchless 21/22 digit handling of [A]B
    // For 21 digits: write 0 then overwrite with B at position 0
    // For 22 digits: write A at position 0, B at position 1
    unsafe {
        // [A, B] in 22 digit case or [0, B] in 21 digit case
        // SAFETY: first_u64 <= u128::MAX / 62^20 = 483 < BASE_TO_2; both positions fit 21 or 22 bytes.
        let [c1, c2] = *encode_pairs.get_unchecked(first_u64 as usize);
        let is_22 = digits - 21; // 0 or 1
        *buf = c1;
        *buf.add(is_22) = c2;

        // encode the last 20 digits
        encode_impl_20_digits(second_u64, third_u64, buf.add(digits - 20), encode_pairs);
    }
}

// 11-19 digits: split once, then encode a short prefix and a fixed-width suffix.
/// # Safety
///
/// - `digits` must be in `11..=19`, and `num` must be less than `62^digits`.
/// - `buf` must point to at least `digits` writable bytes.
unsafe fn encode_impl_over_10_under_20_digits(
    num: u128,
    digits: usize,
    buf: *mut u8,
    encode_pairs: &[[u8; 2]; BASE_TO_2 as usize],
) {
    let (prefix, suffix) = split_under_20_digits(num);
    let prefix_digits = digits - 10;

    // Finish the fixed-width stores before the prefix loop to shorten live ranges.
    unsafe {
        // SAFETY: prefix fits digits - 10 bytes and suffix < 62^10 fills the remaining ten.
        encode_impl_u64_10_digits(suffix, buf.add(prefix_digits), encode_pairs);
        encode_impl_u64_under_10_digits(prefix, prefix_digits, buf, encode_pairs);
    }
}

// Keep the four independent u32 divisions visible to the caller's instruction scheduler.
/// # Safety
///
/// - `first_u64` and `second_u64` must each be less than `62^10`.
/// - `buf` must point to at least 20 writable bytes.
#[inline]
unsafe fn encode_impl_20_digits(
    first_u64: u64,
    second_u64: u64,
    buf: *mut u8,
    encode_pairs: &[[u8; 2]; BASE_TO_2 as usize],
) {
    let first_u32 = (first_u64 / BASE_TO_5) as u32;
    let second_u32 = (first_u64 % BASE_TO_5) as u32;
    let third_u32 = (second_u64 / BASE_TO_5) as u32;
    let fourth_u32 = (second_u64 % BASE_TO_5) as u32;

    // [ABCDE, FGHIJ, KLMNO, PQRST]
    let mut nums = [first_u32, second_u32, third_u32, fourth_u32];
    const BASE_POSITIONS: [usize; 4] = [0, 5, 10, 15];

    for pair_idx in 0..2 {
        nums.iter_mut().zip(BASE_POSITIONS).for_each(|(num, base)| {
            // pair_idx 0: ABC, FGH, KLM, PQR
            // pair_idx 1: A, F, K, P
            let quotient = *num / BASE_TO_2 as u32;
            // pair_idx 0: DE, IJ, NO, ST
            // pair_idx 1: BC, GH, LM, QR
            let pair = (*num - BASE_TO_2 as u32 * quotient) as usize;
            *num = quotient;

            // Write positions: base+3,base+4 for pair_idx=0; base+1,base+2 for pair_idx=1
            let pos = base + 4 - 2 * pair_idx;
            unsafe {
                // pair_idx 0: [D, E], [I, J], [N, O], [S, T]
                // pair_idx 1: [B, C], [G, H], [L, M], [Q, R]
                let [c1, c2] = *encode_pairs.get_unchecked(pair);
                *buf.add(pos - 1) = c1;
                *buf.add(pos) = c2;
            }
        });
    }

    // A, F, K, P
    nums.iter()
        .zip(BASE_POSITIONS)
        .for_each(|(num, base)| unsafe {
            // A single digit occupies the second byte of its pair.
            *buf.add(base) = encode_pairs.get_unchecked(*num as usize)[1];
        });
}

// Buffer passes a constant width of 11, eliminating the short-number branch.
/// # Safety
///
/// - `digits` must be in `1..=11`, and `num` must be less than `62^digits` (for `digits <= 10`).
/// - `buf` must point to at least `digits` writable bytes.
#[inline]
unsafe fn encode_impl_u64(
    num: u64,
    digits: usize,
    buf: *mut u8,
    encode_pairs: &[[u8; 2]; BASE_TO_2 as usize],
) {
    if digits >= 10 {
        // Branchless 10/11 digit handling
        // For 10 digits:  BBBBBBBBBB -> first_digit=0, remainder=BBBBBBBBBB, offset=0 (buf[0] gets overwritten)
        // For 11 digits: ABBBBBBBBBB -> first_digit=A, remainder=BBBBBBBBBB, offset=1
        let first_digit = num / (BASE_TO_10 as u64);
        let remainder = num % (BASE_TO_10 as u64);
        let offset = digits - 10; // 0 or 1

        unsafe {
            // This is unnecessary work for the 10 digit case, but its very cheap work and allows us to avoid a branch
            *buf = encode_pairs.get_unchecked(first_digit as usize)[1];

            encode_impl_u64_10_digits(remainder, buf.add(offset), encode_pairs);
        }
    } else {
        unsafe { encode_impl_u64_under_10_digits(num, digits, buf, encode_pairs) }
    }
}

/// Encodes one to nine digits, including any leading zeroes requested by `digits`.
///
/// # Safety
///
/// - `digits` must be in `1..=9`.
/// - `num` must be less than `62^digits`.
/// - `buf` must point to at least `digits` writable bytes.
unsafe fn encode_impl_u64_under_10_digits(
    mut num: u64,
    digits: usize,
    buf: *mut u8,
    encode_pairs: &[[u8; 2]; BASE_TO_2 as usize],
) {
    debug_assert!((1..=9).contains(&digits));
    debug_assert!(num < BASE.pow(digits as u32));

    let mut write_idx = digits;

    // Nine digits leave at most two four-digit groups before the leading digit or pair.
    for _ in 0..2 {
        if write_idx <= 4 {
            break;
        }
        // Both quotients depend only on num, not on each other.
        let high = num / BASE_TO_4;
        let mid = num / BASE_TO_2;
        let first = (mid - high * BASE_TO_2) as usize;
        let second = (num - mid * BASE_TO_2) as usize;
        write_idx -= 4;
        // SAFETY: both indices are remainders modulo 62²; four bytes fit and pairs align to one byte.
        unsafe {
            let dst = buf.add(write_idx).cast::<[u8; 2]>();
            dst.write(*encode_pairs.get_unchecked(first));
            dst.add(1).write(*encode_pairs.get_unchecked(second));
        }
        num = high;
    }

    // At most four digits remain, so the last division fits in u32.
    let mut num = num as u32;
    if write_idx > 2 {
        let pair = (num % BASE_TO_2 as u32) as usize;
        num /= BASE_TO_2 as u32;
        write_idx -= 2;
        // SAFETY: the remainder indexes a pair and at least three bytes were left.
        unsafe {
            buf.add(write_idx)
                .cast::<[u8; 2]>()
                .write(*encode_pairs.get_unchecked(pair))
        };
    }

    unsafe {
        // SAFETY: each division preserves num < BASE^write_idx and leaves one or two digits here.
        // buf has at least digits bytes covering both stores; for one digit, c2 overwrites c1.
        let [c1, c2] = *encode_pairs.get_unchecked(num as usize);
        *buf = c1;
        *buf.add(write_idx - 1) = c2;
    }
}

/// # Safety
///
/// - `num` must be less than `62^10`.
/// - `buf` must point to at least 10 writable bytes.
// Allow the two five-digit groups to overlap with prefix arithmetic.
#[inline]
unsafe fn encode_impl_u64_10_digits(
    num: u64,
    buf: *mut u8,
    encode_pairs: &[[u8; 2]; BASE_TO_2 as usize],
) {
    let first_u32 = (num / BASE_TO_5) as u32;
    let second_u32 = (num % BASE_TO_5) as u32;

    // [ABCDE, FGHIJ]
    let mut nums = [first_u32, second_u32];
    const BASE_POSITIONS: [usize; 2] = [0, 5];

    for pair_idx in 0..2 {
        nums.iter_mut().zip(BASE_POSITIONS).for_each(|(num, base)| {
            // pair_idx 0: ABC, FGH
            // pair_idx 1: A, F
            let quotient = *num / BASE_TO_2 as u32;
            // pair_idx 0: DE, IJ
            // pair_idx 1: BC, GH
            let pair = (*num - BASE_TO_2 as u32 * quotient) as usize;
            *num = quotient;

            // Write positions: base+3,base+4 for pair_idx=0; base+1,base+2 for pair_idx=1
            let pos = base + 4 - 2 * pair_idx;
            unsafe {
                // pair_idx 0: [D, E], [I, J]
                // pair_idx 1: [B, C], [G, H]
                let [c1, c2] = *encode_pairs.get_unchecked(pair);
                *buf.add(pos - 1) = c1;
                *buf.add(pos) = c2;
            }
        });
    }

    // A, F
    nums.iter()
        .zip(BASE_POSITIONS)
        .for_each(|(num, base)| unsafe {
            // num is now a single digit (0-61), use second byte of pair entry (the low digit)
            *buf.add(base) = encode_pairs.get_unchecked(*num as usize)[1];
        });
}

fn split_under_20_digits(num: u128) -> (u64, u64) {
    debug_assert!(num < BASE_TO_19);
    const SHIFT: u32 = BASE_TO_10.ilog2();
    const RECIPROCAL: u128 = (1 << (64 + SHIFT)) / BASE_TO_10;
    const DIVISOR: u64 = BASE_TO_10 as u64;

    // Truncating num loses < 2^59 / 62^10 < 3/4; flooring the reciprocal loses < 2^55 / 2^64.
    let top = (num >> SHIFT) as u64;
    let estimate = ((top as u128 * RECIPROCAL) >> 64) as u64;
    // The estimate is exact or one low, so the difference is below 2 * 62^10 and fits in u64.
    let rem = (num as u64).wrapping_sub(estimate.wrapping_mul(DIVISOR));
    if rem >= DIVISOR {
        (estimate + 1, rem - DIVISOR)
    } else {
        (estimate, rem)
    }
}

fn split_high_chunk(hi: u128) -> (u64, u64) {
    // hi <= u128::MAX / 62^10 (69 bits); cancel 2^10 from the divisor to fit a u64 division.
    debug_assert!(hi <= u128::MAX / BASE_TO_10);
    let leading = (hi >> 10) as u64 / (BASE_TO_10 >> 10) as u64;
    debug_assert!(leading < BASE_TO_2);
    let mid = (hi - leading as u128 * BASE_TO_10) as u64;
    (leading, mid)
}

// Keep the quotient and remainder in registers across the chunk split.
#[inline]
fn div_base_to_10(num: u128) -> (u128, u64) {
    let quotient = mulh(DIV_BASE_TO_10_MULTIPLY, num) >> DIV_BASE_TO_10_SHIFT;
    let remainder = num - BASE_TO_10 * quotient;
    (quotient, remainder as u64)
}

// Multiply two u128 together, returning only the top half of the product.
const fn mulh(x: u128, y: u128) -> u128 {
    const LOWER_HALF_MASK: u128 = (1 << 64) - 1;

    let x_low = x & LOWER_HALF_MASK;
    let y_low = y & LOWER_HALF_MASK;
    let t = x_low.wrapping_mul(y_low);
    let k = t >> 64;

    let x_high = x >> 64;
    let t = x_high.wrapping_mul(y_low) + k;
    let k = t & LOWER_HALF_MASK;
    let w1 = t >> 64;

    let y_high = y >> 64;
    let t = x_low.wrapping_mul(y_high) + k;
    let k = t >> 64;

    x_high.wrapping_mul(y_high) + w1 + k
}

/// # Safety
///
/// - `digits` must equal `digit_count(num)` (in `1..=22`).
/// - `buf` must point to at least `digits` writable bytes.
#[inline]
unsafe fn _encode_buf(num: u128, digits: usize, buf: *mut u8) {
    unsafe { encode_impl(num, digits, buf, &STANDARD_ENCODE_PAIRS) }
}

/// # Safety
///
/// - `digits` must equal `digit_count(num)` (in `1..=22`).
/// - `buf` must point to at least `digits` writable bytes.
#[inline]
unsafe fn _encode_alternative_buf(num: u128, digits: usize, buf: *mut u8) {
    unsafe { encode_impl(num, digits, buf, &ALTERNATIVE_ENCODE_PAIRS) }
}

#[cfg(feature = "alloc")]
mod alloc_support {
    use super::*;
    use alloc::string::String;

    /// Encodes an unsigned integer into base62, using the standard digit ordering
    /// (0 to 9, then A to Z, then a to z), and returns the resulting
    /// [`String`].
    ///
    /// # Example
    ///
    /// ```rust
    /// extern crate base62;
    ///
    /// let b62 = base62::encode(1337_u32);
    /// assert_eq!(b62, "LZ");
    /// ```
    #[must_use = "this allocates a new `String`"]
    pub fn encode<T: Into<u128>>(num: T) -> String {
        let num = num.into();
        let digits = digit_count(num);

        unsafe {
            let mut buf = String::with_capacity(digits);
            let ptr = buf.as_mut_vec().as_mut_ptr();

            _encode_buf(num, digits, ptr);

            buf.as_mut_vec().set_len(digits);
            buf
        }
    }

    /// Encodes an unsigned integer into base62, using the standard digit ordering
    /// (0 to 9, then A to Z, then a to z), and then appends it onto the end of the given
    /// [`String`].
    ///
    /// # Example
    ///
    /// ```rust
    /// extern crate base62;
    ///
    /// let mut buf = String::from("1337 in base62: ");
    /// base62::encode_buf(1337_u32, &mut buf);
    /// assert_eq!(buf, "1337 in base62: LZ");
    /// ```
    pub fn encode_buf<T: Into<u128>>(num: T, buf: &mut String) {
        let num = num.into();
        let digits = digit_count(num);
        let old_len = buf.len();

        buf.reserve(digits);

        unsafe {
            let vec = buf.as_mut_vec();
            let ptr = vec.as_mut_ptr().add(old_len);

            _encode_buf(num, digits, ptr);

            vec.set_len(old_len + digits);
        }
    }

    /// Encodes an unsigned integer into base62, using the alternative digit ordering
    /// (0 to 9, then a to z, then A to Z) with lowercase letters before uppercase letters,
    /// and returns the resulting [`String`].
    ///
    /// # Example
    ///
    /// ```rust
    /// extern crate base62;
    ///
    /// let b62 = base62::encode_alternative(1337_u32);
    /// assert_eq!(b62, "lz");
    /// ```
    #[must_use = "this allocates a new `String`"]
    pub fn encode_alternative<T: Into<u128>>(num: T) -> String {
        let num = num.into();
        let digits = digit_count(num);

        unsafe {
            let mut buf = String::with_capacity(digits);
            let ptr = buf.as_mut_vec().as_mut_ptr();

            _encode_alternative_buf(num, digits, ptr);

            buf.as_mut_vec().set_len(digits);
            buf
        }
    }

    /// Encodes an unsigned integer into base62, using the alternative digit ordering
    /// (0 to 9, then a to z, then A to Z) with lowercase letters before uppercase letters, and
    /// then appends it onto the end of the given [`String`].
    ///
    /// # Example
    ///
    /// ```rust
    /// extern crate base62;
    ///
    /// let mut buf = String::from("1337 in base62 alternative: ");
    /// base62::encode_alternative_buf(1337_u32, &mut buf);
    /// assert_eq!(buf, "1337 in base62 alternative: lz");
    /// ```
    pub fn encode_alternative_buf<T: Into<u128>>(num: T, buf: &mut String) {
        let num = num.into();
        let digits = digit_count(num);
        let old_len = buf.len();

        buf.reserve(digits);

        unsafe {
            let vec = buf.as_mut_vec();
            let ptr = vec.as_mut_ptr().add(old_len);

            _encode_alternative_buf(num, digits, ptr);

            vec.set_len(old_len + digits);
        }
    }
}

#[cfg(feature = "alloc")]
pub use alloc_support::*;

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(feature = "alloc")]
    use alloc::string::String;
    #[cfg(feature = "alloc")]
    use alloc::vec::Vec;

    // Don't run quickcheck tests under miri because that's infinitely slow
    #[cfg(all(test, feature = "alloc", not(miri)))]
    mod quickcheck_tests {
        use super::*;
        use alloc::string::ToString;
        use quickcheck::{quickcheck, TestResult};
        quickcheck! {
            fn encode_decode(num: u128) -> bool {
                decode(encode(num)) == Ok(num)
            }
        }

        quickcheck! {
            fn encode_decode_alternative(num: u128) -> bool {
                decode_alternative(encode_alternative(num)) == Ok(num)
            }
        }

        quickcheck! {
            fn decode_bad(input: Vec<u8>) -> TestResult {
                if !input.is_empty() && input.iter().all(|ch| ch.is_ascii_alphanumeric()) {
                    TestResult::discard()
                } else {
                    TestResult::from_bool(decode(&input).is_err())
                }
            }
        }

        quickcheck! {
            fn decode_good(input: Vec<u8>) -> TestResult {
                if !input.is_empty() && input.iter().all(|ch| ch.is_ascii_alphanumeric()) {
                    TestResult::from_bool(decode(&input).is_ok())
                } else {
                    TestResult::discard()
                }
            }
        }

        quickcheck! {
            fn buffer_reuse(nums: Vec<u128>) -> bool {
                let mut buf = Buffer::new();
                nums.into_iter().all(|n| {
                    buf.format(n) == encode(n) && buf.format_alternative(n) == encode_alternative(n)
                })
            }
        }

        quickcheck! {
            fn fmt_matches_encode(num: u128) -> bool {
                let direct = encode(num);
                let formatted = encode_fmt(num).to_string();
                direct == formatted
            }
        }

        quickcheck! {
            fn fmt_alt_matches_encode_alt(num: u128) -> bool {
                let direct = encode_alternative(num);
                let formatted = encode_fmt_alt(num).to_string();
                direct == formatted
            }
        }

        #[cfg(feature = "std")]
        quickcheck! {
            fn encode_io_decode(num: u128) -> bool {
                let mut v = Vec::new();
                encode_io(num, &mut v).unwrap();
                decode(&v) == Ok(num)
            }
        }

        #[cfg(feature = "std")]
        quickcheck! {
            fn encode_alternative_io_decode(num: u128) -> bool {
                let mut v = Vec::new();
                encode_alternative_io(num, &mut v).unwrap();
                decode_alternative(&v) == Ok(num)
            }
        }

        quickcheck! {
            fn encode_buf_decode(num: u128) -> bool {
                let mut s = String::new();
                encode_buf(num, &mut s);
                decode(&s) == Ok(num)
            }
        }

        quickcheck! {
            fn encode_alternative_buf_decode(num: u128) -> bool {
                let mut s = String::new();
                encode_alternative_buf(num, &mut s);
                decode_alternative(&s) == Ok(num)
            }
        }

        quickcheck! {
            fn encode_bytes_decode(num: u128) -> bool {
                let mut buf = [0u8; 22];  // Max size needed for u128
                if let Ok(len) = encode_bytes(num, &mut buf) {
                    decode(&buf[..len]) == Ok(num)
                } else {
                    false
                }
            }
        }

        quickcheck! {
            fn encode_alternative_bytes_decode(num: u128) -> bool {
                let mut buf = [0u8; 22];  // Max size needed for u128
                if let Ok(len) = encode_alternative_bytes(num, &mut buf) {
                    decode_alternative(&buf[..len]) == Ok(num)
                } else {
                    false
                }
            }
        }

        quickcheck! {
            fn split_under_20_digits_matches_std(num: u128) -> bool {
                let n = num % BASE_TO_19;
                let (quotient, remainder) = split_under_20_digits(n);
                u128::from(quotient) == n / BASE_TO_10 && u128::from(remainder) == n % BASE_TO_10
            }
        }

        quickcheck! {
            fn div_base_to_10_matches_std(num: u128) -> bool {
                let (quotient_fast, remainder_fast) = div_base_to_10(num);
                let quotient = num / BASE_TO_10;
                let remainder = (num % BASE_TO_10) as u64;

                quotient == quotient_fast && remainder == remainder_fast
            }
        }
    }

    // Pure computation tests that don't need allocation
    #[test]
    fn test_digit_count() {
        // Test boundaries for each power of 62
        for pow in 1..22 {
            let this_power = (BASE as u128).pow(pow as u32);
            assert_eq!(digit_count(this_power - 1), pow);
            assert_eq!(digit_count(this_power), pow + 1);
        }

        // Test specific boundary cases
        assert_eq!(digit_count(0), 1);
        assert_eq!(digit_count(1), 1);
        assert_eq!(digit_count(u64::MAX as u128), 11);
        assert_eq!(digit_count(u64::MAX as u128 + 1), 11);
        assert_eq!(digit_count(u128::MAX), 22);
    }

    #[test]
    fn test_decode_empty_input() {
        assert_eq!(decode([]), Err(DecodeError::EmptyInput));
    }

    #[test]
    fn test_decode_overflow() {
        let long_input = [b'1'; 23];
        assert_eq!(decode(long_input), Err(DecodeError::ArithmeticOverflow));
    }

    #[test]
    fn test_buffer_reuse() {
        const EMPTY: Buffer = Buffer::new();
        for mut buf in [EMPTY, Buffer::default()] {
            assert_eq!(buf.format(u128::MAX), "7n42DGM5Tflk9n8mt7Fhc7");
            let mut other = buf.clone();
            assert_eq!(buf.format_alternative(0_u8), "0");
            assert_eq!(
                other.format_alternative(u128::MAX),
                "7N42dgm5tFLK9N8MT7fHC7"
            );
            assert_eq!(other.format(0_u32), "0");
        }
    }

    #[test]
    fn test_split_under_20_digits_correction() {
        // Both inputs have the same top bits and estimate zero; only the second needs correction.
        assert_eq!(
            split_under_20_digits(BASE_TO_10 - 1),
            (0, BASE_TO_10 as u64 - 1)
        );
        assert_eq!(split_under_20_digits(BASE_TO_10), (1, 0));
        assert_eq!(
            split_under_20_digits(BASE_TO_19 - 1),
            (BASE_TO_9 - 1, BASE_TO_10 as u64 - 1)
        );
    }

    #[test]
    fn test_midrange_chunk_boundaries() {
        for width in 11..=19 {
            let low = 62_u128.pow(width - 1);
            let high = 62_u128.pow(width) - 1;
            let mid = low + (high - low) / 2;
            let chunk = mid / BASE_TO_10 * BASE_TO_10;
            let shift = mid >> 59 << 59;
            for num in [
                low,
                chunk - 1,
                chunk,
                chunk + 1,
                shift - 1,
                shift,
                shift + 1,
                high,
            ] {
                let mut buf = [0; 22];
                let len = encode_bytes(num, &mut buf[..width as usize]).unwrap();
                assert_eq!(len, width as usize);
                assert_eq!(decode(&buf[..len]), Ok(num));
            }
        }
    }

    #[test]
    fn test_encode_exact_and_short_buffers() {
        let mut scratch = Buffer::new();
        for alternative in [false, true] {
            let alphabet = if alternative {
                b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
            } else {
                b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
            };
            let encoder = if alternative {
                encode_alternative_bytes::<u128>
            } else {
                encode_bytes::<u128>
            };
            for boundary in (0..=21).map(|p| 62_u128.pow(p)).chain([
                u64::MAX as u128,
                u64::MAX as u128 + 1,
                u128::MAX - 1,
            ]) {
                for num in [boundary - 1, boundary, boundary + 1] {
                    // Independent digit-at-a-time reference, including zero.
                    let mut expected = [0; 22];
                    let mut start = expected.len();
                    let mut remaining = num;
                    loop {
                        start -= 1;
                        expected[start] = alphabet[(remaining % 62) as usize];
                        remaining /= 62;
                        if remaining == 0 {
                            break;
                        }
                    }
                    let expected = &expected[start..];
                    let formatted = if alternative {
                        scratch.format_alternative(num)
                    } else {
                        scratch.format(num)
                    };
                    assert_eq!(formatted.as_bytes(), expected);
                    for capacity in [expected.len() - 1, expected.len(), 22] {
                        let mut buf = [0xa5; 24];
                        let result = encoder(num, &mut buf[1..1 + capacity]);
                        if capacity < expected.len() {
                            assert_eq!(result, Err(EncodeError::BufferTooSmall));
                            assert_eq!(buf, [0xa5; 24]);
                        } else {
                            assert_eq!(result, Ok(expected.len()));
                            assert_eq!(&buf[1..1 + expected.len()], expected);
                            assert_eq!(buf[0], 0xa5);
                            assert!(buf[1 + expected.len()..].iter().all(|&ch| ch == 0xa5));
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn test_decode_first_invalid_byte_at_every_width() {
        let decoders: [fn(&[u8]) -> _; 2] =
            [|input| decode(input), |input| decode_alternative(input)];
        for decoder in decoders {
            assert_eq!(decoder(&[b'0'; 25]), Ok(0));
            for width in 1..=22 {
                for index in 0..width {
                    let mut input = [b'1'; 24];
                    input[..2].fill(b'0');
                    input[width + 1] = b'!';
                    input[index + 2] = 0xff;
                    assert_eq!(
                        decoder(&input[..width + 2]),
                        Err(DecodeError::InvalidBase62Byte(0xff, index + 2))
                    );
                }
            }
        }
    }

    #[test]
    fn test_decode_invalid_bytes_and_overflow_precedence() {
        let decoders: [fn(&[u8]) -> _; 2] =
            [|input| decode(input), |input| decode_alternative(input)];
        for decoder in decoders {
            for byte in 0..=255_u8 {
                if byte.is_ascii_alphanumeric() {
                    continue;
                }
                // Exercise chunk boundaries and indexes after leading zeroes.
                for index in [0, 1, 9, 10, 19, 20, 21] {
                    let mut input = [b'0'; 24];
                    input[2] = b'1';
                    input[2 + index] = byte;
                    assert_eq!(
                        decoder(&input),
                        Err(DecodeError::InvalidBase62Byte(byte, 2 + index))
                    );
                }
            }

            // Length overflow precedes validation; first-chunk validation
            // precedes weighted overflow, which precedes later validation.
            let mut input = [b'0'; 23];
            input[0] = b'!';
            assert_eq!(
                decoder(&input[..22]),
                Err(DecodeError::InvalidBase62Byte(b'!', 0))
            );
            assert_eq!(decoder(&input), Err(DecodeError::ArithmeticOverflow));
            assert_eq!(
                decoder(b"zzzzzzzzz!000000000000"),
                Err(DecodeError::InvalidBase62Byte(b'!', 9))
            );
            assert_eq!(
                decoder(b"zzzzzzzzzz!00000000000"),
                Err(DecodeError::ArithmeticOverflow)
            );
        }
        assert_eq!(
            decode(b"7n42DGM5Tf!00000000000"),
            Err(DecodeError::InvalidBase62Byte(b'!', 10))
        );
        assert_eq!(
            decode(b"7n42DGM5Tg!00000000000"),
            Err(DecodeError::ArithmeticOverflow)
        );
        // The first weighted chunk fits, so a later invalid byte still wins
        // over overflow from the final addition.
        assert_eq!(
            decode(b"7n42DGM5Tflk9n8mt7Fhc!"),
            Err(DecodeError::InvalidBase62Byte(b'!', 21))
        );
        assert_eq!(
            decode(b"7n42DGM5Tflk9n8mt7Fhc8"),
            Err(DecodeError::ArithmeticOverflow)
        );
        assert_eq!(
            decode_alternative(b"7N42dgm5tFLK9N8MT7fHC!"),
            Err(DecodeError::InvalidBase62Byte(b'!', 21))
        );
        assert_eq!(
            decode_alternative(b"7N42dgm5tFLK9N8MT7fHC8"),
            Err(DecodeError::ArithmeticOverflow)
        );
    }

    #[test]
    fn test_decode_invalid_char() {
        assert_eq!(decode(b"!"), Err(DecodeError::InvalidBase62Byte(b'!', 0)));
    }

    #[test]
    fn test_decode_alternative_empty_input() {
        assert_eq!(decode_alternative([]), Err(DecodeError::EmptyInput));
    }

    #[test]
    fn test_decode_alternative_overflow() {
        let long_input = [b'1'; 23];
        assert_eq!(
            decode_alternative(long_input),
            Err(DecodeError::ArithmeticOverflow)
        );
    }

    #[test]
    fn test_decode_alternative_invalid_char() {
        assert_eq!(
            decode_alternative(b"!"),
            Err(DecodeError::InvalidBase62Byte(b'!', 0))
        );
    }

    #[test]
    fn test_encode_bytes() {
        let mut buf = [0; 22];

        // Test numeric type boundaries
        assert!(encode_bytes(u128::MAX, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"7n42DGM5Tflk9n8mt7Fhc7"));
        buf.fill(0);

        assert!(encode_bytes(u64::MAX as u128 + 1, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"LygHa16AHYG"));
        buf.fill(0);

        assert!(encode_bytes(u64::MAX, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"LygHa16AHYF"));
        buf.fill(0);

        assert!(encode_bytes(0_u8, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"0"));
        buf.fill(0);

        #[cfg(feature = "alloc")]
        {
            use alloc::string::String;
            // Test base62 length-change boundaries
            let mut power = 1_u128;
            let mut power_minus_one_str = String::with_capacity(21);
            let mut power_str = String::with_capacity(22);
            power_str.push('1');
            for _ in 1..22 {
                power *= BASE as u128;
                power_minus_one_str.push('z');
                power_str.push('0');

                assert!(encode_bytes(power - 1, &mut buf).is_ok());
                assert!(&buf[..].starts_with(power_minus_one_str.as_bytes()));
                buf.fill(0);

                assert!(encode_bytes(power, &mut buf).is_ok());
                assert!(&buf[..].starts_with(power_str.as_bytes()));
                buf.fill(0);
            }
        }

        // Test cases that failed due to earlier bugs
        assert!(encode_bytes(691337691337_u64, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"CAcoUun"));
        buf.fill(0);

        assert!(encode_bytes(92202686130861137968548313400401640448_u128, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"26tF05fvSIgh0000000000"));
    }

    #[test]
    fn test_encode_alternative_bytes() {
        let mut buf = [0; 22];

        // Test numeric type boundaries
        assert!(encode_alternative_bytes(u128::MAX, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"7N42dgm5tFLK9N8MT7fHC7"));
        buf.fill(0);

        assert!(encode_alternative_bytes(u64::MAX as u128 + 1, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"lYGhA16ahyg"));
        buf.fill(0);

        assert!(encode_alternative_bytes(u64::MAX, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"lYGhA16ahyf"));
        buf.fill(0);

        assert!(encode_alternative_bytes(0_u8, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"0"));
        buf.fill(0);

        #[cfg(feature = "alloc")]
        {
            use alloc::string::String;
            // Test base62 length-change boundaries
            let mut power = 1_u128;
            let mut power_minus_one_str = String::with_capacity(21);
            let mut power_str = String::with_capacity(22);
            power_str.push('1');
            for _ in 1..22 {
                power *= BASE as u128;
                power_minus_one_str.push('Z');
                power_str.push('0');

                assert!(encode_alternative_bytes(power - 1, &mut buf).is_ok());
                assert!(&buf[..].starts_with(power_minus_one_str.as_bytes()));
                buf.fill(0);

                assert!(encode_alternative_bytes(power, &mut buf).is_ok());
                assert!(&buf[..].starts_with(power_str.as_bytes()));
                buf.fill(0);
            }
        }

        // Test cases that failed due to earlier bugs
        assert!(encode_alternative_bytes(691337691337_u64, &mut buf).is_ok());
        assert!(&buf[..].starts_with(b"caCOuUN"));
        buf.fill(0);

        assert!(
            encode_alternative_bytes(92202686130861137968548313400401640448_u128, &mut buf).is_ok()
        );
        assert!(&buf[..].starts_with(b"26Tf05FVsiGH0000000000"));
    }

    #[test]
    fn test_decode() {
        // Test leading zeroes handling
        assert_eq!(
            decode("00001000000000000000000000"),
            Ok((BASE as u128).pow(21))
        );

        // Test numeric type boundaries
        assert_eq!(decode("7n42DGM5Tflk9n8mt7Fhc7"), Ok(u128::MAX));
        assert_eq!(decode("LygHa16AHYG"), Ok(u64::MAX as u128 + 1));
        assert_eq!(decode("LygHa16AHYF"), Ok(u64::MAX as u128));
        assert_eq!(decode("0"), Ok(0));

        #[cfg(feature = "alloc")]
        {
            use alloc::string::String;
            // Test base62 length-change boundaries
            let mut power = 1_u128;
            let mut power_minus_one_str = String::with_capacity(21);
            let mut power_str = String::with_capacity(22);
            power_str.push('1');
            for _ in 1..22 {
                power *= BASE as u128;
                power_minus_one_str.push('z');
                power_str.push('0');

                assert_eq!(decode(&power_minus_one_str), Ok(power - 1));
                assert_eq!(decode(&power_str), Ok(power));
            }
        }

        // Test cases that failed due to earlier bugs
        assert_eq!(decode("CAcoUun"), Ok(691337691337));
        assert_eq!(
            decode("26tF05fvSIgh0000000000"),
            Ok(92202686130861137968548313400401640448)
        );
    }

    #[test]
    fn test_decode_alternative() {
        // Test leading zeroes handling
        assert_eq!(
            decode_alternative("00001000000000000000000000"),
            Ok((BASE as u128).pow(21))
        );

        // Test numeric type boundaries
        assert_eq!(decode_alternative("7N42dgm5tFLK9N8MT7fHC7"), Ok(u128::MAX));
        assert_eq!(decode_alternative("lYGhA16ahyg"), Ok(u64::MAX as u128 + 1));
        assert_eq!(decode_alternative("lYGhA16ahyf"), Ok(u64::MAX as u128));
        assert_eq!(decode_alternative("0"), Ok(0));

        #[cfg(feature = "alloc")]
        {
            use alloc::string::String;
            // Test base62 length-change boundaries
            let mut power = 1_u128;
            let mut power_minus_one_str = String::with_capacity(21);
            let mut power_str = String::with_capacity(22);
            power_str.push('1');
            for _ in 1..22 {
                power *= BASE as u128;
                power_minus_one_str.push('Z');
                power_str.push('0');

                assert_eq!(decode_alternative(&power_minus_one_str), Ok(power - 1));
                assert_eq!(decode_alternative(&power_str), Ok(power));
            }
        }

        // Test cases that failed due to earlier bugs
        assert_eq!(decode_alternative("caCOuUN"), Ok(691337691337));
        assert_eq!(
            decode_alternative("26Tf05FVsiGH0000000000"),
            Ok(92202686130861137968548313400401640448)
        );
    }

    // Tests requiring alloc
    #[cfg(feature = "alloc")]
    mod alloc_tests {
        use super::*;
        use alloc::{format, string::ToString};

        #[test]
        fn test_encode() {
            // Test numeric type boundaries
            assert_eq!(encode(u128::MAX), "7n42DGM5Tflk9n8mt7Fhc7");
            assert_eq!(encode(u64::MAX as u128 + 1), "LygHa16AHYG");
            assert_eq!(encode(u64::MAX), "LygHa16AHYF");
            assert_eq!(encode(0_u8), "0");

            // Test base62 length-change boundaries
            let mut power = 1_u128;
            let mut power_minus_one_str = String::with_capacity(21);
            let mut power_str = String::with_capacity(22);
            power_str.push('1');
            for _ in 1..22 {
                power *= BASE as u128;
                power_minus_one_str.push('z');
                power_str.push('0');

                assert_eq!(encode(power - 1), power_minus_one_str);
                assert_eq!(encode(power), power_str);
            }
        }

        #[test]
        fn test_encode_buf() {
            let mut buf = String::new();

            // Test append functionality
            buf.push_str("Base62: ");
            encode_buf(10622433094_u64, &mut buf);
            assert_eq!(buf, "Base62: Base62");
            buf.clear();

            // Test numeric type boundaries
            encode_buf(u128::MAX, &mut buf);
            assert_eq!(buf, "7n42DGM5Tflk9n8mt7Fhc7");
            buf.clear();
        }

        #[test]
        fn test_encode_alternative() {
            assert_eq!(encode_alternative(u128::MAX), "7N42dgm5tFLK9N8MT7fHC7");
            assert_eq!(encode_alternative(u64::MAX as u128 + 1), "lYGhA16ahyg");
            assert_eq!(encode_alternative(u64::MAX), "lYGhA16ahyf");
            assert_eq!(encode_alternative(0_u8), "0");
        }

        #[test]
        fn test_encode_alternative_buf() {
            let mut buf = String::new();
            buf.push_str("Base62: ");
            encode_alternative_buf(34051405518_u64, &mut buf);
            assert_eq!(buf, "Base62: Base62");
        }

        #[test]
        fn test_fmt_basics() {
            assert_eq!(encode_fmt(1337u32).to_string(), "LZ");
            assert_eq!(encode_fmt(0u32).to_string(), "0");
            assert_eq!(encode_fmt(u128::MAX).to_string(), "7n42DGM5Tflk9n8mt7Fhc7");
        }

        #[test]
        fn test_fmt_padding() {
            assert_eq!(
                format!("{:0>22}", encode_fmt(1337u32)),
                "00000000000000000000LZ"
            );
            assert_eq!(
                format!("{:0>22}", encode_fmt(0u32)),
                "0000000000000000000000"
            );
        }

        #[test]
        fn test_fmt_alternative_basics() {
            assert_eq!(encode_fmt_alt(1337u32).to_string(), "lz");
            assert_eq!(encode_fmt_alt(0u32).to_string(), "0");
            assert_eq!(
                encode_fmt_alt(u128::MAX).to_string(),
                "7N42dgm5tFLK9N8MT7fHC7"
            );
        }

        #[test]
        fn test_fmt_alternative_padding() {
            assert_eq!(
                format!("{:0>22}", encode_fmt_alt(1337u32)),
                "00000000000000000000lz"
            );
            assert_eq!(
                format!("{:0>22}", encode_fmt_alt(0u32)),
                "0000000000000000000000"
            );
        }

        #[test]
        fn test_fmt_alignment() {
            let num = 1337u32;
            assert_eq!(format!("{:<5}", encode_fmt(num)), "LZ   ");
            assert_eq!(format!("{:>5}", encode_fmt(num)), "   LZ");
            assert_eq!(format!("{:^5}", encode_fmt(num)), " LZ  ");
        }

        #[test]
        fn test_fmt_with_prefix() {
            assert_eq!(format!("base62: {}", encode_fmt(1337u32)), "base62: LZ");
            assert_eq!(format!("base62: {}", encode_fmt_alt(1337u32)), "base62: lz");
        }
    }

    // Tests requiring std
    #[cfg(feature = "std")]
    mod std_tests {
        use super::*;

        #[test]
        fn test_encode_io() {
            let mut output = Vec::new();
            encode_io(1337_u32, &mut output).unwrap();
            assert_eq!(output, b"LZ");
            output.clear();

            encode_io(0_u8, &mut output).unwrap();
            assert_eq!(output, b"0");
        }

        #[test]
        fn test_encode_alternative_io() {
            let mut output = Vec::new();
            encode_alternative_io(1337_u32, &mut output).unwrap();
            assert_eq!(output, b"lz");
            output.clear();

            encode_alternative_io(0_u8, &mut output).unwrap();
            assert_eq!(output, b"0");

            // Test numeric type boundaries
            output.clear();
            encode_alternative_io(u128::MAX, &mut output).unwrap();
            assert_eq!(output, b"7N42dgm5tFLK9N8MT7fHC7");

            output.clear();
            encode_alternative_io(u64::MAX as u128 + 1, &mut output).unwrap();
            assert_eq!(output, b"lYGhA16ahyg");
        }
    }
}
