# base62

A fast, zero-dependency base62 encoder/decoder library for Rust, typically used in URL shorteners. It supports both standard [0-9A-Za-z] and alternative [0-9a-zA-Z] variants.

[![Build status](https://github.com/fbernier/base62/workflows/ci/badge.svg)](https://github.com/fbernier/base62/actions)
[![Crates.io](https://img.shields.io/crates/v/base62.svg)](https://crates.io/crates/base62)
[![Docs](https://docs.rs/base62/badge.svg)](https://docs.rs/base62)

## Features

- `no_std` compatible with optional `alloc` and `std` support
- Encodes integers up to `u128`
- Zero-copy decoding
- Efficient string handling
- Two encoding variants:
  - Standard [0-9A-Za-z]
  - Alternative [0-9a-zA-Z]

## Usage

Add this to your `Cargo.toml`:
```toml
[dependencies]
base62 = "2"
```

### Basic Example

```rust
use base62;

// Encoding
let encoded = base62::encode(1234567890);
assert_eq!(encoded, "1LY7VK");

// Decoding
let decoded = base62::decode("1LY7VK").unwrap();
assert_eq!(decoded, 1234567890);
```

### No-std Usage

Use `Buffer` for a borrowed string without allocation. It works with or without default features.
For the fastest path on `u32` and `u64`, pass the integer directly rather than widening it to `u128`:

```rust
let mut buf = base62::Buffer::new();
assert_eq!(buf.format(1337_u64), "LZ");
assert_eq!(buf.format_alternative(1337_u64), "lz");
```

Use `encode_bytes` to write into your own byte slice:

```rust
#![no_std]
use base62;

// Encode into a fixed buffer
let mut buf = [0u8; 22];  // Maximum size needed for u128
let len = base62::encode_bytes(1234567890, &mut buf).unwrap();
assert_eq!(&buf[..len], b"1LY7VK");

// Decode from bytes
let decoded = base62::decode(&buf[..len]).unwrap();
assert_eq!(decoded, 1234567890);
```

## Feature Flags

- `alloc`: Enables String allocation support (enabled by default)
- `std`: Enables std::io traits support

## Performance

The library is optimized for both encoding and decoding performance:
- Zero-copy decoding
- Efficient buffer management
- Direct string manipulation for optimal performance when appending
- Pair-at-a-time encoding, with fixed-width chunks for larger integers
- Byte-indexed decoding tables and a short-input path without wide arithmetic
- Separate encoding and decoding tables, so decode-only binaries can discard encoding tables

### Comparing performance

The `by_digits` Criterion group measures both alphabets at every width from 1 to
22 digits, plus mixed-length inputs. `encode` measures `encode_bytes` and `buffer`
measures `Buffer::format` (or their alternative-alphabet equivalents), both consuming
the written byte slice. Each iteration processes 128 seeded,
precomputed inputs. Criterion reports time per 128-value batch and throughput in
values per second; divide the batch time by 128 to obtain time per value.
Random-number generation, allocation, and input destruction are outside these
core-operation timings.

The independently seeded `by_type` group compares the same encoders with `u32`
and `u64` inputs. It draws widths uniformly (1–6 and 1–11 digits respectively),
then samples a value within the chosen width and the integer type's range.
Regenerate baselines when the inputs, their memory layout, or measured operations change.

Record a baseline before changing the implementation, then compare against it:

```sh
cargo +stable bench --bench base62 -- 'by_digits|by_type' --save-baseline before
# After changing the implementation:
cargo +stable bench --bench base62 -- 'by_digits|by_type' --baseline before
```

Use the same compiler, build flags, and CPU affinity for both runs, without other
CPU-intensive jobs. On Linux, `taskset -c <cpu>` pins the command to one logical CPU.
The existing `encode` and `decode` groups also cover allocation and fixed inputs.

## License

Licensed under the MIT license. See LICENSE for details.
