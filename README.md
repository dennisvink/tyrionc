# tyrionc

`tyrionc` is the C bootstrap compiler for
[Tyrion](https://github.com/dennisvink/tyrion).

## Build

```sh
git clone https://github.com/dennisvink/tyrionc.git
cd tyrionc
make
./build/tyrionc --version
```

## Bootstrap Tyrion

Place the Tyrion source repository next to this repository, then run:

```sh
./build/tyrionc \
  --exec-call ../tyrion/tyrionc.ty \
  build_native \
  ../tyrion/tyrionc.ty \
  ../tyrion/build/c1
```

## Repository layout

- `src/` and `include/` contain the C bootstrap compiler.
- `tyrionc.ty` and `compiler/` contain the archived seed compiler sources.
- `examples/` contains Tyrion programs and extension examples.

## License

Copyright (c) 2026 [Dennis Vink](https://drvink.com/).

Licensed under the [MIT License](LICENSE).
