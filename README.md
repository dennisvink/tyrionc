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
../tyrion/compiler/build_native_packages.sh

./build/tyrionc \
  --selfhost-cli ../tyrion/tyrionc.ty \
  --build \
  ../tyrion/tyrionc.ty \
  --out ../tyrion/build/c1 \
  --ext-dir ../tyrion/extensions
```

## Repository layout

- `src/` and `include/` contain the C bootstrap compiler.
- `tyrionc.ty` and `compiler/` contain archived seed compiler sources for
  historical recovery reference. The production recovery path always executes
  the current compiler source in the adjacent `tyrion` repository.
- `examples/` contains Tyrion programs and extension examples.

## License

Copyright (c) 2026 [Dennis Vink](https://drvink.com/).

Licensed under the [MIT License](LICENSE).
