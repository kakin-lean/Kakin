# Kakin

Kakin is a Lean 4 library of formalized mathematics and mathematical physics, built on
[Mathlib](https://github.com/leanprover-community/mathlib4).

A contribution is merged when it passes two filters:

1. **It compiles cleanly.** It builds with no warnings, contains no `sorry`, introduces no `axiom`,
   uses no `set_option`, and its declarations depend only on Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`). Continuous integration checks this on every pull
   request.
2. **It says exactly what it claims.** An AI review (Claude or Antigravity) approves that every
   statement means what its name, docstring and cited source say, and nothing else, and that it
   rests on sound mathematics or physics. Compiling proves that a theorem follows from its
   definitions; the review checks that the definitions and the statement are the right ones.

Physics is welcome. Material that already exists in Mathlib,
[Physlib](https://github.com/leanprover-community/physlib), PhyslibAlpha or
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) can be brought here, with attribution, and
built upon. Lean certifies that each theorem follows from its definitions; a definition that models
a physical system should cite where that model comes from.

## Using Kakin

Add it to the `lakefile.toml` of your project:

```toml
[[require]]
name = "Kakin"
git = "https://github.com/kakin-lean/Kakin"
rev = "main"
```

Kakin follows Mathlib's `master` branch: the exact commit it builds against is pinned in
`lake-manifest.json`, and a weekly workflow moves it forward after building the whole library and
checking its axioms.

## Building

```sh
lake exe cache get   # download Mathlib's compiled files
lake build --wfail
lake env lean --run scripts/CheckAxioms.lean
```

## Contributing

See [CONTRIBUTING.md](CONTRIBUTING.md).

## License

Apache 2.0, as Mathlib, Physlib and Tau Ceti. See [LICENSE](LICENSE).
