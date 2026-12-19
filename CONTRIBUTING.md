# Contributing to Kakin

## The merge rule

A pull request is merged when it passes both filters.

### 1. Continuous integration

CI checks that:

1. the library builds with `lake build --wfail`, so no warnings, which also rules out `sorry`;
2. no file uses `set_option`;
3. every declaration of the library depends only on `propext`, `Classical.choice` and
   `Quot.sound` (`scripts/CheckAxioms.lean`), so there is no `sorry` and no new `axiom`.

### 2. AI review

A pull request that passes CI is reviewed by an AI reviewer (Claude or Antigravity), which approves
it or asks for changes. The review checks that:

1. **Every statement says exactly what its name and docstring say, and nothing else.** A theorem
   named or described as a general result is not stated for a special case, and a special case is
   not presented as the general result.
2. **No hypothesis empties the statement.** The hypotheses can be satisfied together; a theorem
   whose hypotheses are contradictory, or that holds for a trivial reason the docstring does not
   say, is rejected.
3. **Every definition is the one in its cited source.** A definition that models a mathematical or
   physical object agrees with the article, book or formalized library it cites, including its
   conventions (signs, normalizations, units).
4. **The physics is sound.** A result presented as a statement about a physical system follows from
   the cited model, and the docstring does not claim more about the physical system than the
   theorem proves.
5. **Sources are real and checked.** Every citation names a source that exists, and the cited
   section, equation or page says what the docstring attributes to it.

The reviewer writes its verdict as a review on the pull request, with one finding per problem. A
pull request whose findings are all resolved is merged.

## Files

- Every Lean file starts with the Apache 2.0 copyright header (see `Kakin/Basic.lean`) and uses
  Lean's module system (`module`, `public import`), as Mathlib does.
- Every new module is imported from `Kakin.lean`.
- Every file has a module docstring (`/-! ... -/`) that says what it contains.

## Bringing material from other libraries

Material from Mathlib, Physlib, PhyslibAlpha, Tau Ceti or any other library may be brought here if
its license is Apache 2.0 or compatible with it. In the file that receives it:

- keep the original copyright line and add your own below it;
- name the source in the module docstring, with a link to the file or pull request it comes from.

## Sources

Lean certifies that a theorem follows from its definitions. It does not certify that a definition
is the right model of a physical system. A definition that models physics names its source in the
docstring: an article, a book, or a formalized library.
