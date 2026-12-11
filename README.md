# PadovaLeanCourse

An introductory course on formalizing mathematics in Lean.

[Course syllabus](syllabus.pdf)

## Lecture 1 — Mathematics in Lean

Why formalize mathematics? We discuss proof checking, the Lean mathematical
library, and the connection between proofs and functions. Divisibility gives our
first examples of composing theorems. We then introduce types, propositions,
and proofs as terms of a type.

- [Slides](Lecture1/slides/lecture-one.pdf)
- [Exercises](Lecture1/Lecture1.lean)
- [Lean example from the slides](Lecture1/slides/composition.lean)
- [Slides source](Lecture1/slides/lecture-one.tex)

The eleven exercises cover injective and surjective functions, bounded functions,
limits of sequences, and images and preimages of sets. The limit exercises use
the ε–N definition directly, including the sum rule and changing finitely many terms.

## Lecture 4 — Disjunctions, negation, and proofs by cases

We begin by combining named theorems with `have`, introduce Mathlib theorems,
then search in Loogle, LeanSearch, Moogle, and LeanExplore using the sum rule
for sequence limits from Lecture 3. Search commands are followed by worked
examples of `left`,
`right`, `rcases`, `exfalso`, `contradiction`, `by_cases`, `by_contra`, `push Not`
(formerly `push_neg`), and `contrapose!`.
The named exercises reuse earlier results and include three theorem-search checkpoints.

- [Exercises](Lecture4/Lecture4.lean) — 15 main exercises and 15 bonuses.

## Working with the Lean files

Follow the [Lean community setup guide](https://leanprover-community.github.io/get_started.html)
to install Lean and VS Code with the Lean 4 extension.

Follow the [Git guide](<git guide.md>) to fork and clone the repository,
configure your remotes, create branches, and submit the pull-request homework.

Open the whole cloned folder in VS Code. In a terminal in that folder, run:

```sh
lake exe cache get
lake build
```

The first setup downloads the precompiled dependencies used by the lecture
files. Later runs check and reuse the local build.

## Useful links

- [Lean installation instructions](https://lean-lang.org/install/)
- [Lean playground: empty editor](https://live.lean-lang.org/#code=)
- [Lecture 1 playground](https://live.lean-lang.org/#codez=JYWwDg9gTgLgBAWQIYwBYBtgCMB0AhJAZ2AGMcAlAUyXXyNIChRJZEUNscBBdAc0qxQkOAPJQAJpSg4A4lAgBXMNyyEm4aPGRpMuACIphAZUowcASRBJ%2BDBgHoAtAEIGAYldwAjDjgBhCBrEMMAQAHZwEABmcMChAFaUJMEAbpRwkQqhSSGhagwAMqbpADRwvHAAXHCAuIRwgEmENXBYabEJ2ak%2BAAryqXBoKGVwgBhE6TGEMfGJKZQ4DA52tvbObh4ATD7%2BgcDBYRHRhApQbdPpmdlheYXwkaXlVbUNtc1wB0dTwB1w3RC9%2FfDlI2iwHGr2OHxmcwWtkcLnccAAzD4jAoQHsmopQpJxKcsjtcrYriVBvd6o1nlgMViuj00n8%2Bqg0hlcTk4AAPOCAMsJ0gAKVkASjgAGoyryBcD0ZkqZDFjCVnAACw%2BLgvGBQUjwWKUACOCho2wAnnAwFJiIQYONQtQoHAkEaILEYASijdiY1Hk00iQwsFQgpFOMBrbIA6bXBABBENSRSkghEZ3KQAoAPCKE7Nvr9UAM0FI0pRWcDzXBAC3AcAAfHAAAwvBQkVD0gaRUVwZO8JuRaBwSipKCG9kR6oMADu2zrAB92YAkIhto%2Bbxdm8xlyzhAFYfJZrGkojbwg6Te8wk7rpU3Y0kJi4OgikZSgAVD3V1SmcZb6ppmn167coxwQCURHAbwKgBhRDyRgCn%2BjYAfOUJLLCHgAGxrlY%2FBomeEwwHu5zhJKUjbhMYK9EymGHqMJLus8rTvL0Z7Ype8DXv%2B94HI%2BhYvm%2BPy0pmn7fn%2BAFwAAvCBYE8pB0rQkuHgAOzUpQoAbihO6hOhUCxkRBTOseDynuetFwAAqqUABqjEKMxz7RK%2BDDphxDaAN4EACd3K6b%2BcAGQKAmRPZjlCR5DmuVBi6wXAAAciFyVutqZDkxHRKRWk0Vet7GaZaIWVZH4gXAgBURP%2BbmCVlwl8v5QA)
- [Lean games](https://adam.math.hhu.de/) — Natural Number Game and other interactive introductions.
- [Mathematics in Lean](https://leanprover-community.github.io/mathematics_in_lean/) — textbook and exercises.
- [Imperial's introductory logic exercises](https://github.com/FormalMathematicsLab/ICL_Course_FormalMathematics_2024/blob/main/FormalisingMathematics2024/Section01logic/Sheet1.lean)
