# OEIS A400520: proof that a(n) > 0 for all n

Formal verification overview: https://alchemist2014.github.io/verification.html (no manuscript page yet)

[A400520](https://oeis.org/A400520): a(n) is the least multiplier k such that either n*k or n*k+1 is a square,
and either n*k or n*k+1 is a triangular number, or -1 if no such k exists. The entry conjectures a(n) > 0.

**The conjecture is true.** Lean 4 / Mathlib proof in `A400520.lean` (theorem `A400520.conjecture`):
for every n there is k ≥ 1 such that n*k is both a square and a triangular number.

## Proof

The pairs (x, r) = (1, 0), (3, 1), (17, 6), (99, 35), ..., given by (x, r) → (3x + 8r, x + 3r), satisfy
x² − 8r² = 1. Since x is odd, write x = 2t + 1; then t(t+1)/2 = r², so r² is both square and triangular
(r = A001109, r² = A001110).

Modulo n the step (x, r) → (3x + 8r, x + 3r) is an invertible linear map (determinant 1), so the orbit of (1, 0)
is periodic and returns to (1, 0). Hence n divides r_P for some P ≥ 1, and k = r_P²/n ≥ 1 gives n*k = r_P².

Consequence: a(n) ≤ A001110(m)/n, where m ≥ 1 is least with n | A001109(m). Equality holds for n = 1, 2, 6
among n ≤ 30.

## Verification

```
./verify.sh
```
Expected output: `'A400520.conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]` (no `sorry`).
Checked in a fresh clone on 2026-11-29. The statement is self-contained (it does not depend on an upstream
formalization); it encodes "square" as Mathlib's `IsSquare` and "triangular" as `∃ t, m = t * (t + 1) / 2`.

## Credit and provenance

Sequence and conjecture: A. Ratushnyak (OEIS, Nov 2026). Research direction: GitHub user alchemist2014.
The proof and Lean formalization were produced by an AI system, Claude Opus 5.5 (Anthropic, model id
`claude-opus-5-5`), running in Claude Code. Correctness rests on the Lean kernel check, not on the model.

License: Apache-2.0.

Lemmas from this repository are also collected in the lemma library: https://github.com/alchemist2014/open-problem-lemmas

---
Research directed by Jamar Johnson, independent researcher. ORCID: https://orcid.org/0009-0006-2122-6991 · Research website: https://alchemist2014.github.io/ · Google Scholar: https://scholar.google.com/citations?user=DAL8p6wAAAAJ
