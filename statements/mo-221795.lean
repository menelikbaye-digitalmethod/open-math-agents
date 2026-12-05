import Mathlib

/-!
# Finite rank ring

Source: https://mathoverflow.net/questions/221795
Credit: @marcusbuffett

The question: let `R` be a ring of finite rank. Is it true that for all primes `p` large enough
the module `Der_ℤ(R/pR)` is `{0}`? Here `Der_ℤ(R)` is the set of linear operators `D : R → R`
with `D(ab) = a D(b) + b D(a)` for all `a, b`.

The source works with commutative rings whose additive group is free of finite rank `n` (it uses
that every element satisfies an integer polynomial of degree at most `n`). We read
`ring of finite rank` as a commutative ring that is a free `ℤ`-module of finite rank, and
`Der_ℤ(R/pR)` as Mathlib's `Derivation ℤ (R ⧸ pR) (R ⧸ pR)`, where `pR` is the ideal generated
by `p`.

`main` states that the answer is yes.
-/

namespace OMA.S_mo_221795

theorem main :
    ∀ (R : Type) [CommRing R] [Module.Free ℤ R] [Module.Finite ℤ R],
      ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p →
        ∀ D : Derivation ℤ (R ⧸ Ideal.span {(p : R)}) (R ⧸ Ideal.span {(p : R)}), D = 0 := by
  sorry

end OMA.S_mo_221795
