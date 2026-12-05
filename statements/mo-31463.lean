import Mathlib

/-!
# How much can we say about the number of nilpotents in a finite local commutative ring?

Source: https://mathoverflow.net/questions/31463
Credit: @marcusbuffett

Question (MathOverflow 31463). In a finite local commutative ring every element is a unit or
nilpotent, and the ring has prime power order. "Given a prime power `p^k` and a positive integer
`n < p^k`, under what conditions on `p, k, n` does there exist a local ring `R` with `|R| = p^k`
and `n` nilpotents?"

`main` states the answer: such a ring exists if and only if `n = p^(k-f)` for some divisor
`f ≥ 1` of `k`. (Here `p^f` is the size of the residue field; the nilpotents form the maximal
ideal, whose size is a power of `p^f`. Conversely `F[ε]`-type rings `F ⋉ F^(e-1)` with
`|F| = p^f`, `k = f e`, realize every such `n`.)

Conventions:
* Rings are commutative and unital (`CommRing`), local (`IsLocalRing`) and finite (`Finite`);
  cardinalities are `Nat.card`.
* `p` is a prime and `0 < n < p^k`, as in the question.
-/

namespace OMA.S_mo_31463

open IsLocalRing

/-- A finite local commutative ring of order `p^k` with exactly `n` nilpotent elements exists if
and only if `n = p^(k-f)` for some positive divisor `f` of `k`. -/
theorem main : ∀ (p k n : ℕ), p.Prime → 0 < n → n < p ^ k →
    ((∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : Finite R),
      Nat.card R = p ^ k ∧ Nat.card {x : R // IsNilpotent x} = n) ↔
    ∃ f : ℕ, 0 < f ∧ f ∣ k ∧ n = p ^ (k - f)) := by
  sorry

end OMA.S_mo_31463
