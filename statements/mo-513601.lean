import Mathlib

/-!
# Smallest symmetric group containing every group of order `p^n`

Source: https://mathoverflow.net/questions/513601 (asked by Stanley Yao Xiao)

Let `q = p^n` with `p` a prime, and let `f(q)` be the smallest positive integer `m` such that
every group `G` of order `q` embeds into the symmetric group `𝔖_m`. Cayley's theorem gives
`f(q) ≤ q`. The question asks: does `f(q) = q` for all `q` sufficiently large?

Formalization notes:
* `f q` is the infimum of the set of `m` such that every group `G` (in `Type`) with
  `Nat.card G = q` admits an injective group homomorphism into `Equiv.Perm (Fin m)`.
  The question asks for the smallest positive such `m`; for `q ≥ 2` the value `m = 0` never
  qualifies, so this agrees with the infimum in the range considered.
* `main` states: there is `N` such that `f (p^n) = p^n` for every prime `p` and every `n`
  with `p^n ≥ N`.
-/

namespace OMA.S_mo_513601

/-- The least `m` such that every group of order `q` embeds into `𝔖_m`. -/
noncomputable def f (q : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (G : Type) [Group G], Nat.card G = q →
    ∃ φ : G →* Equiv.Perm (Fin m), Function.Injective φ}

/-- For all sufficiently large prime powers `q = p^n`, one has `f(q) = q`. -/
theorem main : ∃ N : ℕ, ∀ p n : ℕ, p.Prime → N ≤ p ^ n → f (p ^ n) = p ^ n := by
  sorry

end OMA.S_mo_513601
