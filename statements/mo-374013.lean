import Mathlib

/-!
# MathOverflow 374013: A small lemma in Schlessinger's criterion paper

Source: https://mathoverflow.net/questions/374013
Credit: @YevhenDiachenko0

The lemma the question asks to be proved: let `(R, m)` be a Noetherian complete local ring and
`I_1 ⊇ I_2 ⊇ ⋯` a descending chain of proper ideals with `m^n ⊆ I_n`; put `I = ⋂ I_n`. Then for
every `k : ℕ` there is `n(k)` with `I_{n(k)} ⊆ m^k + I`.

Conventions: the chain is indexed from `0`, so `I n` stands for the question's `I_{n+1}` and the
hypothesis reads `m^(n+1) ≤ I n`; complete means `IsAdicComplete m R` (complete and separated
for the `m`-adic topology); `m^k + I` is the supremum of ideals; `k` ranges over all naturals.
-/

namespace OMA.S_mo_374013

theorem main : ∀ (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] (I : ℕ → Ideal R),
    Antitone I → (∀ n, I n ≠ ⊤) → (∀ n, IsLocalRing.maximalIdeal R ^ (n + 1) ≤ I n) →
    ∀ k : ℕ, ∃ n : ℕ, I n ≤ IsLocalRing.maximalIdeal R ^ k ⊔ ⨅ j, I j := by
  sorry

end OMA.S_mo_374013
