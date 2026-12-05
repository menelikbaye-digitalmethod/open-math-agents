import Mathlib

/-!
The truncation question of Léonie Dausy, https://arxiv.org/abs/2504.17687.
For an integral restricted power series, the coefficients tend to zero
p-adically, so only finitely many monomials contribute modulo each p^k.

We use the power-series expansion of the Igusa integral in T = p^(-s).
The normalized number of roots modulo p^k is the Haar measure of the set
where the valuation is at least k. Its difference from the next such
measure is the coefficient of T^k, namely the mass of valuation exactly k.
-/

namespace OMA.S_arxiv_2504_17687

variable (p m : ℕ) [Fact p.Prime]

abbrev Coeffs := (Fin m → ℕ) → ℤ_[p]

def Restricted (a : Coeffs p m) : Prop :=
  ∀ k, (Function.support (fun i => PadicInt.toZModPow k (a i))).Finite

noncomputable def cutoff (a : Coeffs p m) (D : ℕ) : Coeffs p m :=
  fun i => if ∑ j, i j ≤ D then a i else 0

noncomputable def residueValue (a : Coeffs p m) (k : ℕ) (x : Fin m → ZMod (p^k)) :
    ZMod (p^k) := ∑ᶠ i, PadicInt.toZModPow k (a i) * ∏ j, x j ^ i j

noncomputable def rootMass (a : Coeffs p m) (k : ℕ) : ℚ :=
  (Nat.card {x : Fin m → ZMod (p^k) // residueValue p m a k x = 0} : ℚ) / p^(m*k)

noncomputable def zetaCoeff (a : Coeffs p m) (k : ℕ) : ℚ :=
  rootMass p m a k - rootMass p m a (k+1)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (a : Coeffs p m), Restricted p m a →
    ∃ N, ∀ D ≥ N, zetaCoeff p m (cutoff p m a D) = zetaCoeff p m a := by
  sorry

end OMA.S_arxiv_2504_17687
