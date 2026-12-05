import OMAReductions.R_mo_337981_R2

/-!
# Splitting coprime divisor-variance pairs by primality

Cross-multiplying by the strictly positive divisor variances removes division,
and splitting `¬ (m.Prime ∧ n.Prime)` separates the symmetric prime-composite
case from the case where both numbers are composite.
-/

namespace OMA.R_mo_337981_R2_H1_R1

open OMA.S_mo_337981 OMA.R_mo_337981_R2

/-- Prime-composite coprime pairs: a prime and a coprime composite cannot share
the same ratio `n / divisorVariance n` (after clearing denominators). -/
def H1 : Prop := ∀ p c : ℕ, p.Prime → 2 ≤ c → ¬ c.Prime → p.Coprime c →
  (p : ℚ) * divisorVariance c ≠ (c : ℚ) * divisorVariance p

/-- Composite-composite coprime pairs: two distinct coprime composite numbers
cannot satisfy `(m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m`. -/
def H2 : Prop := ∀ m n : ℕ, 2 ≤ m → m < n → m.Coprime n → ¬ m.Prime → ¬ n.Prime →
  (m : ℚ) * divisorVariance n ≠ (n : ℚ) * divisorVariance m

theorem main : H1 → H2 → OMA.R_mo_337981_R2.H1 := by
  intro h1 h2 m n hm hlt hc hnp eq
  have cross : (m : ℚ) * divisorVariance n = (n : ℚ) * divisorVariance m :=
    (div_eq_div_iff (variance_pos (by omega)).ne' (variance_pos (by omega)).ne').mp eq
  by_cases hmp : m.Prime <;> by_cases hnp' : n.Prime
  · exact hnp ⟨hmp, hnp'⟩
  · exact h1 m n hmp (by omega) hnp' hc cross
  · exact h1 n m hnp' hm hmp hc.symm cross.symm
  · exact h2 m n hm hlt hc hmp hnp' cross

end OMA.R_mo_337981_R2_H1_R1
