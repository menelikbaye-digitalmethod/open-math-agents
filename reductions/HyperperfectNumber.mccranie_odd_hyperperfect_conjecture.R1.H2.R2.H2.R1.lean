import OMAReductions.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2

/-!
# Reduction HyperperfectNumber.mccranie_odd_hyperperfect_conjecture.R1.H2.R2.H2.R1: exponent split

The parent excludes a higher Euler factor `p^(4a+5)` obtained by dividing out the
geometric sum, for a prime `p ≡ 1 (mod 4)`. The exponent `4a+5` leaves two
families: the special exponent `5` (a = 0, H1) and the exponents at least `9`
(a ≥ 1, H2).
-/

-- Credit: @josephabickel

namespace OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1

open ArithmeticFunction

/-- The special exponent `5`. -/
def H1 : Prop :=
  ∀ m k p : ℕ, 10000 ≤ m → 3 ≤ m.primeFactors.card →
    Odd k → 1 < k → k < m.minFac → k < p → p.Prime → p % 4 = 1 → m.Coprime p →
    ∀ s d w c : ℕ, s = k * sigma 1 (m ^ 2) →
      d = (k + 1) * m ^ 2 - s → w = s - (p - 1) * d → c = s + (k - 1) * (p - 1) →
      0 < d → 0 < w → w ∣ c → c / w ≠ p ^ 5

/-- Exponents `4a+5` for `a ≥ 1`. -/
def H2 : Prop :=
  ∀ m k p : ℕ, 10000 ≤ m → 3 ≤ m.primeFactors.card →
    Odd k → 1 < k → k < m.minFac → k < p → p.Prime → p % 4 = 1 → m.Coprime p →
    ∀ s d w c : ℕ, s = k * sigma 1 (m ^ 2) →
      d = (k + 1) * m ^ 2 - s → w = s - (p - 1) * d → c = s + (k - 1) * (p - 1) →
      0 < d → 0 < w → w ∣ c → ¬ ∃ a : ℕ, 1 ≤ a ∧ c / w = p ^ (4 * a + 5)

theorem main :
    H1 → H2 → OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 m k p hm hω hk hk1 hkmin hkp hp hp4 hcop
  dsimp only
  intro hposd hposw hdvd hex
  obtain ⟨a, ha⟩ := hex
  set s := k * sigma 1 (m ^ 2)
  set d := (k + 1) * m ^ 2 - s
  set w := s - (p - 1) * d
  set c := s + (k - 1) * (p - 1)
  have : a = 0 ∨ 1 ≤ a := by omega
  rcases this with ha0 | hge1
  · subst ha0
    exact h1 m k p hm hω hk hk1 hkmin hkp hp hp4 hcop s d w c rfl rfl rfl rfl hposd hposw hdvd ha
  · exact h2 m k p hm hω hk hk1 hkmin hkp hp hp4 hcop s d w c rfl rfl rfl rfl hposd hposw hdvd
      ⟨a, hge1, ha⟩

end OMA.R_HyperperfectNumber_mccranie_odd_hyperperfect_conjecture_R1_H2_R2_H2_R1
