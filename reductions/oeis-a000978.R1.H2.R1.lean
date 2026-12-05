import OMAReductions.R_oeis_a000978_R1

namespace OMA.R_oeis_a000978_R1_H2_R1

open OMA.S_oeis_a000978

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → 3 < p → S (W p) (p - 1) = S (W p) 0 → (W p).Prime)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (a 1 = 3 ∧ ∀ n : ℕ, 0 < n → IsLeast {k : ℕ | 3 ≤ k ∧ Odd k ∧ (W (a n)).minFac < (W k).minFac} (a (n + 1)))

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a000978_R1_H2_R1
