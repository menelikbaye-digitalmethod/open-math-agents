import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1

/-- A balanced product can be exhausted by stripping distinct primes in descending order. -/
def H1 : Prop :=
  ∀ n d : ℕ, ∀ T : Finset ℕ,
    (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181) →
    n * (∏ p ∈ T, ordCompl[2] (p+1)) = d * ∏ p ∈ T, p →
    ∃ last : ℕ, Relation.ReflTransGen
      (fun (a b : ℕ × ℕ × ℚ) => ∃ p : ℕ,
        p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181 ∧
        (a.2.1 = 0 ∨ p < a.2.1) ∧ p ∣ a.1 ∧
        b = (a.1 / p * ordCompl[2] (p+1), p, a.2.2 * (1 + 1 / (p : ℚ))))
      (n, 0, 1) (d, last, ∏ p ∈ T, (1 + 1 / (p : ℚ)))

/-- Finiteness of the special seeds descending to a supported endpoint within the gain budget. -/
def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h →
    ({n : ℕ | (∃ x : ℕ, (∃ j : ℕ, x = 16^j) ∧ n = 1 + 2*x*(x-1)) ∧
      ∃ d last : ℕ, ∃ w : ℚ, d ∣ 19^k * 181^h ∧ w ≤ 5/4 ∧
      Relation.ReflTransGen
      (fun (a b : ℕ × ℕ × ℚ) => ∃ p : ℕ,
        p.Prime ∧ p % 3 = 1 ∧ p ≠ 19 ∧ p ≠ 181 ∧
        (a.2.1 = 0 ∨ p < a.2.1) ∧ p ∣ a.1 ∧
        b = (a.1 / p * ordCompl[2] (p+1), p, a.2.2 * (1 + 1 / (p : ℚ))))
      (n, 0, 1) (d, last, w)}).Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1.H2 := by
  intro strip finiteSeeds k h hk hh
  obtain ⟨B, hB⟩ := (finiteSeeds k h hk hh).bddAbove
  refine ⟨B, ?_⟩
  intro m d hd T hp he hw
  obtain ⟨last, path⟩ := strip _ d T hp he
  have hn := hB (show (1 + 2*16^m*(16^m-1) : ℕ) ∈ _ from
    ⟨⟨_, ⟨m, rfl⟩, rfl⟩, d, last, _, hd, hw, path⟩)
  have hm : m < (16 : ℕ)^m := Nat.lt_pow_self (by decide)
  have hx : 0 < (16 : ℕ)^m := by positivity
  by_cases hz : 16^m - 1 = (0 : ℕ)
  · omega
  · have hg : 1 ≤ (16 : ℕ)^m - 1 := by omega
    have hh' := Nat.mul_le_mul_left (2*16^m) hg
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H1_R1_H2_R1
