import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2

/-! Cancel the forced prime factors in each valuation case. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  {a : ℕ | (a.factorization 2 = 2 ∧ 92 ≤ a ∧
      ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 29, 31, 59} : Finset ℕ), ¬ p ∣ a) ∧
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
      q ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) ∧
      q ∉ ({17} : Finset ℕ)) ∧
      (2 ^ a + 1) * 4194304 * (∏ q ∈ S, (q + 1)) =
        2 ^ (a + 1) * 2956113 * (∏ q ∈ S, q)}.Finite

def H2 : Prop :=
  {a : ℕ | (a.factorization 2 = 3 ∧ 40 ≤ a ∧
      ∀ p ∈ ({3, 7, 11, 17, 29, 31} : Finset ℕ), ¬ p ∣ a) ∧
    ∃ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 139 ∧
      q ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ) ∧
      q ∉ ({257, 43, 11} : Finset ℕ)) ∧
      (2 ^ a + 1) * 67108864 * (∏ q ∈ S, (q + 1)) =
        2 ^ (a + 1) * 44689473 * (∏ q ∈ S, q)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2.H2 := by
  intro h₁ h₂
  apply (h₁.union h₂).subset
  rintro a ⟨shape, P, hp, f, g, eqn⟩
  rcases shape with h | h
  · left
    have m17 := f h.1
    rw [← Finset.mul_prod_erase P (fun q : ℕ => q + 1) m17] at eqn
    rw [← Finset.mul_prod_erase P (fun q : ℕ => q) m17] at eqn
    let S1 := P.erase 17
    refine ⟨h, S1, ?_, ?_⟩
    · intro q hq
      simp only [S1, Finset.mem_erase] at hq
      obtain ⟨n17, mem⟩ := hq
      obtain ⟨pr, n2, n3, n139, rest⟩ := hp q mem
      exact ⟨pr, n2, n3, n139, rest, by simp [ n17 ]⟩
    · dsimp only [S1]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
      convert eqn using 1 <;> ring
  · right
    obtain ⟨m257, m43, m11⟩ := g h.1
    rw [← Finset.mul_prod_erase P (fun q : ℕ => q + 1) m257] at eqn
    rw [← Finset.mul_prod_erase P (fun q : ℕ => q) m257] at eqn
    let S1 := P.erase 257
    have e43 : 43 ∈ S1 := by simpa [S1] using m43
    rw [← Finset.mul_prod_erase S1 (fun q : ℕ => q + 1) e43] at eqn
    rw [← Finset.mul_prod_erase S1 (fun q : ℕ => q) e43] at eqn
    let S2 := S1.erase 43
    have e11 : 11 ∈ S2 := by simpa [S1, S2] using m11
    rw [← Finset.mul_prod_erase S2 (fun q : ℕ => q + 1) e11] at eqn
    rw [← Finset.mul_prod_erase S2 (fun q : ℕ => q) e11] at eqn
    let S3 := S2.erase 11
    refine ⟨h, S3, ?_, ?_⟩
    · intro q hq
      simp only [S3, S2, S1, Finset.mem_erase] at hq
      obtain ⟨n11, n43, n257, mem⟩ := hq
      obtain ⟨pr, n2, n3, n139, rest⟩ := hp q mem
      exact ⟨pr, n2, n3, n139, rest, by simp [ n257, n43, n11 ]⟩
    · dsimp only [S3, S2, S1]
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4257)
      convert eqn using 1 <;> ring

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H2_R2_H2_R1
