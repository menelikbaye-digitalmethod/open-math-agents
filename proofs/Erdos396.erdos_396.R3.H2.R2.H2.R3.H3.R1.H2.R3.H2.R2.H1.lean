import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H2.R3.H2.R2
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden): Kummer for the central binomial coefficient. -/

private lemma od_kumcb (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p = ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter
      (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) (lt_add_one _)]
  have h2 : 2 * n - n = n := by omega
  rw [h2]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor <;> rintro ⟨h1, h3⟩ <;> exact ⟨h1, by linarith⟩

theorem leaf : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2.H1
  intro p X hp
  rw [od_kumcb p X hp]
  rw [show Finset.Ico 1 (Nat.log p (2 * X) + 1) = Finset.Icc 1 (Nat.log p (2 * X)) by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega]

end ODStep_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2.H1 := ODStep_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1_H2_R3_H2_R2_H1.leaf
