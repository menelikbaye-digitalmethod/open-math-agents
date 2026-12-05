import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R1.H2.R1
-- Credit: @futurum-dev

/-! gcd(k, product) divides the product of the gcds. A common divisor of m + 1 + i and 2 (m + j) + 1
divides the distance between 2 (m + 1 + i) and 2 (m + j) + 1, which is |2 (i + 1) - (2 j + 1)|. -/

theorem gcd_prod_dvd_aux {ι : Type} (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    Nat.gcd k (∏ i ∈ s, f i) ∣ ∏ i ∈ s, Nat.gcd k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (mul_dvd_mul (dvd_refl _) ih)

theorem gcd_dist_aux (m i j : ℕ) :
    Nat.gcd (2 * (m + j) + 1) (m + 1 + i) ∣ Nat.dist (2 * (i + 1)) (2 * j + 1) := by
  have h1 : Nat.gcd (2 * (m + j) + 1) (m + 1 + i) ∣ 2 * (m + j) + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (2 * (m + j) + 1) (m + 1 + i) ∣ 2 * (m + 1 + i) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
  have e : Nat.dist (2 * (i + 1)) (2 * j + 1)
      = (2 * (m + 1 + i) - (2 * (m + j) + 1)) + ((2 * (m + j) + 1) - 2 * (m + 1 + i)) := by
    unfold Nat.dist
    omega
  rw [e]
  refine dvd_add ?_ ?_
  · exact Nat.dvd_sub h2 h1
  · exact Nat.dvd_sub h1 h2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro m L
  show (((m + L).descFactorial L) ^ 2).gcd (2 ^ L * ∏ j ∈ Finset.range L, (2 * (m + j) + 1)) ∣
    2 ^ L * ∏ j ∈ Finset.range L,
      (∏ i ∈ Finset.range L, Nat.dist (2 * (i + 1)) (2 * j + 1)) ^ 2
  have hP : (m + L).descFactorial L = ∏ i ∈ Finset.range L, (m + 1 + i) := by
    rw [Nat.add_descFactorial_eq_ascFactorial, Nat.ascFactorial_eq_prod_range]
  refine dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (mul_dvd_mul (Nat.gcd_dvd_right _ _) ?_)
  refine dvd_trans (gcd_prod_dvd_aux _ _ _) (Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => ?_))
  have h1 : Nat.gcd (2 * (m + j) + 1) ((m + L).descFactorial L) ∣
      ∏ i ∈ Finset.range L, Nat.dist (2 * (i + 1)) (2 * j + 1) := by
    rw [hP]
    exact dvd_trans (gcd_prod_dvd_aux _ _ _)
      (Finset.prod_dvd_prod_of_dvd _ _ (fun i _ => gcd_dist_aux m i j))
  rw [Nat.gcd_comm, sq, sq]
  exact dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd _ _ _) (mul_dvd_mul h1 h1)
