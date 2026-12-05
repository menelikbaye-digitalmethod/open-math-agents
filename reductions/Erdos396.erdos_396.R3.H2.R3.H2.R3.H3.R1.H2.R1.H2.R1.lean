import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1
import Mathlib

/-!
For an endpoint just below a multiple of (k+1)!, seek divisibility by each
individual term. The factorial alignment and Catalan divisibility pay for the
shared prime powers. The peak estimate below also works off the progression.
-/
namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1

open Finset

private theorem factorialValSum (p : ℕ) [Fact p.Prime] (r : ℕ) :
    ∑ i ∈ range r, padicValNat p (i + 1) = padicValNat p r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

/-- At a term of maximal valuation, the other prime powers divide the distances
to that term. Their combined contribution is bounded by the two factorials. -/
theorem window_peak (k n p : ℕ) (hp : p.Prime) (hn : k < n) :
    ∃ j ≤ k, ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      padicValNat p (n-j) + padicValNat p j.factorial + padicValNat p (k-j).factorial := by
  let : Fact p.Prime := ⟨hp⟩
  let v := fun i => padicValNat p (n-i)
  obtain ⟨j, hj, hm⟩ := (range (k+1)).exists_max_image v (by simp)
  have hjk : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have distBound (i : ℕ) (hi : i ≤ k) :
      p ^ v i ∣ n-j :=
    (pow_dvd_pow p (hm i (mem_range.mpr (by omega)))).trans pow_padicValNat_dvd
  have left : ∑ i ∈ range j, v i ≤ padicValNat p j.factorial := by
    rw [← factorialValSum, ← sum_range_reflect (fun i => padicValNat p (i+1)) j]
    apply sum_le_sum
    intro i hi
    have hij := mem_range.mp hi
    apply (padicValNat_dvd_iff_le (by omega : j-1-i+1 ≠ 0)).mp
    have hd := Nat.dvd_sub (show p ^ v i ∣ n-i from pow_padicValNat_dvd) (distBound i (by omega))
    rwa [show n-i-(n-j) = j-1-i+1 by omega] at hd
  have right : ∑ a ∈ range (k-j), v (j+1+a) ≤ padicValNat p (k-j).factorial := by
    rw [← factorialValSum]
    apply sum_le_sum
    intro a ha
    have hak := mem_range.mp ha
    apply (padicValNat_dvd_iff_le (Nat.succ_ne_zero a)).mp
    have hd := Nat.dvd_sub (distBound (j+1+a) (by omega))
      (show p ^ v (j+1+a) ∣ n-(j+1+a) from pow_padicValNat_dvd)
    rwa [show n-j-(n-(j+1+a)) = a+1 by omega] at hd
  refine ⟨j, hjk, ?_⟩
  change ∑ i ∈ range (k+1), v i ≤ v j + _ + _
  rw [show k+1 = (j+1)+(k-j) by omega, sum_range_add, sum_range_succ]
  omega

/-- Lift the individual tests on the progression to weighted tests. The target
multiple is arbitrary so that this arithmetic step is independent of binomial coefficients. -/
def H1 : Prop := ∀ k n m : ℕ, k < n → (k+1).factorial ∣ n+1 → n+1 ∣ m →
  (∀ i ≤ k, n-i ∣ m) →
  ∀ i ≤ k, (n-i) * i.factorial * (k-i).factorial ∣ m

/-- The remaining search only tests individual factors against the central coefficient. -/
def H2 : Prop := ∀ K : ℕ, ∃ k ≥ K, ∃ n > k, (k+1).factorial ∣ n+1 ∧
  ∀ i ≤ k, n-i ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1.H2 := by
  intro lift search K
  obtain ⟨k, hk, n, hn, ha, terms⟩ := search K
  refine ⟨k, hk, n, hn, fun p hp => ?_⟩
  obtain ⟨j, hj, bound⟩ := window_peak k n p hp hn
  have hw := lift k n _ hn ha (Nat.succ_dvd_centralBinom n) terms j hj
  have hpos : n-j ≠ 0 := by omega
  have hv := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (mul_ne_zero hpos (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _))
    (Nat.centralBinom_ne_zero n)).mpr hw p
  rw [Nat.factorization_mul (mul_ne_zero hpos (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _),
    Nat.factorization_mul hpos (Nat.factorial_ne_zero _)] at hv
  apply bound.trans
  simpa only [Finsupp.add_apply, ← Nat.factorization_def _ hp] using hv

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
