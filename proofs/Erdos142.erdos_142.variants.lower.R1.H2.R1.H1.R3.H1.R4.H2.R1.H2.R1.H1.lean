import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1
import Mathlib

namespace OMA.AgentJa

open MvPolynomial

theorem wt_sum {m r : ℕ} (h : ℕ) (b : Fin m ⊕ Fin r →₀ ℕ) :
    b.weight (Sum.elim 1 fun _ => h) = ∑ i, b (Sum.inl i) + h * ∑ j, b (Sum.inr j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [Finset.mul_sum, mul_comm]

theorem wt_one {m : ℕ} (c : Fin m →₀ ℕ) : c.weight 1 = ∑ i, c i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

theorem ev {m r : ℕ} (b : Fin m ⊕ Fin r →₀ ℕ) (x : Fin m → ℝ) (y : Fin r → ℝ) :
    aeval (Sum.elim x y) (monomial b (1 : ℝ)) =
      (∏ i, x i ^ b (Sum.inl i)) * ∏ j, y j ^ b (Sum.inr j) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fintype.prod_sum_type]
  simp

theorem ev1 {m : ℕ} (c : Fin m →₀ ℕ) (x : Fin m → ℝ) :
    aeval x (monomial c (1 : ℝ)) = ∏ i, x i ^ c i := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp

def Pr (m r h : ℕ) (P : MvPolynomial (Fin m ⊕ Fin r) ℝ) : Prop :=
  ∃ (Q : MvPolynomial (Fin m) ℝ) (a : Fin r → ℝ),
      Q ∈ restrictSupport ℝ {b | b.weight 1 ≤ h} ∧
      ∀ (x : Fin m → ℝ) (y : Fin r → ℝ),
        aeval (Sum.elim x y) P = aeval x Q + ∑ j, a j * y j

theorem pr_mono (m r h : ℕ) (hh : 0 < h) (b : Fin m ⊕ Fin r →₀ ℕ)
    (hb : b.weight (Sum.elim 1 fun _ => h) ≤ h) : Pr m r h (monomial b 1) := by
  rw [wt_sum] at hb
  by_cases hy : ∀ j, b (Sum.inr j) = 0
  · let c : Fin m →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => b (Sum.inl i))
    refine ⟨monomial c 1, 0, ?_, ?_⟩
    · rw [restrictSupport_eq_span]
      refine Submodule.subset_span ⟨c, ?_, rfl⟩
      show c.weight 1 ≤ h
      rw [wt_one]
      simp only [c, Finsupp.coe_equivFunOnFinite_symm]
      have : 0 ≤ h * ∑ j, b (Sum.inr j) := Nat.zero_le _
      omega
    · intro x y
      rw [ev, ev1]
      simp [hy, c]
  · push Not at hy
    obtain ⟨j0, hj0⟩ := hy
    have hS : b (Sum.inr j0) ≤ ∑ j, b (Sum.inr j) :=
      Finset.single_le_sum (f := fun j => b (Sum.inr j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
    have hS1 : ∑ j, b (Sum.inr j) = 1 := by
      have h1 : h * 1 ≤ h * ∑ j, b (Sum.inr j) := Nat.mul_le_mul_left _ (by omega)
      have h2 : h * ∑ j, b (Sum.inr j) ≤ h * 1 := by omega
      exact le_antisymm (Nat.le_of_mul_le_mul_left h2 hh) (by omega)
    have hX : ∑ i, b (Sum.inl i) = 0 := by
      have h1 : h * 1 ≤ h * ∑ j, b (Sum.inr j) := by rw [hS1]
      omega
    have hXi : ∀ i, b (Sum.inl i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff.mp hX) i (Finset.mem_univ i)
    have hj1 : b (Sum.inr j0) = 1 := by omega
    have hoth : ∀ j, j ≠ j0 → b (Sum.inr j) = 0 := by
      intro j hj
      have := Finset.add_sum_erase Finset.univ (fun j => b (Sum.inr j)) (Finset.mem_univ j0)
      have hle : b (Sum.inr j) ≤ ∑ j ∈ Finset.univ.erase j0, b (Sum.inr j) :=
        Finset.single_le_sum (f := fun j => b (Sum.inr j)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      omega
    refine ⟨0, Pi.single j0 1, Submodule.zero_mem _, ?_⟩
    intro x y
    rw [ev]
    simp only [hXi, pow_zero, Finset.prod_const_one, one_mul, map_zero, zero_add]
    rw [Finset.prod_eq_single j0 (fun j _ hj => by rw [hoth j hj, pow_zero]) (by simp), hj1, pow_one]
    rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem pr_all (m r h : ℕ) (hh : 0 < h) (P : MvPolynomial (Fin m ⊕ Fin r) ℝ)
    (hP : P ∈ restrictSupport ℝ {b | b.weight (Sum.elim 1 fun _ => h) ≤ h}) : Pr m r h P := by
  rw [restrictSupport_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨b, hb, rfl⟩ := hp
    exact pr_mono m r h hh b hb
  | zero => exact ⟨0, 0, Submodule.zero_mem _, fun x y => by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨Q1, a1, hQ1, e1⟩ := hp
    obtain ⟨Q2, a2, hQ2, e2⟩ := hq
    refine ⟨Q1 + Q2, a1 + a2, Submodule.add_mem _ hQ1 hQ2, fun x y => ?_⟩
    rw [map_add, e1, e2, map_add]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | smul c p _ hp =>
    obtain ⟨Q1, a1, hQ1, e1⟩ := hp
    refine ⟨c • Q1, c • a1, Submodule.smul_mem _ _ hQ1, fun x y => ?_⟩
    rw [map_smul, e1, map_smul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc]

end OMA.AgentJa

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R1_H2_R1.H1 :=
  fun m r h hh P hP => OMA.AgentJa.pr_all m r h hh P hP
