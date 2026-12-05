import OMAStatements.S_mo_88214
import Mathlib
open OMA.S_mo_88214 Matrix
open scoped BigOperators Matrix.Norms.L2Operator
private theorem upper (k : ℕ) (hk : 2 ≤ k) (U V : Matrix.unitaryGroup (Fin k) ℂ) (d : Fin k → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hs : (∑ i, d i) = 1) :
    ∃ (b e : Fin k → ℂ), (∃ i, b i = 0) ∧ mass b = 1 ∧
    rep U V (fun i => (d i : ℂ)) - rep U V b = rep U V e ∧ mass e / 2 ≤ 1 / (k : ℝ) := by
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  have hav : (k : ℝ) * d i ≤ 1 := by
    rw [← hs]; simpa using Finset.sum_le_sum (s := Finset.univ) (fun j hj => hi j hj)
  obtain ⟨j, hij⟩ : ∃ j : Fin k, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun he => by have := congrArg Fin.val he; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun he => h (congrArg Fin.val he).symm⟩
  let t (a : Fin k) (l : Fin k) : ℝ := if a = l then d i else 0
  let b (l : Fin k) := d l - t i l + t j l
  have ht a l : 0 ≤ t a l := by dsimp [t]; split <;> first | assumption | exact hd _ | rfl
  have hb l : 0 ≤ b l := by
    by_cases h : i = l
    · subst l; simp [b,t,hij]
    · simpa [b,t,h] using add_nonneg (hd l) (ht j l)
  refine ⟨fun l => (b l : ℂ), fun l => ((t i l - t j l : ℝ) : ℂ), ⟨i, by simp [b,t,hij]⟩, ?_, ?_, ?_⟩
  · simp only [mass, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb _)]
    simp [b,Finset.sum_add_distrib,Finset.sum_sub_distrib,t,hs]
  · unfold rep
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have H : (fun l => (d l : ℂ) - (b l : ℂ)) = (fun l => ((t i l - t j l : ℝ) : ℂ)) := by
      funext l; simp [b]; ring
    rw [H]
  · have H l : |t i l - t j l| ≤ t i l + t j l := by
      exact abs_le.mpr ⟨by linarith [ht i l, ht j l], by linarith [ht i l, ht j l]⟩
    have HH := Finset.sum_le_sum (s := Finset.univ) (fun l _ => H l)
    simp only [Finset.sum_add_distrib] at HH
    have ht' a : ∑ l, t a l = d i := by simp [t]
    rw [ht', ht'] at HH
    simp only [mass,Complex.norm_real,Real.norm_eq_abs]
    apply le_trans (b := d i)
    · linarith
    · apply (le_div_iff₀ (by exact_mod_cast (by omega : 0 < k) : (0:ℝ) < k)).mpr; linarith

theorem OMA.solution : type_of% @OMA.S_mo_88214.main := by
  intro k hk
  refine ⟨upper k hk, ?_⟩
  intro B U V e hB he
  haveI : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hnorm : ‖rep U V e‖ ≤ mass e := by
    unfold rep
    change ‖((U : unitary (M k)) : M k) * diagonal e * ((V : unitary (M k)) : M k)‖ ≤ _
    simp only [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (show 0 ≤ mass e by unfold mass; positivity)).mpr
    intro i; exact Finset.single_le_sum (fun j _ => norm_nonneg (e j)) (Finset.mem_univ i)
  by_contra! hc
  have kp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have kn : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hh : ‖(k : ℂ) • rep U V e‖ < 1 := by
    rw [norm_smul, Complex.norm_natCast]; apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hnorm kp.le); field_simp at hc; nlinarith
  have hu := isUnit_one_sub_of_norm_lt_one hh
  rw [← he, smul_sub, smul_smul, mul_inv_cancel₀ kn, one_smul] at hu
  simp only [sub_sub_cancel] at hu
  have hz := hu.map Matrix.detMonoidHom
  simp [hB] at hz
