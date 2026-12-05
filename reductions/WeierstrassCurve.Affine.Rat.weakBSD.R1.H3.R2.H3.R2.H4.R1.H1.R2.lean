import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1
import Mathlib

open UpperHalfPlane
open scoped Classical
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2

private lemma sign_on_axis (F : ℝ → ℂ) (mu : ℂ)
    (h : ∀ t : ℝ, 0 < t → F t⁻¹ = (t : ℂ)^2 * (mu * F t)) :
    ∃ e : ℕ, ∀ t : ℝ, 0 < t → F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t) := by
  by_cases hz : ∀ t : ℝ, 0 < t → F t = 0
  · exact ⟨0,fun t ht ↦ by rw [hz _ (inv_pos.mpr ht),hz t ht]; ring⟩
  push_neg at hz
  obtain ⟨t,ht,hn⟩ := hz
  have hh := h t⁻¹ (inv_pos.mpr ht)
  rw [inv_inv, h t ht, Complex.ofReal_inv] at hh
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp [ht'] at hh
  have sq : mu^2 = 1 := hh.symm
  rcases sq_eq_one_iff.mp sq with he | he
  · exact ⟨0, fun s hs ↦ by rw [h s hs,he]; ring⟩
  · exact ⟨1, fun s hs ↦ by rw [h s hs,he]; ring⟩

private lemma equal_forms : ∀ (N M : ℕ) [NeZero N] [NeZero M] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n) → ∀ z, f z = g z := by
  intro N M _ _ f g hc z
  have hN : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  have hM : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    change (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods
    simp
  have he (n : ℕ) : (qExpansion 1 f).coeff n = (qExpansion 1 g).coeff n := by
    cases n with
    | zero => rw [CuspFormClass.qExpansion_coeff_zero f one_pos hN, CuspFormClass.qExpansion_coeff_zero g one_pos hM]
    | succ n => exact hc _ (by omega)
  have h := ModularForm.hasSum_qExpansion f one_pos hN z
  simp_rw [he] at h
  exact h.unique (ModularForm.hasSum_qExpansion g one_pos hM z)


-- Modularity at the conductor and multiplicity one in the newspace at that level.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (M : ℕ) (_ : NeZero M) (f : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (l : ℕ → ℂ),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) = l p * (qExpansion 1 f).coeff n) ∧
    ∀ (g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 g).coeff (n/p) else 0) = l p * (qExpansion 1 g).coeff n) → ∃ mu : ℂ, ∀ z, g z = mu * f z

-- Atkin–Lehner: the Fricke involution preserves level and commutes with Hecke operators away from it.
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (f : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (l : ℕ → ℂ),
    (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 f).coeff (n/p) else 0) = l p * (qExpansion 1 f).coeff n) → ∃ (c : ℝ) (g : CuspForm ((CongruenceSubgroup.Gamma0 M).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    0 < c ∧ (∀ p : ℕ, p.Prime → ¬ p ∣ M → ∀ n : ℕ, 1 ≤ n → (qExpansion 1 g).coeff (p*n) + (if p ∣ n then (p : ℂ) * (qExpansion 1 g).coeff (n/p) else 0) = l p * (qExpansion 1 g).coeff n) ∧ ∀ t : ℝ, 0 < t →
      f (ofComplex (Complex.I * ((c*t⁻¹ : ℝ) : ℂ))) = (t : ℂ)^2 * g (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))


theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.H1 := by
  intro hnew hfr E _ N _ f₀ hc₀
  obtain ⟨M,inst,f,l,hc,hf,hm⟩ := hnew E
  letI : NeZero M := inst
  obtain ⟨c,g,hcpos,hg,hrel⟩ := hfr M f l hf
  obtain ⟨mu,hmu⟩ := hm g hg
  let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
  obtain ⟨e,he⟩ := sign_on_axis F mu (fun t ht ↦ (hrel t ht).trans (by rw [hmu]))
  have heq := equal_forms N M f₀ f fun n hn ↦ (hc₀ n hn).trans (hc n hn).symm
  refine ⟨c,e,hcpos,?_⟩
  dsimp only
  intro t ht
  simp_rw [heq]
  exact he t ht

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H1_R2
