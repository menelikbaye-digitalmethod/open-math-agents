import OMAStatements.S_mo_207370
import Mathlib

open MeasureTheory Set

lemma mo207370_value (I : Set ℝ) (hI : Convex ℝ I) (k : ℝ → ℝ → ℝ) (G F : ℝ → ℝ)
    (hk : ∀ y ∈ I, DifferentiableOn ℝ (fun x => k x y) I ∧
      ∀ x ∈ I, derivWithin (fun z => k z y) I x < 0)
    (hG : Monotone G) (hF : OMA.S_mo_207370.IsSolution I k G F) :
    ∀ x ∈ I, F x = G 0 := by
  obtain ⟨hd, hpos, hint, heq⟩ := hF
  have hmono : MonotoneOn F I := by
    refine monotoneOn_of_deriv_nonneg hI hd.continuousOn (hd.mono interior_subset) ?_
    intro x hx
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)]
    exact hpos x (interior_subset hx)
  have hker : ∀ y ∈ I, AntitoneOn (fun x => k x y) I := by
    intro y hy
    refine antitoneOn_of_deriv_nonpos hI (hk y hy).1.continuousOn
      ((hk y hy).1.mono interior_subset) ?_
    intro x hx
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hx)]
    exact ((hk y hy).2 x (interior_subset hx)).le
  have hanti : AntitoneOn F I := by
    intro a ha b hb hab
    rw [heq a ha, heq b hb]
    apply hG
    refine setIntegral_mono_on (hint b hb) (hint a ha) hI.ordConnected.measurableSet ?_
    intro y hy
    exact mul_le_mul_of_nonneg_right (hker y hy ha hb hab) (hpos y hy)
  have hconst : ∀ a ∈ I, ∀ b ∈ I, F a = F b := by
    intro a ha b hb
    rcases le_total a b with h | h
    · exact le_antisymm (hmono ha hb h) (hanti ha hb h)
    · exact le_antisymm (hanti hb ha h) (hmono hb ha h)
  have hzero : ∀ y ∈ I, derivWithin F I y = 0 := by
    intro y hy
    have h : EqOn F (fun _ => F y) I := fun z hz => hconst z hz y hy
    rw [derivWithin_congr h (h hy)]
    simp
  intro x hx
  rw [heq x hx]
  congr 1
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  rw [hzero y hy, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_207370.main := by
  intro I hI k G _ _ hk _ _ hG _ F₁ F₂ h₁ h₂ x hx
  rw [mo207370_value I hI k G F₁ hk hG h₁ x hx, mo207370_value I hI k G F₂ hk hG h₂ x hx]
