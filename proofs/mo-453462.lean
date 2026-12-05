import OMAStatements.S_mo_453462
import Mathlib
open OMA.S_mo_453462
open Filter Topology
private theorem vertical {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set (E × E)} (ho : IsOpen U) {G : E × E → E × E} (hg : ∀ y, (y,0) ∈ U → (G (y,0)).2 = 0) {x : E} (hx : (x,0) ∈ U) (u : E) : (fderiv ℝ G (x,0) (u,0)).2 = 0 := by
  by_cases hd : DifferentiableAt ℝ G (x,0)
  · let i := (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] E)
    let s := ContinuousLinearMap.snd ℝ E E
    have H := s.hasFDerivAt.comp x (hd.hasFDerivAt.comp x i.hasFDerivAt)
    have eq : (s ∘ G ∘ i) =ᶠ[𝓝 x] fun _ => (0:E) := by
      filter_upwards [i.continuous.continuousAt (ho.mem_nhds hx)] with y hy
      exact hg y hy
    have D := H.congr_of_eventuallyEq eq.symm
    have Z := D.unique (hasFDerivAt_const (𝕜 := ℝ) (0:E) x)
    exact congrArg (fun (T : E →L[ℝ] E) => T u) Z
  · simp [fderiv_zero_of_not_differentiableAt hd]

theorem OMA.solution : type_of% @OMA.S_mo_453462.main := by
  intro E _ _ _ _ U ho x hx A _
  have H : ∀ F, Gen U A F → ∀ y, (y,0) ∈ U → (F (y,0)).2 = 0 := by
    intro F h
    induction h with
    | hor F _ h => intro y hy; simpa using h (y,0) hy
    | add _ _ ih jh => intro y hy; simp [ih y hy, jh y hy]
    | scale r _ ih => intro y hy; simp [ih y hy]
    | @bracket F G _ _ ih jh =>
      intro y hy
      have hf : F (y,0) = ((F (y,0)).1,0) := Prod.ext rfl (ih y hy)
      have hg : G (y,0) = ((G (y,0)).1,0) := Prod.ext rfl (jh y hy)
      change (fderiv ℝ G (y,0) (F (y,0))).2 - (fderiv ℝ F (y,0) (G (y,0))).2 = 0
      rw [hf, hg, vertical ho jh hy, vertical ho ih hy, sub_zero]
    | localEq _ e ih => intro y hy; rw [← e hy]; exact ih y hy
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  exact ⟨fun F h => H F h x hx, fun _ => (0,v), contDiffOn_const, fun h => hv (H _ h x hx)⟩
