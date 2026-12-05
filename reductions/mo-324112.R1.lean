import OMAStatements.S_mo_324112
/-! Reduction to dual attainment, differentiation and the scalar coordinate loss.
Credit: @RGerhardt-Pressmind. -/
namespace OMA.R_mo_324112_R1
open OMA.S_mo_324112 MeasureTheory Filter
def H1 : Prop := ∀ (d n : ℕ), 0 < d → 1 < n → ∀ P : Instance d n,
  ∃ w, optimum P w
def H2 : Prop := ∀ (d n : ℕ), 0 < d → 1 < n → ∀ (P : Instance d n) w i,
  Continuous (profile P w i) ∧
    HasDerivAt (fun s => dual P (Function.update w i s)) (P.α i-mass P w i) (w i)
def H3 : Prop := ∀ (f : ℝ → ℝ) (u a : ℝ), Monotone f → Continuous f →
  (f u=a ↔ ∀ s, 0 ≤ ∫ v in u..s, f v-a)
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_324112.main := by
  intro att diff scalar d n hd hn P
  have bal (w : W n) (h : optimum P w) : balanced P w := by
    intro i
    have mx : IsLocalMax (fun s => dual P (Function.update w i s)) (w i) :=
      Filter.Eventually.of_forall (fun s => by simpa using h (Function.update w i s))
    have z := mx.hasDerivAt_eq_zero (diff d n hd hn P w i).2
    linarith
  obtain ⟨w,hw⟩ := att d n hd hn P
  refine ⟨⟨w,hw,bal w hw⟩,bal,?_⟩
  intro q
  have law (i : Fin n) : mass P q i=P.α i ↔ ∀ s, 0 ≤ loss P q i s := by
    have mono : Monotone (profile P q i) := by
      intro a b hab
      letI := P.prob
      apply measureReal_mono (h₂ := measure_ne_top _ _)
      intro x hx j
      by_cases ji : j=i
      · subst j;exact le_rfl
      · specialize hx j
        simp only [Function.update_self,Function.update_of_ne ji] at hx ⊢
        linarith
    have hh := scalar (profile P q i) (q i) (P.α i) mono (diff d n hd hn P q i).1
    simpa [profile,loss] using hh
  exact forall_congr' law
end OMA.R_mo_324112_R1
