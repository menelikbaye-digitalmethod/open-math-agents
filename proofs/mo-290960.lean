import OMAStatements.S_mo_290960
import Mathlib
open OMA.S_mo_290960 Filter Topology
 theorem OMA.solution : type_of% @OMA.S_mo_290960.main := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro p hp n q
  have : p = 0 := by simpa using hp
  subst p
  constructor
  intro e
  let I := Ideal.span ({z 0 ^ 2} : Set (analyticRing (0 : ℂ)))
  let a := Ideal.Quotient.mk I (z 0)
  have ha : a^2 = 0 := by
    rw [show a^2 = Ideal.Quotient.mk I (z 0 ^ 2) by simp [a], Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have he : (e a)^2 = 0 := by rw [← map_pow, ha, map_zero]
  obtain ⟨f,hf,h⟩ := (e a).property
  have hh := congrArg Subtype.val he
  rw [pow_two] at hh
  change (e a).val * (e a).val = (↑(0 : (Fin n → ℂ) → ℂ) : G q) at hh
  rw [← h] at hh
  change (↑(f*f) : G q) = ↑(0 : (Fin n → ℂ) → ℂ) at hh
  have hz := Germ.coe_eq.mp hh
  have h0 : e a = 0 := by
    apply Subtype.ext
    rw [← h]
    apply Germ.coe_eq.mpr
    filter_upwards [hz] with x hx
    change f x * f x = 0 at hx
    exact mul_self_eq_zero.mp hx
  have az : a = 0 := e.injective (by simpa using h0)
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp az)
  obtain ⟨g,hg,hb'⟩ := b.property
  have H := congrArg Subtype.val hb
  change (↑(id : ℂ → ℂ) : G (0 : ℂ)) = (↑(id : ℂ → ℂ) : G (0 : ℂ))^2 * b.val at H
  rw [← hb'] at H
  change (↑(id : ℂ → ℂ) : G (0 : ℂ)) = ↑(fun t : ℂ => t^2 * g t) at H
  have D := (Germ.coe_eq.mp H).deriv_eq
  have d : deriv (fun t : ℂ => t^2 * g t) 0 = 0 := by
    change deriv ((fun t : ℂ => t^2) * g) 0 = 0
    have hprod := ((hasDerivAt_pow 2 (0 : ℂ)).mul hg.differentiableAt.hasDerivAt).deriv
    simpa using hprod
  rw [d] at D
  simp at D
