import OMAStatements.S_mo_208963
import Mathlib

private theorem no_powerset_injection (R : Type) (f : Set R → R) (hf : Function.Injective f) :
    False := by
  let D : Set R := {r | ∃ s : Set R, f s = r ∧ r ∉ s}
  by_cases h : f D ∈ D
  · obtain ⟨s, he, hn⟩ : ∃ s : Set R, f s = f D ∧ f D ∉ s := h
    have he' : s = D := hf he
    subst s
    exact hn (show f D ∈ D from ⟨D, rfl, hn⟩)
  · exact h (show f D ∈ D from ⟨D, rfl, h⟩)

theorem OMA.solution : type_of% @OMA.S_mo_208963.main := by
  classical
  intro p hp S _ _ R _ _
  let P := MvPolynomial (Set R) ℚ
  let F := FractionRing P
  have _ : CharZero F := inferInstance
  let T := S × F
  have hchar : CharZero T := by
    constructor
    intro a b h
    exact Nat.cast_injective (R := F) (congrArg Prod.snd h)
  have hpS : (p : S) = 0 := CharP.cast_eq_zero S p
  have hpF : (p : F) ≠ 0 := by exact_mod_cast (ne_of_gt hp)
  refine ⟨T, inferInstance, hchar, ?_, ?_⟩
  · refine ⟨RingHom.fst S F, fun s => ⟨(s, 0), rfl⟩, ?_⟩
    ext x
    obtain ⟨s, t⟩ := x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change s = 0 ↔ (p : S × F) ∣ (s, t)
    constructor
    · rintro rfl
      refine ⟨(0, t / (p : F)), Prod.ext ?_ ?_⟩
      · change 0 = (p : S) * 0
        simp
      · change t = (p : F) * (t / (p : F))
        rw [mul_comm, div_mul_cancel₀ t hpF]
    · rintro ⟨y, hy⟩
      have hs := congrArg Prod.fst hy
      change s = (p : S) * y.1 at hs
      simpa [hpS] using hs
  · refine ⟨fun g => ?_⟩
    have hp_cast : (0, (p : F)) = (p : S × F) := Prod.ext hpS.symm rfl
    have hp_image : g (0, (p : F)) ≠ 0 := by
      rw [hp_cast, map_natCast]
      exact_mod_cast (ne_of_gt hp)
    have hcorner : g (0, (1 : F)) ≠ 0 := by
      intro he
      have hm : ((0 : S), (p : F)) = (0, (1 : F)) * (0, (p : F)) := by
        exact Prod.ext (by simp) (by simp)
      exact hp_image (by rw [hm, map_mul, he, zero_mul])
    have hF : Function.Injective (fun x : F => g (0, x)) := by
      intro x y hxy
      change g (0, x) = g (0, y) at hxy
      by_contra he
      have hsub : ((0 : S), x - y) = (0, x) - (0, y) := Prod.ext (by simp) rfl
      have hdiff : g (0, x - y) = 0 := by
        rw [hsub, map_sub, hxy, sub_self]
      have hm : ((0 : S), (1 : F)) = (0, x - y) * (0, (1 : F) / (x - y)) := by
        refine Prod.ext (by simp) ?_
        change (1 : F) = (x - y) * (1 / (x - y))
        have hn : x - y ≠ (0 : F) := sub_ne_zero.mpr he
        rw [mul_comm, div_mul_cancel₀ 1 hn]
      exact hcorner (by rw [hm, map_mul, hdiff, zero_mul])
    let vars (s : Set R) : F := algebraMap P F (MvPolynomial.X s)
    have hv : Function.Injective vars :=
      (IsFractionRing.injective P F).comp MvPolynomial.X_injective
    exact no_powerset_injection R (fun s => g (0, vars s)) (hF.comp hv)
