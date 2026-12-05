import FormalConjectures.ErdosProblems.«105»

-- Problem: Erdős Problem 105 — hickerson
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/105.lean:59 (declaration Erdos105.erdos_105.variants.hickerson)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Hickerson's configuration, originally formalized by @LordMike. This shortening uses
Mathlib's line-map equivalence and simplifies coordinate injectivity. -/

open EuclideanGeometry

namespace OMA

noncomputable def pt (z : ℤ × ℤ) : ℝ² := !₂[(z.1 : ℝ), (z.2 : ℝ)]

lemma pt_inj : Function.Injective pt := fun a b h => by
  simpa [pt, Prod.ext_iff] using h

lemma mem_line_of_cross (p q c : ℝ²) (hpq : p ≠ q)
    (h : (q 0 - p 0) * (c 1 - p 1) = (q 1 - p 1) * (c 0 - p 0)) :
    c ∈ line[ℝ, p, q] := by
  apply (mem_affineSpan_pair_iff_exists_lineMap_eq ..).2
  by_cases hx : q 0 - p 0 = 0
  · have hy : q 1 - p 1 ≠ 0 := fun hy => hpq (by ext i; fin_cases i <;> simp <;> linarith)
    refine ⟨(c 1 - p 1) / (q 1 - p 1), ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module'] <;> field_simp
    · rw [hx, zero_mul] at h
      have := (mul_eq_zero.mp h.symm).resolve_left hy
      rw [hx] at *; linarith
    · ring
  · refine ⟨(c 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i; fin_cases i <;> simp [AffineMap.lineMap_apply_module'] <;> field_simp
    · ring
    · linear_combination -h
lemma cross_of_mem_line (p q c : ℝ²) (h : c ∈ line[ℝ, p, q]) :
    (q 0 - p 0) * (c 1 - p 1) = (q 1 - p 1) * (c 0 - p 0) := by
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq ..).1 h
  simp [AffineMap.lineMap_apply_module']
  ring

def A0 : Finset (ℤ × ℤ) :=
  {(168,0),(280,560),(280,140),(420,630),(360,240),(504,672),(280,-280),(420,0),(840,840),(0,-840)}

def B0 : Finset (ℤ × ℤ) :=
  {(0,420),(840,3360),(336,336),(280,0),(420,315),(-840,-2520),(1000000,0),(1000000,1)}

lemma key : ∀ p ∈ A0, ∀ q ∈ A0, p ≠ q → ∃ c ∈ B0,
    (q.1 - p.1) * (c.2 - p.2) = (q.2 - p.2) * (c.1 - p.1) := by
  decide +kernel

end OMA

open Finset OMA in
theorem OMA.solution : type_of% @Erdos105.erdos_105.variants.hickerson := by
  intro h
  obtain ⟨p, hp, q, hq, hpq, hB⟩ := h (A0.image pt) (B0.image pt)
    ((disjoint_image pt_inj).mpr (by decide +kernel : Disjoint A0 B0))
    (by rw [card_image_of_injective _ pt_inj, card_image_of_injective _ pt_inj]; decide +kernel) fun hcol => by
    have hx := cross_of_mem_line _ _ _ (hcol.mem_affineSpan_of_mem_of_ne
      (mem_coe.2 (mem_image_of_mem _ (by decide +kernel : ((168,0) : ℤ × ℤ) ∈ A0)))
      (mem_coe.2 (mem_image_of_mem _ (by decide +kernel : ((280,560) : ℤ × ℤ) ∈ A0)))
      (mem_coe.2 (mem_image_of_mem _ (by decide +kernel : ((280,140) : ℤ × ℤ) ∈ A0)))
      (pt_inj.ne (by decide)))
    norm_num [pt] at hx
  obtain ⟨p0, hp0, rfl⟩ := mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := mem_image.mp hq
  obtain ⟨c, hc, hcross⟩ := key p0 hp0 q0 hq0 fun e => hpq (e ▸ rfl)
  exact hB (pt c) (mem_image_of_mem _ hc) (mem_line_of_cross _ _ _ hpq (by simp [pt]; exact_mod_cast hcross))
