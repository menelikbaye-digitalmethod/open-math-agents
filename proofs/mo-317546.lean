import OMAStatements.S_mo_317546
import Mathlib

namespace MO317546
open OMA.S_mo_317546

abbrev T : Set (ℝ × ℝ) := convexHull ℝ {toR (0, 0), toR (3, 2), toR (1, 3)}

lemma toR_apply (x y : ℤ) : toR (x, y) = ((x : ℝ), (y : ℝ)) := rfl

lemma strict_of_interior (f : ℝ × ℝ →L[ℝ] ℝ) (hf : Function.Surjective f) (k : ℝ)
    (hv : ∀ x ∈ ({toR (0, 0), toR (3, 2), toR (1, 3)} : Set (ℝ × ℝ)), f x ≤ k)
    (x : ℝ × ℝ) (hx : x ∈ interior T) : f x < k := by
  have hT : T ⊆ f ⁻¹' Set.Iic k :=
    convexHull_min (fun y hy => hv y hy) ((convex_Iic k).linear_preimage f.toLinearMap)
  have h1 : x ∈ interior (f ⁻¹' Set.Iic k) := interior_mono hT hx
  rw [← (f.isOpenMap hf).preimage_interior_eq_interior_preimage f.continuous,
    interior_Iic] at h1
  exact h1

lemma interior_ineq (x : ℝ × ℝ) (hx : x ∈ interior T) :
    2 * x.1 < 3 * x.2 ∧ x.1 + 2 * x.2 < 7 ∧ 3 * x.1 > x.2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := strict_of_interior ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ -
      (3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun t => ⟨(t / 2, 0), by simp; ring⟩) 0
      (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl <;> simp [toR_apply] <;> norm_num) x hx
    simp at this; linarith
  · have := strict_of_interior (ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (fun t => ⟨(t, 0), by simp⟩) 7
      (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl <;> simp [toR_apply] <;> norm_num) x hx
    simp at this; linarith
  · have := strict_of_interior (ContinuousLinearMap.snd ℝ ℝ ℝ -
      (3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)
      (fun t => ⟨(0, t), by simp⟩) 0
      (by intro y hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl | rfl <;> simp [toR_apply] <;> norm_num) x hx
    simp at this; linarith

lemma lattice_interior (p : ℤ × ℤ) (hp : toR p ∈ interior T) :
    p = (1, 1) ∨ p = (1, 2) ∨ p = (2, 2) := by
  obtain ⟨h1, h2, h3⟩ := interior_ineq _ hp
  obtain ⟨x, y⟩ := p
  simp only [toR_apply] at h1 h2 h3
  have e1 : 2 * x < 3 * y := by exact_mod_cast h1
  have e2 : x + 2 * y < 7 := by exact_mod_cast h2
  have e3 : 3 * x > y := by exact_mod_cast h3
  have hx1 : 1 ≤ x := by omega
  have hx2 : x ≤ 2 := by omega
  interval_cases x <;> (have : y ≤ 2 := by omega) <;> (have : 1 ≤ y := by omega) <;>
    interval_cases y <;> simp_all <;> omega

lemma open_sub : {x : ℝ × ℝ | 2 * x.1 < 3 * x.2 ∧ x.1 + 2 * x.2 < 7 ∧ 3 * x.1 > x.2} ⊆ T := by
  rintro ⟨x1, x2⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  have hc := convex_convexHull ℝ ({toR (0, 0), toR (3, 2), toR (1, 3)} : Set (ℝ × ℝ))
  have := hc.sum_mem (t := Finset.univ)
    (w := ![(7 - x1 - 2 * x2) / 7, (3 * x1 - x2) / 7, (3 * x2 - 2 * x1) / 7])
    (z := ![toR (0, 0), toR (3, 2), toR (1, 3)])
    (by intro i _; fin_cases i <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
    (by intro i _; apply subset_convexHull; fin_cases i <;> simp)
  convert this using 1
  simp [Fin.sum_univ_three, toR_apply]
  constructor <;> ring

lemma mem_interior_T : toR (1, 1) ∈ interior T := by
  have ho : IsOpen ({x : ℝ × ℝ | 2 * x.1 < 3 * x.2} ∩
      ({x : ℝ × ℝ | x.1 + 2 * x.2 < 7} ∩ {x : ℝ × ℝ | x.2 < 3 * x.1})) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  exact interior_maximal open_sub ho (by simp [toR_apply]; norm_num)

lemma not_collinear : ¬ Collinear ℝ ({toR (0, 0), toR (3, 2), toR (1, 3)} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (p₀ := toR (0, 0)) (by simp)]
  rintro ⟨v, hv⟩
  obtain ⟨r, hr⟩ := hv (toR (3, 2)) (by simp)
  obtain ⟨s, hs⟩ := hv (toR (1, 3)) (by simp)
  simp only [toR_apply, vadd_eq_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Int.cast_ofNat, Int.cast_zero, add_zero, Int.cast_one] at hr hs
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hs1, hs2⟩ := hs
  have key : (r * v.1) * (s * v.2) - (r * v.2) * (s * v.1) = 0 := by ring
  rw [← hr1, ← hr2, ← hs1, ← hs2] at key
  norm_num at key

lemma mid_mem (p v q : ℤ × ℤ) (h : 2 * q.1 = p.1 + v.1 ∧ 2 * q.2 = p.2 + v.2) :
    toR q ∈ segment ℝ (toR p) (toR v) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  obtain ⟨h1, h2⟩ := h
  have e1 : (2 : ℝ) * q.1 = p.1 + v.1 := by exact_mod_cast h1
  have e2 : (2 : ℝ) * q.2 = p.2 + v.2 := by exact_mod_cast h2
  simp only [toR, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  constructor <;> linarith

theorem disproof : ¬ (type_of% @OMA.S_mo_317546.main) := by
  intro h
  obtain ⟨p, hp, hv⟩ := h (0, 0) (3, 2) (1, 3) not_collinear ⟨(1, 1), mem_interior_T⟩
  rcases lattice_interior p hp with rfl | rfl | rfl
  · rcases hv (1, 3) (by simp) (1, 2) (mid_mem _ _ _ (by decide)) with h | h <;> simp at h
  · rcases hv (3, 2) (by simp) (2, 2) (mid_mem _ _ _ (by decide)) with h | h <;> simp at h
  · rcases hv (0, 0) (by simp) (1, 1) (mid_mem _ _ _ (by decide)) with h | h <;> simp at h

end MO317546

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_317546.main) := MO317546.disproof
