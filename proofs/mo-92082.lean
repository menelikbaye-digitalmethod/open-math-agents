import OMAStatements.S_mo_92082
import Mathlib

namespace OMA.P_mo_92082

open Set
open scoped Topology

variable {m n : ℕ} {a : Fin n → Fin m → ℝ} {b : Fin n → ℝ}

private theorem dot_combination (v x y : Fin m → ℝ) (r s : ℝ) :
    dotProduct v (r • x + s • y) = r * dotProduct v x + s * dotProduct v y := by
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]

-- In a nonempty convex set, finitely many individually attainable strict
-- inequalities can be attained at one point by taking convex combinations.
private theorem exists_strict_point {F : Set (Fin m → ℝ)} (hF : Convex ℝ F)
    (hne : F.Nonempty) (hle : ∀ x ∈ F, ∀ i, dotProduct (a i) x ≤ b i)
    (I : Finset (Fin n)) :
    ∃ x ∈ F, ∀ i ∈ I, (∃ w ∈ F, dotProduct (a i) w < b i) →
      dotProduct (a i) x < b i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨x, hx, hstrict⟩ := ih
    by_cases hex : ∃ w ∈ F, dotProduct (a i) w < b i
    · obtain ⟨w, hw, hwi⟩ := hex
      let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w
      have hz : z ∈ F := convex_iff_add_mem.mp hF hx hw
        (by norm_num) (by norm_num) (by norm_num)
      refine ⟨z, hz, ?_⟩
      intro j hj hjex
      change dotProduct (a j) ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • w) < b j
      rw [dot_combination]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · linarith [hle x hx j]
      · linarith [hstrict j hj hjex, hle w hw j]
    · exact ⟨x, hx, fun j hj hjex => (Finset.mem_insert.mp hj).elim
        (fun hji => (hex (hji ▸ hjex)).elim) (fun hjI => hstrict j hjI hjex)⟩

-- A point satisfying the equalities at x can be extended past x on its line
-- without violating any of the finitely many strict inequalities at x.
private theorem exists_extension (x y : Fin m → ℝ)
    (hx : ∀ i, dotProduct (a i) x ≤ b i)
    (hy : ∀ i, dotProduct (a i) x = b i → dotProduct (a i) y = b i) :
    ∃ z : Fin m → ℝ, (∀ i, dotProduct (a i) z ≤ b i) ∧ x ∈ openSegment ℝ y z := by
  let S := ⋂ i : {i : Fin n // dotProduct (a i) x < b i},
    {t : ℝ | dotProduct (a i.val) x + t * (dotProduct (a i.val) x - dotProduct (a i.val) y)
      < b i.val}
  have hopen : IsOpen S := by
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (continuous_const.add (continuous_id.mul continuous_const)) continuous_const
  have hzero : (0 : ℝ) ∈ S := by
    apply mem_iInter.mpr
    intro i
    simpa only [mem_ofPred_eq, zero_mul, add_zero] using i.property
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htS : t ∈ S := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith)
  let z := (1 + t) • x - t • y
  refine ⟨z, ?_, ?_⟩
  · intro i
    change dotProduct (a i) ((1 + t) • x - t • y) ≤ b i
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rcases lt_or_eq_of_le (hx i) with hi | hi
    · have hit := mem_iInter.mp htS ⟨i, hi⟩
      change dotProduct (a i) x + t * (dotProduct (a i) x - dotProduct (a i) y) < b i at hit
      linarith
    · rw [hi, hy i hi]
      linarith
  · have hd : 1 + t ≠ 0 := by positivity
    refine ⟨t / (1 + t), (1 + t)⁻¹, by positivity, by positivity, ?_, ?_⟩
    · field_simp
      <;> ring
    · ext j
      change t / (1 + t) * y j + (1 + t)⁻¹ * ((1 + t) * x j - t * y j) = x j
      field_simp
      <;> ring

private theorem face_iff (F : Set (Fin m → ℝ)) :
    (Convex ℝ F ∧ IsExtreme ℝ {x | ∀ i, dotProduct (a i) x ≤ b i} F) ↔
    F = ∅ ∨ ∃ I : Finset (Fin n),
      F = {x | (∀ i, dotProduct (a i) x ≤ b i) ∧ ∀ i ∈ I, dotProduct (a i) x = b i} := by
  classical
  constructor
  · rintro ⟨hc, he⟩
    by_cases hne : F.Nonempty
    · obtain ⟨x, hx, hstrict⟩ := exists_strict_point hc hne (fun w hw => he.subset hw) Finset.univ
      let I := Finset.univ.filter (fun i => dotProduct (a i) x = b i)
      right
      refine ⟨I, Set.Subset.antisymm ?_ ?_⟩
      · intro w hw
        have hwP : ∀ i, dotProduct (a i) w ≤ b i := he.subset hw
        refine ⟨hwP, fun i hi => ?_⟩
        have heq := (Finset.mem_filter.mp hi).2
        by_contra hneq
        exact (ne_of_lt (hstrict i (Finset.mem_univ i)
          ⟨w, hw, lt_of_le_of_ne (hwP i) hneq⟩)) heq
      · rintro y ⟨hyP, hy⟩
        obtain ⟨z, hzP, hxseg⟩ := exists_extension x y (he.subset hx)
          (fun i hi => hy i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
        exact he.left_mem_of_mem_openSegment hyP hzP hx hxseg
    · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)
  · rintro (rfl | ⟨I, rfl⟩)
    · refine ⟨convex_empty, ⟨empty_subset _, ?_⟩⟩
      intro x hx y hy z hz _
      exact hz.elim
    · constructor
      · apply convex_iff_add_mem.mpr
        rintro x ⟨hx, hxI⟩ y ⟨hy, hyI⟩ r s hr hs hrs
        refine ⟨fun i => ?_, fun i hi => ?_⟩
        · rw [dot_combination]
          calc
            r * dotProduct (a i) x + s * dotProduct (a i) y ≤ r * b i + s * b i :=
              add_le_add (mul_le_mul_of_nonneg_left (hx i) hr) (mul_le_mul_of_nonneg_left (hy i) hs)
            _ = b i := by rw [← add_mul, hrs, one_mul]
        · rw [dot_combination, hxI i hi, hyI i hi, ← add_mul, hrs, one_mul]
      · refine ⟨fun _ hx => hx.1, ?_⟩
        rintro x hx y hy z ⟨_, hzI⟩ ⟨r, s, hr, hs, hrs, rfl⟩
        refine ⟨hx, fun i hi => ?_⟩
        have heq := hzI i hi
        rw [dot_combination] at heq
        by_contra hneq
        have hlt := add_lt_add_of_lt_of_le
          (mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx i) hneq) hr)
          (mul_le_mul_of_nonneg_left (hy i) hs.le)
        rw [← add_mul, hrs, one_mul] at hlt
        exact (ne_of_lt hlt) heq

end OMA.P_mo_92082

theorem OMA.solution : type_of% @OMA.S_mo_92082.main := by
  intro m n k a _ _ _ _ F
  exact OMA.P_mo_92082.face_iff (a := a) (b := OMA.S_mo_92082.bound k) F
