import OMAStatements.S_mo_208308
import Mathlib

open OMA.S_mo_208308

private theorem scale_bound {C : Type*} [Fintype C] [Nonempty C] (r : C → ℝ) (j : C) :
    |r j| ≤ rowScale r := by
  have h : |r j| ∈ Finset.univ.image (fun k : C => |r k|) :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  exact Finset.le_max' _ _ h

private theorem scale_attain {C : Type*} [Fintype C] [Nonempty C] (r : C → ℝ) :
    ∃ j, |r j| = rowScale r := by
  classical
  have h : rowScale r ∈ (Finset.univ.image (fun j : C => |r j|)) :=
    Finset.max'_mem _ (Finset.univ_nonempty.image _)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  exact ⟨j, hj⟩

private theorem eliminate_divide {R C : Type*} [DecidableEq R] (A : R → C → ℝ)
    (s : R → ℝ) (hs : ∀ i, 0 < s i) (U : Finset R) (k : C) (p : R) :
    eliminate (divideRows A s) U k p = divideRows (eliminate A U k p) s := by
  funext i j
  unfold eliminate divideRows
  by_cases hc : i ∈ U ∧ i ≠ p
  · simp only [if_pos hc]
    by_cases hpk : A p k = 0
    · simp [hpk]
    · field_simp [hpk, (hs i).ne', (hs p).ne']
  · simp only [if_neg hc]

private theorem trace_divide {R C : Type*} [DecidableEq R] (s : R → ℝ)
    (hs : ∀ i, 0 < s i) (steps : List (Finset R × C × R)) (A B : R → C → ℝ) :
    follows s A steps B ↔ follows (fun _ => 1) (divideRows A s) steps (divideRows B s) := by
  induction steps generalizing A with
  | nil =>
      change B = A ↔ divideRows B s = divideRows A s
      constructor
      · rintro rfl; rfl
      · intro h
        funext i j
        have e := congrFun (congrFun h i) j
        exact (div_left_inj' (hs i).ne').mp e
  | cons head rest ih =>
      obtain ⟨U,k,p⟩ := head
      simp [follows, divideRows, abs_div, abs_of_pos (hs _), (hs _).ne']
      intro hp hpk hineq
      rw [eliminate_divide A s hs, ← ih]

 theorem OMA.solution : type_of% @OMA.S_mo_208308.main := by
  constructor
  · intro C _ _ r a ha
    have hscale : rowScale (fun j => a * r j) = |a| * rowScale r := by
      obtain ⟨i, hi⟩ := scale_attain (fun j => a * r j)
      obtain ⟨j, hj⟩ := scale_attain r
      apply le_antisymm
      · rw [← hi, abs_mul]
        exact mul_le_mul_of_nonneg_left (scale_bound r i) (abs_nonneg a)
      · rw [← hj, ← abs_mul]
        exact scale_bound (fun j => a * r j) j
    refine ⟨hscale, fun j => ?_⟩
    rw [hscale, abs_mul, mul_div_mul_left _ _ (abs_ne_zero.mpr ha)]
  · intro R C _ _ _ A hA
    dsimp
    intro steps B
    apply trace_divide
    intro i
    obtain ⟨j, hj⟩ := hA i
    exact (abs_pos.mpr hj).trans_le (scale_bound (A i) j)
