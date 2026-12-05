import OMAStatements.S_mo_409102
import Mathlib
open OMA.S_mo_409102 MeasureTheory Set
noncomputable section
private def spike {E : Type*} (p x : E) : WithTop ℝ := by
  classical exact if x = p then (0 : ℝ) else ⊤
private theorem good {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] (p : E) : Admissible (spike p) := by
  classical
  have hp : spike p p = (0 : ℝ) := by simp [spike]
  obtain ⟨q,hq⟩ := exists_ne p
  refine ⟨⟨0, fun x => ?_⟩, ?_, ?_, ⟨p, by simp [hp]⟩, ⟨q, by simp [spike,hq]⟩, ⟨p, le_of_eq hp⟩⟩
  · by_cases h : x = p <;> simp [spike,h]
  · have he : {z : E × ℝ | spike p z.1 ≤ (z.2 : WithTop ℝ)} = {p} ×ˢ Ici (0 : ℝ) := by
      ext z
      by_cases h : z.1 = p <;> simp [spike,h]
    rw [he]
    exact (convex_singleton p).prod (convex_Ici _)
  · apply lowerSemicontinuous_iff_isClosed_preimage.mpr
    intro y
    by_cases ht : y = ⊤
    · simp [ht]
    by_cases hy : (0 : WithTop ℝ) ≤ y
    · have he : spike p ⁻¹' Iic y = {p} := by
        ext x
        by_cases h : x = p <;> simp [spike,h,ht,hy]
      rw [he]; exact isClosed_singleton
    · have he : spike p ⁻¹' Iic y = ∅ := by
        ext x
        by_cases h : x = p <;> simp [spike,h,ht,lt_of_not_ge hy]
      rw [he]; exact isClosed_empty

private theorem escape (b : ℝ) (s : Set ℝ) (hs : s.Countable) : ∃ r, b < r ∧ r ∉ s := by
  let f := fun x : ℝ => b + Real.exp x
  have hf : Function.Injective f := fun x y he => Real.exp_injective (add_left_cancel he)
  by_contra! H
  have hu : (univ : Set ℝ).Countable := (hs.preimage hf).mono (fun x _ => H (f x) (by simp [f,Real.exp_pos]))
  exact Set.not_countable_univ hu

theorem OMA.solution : type_of% @OMA.S_mo_409102.main := by
  classical
  intro Ω m μ inst query out
  let tr := history query (fun _ => (⊤ : WithTop ℝ))
  let a := out tr
  let k : ℝ →+ H μ := Lp.const 2 μ
  have hn (r : ℝ) : ‖k r‖ = |r| := by simp [k, Lp.norm_const, Real.norm_eq_abs]
  have hi : Function.Injective k := by
    intro x y h
    have hz : k (x-y) = 0 := by simp [map_sub,h]
    have hnz := hn (x-y)
    rw [hz,norm_zero,eq_comm,abs_eq_zero,sub_eq_zero] at hnz
    exact hnz
  have : Nontrivial (H μ) := ⟨⟨k 0,k 1,fun h => zero_ne_one (hi h)⟩⟩
  let bad := k ⁻¹' range (fun n => query (tr n))
  have hb : bad.Countable := (countable_range _).preimage hi
  obtain ⟨r,hr,hnr⟩ := escape (‖a‖ + 1) bad hb
  let p := k r
  have miss (n : ℕ) : query (tr n) ≠ p := fun e => hnr ⟨n,e⟩
  have same : history query (spike p) = tr := by
    funext n
    induction n with
    | zero => rfl
    | succ n ih => change history query (spike p) n ++ [_] = tr n ++ [⊤]; rw [ih]; simp [spike,miss]
  refine ⟨spike p,good p,p,by simp [spike],?_,?_⟩
  · intro x hx
    by_cases e : x = p
    · simp [e]
    · simp [spike,e] at hx
  · rw [same]
    change 1 < dist a p
    have ht := dist_triangle p a 0
    rw [dist_zero_right,dist_zero_right,dist_comm p a] at ht
    change ‖k r‖ ≤ _ at ht
    rw [hn] at ht
    linarith [le_abs_self r]
