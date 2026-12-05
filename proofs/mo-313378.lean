import OMAStatements.S_mo_313378
import Mathlib
open OMA.S_mo_313378 MeasureTheory ProbabilityTheory
private theorem pm (n : ℕ) : Measurable (pos n) := by
 induction n with
 | zero => exact measurable_const
 | succ n ih =>
   have h : Measurable (fun u : I (n+1) → ℝ => pos n (fun i => u (i.1.castSucc,i.2))) := ih.comp (measurable_pi_lambda _ (fun i => measurable_pi_apply (i.1.castSucc,i.2)))
   exact Measurable.ite (measurableSet_eq_fun h measurable_const) (measurable_pi_apply (Fin.last n,0)) (Measurable.ite (measurableSet_lt h measurable_const) ((h.add (measurable_pi_apply (Fin.last n,1))).min measurable_const) ((h.add (measurable_pi_apply (Fin.last n,2))).max measurable_const))
private theorem ev {Ω : Type} (X : ℕ × Fin 3 → Ω → ℝ) (n : ℕ) (w : Ω) : pos n (fun i => X (i.1.val,i.2) w) = walk X n w := by
 induction n with
 | zero => rfl
 | succ n ih => exact congrArg (fun x => step x _ _ _) ih
private theorem upper (x z m p t : ℝ) (h : 0 < t) : t < step x z m p ↔ x = 0 ∧ t < z ∨ 0 < x ∧ t < x+p := by unfold step; grind
private theorem lower (x z m p t : ℝ) (h : t < 0) : step x z m p < t ↔ x = 0 ∧ z < t ∨ x < 0 ∧ x+m < t := by unfold step; grind
private theorem atom (x z m p : ℝ) : step x z m p = 0 ↔ x = 0 ∧ z = 0 ∨ x < 0 ∧ 0 ≤ x+m ∨ 0 < x ∧ x+p ≤ 0 := by unfold step; grind
theorem OMA.solution : type_of% @OMA.S_mo_313378.main := by
 intro Ω _ μ _ X f hf hm hi hl n
 dsimp only
 let g : I (n+1) → ℕ × Fin 3 := fun i => (i.1.val,i.2)
 have hg : Function.Injective g := by
   intro a b h
   exact Prod.ext (Fin.ext (congrArg (@Prod.fst ℕ (Fin 3)) h)) (congrArg (@Prod.snd ℕ (Fin 3)) h)
 let U := fun w (i : I (n+1)) => X (g i) w
 have hU : Measurable U := measurable_pi_lambda _ fun i => hm _
 have law : μ.map U = paths f (n+1) := by
   change μ.map (fun w i => X (g i) w) = _
   rw [iIndepFun.map_fun_eq_pi_map (fun i => (hm (g i)).aemeasurable) (hi.precomp hg)]
   simp only [hl, paths, g]
 have push (s : Set ℝ) (hs : MeasurableSet s) : μ ((walk X (n+1)) ⁻¹' s) = paths f (n+1) ((pos (n+1)) ⁻¹' s) := by
   rw [← law, Measure.map_apply hU ((pm _) hs)]
   congr 1
   ext w
   exact Iff.of_eq (congrArg (fun y => y ∈ s) (ev X (n+1) w).symm)
 constructor
 · intro t ht
   refine (push (Set.Ioi t) measurableSet_Ioi).trans ?_
   congr 1; ext u; exact upper _ _ _ _ _ ht
 constructor
 · intro t ht
   refine (push (Set.Iio t) measurableSet_Iio).trans ?_
   congr 1; ext u; exact lower _ _ _ _ _ ht
 · refine (push {0} (measurableSet_singleton _)).trans ?_
   congr 1; ext u; exact atom _ _ _ _
