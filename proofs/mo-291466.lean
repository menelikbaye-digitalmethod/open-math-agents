import OMAStatements.S_mo_291466
import Mathlib
open OMA.S_mo_291466
private theorem line {V : Type*} [Fintype V] [DecidableEq V] (g : V → ℝ) (a : V) (d : ℝ) (h : ∀ i, 0 < g i) : HasDerivAt (fun t => ∑ i, -Real.log (g i + (if i = a then d else 0) * t)) (-(d / g a)) 0 := by
 have H (i : V) := (((hasDerivAt_id (0:ℝ)).const_mul (if i = a then d else 0)).const_add (g i))
 have D (i : V) : HasDerivAt (fun t : ℝ => -Real.log (g i + (if i = a then d else 0) * t)) (if i = a then -(d / g i) else 0) 0 := by
  have K := (H i).log (by simpa using (h i).ne')
  by_cases e : i = a <;> simpa [e] using K.fun_neg
 simpa using HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => D i)
theorem OMA.solution : type_of% @OMA.S_mo_291466.main := by
 intro V O _ _ _ _ w l u C side x y a b c
 constructor
 · intro h
   constructor
   · convert line (gain w l u x y) a (w a c) h using 1
     funext t
     unfold utility
     apply Finset.sum_congr rfl
     intro i _
     by_cases e : i = a <;> simp [gain, e, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite] <;> ring_nf
   · convert line (gain w l u x y) a (w a c / l a b) h using 1
     funext t
     unfold utility
     apply Finset.sum_congr rfl
     intro i _
     by_cases e : i = a <;> simp [gain, e, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, Finset.sum_ite_irrel] <;> ring_nf
 · classical
   intro F P hF
   have pos (q : Plan V O) (hq : q ∈ F) : ∀ i, 0 < gain w l u (cache q) (fetch q) i := (Finset.mem_filter.mp hq).2.2.2.2.1
   have eqn (q : Plan V O) (hq : q ∈ F) : utility w l u (cache q) (fetch q) = -Real.log (P q) := by
     unfold utility P
     rw [Finset.sum_neg_distrib, Real.log_prod (fun i _ => (pos q hq i).ne')]
   obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp ((F.image P).max'_mem (hF.image P))
   refine ⟨p,hp,(eqn p hp).trans (by rw [ep]),?_⟩
   intro q hq
   rw [eqn p hp, eqn q hq, neg_le_neg_iff]
   apply Real.log_le_log (Finset.prod_pos (fun i _ => pos q hq i))
   rw [ep]
   exact Finset.le_max' _ _ (Finset.mem_image_of_mem P hq)
