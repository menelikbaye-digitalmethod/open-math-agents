import FormalConjectures.Wikipedia.SquarePacking

/-!
An explicit fifteen-disk packing, using a central regular pentagon of side two
and ten outer centers in five pairs. Put t = sqrt(5) and a = sqrt(1 + 2/t).
The central pentagon has vertices (1,a), (-1,a), (-(t+1)/2,a*(t-3)/2),
(0,a*(1-t)), and ((t+1)/2,a*(t-3)/2). Each outer pair is obtained by moving
both endpoints of an edge outward by two units along its unit normal.

All coordinates are polynomial in t and a with rational coefficients.
The identities t^2 = 5 and a^2 = 1 + 2*t/5 reduce the distance checks to
polynomial inequalities. The resulting centers have norm at most
sqrt(6 + 2/t + 4*a), so translating the open unit disk gives the target.

Construction: Graham, Lubachevsky, Nurmela, and Ostergard,
Dense packings of congruent circles in a circle (1998), Figure 2.
Credit: @rleshner.
-/

namespace OMA.Packing15
open SquarePacking

noncomputable def cx (t a : ℝ) : Fin 15 → ℝ :=
  ![1, -1, -(t+1)/2, 0, (t+1)/2,
    1, a*(t-5)/2-1, a*(5-3*t)/2-(t+1)/2,
    a*(3*t-5)/2, a*(5-t)/2+(t+1)/2,
    -1, a*(t-5)/2-(t+1)/2, a*(5-3*t)/2,
    a*(3*t-5)/2+(t+1)/2, a*(5-t)/2+1]

noncomputable def cy (t a : ℝ) : Fin 15 → ℝ :=
  ![a, a, a*(t-3)/2, a*(1-t), a*(t-3)/2,
    a+2, a+(t-1)/2, a*(t-3)/2-(t+1)/2,
    a*(1-t)-(t+1)/2, a*(t-3)/2+(t-1)/2,
    a+2, a*(t-3)/2+(t-1)/2, a*(1-t)-(t+1)/2,
    a*(t-3)/2-(t+1)/2, a+(t-1)/2]

set_option maxHeartbeats 8000000 in
lemma separated (t a : ℝ) (ht : t^2 = 5) (ha : a^2 = 1+2*t/5)
    (ht0 : 0 ≤ t) (ht3 : t ≤ 3) (ha0 : 0 ≤ a) :
    ∀ i j : Fin 15, i ≠ j → 4 ≤ (cx t a i-cx t a j)^2+(cy t a i-cy t a j)^2 := by
  have hat : a*t ≤ 3*a := by nlinarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> try { norm_num at hij }
  all_goals norm_num [cx, cy]
  all_goals ring_nf
  all_goals try simp only [ht, ha]
  all_goals ring_nf
  all_goals try simp only [ht]
  all_goals nlinarith only [ht0, ht3, ha0, hat]

set_option maxHeartbeats 2000000 in
lemma bounded (t a : ℝ) (ht : t^2 = 5) (ha : a^2 = 1+2*t/5)
    (ha0 : 0 ≤ a) (i : Fin 15) :
    (cx t a i)^2+(cy t a i)^2 ≤ 6+2*t/5+4*a := by
  fin_cases i <;> norm_num [cx, cy] <;>
    ring_nf <;> (try simp only [ht, ha]) <;> ring_nf <;> (try simp only [ht]) <;>
    nlinarith only [ha0]

lemma mc (p : EuclideanSpace ℝ (Fin 2)) (r : NNReal) : p ∈ SquarePacking.Circle r ↔ ‖p‖ < r := by
  simp [SquarePacking.Circle, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [← Real.sqrt_lt_sqrt_iff (by positivity), Real.sqrt_sq r.coe_nonneg]

lemma L (t a r : NNReal) (ht : t^2 = 5) (ha : a^2 = 1+2/t) (hr : r^2 = 6+2/t+4*a) :
    Nonempty (Packing 15 UnitCircle (SquarePacking.Circle (1+r))) := by
  have ht' : (t:ℝ)^2 = 5 := by exact_mod_cast ht
  have h5 : (2:ℝ)/t = 2*t/5 := by grind
  have ha' : (a:ℝ)^2 = 1+2*t/5 := by linarith
  have s := separated t a ht' ha' t.2 (by nlinarith [t.2]) a.2
  have b := bounded t a ht' ha' a.2
  refine ⟨⟨fun i => IsometryEquiv.addRight (!₂[cx t a i, cy t a i] : EuclideanSpace ℝ (Fin 2)), ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro y ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    have hp' : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [UnitCircle, SquarePacking.Circle] using hp
    have hq' : q 0 ^ 2 + q 1 ^ 2 < 1 := by simpa [UnitCircle, SquarePacking.Circle] using hq
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hpq
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hpq
    simp only [IsometryEquiv.addRight_apply, PiLp.add_apply] at e0 e1
    have hs := s i j hij
    have d0 : cx t a i - cx t a j = q 0 - p 0 := by simp at e0; linarith
    have d1 : cy t a i - cy t a j = q 1 - p 1 := by simp at e1; linarith
    rw [d0, d1] at hs
    nlinarith [sq_nonneg (p 0+q 0), sq_nonneg (p 1+q 1)]
  · rintro i y ⟨p, hp, rfl⟩
    refine (mc _ _).2 ((norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ((mc _ 1).1 hp) ?_))
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    simp [Fin.sum_univ_two]
    nlinarith [b i]

end OMA.Packing15

open OMA.Packing15

theorem OMA.solution : type_of% @SquarePacking.fifteen_circle_packing_in_circle_bound :=
  L _ _ _ (NNReal.sq_sqrt _) (NNReal.sq_sqrt _) (NNReal.sq_sqrt _)
