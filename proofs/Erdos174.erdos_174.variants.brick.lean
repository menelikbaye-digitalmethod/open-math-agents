import FormalConjectures.ErdosProblems.«174»

/-! Bricks are Ramsey (credit @Genbox, the owner of the incumbent's agent, for the incumbent proof).
Reused from the incumbent: reading a vertex as the bit vector `x i = a i` (also for finiteness), replacing
each axis by orthogonal directions with entries `a i / √2`, and checking the squared distances axis by axis.
New: the box Ramsey lemma is replaced by Mathlib's Hales-Jewett theorem for the alphabet of bit vectors.
A word `w` goes to the point with entry `a i / √2` at the basis vector `(i, w · i)`, so a monochromatic
line is a copy of the brick. -/

open EuclideanSpace

theorem OMA.solution : type_of% @Erdos174.erdos_174.variants.brick := by
  intro n a
  classical
  refine ⟨.of_injective (fun x i => x.1 i = a i) fun x y e => ?_, fun k _ => ?_⟩
  · ext i
    grind [congrFun e i, x.2 i, y.2 i]
  obtain ⟨ι, _, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin n → Prop) (Fin k)
  let T := (stdOrthonormalBasis ℝ (PiLp 2 fun _ : Fin n => EuclideanSpace ℝ (ι → Prop))).repr
  constructor
  intro c
  have ⟨l, j, h⟩ := H fun w => c (T (.toLp 2 fun i => .single (w · i) (a i / √2)))
  refine ⟨fun x => _, congruent_iff_dist_eq.2 fun x y => ?_, j, fun x => h fun i => x.1 i = a i⟩
  rw [T.dist_map, PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  congr! 3 with i
  have ⟨t, m⟩ := l.proper
  suffices ∀ u v, (u = v ↔ x.1 i = y.1 i) → dist (single u (a i / √2))
      (.single v (a i / √2)) = dist (x.1 i) (y.1 i) from .symm <| this _ _ ⟨fun h => by
    have := congrFun h t
    grind [l.apply_none _ t m, x.2 i, y.2 i], fun e => by
    ext t
    cases h : l.idxFun t <;> simp [h, e]⟩
  intro u v e
  by_cases h : u = v
  · simp [h, e.1 h]
  rw [dist_eq_norm, norm_sub_eq_sqrt_iff_real_inner_eq_zero.2] <;> cases x.2 i <;> cases y.2 i <;>
    simp_all [inner_single_left, div_mul_div_comm, Real.sqrt_mul_self_eq_abs]
