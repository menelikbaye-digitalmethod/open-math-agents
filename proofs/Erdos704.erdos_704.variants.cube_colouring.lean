import FormalConjectures.ErdosProblems.«704»

/-! Colour `x` by the floors of the coordinates of `√n • x`, modulo `⌈√n⌉ + 1`.

For `x`, `y` at distance one the scaled points have distance `√n`, so some scaled coordinates differ
by at least one (averaging), while all differ by at most `√n`. Equal colours would force equal floors
and hence a gap below one. The colouring, the averaging step and the divisibility argument are reused
from the previous proof in this repository; scaling the points first makes the sum and coordinate
bounds direct consequences of `EuclideanSpace.dist_sq_eq` and `PiLp.dist_apply_le`, and Mathlib's
`Int.eq_zero_of_abs_lt_dvd` and `Int.abs_sub_lt_one_of_floor_eq_floor` replace the floor lemma. -/

open SimpleGraph Finset

theorem OMA.solution : type_of% @Erdos704.erdos_704.variants.cube_colouring := by
  refine fun n => ⟨_, Coloring.colorable ⟨fun x (i : Fin n) => (⌊(√n • x) i⌋ : ZMod (⌈√n⌉₊ + 1)),
    fun {x y} (h : dist x y = 1) e => ?_⟩, ?_⟩
  · have d : dist (√n • x) (√n • y) = √n := by simp [dist_smul₀, h]
    generalize √n • x = u, √n • y = v at d e
    have ⟨i, _, a⟩ := exists_le_of_sum_le (f := 1)
      (nonempty_iff_ne_empty.2 fun k => by simp [EuclideanSpace.dist_eq, k] at h)
      (show _ ≤ ∑ i, dist (u i) (v i) ^ 2 by simp [← EuclideanSpace.dist_sq_eq, d])
    refine a.not_gt <| (sq_lt_one_iff₀ dist_nonneg).2 <| Int.abs_sub_lt_one_of_floor_eq_floor <|
      .symm <| sub_eq_zero.1 <| Int.eq_zero_of_abs_lt_dvd
        ((ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun e i)) ?_
    rify
    grind [Nat.le_ceil √n, Int.floor_le, Int.sub_one_lt_floor, Real.dist_eq, PiLp.dist_apply_le u v i]
  · simp
    gcongr ?_ ^ _
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg n)]
