import FormalConjectures.Other.VCDimConvex

/-!
An intersection of open half-spaces shatters everything in `ℝ^{n+2}`.

* Tag each pair `(d, s)`, `s ⊆ [d+1]ⁿ`, by a natural number `e (d, s)` (there are countably many
  pairs) and attach to a grid point `i` the integer vector `w = (e (d, s), i) ∈ ℝ^{n+1}`.
* `C` is the set of `p` with `(1, w) ⬝ p < w ⬝ w` for every `w` attached to `(d, s, i)` with
  `i ∉ s`, so `C` is convex as an intersection of half-spaces; no strict convexity of a paraboloid
  epigraph, and no case split on boundary points, is needed.
* The point attached to `w` is `(-w ⬝ w, 2 w)`. It satisfies the inequality for `w'` iff
  `0 < (w - w') ⬝ (w - w')`, i.e. iff `w ≠ w'`. Hence it lies in `C` iff `i ∈ s`.

Reused from the incumbent proof (credited there to @TheWaler): the paraboloid lift, whose last
coordinate splits additively over the coordinates so that `y s + ∑ k, x k (i k)` is the point over
`(i, e s)` (with the same `x k m`, `y s` up to sign, scaling and coordinate order), the extra
coordinate `e s` holding an injective code of the set `s`, and recovering `s`, then `i`, from the
coordinates by injectivity.
New here: the half-space description of `C`, coding finite-grid sets by naturals instead of all
subsets of `ℕⁿ` by reals, and the dot product identity.
-/
open Matrix

theorem OMA.solution :
    type_of% @VCDimConvex.exists_convex_rn_add_two_vc_n_forall_not_hasAddVCNDimAtMost := by
  intro n
  obtain ⟨e, he⟩ := exists_injective_nat (Σ d, Set (Fin n → Fin (d + 1)))
  let w d s (i : Fin n → Fin (d + 1)) := vecCons (e ⟨d, s⟩ : ℝ) fun k => i k
  refine ⟨{p | ∀ d s i, i ∉ s → vecCons 1 (w d s i) ⬝ᵥ p < w d s i ⬝ᵥ w d s i},
    fun p hp q hq a b ha hb hab d s i h => ?_, fun d h => h
      (fun k m => vecCons (-m * m) (vecCons 0 (Pi.single k (m + m))))
      (fun s => vecCons (-e ⟨d, s⟩ ^ 2) (vecCons (2 * e ⟨d, s⟩) 0)) fun i s =>
        (forall₄_congr fun d' s' i' _ => (?_ : _ ↔ w d s i ≠ w d' s' i')).trans
          ⟨fun H => by_contra fun c => H _ _ _ c rfl, fun c d' s' i' h' H => ?_⟩⟩
  · simp_rw [dotProduct_add, dotProduct_smul]
    exact convex_Iio (w d s i ⬝ᵥ w d s i) (hp d s i h) (hq d s i h) ha hb hab
  · rw [← sub_ne_zero, ← dotProduct_self_star_pos_iff]
    simp [w, dotProduct, Fin.sum_univ_succ, add_mul, mul_sub, sub_mul, Finset.sum_add_distrib, mul_comm]
    grind
  · simp [w] at H
    cases he H.1
    exact h' ((by ext k; simpa using congrFun H.2 k : i = i') ▸ c)
