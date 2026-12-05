import FormalConjectures.ErdosProblems.«1084»

/-!
Split the directions of the plane into six half-open sectors of 60 degrees. Two unit vectors in one sector are
at distance `< 1`, so each point has at most one neighbour in each sector. Three sectors (no two opposite) see every
unit edge once, so `E ≤ 3n - d₀ - d₁ - d₂`, with `d j` the number of points with no incoming edge in sector `j`.
The edges of one sector split the points into `d j` chains. A chain of sector 0 and a chain of sector 1 meet in at
most one point, hence `n ≤ d₀ d₁` and `E ≤ 3n - 2√n`. The plane uses coordinates with
`dist² = x² + xy + y²`, so no angles are needed.

Reused from the earlier proof (which had no author names): reduction by `ciSup_le'` and `Nat.le_floor`;
comparison of `unitDistNum` with a set of edges by unfolding `sym2` and `Quot.out`; the separation fact by
`edist_dist`; injectivity counting (`card_le_card_of_forall_subsingleton`); and the general idea of following
neighbours in two directions to deficient end points that determine the start (there: straight rays in regular
hexagons, giving `n ≤ (7 d)²`). The sectors, the chains and `n ≤ d₀ d₁` are new here and replace the angle analysis.
-/

open Finset Relation

set_option maxHeartbeats 999999 in
theorem OMA.solution : type_of% @Erdos1084.erdos_1084.variants.upper_d2 := by
  classical
  refine ⟨1, one_pos, fun n ν => ?_⟩
  have i := Real.one_le_sqrt.2 (Nat.one_le_cast.2 ν)
  have o := Real.sq_sqrt n.cast_nonneg
  suffices Erdos1084.f 2 n ≤ ⌊(3 * n - 2 * √n : ℝ)⌋₊ by linarith [(Nat.le_floor_iff (by nlinarith)).1 this]
  refine ciSup_le' fun S => ciSup_le' fun c => ciSup_le' fun w => Nat.le_floor ?_
  subst c
  let p (a : S) : ℝ := a.1 1 / √3 - a.1 0
  let q (a : S) : ℝ := a.1 1 / √3 + a.1 0
  let X (j : Fin 3) a := ![p a + q a, p a, -q a] j
  let Y (j : Fin 3) a := ![-p a, q a, p a + q a] j
  have d j a b : dist a.1 b.1 ^ 2 = (X j a - X j b) ^ 2 + (X j a - X j b) * (Y j a - Y j b) + (Y j a - Y j b) ^ 2 := by
    fin_cases j <;> simp [X, Y, p, q, EuclideanSpace.dist_sq_eq, Real.dist_eq] <;> ring_nf <;> norm_num <;> ring
  have v a : Y 0 a = -X 1 a ∧ X 2 a = -Y 1 a ∧ Y 2 a = X 0 a ∧ X 0 a = X 1 a + Y 1 a := by simp [X, Y, p, q]
  clear_value X Y
  let r j a b := dist a.1 b.1 = 1 ∧ X j a ≤ X j b ∧ Y j a < Y j b
  have k {j a b x y} (h : r j a b) (g : r j x y) : a = x ↔ b = y := by
    have W {x y} (z : ¬x = y) := (one_le_pow₀ (n := 2) (by simpa [edist_dist] using w x.2 y.2 (mt Subtype.ext z))).trans_eq (d j x y)
    have q {x y} (h : r j x y) : 1 ≤ X j y - X j x + Y j y - Y j x := by nlinarith [h.2, h.1 ▸ d j x y]
    have := q h
    have := q g
    have := h.1 ▸ d j a b
    have := g.1 ▸ d j x y
    constructor <;> rintro rfl <;> by_contra z <;> nlinarith [W z, h.2, g.2]
  choose δ ρ μ using fun j a => Set.exists_min_image {d | ReflTransGen (r j) d a} (Y j) (Set.toFinite _) ⟨a, .refl⟩
  have m j a b : ¬r j b (δ j a) := fun l => (μ j a b (.head l (ρ j a))).not_gt l.2.2
  have e {j a b} (h : ReflTransGen (r j) a b) : a = b ∨ X j a ≤ X j b ∧ Y j a < Y j b := by
    induction h <;> grind
  let D j : Finset S := {b | ∀ a, ¬ r j a b}
  have : #S ≤ #(D 0 ×ˢ D 1) := by
    rw [← card_attach]
    refine card_le_card_of_injOn (fun a => (δ 0 a, δ 1 a)) (by simp [D, Set.MapsTo, m]) fun a _ b _ h => ?_
    have T j (h : δ j a = δ j b) := (ReflTransGen.total_of_right_unique (r := r j) (fun _ _ _ h g => (k h g).1 rfl) (ρ j a) (h ▸ ρ j b)).imp e e
    have := T 0 (Prod.mk.inj h).1
    have := T 1 (Prod.mk.inj h).2
    grind
  have t x y (h : dist x.1 y.1 = 1) : ∃ j, r j x y ∨ r j y x := by
    by_contra! H
    simp only [r, h, dist_comm y.1 x.1, true_and] at H
    grind [H 0, H 1, H 2, d 0 x y, v x, v y]
  have : unitDistNum S ≤ #(univ.sigma fun j => (D j)ᶜ) := card_le_card_of_forall_subsingleton (fun k q => ∃ a, r q.1 a q.2 ∧ s(a.1, q.2.1) = k) (fun k ψ => by
    obtain ⟨μ, ρ⟩ := mem_filter.1 ψ
    have Q := Quot.out_eq k
    obtain ⟨x, y⟩ := mk_mem_sym2_iff.1 (Q.symm ▸ μ)
    obtain ⟨j, h | h⟩ := t ⟨_, x⟩ ⟨_, y⟩ ρ <;> exact ⟨⟨j, _⟩, by simp [D]; exact ⟨_, by assumption, h⟩, _, h, by first | exact Q | exact Sym2.eq_swap.trans Q⟩) fun q _ => by
    rintro _ ⟨_, a, h, rfl⟩ _ ⟨_, b, g, rfl⟩
    rw [(k h g).2 rfl]
  rw [card_sigma, Fin.sum_univ_three] at this
  have U j := (card_add_card_compl (D j)).trans (Fintype.card_coe S)
  rify [card_product] at *
  nlinarith [U 0, U 1, U 2, sq_nonneg (#(D 0) - #(D 1) : ℝ)]
