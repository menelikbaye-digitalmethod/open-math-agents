import OMAStatements.S_oeis_a144841

/-!
# Disproof of the region formula in OEIS A144841 at n = 5

The statement asks that the maximal number of regions into which the planes through all triples of
`n` points on a sphere cut the open ball is `280 C(n,9) + 10 C(n,6) + 6 C(n,4) + C(n,3) + 1`.
For `n = 5` this is `41`, but five integer points on the sphere of radius `21` already give at least
`42` regions (in fact `54`, matching the 2025 report quoted in the statement).

Certificate: five points `zP` on `x^2 + y^2 + z^2 = 21^2`, no four coplanar, and `42` integer points
`zT` strictly inside the ball, off all ten planes, with pairwise distinct sign patterns. Points in
one connected component of the cut ball lie on the same side of every plane (the side function is
continuous and nonvanishing there, so its positivity set is clopen), hence the `42` test points lie in
`42` distinct components. All integer facts are checked by `decide`.
-/

namespace A144841D

open OMA.S_oeis_a144841

/-- Five integer points on the sphere of radius 21. -/
def zP : Fin 5 → Point ℤ := ![(-5, -20, -4), (8, -16, 11), (21, 0, 0), (-20, -5, -4), (9, -6, -18)]

/-- Forty-two integer test points inside the ball, with pairwise distinct sign patterns. -/
def zT : Fin 42 → Point ℤ := ![(0, -13, 7), (-7, 0, 12), (0, 0, -2), (-16, 0, 4), (0, 0, 0), (-19, -1, -7), (-5, -11, 4), (0, -6, -14), (-19, -7, -4), (0, -6, -15), (0, -3, -3), (0, 0, -17), (-18, -9, -5), (0, -10, -3), (0, -3, 0), (0, -2, -3), (0, -11, 0), (0, -5, 0), (0, -14, -10), (0, -17, -4), (-1, -20, 0), (0, -19, 3), (-2, -19, 0), (0, -16, -9), (0, -14, -13), (0, -18, 0), (0, -17, 0), (1, -15, -4), (1, -17, 0), (4, -16, -3), (0, -18, -8), (2, -15, -3), (1, -20, 0), (1, -20, 2), (3, -17, 11), (4, -6, -18), (5, -15, 10), (18, -3, 2), (9, -10, 0), (7, -10, -4), (6, -5, -18), (8, -11, 0)]

/-- Integer points as real points. -/
def cast3 (a : Point ℤ) : Point ℝ := ((a.1 : ℝ), (a.2.1 : ℝ), (a.2.2 : ℝ))

theorem side_cast (a b c x : Point ℤ) :
    side (cast3 a) (cast3 b) (cast3 c) (cast3 x) = ((side a b c x : ℤ) : ℝ) := by
  simp only [side, cast3]
  push_cast
  ring

theorem sq_cast (a : Point ℤ) : OMA.S_oeis_a144841.sq (cast3 a) = ((OMA.S_oeis_a144841.sq a : ℤ) : ℝ) := by
  simp only [OMA.S_oeis_a144841.sq, cast3]
  push_cast
  ring

theorem cast3_injective : Function.Injective cast3 := by
  rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ h
  simp only [cast3, Prod.mk.injEq, Int.cast_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3
  rfl

/-- The real configuration. -/
def p : Fin 5 → Point ℝ := fun i => cast3 (zP i)

theorem zP_sphere : ∀ i, OMA.S_oeis_a144841.sq (zP i) = 441 := by decide

theorem zP_inj : Function.Injective zP := by decide

theorem zP_gen : ∀ i j k l : Fin 5, i < j → j < k → k < l → side (zP i) (zP j) (zP k) (zP l) ≠ 0 := by
  decide

theorem p_valid : valid (21 : ℝ) p := by
  refine ⟨by norm_num, cast3_injective.comp zP_inj, fun i => ?_, fun i j k l hij hjk hkl => ?_⟩
  · simp only [p, sq_cast, zP_sphere]
    norm_num
  · simp only [p, side_cast]
    exact_mod_cast zP_gen i j k l hij hjk hkl

theorem zT_ball : ∀ t, OMA.S_oeis_a144841.sq (zT t) < 441 := by decide

set_option maxRecDepth 100000 in
theorem zT_off : ∀ t, ∀ i j k : Fin 5, i < j → j < k → side (zP i) (zP j) (zP k) (zT t) ≠ 0 := by
  decide +kernel

/-- The test points as points of the cut ball. -/
def tp (t : Fin 42) : Cut (21 : ℝ) p :=
  ⟨cast3 (zT t), by
    refine ⟨?_, fun i j k hij hjk => ?_⟩
    · rw [sq_cast]
      have := zT_ball t
      norm_num
      exact_mod_cast this
    · simp only [p, side_cast]
      exact_mod_cast zT_off t i j k hij hjk⟩

/-- Points in one connected component lie on the same side of every plane. -/
theorem same_side (i j k : Fin 5) (hij : i < j) (hjk : j < k) (x y : Cut (21 : ℝ) p)
    (h : ConnectedComponents.mk x = ConnectedComponents.mk y)
    (hx : 0 < side (p i) (p j) (p k) x.1) : 0 < side (p i) (p j) (p k) y.1 := by
  set f : Cut (21 : ℝ) p → ℝ := fun z => side (p i) (p j) (p k) z.1 with hf
  have hcont : Continuous f := by
    simp only [hf, side]
    fun_prop
  have hne : ∀ z, f z ≠ 0 := fun z => z.2.2 i j k hij hjk
  have hU : IsClopen {z | 0 < f z} := by
    constructor
    · have : {z | 0 < f z} = {z | 0 ≤ f z} := by
        ext z
        simp only [Set.mem_ofPred_eq]
        exact ⟨le_of_lt, fun h0 => lt_of_le_of_ne h0 (Ne.symm (hne z))⟩
      rw [this]
      exact isClosed_le continuous_const hcont
    · exact isOpen_lt continuous_const hcont
  have hsub := hU.connectedComponent_subset (x := x) hx
  rw [ConnectedComponents.coe_eq_coe.mp h] at hsub
  exact hsub mem_connectedComponent

set_option maxRecDepth 100000 in
theorem zT_sep : ∀ s t : Fin 42, s ≠ t → ∃ i j k : Fin 5, i < j ∧ j < k ∧
    ((0 < side (zP i) (zP j) (zP k) (zT s) ∧ ¬ 0 < side (zP i) (zP j) (zP k) (zT t)) ∨
     (¬ 0 < side (zP i) (zP j) (zP k) (zT s) ∧ 0 < side (zP i) (zP j) (zP k) (zT t))) := by
  decide +kernel

theorem attain : attainable 5 42 := by
  refine ⟨21, p, p_valid, ⟨⟨fun t => ConnectedComponents.mk (tp t), fun s t hst => ?_⟩⟩⟩
  by_contra hne
  obtain ⟨i, j, k, hij, hjk, hcase⟩ := zT_sep s t hne
  have key : ∀ u v : Fin 42, ConnectedComponents.mk (tp u) = ConnectedComponents.mk (tp v) →
      0 < side (zP i) (zP j) (zP k) (zT u) → 0 < side (zP i) (zP j) (zP k) (zT v) := by
    intro u v huv hu
    have hu' : 0 < side (p i) (p j) (p k) (tp u).1 := by
      simp only [tp, p, side_cast]
      exact_mod_cast hu
    have := same_side i j k hij hjk (tp u) (tp v) huv hu'
    simp only [tp, p, side_cast] at this
    exact_mod_cast this
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (key s t hst h1)
  · exact h1 (key t s hst.symm h2)

theorem disproof_main : ¬ (∀ n : Nat, IsGreatest {m | attainable n m} (formula n)) := by
  intro h
  have h42 : 42 ≤ formula 5 := (h 5).2 attain
  revert h42
  decide

end A144841D

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a144841.main) := A144841D.disproof_main
