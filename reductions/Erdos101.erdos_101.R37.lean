import FormalConjectures.ErdosProblems.«101»

-- Reduction Erdos101.erdos_101.R37 of Erdős Problem 101
-- Credit: @Hankyone

/-!
# Erdős 101 through the extremal core: only a near-extremal, robustly dense configuration is left

Write `t(S)` for the number of lines containing exactly four points of `S`. If the problem
fails, then `Θ = limsup t(S) / |S|²` over sets with no five collinear points is positive. The
classical way to use such a constant is to pass to an *extremal core*: a configuration that
nearly attains `Θ` and from which nothing can be removed cheaply.

* `H1` (a lemma, by maximising a potential): suppose every set of at least `M` points with no five
  collinear has `t ≤ (Θ + δ) |C|²`, and `S` is a much larger such set with `t(S) ≥ (Θ - δ) |S|²`.
  Then some `S' ⊆ S` with `|S'| ≥ |S| / √3` satisfies, for every `C ⊆ S'`,
  `t(S') - t(C) ≥ (Θ - 2δ) (|S'|² - |C|²)`. In words: deleting any `k` of the `m` points of `S'`
  destroys at least `(Θ - 2δ) k (2m - k)` four-point lines. For `k = 1` this is a minimum degree:
  every point of `S'` lies on at least `(Θ - 2δ) (2m - 1)` four-point lines of `S'`, half of the
  average `4 Θ m`. The proof takes `S'` maximising `t(X) - (Θ - 2δ) |X|²` over `X ⊆ S`; the two
  density bounds force `S'` to be large.
* `H2` (the remaining core): for every `Θ > 0` there are no arbitrarily large configurations with
  no five collinear points that are at the same time (i) robustly dense at level `Θ - δ` as above,
  in particular with every point on at least `(Θ - δ) (2 |S| - 1)` four-point lines, and
  (ii) nowhere denser than `Θ + δ`: every subset `C` of at least `M` points has
  `t(C) ≤ (Θ + δ) |C|²`. The solver chooses `δ`, as small as wanted.

The gain over the problem itself. The target is about all configurations. `H2` is about one very
rigid kind: the same constant `Θ` bounds the density of every large subset from above and the cost
of every deletion from below, up to `δ`. In particular the set of all points is the dense set
(the case `T = S` of the steps that assume a positive proportion of points of large degree), the
minimum degree is the sharp `2 Θ |S|`, and any structure found on a subset `C` (a curve, a
sub-grid, a pencil) that carries `t(C) > (Θ + δ) |C|²` lines, or whose removal costs fewer than
`(Θ - δ) (|S|² - |S \ C|²)` lines, is already a contradiction. `H2` follows from the problem at
once (take `C = ∅` in (i)), so nothing is lost.

`main` does the analysis: `Θ` is the infimum of the admissible upper densities, so `Θ + δ` is
admissible from some size `M` on while `Θ - δ` is beaten by arbitrarily large sets, and `H1`
turns such a set into a configuration contradicting `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R37

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Extraction of the extremal core. If `Θ + δ` bounds the density of four-point lines of every
set of at least `M` points, and a much larger set `S` has density at least `Θ - δ`, then a subset
`S'` of at least `|S| / √3` points is robustly dense: every point lies on at least
`(Θ - 2δ) (2 |S'| - 1)` four-point lines, and passing to any subset `C` loses at least
`(Θ - 2δ) (|S'|² - |C|²)` of them. -/
def H1 : Prop :=
  ∀ Θ δ : ℝ, 0 < δ → 2 * δ ≤ Θ → ∀ M : ℕ,
    (∀ C : Finset ℝ², M ≤ C.card → NonCollinearFor 5 (C : Set ℝ²) →
      ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ (Θ + δ) * (C.card : ℝ) ^ 2) →
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) → (M : ℝ) ^ 2 < δ * (S.card : ℝ) ^ 2 →
      (Θ - δ) * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      ∃ S' : Finset ℝ², S' ⊆ S ∧ S.card ^ 2 ≤ 3 * S'.card ^ 2 ∧
        (∀ p ∈ S', ∃ A : Finset (AffineSubspace ℝ ℝ²),
          (Θ - 2 * δ) * (2 * (S'.card : ℝ) - 1) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        (∀ C : Finset ℝ², C ⊆ S' →
          (Θ - 2 * δ) * ((S'.card : ℝ) ^ 2 - (C.card : ℝ) ^ 2) ≤
            ((linesWithPointsFor 4 (S' : Set ℝ²)).ncard : ℝ) -
              ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ))

/-- The core: for no `Θ > 0` are there arbitrarily large sets with no five collinear points in
which every point lies on at least `(Θ - δ) (2 |S| - 1)` four-point lines, every subset `C` costs
at least `(Θ - δ) (|S|² - |C|²)` four-point lines, and every subset of at least `M` points has at
most `(Θ + δ) |C|²` four-point lines. -/
def H2 : Prop :=
  ∀ Θ : ℝ, 0 < Θ → ∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (∀ p ∈ S, ∃ A : Finset (AffineSubspace ℝ ℝ²),
        (Θ - δ) * (2 * (S.card : ℝ) - 1) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ C : Finset ℝ², C ⊆ S →
        (Θ - δ) * ((S.card : ℝ) ^ 2 - (C.card : ℝ) ^ 2) ≤
          ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) -
            ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ)) →
      (∀ C : Finset ℝ², C ⊆ S → M ≤ C.card →
        ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ (Θ + δ) * (C.card : ℝ) ^ 2) →
      False

/-- A set of `n` points has at most `n²` four-point lines: each is spanned by a pair. -/
lemma lines_le_sq (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) S S :
        Finset (AffineSubspace ℝ ℝ²)) : Set (AffineSubspace ℝ ℝ²)) := by
    rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
    exact Finset.mem_coe.mpr (Finset.mem_image₂.mpr ⟨p, hp, q, hq, he⟩)
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  calc (linesWithPointsFor 4 (S : Set ℝ²)).ncard
      ≤ (Finset.image₂ (fun p q : ℝ² => line[ℝ, p, q]) S S).card := h1
    _ ≤ S.card * S.card := Finset.card_image₂_le ..
    _ = S.card ^ 2 := (sq _).symm

/-- The finite form of the problem: four-point lines are at most `ε |S|²` in large sets. -/
lemma finite_form (core : H1) (nocore : H2) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ) ^ 2 := by
  by_contra hne
  push Not at hne
  obtain ⟨ε, ep, dense⟩ := hne
  -- the admissible upper densities
  let A : Set ℝ := {θ | ∃ M : ℕ, ∀ C : Finset ℝ², M ≤ C.card →
    NonCollinearFor 5 (C : Set ℝ²) →
    ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ θ * (C.card : ℝ) ^ 2}
  have hA1 : (1 : ℝ) ∈ A := ⟨0, fun C _ _ => by
    rw [one_mul]
    exact_mod_cast lines_le_sq C⟩
  have hlow : ∀ θ ∈ A, ε ≤ θ := by
    rintro θ ⟨M, hM⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨S, hS, hnc, hd⟩ := dense (max M 1)
    have h := hM S ((le_max_left ..).trans hS) hnc
    have hone : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (le_max_right ..).trans hS
    have hpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  have hbdd : BddBelow A := ⟨ε, hlow⟩
  have hΘpos : 0 < sInf A := lt_of_lt_of_le ep (le_csInf ⟨1, hA1⟩ hlow)
  obtain ⟨δ, dp, hδ⟩ := nocore (sInf A) hΘpos
  have hmin : 0 < min δ (sInf A) := lt_min dp hΘpos
  have d1pos : 0 < min δ (sInf A) / 2 := by positivity
  have d1δ : 2 * (min δ (sInf A) / 2) ≤ δ := by
    have := min_le_left δ (sInf A)
    linarith
  have d1Θ : 2 * (min δ (sInf A) / 2) ≤ sInf A := by
    have := min_le_right δ (sInf A)
    linarith
  generalize min δ (sInf A) / 2 = δ₁ at d1pos d1δ d1Θ
  -- above the infimum: an eventual upper bound
  obtain ⟨θ, ⟨M, hM⟩, hθ⟩ :=
    exists_lt_of_csInf_lt ⟨1, hA1⟩ (show sInf A < sInf A + δ₁ by linarith)
  have hup : ∀ C : Finset ℝ², M ≤ C.card → NonCollinearFor 5 (C : Set ℝ²) →
      ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) ≤ (sInf A + δ₁) * (C.card : ℝ) ^ 2 :=
    fun C hC hnc =>
      (hM C hC hnc).trans (mul_le_mul_of_nonneg_right hθ.le (sq_nonneg _))
  obtain ⟨N, hN⟩ := hδ M
  -- below the infimum: arbitrarily large dense sets
  have hnot : ∀ M' : ℕ, ∃ C : Finset ℝ², M' ≤ C.card ∧ NonCollinearFor 5 (C : Set ℝ²) ∧
      (sInf A - δ₁) * (C.card : ℝ) ^ 2 < ((linesWithPointsFor 4 (C : Set ℝ²)).ncard : ℝ) := by
    intro M'
    by_contra hcon
    push Not at hcon
    have hmem : sInf A - δ₁ ∈ A := ⟨M', hcon⟩
    have := csInf_le hbdd hmem
    linarith
  obtain ⟨K, hK⟩ := exists_nat_ge (max (1 / δ₁) 1)
  have hK1 : 1 ≤ δ₁ * (K : ℝ) := by
    have h := (le_max_left (1 / δ₁) 1).trans hK
    rwa [div_le_iff₀' d1pos] at h
  have hK2 : (1 : ℝ) ≤ (K : ℝ) := (le_max_right (1 / δ₁) 1).trans hK
  obtain ⟨S, hS, hnc, hd⟩ := hnot (max (2 * N) (M * K + 1))
  have hbig : (M : ℝ) ^ 2 < δ₁ * (S.card : ℝ) ^ 2 := by
    have hc : (M : ℝ) * K + 1 ≤ (S.card : ℝ) := by
      exact_mod_cast (le_max_right ..).trans hS
    have hMK : (0 : ℝ) ≤ (M : ℝ) * K := by positivity
    have h2 : ((M : ℝ) * K) ^ 2 < (S.card : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) hMK (by norm_num)
    have h3 : (M : ℝ) ^ 2 ≤ δ₁ * ((M : ℝ) * K) ^ 2 := by
      have h4 : (1 : ℝ) ≤ δ₁ * (K : ℝ) * (K : ℝ) := by nlinarith
      have h5 : (M : ℝ) ^ 2 * 1 ≤ (M : ℝ) ^ 2 * (δ₁ * (K : ℝ) * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      calc (M : ℝ) ^ 2 = (M : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (M : ℝ) ^ 2 * (δ₁ * (K : ℝ) * (K : ℝ)) := h5
        _ = δ₁ * ((M : ℝ) * K) ^ 2 := by ring
    exact lt_of_le_of_lt h3 (mul_lt_mul_of_pos_left h2 d1pos)
  obtain ⟨S', hsub, hsize, hdeg, hrob⟩ := core (sInf A) δ₁ d1pos d1Θ M hup S hnc hbig hd.le
  have hN' : N ≤ S'.card := by
    by_contra hlt
    push Not at hlt
    have h2 : 2 * N ≤ S.card := (le_max_left ..).trans hS
    nlinarith
  have hncS' : NonCollinearFor 5 (S' : Set ℝ²) := hnc.subset (by exact_mod_cast hsub)
  refine hN S' hN' hncS' ?_ ?_ ?_
  · intro p hp
    obtain ⟨B, hB, hL⟩ := hdeg p hp
    refine ⟨B, le_trans ?_ hB, hL⟩
    have hone : (1 : ℝ) ≤ (S'.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨p, hp⟩
    nlinarith
  · intro C hC
    refine le_trans ?_ (hrob C hC)
    have hle : (C.card : ℝ) ≤ (S'.card : ℝ) := by exact_mod_cast Finset.card_le_card hC
    have hsq : (C.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
    nlinarith
  · intro C hC hMC
    refine (hup C hMC (hncS'.subset (by exact_mod_cast hC))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro core nocore
  apply IsLittleO.of_bound
  intro ε ep
  obtain ⟨N, hN⟩ := finite_form core nocore ε ep
  filter_upwards [eventually_ge_atTop N] with n large
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨U, uc, finite, cap, rfl⟩
    have eq : ((finite.toFinset : Finset ℝ²) : Set ℝ²) = U := finite.coe_toFinset
    have sc : finite.toFinset.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
    apply Nat.le_floor
    have h := hN finite.toFinset (sc ▸ large) (by rw [eq]; exact cap)
    rw [eq, sc] at h
    exact h
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R37

