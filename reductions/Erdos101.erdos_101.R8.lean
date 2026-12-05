import FormalConjectures.ErdosProblems.«101»

/-!
# Inversive geometry reduction of Erdős Problem 101 to four-point circles through the origin

This reduction transforms planar four-point line configurations into four-point
concyclic configurations on circles passing through the origin via unit-circle
inversion `ι_o(p) = (p - o) / ‖p - o‖²` about an off-arrangement center `o ∈ ℝ²`.

Unconditionally, we prove:
1. `inversion_involutive`: for any `p ≠ o`, `q = ((p 0 - o 0)^2 + (p 1 - o 1)^2)⁻¹ • (p - o)`
   is nonzero and satisfies `((q 0)^2 + (q 1)^2)⁻¹ • q + o = p`.
2. `inversion_line_iff_origin_circle`: for `p ≠ o` and `u ∈ ℝ²`, the affine line
   equation `u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1` holds if and only if
   `q = ι_o(p)` lies on the origin-passing circle `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1`
   (of center `(1 / 2) • u` and radius `‖u‖ / 2`).
3. `inversion_origin_circle_five_free`: if `S` is five-free (`NonCollinearFor 5 S`)
   and `o ∉ S`, then no origin-passing circle (`u ≠ 0`) contains five points of
   the inverted set `Sstar = S.image ι_o`.

The reduction splits `Erdos101.erdos_101` into:
- `H1`: Choosing an off-arrangement inversion center `o` avoiding all spanned
  lines of `S` and mapping `S` and `linesWithPointsFor 4 S` injectively into a
  five-circle-free inverted point set `Sstar ⊆ ℝ² \ {0}` and a family `U ⊆ ℝ² \ {0}`
  of exact four-point origin-circles with `(linesWithPointsFor 4 S).ncard ≤ U.card`.
- `H2`: Subquadratic upper bound `|U| ≤ ε |Sstar|²` for four-point circles
  through the origin in any large set `Sstar ⊆ ℝ² \ {0}` with no five points on
  any circle through the origin.
-/

namespace OMA.R_Erdos101_erdos_101_R8

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Off-arrangement unit-circle inversion: every finite five-free point set `S`
admits an inverted set `Sstar ⊆ ℝ² \ {0}` of the same cardinality with no five
points on any circle through the origin and a family `U ⊆ ℝ² \ {0}` of at least
`(linesWithPointsFor 4 S).ncard` exact four-point circles through the origin. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∃ Sstar U : Finset ℝ²,
      Sstar.card = S.card ∧
      (0 : ℝ²) ∉ Sstar ∧
      (∀ u : ℝ², u ≠ 0 →
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) ∧
      (∀ u ∈ U, u ≠ 0 ∧
        (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ U.card

/-- Subquadratic bound on four-point circles through the origin: for every
`ε > 0`, every sufficiently large finite set `Sstar ⊆ ℝ² \ {0}` with no five
points on any circle through the origin determines at most `ε |Sstar|²` exact
four-point circles through the origin. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Sstar U : Finset ℝ²,
    N ≤ Sstar.card → (0 : ℝ²) ∉ Sstar →
    (∀ u : ℝ², u ≠ 0 →
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4) →
    (∀ u ∈ U, u ≠ 0 ∧
      (Sstar.filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card = 4) →
    (U.card : ℝ) ≤ ε * (Sstar.card : ℝ) ^ 2

/-- Positive squared Euclidean distance for distinct points `p ≠ o` in `ℝ²`. -/
lemma sq_dist_pos {o p : ℝ²} (hpo : p ≠ o) :
    0 < (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := by
  have hne : p 0 - o 0 ≠ 0 ∨ p 1 - o 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hpo
    ext i
    fin_cases i
    · change p 0 = o 0; linarith [h.1]
    · change p 1 = o 1; linarith [h.2]
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)

/-- Unit-circle inversion centered at `o` is nonvanishing and involutive on `ℝ² \ {o}`. -/
theorem inversion_involutive {o p : ℝ²} (hpo : p ≠ o) :
    let q : ℝ² := (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)
    q ≠ 0 ∧ (((q 0) ^ 2 + (q 1) ^ 2)⁻¹) • q + o = p := by
  intro q
  have hrpos : 0 < (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 := sq_dist_pos hpo
  have hrne : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 ≠ 0 := hrpos.ne'
  have hq0 : q 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  have hq1 : q 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  have hqsq : q 0 ^ 2 + q 1 ^ 2 = ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹ := by
    rw [hq0, hq1]
    field_simp [hrne]
  constructor
  · intro hqzero
    have h0 : q 0 ^ 2 + q 1 ^ 2 = 0 := by rw [hqzero]; simp
    rw [hqsq] at h0
    exact (inv_ne_zero hrne) h0
  · rw [hqsq, inv_inv]
    ext i
    fin_cases i
    · change ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) * q 0 + o 0 = p 0
      rw [hq0]; field_simp [hrne]; ring
    · change ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) * q 1 + o 1 = p 1
      rw [hq1]; field_simp [hrne]; ring

/-- Under unit-circle inversion about `o`, a point `p ≠ o` lies on the line
`u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1` if and only if its inverse `q = ι_o(p)`
lies on the origin-passing circle `q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1`. -/
theorem inversion_line_iff_origin_circle {o p : ℝ²} (hpo : p ≠ o) (u : ℝ²) :
    let q : ℝ² := (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)
    u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1 ↔ q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1 := by
  intro q
  have hrne : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 ≠ 0 := (sq_dist_pos hpo).ne'
  have hq0 : q 0 = (p 0 - o 0) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  have hq1 : q 1 = (p 1 - o 1) / ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) := by
    simp [q, div_eq_inv_mul]
  rw [hq0, hq1]
  constructor
  · intro h
    field_simp [hrne]
    nlinarith
  · intro h
    field_simp [hrne] at h
    have hmul : ((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2) *
        (1 - (u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1))) = 0 := by nlinarith
    have hzero := (mul_eq_zero.mp hmul).resolve_left hrne
    linarith

/-- Any linear equation `u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1` with `u ≠ 0`
cuts out a collinear set in `ℝ²`. -/
lemma shifted_linear_collinear (o u : ℝ²) (hu : u ≠ 0) :
    Collinear ℝ {p : ℝ² | u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1} := by
  have hune : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hu
    ext i
    fin_cases i <;> [exact h.1; exact h.2]
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rcases hune with hu0 | hu1
  · refine ⟨o + (1 / u 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²),
      (-u 1 / u 0) • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1 := hp
    refine ⟨p 1 - o 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp [hu0]
      linarith
    · simp
  · refine ⟨o + (1 / u 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
      (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) +
      (-u 0 / u 1) • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
    intro p hp
    have hp' : u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1 := hp
    refine ⟨p 0 - o 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      field_simp [hu1]
      linarith

/-- Inverting any five-free point set `S` about a center `o ∉ S` yields a set
with at most 4 points on every circle passing through the origin. -/
theorem inversion_origin_circle_five_free {S : Finset ℝ²} {o : ℝ²}
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) (ho : o ∉ S) (u : ℝ²) (hu : u ≠ 0) :
    let ι : ℝ² → ℝ² := fun p => (((p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2)⁻¹) • (p - o)
    ((S.image ι).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1)).card ≤ 4 := by
  intro ι
  have hinj : Set.InjOn ι (S : Set ℝ²) := by
    intro p1 hp1 p2 hp2 heq
    have hp1ne : p1 ≠ o := fun h => ho (h ▸ hp1)
    have hp2ne : p2 ≠ o := fun h => ho (h ▸ hp2)
    have h1 := (inversion_involutive hp1ne).2
    have h2 := (inversion_involutive hp2ne).2
    change (((ι p1 0) ^ 2 + (ι p1 1) ^ 2)⁻¹) • ι p1 + o = p1 at h1
    change (((ι p2 0) ^ 2 + (ι p2 1) ^ 2)⁻¹) • ι p2 + o = p2 at h2
    rw [← h1, ← h2, heq]
  have himg : (S.filter (fun p => u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1)).image ι =
      (S.image ι).filter (fun q => q 0 ^ 2 + q 1 ^ 2 = u 0 * q 0 + u 1 * q 1) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨p, ⟨hpS, hpL⟩, rfl⟩
      have hpo : p ≠ o := fun h => ho (h ▸ hpS)
      exact ⟨⟨p, hpS, rfl⟩, (inversion_line_iff_origin_circle hpo u).mp hpL⟩
    · rintro ⟨⟨p, hpS, rfl⟩, hqC⟩
      have hpo : p ≠ o := fun h => ho (h ▸ hpS)
      exact ⟨p, ⟨hpS, (inversion_line_iff_origin_circle hpo u).mpr hqC⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S)))]
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (S.filter (fun p => u 0 * (p 0 - o 0) + u 1 * (p 1 - o 1) = 1)).card)
  have hZS : (Z : Set ℝ²) ⊆ (S : Set ℝ²) :=
    Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ S))
  have hZcol : Collinear ℝ (Z : Set ℝ²) :=
    (shifted_linear_collinear o u hu).subset (fun p hp => (Finset.mem_filter.mp (hZsub hp)).2)
  exact hnc (Z : Set ℝ²) hZS Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) hZcol

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hbound⟩ := h2 ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    obtain ⟨Sstar, U, hScard, h0not, hfive, hU4, hlines_le⟩ := h1 T (he ▸ hS)
    have hle := hbound Sstar U (by omega) h0not hfive hU4
    have hcast : ((linesWithPointsFor 4 S).ncard : ℝ) ≤ (U.card : ℝ) := by
      rw [← he]
      exact_mod_cast hlines_le
    rw [hScard, hTcard] at hle
    exact hcast.trans hle
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R8
