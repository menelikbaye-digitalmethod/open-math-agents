import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9

/-!
# Anchor-secant distance-3 isolation and minimum-degree core for `Erdos101.erdos_101.R3.H2.R9.H2`

In `OMA.R_Erdos101_erdos_101_R3_H2_R9.H2`, every non-anchor `p ∈ T \ B` lies on
between `2` and `D` distinct anchor secants from
`K := (B.powersetCard 2).image (fun A => affineSpan ℝ (A : Set ℝ²))`.
Because every anchor secant `M ∈ K` carries at most 2 points of `U = T \ B`, the
secant-adjacency graph on `U` has maximum degree bounded by `2 * D`, so every
vertex has at most `4 * D ^ 2` vertices within secant distance `2`.

Unconditionally, we prove:
1. `secant_load_le_two`: every anchor secant `M ∈ K` contains at most 2 points
   of `U = T \ B`, by five-point noncollinearity of `T`.
2. `dist2_secant_lines_card_le`: at most `4 * D ^ 2 * T.card` distinct lines can
   contain two distinct points `p ≠ q ∈ U` lying within anchor-secant distance `2`
   (either sharing an anchor secant `M ∈ K`, or linked by a two-secant path
   `p, r ∈ M1` and `r, q ∈ M2` through some `r ∈ U`).

The reduction splits `OMA.R_Erdos101_erdos_101_R3_H2_R9.H2` into:
- `H1`: Eliminating both anchor-meeting lines (`≤ |B| * |T|`) and secant-distance-≤-2
  lines (`≤ 4 * D ^ 2 * |T|`), followed by minimum-cardinality feasible pruning to
  a dense minimum-degree core `(U', A')` whose lines are pairwise secant-distance-≥-3
  isolated.
- `H2`: Uniform sparsity for bounded-degree anchor-secant distance-≥-3 isolated
  minimum-degree four-point line cores.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Distance-3 secant isolation and minimum-degree core extraction: from a dense
bounded-secant-degree configuration `(T, B)` with `T.card ^ 2 ≤ s * |L4(T)|`,
extract a core `U' ⊆ T \ B` and a four-point line family `A' ⊆ linesWithPointsFor 4 U'`
with `(4 * s) * A'.card ≥ T.card ^ 2` and minimum `A'`-degree at least `T.card / (4 * s)`
such that no two distinct points on any line `L ∈ A'` share an anchor secant or
a common secant-neighbor in `T \ B`. -/
def H1 : Prop :=
  ∀ s C D : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T \ B, (K.filter (fun L => p ∈ L)).card ≤ D) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    ∃ U' : Finset ℝ², U' ⊆ T \ B ∧
      ∃ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²) ∧
          (∀ p ∈ U', ∀ q ∈ U', p ≠ q → p ∈ L → q ∈ L →
            (∀ M ∈ K, p ∈ M → q ∉ M) ∧
            (∀ r ∈ T \ B, ∀ M1 ∈ K, ∀ M2 ∈ K, p ∈ M1 → r ∈ M1 → r ∈ M2 → q ∉ M2))) ∧
        T.card ^ 2 ≤ (4 * s) * A'.card ∧
        ∀ p ∈ U', T.card ≤ (4 * s) * (A'.filter (fun L => p ∈ L)).card

/-- Uniform sparsity for secant-distance-≥-3 isolated minimum-degree four-point
line cores at bounded anchor-secant degree `D`. -/
def H2 : Prop :=
  ∀ s C D : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ p ∈ T \ B, (K.filter (fun L => p ∈ L)).card ≤ D) →
    ∀ U' : Finset ℝ², U' ⊆ T \ B →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²) ∧
          (∀ p ∈ U', ∀ q ∈ U', p ≠ q → p ∈ L → q ∈ L →
            (∀ M ∈ K, p ∈ M → q ∉ M) ∧
            (∀ r ∈ T \ B, ∀ M1 ∈ K, ∀ M2 ∈ K, p ∈ M1 → r ∈ M1 → r ∈ M2 → q ∉ M2))) →
        (∀ p ∈ U', T.card ≤ (4 * s) * (A'.filter (fun L => p ∈ L)).card) →
        (4 * s) * A'.card < T.card ^ 2

/-- Every anchor secant `M ∈ K` carries at most 2 points of `T \ B`. -/
theorem secant_load_le_two {T B : Finset ℝ²}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    {M : AffineSubspace ℝ ℝ²}
    (hM : M ∈ (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))) :
    ((T \ B).filter (fun p => p ∈ M)).card ≤ 2 := by
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hM
  obtain ⟨hAB, hA2⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA2
  simp only [Finset.coe_insert, Finset.coe_singleton]
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ3⟩ := Finset.exists_subset_card_eq
    (by omega : 3 ≤ ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card)
  have hZU : Z ⊆ T \ B := hZsub.trans (Finset.filter_subset _ _)
  have haB : a ∈ B := hAB (Finset.mem_insert_self a {b})
  have hbB : b ∈ B := hAB (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have haZ : a ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 haB
  have hbZ : b ∉ Z := fun h => (Finset.mem_sdiff.mp (hZU h)).2 hbB
  let Z5 : Finset ℝ² := insert a (insert b Z)
  have hZ5card : Z5.card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, haZ]),
      Finset.card_insert_of_notMem hbZ, hZ3]
  have hZ5sub : (Z5 : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
    rcases hx' with rfl | rfl | hxZ
    · exact Finset.mem_coe.mpr (hBT haB)
    · exact Finset.mem_coe.mpr (hBT hbB)
    · exact Finset.mem_coe.mpr (Finset.mem_sdiff.mp (hZU hxZ)).1
  have hZ5col : Collinear ℝ (Z5 : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b -ᵥ a, ?_⟩
    intro x hx
    have hxL : x ∈ line[ℝ, a, b] := by
      have hx' : x = a ∨ x = b ∨ x ∈ Z := by simpa [Z5] using hx
      rcases hx' with hxa | hxb | hxZ
      · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
      · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
      · exact (Finset.mem_filter.mp (hZsub hxZ)).2
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hxL
    exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
  exact hnc (Z5 : Set ℝ²) hZ5sub Z5.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5card) hZ5col

/-- Under bounded anchor-secant degree `D`, the family of lines spanned by pairs
of distinct points `p ≠ q ∈ T \ B` at anchor-secant distance at most `2` has
cardinality at most `(2 * D + 4 * D ^ 2) * T.card`. -/
theorem dist2_secant_lines_card_le {T B : Finset ℝ²} {D : ℕ}
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) (hBT : B ⊆ T)
    (hdeg : ∀ p ∈ T \ B,
      (((B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))).filter
        (fun M => p ∈ M)).card ≤ D) :
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    let U := T \ B
    let N1 : ℝ² → Finset ℝ² := fun p => (K.filter (fun M => p ∈ M)).biUnion (fun M => U.filter (fun q => q ∈ M))
    let N2 : ℝ² → Finset ℝ² := fun p => N1 p ∪ (N1 p).biUnion N1
    (U.biUnion (fun p => (N2 p).image (fun q => line[ℝ, p, q]))).card ≤
      (2 * D + 4 * D ^ 2) * T.card := by
  intro K U N1 N2
  have hN1_le : ∀ p ∈ U, (N1 p).card ≤ 2 * D := by
    intro p hpU
    calc
      (N1 p).card ≤ ∑ M ∈ K.filter (fun M => p ∈ M), (U.filter (fun q => q ∈ M)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _M ∈ K.filter (fun M => p ∈ M), 2 := Finset.sum_le_sum fun M hM =>
        secant_load_le_two hnc hBT (Finset.mem_filter.mp hM).1
      _ = (K.filter (fun M => p ∈ M)).card * 2 := by simp
      _ ≤ D * 2 := Nat.mul_le_mul_right 2 (hdeg p hpU)
      _ = 2 * D := by ring
  have hN2_le : ∀ p ∈ U, (N2 p).card ≤ 2 * D + 4 * D ^ 2 := by
    intro p hpU
    have h1 := hN1_le p hpU
    have h2 : ((N1 p).biUnion N1).card ≤ 4 * D ^ 2 := by
      calc
        ((N1 p).biUnion N1).card ≤ ∑ r ∈ N1 p, (N1 r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ N1 p, 2 * D := Finset.sum_le_sum fun r hr => by
          obtain ⟨M, _, hrM⟩ := Finset.mem_biUnion.mp hr
          exact hN1_le r (Finset.mem_filter.mp hrM).1
        _ = (N1 p).card * (2 * D) := by simp
        _ ≤ (2 * D) * (2 * D) := Nat.mul_le_mul_right (2 * D) h1
        _ = 4 * D ^ 2 := by ring
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  calc
    (U.biUnion (fun p => (N2 p).image (fun q => line[ℝ, p, q]))).card
        ≤ ∑ p ∈ U, ((N2 p).image (fun q => line[ℝ, p, q])).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ U, (N2 p).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ _p ∈ U, (2 * D + 4 * D ^ 2) := Finset.sum_le_sum hN2_le
    _ = U.card * (2 * D + 4 * D ^ 2) := by simp
    _ ≤ T.card * (2 * D + 4 * D ^ 2) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    _ = (2 * D + 4 * D ^ 2) * T.card := by ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R9.H2 := by
  intro h1 h2 s C D hs
  obtain ⟨N1, hcore⟩ := h1 s C D hs
  obtain ⟨N2, hsparse⟩ := h2 s C D hs
  refine ⟨max N1 N2, ?_⟩
  intro T B
  dsimp only
  intro hN hnc hBT hBsq hgen hdeg
  by_contra hge
  push Not at hge
  obtain ⟨U', hU'sub, A', hA'prop, hA'card, hA'deg⟩ :=
    hcore T B ((le_max_left N1 N2).trans hN) hnc hBT hBsq hdeg hge
  have hlt := hsparse T B ((le_max_right N1 N2).trans hN) hnc hBT hBsq hgen hdeg U' hU'sub
    A' hA'prop hA'deg
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1
