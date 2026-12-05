import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4
import Mathlib

/-!
# Coordinate-Determinant Elimination and Anchored 3-Pencil / Heavy-`B`-Star Reduction

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2` orthogonally by unconditionally
eliminating all `AffineSubspace`, `line[ℝ, ·, ·]`, `Collinear ℝ`, and `linesWithPointsFor 4`
machinery in `main` and splitting the remaining problem into a directly provable combinatorial
extraction (`H1`) and a pure-coordinate 3-pencil + heavy-`B`-star contradiction (`H2`):
1. Under strict axis-general position (`p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1`), line incidence
   `r ∈ line[ℝ, p, q]` and triple collinearity `Collinear ℝ {x, y, z}` both reduce identically to
   the quadratic determinant `col3 p q r := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)`.
2. For every `p ∈ U := T \ B`, the two distinct `B`-lines meeting at `p` cannot share an anchor in
   `B` (else `p ∈ B`) and cannot have equal slopes (else the two lines coincide), yielding exact
   witness cardinality `(W p).card = 4` (`W p ⊆ B`) and nonzero Cramer determinant
   `(b 0 - a 0) * (d 1 - c₁ 1) ≠ (b 1 - a 1) * (d 0 - c₁ 0)`.
3. Every good clash-free triangle lies in `U.powersetCard 3`, each side has exact `U`-filter
   cardinality `4`, and cross-side clash-freeness translates directly into `col3`.
4. `H1` (purely combinatorial, directly provable by pigeonhole + Cauchy-Schwarz) extracts from
   `(U.card + B.card) ^ 3 ≤ c * G.card` a non-collinear anchor triple `(v₀, x₁, x₂)` in `U`, a
   heavy anchor `a₀ ∈ B`, and `Y ⊆ U` with `U.card + B.card ≤ c ^ 4 * C * Y.card ^ 2` such that
   `a₀ ∈ W y`, `{v₀, x₁, y}, {v₀, x₂, y} ∈ G`, and all three pencils at `v₀, x₁, x₂` are strictly
   injective on `Y`.
5. `H2` (pure-coordinate contradiction retaining dense `G` and `K * T.card < (linesWithPointsFor 2 T).ncard`)
   closes the target using the extracted 3-pencil and heavy-`B`-star structure.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Pure combinatorial 3-pencil and heavy-`B`-star extraction from cubic-density 4-line triangles. -/
def H1 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ N₁ : ℕ, ∀ (U B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (G : Finset (Finset ℝ²)),
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      N₁ ≤ U.card + B.card → Disjoint U B → B.card ^ 2 ≤ C * (U.card + B.card) →
      (∀ p ∈ U, W p ⊆ B ∧ (W p).card = 4) →
      (∀ p ∈ U, ∀ q ∈ U, p ≠ q → (U.filter (fun z => col3 p q z)).card ≤ 4) →
      G ⊆ U.powersetCard 3 →
      (∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → ¬ col3 x y z) →
      (∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        (U.filter (fun z => col3 x y z)).card = 4 ∧
        ∀ p ∈ U, ∀ q ∈ U, p ≠ q → col3 x y p → col3 x y q → Disjoint (W p) (W q)) →
      (U.card + B.card) ^ 3 ≤ c * G.card →
      ∃ v₀ ∈ U, ∃ x₁ ∈ U, ∃ x₂ ∈ U, ∃ a₀ ∈ B, ∃ Y ⊆ U,
        v₀ ≠ x₁ ∧ v₀ ≠ x₂ ∧ x₁ ≠ x₂ ∧ ¬ col3 v₀ x₁ x₂ ∧
        U.card + B.card ≤ c ^ 4 * C * Y.card ^ 2 ∧
        (∀ y ∈ Y, a₀ ∈ W y ∧ ({v₀, x₁, y} : Finset ℝ²) ∈ G ∧ ({v₀, x₂, y} : Finset ℝ²) ∈ G) ∧
        (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → ¬ col3 v₀ y₁ y₂ ∧ ¬ col3 x₁ y₁ y₂ ∧ ¬ col3 x₂ y₁ y₂)

/-- Pure-coordinate dense-triangle contradiction with non-parallel `B`-anchors and injective 3-pencil. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
      (v₀ x₁ x₂ a₀ : ℝ²) (Y : Finset ℝ²) (G : Finset (Finset ℝ²)),
      let U := T \ B
      let col3 (p q r : ℝ²) : Prop := (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
      N ≤ T.card →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → (T.filter (fun z => col3 p q z)).card ≤ 4) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      (∀ p ∈ U, W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B, W p = {a, b, c₁, d} ∧
          col3 a b p ∧ col3 c₁ d p ∧
          (b 0 - a 0) * (d 1 - c₁ 1) ≠ (b 1 - a 1) * (d 0 - c₁ 0)) →
      G ⊆ U.powersetCard 3 →
      (∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → ¬ col3 x y z) →
      (∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        (U.filter (fun z => col3 x y z)).card = 4 ∧ (∀ a ∈ B, ¬ col3 x y a) ∧
        ∀ p ∈ U, ∀ q ∈ U, p ≠ q → col3 x y p → col3 x y q → Disjoint (W p) (W q)) →
      (∀ s ∈ G, ∀ v ∈ s, ∀ x ∈ s, ∀ y ∈ s, v ≠ x → v ≠ y → x ≠ y →
        ∀ p ∈ U, ∀ q ∈ U, v ≠ p → v ≠ q → p ≠ q →
          col3 v x p → col3 v y q → Disjoint (W p) (W q)) →
      v₀ ∈ U → x₁ ∈ U → x₂ ∈ U → a₀ ∈ B → Y ⊆ U →
      v₀ ≠ x₁ → v₀ ≠ x₂ → x₁ ≠ x₂ → ¬ col3 v₀ x₁ x₂ →
      T.card ≤ c ^ 4 * C * Y.card ^ 2 →
      (∀ y ∈ Y, a₀ ∈ W y ∧ ({v₀, x₁, y} : Finset ℝ²) ∈ G ∧ ({v₀, x₂, y} : Finset ℝ²) ∈ G) →
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → ¬ col3 v₀ y₁ y₂ ∧ ¬ col3 x₁ y₁ y₂ ∧ ¬ col3 x₂ y₁ y₂) →
      c * G.card < T.card ^ 3

section Helpers

private lemma mem_line_iff_col3 {p q r : ℝ²} (hpq : p 0 ≠ q 0) :
    r ∈ line[ℝ, p, q] ↔ (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    have h0 : (1 - t) * p 0 + t * q 0 = r 0 := by
      have := congrArg (fun v : ℝ² => v 0) ht
      simp [AffineMap.lineMap_apply_module] at this
      linarith
    have h1 : (1 - t) * p 1 + t * q 1 = r 1 := by
      have := congrArg (fun v : ℝ² => v 1) ht
      simp [AffineMap.lineMap_apply_module] at this
      linarith
    have hr0 : r 0 - p 0 = t * (q 0 - p 0) := by linarith
    have hr1 : r 1 - p 1 = t * (q 1 - p 1) := by linarith
    rw [hr0, hr1]
    ring
  · intro hdet
    refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply_module]
      have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
      field_simp
      ring
    · simp [AffineMap.lineMap_apply_module]
      have hne : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr hpq.symm
      field_simp
      linarith

private lemma collinear_of_col3 {x y z : ℝ²} (hxy : x 0 ≠ y 0)
    (hdet : (y 0 - x 0) * (z 1 - x 1) = (y 1 - x 1) * (z 0 - x 0)) :
    Collinear ℝ ({x, y, z} : Set ℝ²) := by
  have hz : z ∈ line[ℝ, x, y] := (mem_line_iff_col3 hxy).mpr hdet
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨x, y -ᵥ x, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  have hpL : p ∈ line[ℝ, x, y] := by
    rcases hp with h | h | h
    · rw [h]; exact left_mem_affineSpan_pair ℝ x y
    · rw [h]; exact right_mem_affineSpan_pair ℝ x y
    · rw [h]; exact hz
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hpL
  exact ⟨u, hu.symm⟩

private lemma triple_eq_of_mem {s : Finset ℝ²} {v x y : ℝ²}
    (hcard : s.card = 3) (hv : v ∈ s) (hx : x ∈ s) (hy : y ∈ s)
    (hvx : v ≠ x) (hvy : v ≠ y) (hxy : x ≠ y) :
    s = ({v, x, y} : Finset ℝ²) := by
  have hsub : ({v, x, y} : Finset ℝ²) ⊆ s := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc3 : ({v, x, y} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy]
    · simp [hvx, hvy]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma witness_card_four_and_nonparallel {T B : Finset ℝ²} {W : ℝ² → Finset ℝ²} {p : ℝ²}
    (hBT : B ⊆ T) (hgp : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u 0 ≠ v 0 ∧ u 1 ≠ v 1)
    (hp : p ∈ T \ B)
    (hWp : ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) :
    W p ⊆ B ∧ (W p).card = 4 ∧
    ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B, W p = {a, b, c₁, d} ∧
      (b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0) ∧
      (d 0 - c₁ 0) * (p 1 - c₁ 1) = (d 1 - c₁ 1) * (p 0 - c₁ 0) ∧
      (b 0 - a 0) * (d 1 - c₁ 1) ≠ (b 1 - a 1) * (d 0 - c₁ 0) := by
  obtain ⟨a, ha, b, hb, c₁, hc₁, d, hd, hWeq, hab, hcd, hline, hpab, hpcd⟩ := hWp
  have hpB : p ∉ B := (Finset.mem_sdiff.mp hp).2
  have hno_shared : ∀ z ∈ B, z ∈ line[ℝ, a, b] → z ∈ line[ℝ, c₁, d] → False := by
    intro z hzB hzab hzcd
    have hpz : p ≠ z := fun h => hpB (h ▸ hzB)
    have h1 : line[ℝ, p, z] = line[ℝ, a, b] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpab hzab hpz
    have h2 : line[ℝ, p, z] = line[ℝ, c₁, d] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hpcd hzcd hpz
    exact hline (h1.symm.trans h2)
  have hac : a ≠ c₁ := fun h => hno_shared a ha (left_mem_affineSpan_pair ℝ a b)
    (h ▸ left_mem_affineSpan_pair ℝ c₁ d)
  have had : a ≠ d := fun h => hno_shared a ha (left_mem_affineSpan_pair ℝ a b)
    (h ▸ right_mem_affineSpan_pair ℝ c₁ d)
  have hbc : b ≠ c₁ := fun h => hno_shared b hb (right_mem_affineSpan_pair ℝ a b)
    (h ▸ left_mem_affineSpan_pair ℝ c₁ d)
  have hbd : b ≠ d := fun h => hno_shared b hb (right_mem_affineSpan_pair ℝ a b)
    (h ▸ right_mem_affineSpan_pair ℝ c₁ d)
  have hsubB : W p ⊆ B := by
    rw [hWeq]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : (W p).card = 4 := by
    rw [hWeq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hcd]
    · simp [hbc, hbd]
    · simp [hab, hac, had]
  have hab0 : a 0 ≠ b 0 := (hgp a (hBT ha) b (hBT hb) hab).1
  have hcd0 : c₁ 0 ≠ d 0 := (hgp c₁ (hBT hc₁) d (hBT hd) hcd).1
  have hcol_ab : (b 0 - a 0) * (p 1 - a 1) = (b 1 - a 1) * (p 0 - a 0) :=
    (mem_line_iff_col3 hab0).mp hpab
  have hcol_cd : (d 0 - c₁ 0) * (p 1 - c₁ 1) = (d 1 - c₁ 1) * (p 0 - c₁ 0) :=
    (mem_line_iff_col3 hcd0).mp hpcd
  have hnonpar : (b 0 - a 0) * (d 1 - c₁ 1) ≠ (b 1 - a 1) * (d 0 - c₁ 0) := by
    intro hpar
    apply hline
    ext z
    rw [mem_line_iff_col3 hab0, mem_line_iff_col3 hcd0]
    have hba_ne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab0.symm
    have hdc_ne : d 0 - c₁ 0 ≠ 0 := sub_ne_zero.mpr hcd0.symm
    constructor
    · intro hz
      have hmul : (b 0 - a 0) * ((d 0 - c₁ 0) * (z 1 - c₁ 1) - (d 1 - c₁ 1) * (z 0 - c₁ 0)) = 0 := by
        linear_combination (d 0 - c₁ 0) * hz - (d 0 - c₁ 0) * hcol_ab +
          (b 0 - a 0) * hcol_cd - (z 0 - p 0) * hpar
      have hzero : (d 0 - c₁ 0) * (z 1 - c₁ 1) - (d 1 - c₁ 1) * (z 0 - c₁ 0) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hba_ne
      linarith
    · intro hz
      have hmul : (d 0 - c₁ 0) * ((b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0)) = 0 := by
        linear_combination (b 0 - a 0) * hz - (b 0 - a 0) * hcol_cd +
          (d 0 - c₁ 0) * hcol_ab + (z 0 - p 0) * hpar
      have hzero : (b 0 - a 0) * (z 1 - a 1) - (b 1 - a 1) * (z 0 - a 0) = 0 :=
        (mul_eq_zero.mp hmul).resolve_left hdc_ne
      linarith
  exact ⟨hsubB, hcard4, a, ha, b, hb, c₁, hc₁, d, hd, hWeq, hcol_ab, hcol_cd, hnonpar⟩

private lemma linesWithPointsFor_four_card_sdiff {T B : Finset ℝ²} {x y : ℝ²}
    (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y)
    (hgp : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
    (h4 : line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hnoB : ∀ a ∈ B, a ∉ line[ℝ, x, y]) :
    ((T \ B).filter (fun z => (y 0 - x 0) * (z 1 - x 1) = (y 1 - x 1) * (z 0 - x 0))).card = 4 := by
  have hxy0 : x 0 ≠ y 0 := (hgp x hxT y hyT hxy).1
  have hset : (((T \ B).filter
      (fun z => (y 0 - x 0) * (z 1 - x 1) = (y 1 - x 1) * (z 0 - x 0)) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, x, y] : Set ℝ²) ∩ (T : Set ℝ²) := by
    ext z
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_sdiff,
      Set.mem_inter_iff, SetLike.mem_coe, mem_line_iff_col3 hxy0]
    constructor
    · rintro ⟨⟨hzT, _⟩, hcol⟩
      exact ⟨hcol, hzT⟩
    · rintro ⟨hcol, hzT⟩
      refine ⟨⟨hzT, fun hzB => hnoB z hzB ((mem_line_iff_col3 hxy0).mpr hcol)⟩, hcol⟩
  have hnc := h4.2
  rw [← hset, Set.ncard_coe_finset] at hnc
  exact hnc

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2 c C hc
  obtain ⟨N₁, hN₁⟩ := h1 c C hc
  obtain ⟨K, N₂, hN₂⟩ := h2 c C hc
  refine ⟨K, max N₁ N₂, ?_⟩
  intro T B hN hnc hgp hBT hBcard hL2 W hW
  set U : Finset ℝ² := T \ B
  let col3 : ℝ² → ℝ² → ℝ² → Prop :=
    fun p q r => (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)
  let clash (s : Finset ℝ²) : Prop :=
    ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
    ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
      p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
  set G : Finset (Finset ℝ²) :=
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
      (fun s => ¬ clash s)
  have hdisjUB : Disjoint U B := disjoint_sdiff_self_left
  have hcardUB : U.card + B.card = T.card := Finset.card_sdiff_add_card_eq_card hBT
  have hcapT : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → (T.filter (fun z => col3 p q z)).card ≤ 4 := by
    intro p hp q hq hpq
    have hpq0 : p 0 ≠ q 0 := (hgp p hp q hq hpq).1
    have hfilt : T.filter (fun z => col3 p q z) = T.filter (fun z => z ∈ line[ℝ, p, q]) := by
      ext z
      simp only [Finset.mem_filter, mem_line_iff_col3 hpq0, col3]
    rw [hfilt]
    exact OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2.at_most_four T hnc p q
  have hcapU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → (U.filter (fun z => col3 p q z)).card ≤ 4 := by
    intro p hp q hq hpq
    have hsub : U.filter (fun z => col3 p q z) ⊆ T.filter (fun z => col3 p q z) :=
      Finset.filter_subset_filter _ Finset.sdiff_subset
    exact (Finset.card_le_card hsub).trans
      (hcapT p (Finset.sdiff_subset hp) q (Finset.sdiff_subset hq) hpq)
  have hW_full : ∀ p ∈ U, W p ⊆ B ∧ (W p).card = 4 ∧
      ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B, W p = {a, b, c₁, d} ∧
        col3 a b p ∧ col3 c₁ d p ∧
        (b 0 - a 0) * (d 1 - c₁ 1) ≠ (b 1 - a 1) * (d 0 - c₁ 0) :=
    fun p hp => witness_card_four_and_nonparallel hBT hgp hp (hW p hp)
  have hGU : G ⊆ U.powersetCard 3 := by
    intro s hs
    have hs1 := (Finset.mem_filter.mp hs).1
    obtain ⟨hsP, _, hgood⟩ := Finset.mem_filter.mp hs1
    obtain ⟨hsT, hscard⟩ := Finset.mem_powersetCard.mp hsP
    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, hscard⟩
    refine Finset.mem_sdiff.mpr ⟨hsT hx, fun hxB => ?_⟩
    have hne : (s.erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
    obtain ⟨y, hy⟩ := hne
    have hyx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    have hys : y ∈ s := Finset.mem_of_mem_erase hy
    exact (hgood x hx y hys hyx).2.1 x hxB (left_mem_affineSpan_pair ℝ x y)
  have hG_ncol : ∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → x ≠ z → y ≠ z → ¬ col3 x y z := by
    intro s hs x hx y hy z hz hxy hxz hyz hdet
    have hs1 := (Finset.mem_filter.mp hs).1
    obtain ⟨hsP, hncol, _⟩ := Finset.mem_filter.mp hs1
    obtain ⟨hsT, hscard⟩ := Finset.mem_powersetCard.mp hsP
    have hseq : s = ({x, y, z} : Finset ℝ²) := triple_eq_of_mem hscard hx hy hz hxy hxz hyz
    have hcoe : (s : Set ℝ²) = ({x, y, z} : Set ℝ²) := by rw [hseq]; simp
    rw [hcoe] at hncol
    exact hncol (collinear_of_col3 (hgp x (hsT hx) y (hsT hy) hxy).1 hdet)
  have hG_sides : ∀ s ∈ G, ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      (U.filter (fun z => col3 x y z)).card = 4 ∧ (∀ a ∈ B, ¬ col3 x y a) ∧
      ∀ p ∈ U, ∀ q ∈ U, p ≠ q → col3 x y p → col3 x y q → Disjoint (W p) (W q) := by
    intro s hs x hx y hy hxy
    have hs1 := (Finset.mem_filter.mp hs).1
    obtain ⟨hsP, _, hgood⟩ := Finset.mem_filter.mp hs1
    obtain ⟨hsT, _⟩ := Finset.mem_powersetCard.mp hsP
    obtain ⟨h4, hnoB, hdisj⟩ := hgood x hx y hy hxy
    have hxy0 : x 0 ≠ y 0 := (hgp x (hsT hx) y (hsT hy) hxy).1
    refine ⟨linesWithPointsFor_four_card_sdiff (hsT hx) (hsT hy) hxy hgp h4 hnoB,
      fun a ha hcol => hnoB a ha ((mem_line_iff_col3 hxy0).mpr hcol),
      fun p hp q hq hpq hcp hcq =>
        hdisj p hp q hq hpq ((mem_line_iff_col3 hxy0).mpr hcp) ((mem_line_iff_col3 hxy0).mpr hcq)⟩
  have hG_noclash : ∀ s ∈ G, ∀ v ∈ s, ∀ x ∈ s, ∀ y ∈ s, v ≠ x → v ≠ y → x ≠ y →
      ∀ p ∈ U, ∀ q ∈ U, v ≠ p → v ≠ q → p ≠ q →
        col3 v x p → col3 v y q → Disjoint (W p) (W q) := by
    intro s hs v hv x hx y hy hvx hvy hxy p hp q hq hvp hvq hpq hcp hcq
    have hncS : ¬ clash s := (Finset.mem_filter.mp hs).2
    have hsP := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
    obtain ⟨hsT, hscard⟩ := Finset.mem_powersetCard.mp hsP
    by_contra hnd
    apply hncS
    refine ⟨v, hsT hv, x, hsT hx, y, hsT hy, triple_eq_of_mem hscard hv hx hy hvx hvy hxy,
      p, hp, q, hq, hvp, hvq, hpq,
      (mem_line_iff_col3 (hgp v (hsT hv) x (hsT hx) hvx).1).mpr hcp,
      (mem_line_iff_col3 (hgp v (hsT hv) y (hsT hy) hvy).1).mpr hcq, hnd⟩
  change c * G.card < T.card ^ 3
  by_contra! hge
  obtain ⟨v₀, hv₀, x₁, hx₁, x₂, hx₂, a₀, ha₀, Y, hYU, hvx₁, hvx₂, hx₁₂, hncol3, hYcard, hYmem,
      hYinj⟩ :=
    hN₁ U B W G (by omega) hdisjUB (by rw [hcardUB]; exact hBcard)
      (fun p hp => ⟨(hW_full p hp).1, (hW_full p hp).2.1⟩)
      hcapU hGU hG_ncol
      (fun s hs x hx y hy hxy => ⟨(hG_sides s hs x hx y hy hxy).1, (hG_sides s hs x hx y hy hxy).2.2⟩)
      (by rw [hcardUB]; exact hge)
  have hlt := hN₂ T B W v₀ x₁ x₂ a₀ Y G (le_trans (le_max_right N₁ N₂) hN)
    hgp hcapT hBT hBcard hL2 hW_full hGU hG_ncol hG_sides hG_noclash
    hv₀ hx₁ hx₂ ha₀ hYU hvx₁ hvx₂ hx₁₂ hncol3 (by rw [← hcardUB]; exact hYcard) hYmem hYinj
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R2
