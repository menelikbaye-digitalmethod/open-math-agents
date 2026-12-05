import OMAReductions.R_Erdos101_erdos_101_R13_H2_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R13.H2.R3.H2.R1 of step Erdos101.erdos_101.R13.H2.R3.H2
-- Credit: @joffewilliam

/-!
# Rainbow-Preserving Core Peeling, Pairwise Product Caps, and Linear Part Floors (`R13.H2.R3.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R13_H2_R3.H2` (subquadratic sparsity of five-free,
generic-position 4-partite rainbow unit dot-product configurations `(P0, P1, P2, P3, Q)`) by
proving unconditionally:

1. **Exact rainbow disjoint-part product cap (`rainbow_polar_prod_le`)**: using
   `OMA.R_Erdos101_erdos_101_R13.polar_unique_of_two_pts`, any two disjoint parts `X, Y` each met
   in one point by every `q ∈ Q'` satisfy `Q'.card ≤ X.card * Y.card`.
2. **Exact cardinality decomposition of disjoint 4-partitions (`card_union4_eq`)**:
   `(P0' ∪ P1' ∪ P2' ∪ P3').card = P0'.card + P1'.card + P2'.card + P3'.card`.
3. **Unconditional linear part-size lower bounds**: combining `(3 / 64) * η * |U|^2 ≤ |Q'|` with
   `|Q'| ≤ |Pi'| * |Pj'| ≤ |Pi'| * |U|` yields `(3 * η / 64) * |U| ≤ |Pi'|` (hence also
   `(3 * η / 64) * |U'| ≤ |Pi'|`) for all four surviving parts `P0', P1', P2', P3'`.

This splits `R13.H2.R3.H2` cleanly into:
- `H1`: rainbow-preserving iterative minimum-degree core peeling on `(P0, P1, P2, P3, Q)` with
  threshold `τ = (3 * η / 64) * |U|`, producing a nonempty minimum-degree rainbow sub-web
  `(P0', P1', P2', P3', Q')` with `(3 * η / 64) * |U|^2 ≤ |Q'|`;
- `H2`: sparsity of regularized minimum-degree generic-position 4-partite rainbow polar webs
  carrying linear part sizes, linear minimum degree, and all pairwise product caps.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Rainbow-preserving iterative minimum-degree core peeling for 4-partite unit dot-product
configurations: from `(P0, P1, P2, P3, Q)` with `(3 / 32) * η * |U|^2 ≤ |Q|`, extract sub-parts
`P0' ⊆ P0, ..., P3' ⊆ P3` and `Q' ⊆ Q` retaining exact 1-point incidence per part, quadratic
density `(3 / 64) * η * |U|^2 ≤ |Q'|`, and minimum degree `(3 / 64) * η * |U|` on every point of
`P0' ∪ P1' ∪ P2' ∪ P3'`. -/
def H1 : Prop :=
  let inc (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  ∀ η : ℝ, 0 < η → η < 1 / 12 →
    ∀ (P0 P1 P2 P3 Q : Finset ℝ²),
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ q ∈ Q, (P0.filter (fun p => inc p q)).card = 1 ∧
        (P1.filter (fun p => inc p q)).card = 1 ∧
        (P2.filter (fun p => inc p q)).card = 1 ∧
        (P3.filter (fun p => inc p q)).card = 1) →
      (3 / 32 : ℝ) * η * ((P0.card + P1.card + P2.card + P3.card : ℕ) : ℝ) ^ 2 ≤ (Q.card : ℝ) →
      ∃ (P0' P1' P2' P3' Q' : Finset ℝ²),
        P0' ⊆ P0 ∧ P1' ⊆ P1 ∧ P2' ⊆ P2 ∧ P3' ⊆ P3 ∧ Q' ⊆ Q ∧
        (3 / 64 : ℝ) * η * ((P0.card + P1.card + P2.card + P3.card : ℕ) : ℝ) ^ 2 ≤ (Q'.card : ℝ) ∧
        (∀ q ∈ Q', (P0'.filter (fun p => inc p q)).card = 1 ∧
          (P1'.filter (fun p => inc p q)).card = 1 ∧
          (P2'.filter (fun p => inc p q)).card = 1 ∧
          (P3'.filter (fun p => inc p q)).card = 1) ∧
        ∀ p ∈ P0' ∪ P1' ∪ P2' ∪ P3',
          (3 / 64 : ℝ) * η * ((P0.card + P1.card + P2.card + P3.card : ℕ) : ℝ) ≤
            ((Q'.filter (fun q => inc p q)).card : ℝ)

/-- Sparsity of regularized minimum-degree generic-position 4-partite rainbow polar webs equipped
with linear part sizes, linear minimum degree, and pairwise product caps `|Q'| ≤ |Pi'| * |Pj'|`. -/
def H2 : Prop :=
  let inc (p q : ℝ²) := p 0 * q 0 + p 1 * q 1 = 1
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ N : ℕ,
    ∀ (P0 P1 P2 P3 Q : Finset ℝ²),
      let U := P0 ∪ P1 ∪ P2 ∪ P3
      N ≤ U.card →
      Disjoint P0 P1 → Disjoint P0 P2 → Disjoint P0 P3 →
      Disjoint P1 P2 → Disjoint P1 P3 → Disjoint P2 P3 →
      (∀ p ∈ U, p 0 ≠ 0 ∧ p 1 ≠ 0) →
      (∀ p1 ∈ U, ∀ p2 ∈ U, p1 ≠ p2 → p1 0 ≠ p2 0 ∧ p1 1 ≠ p2 1) →
      (∀ q : ℝ², (U.filter (fun p => inc p q)).card ≤ 4) →
      (∀ q ∈ Q, (P0.filter (fun p => inc p q)).card = 1 ∧
        (P1.filter (fun p => inc p q)).card = 1 ∧
        (P2.filter (fun p => inc p q)).card = 1 ∧
        (P3.filter (fun p => inc p q)).card = 1) →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P0.card →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P1.card →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P2.card →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ P3.card →
      Q.card ≤ P0.card * P1.card → Q.card ≤ P0.card * P2.card →
      Q.card ≤ P0.card * P3.card → Q.card ≤ P1.card * P2.card →
      Q.card ≤ P1.card * P3.card → Q.card ≤ P2.card * P3.card →
      (∀ p ∈ U, (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ ((Q.filter (fun q => inc p q)).card : ℝ)) →
      (Q.card : ℝ) < (3 / 64 : ℝ) * η * (U.card : ℝ) ^ 2

/-- Disjoint-part product cap for polar incidences: `Q.card ≤ X.card * Y.card`. -/
theorem rainbow_polar_prod_le {X Y Q : Finset ℝ²} (hXY : Disjoint X Y)
    (hX1 : ∀ q ∈ Q, (X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1)
    (hY1 : ∀ q ∈ Q, (Y.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 1) :
    Q.card ≤ X.card * Y.card := by
  have hex : ∀ q ∈ Q, ∃ xy : ℝ² × ℝ², xy ∈ X ×ˢ Y ∧
      xy.1 0 * q 0 + xy.1 1 * q 1 = 1 ∧ xy.2 0 * q 0 + xy.2 1 * q 1 = 1 := by
    intro q hq
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hX1 q hq)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hY1 q hq)
    have hxm : x ∈ X.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by rw [hx]; simp
    have hym : y ∈ Y.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1) := by rw [hy]; simp
    exact ⟨(x, y), Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hxm).1, (Finset.mem_filter.mp hym).1⟩,
      (Finset.mem_filter.mp hxm).2, (Finset.mem_filter.mp hym).2⟩
  let emb : ℝ² → ℝ² × ℝ² := fun q => if h : q ∈ Q then (hex q h).choose else (0, 0)
  have hemb_inj : Set.InjOn emb (Q : Set ℝ²) := by
    intro q1 hq10 q2 hq20 hEq
    have hq1 : q1 ∈ Q := Finset.mem_coe.mp hq10
    have hq2 : q2 ∈ Q := Finset.mem_coe.mp hq20
    have s1 := (hex q1 hq1).choose_spec
    have s2 := (hex q2 hq2).choose_spec
    set xy := emb q1
    have hxy_mem : xy ∈ X ×ˢ Y := by simp only [xy, emb, dif_pos hq1]; exact s1.1
    obtain ⟨hxX, hyY⟩ := Finset.mem_product.mp hxy_mem
    have hne : xy.1 ≠ xy.2 := fun h => Finset.disjoint_left.mp hXY hxX (h ▸ hyY)
    have h1x : xy.1 0 * q1 0 + xy.1 1 * q1 1 = 1 := by simp only [xy, emb, dif_pos hq1]; exact s1.2.1
    have h1y : xy.2 0 * q1 0 + xy.2 1 * q1 1 = 1 := by simp only [xy, emb, dif_pos hq1]; exact s1.2.2
    have h2x : xy.1 0 * q2 0 + xy.1 1 * q2 1 = 1 := by
      rw [hEq]; simp only [emb, dif_pos hq2]; exact s2.2.1
    have h2y : xy.2 0 * q2 0 + xy.2 1 * q2 1 = 1 := by
      rw [hEq]; simp only [emb, dif_pos hq2]; exact s2.2.2
    exact OMA.R_Erdos101_erdos_101_R13.polar_unique_of_two_pts hne h1x h1y h2x h2y
  rw [← Finset.card_image_of_injOn hemb_inj, ← Finset.card_product]
  refine Finset.card_le_card fun xy hxy => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hxy
  simp only [emb, dif_pos hq]
  exact (hex q hq).choose_spec.1

/-- Cardinality of a pairwise-disjoint 4-union equals the sum of cardinalities. -/
lemma card_union4_eq {A B C D : Finset ℝ²}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    (A ∪ B ∪ C ∪ D).card = A.card + B.card + C.card + D.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hAB]
  · exact Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R13_H2_R3.H2 := by
  intro h1 h2 η hη hη12
  obtain ⟨N2, hN2⟩ := h2 η hη hη12
  refine ⟨max 1 (⌈(16 * (N2 : ℝ)) / (3 * η)⌉₊ + 1),
    fun P0 P1 P2 P3 Q hN hd01 hd02 hd03 hd12 hd13 hd23 hnz hdist hle4 hrb => ?_⟩
  by_contra hge
  push Not at hge
  set U := P0 ∪ P1 ∪ P2 ∪ P3
  have hUcard : U.card = P0.card + P1.card + P2.card + P3.card :=
    card_union4_eq hd01 hd02 hd03 hd12 hd13 hd23
  obtain ⟨P0', P1', P2', P3', Q', hP0', hP1', hP2', hP3', hQ'Q, hQ'ge, hrb', hdeg'⟩ :=
    h1 η hη hη12 P0 P1 P2 P3 Q hd01 hd02 hd03 hd12 hd13 hd23 hrb hge
  set U' := P0' ∪ P1' ∪ P2' ∪ P3'
  have hU'U : U' ⊆ U := by
    intro p hp
    simp only [U', U, Finset.mem_union] at hp ⊢
    rcases hp with ((h | h) | h) | h
    · exact Or.inl (Or.inl (Or.inl (hP0' h)))
    · exact Or.inl (Or.inl (Or.inr (hP1' h)))
    · exact Or.inl (Or.inr (hP2' h))
    · exact Or.inr (hP3' h)
  have hd01' : Disjoint P0' P1' := hd01.mono hP0' hP1'
  have hd02' : Disjoint P0' P2' := hd02.mono hP0' hP2'
  have hd03' : Disjoint P0' P3' := hd03.mono hP0' hP3'
  have hd12' : Disjoint P1' P2' := hd12.mono hP1' hP2'
  have hd13' : Disjoint P1' P3' := hd13.mono hP1' hP3'
  have hd23' : Disjoint P2' P3' := hd23.mono hP2' hP3'
  have hp01 := rainbow_polar_prod_le hd01' (fun q hq => (hrb' q hq).1) (fun q hq => (hrb' q hq).2.1)
  have hp02 := rainbow_polar_prod_le hd02' (fun q hq => (hrb' q hq).1) (fun q hq => (hrb' q hq).2.2.1)
  have hp03 := rainbow_polar_prod_le hd03' (fun q hq => (hrb' q hq).1) (fun q hq => (hrb' q hq).2.2.2)
  have hp12 := rainbow_polar_prod_le hd12' (fun q hq => (hrb' q hq).2.1) (fun q hq => (hrb' q hq).2.2.1)
  have hp13 := rainbow_polar_prod_le hd13' (fun q hq => (hrb' q hq).2.1) (fun q hq => (hrb' q hq).2.2.2)
  have hp23 := rainbow_polar_prod_le hd23' (fun q hq => (hrb' q hq).2.2.1) (fun q hq => (hrb' q hq).2.2.2)
  have hUpos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hU'leU : (U'.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.card_le_card hU'U
  have hQ'geU : (3 / 64 : ℝ) * η * (U.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    simpa [hUcard] using hQ'ge
  have hpart_ge_U : ∀ {X Y : Finset ℝ²}, Y ⊆ U → Q'.card ≤ X.card * Y.card →
      (3 / 64 : ℝ) * η * (U.card : ℝ) ≤ (X.card : ℝ) := by
    intro X Y hYU hprod
    have hle : Q'.card ≤ X.card * U.card := hprod.trans (Nat.mul_le_mul_left X.card (Finset.card_le_card hYU))
    have hR : (Q'.card : ℝ) ≤ (X.card : ℝ) * (U.card : ℝ) := by exact_mod_cast hle
    have : (3 / 64 : ℝ) * η * (U.card : ℝ) * (U.card : ℝ) ≤ (X.card : ℝ) * (U.card : ℝ) := by nlinarith
    nlinarith
  have h0U := hpart_ge_U (hP1'.trans (by intro p hp; simp [U, hp])) hp01
  have h1U := hpart_ge_U (hP0'.trans (by intro p hp; simp [U, hp])) (by rw [mul_comm]; exact hp01)
  have h2U := hpart_ge_U (hP0'.trans (by intro p hp; simp [U, hp])) (by rw [mul_comm]; exact hp02)
  have h3U := hpart_ge_U (hP0'.trans (by intro p hp; simp [U, hp])) (by rw [mul_comm]; exact hp03)
  have hU'card_eq : U'.card = P0'.card + P1'.card + P2'.card + P3'.card :=
    card_union4_eq hd01' hd02' hd03' hd12' hd13' hd23'
  have hU'ge : (3 / 16 : ℝ) * η * (U.card : ℝ) ≤ (U'.card : ℝ) := by
    have hcast : (U'.card : ℝ) = (P0'.card : ℝ) + (P1'.card : ℝ) + (P2'.card : ℝ) + (P3'.card : ℝ) := by
      exact_mod_cast hU'card_eq
    linarith
  have hU'N2 : N2 ≤ U'.card := by
    have hceil : (16 * (N2 : ℝ)) / (3 * η) ≤ (U.card : ℝ) := by
      have hc : ⌈(16 * (N2 : ℝ)) / (3 * η)⌉₊ ≤ U.card := by
        rw [hUcard]
        have := (le_max_right 1 (⌈(16 * (N2 : ℝ)) / (3 * η)⌉₊ + 1)).trans hN
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hc)
    have hmul : (N2 : ℝ) ≤ (3 / 16 : ℝ) * η * (U.card : ℝ) := by
      have h3η : (0 : ℝ) < 3 * η := by positivity
      have h := mul_le_mul_of_nonneg_left hceil (show (0 : ℝ) ≤ (3 / 16 : ℝ) * η by positivity)
      have heq : (3 / 16 : ℝ) * η * ((16 * (N2 : ℝ)) / (3 * η)) = (N2 : ℝ) := by field_simp [hη.ne']
      linarith
    exact_mod_cast hmul.trans hU'ge
  have hscale : (3 / 64 : ℝ) * η * (U'.card : ℝ) ≤ (3 / 64 : ℝ) * η * (U.card : ℝ) :=
    mul_le_mul_of_nonneg_left hU'leU (by positivity)
  have hlt := hN2 P0' P1' P2' P3' Q' hU'N2 hd01' hd02' hd03' hd12' hd13' hd23'
    (fun p hp => hnz p (hU'U hp))
    (fun p1 hp1 p2 hp2 => hdist p1 (hU'U hp1) p2 (hU'U hp2))
    (fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hU'U)).trans (hle4 q))
    hrb'
    (hscale.trans h0U) (hscale.trans h1U) (hscale.trans h2U) (hscale.trans h3U)
    hp01 hp02 hp03 hp12 hp13 hp23
    (fun p hp => hscale.trans (by simpa [hUcard] using hdeg' p hp))
  have hsq : (U'.card : ℝ) ^ 2 ≤ (U.card : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) ≤ (3 / 64 : ℝ) * η := by positivity
  nlinarith

end OMA.R_Erdos101_erdos_101_R13_H2_R3_H2_R1
