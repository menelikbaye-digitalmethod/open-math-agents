import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3

/-!
# Reduction of `Erdos101.erdos_101.R19.H2.R3.H2`: positive-orientation symmetry,
four-point-line vertex-degree lifting, linear part bounds, and minimum-degree core

Target `OMA.R_Erdos101_erdos_101_R19_H2_R3.H2` asks for subcubic sparsity
`(T.card : ℝ) < (2 / 9) * c * (A.card + B.card + C.card) ^ 3` of non-degenerate tripartite
rich triangles `(a, b, x) ∈ A × B × C` in a five-free tripartition `S = A ⊔ B ⊔ C`.

We prove unconditionally:
1. Positive-orientation symmetry (`pos_orientation_branch`): since every counted triple has
   nonzero signed area `det(a, b, x) ≠ 0` and swapping `B` with `C` negates `det` while
   preserving `A ∪ B ∪ C` and all three spanned lines, at least half of the rich triangles are
   positively oriented (`0 < det`) in either `(A, B, C)` or `(A, C, B)`.
2. Four-point-line vertex-triangle degree bound (`vertex_tri_le_nine_mul_line_deg_sq`):
   constructing the finite set `L4` of 4-point lines of `S` and proving `pencil_bound`
   (`3 * deg_{L4}(p) ≤ |S| - 1`), any vertex `p` incident to `k` tripartite rich triangles
   lies on at most `9 * deg_{L4}(p) ^ 2` such triangles, lifting minimum triangle-degree
   `(c / 18) * |S|^2` to quadratic line-degree `(c / 162) * |S|^2 ≤ deg_{L4}(p)^2`.
3. Tripartite part-size lower bounds (`part_card_ge_of_tri_card`): from
   `T'.card ≤ A'.card * B'.card * C'.card` and AM-GM `4 * B'.card * C'.card ≤ |S|^2`,
   every surviving part satisfies `(2 / 9) * c * |S| ≤ |A'|, |B'|, |C'|`.

This splits `R19.H2.R3.H2` into:
- `H1`: 3-partite minimum-degree hypergraph core extraction (iterative vertex peeling in
  `A × B × C` preserves half the triples with uniform quadratic vertex degree);
- `H2`: positively-oriented minimum-degree rich-triangle sparsity equipped with linear part
  sizes and uniform linear four-point-line degree on every surviving vertex.
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R19
open OMA.R_Erdos101_erdos_101_R19_H2_R3
open scoped Classical Finset

/-- 3-partite minimum-degree hypergraph core extraction: any dense tripartite 3-graph
`T ⊆ A × B × C` with `ρ * (|A| + |B| + |C|)^3 ≤ |T|` contains a sub-hypergraph
`T' ⊆ A' × B' × C'` of size `≥ (ρ / 2) * (|A| + |B| + |C|)^3` in which every vertex of
`A'`, `B'`, and `C'` lies in at least `(ρ / 2) * (|A| + |B| + |C|)^2` triples of `T'`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    ∀ (A B C : Finset ℝ²) (T : Finset (ℝ² × ℝ² × ℝ²)),
      T ⊆ A ×ˢ B ×ˢ C →
      ρ * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 3 ≤ T.card →
      ∃ (A' B' C' : Finset ℝ²) (T' : Finset (ℝ² × ℝ² × ℝ²)),
        A' ⊆ A ∧ B' ⊆ B ∧ C' ⊆ C ∧ T' ⊆ T ∧ T' ⊆ A' ×ˢ B' ×ˢ C' ∧
        (ρ / 2) * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 3 ≤ T'.card ∧
        (∀ a ∈ A', (ρ / 2) * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 2 ≤
          (T'.filter (fun t => t.1 = a)).card) ∧
        (∀ b ∈ B', (ρ / 2) * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 2 ≤
          (T'.filter (fun t => t.2.1 = b)).card) ∧
        (∀ x ∈ C', (ρ / 2) * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 2 ≤
          (T'.filter (fun t => t.2.2 = x)).card)

/-- Core: subcubic sparsity `(T'.card : ℝ) < (c / 18) * S.card ^ 3` for positively oriented
(`0 < det`) minimum-degree tripartite rich triangles `T' ⊆ A' × B' × C'` in a five-free set `S`,
with linear part sizes `≥ (2 / 9) * c * |S|` and uniform 4-point-line degree
`(c / 162) * |S|^2 ≤ deg_{L4}(p)^2` on every surviving vertex `p ∈ A' ∪ B' ∪ C'`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 6 → ∃ N : ℕ,
    ∀ (S A' B' C' : Finset ℝ²) (T' : Finset (ℝ² × ℝ² × ℝ²)),
      N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      A' ⊆ S → B' ⊆ S → C' ⊆ S →
      Disjoint A' B' → Disjoint A' C' → Disjoint B' C' →
      T' ⊆ A' ×ˢ B' ×ˢ C' →
      (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ A'.card →
      (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ B'.card →
      (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ C'.card →
      (∀ t ∈ T',
        0 < (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0) ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1]) →
      (∀ a ∈ A', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.1 = a)).card) →
      (∀ b ∈ B', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.2.1 = b)).card) →
      (∀ x ∈ C', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.2.2 = x)).card) →
      (∀ p ∈ A' ∪ B' ∪ C', ∃ L : Finset (AffineSubspace ℝ ℝ²),
        (c / 162 : ℝ) * (S.card : ℝ) ^ 2 ≤ (L.card : ℝ) ^ 2 ∧
        3 * L.card ≤ S.card - 1 ∧
        ∀ l ∈ L, p ∈ l ∧ l ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (T'.card : ℝ) < (c / 18 : ℝ) * (S.card : ℝ) ^ 3

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct four-point lines through a point `p ∈ S` partition triples in `S \ {p}`. -/
theorem pencil_bound {S : Finset ℝ²} {L4 : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (L4.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pen := L4.filter (fun L => p ∈ L)
  let others (L : AffineSubspace ℝ ℝ²) : Finset ℝ² := (S.filter (fun q => q ∈ L)).erase p
  have hdisj : Set.PairwiseDisjoint (pen : Set (AffineSubspace ℝ ℝ²)) others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    refine Finset.disjoint_left.mpr fun q hqL hqM => ?_
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hL4 L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hL4 M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard : ∀ L ∈ pen, (others L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    dsimp only [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hL4 L hLA)]
  have hsub : pen.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc 3 * pen.card = ∑ L ∈ pen, (others L).card := by
        rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (pen.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- Vertex-triangle vs 4-point-line degree bound: if every `(u, v)` in `P ⊆ S × S` is joined
to a fixed vertex `p ∈ S` by 4-point lines `line[p, u], line[p, v] ∈ L4` with `u ≠ p` and `v ≠ p`,
then `P.card ≤ 9 * (L4.filter (p ∈ ·)).card ^ 2`. -/
theorem pair_rich_le_nine_mul_line_deg_sq {S : Finset ℝ²} {L4 : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) {P : Finset (ℝ² × ℝ²)}
    (hP : ∀ uv ∈ P, uv.1 ∈ S ∧ uv.2 ∈ S ∧ uv.1 ≠ p ∧ uv.2 ≠ p ∧
      line[ℝ, p, uv.1] ∈ L4 ∧ line[ℝ, p, uv.2] ∈ L4) :
    P.card ≤ 9 * (L4.filter (fun L => p ∈ L)).card ^ 2 := by
  let Lp := L4.filter (fun L => p ∈ L)
  let φ : ℝ² × ℝ² → AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² :=
    fun uv => (line[ℝ, p, uv.1], line[ℝ, p, uv.2])
  have hmaps : ∀ uv ∈ P, φ uv ∈ Lp ×ˢ Lp := by
    intro uv huv
    obtain ⟨_, _, _, _, h1, h2⟩ := hP uv huv
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨h1, left_mem_affineSpan_pair ℝ p uv.1⟩,
       Finset.mem_filter.mpr ⟨h2, left_mem_affineSpan_pair ℝ p uv.2⟩⟩
  have hfib : ∀ LM ∈ Lp ×ˢ Lp, (P.filter (fun uv => φ uv = LM)).card ≤ 9 := by
    intro LM hLM
    obtain ⟨hL, hM⟩ := Finset.mem_product.mp hLM
    obtain ⟨hLL4, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hML4, hpM⟩ := Finset.mem_filter.mp hM
    let fL := (S.filter (fun q => q ∈ LM.1)).erase p
    let fM := (S.filter (fun q => q ∈ LM.2)).erase p
    have hsub : P.filter (fun uv => φ uv = LM) ⊆ fL ×ˢ fM := by
      intro uv huv
      obtain ⟨huvP, hφ⟩ := Finset.mem_filter.mp huv
      obtain ⟨huS, hvS, hup, hvp, _, _⟩ := hP uv huvP
      have h1 : line[ℝ, p, uv.1] = LM.1 := congrArg Prod.fst hφ
      have h2 : line[ℝ, p, uv.2] = LM.2 := congrArg Prod.snd hφ
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨hup, Finset.mem_filter.mpr ⟨huS, ?_⟩⟩
        rw [← h1]; exact right_mem_affineSpan_pair ℝ p uv.1
      · refine Finset.mem_erase.mpr ⟨hvp, Finset.mem_filter.mpr ⟨hvS, ?_⟩⟩
        rw [← h2]; exact right_mem_affineSpan_pair ℝ p uv.2
    have hcL : fL.card = 3 := by
      dsimp only [fL]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hL4 LM.1 hLL4)]
    have hcM : fM.card = 3 := by
      dsimp only [fM]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpM⟩), four_points (hL4 LM.2 hML4)]
    calc (P.filter (fun uv => φ uv = LM)).card ≤ (fL ×ˢ fM).card := Finset.card_le_card hsub
      _ = fL.card * fM.card := Finset.card_product fL fM
      _ = 9 := by rw [hcL, hcM]
  calc P.card = ∑ LM ∈ Lp ×ˢ Lp, (P.filter (fun uv => φ uv = LM)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _LM ∈ Lp ×ˢ Lp, 9 := Finset.sum_le_sum hfib
    _ = (Lp ×ˢ Lp).card * 9 := by rw [Finset.sum_const, smul_eq_mul]
    _ = 9 * Lp.card ^ 2 := by rw [Finset.card_product]; ring

/-- Tripartite linear part-size lower bound: if `T' ⊆ A' × B' × C'` has `ρ * n ^ 3 ≤ T'.card`
and `B'.card + C'.card ≤ n`, then `4 * ρ * n ≤ A'.card`. -/
lemma part_card_ge_of_tri_card {a b c' t n : ℕ} {ρ : ℝ}
    (hn : 0 < n) (hbc : b + c' ≤ n)
    (htle : t ≤ a * (b * c')) (htge : ρ * (n : ℝ) ^ 3 ≤ (t : ℝ)) :
    4 * ρ * (n : ℝ) ≤ (a : ℝ) := by
  have hbc4 : 4 * (b * c') ≤ n ^ 2 := by
    have h1 : 4 * (b * c') ≤ (b + c') ^ 2 := by
      have hreal : (4 : ℝ) * ((b : ℝ) * c') ≤ ((b : ℝ) + c') ^ 2 := by
        have hnn : (0 : ℝ) ≤ ((b : ℝ) - c') ^ 2 := sq_nonneg _
        linarith
      exact_mod_cast hreal
    exact h1.trans (Nat.pow_le_pow_left hbc 2)
  have h4t : 4 * t ≤ a * n ^ 2 := by
    calc 4 * t ≤ 4 * (a * (b * c')) := Nat.mul_le_mul_left 4 htle
      _ = a * (4 * (b * c')) := by ring
      _ ≤ a * n ^ 2 := Nat.mul_le_mul_left a hbc4
  have h4tR : (4 : ℝ) * (t : ℝ) ≤ (a : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h4t
  have hnpos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hmul : (4 * ρ * (n : ℝ)) * (n : ℝ) ^ 2 ≤ (a : ℝ) * (n : ℝ) ^ 2 := by linarith
  exact le_of_mul_le_mul_right hmul hnpos

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R3.H2 := by
  intro h1 h2 c hc hc6
  obtain ⟨N, hcore⟩ := h2 c hc hc6
  refine ⟨max N 1, ?_⟩
  intro A B C hNcard hAB hAC hBC h5
  have hN : N ≤ A.card + B.card + C.card := (le_max_left N 1).trans hNcard
  have hposN : 0 < A.card + B.card + C.card := by
    have := (le_max_right N 1).trans hNcard; omega
  let S : Finset ℝ² := A ∪ B ∪ C
  have hScard : S.card = A.card + B.card + C.card := by
    have hABC : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hABC, Finset.card_union_of_disjoint hAB]
  let det (t : ℝ² × ℝ² × ℝ²) : ℝ :=
    (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0)
  have run_pos :
      ∀ (X Y Z : Finset ℝ²),
        X ∪ Y ∪ Z = S →
        Disjoint X Y → Disjoint X Z → Disjoint Y Z →
        X.card + Y.card + Z.card = S.card →
        let Tp := (X ×ˢ Y ×ˢ Z).filter (fun t =>
          0 < det t ∧
          line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
          line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
          line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1])
        (c / 9 : ℝ) * (S.card : ℝ) ^ 3 ≤ (Tp.card : ℝ) →
        False := by
    intro X Y Z hXYZ hXY hXZ hYZ hXYZcard Tp hTpge
    have hTp_ge' : (c / 9 : ℝ) * ((X.card + Y.card + Z.card : ℕ) : ℝ) ^ 3 ≤ (Tp.card : ℝ) := by
      rw [hXYZcard]; exact hTpge
    obtain ⟨A', B', C', T', hA'X, hB'Y, hC'Z, hT'Tp, hT'prod, hT'card, hdegA, hdegB, hdegC⟩ :=
      h1 (c / 9) (by linarith) X Y Z Tp (Finset.filter_subset _ _) hTp_ge'
    rw [hXYZcard] at hT'card hdegA hdegB hdegC
    have hT'card' : (c / 18 : ℝ) * (S.card : ℝ) ^ 3 ≤ (T'.card : ℝ) := by linarith
    have hdegA' : ∀ a ∈ A', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.1 = a)).card :=
      fun a ha => by have := hdegA a ha; linarith
    have hdegB' : ∀ b ∈ B', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.2.1 = b)).card :=
      fun b hb => by have := hdegB b hb; linarith
    have hdegC' : ∀ x ∈ C', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.2.2 = x)).card :=
      fun x hx => by have := hdegC x hx; linarith
    have hA'S : A' ⊆ S := hA'X.trans (hXYZ ▸ Finset.subset_union_left.trans Finset.subset_union_left)
    have hB'S : B' ⊆ S := hB'Y.trans (hXYZ ▸ Finset.subset_union_right.trans Finset.subset_union_left)
    have hC'S : C' ⊆ S := hC'Z.trans (hXYZ ▸ Finset.subset_union_right)
    have hA'B' : Disjoint A' B' := hXY.mono hA'X hB'Y
    have hA'C' : Disjoint A' C' := hXZ.mono hA'X hC'Z
    have hB'C' : Disjoint B' C' := hYZ.mono hB'Y hC'Z
    have hSpos : 0 < S.card := by omega
    have hT'le_prod : T'.card ≤ A'.card * (B'.card * C'.card) := by
      calc T'.card ≤ (A' ×ˢ B' ×ˢ C').card := Finset.card_le_card hT'prod
        _ = A'.card * (B'.card * C'.card) := by rw [Finset.card_product, Finset.card_product]
    have hA'ge : (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ A'.card := by
      have hbc : B'.card + C'.card ≤ S.card := by
        have hle := Finset.card_le_card hB'Y
        have hle2 := Finset.card_le_card hC'Z
        omega
      have h := part_card_ge_of_tri_card (ρ := c / 18) hSpos hbc hT'le_prod hT'card'
      linarith
    have hB'ge : (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ B'.card := by
      have hac : A'.card + C'.card ≤ S.card := by
        have hle := Finset.card_le_card hA'X
        have hle2 := Finset.card_le_card hC'Z
        omega
      have htle : T'.card ≤ B'.card * (A'.card * C'.card) := by
        calc T'.card ≤ A'.card * (B'.card * C'.card) := hT'le_prod
          _ = B'.card * (A'.card * C'.card) := by ring
      have h := part_card_ge_of_tri_card (ρ := c / 18) hSpos hac htle hT'card'
      linarith
    have hC'ge : (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ C'.card := by
      have hab : A'.card + B'.card ≤ S.card := by
        have hle := Finset.card_le_card hA'X
        have hle2 := Finset.card_le_card hB'Y
        omega
      have htle : T'.card ≤ C'.card * (A'.card * B'.card) := by
        calc T'.card ≤ A'.card * (B'.card * C'.card) := hT'le_prod
          _ = C'.card * (A'.card * B'.card) := by ring
      have h := part_card_ge_of_tri_card (ρ := c / 18) hSpos hab htle hT'card'
      linarith
    have hT'rich : ∀ t ∈ T',
        0 < det t ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1] :=
      fun t ht => (Finset.mem_filter.mp (hT'Tp ht)).2
    let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
    have hL4_iff : ∀ L, L ∈ L4 ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L => Set.Finite.mem_toFinset _
    have hL4_mem : ∀ L ∈ L4, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => (hL4_iff L).mp hL
    have hline_deg : ∀ p ∈ A' ∪ B' ∪ C', ∃ L : Finset (AffineSubspace ℝ ℝ²),
        (c / 162 : ℝ) * (S.card : ℝ) ^ 2 ≤ (L.card : ℝ) ^ 2 ∧
        3 * L.card ≤ S.card - 1 ∧
        ∀ l ∈ L, p ∈ l ∧ l ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
      intro p hp
      let Lp := L4.filter (fun L => p ∈ L)
      have hpS : p ∈ S := by
        rcases Finset.mem_union.mp hp with hpAB | hpC
        · rcases Finset.mem_union.mp hpAB with hpA | hpB
          · exact hA'S hpA
          · exact hB'S hpB
        · exact hC'S hpC
      refine ⟨Lp, ?_, pencil_bound hL4_mem hpS, fun l hl => ?_⟩
      · rcases Finset.mem_union.mp hp with hpAB | hpC
        · rcases Finset.mem_union.mp hpAB with hpA | hpB
          · let Pa := (T'.filter (fun t => t.1 = p)).image (fun t => (t.2.1, t.2.2))
            have hcard_eq : Pa.card = (T'.filter (fun t => t.1 = p)).card := by
              refine Finset.card_image_of_injOn fun t1 ht1 t2 ht2 heq => ?_
              have h1 := (Finset.mem_filter.mp ht1).2
              have h2 := (Finset.mem_filter.mp ht2).2
              exact Prod.ext (h1.trans h2.symm) heq
            have hPa_props : ∀ uv ∈ Pa, uv.1 ∈ S ∧ uv.2 ∈ S ∧ uv.1 ≠ p ∧ uv.2 ≠ p ∧
                line[ℝ, p, uv.1] ∈ L4 ∧ line[ℝ, p, uv.2] ∈ L4 := by
              intro uv huv
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp huv
              obtain ⟨htT', ht1⟩ := Finset.mem_filter.mp ht
              obtain ⟨htA, htBC⟩ := Finset.mem_product.mp (hT'prod htT')
              obtain ⟨htB, htC⟩ := Finset.mem_product.mp htBC
              obtain ⟨_, h12, _, h31, _, _, _⟩ := hT'rich t htT'
              have hne1 : t.2.1 ≠ p := fun h =>
                Finset.disjoint_left.mp hA'B' hpA (h ▸ htB)
              have hne2 : t.2.2 ≠ p := fun h =>
                Finset.disjoint_left.mp hA'C' hpA (h ▸ htC)
              refine ⟨hB'S htB, hC'S htC, hne1, hne2, ?_, ?_⟩
              · rw [← ht1]; exact (hL4_iff _).mpr h12
              · rw [← ht1, Set.pair_comm]; exact (hL4_iff _).mpr h31
            have hle : (T'.filter (fun t => t.1 = p)).card ≤ 9 * Lp.card ^ 2 := by
              rw [← hcard_eq]; exact pair_rich_le_nine_mul_line_deg_sq hL4_mem hpS hPa_props
            have hleR : ((T'.filter (fun t => t.1 = p)).card : ℝ) ≤ 9 * (Lp.card : ℝ) ^ 2 := by
              exact_mod_cast hle
            linarith [hdegA' p hpA]
          · let Pb := (T'.filter (fun t => t.2.1 = p)).image (fun t => (t.1, t.2.2))
            have hcard_eq : Pb.card = (T'.filter (fun t => t.2.1 = p)).card := by
              refine Finset.card_image_of_injOn fun t1 ht1 t2 ht2 heq => ?_
              have h1 := (Finset.mem_filter.mp ht1).2
              have h2 := (Finset.mem_filter.mp ht2).2
              obtain ⟨e1, e2⟩ := Prod.mk.inj heq
              exact Prod.ext e1 (Prod.ext (h1.trans h2.symm) e2)
            have hPb_props : ∀ uv ∈ Pb, uv.1 ∈ S ∧ uv.2 ∈ S ∧ uv.1 ≠ p ∧ uv.2 ≠ p ∧
                line[ℝ, p, uv.1] ∈ L4 ∧ line[ℝ, p, uv.2] ∈ L4 := by
              intro uv huv
              obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp huv
              obtain ⟨htT', ht2⟩ := Finset.mem_filter.mp ht
              obtain ⟨htA, htBC⟩ := Finset.mem_product.mp (hT'prod htT')
              obtain ⟨htB, htC⟩ := Finset.mem_product.mp htBC
              obtain ⟨_, h12, h23, _, _, _, _⟩ := hT'rich t htT'
              have hne1 : t.1 ≠ p := fun h =>
                Finset.disjoint_left.mp hA'B' (h ▸ htA) hpB
              have hne2 : t.2.2 ≠ p := fun h =>
                Finset.disjoint_left.mp hB'C' hpB (h ▸ htC)
              refine ⟨hA'S htA, hC'S htC, hne1, hne2, ?_, ?_⟩
              · rw [← ht2, Set.pair_comm]; exact (hL4_iff _).mpr h12
              · rw [← ht2]; exact (hL4_iff _).mpr h23
            have hle : (T'.filter (fun t => t.2.1 = p)).card ≤ 9 * Lp.card ^ 2 := by
              rw [← hcard_eq]; exact pair_rich_le_nine_mul_line_deg_sq hL4_mem hpS hPb_props
            have hleR : ((T'.filter (fun t => t.2.1 = p)).card : ℝ) ≤ 9 * (Lp.card : ℝ) ^ 2 := by
              exact_mod_cast hle
            linarith [hdegB' p hpB]
        · let Pc := (T'.filter (fun t => t.2.2 = p)).image (fun t => (t.1, t.2.1))
          have hcard_eq : Pc.card = (T'.filter (fun t => t.2.2 = p)).card := by
            refine Finset.card_image_of_injOn fun t1 ht1 t2 ht2 heq => ?_
            have h1 := (Finset.mem_filter.mp ht1).2
            have h2 := (Finset.mem_filter.mp ht2).2
            obtain ⟨e1, e2⟩ := Prod.mk.inj heq
            exact Prod.ext e1 (Prod.ext e2 (h1.trans h2.symm))
          have hPc_props : ∀ uv ∈ Pc, uv.1 ∈ S ∧ uv.2 ∈ S ∧ uv.1 ≠ p ∧ uv.2 ≠ p ∧
              line[ℝ, p, uv.1] ∈ L4 ∧ line[ℝ, p, uv.2] ∈ L4 := by
            intro uv huv
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp huv
            obtain ⟨htT', ht3⟩ := Finset.mem_filter.mp ht
            obtain ⟨htA, htBC⟩ := Finset.mem_product.mp (hT'prod htT')
            obtain ⟨htB, htC⟩ := Finset.mem_product.mp htBC
            obtain ⟨_, _, h23, h31, _, _, _⟩ := hT'rich t htT'
            have hne1 : t.1 ≠ p := fun h =>
              Finset.disjoint_left.mp hA'C' (h ▸ htA) hpC
            have hne2 : t.2.1 ≠ p := fun h =>
              Finset.disjoint_left.mp hB'C' (h ▸ htB) hpC
            refine ⟨hA'S htA, hB'S htB, hne1, hne2, ?_, ?_⟩
            · rw [← ht3]; exact (hL4_iff _).mpr h31
            · rw [← ht3, Set.pair_comm]; exact (hL4_iff _).mpr h23
          have hle : (T'.filter (fun t => t.2.2 = p)).card ≤ 9 * Lp.card ^ 2 := by
            rw [← hcard_eq]; exact pair_rich_le_nine_mul_line_deg_sq hL4_mem hpS hPc_props
          have hleR : ((T'.filter (fun t => t.2.2 = p)).card : ℝ) ≤ 9 * (Lp.card : ℝ) ^ 2 := by
            exact_mod_cast hle
          linarith [hdegC' p hpC]
      · obtain ⟨hlL4, hpl⟩ := Finset.mem_filter.mp hl
        exact ⟨hpl, hL4_mem l hlL4⟩
    have hlt := hcore S A' B' C' T' (hScard.symm ▸ hN) h5 hA'S hB'S hC'S hA'B' hA'C' hB'C'
      hT'prod hA'ge hB'ge hC'ge hT'rich hdegA' hdegB' hdegC' hline_deg
    linarith
  by_contra hnotlt
  have hTge : (2 / 9 : ℝ) * c * (S.card : ℝ) ^ 3 ≤
      (((A ×ˢ B ×ˢ C).filter (fun t =>
        det t ≠ 0 ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1])).card : ℝ) := by
    rw [hScard]; exact not_lt.mp hnotlt
  let T := (A ×ˢ B ×ˢ C).filter (fun t =>
    det t ≠ 0 ∧
    line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
    line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
    line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1])
  let Tpos := T.filter (fun t => 0 < det t)
  let Tneg := T.filter (fun t => det t < 0)
  have hpart : Tpos.card + Tneg.card = T.card := by
    have hdisj : Disjoint Tpos Tneg := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : Tpos ∪ Tneg = T := by
      ext t
      simp only [Tpos, Tneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
      · intro ht
        have hne : det t ≠ 0 := (Finset.mem_filter.mp ht).2.1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨ht, hlt⟩
        · left; exact ⟨ht, hgt⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hpartR : (Tpos.card : ℝ) + (Tneg.card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
  by_cases hpos_big : (c / 9 : ℝ) * (S.card : ℝ) ^ 3 ≤ (Tpos.card : ℝ)
  · have hTpos_sub : Tpos ⊆ (A ×ˢ B ×ˢ C).filter (fun t =>
        0 < det t ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1]) := by
      intro t ht
      obtain ⟨htT, hpos⟩ := Finset.mem_filter.mp ht
      obtain ⟨htprod, _, hrest⟩ := Finset.mem_filter.mp htT
      exact Finset.mem_filter.mpr ⟨htprod, hpos, hrest⟩
    have hleR := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hTpos_sub)
    exact run_pos A B C rfl hAB hAC hBC hScard.symm (hpos_big.trans hleR)
  · have hneg_big : (c / 9 : ℝ) * (S.card : ℝ) ^ 3 ≤ (Tneg.card : ℝ) := by linarith
    let sw : ℝ² × ℝ² × ℝ² → ℝ² × ℝ² × ℝ² := fun t => (t.1, t.2.2, t.2.1)
    have hsw_inj : Function.Injective sw := fun t1 t2 heq => by
      dsimp only [sw] at heq
      obtain ⟨h1, hrest⟩ := Prod.mk.inj heq
      obtain ⟨h2, h3⟩ := Prod.mk.inj hrest
      exact Prod.ext h1 (Prod.ext h3 h2)
    have hACB : A ∪ C ∪ B = S := by
      ext x; simp only [S, Finset.mem_union]; tauto
    have hACB_card : A.card + C.card + B.card = S.card := by omega
    have hsub_sw : Tneg.image sw ⊆ (A ×ˢ C ×ˢ B).filter (fun t =>
        0 < det t ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1]) := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨htT, hneg⟩ := Finset.mem_filter.mp ht
      obtain ⟨htprod, _, h12, h23, h31, hn1, hn2, hn3⟩ := Finset.mem_filter.mp htT
      obtain ⟨haA, hbc⟩ := Finset.mem_product.mp htprod
      obtain ⟨hbB, hcC⟩ := Finset.mem_product.mp hbc
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, Finset.mem_product.mpr ⟨hcC, hbB⟩⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [sw, det] at hneg ⊢; linarith
      · dsimp only [sw]; rw [Set.pair_comm]; exact h31
      · dsimp only [sw]; rw [Set.pair_comm]; exact h23
      · dsimp only [sw]; rw [Set.pair_comm]; exact h12
      · dsimp only [sw]
        rw [Set.pair_comm t.1 t.2.2, Set.pair_comm t.2.2 t.2.1]
        exact hn2.symm
      · dsimp only [sw]
        rw [Set.pair_comm t.2.2 t.2.1, Set.pair_comm t.2.1 t.1]
        exact hn1.symm
      · dsimp only [sw]
        rw [Set.pair_comm t.2.1 t.1, Set.pair_comm t.1 t.2.2]
        exact hn3.symm
    have hle := (Finset.card_image_of_injective Tneg hsw_inj).symm.le.trans
      (Finset.card_le_card hsub_sw)
    have hleR := Nat.cast_le (α := ℝ).mpr hle
    exact run_pos A C B hACB hAC hAB hBC.symm hACB_card (hneg_big.trans hleR)

end OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1
