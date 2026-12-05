import OMAReductions.R_Erdos101_erdos_101_R14
import Mathlib.Tactic

/-!
# Four-Partite 4-Cycle Regularization, Disjoint-Part Bipartite Four-Line Density, and Cauchy-Schwarz Energy (`R14.H2.R3`)

Reduces `OMA.R_Erdos101_erdos_101_R14.H2` (vanishing density `o(|S|⁴)` of nondegenerate 4-cycles
of four-point lines in five-free planar sets `S ⊆ ℝ²`) orthogonally to projective two-center
charts via 4-partite cycle regularization and bipartite four-point-line incidence bounds.

Unconditionally proved inside this reduction:
1. **Opposite-side distinctness (`nondeg_cycle_opposite_sides_ne`)**: every nondegenerate 4-cycle
   `(a, b, x, d)` of four-point lines automatically has pairwise distinct opposite sides
   `line[ℝ, a, b] ≠ line[ℝ, x, d]` and `line[ℝ, b, x] ≠ line[ℝ, d, a]`.
2. **Linear part-size lower bounds (`part_card_lb_of_four_partite`)**: any 4-partite cycle family
   `Q' ⊆ A ×ˢ B ×ˢ C ×ˢ D` with `ρ * |S|⁴ ≤ |Q'|` forces `ρ * |S| ≤ |A|, |B|, |C|, |D|`.
3. **Disjoint-part bipartite four-line fiber cap (`bipartite_edges_le_four_mul_lines`)**: for any
   two disjoint subsets `X, Y ⊆ S` and edge set `E ⊆ X ×ˢ Y` of four-point lines, each line
   `L ∈ L(E)` intersects `X` and `Y` in `x + y ≤ 4` points, hence carries at most `x * y ≤ 4`
   bipartite pairs, giving `|E| ≤ 4 * |E.image (fun p => line[ℝ, p.1, p.2])|`.
4. **Quadratic bipartite four-line densities (`bipartite_lines_lb_of_cycles`)**: projecting `Q'`
   onto each of the four cyclic sides `(A, B)`, `(B, C)`, `(C, D)`, `(D, A)` yields at least
   `ρ * |S|²` bipartite pairs and at least `(ρ / 4) * |S|²` distinct four-point lines per side.
5. **Exact part incidence conservation and Cauchy-Schwarz energy (`sum_first_deg_eq_card`,
   `nat_sq_sum_le_card_mul_sum_sq`)**: `∑ a ∈ A, deg_1(a) = |Q'|` and
   `|Q'|² ≤ |A| * ∑ a ∈ A, deg_1(a)²`.

This splits `OMA.R_Erdos101_erdos_101_R14.H2` into:
- `H1`: standalone 4-partite minimum-degree ordered 4-tuple extraction (`A, B, C, D ⊆ S` disjoint,
  `Q' ⊆ Q`, `ρ * |S|⁴ ≤ |Q'|`, minimum degree `≥ ρ * |S|³` in every part);
- `H2`: vanishing 4-cycle density on 4-partite minimum-degree nondegenerate 4-cycle systems
  equipped with opposite-side distinctness, linear part sizes, quadratic bipartite four-line
  densities on all four cyclic sides, and Cauchy-Schwarz cycle-degree energy.
-/

namespace OMA.R_Erdos101_erdos_101_R14_H2_R3

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- Four-partite minimum-degree ordered 4-tuple extraction: from any dense family `Q` of
pairwise-distinct ordered 4-tuples in `S` (`c * |S|^4 ≤ |Q|`), extract pairwise-disjoint parts
`A, B, C, D ⊆ S` and `Q' ⊆ Q` with `ρ * |S|^4 ≤ |Q'|` such that every `q ∈ Q'` lies in
`A × B × C × D` and every vertex in each part has degree at least `ρ * |S|^3` in `Q'`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ ρ : ℝ, 0 < ρ ∧
  ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
  (∀ q ∈ Q,
    q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
    q.2.2.2 ≠ q.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2) →
  c * (S.card : ℝ) ^ 4 ≤ Q.card →
  ∃ (A B C D : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
    A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧ Q' ⊆ Q ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
    Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
    ρ * (S.card : ℝ) ^ 4 ≤ Q'.card ∧
    (∀ q ∈ Q', q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D) ∧
    (∀ a ∈ A, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.1 = a)).card) ∧
    (∀ b ∈ B, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.2.1 = b)).card) ∧
    (∀ x ∈ C, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.2.2.1 = x)).card) ∧
    (∀ d ∈ D, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.2.2.2 = d)).card)

/-- Core: vanishing density of 4-partite minimum-degree nondegenerate 4-cycles of four-point lines
equipped with opposite-side distinctness, linear part sizes, disjoint-part bipartite four-line
densities on all four cyclic sides, and Cauchy-Schwarz cycle-degree energy. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
  ∀ (S A B C D : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
  let n : ℝ := S.card
  let L4 := linesWithPointsFor 4 (S : Set ℝ²)
  let E_AB := Q'.image (fun q => (q.1, q.2.1))
  let E_BC := Q'.image (fun q => (q.2.1, q.2.2.1))
  let E_CD := Q'.image (fun q => (q.2.2.1, q.2.2.2))
  let E_DA := Q'.image (fun q => (q.2.2.2, q.1))
  let L (E : Finset (ℝ² × ℝ²)) := E.image (fun p => line[ℝ, p.1, p.2])
  N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S →
  Disjoint A B → Disjoint A C → Disjoint A D →
  Disjoint B C → Disjoint B D → Disjoint C D →
  ρ * n ≤ A.card → ρ * n ≤ B.card → ρ * n ≤ C.card → ρ * n ≤ D.card →
  (∀ q ∈ Q', q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D ∧
    line[ℝ, q.1, q.2.1] ∈ L4 ∧ line[ℝ, q.2.1, q.2.2.1] ∈ L4 ∧
    line[ℝ, q.2.2.1, q.2.2.2] ∈ L4 ∧ line[ℝ, q.2.2.2, q.1] ∈ L4 ∧
    line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.1, q.2.2.1] ∧
    line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
    line[ℝ, q.2.2.1, q.2.2.2] ≠ line[ℝ, q.2.2.2, q.1] ∧
    line[ℝ, q.2.2.2, q.1] ≠ line[ℝ, q.1, q.2.1] ∧
    line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
    line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.2, q.1]) →
  (∀ a ∈ A, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.1 = a)).card) →
  (∀ b ∈ B, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.2.1 = b)).card) →
  (∀ x ∈ C, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.2.2.1 = x)).card) →
  (∀ d ∈ D, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.2.2.2 = d)).card) →
  E_AB.card ≤ 4 * (L E_AB).card → E_BC.card ≤ 4 * (L E_BC).card →
  E_CD.card ≤ 4 * (L E_CD).card → E_DA.card ≤ 4 * (L E_DA).card →
  (ρ / 4) * n ^ 2 ≤ (L E_AB).card → (ρ / 4) * n ^ 2 ≤ (L E_BC).card →
  (ρ / 4) * n ^ 2 ≤ (L E_CD).card → (ρ / 4) * n ^ 2 ≤ (L E_DA).card →
  Q'.card ^ 2 ≤ A.card * ∑ a ∈ A, (Q'.filter (fun q => q.1 = a)).card ^ 2 →
  (Q'.card : ℝ) < ρ * n ^ 4

/-- Nondegenerate 4-cycles automatically have distinct opposite sides. -/
lemma nondeg_cycle_opposite_sides_ne {a b x d : ℝ²}
    (hbc : b ≠ x) (hcd : x ≠ d) (hab_bc : line[ℝ, a, b] ≠ line[ℝ, b, x])
    (hbc_cd : line[ℝ, b, x] ≠ line[ℝ, x, d]) :
    line[ℝ, a, b] ≠ line[ℝ, x, d] ∧ line[ℝ, b, x] ≠ line[ℝ, d, a] := by
  refine ⟨?_, ?_⟩
  · intro heq
    have hb : b ∈ line[ℝ, a, b] := right_mem_affineSpan_pair ℝ a b
    have hx : x ∈ line[ℝ, a, b] := heq ▸ left_mem_affineSpan_pair ℝ x d
    exact hab_bc (affineSpan_pair_eq_of_mem_of_mem_of_ne hb hx hbc).symm
  · intro heq
    have hx : x ∈ line[ℝ, b, x] := right_mem_affineSpan_pair ℝ b x
    have hd : d ∈ line[ℝ, b, x] := heq ▸ left_mem_affineSpan_pair ℝ d a
    exact hbc_cd (affineSpan_pair_eq_of_mem_of_mem_of_ne hx hd hcd).symm

lemma four_line_filter_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, hset]
  exact hL.2

/-- Disjoint-part bipartite four-line fiber cap: every four-point line meets two disjoint parts
`X, Y ⊆ S` in `x + y ≤ 4` points, hence carries at most `x * y ≤ 4` bipartite pairs, yielding
`|E| ≤ 4 * |E.image (fun p => line[ℝ, p.1, p.2])|`. -/
lemma bipartite_edges_le_four_mul_lines {S X Y : Finset ℝ²} {E : Finset (ℝ² × ℝ²)}
    (hXS : X ⊆ S) (hYS : Y ⊆ S) (hXY : Disjoint X Y)
    (hE_part : ∀ p ∈ E, p.1 ∈ X ∧ p.2 ∈ Y)
    (hE_line : ∀ p ∈ E, line[ℝ, p.1, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    E.card ≤ 4 * (E.image (fun p => line[ℝ, p.1, p.2])).card := by
  let lineOf : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, p.1, p.2]
  let Lset := E.image lineOf
  have hfib : ∀ L ∈ Lset, (E.filter (fun p => lineOf p = L)).card ≤ 4 := by
    intro L hL
    obtain ⟨p0, hp0E, rfl⟩ := Finset.mem_image.mp hL
    have hS4 : (S.filter (fun z => z ∈ lineOf p0)).card = 4 :=
      four_line_filter_card (hE_line p0 hp0E)
    let FX := X.filter (fun z => z ∈ lineOf p0)
    let FY := Y.filter (fun z => z ∈ lineOf p0)
    have hsub : E.filter (fun p => lineOf p = lineOf p0) ⊆ FX ×ˢ FY := by
      intro p hp
      obtain ⟨hpE, hpeq⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpX, hpY⟩ := hE_part p hpE
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hpX, ?_⟩, Finset.mem_filter.mpr ⟨hpY, ?_⟩⟩
      · rw [← hpeq]; exact left_mem_affineSpan_pair ℝ p.1 p.2
      · rw [← hpeq]; exact right_mem_affineSpan_pair ℝ p.1 p.2
    have hdisjF : Disjoint FX FY :=
      Finset.disjoint_left.mpr fun z hzX hzY =>
        Finset.disjoint_left.mp hXY (Finset.mem_filter.mp hzX).1 (Finset.mem_filter.mp hzY).1
    have hunion_sub : FX ∪ FY ⊆ S.filter (fun z => z ∈ lineOf p0) := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzX | hzY
      · exact Finset.mem_filter.mpr ⟨hXS (Finset.mem_filter.mp hzX).1, (Finset.mem_filter.mp hzX).2⟩
      · exact Finset.mem_filter.mpr ⟨hYS (Finset.mem_filter.mp hzY).1, (Finset.mem_filter.mp hzY).2⟩
    have hsum4 : FX.card + FY.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisjF, ← hS4]
      exact Finset.card_le_card hunion_sub
    have hmul4 : FX.card * FY.card ≤ 4 := by
      have hz : (FX.card : ℤ) * (FY.card : ℤ) ≤ 4 := by
        have hs : (FX.card : ℤ) + (FY.card : ℤ) ≤ 4 := by exact_mod_cast hsum4
        nlinarith [sq_nonneg ((FX.card : ℤ) - (FY.card : ℤ))]
      exact_mod_cast hz
    calc
      (E.filter (fun p => lineOf p = lineOf p0)).card ≤ (FX ×ˢ FY).card := Finset.card_le_card hsub
      _ = FX.card * FY.card := Finset.card_product FX FY
      _ ≤ 4 := hmul4
  calc
    E.card = ∑ L ∈ Lset, (E.filter (fun p => lineOf p = L)).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => Finset.mem_image_of_mem lineOf hp
    _ ≤ ∑ _L ∈ Lset, 4 := Finset.sum_le_sum hfib
    _ = 4 * Lset.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Linear part-size lower bound from a 4-partite dense quadruple family. -/
lemma part_card_lb_of_four_partite {S X Y Z W : Finset ℝ²}
    {Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)} {ρ : ℝ}
    (hSpos : 0 < S.card) (hYS : Y ⊆ S) (hZS : Z ⊆ S) (hWS : W ⊆ S)
    (hQcard : Q'.card ≤ X.card * Y.card * Z.card * W.card)
    (hdense : ρ * (S.card : ℝ) ^ 4 ≤ Q'.card) :
    ρ * (S.card : ℝ) ≤ X.card := by
  have hle : Q'.card ≤ X.card * S.card ^ 3 := by
    have h1 := Finset.card_le_card hYS
    have h2 := Finset.card_le_card hZS
    have h3 := Finset.card_le_card hWS
    have hmul : Y.card * Z.card * W.card ≤ S.card ^ 3 := by
      calc
        Y.card * Z.card * W.card ≤ S.card * S.card * S.card :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
        _ = S.card ^ 3 := by ring
    calc
      Q'.card ≤ X.card * Y.card * Z.card * W.card := hQcard
      _ = X.card * (Y.card * Z.card * W.card) := by ring
      _ ≤ X.card * S.card ^ 3 := Nat.mul_le_mul_left X.card hmul
  have hreal : (Q'.card : ℝ) ≤ (X.card : ℝ) * (S.card : ℝ) ^ 3 := by exact_mod_cast hle
  have hS3 : (0 : ℝ) < (S.card : ℝ) ^ 3 := pow_pos (by exact_mod_cast hSpos) 3
  have hmul : (ρ * (S.card : ℝ)) * (S.card : ℝ) ^ 3 ≤ (X.card : ℝ) * (S.card : ℝ) ^ 3 := by
    have h4 : (ρ * (S.card : ℝ)) * (S.card : ℝ) ^ 3 = ρ * (S.card : ℝ) ^ 4 := by ring
    rw [h4]
    exact hdense.trans hreal
  exact le_of_mul_le_mul_right hmul hS3

/-- Quadratic bipartite side-edge and four-line density lower bound from a 4-partite cycle family. -/
lemma bipartite_lines_lb_of_cycles {S X Y Z W : Finset ℝ²}
    {Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    {f : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ² × ℝ²} {g : (ℝ² × ℝ² × ℝ² × ℝ²) → ℝ² × ℝ²}
    {ρ : ℝ} (hSpos : 0 < S.card)
    (hXS : X ⊆ S) (hYS : Y ⊆ S) (hZS : Z ⊆ S) (hWS : W ⊆ S) (hXY : Disjoint X Y)
    (hf : ∀ q ∈ Q', (f q).1 ∈ X ∧ (f q).2 ∈ Y ∧
      line[ℝ, (f q).1, (f q).2] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hg : ∀ q ∈ Q', (g q).1 ∈ Z ∧ (g q).2 ∈ W)
    (hinj : ∀ q1 ∈ Q', ∀ q2 ∈ Q', f q1 = f q2 → g q1 = g q2 → q1 = q2)
    (hdense : ρ * (S.card : ℝ) ^ 4 ≤ Q'.card) :
    let E := Q'.image f
    E.card ≤ 4 * (E.image (fun p => line[ℝ, p.1, p.2])).card ∧
    (ρ / 4) * (S.card : ℝ) ^ 2 ≤ (E.image (fun p => line[ℝ, p.1, p.2])).card := by
  intro E
  have hE_part : ∀ p ∈ E, p.1 ∈ X ∧ p.2 ∈ Y := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(hf q hq).1, (hf q hq).2.1⟩
  have hE_line : ∀ p ∈ E, line[ℝ, p.1, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (hf q hq).2.2
  have hcap : E.card ≤ 4 * (E.image (fun p => line[ℝ, p.1, p.2])).card :=
    bipartite_edges_le_four_mul_lines hXS hYS hXY hE_part hE_line
  have hQle : Q'.card ≤ E.card * (Z.card * W.card) := by
    have hprod : Q'.card ≤ (E ×ˢ (Z ×ˢ W)).card := by
      refine Finset.card_le_card_of_injOn (fun q => (f q, g q)) ?_ ?_
      · intro q hq
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem f hq,
          Finset.mem_product.mpr (hg q hq)⟩
      · intro q1 hq1 q2 hq2 heq
        have hp := Prod.mk.inj heq
        exact hinj q1 hq1 q2 hq2 hp.1 hp.2
    simpa [Finset.card_product] using hprod
  have hQleS : Q'.card ≤ E.card * S.card ^ 2 := by
    have hZW : Z.card * W.card ≤ S.card ^ 2 := by
      calc
        Z.card * W.card ≤ S.card * S.card :=
          Nat.mul_le_mul (Finset.card_le_card hZS) (Finset.card_le_card hWS)
        _ = S.card ^ 2 := (sq S.card).symm
    exact hQle.trans (Nat.mul_le_mul_left E.card hZW)
  have hE_lb : ρ * (S.card : ℝ) ^ 2 ≤ E.card := by
    have hreal : (Q'.card : ℝ) ≤ (E.card : ℝ) * (S.card : ℝ) ^ 2 := by exact_mod_cast hQleS
    have hS2 : (0 : ℝ) < (S.card : ℝ) ^ 2 := pow_pos (by exact_mod_cast hSpos) 2
    have hmul : (ρ * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ 2 ≤ (E.card : ℝ) * (S.card : ℝ) ^ 2 := by
      have h4 : (ρ * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ 2 = ρ * (S.card : ℝ) ^ 4 := by ring
      rw [h4]
      exact hdense.trans hreal
    exact le_of_mul_le_mul_right hmul hS2
  have hL_lb : (ρ / 4) * (S.card : ℝ) ^ 2 ≤ (E.image (fun p => line[ℝ, p.1, p.2])).card := by
    have hcapR : (E.card : ℝ) ≤ 4 * ((E.image (fun p => line[ℝ, p.1, p.2])).card : ℝ) := by
      exact_mod_cast hcap
    linarith
  exact ⟨hcap, hL_lb⟩

/-- Exact incidence conservation for the first coordinate of a 4-partite family. -/
lemma sum_first_deg_eq_card {A : Finset ℝ²} {Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hQA : ∀ q ∈ Q', q.1 ∈ A) :
    (∑ a ∈ A, (Q'.filter (fun q => q.1 = a)).card) = Q'.card := by
  calc
    (∑ a ∈ A, (Q'.filter (fun q => q.1 = a)).card)
        = ∑ a ∈ A, ∑ q ∈ Q', if q.1 = a then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.card_filter]
    _ = ∑ q ∈ Q', ∑ a ∈ A, if q.1 = a then 1 else 0 := Finset.sum_comm
    _ = ∑ q ∈ Q', 1 := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [Finset.sum_ite_eq A q.1, if_pos (hQA q hq)]
    _ = Q'.card := by simp

/-- Elementary discrete Cauchy-Schwarz inequality on `Finset`: `(∑ f)^2 ≤ |s| * ∑ f^2`. -/
lemma nat_sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand :
      (∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
        2 * ((s.card : ℤ) * (∑ x ∈ s, (f x : ℤ) ^ 2) - (∑ x ∈ s, (f x : ℤ)) ^ 2) := by
    have h1 : ∀ x ∈ s,
        (∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2) =
          (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
            ∑ y ∈ s, (f y : ℤ) ^ 2 := by
      intro x _
      calc
        ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2
            = ∑ y ∈ s, (((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ)) + (f y : ℤ) ^ 2) :=
              Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ y ∈ s, ((f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ))) + ∑ y ∈ s, (f y : ℤ) ^ 2 :=
              Finset.sum_add_distrib
        _ = ((∑ _y ∈ s, (f x : ℤ) ^ 2) - ∑ y ∈ s, 2 * (f x : ℤ) * (f y : ℤ)) +
              ∑ y ∈ s, (f y : ℤ) ^ 2 := by
              rw [Finset.sum_sub_distrib]
        _ = (s.card : ℤ) * (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (∑ y ∈ s, (f y : ℤ)) +
              ∑ y ∈ s, (f y : ℤ) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : (∑ x ∈ s, 2 * (f x : ℤ) * ∑ y ∈ s, (f y : ℤ)) =
        2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  have hz : ((∑ x ∈ s, f x) ^ 2 : ℤ) ≤ ((s.card * ∑ x ∈ s, (f x) ^ 2 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hz

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R14.H2 := by
  intro h1 h2 c hc
  obtain ⟨ρ, hρ, hextract⟩ := h1 c hc
  obtain ⟨N, hsparse⟩ := h2 ρ hρ
  refine ⟨max N 1, fun S hScard hS5 => ?_⟩
  by_contra! hQdense0
  let Q := (S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
    let (a, b, c', d) := q
    a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧ d ≠ a ∧ a ≠ c' ∧ b ≠ d ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, d, a] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
    line[ℝ, b, c'] ≠ line[ℝ, c', d] ∧
    line[ℝ, c', d] ≠ line[ℝ, d, a] ∧
    line[ℝ, d, a] ≠ line[ℝ, a, b])
  have hQdense : c * (S.card : ℝ) ^ 4 ≤ Q.card := by
    convert hQdense0 using 2
  have hSpos : 0 < S.card := lt_of_lt_of_le (by norm_num) ((le_max_right N 1).trans hScard)
  have hQdist : ∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      q.2.2.2 ≠ q.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 := by
    intro q hq
    obtain ⟨hmem, hprop⟩ := Finset.mem_filter.mp hq
    rcases q with ⟨a, b, x, d⟩
    simp only [Finset.mem_product] at hmem
    obtain ⟨ha, hb, hx, hd⟩ := hmem
    obtain ⟨hab, hbx, hxd, hda, hax, hbd, _⟩ := hprop
    exact ⟨ha, hb, hx, hd, hab, hbx, hxd, hda, hax, hbd⟩
  obtain ⟨A, B, C, D, Q', hAS, hBS, hCS, hDS, hQ'Q,
    hdAB, hdAC, hdAD, hdBC, hdBD, hdCD, hQ'dense, hQ'part,
    hdegA, hdegB, hdegC, hdegD⟩ := hextract S Q hQdist hQdense
  have hQ'prod : Q'.card ≤ A.card * B.card * C.card * D.card := by
    have hsub : Q' ⊆ A ×ˢ B ×ˢ C ×ˢ D := by
      intro q hq
      obtain ⟨ha, hb, hx, hd⟩ := hQ'part q hq
      exact Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨hx, hd⟩⟩⟩
    have hle := Finset.card_le_card hsub
    simpa [Finset.card_product, mul_assoc] using hle
  have hAlb : ρ * (S.card : ℝ) ≤ A.card :=
    part_card_lb_of_four_partite hSpos hBS hCS hDS hQ'prod hQ'dense
  have hBlb : ρ * (S.card : ℝ) ≤ B.card :=
    part_card_lb_of_four_partite hSpos hAS hCS hDS (by convert hQ'prod using 1; ring) hQ'dense
  have hClb : ρ * (S.card : ℝ) ≤ C.card :=
    part_card_lb_of_four_partite hSpos hAS hBS hDS (by convert hQ'prod using 1; ring) hQ'dense
  have hDlb : ρ * (S.card : ℝ) ≤ D.card :=
    part_card_lb_of_four_partite hSpos hAS hBS hCS (by convert hQ'prod using 1; ring) hQ'dense
  have hQ'full : ∀ q ∈ Q', q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D ∧
      line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q.2.1, q.2.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q.2.2.1, q.2.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q.2.2.2, q.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.1, q.2.2.1] ∧
      line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
      line[ℝ, q.2.2.1, q.2.2.2] ≠ line[ℝ, q.2.2.2, q.1] ∧
      line[ℝ, q.2.2.2, q.1] ≠ line[ℝ, q.1, q.2.1] ∧
      line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
      line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.2, q.1] := by
    intro q hq
    obtain ⟨ha, hb, hx, hd⟩ := hQ'part q hq
    have hprop := (Finset.mem_filter.mp (hQ'Q hq)).2
    rcases q with ⟨a, b, x, d⟩
    obtain ⟨_, hbx, hxd, _, _, _, hLab, hLbc, hLcd, hLda, h12, h23, h34, h41⟩ := hprop
    obtain ⟨hopp1, hopp2⟩ := nondeg_cycle_opposite_sides_ne hbx hxd h12 h23
    exact ⟨ha, hb, hx, hd, hLab, hLbc, hLcd, hLda, h12, h23, h34, h41, hopp1, hopp2⟩
  obtain ⟨hcapAB, hlbAB⟩ := bipartite_lines_lb_of_cycles hSpos hAS hBS hCS hDS hdAB
    (f := fun q => (q.1, q.2.1)) (g := fun q => (q.2.2.1, q.2.2.2))
    (fun q hq => ⟨(hQ'full q hq).1, (hQ'full q hq).2.1, (hQ'full q hq).2.2.2.2.1⟩)
    (fun q hq => ⟨(hQ'full q hq).2.2.1, (hQ'full q hq).2.2.2.1⟩)
    (by
      rintro ⟨a1, b1, x1, d1⟩ _ ⟨a2, b2, x2, d2⟩ _ h1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rfl)
    hQ'dense
  obtain ⟨hcapBC, hlbBC⟩ := bipartite_lines_lb_of_cycles hSpos hBS hCS hDS hAS hdBC
    (f := fun q => (q.2.1, q.2.2.1)) (g := fun q => (q.2.2.2, q.1))
    (fun q hq => ⟨(hQ'full q hq).2.1, (hQ'full q hq).2.2.1, (hQ'full q hq).2.2.2.2.2.1⟩)
    (fun q hq => ⟨(hQ'full q hq).2.2.2.1, (hQ'full q hq).1⟩)
    (by
      rintro ⟨a1, b1, x1, d1⟩ _ ⟨a2, b2, x2, d2⟩ _ h1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rfl)
    hQ'dense
  obtain ⟨hcapCD, hlbCD⟩ := bipartite_lines_lb_of_cycles hSpos hCS hDS hAS hBS hdCD
    (f := fun q => (q.2.2.1, q.2.2.2)) (g := fun q => (q.1, q.2.1))
    (fun q hq => ⟨(hQ'full q hq).2.2.1, (hQ'full q hq).2.2.2.1, (hQ'full q hq).2.2.2.2.2.2.1⟩)
    (fun q hq => ⟨(hQ'full q hq).1, (hQ'full q hq).2.1⟩)
    (by
      rintro ⟨a1, b1, x1, d1⟩ _ ⟨a2, b2, x2, d2⟩ _ h1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rfl)
    hQ'dense
  obtain ⟨hcapDA, hlbDA⟩ := bipartite_lines_lb_of_cycles hSpos hDS hAS hBS hCS hdAD.symm
    (f := fun q => (q.2.2.2, q.1)) (g := fun q => (q.2.1, q.2.2.1))
    (fun q hq => ⟨(hQ'full q hq).2.2.2.1, (hQ'full q hq).1, (hQ'full q hq).2.2.2.2.2.2.2.1⟩)
    (fun q hq => ⟨(hQ'full q hq).2.1, (hQ'full q hq).2.2.1⟩)
    (by
      rintro ⟨a1, b1, x1, d1⟩ _ ⟨a2, b2, x2, d2⟩ _ h1 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rfl)
    hQ'dense
  have henergy : Q'.card ^ 2 ≤ A.card * ∑ a ∈ A, (Q'.filter (fun q => q.1 = a)).card ^ 2 := by
    have hcs := nat_sq_sum_le_card_mul_sum_sq A (fun a => (Q'.filter (fun q => q.1 = a)).card)
    rwa [sum_first_deg_eq_card (fun q hq => (hQ'part q hq).1)] at hcs
  have hlt := hsparse S A B C D Q' ((le_max_left N 1).trans hScard) hS5
    hAS hBS hCS hDS hdAB hdAC hdAD hdBC hdBD hdCD
    hAlb hBlb hClb hDlb hQ'full hdegA hdegB hdegC hdegD
    hcapAB hcapBC hcapCD hcapDA hlbAB hlbBC hlbCD hlbDA henergy
  exact not_le_of_gt hlt hQ'dense

end OMA.R_Erdos101_erdos_101_R14_H2_R3
