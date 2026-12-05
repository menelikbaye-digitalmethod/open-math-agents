import OMAReductions.R_Erdos101_erdos_101_R21

-- Reduction Erdos101.erdos_101.R21.H2.R1 of step Erdos101.erdos_101.R21.H2
-- Credit: @TheBarLab

/-!
# Exact `K_{2,3}` Cubic-Factorial Identity, Threshold Elimination, Heavy Two-Center Extraction, and Projective Grid-Chart Reduction (`R21.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R21.H2` (vanishing density `o(|S|⁵)` of nondegenerate
`K_{2,3}` / 3-theta configurations of four-point lines in a five-free planar set `S ⊆ ℝ²`) by
proving unconditionally:

1. **Exact `K_{2,3}` common-neighbor cubic-factorial identity (`k23_card_eq_sum_common_neighbors`)**:
   For each ordered pair `(a, c') ∈ S.offDiag`, let `N(a, c') ⊆ S` denote the set of points `b ∈ S`
   forming a nondegenerate 2-path `(a, b, c')` of distinct four-point lines. Then
   `|K_{2,3}(S)| = ∑ p ∈ S.offDiag, |N(p.1, p.2)| * (|N(p.1, p.2)| - 1) * (|N(p.1, p.2)| - 2)`.
2. **Sharp falling-factorial global cap and unconditional `c ≥ 1` elimination
   (`k23_card_le_falling_five`)**:
   Since `N(a, c') ⊆ (S.erase a).erase c'`, every pair satisfies `|N(a, c')| ≤ |S| - 2`, giving
   `|K_{2,3}(S)| ≤ |S| * (|S| - 1) * (|S| - 2) * (|S| - 3) * (|S| - 4) < |S|⁵` for all `1 ≤ |S|`.
   This closes the entire regime `1 ≤ c` unconditionally.
3. **Quadratic line-density bridge (`k23_card_le_twelve_mul_lines_mul_cube`)**:
   Every `(a, c', b1, b2, b3) ∈ K_{2,3}(S)` determines the four-point line `L = line[ℝ, a, b1]`
   (`≤ 12` choices of `(a, b1)`) and `(c', b2, b3) ∈ S³`, giving
   `|K_{2,3}(S)| ≤ 12 * |L₄(S)| * |S|³`, so `c * |S|⁵ ≤ |K_{2,3}(S)|` forces
   `(c / 12) * |S|² ≤ |L₄(S)|`.
4. **Heavy two-center pair extraction (`exists_heavy_two_centers_of_k23`)**:
   Averaging `k23_card_eq_sum_common_neighbors` over `S.offDiag` forces distinct centers
   `u, v ∈ S` whose common 4-line neighbor set `T = N(u, v)` satisfies both
   `c * |S|³ ≤ |T|³` and `c * |S| ≤ |T|`.

This splits `OMA.R_Erdos101_erdos_101_R21.H2` cleanly into:
- `H1`: Projective-to-affine two-center chart theorem sending `(u, v)` to the horizontal and
  vertical directions at infinity, mapping `S \ line[u, v]` to an affine set `P ⊆ ℝ × ℝ` with
  vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column grid core `T' ⊆ P`
  (`|T| ≤ |T'| + 4`), and at least `|L₄(S)| - 4 * |S|` four-point non-vertical affine lines `L`;
- `H2`: Impossibility of `η * |P|²` four-point non-vertical affine lines on a large five-free
  affine set `P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid
  core `T' ⊆ P`.
-/

namespace OMA.R_Erdos101_erdos_101_R21_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem: sending distinct centers `u, v ∈ S` to infinity
along the horizontal and vertical directions maps `S \ line[u, v]` to an affine configuration
`(P, T', L)` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column core
`T' ⊆ P`, and `|L₄(S)| ≤ |L| + 4 * |S|`. -/
def H1 : Prop :=
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3)

/-- Core: subquadratic sparsity of four-point non-vertical affine lines on five-free planar sets
with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P T' L : Finset (ℝ × ℝ),
      N ≤ P.card →
      T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (L.card : ℝ) < η * (P.card : ℝ) ^ 2

lemma four_lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

lemma line_card_eq_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hset : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, hset]
  exact hL.2

lemma card_distinct_triples {α : Type*} [DecidableEq α] (T : Finset α) :
    ((T ×ˢ T ×ˢ T).filter (fun t : α × α × α =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)).card =
      T.card * (T.card - 1) * (T.card - 2) := by
  let D : Finset (α × α × α) :=
    (T ×ˢ T ×ˢ T).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
  have hsum : D.card = ∑ b1 ∈ T, (D.filter (fun t => t.1 = b1)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun t ht => ?_)
    exact (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
  have hfib : ∀ b1 ∈ T, (D.filter (fun t => t.1 = b1)).card = (T.card - 1) * (T.card - 2) := by
    intro b1 hb1
    let E : Finset (α × α) := (T.erase b1).offDiag
    have hbij : (D.filter (fun t => t.1 = b1)).card = E.card := by
      refine Finset.card_bij (fun t _ => t.2) ?_ ?_ ?_
      · intro t ht
        obtain ⟨htD, ht1⟩ := Finset.mem_filter.mp ht
        obtain ⟨htP, h12, h13, h23⟩ := Finset.mem_filter.mp htD
        obtain ⟨_, ht23⟩ := Finset.mem_product.mp htP
        obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp ht23
        rw [ht1] at h12 h13
        exact Finset.mem_offDiag.mpr ⟨Finset.mem_erase.mpr ⟨h12.symm, hb2⟩,
          Finset.mem_erase.mpr ⟨h13.symm, hb3⟩, h23⟩
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : t₁.1 = b1 := (Finset.mem_filter.mp ht₁).2
        have h2 : t₂.1 = b1 := (Finset.mem_filter.mp ht₂).2
        exact Prod.ext (h1.trans h2.symm) heq
      · intro p hp
        obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
        obtain ⟨h1ne, hp1T⟩ := Finset.mem_erase.mp hp1
        obtain ⟨h2ne, hp2T⟩ := Finset.mem_erase.mp hp2
        refine ⟨(b1, p), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hb1, Finset.mem_product.mpr ⟨hp1T, hp2T⟩⟩,
            h1ne.symm, h2ne.symm, hne⟩, rfl⟩, rfl⟩
    rw [hbij]
    have hEcard : E.card = (T.erase b1).card * (T.erase b1).card - (T.erase b1).card :=
      Finset.offDiag_card (T.erase b1)
    have her : (T.erase b1).card = T.card - 1 := Finset.card_erase_of_mem hb1
    rw [hEcard, her]
    have hmul : ∀ k : ℕ, k * k - k = k * (k - 1) := by
      intro k
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
        omega
    rw [hmul (T.card - 1)]
    congr 1
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_assoc]

/-- Exact `K_{2,3}` common-neighbor cubic-factorial identity:
`|K_{2,3}(S)| = ∑_{(a, c') ∈ S.offDiag} |N(a, c')| * (|N(a, c')| - 1) * (|N(a, c')| - 2)`. -/
theorem k23_card_eq_sum_common_neighbors (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card =
    ∑ p ∈ S.offDiag,
      (S.filter (fun b =>
        p.1 ≠ b ∧ b ≠ p.2 ∧
        line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card *
      ((S.filter (fun b =>
        p.1 ≠ b ∧ b ≠ p.2 ∧
        line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card - 1) *
      ((S.filter (fun b =>
        p.1 ≠ b ∧ b ≠ p.2 ∧
        line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card - 2) := by
  let K : Finset (ℝ² × ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])
  let Nset : ℝ² × ℝ² → Finset ℝ² := fun p =>
    S.filter (fun b =>
      p.1 ≠ b ∧ b ≠ p.2 ∧
      line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])
  have hsum : K.card = ∑ p ∈ S.offDiag, (K.filter (fun q => (q.1, q.2.1) = p)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun q hq => ?_)
    rcases q with ⟨a, c', b1, b2, b3⟩
    obtain ⟨hmem, hcond⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hc'⟩ := Finset.mem_product.mp hmem
    exact Finset.mem_offDiag.mpr ⟨ha, (Finset.mem_product.mp hc').1, hcond.1⟩
  rw [hsum]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rcases p with ⟨a, c'⟩
  obtain ⟨haS, hcS, hac⟩ := Finset.mem_offDiag.mp hp
  rw [← card_distinct_triples (Nset (a, c'))]
  refine Finset.card_bij (fun q _ => q.2.2) ?_ ?_ ?_
  · intro q hq
    rcases q with ⟨a0, c0, b1, b2, b3⟩
    obtain ⟨hqK, hpair⟩ := Finset.mem_filter.mp hq
    have haeq : a0 = a := congrArg Prod.fst hpair
    have hceq : c0 = c' := congrArg Prod.snd hpair
    rw [haeq, hceq] at hqK
    obtain ⟨hmem, _, h12, h13, h23, ha1, h1c, ha2, h2c, ha3, h3c,
      hl1a, hl1c, hne1, hl2a, hl2c, hne2, hl3a, hl3c, hne3⟩ := Finset.mem_filter.mp hqK
    obtain ⟨_, hmem2⟩ := Finset.mem_product.mp hmem
    obtain ⟨_, hmem3⟩ := Finset.mem_product.mp hmem2
    obtain ⟨hb1, hmem4⟩ := Finset.mem_product.mp hmem3
    obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hmem4
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩,
      h12, h13, h23⟩
    · exact Finset.mem_filter.mpr ⟨hb1, ha1, h1c, hl1a, hl1c, hne1⟩
    · exact Finset.mem_filter.mpr ⟨hb2, ha2, h2c, hl2a, hl2c, hne2⟩
    · exact Finset.mem_filter.mpr ⟨hb3, ha3, h3c, hl3a, hl3c, hne3⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 : (q₁.1, q₁.2.1) = (a, c') := (Finset.mem_filter.mp hq₁).2
    have h2 : (q₂.1, q₂.2.1) = (a, c') := (Finset.mem_filter.mp hq₂).2
    have hf : q₁.1 = q₂.1 := (congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm
    have hs : q₁.2.1 = q₂.2.1 := (congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm
    exact Prod.ext hf (Prod.ext hs heq)
  · intro t ht
    rcases t with ⟨b1, b2, b3⟩
    obtain ⟨hmem, h12, h13, h23⟩ := Finset.mem_filter.mp ht
    obtain ⟨hb1, hb23⟩ := Finset.mem_product.mp hmem
    obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp hb23
    obtain ⟨hb1S, ha1, h1c, hl1a, hl1c, hne1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨hb2S, ha2, h2c, hl2a, hl2c, hne2⟩ := Finset.mem_filter.mp hb2
    obtain ⟨hb3S, ha3, h3c, hl3a, hl3c, hne3⟩ := Finset.mem_filter.mp hb3
    refine ⟨(a, c', b1, b2, b3), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨haS, Finset.mem_product.mpr ⟨hcS,
        Finset.mem_product.mpr ⟨hb1S, Finset.mem_product.mpr ⟨hb2S, hb3S⟩⟩⟩⟩,
        hac, h12, h13, h23, ha1, h1c, ha2, h2c, ha3, h3c,
        hl1a, hl1c, hne1, hl2a, hl2c, hne2, hl3a, hl3c, hne3⟩, rfl⟩, rfl⟩

/-- Sharp global falling-factorial cap: `|K_{2,3}(S)| ≤ |S|(|S|-1)(|S|-2)(|S|-3)(|S|-4) < |S|⁵`
for every nonempty `S`, unconditionally closing the entire regime `1 ≤ c`. -/
theorem k23_card_le_falling_five (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card ≤
    S.card * (S.card - 1) * (S.card - 2) * (S.card - 3) * (S.card - 4) := by
  rw [k23_card_eq_sum_common_neighbors S]
  have hterm : ∀ p ∈ S.offDiag,
      (S.filter (fun b =>
        p.1 ≠ b ∧ b ≠ p.2 ∧
        line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card ≤ S.card - 2 := by
    intro p hp
    obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
    have hsub : S.filter (fun b =>
        p.1 ≠ b ∧ b ≠ p.2 ∧
        line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, p.1, b] ≠ line[ℝ, b, p.2]) ⊆ (S.erase p.1).erase p.2 := by
      intro b hb
      obtain ⟨hbS, h1b, hb2, _⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_erase.mpr ⟨hb2, Finset.mem_erase.mpr ⟨h1b.symm, hbS⟩⟩
    have hcard_er : ((S.erase p.1).erase p.2).card = S.card - 2 := by
      have hp2' : p.2 ∈ S.erase p.1 := Finset.mem_erase.mpr ⟨hne.symm, hp2⟩
      rw [Finset.card_erase_of_mem hp2', Finset.card_erase_of_mem hp1]
      omega
    exact (Finset.card_le_card hsub).trans hcard_er.le
  calc
    ∑ p ∈ S.offDiag,
        (S.filter (fun b =>
          p.1 ≠ b ∧ b ≠ p.2 ∧
          line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card *
        ((S.filter (fun b =>
          p.1 ≠ b ∧ b ≠ p.2 ∧
          line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card - 1) *
        ((S.filter (fun b =>
          p.1 ≠ b ∧ b ≠ p.2 ∧
          line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card - 2)
      ≤ ∑ _p ∈ S.offDiag, (S.card - 2) * (S.card - 3) * (S.card - 4) := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hle := hterm p hp
        have h1 : (S.filter (fun b =>
            p.1 ≠ b ∧ b ≠ p.2 ∧
            line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card - 1 ≤ S.card - 3 := by omega
        have h2 : (S.filter (fun b =>
            p.1 ≠ b ∧ b ≠ p.2 ∧
            line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])).card - 2 ≤ S.card - 4 := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul hle h1) h2
    _ = S.offDiag.card * ((S.card - 2) * (S.card - 3) * (S.card - 4)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = S.card * (S.card - 1) * (S.card - 2) * (S.card - 3) * (S.card - 4) := by
        rw [Finset.offDiag_card]
        have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
          cases h : S.card with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
            omega
        rw [hmul]
        ring

/-- Quadratic line-density bridge: `|K_{2,3}(S)| ≤ 12 * |L₄(S)| * |S|³`. -/
theorem k23_card_le_twelve_mul_lines_mul_cube (S : Finset ℝ²) :
    ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card ≤
    12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard * S.card ^ 3 := by
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
  have hL4_card : L4.card = (linesWithPointsFor 4 (S : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ (four_lines_finite S)).symm
  let K : Finset (ℝ² × ℝ² × ℝ² × ℝ² × ℝ²) :=
    (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])
  have hsum : K.card = ∑ L ∈ L4, (K.filter (fun q => line[ℝ, q.1, q.2.2.1] = L)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun q hq => ?_)
    rcases q with ⟨a, c', b1, b2, b3⟩
    have hL : line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := Finset.mem_filter.mp hq
      exact hL
    exact (four_lines_finite S).mem_toFinset.mpr hL
  have hfib : ∀ L ∈ L4,
      (K.filter (fun q => line[ℝ, q.1, q.2.2.1] = L)).card ≤ 12 * S.card ^ 3 := by
    intro L hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (four_lines_finite S).mem_toFinset.mp hL
    let F : Finset (ℝ² × ℝ²) := (S.filter (fun p => p ∈ L)).offDiag
    have hFcard : F.card = 12 := by
      rw [Finset.offDiag_card, line_card_eq_four hL4]
    have hmaps : Set.MapsTo (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        ((q.1, q.2.2.1), (q.2.1, q.2.2.2.1, q.2.2.2.2)))
        ((K.filter (fun q => line[ℝ, q.1, q.2.2.1] = L) : Finset _) : Set _)
        ((F ×ˢ (S ×ˢ S ×ˢ S) : Finset _) : Set _) := by
      intro q hq
      rcases q with ⟨a, c', b1, b2, b3⟩
      obtain ⟨hqK, hLeq⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hmem, _, _, _, _, hab1, _⟩ := Finset.mem_filter.mp hqK
      obtain ⟨ha, h2⟩ := Finset.mem_product.mp hmem
      obtain ⟨hc', h3⟩ := Finset.mem_product.mp h2
      obtain ⟨hb1, h4⟩ := Finset.mem_product.mp h3
      obtain ⟨hb2, hb3⟩ := Finset.mem_product.mp h4
      have haL : a ∈ L := hLeq ▸ left_mem_affineSpan_pair ℝ a b1
      have hb1L : b1 ∈ L := hLeq ▸ right_mem_affineSpan_pair ℝ a b1
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨ha, haL⟩,
          Finset.mem_filter.mpr ⟨hb1, hb1L⟩, hab1⟩,
          Finset.mem_product.mpr ⟨hc', Finset.mem_product.mpr ⟨hb2, hb3⟩⟩⟩)
    have hinj : Set.InjOn (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        ((q.1, q.2.2.1), (q.2.1, q.2.2.2.1, q.2.2.2.2)))
        ((K.filter (fun q => line[ℝ, q.1, q.2.2.1] = L) : Finset _) : Set _) := by
      rintro ⟨a1, c1, b11, b12, b13⟩ _ ⟨a2, c2, b21, b22, b23⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      rfl
    calc
      (K.filter (fun q => line[ℝ, q.1, q.2.2.1] = L)).card
        ≤ (F ×ˢ (S ×ˢ S ×ˢ S)).card := Finset.card_le_card_of_injOn _ hmaps hinj
      _ = F.card * (S.card * (S.card * S.card)) := by simp [Finset.card_product]
      _ = 12 * S.card ^ 3 := by rw [hFcard]; ring
  calc
    K.card = ∑ L ∈ L4, (K.filter (fun q => line[ℝ, q.1, q.2.2.1] = L)).card := hsum
    _ ≤ ∑ _L ∈ L4, (12 * S.card ^ 3) := Finset.sum_le_sum hfib
    _ = L4.card * (12 * S.card ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard * S.card ^ 3 := by rw [hL4_card]; ring

/-- Unconditional heavy two-center pair extraction: if `c * |S|⁵ ≤ |K_{2,3}(S)|` with `0 < c`,
then there exist distinct centers `u, v ∈ S` whose common 4-line neighbor set `T = N(u, v)`
satisfies `c * |S| ≤ |T|` (and in fact `c * |S|³ ≤ |T|³`). -/
theorem exists_heavy_two_centers_of_k23 {S : Finset ℝ²} {c : ℝ}
    (hc : 0 < c) (hS : 1 ≤ S.card)
    (hk23 : c * (S.card : ℝ) ^ 5 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, c', b1, b2, b3) := q
        a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
        line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
        line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
        line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ)) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧
      ∃ T : Finset ℝ², T ⊆ S ∧ c * (S.card : ℝ) ≤ (T.card : ℝ) ∧
        ∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
          line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, u, x] ≠ line[ℝ, v, x] := by
  let Nset : ℝ² × ℝ² → Finset ℝ² := fun p =>
    S.filter (fun b =>
      p.1 ≠ b ∧ b ≠ p.2 ∧
      line[ℝ, p.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, p.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, p.1, b] ≠ line[ℝ, b, p.2])
  have hsum_le : ∑ p ∈ S.offDiag, (Nset p).card * ((Nset p).card - 1) * ((Nset p).card - 2) ≤
      ∑ p ∈ S.offDiag, (Nset p).card ^ 3 := by
    refine Finset.sum_le_sum (fun p _ => ?_)
    have h1 : (Nset p).card - 1 ≤ (Nset p).card := Nat.sub_le _ _
    have h2 : (Nset p).card - 2 ≤ (Nset p).card := Nat.sub_le _ _
    calc
      (Nset p).card * ((Nset p).card - 1) * ((Nset p).card - 2)
        ≤ (Nset p).card * (Nset p).card * (Nset p).card :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      _ = (Nset p).card ^ 3 := by ring
  have hsum_ge : c * (S.card : ℝ) ^ 5 ≤ ∑ p ∈ S.offDiag, ((Nset p).card : ℝ) ^ 3 := by
    rw [k23_card_eq_sum_common_neighbors S] at hk23
    have hcast : ((∑ p ∈ S.offDiag, (Nset p).card * ((Nset p).card - 1) * ((Nset p).card - 2) : ℕ) : ℝ) ≤
        ((∑ p ∈ S.offDiag, (Nset p).card ^ 3 : ℕ) : ℝ) := by exact_mod_cast hsum_le
    have hcast2 : ((∑ p ∈ S.offDiag, (Nset p).card ^ 3 : ℕ) : ℝ) =
        ∑ p ∈ S.offDiag, ((Nset p).card : ℝ) ^ 3 := by
      push_cast
      rfl
    exact hk23.trans (hcast.trans hcast2.le)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  have hoff_ne : S.offDiag.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_ge
    have hpos5 : (0 : ℝ) < c * (S.card : ℝ) ^ 5 := by positivity
    linarith
  have hex_pair : ∃ p ∈ S.offDiag, c * (S.card : ℝ) ^ 3 ≤ ((Nset p).card : ℝ) ^ 3 := by
    by_contra hall
    have hlt_each : ∀ p ∈ S.offDiag, ((Nset p).card : ℝ) ^ 3 < c * (S.card : ℝ) ^ 3 := by
      intro p hp
      exact lt_of_not_ge (fun hge => hall ⟨p, hp, hge⟩)
    have hlt : ∑ p ∈ S.offDiag, ((Nset p).card : ℝ) ^ 3 <
        ∑ _p ∈ S.offDiag, (c * (S.card : ℝ) ^ 3) :=
      Finset.sum_lt_sum_of_nonempty hoff_ne hlt_each
    have hoff_le : (S.offDiag.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
      have hnat : S.offDiag.card ≤ S.card * S.card := by
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _
      have hreal : (S.offDiag.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hrhs : ∑ _p ∈ S.offDiag, (c * (S.card : ℝ) ^ 3) ≤ c * (S.card : ℝ) ^ 5 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hnonneg : (0 : ℝ) ≤ c * (S.card : ℝ) ^ 3 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hoff_le hnonneg
      linarith
    linarith
  obtain ⟨⟨u, v⟩, huv, hcube⟩ := hex_pair
  obtain ⟨huS, hvS, huv_ne⟩ := Finset.mem_offDiag.mp huv
  have hTsub : Nset (u, v) ⊆ S := Finset.filter_subset _ S
  have hTleS : ((Nset (u, v)).card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast Finset.card_le_card hTsub
  have hTnn : (0 : ℝ) ≤ ((Nset (u, v)).card : ℝ) := Nat.cast_nonneg _
  have hlin : c * (S.card : ℝ) ≤ ((Nset (u, v)).card : ℝ) := by
    have hcube_le : ((Nset (u, v)).card : ℝ) ^ 3 ≤ ((Nset (u, v)).card : ℝ) * (S.card : ℝ) ^ 2 := by
      have hsq : ((Nset (u, v)).card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hS2pos : (0 : ℝ) < (S.card : ℝ) ^ 2 := sq_pos_of_pos hSpos
    have hmul_le : c * (S.card : ℝ) * (S.card : ℝ) ^ 2 ≤
        ((Nset (u, v)).card : ℝ) * (S.card : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hmul_le hS2pos
  refine ⟨u, huS, v, hvS, huv_ne, Nset (u, v), hTsub, hlin, ?_⟩
  intro x hx
  obtain ⟨_, hux, hxv, hlux, hlxv, hne⟩ := Finset.mem_filter.mp hx
  have hcomm : line[ℝ, x, v] = line[ℝ, v, x] := by
    simp only [Set.pair_comm]
  rw [hcomm] at hlxv hne
  exact ⟨hux.symm, hxv, hlux, hlxv, hne⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R21.H2 := by
  intro hchart hcore c hc
  by_cases hc1 : 1 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    have hcap := k23_card_le_falling_five S
    have hlt_nat : S.card * (S.card - 1) * (S.card - 2) * (S.card - 3) * (S.card - 4) <
        S.card ^ 5 := by
      have h1 : S.card - 1 < S.card := by omega
      have h2 : S.card - 2 ≤ S.card := Nat.sub_le _ _
      have h3 : S.card - 3 ≤ S.card := Nat.sub_le _ _
      have h4 : S.card - 4 ≤ S.card := Nat.sub_le _ _
      have ha : S.card * (S.card - 1) < S.card * S.card :=
        Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have hb : S.card * (S.card - 1) * (S.card - 2) < S.card * S.card * S.card := by
        calc
          S.card * (S.card - 1) * (S.card - 2) ≤ S.card * (S.card - 1) * S.card :=
            Nat.mul_le_mul_left _ h2
          _ < S.card * S.card * S.card := Nat.mul_lt_mul_of_pos_right ha (by omega)
      have hd : S.card * (S.card - 1) * (S.card - 2) * (S.card - 3) <
          S.card * S.card * S.card * S.card := by
        calc
          S.card * (S.card - 1) * (S.card - 2) * (S.card - 3)
            ≤ S.card * (S.card - 1) * (S.card - 2) * S.card := Nat.mul_le_mul_left _ h3
          _ < S.card * S.card * S.card * S.card := Nat.mul_lt_mul_of_pos_right hb (by omega)
      calc
        S.card * (S.card - 1) * (S.card - 2) * (S.card - 3) * (S.card - 4)
          ≤ S.card * (S.card - 1) * (S.card - 2) * (S.card - 3) * S.card :=
            Nat.mul_le_mul_left _ h4
        _ < S.card * S.card * S.card * S.card * S.card := Nat.mul_lt_mul_of_pos_right hd (by omega)
        _ = S.card ^ 5 := by ring
    have hlt_real : (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, c', b1, b2, b3) := q
        a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
        line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
        line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
        line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) < (S.card : ℝ) ^ 5 := by
      exact_mod_cast lt_of_le_of_lt hcap hlt_nat
    have h5nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 5 := by positivity
    nlinarith
  · let η : ℝ := c / 24
    have hη : 0 < η := by positivity
    obtain ⟨N0, hN0⟩ := hcore η hη
    let N : ℕ := max (N0 + 4) (⌈96 / c⌉₊ + 10)
    refine ⟨N, fun S hSN hnc => ?_⟩
    by_contra hnotlt
    have hk23 : c * (S.card : ℝ) ^ 5 ≤
        (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
          let (a, c', b1, b2, b3) := q
          a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
          a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
          line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
          line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
          line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) := not_lt.mp hnotlt
    have hS10 : 10 ≤ S.card := by
      have : ⌈96 / c⌉₊ + 10 ≤ S.card := (le_max_right _ _).trans hSN
      omega
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
    have h96_le : (96 : ℝ) ≤ c * (S.card : ℝ) := by
      have hceil : 96 / c ≤ (⌈96 / c⌉₊ : ℝ) := Nat.le_ceil (96 / c)
      have hSle : (⌈96 / c⌉₊ : ℝ) ≤ (S.card : ℝ) := by
        have hnat : ⌈96 / c⌉₊ ≤ S.card := by
          have : ⌈96 / c⌉₊ + 10 ≤ S.card := (le_max_right _ _).trans hSN
          omega
        exact_mod_cast hnat
      have h1 : 96 / c ≤ (S.card : ℝ) := hceil.trans hSle
      have h2 := (div_le_iff₀ hc).mp h1
      linarith
    have hlines_dense : (c / 12) * (S.card : ℝ) ^ 2 ≤
        ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
      have hbridge : (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
          let (a, c', b1, b2, b3) := q
          a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
          a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
          line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
          line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
          line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) ≤
          12 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) * (S.card : ℝ) ^ 3 := by
        exact_mod_cast k23_card_le_twelve_mul_lines_mul_cube S
      have hle5 : c * (S.card : ℝ) ^ 5 ≤
          12 * ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) * (S.card : ℝ) ^ 3 :=
        hk23.trans hbridge
      have hS3pos : (0 : ℝ) < (S.card : ℝ) ^ 3 := pow_pos hSpos 3
      have hmul : ((c / 12) * (S.card : ℝ) ^ 2) * (12 * (S.card : ℝ) ^ 3) ≤
          ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) * (12 * (S.card : ℝ) ^ 3) := by
        linarith
      exact le_of_mul_le_mul_right hmul (by positivity)
    obtain ⟨u, huS, v, hvS, huv, T, hTS, hTcard, hTprop⟩ :=
      exists_heavy_two_centers_of_k23 hc (by omega) hk23
    obtain ⟨P, T', L, hPleS, hSleP, hT'sub, hTleT', hLbound, hv3, hh3, haff4, hL4, hT'grid⟩ :=
      hchart S T u v hnc huS hvS huv hTS hTprop
    have hPN0 : N0 ≤ P.card := by
      have : N0 + 4 ≤ S.card := (le_max_left _ _).trans hSN
      omega
    have hPleS_R : (P.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hPleS
    have hTleT'_R : (T.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hTleT'
    have hT'_dense : η * (P.card : ℝ) ≤ (T'.card : ℝ) := by
      dsimp [η]
      nlinarith
    have hLbound_R : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
        (L.card : ℝ) + 4 * (S.card : ℝ) := by exact_mod_cast hLbound
    have hL_dense : η * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
      have h4S : 4 * (S.card : ℝ) ≤ (c / 24) * (S.card : ℝ) ^ 2 := by nlinarith
      have hP2leS2 : (P.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith
      dsimp [η]
      nlinarith
    have hL_lt := hN0 P T' L hPN0 hT'sub hT'_dense hv3 hh3 haff4 hL4 hT'grid
    linarith

end OMA.R_Erdos101_erdos_101_R21_H2_R1
