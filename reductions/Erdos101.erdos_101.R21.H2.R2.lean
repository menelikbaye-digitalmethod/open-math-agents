import OMAReductions.R_Erdos101_erdos_101_R21

/-!
# Reduction of `Erdos101.erdos_101.R21.H2`: four-point block hypergraph bridge, 16-packing,
Cauchy-Schwarz hinge energy, rainbow 4-web regularization, and real cubic curve exclusion (`R21.H2.R2`)

Target `OMA.R_Erdos101_erdos_101_R21.H2` asks to prove that in any sufficiently large five-free
planar set `S ⊆ ℝ²`, the number of nondegenerate `K_{2,3}` (3-theta) tuples of four-point lines
is `< c * |S|^5`.

Orthogonal to projective two-center grid charts (`.R1`), we pass to the 4-uniform collinear-block
hypergraph `Q` of `S` and combine rainbow 4-web regularization with the real algebraic degree-3
Bézout barrier. We prove unconditionally:
1. `K_{2,3}`-to-four-block bridge and `c ≥ 1` cutoff (`k23_card_le_twelve_mul_Q_mul_cube`,
   `twelve_mul_Q_le`): mapping each `K_{2,3}` tuple `(a, c', b1, b2, b3)` to the collinear 4-block
   `F = S.filter (· ∈ line[ℝ, a, b1]) ∈ Q` and fiber coordinates `((a, b1), (c', b2, b3))` gives
   `|K_{2,3}| ≤ 12 * |Q| * |S|^3`; combined with Steiner pair-packing `12 * |Q| ≤ |S| * (|S| - 1)`,
   this proves `|K_{2,3}| < |S|^5` unconditionally for `1 ≤ c` and lifts `c * |S|^5 ≤ |K_{2,3}|`
   to `(c / 12) * |S|^2 ≤ |Q|`.
2. Four-partite product packing and hinge energy (`four_web_card_le_prod`,
   `sixteen_mul_Q_le_sum_sq`, `four_web_hinge_energy`): on any rainbow 4-web `(U0, U1, U2, U3, Q')`
   with `W = U0 ∪ U1 ∪ U2 ∪ U3`, we prove `Q'.card ≤ Ui.card * Uj.card` for all 6 pairs,
   `16 * Q'.card ≤ W.card ^ 2`, linear part lower bounds `ρ * S.card ≤ Ui.card`, and
   Cauchy-Schwarz hinge energy `16 * Q'.card ^ 2 ≤ W.card * ∑ p ∈ W, deg_{Q'}(p) ^ 2`.
3. Real algebraic cubic curve exclusion (`vanish_on_affine_line`,
   `four_block_le_three_of_deg_le_three`): any nonzero bivariate polynomial `P ∈ ℝ[X, Y]` of total
   degree `≤ 3` vanishes on all 4 points of at most `3` blocks `F ∈ Q'`.

This splits `OMA.R_Erdos101_erdos_101_R21.H2` into:
- `H1`: 4-partite rainbow minimum-degree 4-web extraction on dense 4-uniform hypergraphs;
- `H2`: subquadratic sparsity of minimum-degree five-free rainbow 4-webs `(U0, U1, U2, U3, Q')`
  equipped with `16`-packing, hinge energy, linear part sizes, and degree-`≤ 3` cubic exclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R21_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/-- 4-partite rainbow minimum-degree 4-web extraction on dense 4-uniform hypergraphs: from any
`S, Q` with `η * |S|^2 ≤ |Q|`, extract four pairwise-disjoint subsets `U0, U1, U2, U3 ⊆ S` and
`Q' ⊆ Q` with `ρ * |S|^2 ≤ |Q'|` where every `F ∈ Q'` hits each `Ui` in `1` point and every
point of `U0 ∪ U1 ∪ U2 ∪ U3` lies in at least `ρ * |S|` blocks of `Q'`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (S : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      (∀ F ∈ Q, F ⊆ S ∧ F.card = 4) →
      η * (S.card : ℝ) ^ 2 ≤ Q.card →
      ∃ (U0 U1 U2 U3 : Finset ℝ²) (Q' : Finset (Finset ℝ²)),
        U0 ⊆ S ∧ U1 ⊆ S ∧ U2 ⊆ S ∧ U3 ⊆ S ∧ Q' ⊆ Q ∧
        Disjoint U0 U1 ∧ Disjoint U0 U2 ∧ Disjoint U0 U3 ∧
        Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
        ρ * (S.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ F ∈ Q', F ⊆ U0 ∪ U1 ∪ U2 ∪ U3 ∧
          (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1) ∧
        ∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3,
          ρ * (S.card : ℝ) ≤ (Q'.filter (fun F => p ∈ F)).card

/-- Core: subquadratic sparsity `(Q.card : ℝ) < ρ * W.card ^ 2` for minimum-degree five-free
rainbow 4-web four-point-line configurations `(U0, U1, U2, U3, Q)` on `W = U0 ∪ U1 ∪ U2 ∪ U3`,
equipped with 16-packing, Cauchy-Schwarz hinge energy, linear part sizes, and real cubic curve
exclusion (`deg P ≤ 3 → ≤ 3` blocks). -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ (U0 U1 U2 U3 : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      let W := U0 ∪ U1 ∪ U2 ∪ U3
      N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      16 * Q.card ≤ W.card ^ 2 →
      16 * Q.card ^ 2 ≤ W.card * ∑ p ∈ W, (Q.filter (fun F => p ∈ F)).card ^ 2 →
      ρ * (W.card : ℝ) ≤ U0.card → ρ * (W.card : ℝ) ≤ U1.card →
      ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card →
      (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
        (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1 ∧
        ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²), F = W.filter (fun q => q ∈ L)) →
      (∀ p ∈ W, ρ * (W.card : ℝ) ≤ (Q.filter (fun F => p ∈ F)).card) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (Q.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      (Q.card : ℝ) < ρ * (W.card : ℝ) ^ 2

lemma r2_ext {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

lemma sq_norm_pos_r2 {u v : ℝ²} (huv : u ≠ v) :
    0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  by_contra hle
  have h0 : v 0 = u 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 = u 1 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact huv (r2_ext h0.symm h1.symm)

lemma lineMap_coord (u v : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap u v t) i = u i + t * (v i - u i) := by
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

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

lemma four_block_unique_of_two_pts {S : Finset ℝ²} {F1 F2 : Finset ℝ²}
    {L1 L2 : AffineSubspace ℝ ℝ²}
    (hL1 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hL2 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hF1 : F1 = S.filter (fun q => q ∈ L1))
    (hF2 : F2 = S.filter (fun q => q ∈ L2))
    {a b : ℝ²} (hab : a ≠ b) (ha1 : a ∈ F1) (hb1 : b ∈ F1) (ha2 : a ∈ F2) (hb2 : b ∈ F2) :
    F1 = F2 := by
  have haL1 : a ∈ L1 := (Finset.mem_filter.mp (hF1 ▸ ha1)).2
  have hbL1 : b ∈ L1 := (Finset.mem_filter.mp (hF1 ▸ hb1)).2
  have haL2 : a ∈ L2 := (Finset.mem_filter.mp (hF2 ▸ ha2)).2
  have hbL2 : b ∈ L2 := (Finset.mem_filter.mp (hF2 ▸ hb2)).2
  have hLeq : L1 = L2 :=
    (line_through hL1 haL1 hbL1 hab).symm.trans (line_through hL2 haL2 hbL2 hab)
  rw [hF1, hF2, hLeq]

/-- Global Steiner pair-packing bound for four-point blocks: `12 * Q.card ≤ S.card * (S.card - 1)`. -/
theorem twelve_mul_Q_le {S : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQ : ∀ F ∈ Q, F ⊆ S ∧ F.card = 4 ∧
      ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), F = S.filter (fun q => q ∈ L)) :
    12 * Q.card ≤ S.card * (S.card - 1) := by
  let pairsOf (F : Finset ℝ²) : Finset (ℝ² × ℝ²) := F.offDiag
  have hdisj : Set.PairwiseDisjoint (Q : Set (Finset ℝ²)) pairsOf := by
    intro F1 hF1 F2 hF2 hne
    obtain ⟨_, _, L1, hL1, hF1eq⟩ := hQ F1 hF1
    obtain ⟨_, _, L2, hL2, hF2eq⟩ := hQ F2 hF2
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨ha1, hb1, hab⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨ha2, hb2, _⟩ := Finset.mem_offDiag.mp h2
    exact hne (four_block_unique_of_two_pts hL1 hL2 hF1eq hF2eq hab ha1 hb1 ha2 hb2)
  have hcard12 : ∀ F ∈ Q, (pairsOf F).card = 12 := by
    intro F hF
    dsimp only [pairsOf]
    rw [Finset.offDiag_card, (hQ F hF).2.1]
  have hsub : Q.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨F, hFQ, hmem⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hmem
    exact Finset.mem_offDiag.mpr ⟨(hQ F hFQ).1 ha, (hQ F hFQ).1 hb, hab⟩
  calc 12 * Q.card = ∑ F ∈ Q, (pairsOf F).card := by
        rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Q.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one S.card S.card).symm

/-- `K_{2,3}`-to-four-block bridge: every nondegenerate `K_{2,3}` tuple `(a, c', b1, b2, b3)`
determines its 4-block `S.filter (· ∈ line[ℝ, a, b1]) ∈ Q`, ordered pair `(a, b1) ∈ F.offDiag`
(`12` choices), and `(c', b2, b3) ∈ S^3`, yielding `K23.card ≤ 12 * Q.card * S.card ^ 3`. -/
theorem k23_card_le_twelve_mul_Q_mul_cube (S : Finset ℝ²) :
    let L4 := (four_lines_finite S).toFinset
    let Q := L4.image (fun L => S.filter (fun q => q ∈ L))
    let K23 := (S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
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
    K23.card ≤ 12 * Q.card * S.card ^ 3 := by
  intro L4 Q K23
  let blk : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² :=
    fun q => S.filter (fun p => p ∈ line[ℝ, q.1, q.2.2.1])
  have hmaps : ∀ q ∈ K23, blk q ∈ Q := by
    intro q hq
    have hL : line[ℝ, q.1, q.2.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (Finset.mem_filter.mp hq).2.2.2.2.2.2.2.2.2.2.2.1
    exact Finset.mem_image_of_mem _ ((four_lines_finite S).mem_toFinset.mpr hL)
  have hfib : ∀ F ∈ Q, (K23.filter (fun q => blk q = F)).card ≤ 12 * S.card ^ 3 := by
    intro F hF
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (four_lines_finite S).mem_toFinset.mp hL
    let Fset := S.filter (fun p => p ∈ L)
    let enc : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² → (ℝ² × ℝ²) × (ℝ² × ℝ² × ℝ²) :=
      fun q => ((q.1, q.2.2.1), (q.2.1, q.2.2.2.1, q.2.2.2.2))
    have henc_inj : Function.Injective enc := by
      intro q1 q2 heq
      dsimp only [enc] at heq
      obtain ⟨e1, e2⟩ := Prod.mk.inj heq
      obtain ⟨ha, hb1⟩ := Prod.mk.inj e1
      obtain ⟨hc', e3⟩ := Prod.mk.inj e2
      obtain ⟨hb2, hb3⟩ := Prod.mk.inj e3
      exact Prod.ext ha (Prod.ext hc' (Prod.ext hb1 (Prod.ext hb2 hb3)))
    have hsub : (K23.filter (fun q => blk q = Fset)).image enc ⊆ Fset.offDiag ×ˢ (S ×ˢ S ×ˢ S) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqK, hqblk⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqprod, hcond⟩ := Finset.mem_filter.mp hqK
      obtain ⟨haS, hrest1⟩ := Finset.mem_product.mp hqprod
      obtain ⟨hcS, hrest2⟩ := Finset.mem_product.mp hrest1
      obtain ⟨hb1S, hrest3⟩ := Finset.mem_product.mp hrest2
      obtain ⟨hb2S, hb3S⟩ := Finset.mem_product.mp hrest3
      have hab1 : q.1 ≠ q.2.2.1 := hcond.2.2.2.2.1
      have haF : q.1 ∈ Fset := by
        rw [← hqblk]
        exact Finset.mem_filter.mpr ⟨haS, left_mem_affineSpan_pair ℝ q.1 q.2.2.1⟩
      have hb1F : q.2.2.1 ∈ Fset := by
        rw [← hqblk]
        exact Finset.mem_filter.mpr ⟨hb1S, right_mem_affineSpan_pair ℝ q.1 q.2.2.1⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_offDiag.mpr ⟨haF, hb1F, hab1⟩, ?_⟩
      exact Finset.mem_product.mpr ⟨hcS, Finset.mem_product.mpr ⟨hb2S, hb3S⟩⟩
    have hFoff : Fset.offDiag.card = 12 := by
      rw [Finset.offDiag_card, four_points hL4]
    calc (K23.filter (fun q => blk q = Fset)).card
        = ((K23.filter (fun q => blk q = Fset)).image enc).card :=
            (Finset.card_image_of_injective _ henc_inj).symm
      _ ≤ (Fset.offDiag ×ˢ (S ×ˢ S ×ˢ S)).card := Finset.card_le_card hsub
      _ = 12 * S.card ^ 3 := by
          rw [Finset.card_product, Finset.card_product, Finset.card_product, hFoff]; ring
  calc K23.card = ∑ F ∈ Q, (K23.filter (fun q => blk q = F)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _F ∈ Q, 12 * S.card ^ 3 := Finset.sum_le_sum hfib
    _ = 12 * Q.card * S.card ^ 3 := by rw [Finset.sum_const, smul_eq_mul]; ring

/-- Four-partite product bound: if `X, Y` are disjoint and every `F ∈ Q` meets both `X` and `Y`,
then `Q.card ≤ X.card * Y.card`. -/
theorem four_web_card_le_prod {W X Y : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hXY : Disjoint X Y)
    (hQL : ∀ F ∈ Q, ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²), F = W.filter (fun q => q ∈ L))
    (hFXY : ∀ F ∈ Q, (∃ x ∈ X, x ∈ F) ∧ (∃ y ∈ Y, y ∈ F)) :
    Q.card ≤ X.card * Y.card := by
  choose fx hfxX hfxF using fun F hF => (hFXY F hF).1
  choose fy hfyY hfyF using fun F hF => (hFXY F hF).2
  let φ : Finset ℝ² → ℝ² × ℝ² := fun F =>
    if h : F ∈ Q then (fx F h, fy F h) else (0, 0)
  have hmaps : ∀ F ∈ Q, φ F ∈ X ×ˢ Y := by
    intro F hF
    have hm : F ∈ Q := hF
    dsimp only [φ]; rw [dif_pos hm]
    exact Finset.mem_product.mpr ⟨hfxX F hm, hfyY F hm⟩
  have hinj : Set.InjOn φ (Q : Set (Finset ℝ²)) := by
    intro F1 hF1 F2 hF2 heq
    have h1 : F1 ∈ Q := hF1
    have h2 : F2 ∈ Q := hF2
    dsimp only [φ] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    obtain ⟨hx_eq, hy_eq⟩ := Prod.mk.inj heq
    obtain ⟨L1, hL1, hF1eq⟩ := hQL F1 h1
    obtain ⟨L2, hL2, hF2eq⟩ := hQL F2 h2
    have hne : fx F1 h1 ≠ fy F1 h1 := fun h =>
      Finset.disjoint_left.mp hXY (hfxX F1 h1) (h ▸ hfyY F1 h1)
    exact four_block_unique_of_two_pts hL1 hL2 hF1eq hF2eq hne
      (hfxF F1 h1) (hfyF F1 h1) (hx_eq ▸ hfxF F2 h2) (hy_eq ▸ hfyF F2 h2)
  have hle : Q.card ≤ (X ×ˢ Y).card := Finset.card_le_card_of_injOn φ hmaps hinj
  rwa [Finset.card_product] at hle

/-- Exact 4-partite 16-packing cutoff: if `q ≤ n_i * n_j` for all 6 pairs among four parts,
then `16 * q ≤ (n0 + n1 + n2 + n3) ^ 2`. -/
theorem sixteen_mul_Q_le_sum_sq {n0 n1 n2 n3 q : ℕ}
    (h01 : q ≤ n0 * n1) (h02 : q ≤ n0 * n2) (h03 : q ≤ n0 * n3)
    (h12 : q ≤ n1 * n2) (h13 : q ≤ n1 * n3) (h23 : q ≤ n2 * n3) :
    16 * q ≤ (n0 + n1 + n2 + n3) ^ 2 := by
  have hreal : (16 : ℝ) * (q : ℝ) ≤ ((n0 : ℝ) + n1 + n2 + n3) ^ 2 := by
    have r01 : (q : ℝ) ≤ (n0 : ℝ) * n1 := by exact_mod_cast h01
    have r02 : (q : ℝ) ≤ (n0 : ℝ) * n2 := by exact_mod_cast h02
    have r03 : (q : ℝ) ≤ (n0 : ℝ) * n3 := by exact_mod_cast h03
    have r12 : (q : ℝ) ≤ (n1 : ℝ) * n2 := by exact_mod_cast h12
    have r13 : (q : ℝ) ≤ (n1 : ℝ) * n3 := by exact_mod_cast h13
    have r23 : (q : ℝ) ≤ (n2 : ℝ) * n3 := by exact_mod_cast h23
    have hsq :
        3 * ((n0 : ℝ) + n1 + n2 + n3) ^ 2 -
        8 * ((n0 : ℝ) * n1 + n0 * n2 + n0 * n3 + n1 * n2 + n1 * n3 + n2 * n3) =
        ((n0 : ℝ) - n1) ^ 2 + ((n0 : ℝ) - n2) ^ 2 + ((n0 : ℝ) - n3) ^ 2 +
        ((n1 : ℝ) - n2) ^ 2 + ((n1 : ℝ) - n3) ^ 2 + ((n2 : ℝ) - n3) ^ 2 := by ring
    have hnn : (0 : ℝ) ≤
        ((n0 : ℝ) - n1) ^ 2 + ((n0 : ℝ) - n2) ^ 2 + ((n0 : ℝ) - n3) ^ 2 +
        ((n1 : ℝ) - n2) ^ 2 + ((n1 : ℝ) - n3) ^ 2 + ((n2 : ℝ) - n3) ^ 2 := by positivity
    linarith
  exact_mod_cast hreal

/-- Cauchy-Schwarz hinge energy for any 4-uniform block family `Q` on `W`. -/
theorem four_web_hinge_energy {W : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQ : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4) :
    16 * Q.card ^ 2 ≤ W.card * ∑ p ∈ W, (Q.filter (fun F => p ∈ F)).card ^ 2 := by
  let deg (p : ℝ²) : ℕ := (Q.filter (fun F => p ∈ F)).card
  have hdouble : ∑ p ∈ W, deg p = 4 * Q.card := by
    have hcomm : ∑ p ∈ W, deg p = ∑ F ∈ Q, (W.filter (fun p => p ∈ F)).card := by
      simp only [deg, Finset.card_filter]
      exact Finset.sum_comm
    have h4 : ∀ F ∈ Q, (W.filter (fun p => p ∈ F)).card = 4 := by
      intro F hF
      have heq : W.filter (fun p => p ∈ F) = F := by
        ext p
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp => (hQ F hF).1 hp
      rw [heq, (hQ F hF).2]
    rw [hcomm, Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcs_real :
      (∑ p ∈ W, (deg p : ℝ)) ^ 2 ≤ (W.card : ℝ) * ∑ p ∈ W, (deg p : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ p ∈ W, ∑ q ∈ W, ((deg p : ℝ) - (deg q : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        ∑ p ∈ W, ∑ q ∈ W, ((deg p : ℝ) - (deg q : ℝ)) ^ 2 =
        2 * (W.card : ℝ) * ∑ p ∈ W, (deg p : ℝ) ^ 2 - 2 * (∑ p ∈ W, (deg p : ℝ)) ^ 2 := by
      have h1 : ∀ p ∈ W,
          ∑ q ∈ W, ((deg p : ℝ) - (deg q : ℝ)) ^ 2 =
          (W.card : ℝ) * (deg p : ℝ) ^ 2 - 2 * (deg p : ℝ) * (∑ q ∈ W, (deg q : ℝ)) +
            ∑ q ∈ W, (deg q : ℝ) ^ 2 := by
        intro p _
        have hsq : ∀ q ∈ W,
            ((deg p : ℝ) - (deg q : ℝ)) ^ 2 =
            (deg p : ℝ) ^ 2 - 2 * (deg p : ℝ) * (deg q : ℝ) + (deg q : ℝ) ^ 2 := by
          intro q _; ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hmid :
          ∑ p ∈ W, 2 * (deg p : ℝ) * (∑ q ∈ W, (deg q : ℝ)) =
          2 * (∑ p ∈ W, (deg p : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [hmid]; ring
    linarith
  have hcs_nat : (∑ p ∈ W, deg p) ^ 2 ≤ W.card * ∑ p ∈ W, deg p ^ 2 := by exact_mod_cast hcs_real
  have hsq : 16 * Q.card ^ 2 = (4 * Q.card) ^ 2 := by ring
  rw [hsq, ← hdouble]
  exact hcs_nat

lemma eval_line_poly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp only [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (P.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ P.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma vanish_on_affine_line {F : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hF4 : F.card = 4) (hFL : ∀ p ∈ F, p ∈ L)
    {u v : ℝ²} (huv : u ≠ v) (hL_eq : line[ℝ, u, v] = L)
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0) :
    ∀ x : ℝ², (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      MvPolynomial.eval (fun i => x i) P = 0 := by
  let dir : ℝ² := v - u
  let d : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  have hd_pos : 0 < d := sq_norm_pos_r2 huv
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let tOf : ℝ² → ℝ := fun x => ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) / d
  have hparam : ∀ x : ℝ²,
      (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      x = u + tOf x • dir := by
    intro x hx
    apply r2_ext
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]; dsimp only [d]; linear_combination -(v 1 - u 1) * hx
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]; dsimp only [d]; linear_combination (v 0 - u 0) * hx
  have hon_F : ∀ p ∈ F, (-(v 1 - u 1)) * (p 0 - u 0) + (v 0 - u 0) * (p 1 - u 1) = 0 := by
    intro p hp
    have hp_line : p ∈ line[ℝ, u, v] := hL_eq.symm ▸ hFL p hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
    rw [lineMap_coord u v t 0, lineMap_coord u v t 1]
    ring
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hfinj : Set.InjOn tOf (F : Set ℝ²) := by
      intro p1 hp1 p2 hp2 heq
      have e1 := hparam p1 (hon_F p1 hp1)
      have e2 := hparam p2 (hon_F p2 hp2)
      rw [e1, e2, heq]
    let R : Finset ℝ := F.image tOf
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hF4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam p (hon_F p hpF)]
      exact hvan p hpF
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le P u dir).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly P u dir (tOf x)]
  exact hev

/-- Real algebraic cubic curve exclusion: any nonzero polynomial `P ∈ ℝ[X, Y]` of total degree
`≤ 3` vanishes at all 4 points of at most `3` collinear four-point blocks `F ∈ Q`. -/
theorem four_block_le_three_of_deg_le_three {W : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQ : ∀ F ∈ Q, F.card = 4 ∧
      ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²), F = W.filter (fun q => q ∈ L))
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 3) :
    (Q.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 := by
  let QF := Q.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by
      ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ F ∈ QF, ∃ uv : ℝ² × ℝ², uv.1 ∈ F ∧ uv.2 ∈ F ∧ uv.1 ≠ uv.2 := by
    intro F hF
    have h1lt : 1 < F.card := by rw [(hQ F (Finset.mem_filter.mp hF).1).1]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨(u, v), hu, hv, huv⟩
  choose uv huv1 huv2 huv_ne using hpairs
  let uOf : Finset ℝ² → ℝ² := fun F => if h : F ∈ QF then (uv F h).1 else 0
  let vOf : Finset ℝ² → ℝ² := fun F => if h : F ∈ QF then (uv F h).2 else EuclideanSpace.single 0 1
  let n0 : Finset ℝ² → ℝ := fun F => -((vOf F) 1 - (uOf F) 1)
  let n1 : Finset ℝ² → ℝ := fun F => (vOf F) 0 - (uOf F) 0
  let c0 : Finset ℝ² → ℝ := fun F => n0 F * (uOf F) 0 + n1 F * (uOf F) 1
  let r : Finset ℝ² → ℝ := fun F => c0 F - (n0 F * p0 0 + n1 F * p0 1)
  have huv_mem : ∀ F (hF : F ∈ QF), uOf F ∈ F ∧ vOf F ∈ F ∧ uOf F ≠ vOf F := by
    intro F hF
    dsimp only [uOf, vOf]; rw [dif_pos hF, dif_pos hF]
    exact ⟨huv1 F hF, huv2 F hF, huv_ne F hF⟩
  have hline_van : ∀ F ∈ QF, ∀ x : ℝ², n0 F * x 0 + n1 F * x 1 = c0 F →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro F hF x hx
    obtain ⟨hFQ, hFvan⟩ := Finset.mem_filter.mp hF
    obtain ⟨hF4, L, hL4, hFeq⟩ := hQ F hFQ
    obtain ⟨hu, hv, huv⟩ := huv_mem F hF
    have hFL : ∀ p ∈ F, p ∈ L := by
      intro p hp
      have hp' : p ∈ W.filter (fun q => q ∈ L) := by rw [← hFeq]; exact hp
      exact (Finset.mem_filter.mp hp').2
    have hLeq : line[ℝ, uOf F, vOf F] = L := line_through hL4 (hFL _ hu) (hFL _ hv) huv
    have hdet : (-((vOf F) 1 - (uOf F) 1)) * (x 0 - (uOf F) 0) +
        ((vOf F) 0 - (uOf F) 0) * (x 1 - (uOf F) 1) = 0 := by
      dsimp only [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line hF4 hFL huv hLeq hd hFvan x hdet
  have hr_nz : ∀ F ∈ QF, r F ≠ 0 := by
    intro F hF hr0
    have hon : n0 F * p0 0 + n1 F * p0 1 = c0 F := by dsimp only [r] at hr0; linarith
    exact hp0P (hline_van F hF p0 hon)
  have hnorm_pos : ∀ F ∈ QF, 0 < (n0 F) ^ 2 + (n1 F) ^ 2 := by
    intro F hF
    obtain ⟨_, _, huv⟩ := huv_mem F hF
    have hd_pos := sq_norm_pos_r2 huv
    dsimp only [n0, n1]; linarith
  let bad1 : Finset ℝ := QF.image (fun F => -n0 F / n1 F)
  let bad2 : Finset ℝ := (QF ×ˢ QF).image (fun FF =>
    (r FF.2 * n0 FF.1 - r FF.1 * n0 FF.2) / (r FF.1 * n1 FF.2 - r FF.2 * n1 FF.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ F ∈ QF, n0 F + s * n1 F ≠ 0 := by
    intro F hF h0
    by_cases hn1_0 : n1 F = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos F hF
      rw [h0, hn1_0] at hpos; norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨F, hF, ?_⟩
      field_simp [hn1_0]; linarith
  let dir : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ)
  have hdir0 : dir 0 = 1 := by simp [dir]
  have hdir1 : dir 1 = s := by simp [dir]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev
    exact hp0P hev
  let tval : Finset ℝ² → ℝ := fun F => r F / (n0 F + s * n1 F)
  have ht_inj : Set.InjOn tval (QF : Set (Finset ℝ²)) := by
    intro F1 hF1 F2 hF2 hxy
    have hF1m : F1 ∈ QF := hF1
    have hF2m : F2 ∈ QF := hF2
    have hd1 := hden_nz F1 hF1m
    have hd2 := hden_nz F2 hF2m
    have hcross : r F1 * (n0 F2 + s * n1 F2) = r F2 * (n0 F1 + s * n1 F1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r F1 * n1 F2 - r F2 * n1 F1 = 0
    · have hnum : r F2 * n0 F1 - r F1 * n0 F2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r F1 ≠ 0 := hr_nz F1 hF1m
      obtain ⟨hF1Q, _⟩ := Finset.mem_filter.mp hF1m
      obtain ⟨hF2Q, _⟩ := Finset.mem_filter.mp hF2m
      obtain ⟨_, L1, hL1, hF1eq⟩ := hQ F1 hF1Q
      obtain ⟨_, L2, hL2, hF2eq⟩ := hQ F2 hF2Q
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem F1 hF1m
      obtain ⟨hu2, hv2, huv2_ne⟩ := huv_mem F2 hF2m
      have hon_L2 : ∀ q : ℝ², n0 F1 * q 0 + n1 F1 * q 1 = c0 F1 → q ∈ L2 := by
        intro q hq
        have hid : r F1 * (n0 F2 * (q 0 - (uOf F2) 0) + n1 F2 * (q 1 - (uOf F2) 1)) = 0 := by
          have hq' : n0 F1 * q 0 + n1 F1 * q 1 - c0 F1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 F2 * (uOf F2) 0 + n1 F2 * (uOf F2) 1 -
             (n0 F2 * p0 0 + n1 F2 * p0 1)) * hq'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        have hd2_pos : 0 < ((vOf F2) 0 - (uOf F2) 0) ^ 2 + ((vOf F2) 1 - (uOf F2) 1) ^ 2 :=
          sq_norm_pos_r2 huv2_ne
        have hd2_nz := hd2_pos.ne'
        let tq : ℝ := ((q 0 - (uOf F2) 0) * ((vOf F2) 0 - (uOf F2) 0) +
            (q 1 - (uOf F2) 1) * ((vOf F2) 1 - (uOf F2) 1)) /
            (((vOf F2) 0 - (uOf F2) 0) ^ 2 + ((vOf F2) 1 - (uOf F2) 1) ^ 2)
        have hq_lm : AffineMap.lineMap (uOf F2) (vOf F2) tq = q := by
          apply r2_ext
          · rw [lineMap_coord]
            dsimp only [tq]; dsimp only [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination ((vOf F2) 1 - (uOf F2) 1) * hdet
          · rw [lineMap_coord]
            dsimp only [tq]; dsimp only [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination -((vOf F2) 0 - (uOf F2) 0) * hdet
        have hq_pair : q ∈ line[ℝ, uOf F2, vOf F2] :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
        have hu2_flt : uOf F2 ∈ W.filter (fun p => p ∈ L2) := by rw [← hF2eq]; exact hu2
        have hv2_flt : vOf F2 ∈ W.filter (fun p => p ∈ L2) := by rw [← hF2eq]; exact hv2
        have hL2_eq := line_through hL2
          (Finset.mem_filter.mp hu2_flt).2 (Finset.mem_filter.mp hv2_flt).2 huv2_ne
        exact hL2_eq ▸ hq_pair
      have hu1_on : n0 F1 * (uOf F1) 0 + n1 F1 * (uOf F1) 1 = c0 F1 := rfl
      have hv1_on : n0 F1 * (vOf F1) 0 + n1 F1 * (vOf F1) 1 = c0 F1 := by
        dsimp only [n0, n1, c0]; ring
      have hu1_flt : uOf F1 ∈ W.filter (fun p => p ∈ L1) := by rw [← hF1eq]; exact hu1
      have hv1_flt : vOf F1 ∈ W.filter (fun p => p ∈ L1) := by rw [← hF1eq]; exact hv1
      have hu1_F2 : uOf F1 ∈ F2 := by
        rw [hF2eq]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1_flt).1, hon_L2 _ hu1_on⟩
      have hv1_F2 : vOf F1 ∈ F2 := by
        rw [hF2eq]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv1_flt).1, hon_L2 _ hv1_on⟩
      exact four_block_unique_of_two_pts hL1 hL2 hF1eq hF2eq huv1_ne hu1 hv1 hu1_F2 hv1_F2
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(F1, F2), Finset.mem_product.mpr ⟨hF1m, hF2m⟩, ?_⟩
      field_simp [hcoef]; linear_combination -hcross
  let R : Finset ℝ := QF.image tval
  have hR_card : R.card = QF.card := Finset.card_image_of_injOn ht_inj
  have hR_sub : R.val ⊆ h.roots := by
    intro t ht
    obtain ⟨F, hFQF, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    have hon : n0 F * (p0 + tval F • dir) 0 + n1 F * (p0 + tval F • dir) 1 = c0 F := by
      have hden := hden_nz F hFQF
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1, tval, r]
      have hmul : (c0 F - (n0 F * p0 0 + n1 F * p0 1)) / (n0 F + s * n1 F) * (n0 F + s * n1 F) =
          c0 F - (n0 F * p0 0 + n1 F * p0 1) := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact hline_van F hFQF _ hon
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le P p0 dir).trans hd
  change QF.card ≤ 3
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R21.H2 := by
  intro h1 h2 c hc
  by_cases hbig : 1 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    let L4 := (four_lines_finite S).toFinset
    let Q := L4.image (fun L => S.filter (fun q => q ∈ L))
    have hQ : ∀ F ∈ Q, F ⊆ S ∧ F.card = 4 ∧
        ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), F = S.filter (fun q => q ∈ L) := by
      intro F hF
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
      have hL4 := (four_lines_finite S).mem_toFinset.mp hL
      exact ⟨Finset.filter_subset _ S, four_points hL4, L, hL4, rfl⟩
    have hk23 := k23_card_le_twelve_mul_Q_mul_cube S
    have h12 := twelve_mul_Q_le hQ
    have hlt_nat :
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
          line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card < S.card ^ 5 := by
      have hpred : S.card - 1 < S.card := by omega
      have hstep : S.card * (S.card - 1) * S.card ^ 3 < S.card ^ 5 := by
        have h1 : S.card * (S.card - 1) < S.card * S.card :=
          Nat.mul_lt_mul_of_pos_left hpred (by omega)
        have h2 : S.card * (S.card - 1) * S.card ^ 3 < (S.card * S.card) * S.card ^ 3 :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
        have heq : (S.card * S.card) * S.card ^ 3 = S.card ^ 5 := by ring
        omega
      calc _ ≤ 12 * Q.card * S.card ^ 3 := hk23
        _ ≤ S.card * (S.card - 1) * S.card ^ 3 := Nat.mul_le_mul_right _ h12
        _ < S.card ^ 5 := hstep
    have hlt_real :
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
          line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) < (S.card : ℝ) ^ 5 := by
      exact_mod_cast hlt_nat
    have hle_real : (1 : ℝ) * (S.card : ℝ) ^ 5 ≤ c * (S.card : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    linarith
  · have hc12 : 0 < c / 12 := by linarith
    obtain ⟨ρ, hρ, hreg⟩ := h1 (c / 12) hc12
    obtain ⟨N, hcore⟩ := h2 ρ hρ
    obtain ⟨K, hK⟩ := exists_nat_gt ((N : ℝ) / (4 * ρ))
    refine ⟨max K 1, fun S hS h5 => ?_⟩
    by_contra hnotlt
    have hge : c * (S.card : ℝ) ^ 5 ≤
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
    have hKle : K ≤ S.card := (le_max_left K 1).trans hS
    have hS1 : 1 ≤ S.card := (le_max_right K 1).trans hS
    let L4 := (four_lines_finite S).toFinset
    let Q := L4.image (fun L => S.filter (fun q => q ∈ L))
    have hQ : ∀ F ∈ Q, F ⊆ S ∧ F.card = 4 ∧
        ∃ L ∈ linesWithPointsFor 4 (S : Set ℝ²), F = S.filter (fun q => q ∈ L) := by
      intro F hF
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
      have hL4 := (four_lines_finite S).mem_toFinset.mp hL
      exact ⟨Finset.filter_subset _ S, four_points hL4, L, hL4, rfl⟩
    have hQdense : (c / 12 : ℝ) * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      have hk23R :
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
            line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) ≤
          12 * (Q.card : ℝ) * (S.card : ℝ) ^ 3 := by
        exact_mod_cast k23_card_le_twelve_mul_Q_mul_cube S
      have hS3pos : (0 : ℝ) < (S.card : ℝ) ^ 3 := by
        have hSp : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
        positivity
      have hmul : ((c / 12) * (S.card : ℝ) ^ 2) * (S.card : ℝ) ^ 3 ≤
          (Q.card : ℝ) * (S.card : ℝ) ^ 3 := by linarith
      exact le_of_mul_le_mul_right hmul hS3pos
    obtain ⟨U0, U1, U2, U3, Q', h0S, h1S, h2S, h3S, hQ'Q,
      d01, d02, d03, d12, d13, d23, hQ'card, hQ'rb, hQ'deg⟩ :=
      hreg S Q (fun F hF => ⟨(hQ F hF).1, (hQ F hF).2.1⟩) hQdense
    let W := U0 ∪ U1 ∪ U2 ∪ U3
    have hWS : W ⊆ S :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset h0S h1S) h2S) h3S
    have hW5 : NonCollinearFor 5 (W : Set ℝ²) := fun B hBW hBfin hBcard hBcol =>
      h5 B (hBW.trans (Finset.coe_subset.mpr hWS)) hBfin hBcard hBcol
    have hQ'W : ∀ F ∈ Q', F ⊆ W ∧ F.card = 4 ∧
        (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1 ∧
        ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²), F = W.filter (fun q => q ∈ L) := by
      intro F hF
      obtain ⟨hFW, h0, h1', h2', h3'⟩ := hQ'rb F hF
      obtain ⟨_, hF4, L, hLS, hFS⟩ := hQ F (hQ'Q hF)
      have hFW_eq : W.filter (fun q => q ∈ L) = F := by
        ext q
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hqW, hqL⟩
          rw [hFS]
          exact Finset.mem_filter.mpr ⟨hWS hqW, hqL⟩
        · intro hqF
          have hqS := Finset.mem_filter.mp (hFS ▸ hqF)
          exact ⟨hFW hqF, hqS.2⟩
      have hLW : L ∈ linesWithPointsFor 4 (W : Set ℝ²) := by
        have h1lt : 1 < F.card := by omega
        obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp h1lt
        have haL : a ∈ L := (Finset.mem_filter.mp (hFS ▸ haF)).2
        have hbL : b ∈ L := (Finset.mem_filter.mp (hFS ▸ hbF)).2
        refine ⟨⟨a, hFW haF, b, hFW hbF, hab, line_through hLS haL hbL hab⟩, ?_⟩
        have he : ((W.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ W := by
          ext r; simp [and_comm]
        rw [← he, Set.ncard_coe_finset, hFW_eq, hF4]
      exact ⟨hFW, hF4, h0, h1', h2', h3', L, hLW, hFW_eq.symm⟩
    have hQL : ∀ F ∈ Q', ∃ L ∈ linesWithPointsFor 4 (W : Set ℝ²), F = W.filter (fun q => q ∈ L) :=
      fun F hF => (hQ'W F hF).2.2.2.2.2.2
    have hmem : ∀ (X : Finset ℝ²) (F : Finset ℝ²), (F ∩ X).card = 1 → ∃ x ∈ X, x ∈ F := by
      intro X F hcF
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (F ∩ X).card)
      obtain ⟨hxF, hxX⟩ := Finset.mem_inter.mp hx
      exact ⟨x, hxX, hxF⟩
    have h01 := four_web_card_le_prod d01 hQL
      (fun F hF => ⟨hmem U0 F (hQ'W F hF).2.2.1, hmem U1 F (hQ'W F hF).2.2.2.1⟩)
    have h02 := four_web_card_le_prod d02 hQL
      (fun F hF => ⟨hmem U0 F (hQ'W F hF).2.2.1, hmem U2 F (hQ'W F hF).2.2.2.2.1⟩)
    have h03 := four_web_card_le_prod d03 hQL
      (fun F hF => ⟨hmem U0 F (hQ'W F hF).2.2.1, hmem U3 F (hQ'W F hF).2.2.2.2.2.1⟩)
    have h12 := four_web_card_le_prod d12 hQL
      (fun F hF => ⟨hmem U1 F (hQ'W F hF).2.2.2.1, hmem U2 F (hQ'W F hF).2.2.2.2.1⟩)
    have h13 := four_web_card_le_prod d13 hQL
      (fun F hF => ⟨hmem U1 F (hQ'W F hF).2.2.2.1, hmem U3 F (hQ'W F hF).2.2.2.2.2.1⟩)
    have h23 := four_web_card_le_prod d23 hQL
      (fun F hF => ⟨hmem U2 F (hQ'W F hF).2.2.2.2.1, hmem U3 F (hQ'W F hF).2.2.2.2.2.1⟩)
    have hWsum : U0.card + U1.card + U2.card + U3.card = W.card := by
      have d01_2 : Disjoint (U0 ∪ U1) U2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
      have d012_3 : Disjoint (U0 ∪ U1 ∪ U2) U3 :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨d03, d13⟩, d23⟩
      dsimp only [W]
      rw [Finset.card_union_of_disjoint d012_3, Finset.card_union_of_disjoint d01_2,
        Finset.card_union_of_disjoint d01]
    have h16 : 16 * Q'.card ≤ W.card ^ 2 := by
      rw [← hWsum]
      exact sixteen_mul_Q_le_sum_sq h01 h02 h03 h12 h13 h23
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : 0 < S.card)
    have hU0_S : ρ * (S.card : ℝ) ≤ U0.card := by
      have hle : Q'.card ≤ U0.card * S.card :=
        h01.trans (Nat.mul_le_mul_left U0.card (Finset.card_le_card h1S))
      have hleR : (Q'.card : ℝ) ≤ (U0.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hle
      have hmul : (ρ * (S.card : ℝ)) * (S.card : ℝ) ≤ (U0.card : ℝ) * (S.card : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hU1_S : ρ * (S.card : ℝ) ≤ U1.card := by
      have hle : Q'.card ≤ U1.card * S.card :=
        h12.trans (Nat.mul_le_mul_left U1.card (Finset.card_le_card h2S))
      have hleR : (Q'.card : ℝ) ≤ (U1.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hle
      have hmul : (ρ * (S.card : ℝ)) * (S.card : ℝ) ≤ (U1.card : ℝ) * (S.card : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hU2_S : ρ * (S.card : ℝ) ≤ U2.card := by
      have hle : Q'.card ≤ U2.card * S.card :=
        h23.trans (Nat.mul_le_mul_left U2.card (Finset.card_le_card h3S))
      have hleR : (Q'.card : ℝ) ≤ (U2.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hle
      have hmul : (ρ * (S.card : ℝ)) * (S.card : ℝ) ≤ (U2.card : ℝ) * (S.card : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hU3_S : ρ * (S.card : ℝ) ≤ U3.card := by
      have hle : Q'.card ≤ U3.card * S.card := by
        calc Q'.card ≤ U0.card * U3.card := h03
          _ = U3.card * U0.card := mul_comm _ _
          _ ≤ U3.card * S.card := Nat.mul_le_mul_left U3.card (Finset.card_le_card h0S)
      have hleR : (Q'.card : ℝ) ≤ (U3.card : ℝ) * (S.card : ℝ) := by exact_mod_cast hle
      have hmul : (ρ * (S.card : ℝ)) * (S.card : ℝ) ≤ (U3.card : ℝ) * (S.card : ℝ) := by linarith
      exact le_of_mul_le_mul_right hmul hSpos
    have hW_ge_N : N ≤ W.card := by
      have hW_ge_S : 4 * ρ * (S.card : ℝ) ≤ (W.card : ℝ) := by
        have hcast : (W.card : ℝ) = (U0.card : ℝ) + U1.card + U2.card + U3.card := by
          exact_mod_cast hWsum.symm
        linarith
      have h4ρ : (0 : ℝ) < 4 * ρ := by linarith
      have hSgt : (N : ℝ) / (4 * ρ) < (S.card : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hKle)
      have hNlt : (N : ℝ) < (S.card : ℝ) * (4 * ρ) := (div_lt_iff₀ h4ρ).mp hSgt
      have hNltW : (N : ℝ) < (W.card : ℝ) := by linarith
      exact_mod_cast le_of_lt hNltW
    have hW_le_SR : (W.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hWS
    have hscale : ρ * (W.card : ℝ) ≤ ρ * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_left hW_le_SR (le_of_lt hρ)
    have henergy := four_web_hinge_energy (fun F hF => ⟨(hQ'W F hF).1, (hQ'W F hF).2.1⟩)
    have hcub : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (Q'.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP hPd => four_block_le_three_of_deg_le_three
        (fun F hF => ⟨(hQ'W F hF).2.1, (hQ'W F hF).2.2.2.2.2.2⟩) hP hPd
    have hlt := hcore U0 U1 U2 U3 Q' hW_ge_N hW5 d01 d02 d03 d12 d13 d23 h16 henergy
      (hscale.trans hU0_S) (hscale.trans hU1_S) (hscale.trans hU2_S) (hscale.trans hU3_S)
      hQ'W (fun p hp => hscale.trans (hQ'deg p hp)) hcub
    have hsq : (W.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by
      have hnn : (0 : ℝ) ≤ (W.card : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hmul_sq : ρ * (W.card : ℝ) ^ 2 ≤ ρ * (S.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (le_of_lt hρ)
    linarith

end OMA.R_Erdos101_erdos_101_R21_H2_R2
