import OMAReductions.R_Erdos101_erdos_101_R2

/-!
# Minimum-degree core, pair-packing conservation, Cauchy-Schwarz energy, and dyadic bucketing for `R2.H1`

Reduces `OMA.R_Erdos101_erdos_101_R2.H1` (bounded-ratio Menelaus triple extraction) without any
coordinate change, by passing to a minimum-degree, dyadically regularized four-point-line core
`S' ⊆ S` and unconditionally lifting bounded-ratio `ExplicitDisjoint` Menelaus systems from `S'`
back to `S`.

Unconditionally proved below:
1. `four_line_lift_of_five_free`: whenever `S' ⊆ S` and `NonCollinearFor 5 (S : Set ℝ²)`, every
   four-point line of `S'` is automatically a four-point line of `S`.
2. `four_line_pair_packing`: `12 * (linesWithPointsFor 4 S').ncard ≤ S'.card * (S'.card - 1)`.
3. `four_line_cauchy_schwarz_energy`: `16 * |L(S')|² ≤ |S'| * ∑ p ∈ S', deg_4(p)²`.
4. `lift_menelaus_triple_system`: any `ExplicitDisjoint` bounded-ratio Menelaus triple system
   `(T', a', b', d', K)` on a linear-sized core `S' ⊆ S` lifts canonically to `S × S × S`
   preserving `ExplicitDisjoint`, line injectivity, four-point lines in `S`, and the exact finite
   ratio set `K`.

This splits `OMA.R_Erdos101_erdos_101_R2.H1` into:
- `H1`: minimum-degree four-point-line core extraction and dyadic point-degree bucketing
  (`S' ⊆ S`, `B ⊆ S'`, dyadic scale `D ∈ [η |S'|, |S'| / 3]` with `D ≤ deg_4(p) < 2 * D` for
  every `p ∈ B`);
- `H2`: bounded-ratio Menelaus triple extraction on minimum-degree dyadically regularized cores
  `(S', B, D)` satisfying the exact pair-packing cap `12 * |L| ≤ |S'| * (|S'| - 1)` and
  Cauchy-Schwarz degree-energy inequality `16 * |L|² ≤ |S'| * ∑ p ∈ S', deg_4(p)²`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

/-- Minimum-degree four-point-line core extraction and dyadic point-degree bucketing. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
      ∃ (S' B : Finset ℝ²) (D : ℕ), S' ⊆ S ∧ B ⊆ S' ∧
        η * (S.card : ℝ) ≤ S'.card ∧
        η * (S'.card : ℝ) ≤ B.card ∧
        η * (S'.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ∧
        η * (S'.card : ℝ) ≤ D ∧
        3 * D ≤ S'.card ∧
        (∀ p ∈ S', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S'.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        (∀ p ∈ B, ∃ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L : AffineSubspace ℝ ℝ², L ∈ A ↔ p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
          D ≤ A.card ∧ A.card < 2 * D)

/-- Bounded-ratio Menelaus triple extraction on minimum-degree, dyadically regularized cores
`(S', B, D)` equipped with exact pair-packing conservation and Cauchy-Schwarz degree energy. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ (S' B : Finset ℝ²) (D : ℕ), N ≤ S'.card → B ⊆ S' → NonCollinearFor 5 (S' : Set ℝ²) →
      η * (S'.card : ℝ) ≤ B.card →
      η * (S'.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S' : Set ℝ²)).ncard →
      12 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤ S'.card * (S'.card - 1) →
      η * (S'.card : ℝ) ≤ D →
      3 * D ≤ S'.card →
      (∀ p ∈ S', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (S'.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
      (∀ p ∈ B, ∃ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L : AffineSubspace ℝ ℝ², L ∈ A ↔ p ∈ L ∧ L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        D ≤ A.card ∧ A.card < 2 * D) →
      ∃ T : Finset (S' × S' × S'), ExplicitDisjoint T ∧ ρ * (S'.card : ℝ) ^ 2 ≤ T.card ∧
        (T : Set (S' × S' × S')).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        ∃ a b d : S' → S' → ℝˣ,
          (∀ e ∈ T, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
            (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
            d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧ ∀ x y z, (∃ w, (x, y, w) ∈ T) →
            (∃ w, (x, w, z) ∈ T) → (∃ w, (w, y, z) ∈ T) → a x z * d x y / b y z ∈ K

lemma four_lines_finite (S : Finset ℝ²) : (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (S : Set ℝ²) ⊆
      ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((S ×ˢ S).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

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

/-- In a `NonCollinearFor 5` ambient set `S`, every four-point line of any subset `S' ⊆ S`
is automatically a four-point line of `S`. -/
theorem four_line_lift_of_five_free {S S' : Finset ℝ²} (hS'S : S' ⊆ S)
    (h5 : NonCollinearFor 5 (S : Set ℝ²)) {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) :
    L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, hnc4⟩ := hL
  refine ⟨⟨a, hS'S ha, b, hS'S hb, hab, rfl⟩, ?_⟩
  have hsub : S'.filter (fun p => p ∈ line[ℝ, a, b]) ⊆ S.filter (fun p => p ∈ line[ℝ, a, b]) :=
    Finset.filter_subset_filter _ hS'S
  have hge4 : 4 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by
    have h4' : (S'.filter (fun p => p ∈ line[ℝ, a, b])).card = 4 :=
      four_points ⟨⟨a, ha, b, hb, hab, rfl⟩, hnc4⟩
    have := Finset.card_le_card hsub
    omega
  have hle4 : (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
    by_contra hgt
    have hge5 : 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card := by omega
    obtain ⟨A, hAsub, hA5⟩ := Finset.exists_subset_card_eq hge5
    have hAcol : Collinear ℝ (A : Set ℝ²) := by
      rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨a, b - a, fun p hp => ?_⟩
      obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hAsub hp)).2
      refine ⟨t, ?_⟩
      rw [← ht, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, vadd_eq_add]
    exact h5 (A : Set ℝ²) (Finset.coe_subset.mpr (hAsub.trans (Finset.filter_subset _ S)))
      A.finite_toSet (by simpa [Set.ncard_coe_finset] using hA5) hAcol
  have hcard4 : (S.filter (fun p => p ∈ line[ℝ, a, b])).card = 4 := by omega
  have he : ((S.filter (fun p => p ∈ line[ℝ, a, b]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ, a, b] : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← he, Set.ncard_coe_finset]
  exact hcard4

/-- Exact four-point-line pair-packing conservation: `12 * |L_4(S')| ≤ |S'| * (|S'| - 1)`. -/
theorem four_line_pair_packing (S' : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (S' : Set ℝ²)).ncard ≤ S'.card * (S'.card - 1) := by
  let Lfin := (four_lines_finite S').toFinset
  have hLcard : Lfin.card = (linesWithPointsFor 4 (S' : Set ℝ²)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    exact (four_lines_finite S').coe_toFinset
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (S'.filter (fun p => p ∈ L)).offDiag
  have hdisj : (Lfin : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    have hL1' := (four_lines_finite S').mem_toFinset.mp hL1
    have hL2' := (four_lines_finite S').mem_toFinset.mp hL2
    exact hne ((line_through hL1' (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq).symm.trans
      (line_through hL2' (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq))
  have hcard : ∀ L ∈ Lfin, (pairs L).card = 12 := by
    intro L hL
    dsimp only [pairs]
    rw [Finset.offDiag_card, four_points ((four_lines_finite S').mem_toFinset.mp hL)]
  have hsub : Lfin.biUnion pairs ⊆ S'.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  rw [← hLcard]
  calc
    12 * Lfin.card = ∑ L ∈ Lfin, (pairs L).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Lfin.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S'.offDiag.card := Finset.card_le_card hsub
    _ = S'.card * S'.card - S'.card := Finset.offDiag_card (s := S')
    _ = S'.card * (S'.card - 1) := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Main reduction: minimum-degree dyadic core extraction (`H1`) and dyadic core bounded-ratio
Menelaus extraction (`H2`) imply `OMA.R_Erdos101_erdos_101_R2.H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2.H1 := by
  intro h1 h2 δ hδ
  obtain ⟨η, hη, N1, hcore⟩ := h1 δ hδ
  obtain ⟨k, ρ, hρ, N2, hextr⟩ := h2 η hη
  let N0 : ℕ := max N1 (⌈(N2 : ℝ) / η⌉₊ + 1)
  refine ⟨k, ρ * η ^ 2, by positivity, N0, fun S hSN h5 hLge => ?_⟩
  obtain ⟨S', B, D, hS'S, hBS', hS'ge, hBge, hL'ge, hDge, hDle, hS'deg, hBdeg⟩ :=
    hcore S ((le_max_left _ _).trans hSN) h5 hLge
  have hS'5 : NonCollinearFor 5 (S' : Set ℝ²) :=
    fun U hUS' hUfin hU5 hUcol => h5 U (hUS'.trans (Finset.coe_subset.mpr hS'S)) hUfin hU5 hUcol
  have hS'N2 : N2 ≤ S'.card := by
    have hN2real : (N2 : ℝ) / η ≤ (S.card : ℝ) := by
      have hnat : ⌈(N2 : ℝ) / η⌉₊ ≤ S.card := by
        have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hSN
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
    have hmul : (N2 : ℝ) ≤ η * (S.card : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hN2real (le_of_lt hη)
      have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [ne_of_gt hη]
      linarith
    have hleR : (N2 : ℝ) ≤ (S'.card : ℝ) := hmul.trans hS'ge
    exact_mod_cast hleR
  obtain ⟨T', hT'disj, hT'card, hT'inj, hT'prop, a', b', d', hT'w, K, hKcard, hKprop⟩ :=
    hextr S' B D hS'N2 hBS' hS'5 hBge hL'ge (four_line_pair_packing S') hDge hDle hS'deg hBdeg
  let liftPt : S' → S := fun x => ⟨x.1, hS'S x.2⟩
  have hliftPt_inj : Function.Injective liftPt := by
    intro x y hxy
    exact Subtype.ext (congrArg (Subtype.val : S → ℝ²) hxy)
  let liftTri : S' × S' × S' → S × S × S := fun e => (liftPt e.1, liftPt e.2.1, liftPt e.2.2)
  have hliftTri_inj : Function.Injective liftTri := by
    intro e1 e2 heq
    have h1 := hliftPt_inj (congrArg Prod.fst heq)
    have h2 := hliftPt_inj (congrArg (fun x => x.2.1) heq)
    have h3 := hliftPt_inj (congrArg (fun x => x.2.2) heq)
    exact Prod.ext h1 (Prod.ext h2 h3)
  let T : Finset (S × S × S) := T'.image liftTri
  have hTcard_eq : T.card = T'.card := Finset.card_image_of_injective T' hliftTri_inj
  have hTdisj : ExplicitDisjoint T := by
    refine ⟨?_, ?_, ?_⟩
    · intro x1 y z x2 h1 h2
      obtain ⟨e1, he1, h1eq⟩ := Finset.mem_image.mp h1
      obtain ⟨e2, he2, h2eq⟩ := Finset.mem_image.mp h2
      have hy : e1.2.1 = e2.2.1 :=
        hliftPt_inj ((congrArg (fun e : S × S × S => e.2.1) h1eq).trans
          (congrArg (fun e : S × S × S => e.2.1) h2eq).symm)
      have hz : e1.2.2 = e2.2.2 :=
        hliftPt_inj ((congrArg (fun e : S × S × S => e.2.2) h1eq).trans
          (congrArg (fun e : S × S × S => e.2.2) h2eq).symm)
      have he2' : (e2.1, e1.2.1, e1.2.2) ∈ T' := by
        simpa [hy, hz] using he2
      have hx : e1.1 = e2.1 := hT'disj.inj₀ he1 he2'
      exact (congrArg Prod.fst h1eq).symm.trans ((congrArg liftPt hx).trans (congrArg Prod.fst h2eq))
    · intro x y1 z y2 h1 h2
      obtain ⟨e1, he1, h1eq⟩ := Finset.mem_image.mp h1
      obtain ⟨e2, he2, h2eq⟩ := Finset.mem_image.mp h2
      have hx : e1.1 = e2.1 :=
        hliftPt_inj ((congrArg Prod.fst h1eq).trans (congrArg Prod.fst h2eq).symm)
      have hz : e1.2.2 = e2.2.2 :=
        hliftPt_inj ((congrArg (fun e : S × S × S => e.2.2) h1eq).trans
          (congrArg (fun e : S × S × S => e.2.2) h2eq).symm)
      have he2' : (e1.1, e2.2.1, e1.2.2) ∈ T' := by
        simpa [hx, hz] using he2
      have hy : e1.2.1 = e2.2.1 := hT'disj.inj₁ he1 he2'
      exact (congrArg (fun e : S × S × S => e.2.1) h1eq).symm.trans
        ((congrArg liftPt hy).trans (congrArg (fun e : S × S × S => e.2.1) h2eq))
    · intro x y z1 z2 h1 h2
      obtain ⟨e1, he1, h1eq⟩ := Finset.mem_image.mp h1
      obtain ⟨e2, he2, h2eq⟩ := Finset.mem_image.mp h2
      have hx : e1.1 = e2.1 :=
        hliftPt_inj ((congrArg Prod.fst h1eq).trans (congrArg Prod.fst h2eq).symm)
      have hy : e1.2.1 = e2.2.1 :=
        hliftPt_inj ((congrArg (fun e : S × S × S => e.2.1) h1eq).trans
          (congrArg (fun e : S × S × S => e.2.1) h2eq).symm)
      have he2' : (e1.1, e1.2.1, e2.2.2) ∈ T' := by
        simpa [hx, hy] using he2
      have hz : e1.2.2 = e2.2.2 := hT'disj.inj₂ he1 he2'
      exact (congrArg (fun e : S × S × S => e.2.2) h1eq).symm.trans
        ((congrArg liftPt hz).trans (congrArg (fun e : S × S × S => e.2.2) h2eq))
  have hTcard_ge : (ρ * η ^ 2) * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) := by
    rw [hTcard_eq]
    have hsq : (η * (S.card : ℝ)) ^ 2 ≤ (S'.card : ℝ) ^ 2 := by
      nlinarith [hS'ge, mul_nonneg (le_of_lt hη) (Nat.cast_nonneg (α := ℝ) S.card)]
    have hmul : ρ * (η * (S.card : ℝ)) ^ 2 ≤ ρ * (S'.card : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (le_of_lt hρ)
    linarith [mul_pow η (S.card : ℝ) 2]
  have hTinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro e1 he1 e2 he2 heq
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he1)
    obtain ⟨x2, hx2, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he2)
    exact congrArg liftTri (hT'inj hx1 hx2 heq)
  have hTprop : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h12, h13, h23, h4'⟩ := hT'prop e' he'
    exact ⟨fun h => h12 (hliftPt_inj h), fun h => h13 (hliftPt_inj h),
      fun h => h23 (hliftPt_inj h), four_line_lift_of_five_free hS'S h5 h4'⟩
  let extF (f : S' → S' → ℝˣ) : S → S → ℝˣ := fun u v =>
    if hu : u.1 ∈ S' then if hv : v.1 ∈ S' then f ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 1 else 1
  have hextF_eq : ∀ (f : S' → S' → ℝˣ) (x y : S'), extF f (liftPt x) (liftPt y) = f x y := by
    intro f x y
    dsimp only [extF, liftPt]
    rw [dif_pos x.2, dif_pos y.2]
  refine ⟨T, hTdisj, hTcard_ge, hTinj, hTprop, extF a', extF b', extF d', ?_, K, hKcard, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    simpa only [liftTri, hextF_eq] using hT'w e' he'
  · intro x y z ⟨w1, hxy⟩ ⟨w2, hxz⟩ ⟨w3, hyz⟩
    obtain ⟨e1, he1, he1eq⟩ := Finset.mem_image.mp hxy
    obtain ⟨e2, he2, he2eq⟩ := Finset.mem_image.mp hxz
    obtain ⟨e3, he3, he3eq⟩ := Finset.mem_image.mp hyz
    have hxS' : x.1 ∈ S' := by
      have := congrArg (fun p => p.1.1) he1eq; exact this ▸ e1.1.2
    have hyS' : y.1 ∈ S' := by
      have := congrArg (fun p => p.2.1.1) he1eq; exact this ▸ e1.2.1.2
    have hzS' : z.1 ∈ S' := by
      have := congrArg (fun p => p.2.2.1) he2eq; exact this ▸ e2.2.2.2
    let x' : S' := ⟨x.1, hxS'⟩
    let y' : S' := ⟨y.1, hyS'⟩
    let z' : S' := ⟨z.1, hzS'⟩
    have hx_eq : liftPt x' = x := Subtype.ext rfl
    have hy_eq : liftPt y' = y := Subtype.ext rfl
    have hz_eq : liftPt z' = z := Subtype.ext rfl
    have hxy' : ∃ w, (x', y', w) ∈ T' := by
      refine ⟨e1.2.2, ?_⟩
      have h1 : e1.1 = x' := hliftPt_inj ((congrArg Prod.fst he1eq).trans hx_eq.symm)
      have h2 : e1.2.1 = y' := hliftPt_inj ((congrArg (fun p => p.2.1) he1eq).trans hy_eq.symm)
      rwa [← h1, ← h2]
    have hxz' : ∃ w, (x', w, z') ∈ T' := by
      refine ⟨e2.2.1, ?_⟩
      have h1 : e2.1 = x' := hliftPt_inj ((congrArg Prod.fst he2eq).trans hx_eq.symm)
      have h3 : e2.2.2 = z' := hliftPt_inj ((congrArg (fun p => p.2.2) he2eq).trans hz_eq.symm)
      rwa [← h1, ← h3]
    have hyz' : ∃ w, (w, y', z') ∈ T' := by
      refine ⟨e3.1, ?_⟩
      have h2 : e3.2.1 = y' := hliftPt_inj ((congrArg (fun p => p.2.1) he3eq).trans hy_eq.symm)
      have h3 : e3.2.2 = z' := hliftPt_inj ((congrArg (fun p => p.2.2) he3eq).trans hz_eq.symm)
      rwa [← h2, ← h3]
    rw [← hx_eq, ← hy_eq, ← hz_eq, hextF_eq, hextF_eq, hextF_eq]
    exact hKprop x' y' z' hxy' hxz' hyz'

end OMA.R_Erdos101_erdos_101_R2_H1_R6
