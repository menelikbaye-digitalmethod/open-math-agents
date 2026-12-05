import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-!
# Minimum-degree core pruning, projective-chart invariance, and algebraic-curve bridge

Orthogonal reduction `Erdos101.erdos_101.R2.H1.R1.H1.R4` of
`Erdos101.erdos_101.R2.H1.R1.H1` (extracting a dense `ExplicitDisjoint` family of
collinear triples on distinct four-point lines with center-dependent homogeneous
division ratios `X z = (1 - s x) • X x + s x • X y`).

Completely independent of cycle-balance potential integration (`R1`) and tripartite
scalar weighting (`R2`), this reduction bridges `Erdos101.R2` to bounded-degree plane
algebraic curves and proves four unconditional geometric theorems inside `main`:
1. **Four-point pair packing (`pair_bound`):** any family `A` of four-point lines of
   a finite planar set `S` satisfies `12 * A.card ≤ S.card * (S.card - 1)`.
2. **Minimum-degree four-point core pruning (`exists_min_degree_four_core`):** any
   five-free planar set `S` with `δ |S|^2` four-point lines contains a core `W ⊆ S`
   and a family `A ⊆ linesWithPointsFor 4 W` (with every `L ∈ A` also in
   `linesWithPointsFor 4 S`) satisfying `6 δ |S|^2 ≤ |W|^2`, `(δ/2) |S|^2 ≤ |A|`,
   and uniform linear minimum degree `∀ p ∈ W, (δ/2) |W| ≤ deg_A(p)`.
3. **Full `GL(3, ℝ)` projective-chart pullback (`projective_pullback_lift`):** any
   linear automorphism `φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)` with `(φ (1, x)).1 ≠ 0` on `W`
   induces an injective collinearity-preserving projective map `ψ(x) = w(x)⁻¹ • v(x)`
   along which line-injectivity and the homogeneous ratio relation pull back verbatim.
4. **Line-injectivity implies `ExplicitDisjoint` (`explicitDisjoint_of_line_inj`):**
   any line-injective family of pairwise-distinct collinear triples is automatically
   `ExplicitDisjoint`.

The two hypotheses cleanly separate:
- `H1`: extracting a nonzero bounded-degree plane curve `F : MvPolynomial (Fin 2) ℝ`
  capturing `≥ 3` points on a positive-density subfamily of a uniform linear-degree
  four-point-line core; and
- `H2`: finding a projective chart `φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)` and a dense
  line-injective homogeneous lift on such a curve-concentrated four-point-line family.

Credit: @Narden91
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles MvPolynomial
open scoped Classical

/-- A uniform linear-degree four-point-line core concentrates a positive proportion of
its four-point lines onto triples lying on a single nonzero algebraic curve of bounded
degree. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ d : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), τ * (W.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      (∀ p ∈ W, τ * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∃ B ⊆ A, η * (W.card : ℝ) ^ 2 ≤ B.card ∧
          ∀ L ∈ B, 3 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card

/-- A dense family of four-point lines each meeting a bounded-degree algebraic curve in
at least three points admits a projective chart `φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)` whose
image carries a dense line-injective family of collinear triples with center-dependent
homogeneous division ratios. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
        3 ≤ (W.filter (fun p => p ∈ L ∧ eval (fun i => p i) F = 0)).card) →
      ∃ φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²), (∀ x ∈ W, (φ (1, x)).1 ≠ 0) ∧
        let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
        ∃ T : Finset (W × W × W), ρ * (W.card : ℝ) ^ 2 ≤ T.card ∧
          (T : Set (W × W × W)).InjOn (fun e => line[ℝ, ψ (e.1 : ℝ²), ψ (e.2.1 : ℝ²)]) ∧
          (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
            line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ B ∧
            (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
          ∃ h s : ℝ² → ℝˣ, (∀ x ∈ W, s (ψ x) ≠ 1) ∧
            let X (x : W) : ℝ × ℝ² := ((h (ψ x) : ℝ), (h (ψ x) : ℝ) • ψ x)
            ∀ e ∈ T, X e.2.2 = (1 - (s (ψ e.1) : ℝ)) • X e.1 + (s (ψ e.1) : ℝ) • X e.2.1

section Helpers

/-- The family of four-point lines of a finite planar set is finite. -/
lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

/-- Every four-point line of `S` meets `S` in exactly four points. -/
lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

/-- Two distinct points on a four-point line uniquely determine the line. -/
lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Distinct four-point lines through `p ∈ S` use disjoint triples in `S.erase p`. -/
lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points_card (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc 3 * pencil.card
      = ∑ L ∈ pencil, (others L).card := by simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- Pair-packing bound for four-point lines: `12 * |A| ≤ |S| * (|S| - 1)`. -/
lemma pair_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  have hcount : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hs : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = A.card * 4 := by
    simp [Finset.sum_congr rfl (fun L hL => four_points_card (hA L hL))]
  calc 12 * A.card
      = 3 * (A.card * 4) := by omega
    _ = 3 * ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card := by rw [← hcount, hs]
    _ = ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ S, (S.card - 1) := Finset.sum_le_sum fun p hp => pencil_bound hA hp
    _ = S.card * (S.card - 1) := by simp

/-- Monotonicity of `NonCollinearFor 5` under passing to subsets. -/
lemma nonCollinearFor_mono {W S : Finset ℝ²} (hWS : W ⊆ S)
    (hS : NonCollinearFor 5 (S : Set ℝ²)) : NonCollinearFor 5 (W : Set ℝ²) :=
  fun A hAW hfin hcard => hS A (hAW.trans (Finset.coe_subset.mpr hWS)) hfin hcard

/-- Minimum-degree four-point core pruning: extracts `W ⊆ S` and `A ⊆ linesWithPointsFor 4 W`
(also in `linesWithPointsFor 4 S`) with `6 δ |S|^2 ≤ |W|^2`, `(δ/2) |W|^2 ≤ |A|`, and
every point of `W` incident to at least `(δ/2) |W|` lines of `A`. -/
lemma exists_min_degree_four_core {S : Finset ℝ²} {δ : ℝ} (hδ : 0 < δ)
    (hdense : δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard) :
    ∃ W : Finset ℝ², W ⊆ S ∧ 6 * δ * (S.card : ℝ) ^ 2 ≤ (W.card : ℝ) ^ 2 ∧
      ∃ A : Finset (AffineSubspace ℝ ℝ²),
        (δ / 2) * (W.card : ℝ) ^ 2 ≤ A.card ∧
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∀ p ∈ W, (δ / 2) * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) := by
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite S).toFinset
  let kept (W : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    L4.filter (fun L => ∀ x ∈ S, x ∈ L → x ∈ W)
  let Good : Finset (Finset ℝ²) :=
    S.powerset.filter (fun W =>
      (δ / 2) * (S.card : ℝ) ^ 2 + (δ / 2) * (S.card : ℝ) * (W.card : ℝ) ≤ ((kept W).card : ℝ))
  have hS_good : S ∈ Good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    have hkeptS : kept S = L4 := by
      ext L
      simp only [kept, Finset.mem_filter, and_iff_left_iff_imp]
      intro _ x hx _; exact hx
    have hL4_card : (L4.card : ℝ) = ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_eq_toFinset_card _ (four_lines_finite S)).symm
    rw [hkeptS, hL4_card]
    linarith [hdense]
  obtain ⟨W, hW_good, hW_min⟩ := Good.exists_min_image Finset.card ⟨S, hS_good⟩
  obtain ⟨hW_pow, hW_ineq⟩ := Finset.mem_filter.mp hW_good
  have hWS : W ⊆ S := Finset.mem_powerset.mp hW_pow
  let A := kept W
  have hA_mem : ∀ L ∈ A,
      L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hLA
    obtain ⟨hL4, hall⟩ := Finset.mem_filter.mp hLA
    have hLS : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := (Set.Finite.mem_toFinset _).mp hL4
    refine ⟨?_, hLS⟩
    obtain ⟨⟨a, haS, b, hbS, hab, rfl⟩, hncard⟩ := hLS
    have haW : a ∈ W := hall a haS (left_mem_affineSpan_pair ℝ a b)
    have hbW : b ∈ W := hall b hbS (right_mem_affineSpan_pair ℝ a b)
    have hinter : (line[ℝ, a, b] : Set ℝ²) ∩ (W : Set ℝ²) = (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext x
      simp only [Set.mem_inter_iff, Finset.mem_coe]
      exact ⟨fun ⟨hxL, hxW⟩ => ⟨hxL, hWS hxW⟩, fun ⟨hxL, hxS⟩ => ⟨hxL, hall x hxS hxL⟩⟩
    exact ⟨⟨a, haW, b, hbW, hab, rfl⟩, by rw [hinter]; exact hncard⟩
  have hWS_card : (W.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hWS
  have hA_S : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have hnn : 0 ≤ (δ / 2) * (S.card : ℝ) * (W.card : ℝ) := by positivity
    linarith [hW_ineq]
  have hA_W : (δ / 2) * (W.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    have hsq : (W.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hW_size : 6 * δ * (S.card : ℝ) ^ 2 ≤ (W.card : ℝ) ^ 2 := by
    have hpb : 12 * A.card ≤ W.card * (W.card - 1) := pair_bound (fun L hL => (hA_mem L hL).1)
    have hpb2 : 12 * A.card ≤ W.card * W.card := hpb.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have hpbR : (12 : ℝ) * (A.card : ℝ) ≤ (W.card : ℝ) ^ 2 := by
      have : ((12 * A.card : ℕ) : ℝ) ≤ ((W.card * W.card : ℕ) : ℝ) := by exact_mod_cast hpb2
      push_cast at this
      linarith
    linarith
  have hdeg : ∀ p ∈ W, (δ / 2) * (W.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card := by
    intro p hpW
    let W' := W.erase p
    have hW'_sub : W' ⊆ S := (Finset.erase_subset p W).trans hWS
    have hW'_card : W'.card < W.card := Finset.card_erase_lt_of_mem hpW
    have hW'_not_good : W' ∉ Good := fun h => not_le_of_gt hW'_card (hW_min W' h)
    have hW'_lt : ((kept W').card : ℝ) <
        (δ / 2) * (S.card : ℝ) ^ 2 + (δ / 2) * (S.card : ℝ) * (W'.card : ℝ) := by
      by_contra hge
      exact hW'_not_good (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW'_sub, le_of_not_gt hge⟩)
    have hkept_eq : kept W' = A.filter (fun L => p ∉ L) := by
      ext L
      simp only [kept, A, W', Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hL4, hall⟩
        refine ⟨⟨hL4, fun x hxS hxL => (hall x hxS hxL).2⟩, fun hpL => (hall p (hWS hpW) hpL).1 rfl⟩
      · rintro ⟨⟨hL4, hall⟩, hpL⟩
        exact ⟨hL4, fun x hxS hxL => ⟨fun hxp => hpL (hxp ▸ hxL), hall x hxS hxL⟩⟩
    have hsplit : (kept W').card + (A.filter (fun L => p ∈ L)).card = A.card := by
      rw [hkept_eq]
      have hdisj : Disjoint (A.filter (fun L => p ∉ L)) (A.filter (fun L => p ∈ L)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h1 h2)
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext L
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hsplitR : ((kept W').card : ℝ) + ((A.filter (fun L => p ∈ L)).card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast hsplit
    have hcard_er : (W'.card : ℝ) = (W.card : ℝ) - 1 := by
      have hpos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨p, hpW⟩
      have heq : W'.card = W.card - 1 := Finset.card_erase_of_mem hpW
      rw [heq, Nat.cast_sub hpos, Nat.cast_one]
    rw [hcard_er] at hW'_lt
    have hdegS : (δ / 2) * (S.card : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      linarith [hW_ineq, hW'_lt, hsplitR]
    nlinarith
  exact ⟨W, hWS, hW_size, A, hA_W, hA_mem, hdeg⟩

/-- Affine combination characterization of membership in `line[ℝ, p, q]`. -/
lemma mem_line_iff_exists_comb {p q r : ℝ²} :
    r ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, r = (1 - t) • p + t • q := by
  constructor
  · intro hr
    have hv : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
      AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
    rw [direction_affineSpan, vectorSpan_pair] at hv
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hv
    refine ⟨-s, ?_⟩
    simp only [vsub_eq_sub] at hs
    have h1 : r = p + s • (p - q) := by
      have : r - p = s • (p - q) := hs.symm
      rw [← this]; abel
    rw [h1]
    module
  · rintro ⟨t, rfl⟩
    have hlm : (1 - t) • p + t • q = AffineMap.lineMap p q t :=
      (AffineMap.lineMap_apply_module p q t).symm
    rw [hlm]
    exact AffineMap.lineMap_mem_affineSpan_pair t p q

/-- Any non-vanishing linear automorphism `φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²)` induces an
injective collinearity-preserving projective transformation on `W`. -/
lemma projective_map_inj_and_collinear {W : Finset ℝ²} (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²))
    (hw : ∀ x ∈ W, (φ (1, x)).1 ≠ 0) :
    let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
    Set.InjOn ψ (W : Set ℝ²) ∧
    ∀ p ∈ W, ∀ q ∈ W, ∀ r ∈ W, r ∈ line[ℝ, p, q] → ψ r ∈ line[ℝ, ψ p, ψ q] := by
  intro ψ
  have hhom : ∀ x ∈ W, (φ (1, x)).1 • ((1 : ℝ), ψ x) = φ (1, x) := by
    intro x hx
    have hne := hw x hx
    apply Prod.ext
    · simp [mul_one]
    · simp [ψ, smul_smul, mul_inv_cancel₀ hne]
  constructor
  · intro p hp q hq hpsi
    set wp : ℝ := (φ (1, p)).1
    set wq : ℝ := (φ (1, q)).1
    have hwq : wq ≠ 0 := hw q hq
    have h1 : φ (1, p) = (wp / wq) • φ (1, q) := by
      rw [← hhom p hp, ← hhom q hq, hpsi, smul_smul, div_mul_cancel₀ _ hwq]
    have h2 : φ (1, p) = φ ((wp / wq) • ((1 : ℝ), q)) := by
      rw [map_smul, ← h1]
    have h3 := φ.injective h2
    have hfst : (1 : ℝ) = wp / wq := by
      simpa using congrArg Prod.fst h3
    have hsnd : p = (wp / wq) • q := by
      simpa using congrArg Prod.snd h3
    rw [hsnd, ← hfst, one_smul]
  · intro p hp q hq r hr hmem
    obtain ⟨t, ht⟩ := mem_line_iff_exists_comb.mp hmem
    have hcomb : ((1 : ℝ), r) = (1 - t) • ((1 : ℝ), p) + t • ((1 : ℝ), q) := by
      apply Prod.ext
      · simp
      · simpa using ht
    have hmap := congrArg φ hcomb
    rw [map_add, map_smul, map_smul, ← hhom r hr, ← hhom p hp, ← hhom q hq] at hmap
    have hwr : (φ (1, r)).1 ≠ 0 := hw r hr
    have hfst : (φ (1, r)).1 = (1 - t) * (φ (1, p)).1 + t * (φ (1, q)).1 := by
      simpa using congrArg Prod.fst hmap
    have hsnd : (φ (1, r)).1 • ψ r =
        ((1 - t) * (φ (1, p)).1) • ψ p + (t * (φ (1, q)).1) • ψ q := by
      simpa [smul_smul] using congrArg Prod.snd hmap
    let u : ℝ := (t * (φ (1, q)).1) / (φ (1, r)).1
    have h1mu : 1 - u = ((1 - t) * (φ (1, p)).1) / (φ (1, r)).1 := by
      dsimp only [u]
      field_simp [hwr]
      linarith [hfst]
    refine mem_line_iff_exists_comb.mpr ⟨u, ?_⟩
    rw [h1mu]
    dsimp only [u]
    apply smul_right_injective ℝ² hwr
    dsimp only
    have hmul : (φ (1, r)).1 • (((1 - t) * (φ (1, p)).1 / (φ (1, r)).1) • ψ p +
        (t * (φ (1, q)).1 / (φ (1, r)).1) • ψ q) =
        ((1 - t) * (φ (1, p)).1) • ψ p + (t * (φ (1, q)).1) • ψ q := by
      rw [smul_add]
      congr 1
      · rw [← mul_smul, mul_div_cancel₀ _ hwr]
      · rw [← mul_smul, mul_div_cancel₀ _ hwr]
    exact hsnd.trans hmul.symm

/-- Line-injectivity on the projective image `ψ(W)` pulls back to line-injectivity on `W`. -/
lemma line_inj_pullback {W : Finset ℝ²} (φ : (ℝ × ℝ²) ≃ₗ[ℝ] (ℝ × ℝ²))
    (hw : ∀ x ∈ W, (φ (1, x)).1 ≠ 0) {T : Finset (W × W × W)}
    (hne : ∀ e ∈ T, e.1 ≠ e.2.1)
    (hinj : (T : Set (W × W × W)).InjOn (fun e =>
      line[ℝ, ((φ (1, (e.1 : ℝ²))).1)⁻¹ • (φ (1, (e.1 : ℝ²))).2,
              ((φ (1, (e.2.1 : ℝ²))).1)⁻¹ • (φ (1, (e.2.1 : ℝ²))).2])) :
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
  let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
  obtain ⟨hψ_inj, hψ_line⟩ := projective_map_inj_and_collinear φ hw
  intro e₁ he₁ e₂ he₂ heq
  dsimp only at heq
  apply hinj he₁ he₂
  have h1in : (e₁.1 : ℝ²) ∈ line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] :=
    heq ▸ left_mem_affineSpan_pair ℝ (e₁.1 : ℝ²) (e₁.2.1 : ℝ²)
  have h2in : (e₁.2.1 : ℝ²) ∈ line[ℝ, (e₂.1 : ℝ²), (e₂.2.1 : ℝ²)] :=
    heq ▸ right_mem_affineSpan_pair ℝ (e₁.1 : ℝ²) (e₁.2.1 : ℝ²)
  have hψ1 : ψ (e₁.1 : ℝ²) ∈ line[ℝ, ψ (e₂.1 : ℝ²), ψ (e₂.2.1 : ℝ²)] :=
    hψ_line e₂.1.1 e₂.1.2 e₂.2.1.1 e₂.2.1.2 e₁.1.1 e₁.1.2 h1in
  have hψ2 : ψ (e₁.2.1 : ℝ²) ∈ line[ℝ, ψ (e₂.1 : ℝ²), ψ (e₂.2.1 : ℝ²)] :=
    hψ_line e₂.1.1 e₂.1.2 e₂.2.1.1 e₂.2.1.2 e₁.2.1.1 e₁.2.1.2 h2in
  have hψne : ψ (e₁.1 : ℝ²) ≠ ψ (e₁.2.1 : ℝ²) := fun h =>
    hne e₁ he₁ (Subtype.ext (hψ_inj e₁.1.2 e₁.2.1.2 h))
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hψ1 hψ2 hψne

/-- A line-injective family of pairwise-distinct collinear triples is `ExplicitDisjoint`. -/
lemma explicitDisjoint_of_line_inj {S : Finset ℝ²} {T : Finset (S × S × S)}
    (hinj : (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hcol : ∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint T := by
  refine ⟨?_, ?_, ?_⟩
  · intro x₁ y z x₂ h1 h2
    have hc1 := hcol (x₁, y, z) h1
    have hc2 := hcol (x₂, y, z) h2
    have hyz : (y : ℝ²) ≠ (z : ℝ²) := fun h => hc1.2.2.1 (Subtype.ext h)
    have hl1 : line[ℝ, (y : ℝ²), (z : ℝ²)] = line[ℝ, (x₁ : ℝ²), (y : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) hc1.2.2.2 hyz
    have hl2 : line[ℝ, (y : ℝ²), (z : ℝ²)] = line[ℝ, (x₂ : ℝ²), (y : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) hc2.2.2.2 hyz
    have heq := hinj h1 h2 (hl1.symm.trans hl2)
    exact congrArg Prod.fst heq
  · intro x y₁ z y₂ h1 h2
    have hc1 := hcol (x, y₁, z) h1
    have hc2 := hcol (x, y₂, z) h2
    have hxz : (x : ℝ²) ≠ (z : ℝ²) := fun h => hc1.2.1 (Subtype.ext h)
    have hl1 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y₁ : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hc1.2.2.2 hxz
    have hl2 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y₂ : ℝ²)] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hc2.2.2.2 hxz
    have heq := hinj h1 h2 (hl1.symm.trans hl2)
    exact congrArg (fun e : S × S × S => e.2.1) heq
  · intro x y z₁ z₂ h1 h2
    have heq := hinj h1 h2 rfl
    exact congrArg (fun e : S × S × S => e.2.2) heq

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1.H1 := by
  intro hCurve hLift δ hδ
  obtain ⟨d, η, hη, N₁, hN₁⟩ := hCurve (δ / 2) (by linarith)
  obtain ⟨ρ, hρ, N₂, hN₂⟩ := hLift d η hη
  have h6δ : 0 < 6 * δ := by linarith
  let N0 : ℕ := max N₁ N₂
  obtain ⟨N, hN⟩ := exists_nat_gt ((N0 : ℝ) / Real.sqrt (6 * δ))
  refine ⟨6 * δ * ρ, by positivity, max 1 N, ?_⟩
  intro S hSN hcap hdense
  obtain ⟨W, hWS, hW_sq, A, hA_card, hA_mem, hA_deg⟩ := exists_min_degree_four_core hδ hdense
  have hW_ge : N0 ≤ W.card := by
    have hS_ge_N : (N : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (le_max_right 1 N).trans hSN
    have hsqrt_pos : 0 < Real.sqrt (6 * δ) := Real.sqrt_pos.mpr h6δ
    have hmul : (N0 : ℝ) < Real.sqrt (6 * δ) * (S.card : ℝ) := by
      have h1 : (N0 : ℝ) / Real.sqrt (6 * δ) < (S.card : ℝ) := lt_of_lt_of_le hN hS_ge_N
      rwa [div_lt_iff₀ hsqrt_pos, mul_comm] at h1
    have hsq : (N0 : ℝ) ^ 2 ≤ (W.card : ℝ) ^ 2 := by
      have h2 : (N0 : ℝ) ^ 2 ≤ (Real.sqrt (6 * δ) * (S.card : ℝ)) ^ 2 := by nlinarith
      rw [mul_pow, Real.sq_sqrt h6δ.le] at h2
      exact h2.trans hW_sq
    have hleR : (N0 : ℝ) ≤ (W.card : ℝ) := by nlinarith
    exact_mod_cast hleR
  have hcapW : NonCollinearFor 5 (W : Set ℝ²) := nonCollinearFor_mono hWS hcap
  obtain ⟨F, hFne, hFdeg, B, hBA, hB_card, hB_tri⟩ :=
    hN₁ W ((le_max_left N₁ N₂).trans hW_ge) hcapW A hA_card (fun L hL => (hA_mem L hL).1) hA_deg
  obtain ⟨φ, hw, T, hT_card, hT_inj_ψ, hT_mem, h, s, hs, hT_eq⟩ :=
    hN₂ W ((le_max_right N₁ N₂).trans hW_ge) hcapW F hFne hFdeg B hB_card
      (fun L hL => ⟨(hA_mem L (hBA hL)).1, hB_tri L hL⟩)
  let ψ (x : ℝ²) : ℝ² := ((φ (1, x)).1)⁻¹ • (φ (1, x)).2
  have hT_inj : (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    line_inj_pullback φ hw (fun e he => (hT_mem e he).1) hT_inj_ψ
  let emb (e : W × W × W) : S × S × S :=
    (⟨e.1.1, hWS e.1.2⟩, ⟨e.2.1.1, hWS e.2.1.2⟩, ⟨e.2.2.1, hWS e.2.2.2⟩)
  have hemb_inj : Function.Injective emb := by
    intro e₁ e₂ h
    have h1 := congrArg (fun p : S × S × S => p.1.1) h
    have h2 := congrArg (fun p : S × S × S => p.2.1.1) h
    have h3 := congrArg (fun p : S × S × S => p.2.2.1) h
    exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
  let T' : Finset (S × S × S) := T.image emb
  have hT'_card : 6 * δ * ρ * (S.card : ℝ) ^ 2 ≤ (T'.card : ℝ) := by
    rw [Finset.card_image_of_injective _ hemb_inj]
    calc 6 * δ * ρ * (S.card : ℝ) ^ 2
        = ρ * (6 * δ * (S.card : ℝ) ^ 2) := by ring
      _ ≤ ρ * (W.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hW_sq hρ.le
      _ ≤ (T.card : ℝ) := hT_card
  have hT'_inj : (T' : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp he₂
    exact congrArg emb (hT_inj hu₁ hu₂ heq)
  have hT'_col : ∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h12, h13, h23, _, hmem⟩ := hT_mem u hu
    exact ⟨fun h => h12 (Subtype.ext (congrArg (fun x : S => x.1) h)),
      fun h => h13 (Subtype.ext (congrArg (fun x : S => x.1) h)),
      fun h => h23 (Subtype.ext (congrArg (fun x : S => x.1) h)), hmem⟩
  have hT'_disj : ExplicitDisjoint T' := explicitDisjoint_of_line_inj hT'_inj hT'_col
  have hT'_lines : ∀ e ∈ T', e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e he
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h12, h13, h23, hB, _⟩ := hT_mem u hu
    exact ⟨fun h => h12 (Subtype.ext (congrArg (fun x : S => x.1) h)),
      fun h => h13 (Subtype.ext (congrArg (fun x : S => x.1) h)),
      fun h => h23 (Subtype.ext (congrArg (fun x : S => x.1) h)),
      (hA_mem _ (hBA hB)).2⟩
  let h' (x : ℝ²) : ℝˣ :=
    if hx : x ∈ W then h (ψ x) / Units.mk0 (φ (1, x)).1 (hw x hx) else 1
  let s' (x : ℝ²) : ℝˣ :=
    if hx : x ∈ W then s (ψ x) else Units.mk0 2 (by norm_num)
  have hs' : ∀ x ∈ S, s' x ≠ 1 := by
    intro x _
    dsimp only [s']
    split_ifs with hx
    · exact hs x hx
    · intro heq
      have : (2 : ℝ) = 1 := congrArg Units.val heq
      norm_num at this
  have hpull : ∀ x : W,
      ((h' x.1 : ℝ), (h' x.1 : ℝ) • (x.1 : ℝ²)) =
        φ.symm ((h (ψ x.1) : ℝ), (h (ψ x.1) : ℝ) • ψ x.1) := by
    intro x
    apply φ.injective
    rw [LinearEquiv.apply_symm_apply]
    have hwx : (φ (1, x.1)).1 ≠ 0 := hw x.1 x.2
    have hhx : (h' x.1 : ℝ) = (h (ψ x.1) : ℝ) / (φ (1, x.1)).1 := by
      simp [h', x.2]
    have hvec : ((h' x.1 : ℝ), (h' x.1 : ℝ) • (x.1 : ℝ²)) = (h' x.1 : ℝ) • ((1 : ℝ), x.1) := by
      apply Prod.ext <;> simp
    rw [hvec, map_smul, hhx]
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      exact div_mul_cancel₀ _ hwx
    · simp only [Prod.smul_snd, ψ, smul_smul, div_eq_mul_inv]
  refine ⟨T', hT'_disj, hT'_card, hT'_inj, hT'_lines, h', s', hs', ?_⟩
  dsimp only
  intro e he
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
  have hsu : (s' u.1.1 : ℝ) = (s (ψ u.1.1) : ℝ) := by simp [s', u.1.2]
  change ((h' u.2.2.1 : ℝ), (h' u.2.2.1 : ℝ) • u.2.2.1) =
    (1 - (s' u.1.1 : ℝ)) • ((h' u.1.1 : ℝ), (h' u.1.1 : ℝ) • u.1.1) +
      (s' u.1.1 : ℝ) • ((h' u.2.1.1 : ℝ), (h' u.2.1.1 : ℝ) • u.2.1.1)
  rw [hpull u.2.2, hpull u.1, hpull u.2.1, hsu, ← map_smul, ← map_smul, ← map_add]
  exact congrArg φ.symm (hT_eq u hu)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R4
