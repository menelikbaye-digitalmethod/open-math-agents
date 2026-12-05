import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5
import Mathlib

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R3 of step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2
-- Credit: @OjusSinghal

/-!
# Coordinate Duality and Anchored High-Codegree Extraction for Erdos 101 (`R5.H2.R3`)

Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H2` (non-vertical four-partite rainbow
curve capture with uniform linear pencil degree on `W0`) completely to pure coordinate space
`ℝ × ℝ`, eliminating `AffineSubspace ℝ ℝ²`, `linesWithPointsFor 4`, `NonCollinearFor 5`,
`EuclideanSpace ℝ (Fin 2)`, and the ambient point set `S` unconditionally inside `main`, and
splitting the coordinate problem into two orthogonal milestones:

1. `H1` (Anchored linear-codegree extraction in pure coordinates): given pairwise disjoint
   `A0, A1 ⊆ ℝ × ℝ` of size at most `n` and at least `η * n ^ 2` coordinate lines `y = m * x + b`
   meeting each of `A0` and `A1` in a unique point, double counting and Cauchy-Schwarz produce an
   anchor `u₀ ∈ A0` and a linear-size subset `A0' ⊆ A0 \ {u₀}` whose elements each share linearly
   many common `A1`-neighbors with `u₀` along `D`.
2. `H2` (Pure-coordinate anchored high-codegree rainbow curve capture): given four pairwise
   disjoint coordinate sets `A0, A1, A2, A3 ⊆ ℝ × ℝ` with at most four collinear points on every
   line `a * x + b * y = e`, a dense family `D` of lines `y = m * x + b` meeting each class
   uniquely with linear degree on `A0`, and the anchor `(u₀, A0')` from `H1`, some nonzero
   bounded-degree bivariate polynomial vanishes on a linear fraction of `A0`.

Inside `section Helpers` and `main`, we prove unconditionally:
- Exact non-vertical line coordinate representation `q ∈ L ↔ q 1 = m * q 0 + b` via
  `affineSpan ℝ {a, b}` and `AffineMap.lineMap`, together with injectivity of `L ↦ (m, b)`.
- Coordinate translation of `NonCollinearFor 5 (S : Set ℝ²)` to at most four solutions per linear
  equation `a * x + b * y = e` (`a ≠ 0 ∨ b ≠ 0`) on `A0 ∪ A1 ∪ A2 ∪ A3`.
- Exact ambient-set elimination via `4 * η * |S| ≤ |A0 ∪ A1 ∪ A2 ∪ A3| ≤ |S|` and polynomial
  evaluation pullback `eval (fun i => p i) F = eval ![p 0, p 1] F`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R3

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Anchored high-codegree extraction in pure coordinates: any dense family `D` of coordinate lines
`y = m * x + b` meeting disjoint `A0, A1 ⊆ ℝ × ℝ` in unique points yields a base point `u₀ ∈ A0`
and a linear-size subset `A0' ⊆ A0 \ {u₀}` whose points each share linearly many common
`A1`-neighbors with `u₀` along `D`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n →
      ∀ A0 A1 : Finset (ℝ × ℝ), Disjoint A0 A1 →
        A0.card ≤ n → A1.card ≤ n →
        ∀ D : Finset (ℝ × ℝ), η * (n : ℝ) ^ 2 ≤ D.card →
          (∀ l ∈ D,
            (A0.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 ∧
            (A1.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1) →
          ∃ u₀ ∈ A0, ∃ A0' ⊆ A0,
            δ * (n : ℝ) ≤ A0'.card ∧
            (∀ v ∈ A0', v ≠ u₀) ∧
            (∀ v ∈ A0', δ * (n : ℝ) ≤
              (A1.filter fun q =>
                (∃ l ∈ D, u₀.2 = l.1 * u₀.1 + l.2 ∧ q.2 = l.1 * q.1 + l.2) ∧
                (∃ l ∈ D, v.2 = l.1 * v.1 + l.2 ∧ q.2 = l.1 * q.1 + l.2)).card)

/-- Pure-coordinate anchored high-codegree four-partite rainbow curve capture: eliminates
`AffineSubspace`, `linesWithPointsFor`, `NonCollinearFor`, `EuclideanSpace`, and ambient `S`. -/
def H2 : Prop :=
  ∀ η δ : ℝ, 0 < η → 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ A0 A1 A2 A3 : Finset (ℝ × ℝ),
      Disjoint A0 A1 → Disjoint A0 A2 → Disjoint A0 A3 →
      Disjoint A1 A2 → Disjoint A1 A3 → Disjoint A2 A3 →
      N ≤ (A0 ∪ A1 ∪ A2 ∪ A3).card →
      (∀ a b e : ℝ, (a ≠ 0 ∨ b ≠ 0) →
        ((A0 ∪ A1 ∪ A2 ∪ A3).filter fun p => a * p.1 + b * p.2 = e).card ≤ 4) →
      η * (A0 ∪ A1 ∪ A2 ∪ A3).card ≤ A0.card →
      η * (A0 ∪ A1 ∪ A2 ∪ A3).card ≤ A1.card →
      η * (A0 ∪ A1 ∪ A2 ∪ A3).card ≤ A2.card →
      η * (A0 ∪ A1 ∪ A2 ∪ A3).card ≤ A3.card →
      ∀ D : Finset (ℝ × ℝ), η * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ^ 2 ≤ D.card →
        (∀ l ∈ D,
          (A0.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 ∧
          (A1.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 ∧
          (A2.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 ∧
          (A3.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1) →
        (∀ p ∈ A0, η * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ≤
          (D.filter fun l => p.2 = l.1 * p.1 + l.2).card) →
        ∀ u₀ ∈ A0, ∀ A0' ⊆ A0,
          δ * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ≤ A0'.card →
          (∀ v ∈ A0', v ≠ u₀) →
          (∀ v ∈ A0', δ * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ≤
            (A1.filter fun q =>
              (∃ l ∈ D, u₀.2 = l.1 * u₀.1 + l.2 ∧ q.2 = l.1 * q.1 + l.2) ∧
              (∃ l ∈ D, v.2 = l.1 * v.1 + l.2 ∧ q.2 = l.1 * q.1 + l.2)).card) →
          ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
            c * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ≤
              (A0.filter fun p => eval ![p.1, p.2] F = 0).card

section Helpers

private lemma toCoord_injective : Function.Injective (fun p : ℝ² => (p 0, p 1)) := by
  intro p q h
  have h0 : p 0 = q 0 := congrArg Prod.fst h
  have h1 : p 1 = q 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma eval_eq_vec {p : ℝ²} (F : MvPolynomial (Fin 2) ℝ) :
    eval (fun i => p i) F = eval ![p 0, p 1] F := by
  have h : (fun i : Fin 2 => p i) = ![p 0, p 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

private lemma mem_affineSpan_pair_iff_slope {a b q : ℝ²} (h0 : a 0 ≠ b 0) :
    let m := (b 1 - a 1) / (b 0 - a 0)
    let c := a 1 - m * a 0
    q ∈ affineSpan ℝ ({a, b} : Set ℝ²) ↔ q 1 = m * q 0 + c := by
  intro m c
  have hne : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr h0.symm
  constructor
  · intro hq
    have ha : a ∈ affineSpan ℝ ({a, b} : Set ℝ²) := subset_affineSpan ℝ _ (by simp)
    have hdir : q -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
      AffineSubspace.vsub_mem_direction hq ha
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hdir
    obtain ⟨t, ht⟩ := hdir
    have h0eq : t * (a 0 - b 0) = q 0 - a 0 := by
      have := congrArg (fun v : ℝ² => v 0) ht
      simpa [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
    have h1eq : t * (a 1 - b 1) = q 1 - a 1 := by
      have := congrArg (fun v : ℝ² => v 1) ht
      simpa [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using this
    have hcross : (q 1 - a 1) * (b 0 - a 0) = (b 1 - a 1) * (q 0 - a 0) := by
      calc
        (q 1 - a 1) * (b 0 - a 0) = -(t * (a 1 - b 1) * (a 0 - b 0)) := by
          rw [← h1eq]; ring
        _ = (b 1 - a 1) * (t * (a 0 - b 0)) := by ring
        _ = (b 1 - a 1) * (q 0 - a 0) := by rw [h0eq]
    dsimp only [m, c]
    field_simp [hne]
    linarith
  · intro hq
    have hmem := AffineMap.lineMap_mem_affineSpan_pair ((q 0 - a 0) / (b 0 - a 0)) a b
    have heq : AffineMap.lineMap a b ((q 0 - a 0) / (b 0 - a 0)) = q := by
      ext i
      fin_cases i
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.isValue]
        change (1 - (q 0 - a 0) / (b 0 - a 0)) * a 0 + (q 0 - a 0) / (b 0 - a 0) * b 0 = q 0
        field_simp [hne]
        ring
      · simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.isValue]
        change (1 - (q 0 - a 0) / (b 0 - a 0)) * a 1 + (q 0 - a 0) / (b 0 - a 0) * b 1 = q 1
        dsimp only [m, c] at hq
        rw [hq]
        field_simp [hne]
        ring
    rwa [heq] at hmem

private lemma exists_slope_intercept {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hnonv : ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) :
    ∃ l : ℝ × ℝ, ∀ q : ℝ², q ∈ L ↔ q 1 = l.1 * q 0 + l.2 := by
  obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := hL
  have haL : a ∈ affineSpan ℝ ({a, b} : Set ℝ²) := subset_affineSpan ℝ _ (by simp)
  have hbL : b ∈ affineSpan ℝ ({a, b} : Set ℝ²) := subset_affineSpan ℝ _ (by simp)
  have h0 : a 0 ≠ b 0 := hnonv a ha b hb haL hbL hab
  exact ⟨((b 1 - a 1) / (b 0 - a 0), a 1 - (b 1 - a 1) / (b 0 - a 0) * a 0),
    fun q => mem_affineSpan_pair_iff_slope h0⟩

private lemma line_eq_of_slope_eq {L₁ L₂ : AffineSubspace ℝ ℝ²} {l : ℝ × ℝ}
    (h₁ : ∀ q : ℝ², q ∈ L₁ ↔ q 1 = l.1 * q 0 + l.2)
    (h₂ : ∀ q : ℝ², q ∈ L₂ ↔ q 1 = l.1 * q 0 + l.2) : L₁ = L₂ := by
  ext q
  exact (h₁ q).trans (h₂ q).symm

private lemma collinear_of_linear_eq {a b e : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {U : Set ℝ²}
    (hU : ∀ p ∈ U, a * p 0 + b * p 1 = e) : Collinear ℝ U := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  rcases hab with ha | hb
  · refine ⟨!₂[e / a, 0], !₂[-b / a, 1], fun p hp => ⟨p 1, ?_⟩⟩
    have h := hU p hp
    ext i
    fin_cases i
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue]
      change p 0 = p 1 * (-b / a) + e / a
      field_simp [ha]
      linarith
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue]
      change p 1 = p 1 * 1 + 0
      ring
  · refine ⟨!₂[0, e / b], !₂[1, -a / b], fun p hp => ⟨p 0, ?_⟩⟩
    have h := hU p hp
    ext i
    fin_cases i
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue]
      change p 0 = p 0 * 1 + 0
      ring
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue]
      change p 1 = p 0 * (-a / b) + e / b
      field_simp [hb]
      linarith

private lemma coord_filter_le_four {S T : Finset ℝ²} (hTS : T ⊆ S)
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) {a b e : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ((T.image fun p => (p 0, p 1)).filter fun q => a * q.1 + b * q.2 = e).card ≤ 4 := by
  by_contra hgt
  have h5 : 5 ≤ ((T.image fun p => (p 0, p 1)).filter fun q => a * q.1 + b * q.2 = e).card := by
    omega
  have hfilt : (T.image fun p => (p 0, p 1)).filter (fun q => a * q.1 + b * q.2 = e) =
      (T.filter fun p => a * p 0 + b * p 1 = e).image (fun p => (p 0, p 1)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hpT, rfl⟩, heq⟩
      exact ⟨p, ⟨hpT, heq⟩, rfl⟩
    · rintro ⟨p, ⟨hpT, heq⟩, rfl⟩
      exact ⟨⟨p, hpT, rfl⟩, heq⟩
  rw [hfilt, Finset.card_image_of_injective _ toCoord_injective] at h5
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h5
  have hUS : (U : Set ℝ²) ⊆ (S : Set ℝ²) := by
    intro p hp
    exact hTS (Finset.mem_filter.mp (hUsub hp)).1
  have hUcol : Collinear ℝ (U : Set ℝ²) :=
    collinear_of_linear_eq hab fun p hp => (Finset.mem_filter.mp (hUsub hp)).2
  have hUncard : (U : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hUcard
  exact hnc (U : Set ℝ²) hUS U.finite_toSet hUncard hUcol

private lemma filter_image_card_eq {W : Finset ℝ²} {P : ℝ² → Prop} {Q : ℝ × ℝ → Prop}
    (hPQ : ∀ p ∈ W, P p ↔ Q (p 0, p 1)) :
    ((W.image fun p => (p 0, p 1)).filter Q).card = (W.filter P).card := by
  have heq : (W.image fun p => (p 0, p 1)).filter Q =
      (W.filter P).image (fun p => (p 0, p 1)) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hpW, rfl⟩, hQ⟩
      exact ⟨p, ⟨hpW, (hPQ p hpW).mpr hQ⟩, rfl⟩
    · rintro ⟨p, ⟨hpW, hP⟩, rfl⟩
      exact ⟨⟨p, hpW, rfl⟩, (hPQ p hpW).mp hP⟩
  rw [heq, Finset.card_image_of_injective _ toCoord_injective]

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H2 := by
  intro hcodeg hcap η hη
  obtain ⟨δ, hδ, N₁, hN₁⟩ := hcodeg η hη
  obtain ⟨d, c', hc', N₂, hN₂⟩ := hcap η δ hη hδ
  let c : ℝ := c' * (4 * η)
  have hc : 0 < c := by positivity
  let N : ℕ := max 1 (Nat.ceil ((max N₁ N₂ : ℝ) / (4 * η)))
  refine ⟨d, c, hc, N, ?_⟩
  intro S W0 W1 W2 W3 hSN h0 h1 h2 h3 hd01 hd02 hd03 hd12 hd13 hd23 hnc
    hW0 hW1 hW2 hW3 B' hB' hBr hnonv hdeg0
  let toCoord : ℝ² → ℝ × ℝ := fun p => (p 0, p 1)
  let A0 : Finset (ℝ × ℝ) := W0.image toCoord
  let A1 : Finset (ℝ × ℝ) := W1.image toCoord
  let A2 : Finset (ℝ × ℝ) := W2.image toCoord
  let A3 : Finset (ℝ × ℝ) := W3.image toCoord
  have hA0card : A0.card = W0.card := Finset.card_image_of_injective W0 toCoord_injective
  have hA1card : A1.card = W1.card := Finset.card_image_of_injective W1 toCoord_injective
  have hA2card : A2.card = W2.card := Finset.card_image_of_injective W2 toCoord_injective
  have hA3card : A3.card = W3.card := Finset.card_image_of_injective W3 toCoord_injective
  have hdisj : ∀ {X Y : Finset ℝ²}, Disjoint X Y →
      Disjoint (X.image toCoord) (Y.image toCoord) := by
    intro X Y hXY
    rw [Finset.disjoint_left]
    intro q hqX hqY
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hqX
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hqY
    have := toCoord_injective hxy
    subst this
    exact Finset.disjoint_left.mp hXY hx hy
  have hDA01 : Disjoint A0 A1 := hdisj hd01
  have hDA02 : Disjoint A0 A2 := hdisj hd02
  have hDA03 : Disjoint A0 A3 := hdisj hd03
  have hDA12 : Disjoint A1 A2 := hdisj hd12
  have hDA13 : Disjoint A1 A3 := hdisj hd13
  have hDA23 : Disjoint A2 A3 := hdisj hd23
  let W : Finset ℝ² := W0 ∪ W1 ∪ W2 ∪ W3
  have hWS : W ⊆ S := Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3
  have hUeq : A0 ∪ A1 ∪ A2 ∪ A3 = W.image toCoord := by
    simp only [A0, A1, A2, A3, W, Finset.image_union]
  have hUcard : (A0 ∪ A1 ∪ A2 ∪ A3).card = W.card := by
    rw [hUeq, Finset.card_image_of_injective W toCoord_injective]
  have hWcard_eq : W.card = W0.card + W1.card + W2.card + W3.card := by
    have h012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    have h0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
    dsimp only [W]
    rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
      Finset.card_union_of_disjoint hd01]
  have hUleS : ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ≤ (S.card : ℝ) := by
    rw [hUcard]
    exact_mod_cast Finset.card_le_card hWS
  have hUge4 : 4 * η * (S.card : ℝ) ≤ ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) := by
    rw [hUcard, hWcard_eq]
    push_cast
    linarith
  have hUgeNmax : max N₁ N₂ ≤ (A0 ∪ A1 ∪ A2 ∪ A3).card := by
    have h4η : 0 < 4 * η := by linarith
    have hceil : (max N₁ N₂ : ℝ) / (4 * η) ≤ (N : ℝ) := by
      have h1 : (max N₁ N₂ : ℝ) / (4 * η) ≤ (Nat.ceil ((max N₁ N₂ : ℝ) / (4 * η)) : ℝ) :=
        Nat.le_ceil _
      have h2 : Nat.ceil ((max N₁ N₂ : ℝ) / (4 * η)) ≤ N := le_max_right _ _
      exact h1.trans (by exact_mod_cast h2)
    have hSge : (max N₁ N₂ : ℝ) / (4 * η) ≤ (S.card : ℝ) := hceil.trans (by exact_mod_cast hSN)
    have hmul : (max N₁ N₂ : ℝ) ≤ 4 * η * (S.card : ℝ) := by
      have := (div_le_iff₀ h4η).mp hSge
      linarith
    have hreal : (max N₁ N₂ : ℝ) ≤ ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) := hmul.trans hUge4
    exact_mod_cast hreal
  have hUN1 : N₁ ≤ (A0 ∪ A1 ∪ A2 ∪ A3).card := (le_max_left _ _).trans hUgeNmax
  have hUN2 : N₂ ≤ (A0 ∪ A1 ∪ A2 ∪ A3).card := (le_max_right _ _).trans hUgeNmax
  let toLine : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : ∃ l : ℝ × ℝ, ∀ q : ℝ², q ∈ L ↔ q 1 = l.1 * q 0 + l.2 then h.choose else (0, 0)
  have htoLine : ∀ L ∈ B', ∀ q : ℝ², q ∈ L ↔ q 1 = (toLine L).1 * q 0 + (toLine L).2 := by
    intro L hL
    have hex := exists_slope_intercept (hBr L hL).1 (hnonv L hL)
    dsimp only [toLine]
    rw [dif_pos hex]
    exact hex.choose_spec
  have hinjLine : Set.InjOn toLine (B' : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    apply line_eq_of_slope_eq (htoLine L₁ hL₁)
    intro q
    rw [heq]
    exact htoLine L₂ hL₂ q
  let D : Finset (ℝ × ℝ) := B'.image toLine
  have hDcard_eq : D.card = B'.card := Finset.card_image_of_injOn hinjLine
  have hDcard : η * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ^ 2 ≤ (D.card : ℝ) := by
    rw [hDcard_eq]
    have hUnn : (0 : ℝ) ≤ ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) := Nat.cast_nonneg _
    have hsq : ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hDuniq : ∀ l ∈ D,
      (A0.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 ∧
      (A1.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 ∧
      (A2.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 ∧
      (A3.filter fun p => p.2 = l.1 * p.1 + l.2).card = 1 := by
    intro l hl
    obtain ⟨L, hLB, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨_, hw0, hw1, hw2, hw3⟩ := hBr L hLB
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [filter_image_card_eq (fun p _ => htoLine L hLB p)]; exact hw0
    · rw [filter_image_card_eq (fun p _ => htoLine L hLB p)]; exact hw1
    · rw [filter_image_card_eq (fun p _ => htoLine L hLB p)]; exact hw2
    · rw [filter_image_card_eq (fun p _ => htoLine L hLB p)]; exact hw3
  have hA0leU : A0.card ≤ (A0 ∪ A1 ∪ A2 ∪ A3).card :=
    Finset.card_le_card (Finset.subset_union_left.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  have hA1leU : A1.card ≤ (A0 ∪ A1 ∪ A2 ∪ A3).card :=
    Finset.card_le_card (Finset.subset_union_right.trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨u₀, hu₀, A0', hA0'sub, hA0'card, hne, hcod⟩ :=
    hN₁ (A0 ∪ A1 ∪ A2 ∪ A3).card hUN1 A0 A1 hDA01 hA0leU hA1leU D hDcard
      (fun l hl => ⟨(hDuniq l hl).1, (hDuniq l hl).2.1⟩)
  have hnc_coord : ∀ a b e : ℝ, (a ≠ 0 ∨ b ≠ 0) →
      ((A0 ∪ A1 ∪ A2 ∪ A3).filter fun p => a * p.1 + b * p.2 = e).card ≤ 4 := by
    intro a b e hab
    rw [hUeq]
    exact coord_filter_le_four hWS hnc hab
  have hdegA0 : ∀ p ∈ A0, η * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) ≤
      (D.filter fun l => p.2 = l.1 * p.1 + l.2).card := by
    intro q hq
    obtain ⟨p, hpW0, rfl⟩ := Finset.mem_image.mp hq
    have hfiltD : D.filter (fun l => p 1 = l.1 * p 0 + l.2) =
        (B'.filter fun L => p ∈ L).image toLine := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_image, D]
      constructor
      · rintro ⟨⟨L, hLB, rfl⟩, heq⟩
        exact ⟨L, ⟨hLB, (htoLine L hLB p).mpr heq⟩, rfl⟩
      · rintro ⟨L, ⟨hLB, hpL⟩, rfl⟩
        exact ⟨⟨L, hLB, rfl⟩, (htoLine L hLB p).mp hpL⟩
    rw [hfiltD, Finset.card_image_of_injOn (hinjLine.mono (Finset.filter_subset _ _))]
    have hd := hdeg0 p hpW0
    nlinarith
  obtain ⟨F, hFne, hFdeg, hFcnt⟩ :=
    hN₂ A0 A1 A2 A3 hDA01 hDA02 hDA03 hDA12 hDA13 hDA23 hUN2 hnc_coord
      (by rw [hA0card]; nlinarith)
      (by rw [hA1card]; nlinarith)
      (by rw [hA2card]; nlinarith)
      (by rw [hA3card]; nlinarith)
      D hDcard hDuniq hdegA0 u₀ hu₀ A0' hA0'sub hA0'card hne hcod
  refine ⟨F, hFne, hFdeg, ?_⟩
  have hcntEq : (A0.filter fun q => eval ![q.1, q.2] F = 0).card =
      (W0.filter fun p => eval (fun i => p i) F = 0).card :=
    filter_image_card_eq fun p _ => by rw [eval_eq_vec]
  rw [← hcntEq]
  have hcs : c * (S.card : ℝ) ≤ c' * ((A0 ∪ A1 ∪ A2 ∪ A3).card : ℝ) := by
    dsimp only [c]
    nlinarith
  exact hcs.trans hFcnt

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R3
