import OMAReductions.R_Erdos101_erdos_101_R1_H1_R6

/-!
# Degree-two unisolvent six-anchor conic-free and four-noncollinear reduction

We specialize the interpolation degree in `OMA.R_Erdos101_erdos_101_R1_H1_R6.H2`
to `d = 2` (planar conics, `finrank = 6`) and extract the unconditional algebraic
and incidence geometry of a degree-two unisolvent anchor configuration `B ⊆ T`.

Unconditionally, we prove:
1. `linear_poly_of_collinear`: every collinear subset of `ℝ²` lies in the zero
   locus of a nonzero linear polynomial `L : MvPolynomial (Fin 2) ℝ` of total
   degree at most `1`.
2. `unisolvent_deg2_nonCollinearFor_four`: any six-element subset `B ⊆ ℝ²` that
   determines all bivariate polynomials of total degree at most `2` (conic-free)
   is strictly four-noncollinear (`NonCollinearFor 4 (B : Set ℝ²)`) — if four
   points of `B` were collinear on a line `L₁`, the remaining two points would
   lie on a line `L₂`, and the nonzero conic `L₁ * L₂` would vanish on all of `B`.

The reduction splits `OMA.R_Erdos101_erdos_101_R1_H1_R6.H2` into:
- `H1`: Extracting from any degree-two unisolvent anchor list `as` and its common
  four-point-line neighborhood `W` a six-element conic-free, four-noncollinear
  anchor set `B ⊆ T` disjoint from `W` with `|W| ≥ δ * |S|`.
- `H2`: Bounded-degree algebraic curve capture for a five-free configuration
  containing a conic-free, four-noncollinear six-anchor set `B ⊆ T` sharing a
  linear-sized common four-point-line neighborhood `W ⊆ S`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Degree-two unisolvent six-anchor extraction: from any list `as` of length
`Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ 2)` determining all degree-2
polynomials and sharing a linear-sized common four-point-line neighborhood `W`,
produce a six-element conic-free, four-noncollinear anchor set `B ⊆ T` disjoint
from `W` with `δ * |S| ≤ |W|` such that every `w ∈ W` is joined to all six
anchors of `B` by four-point lines of `S`. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ δ : ℝ, 0 < δ ∧
    ∀ S T : Finset ℝ², T ⊆ S →
      ∀ as : List ℝ², as.length = Module.finrank ℝ (restrictTotalDegree (Fin 2) ℝ 2) →
        (∀ a ∈ as, a ∈ T) →
        (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
          (∀ a ∈ as, eval (fun i => a i) F = 0) → F = 0) →
        ∀ W : Finset ℝ², W ⊆ S →
          S.card ≤ (2 * k) * (4 * k) ^ as.length * W.card →
          (∀ a ∈ as, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
          ∃ B : Finset ℝ², B ⊆ T ∧ B.card = 6 ∧ Disjoint B W ∧
            NonCollinearFor 4 (B : Set ℝ²) ∧
            (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
              (∀ a ∈ B, eval (fun i => a i) F = 0) → F = 0) ∧
            δ * (S.card : ℝ) ≤ (W.card : ℝ) ∧
            (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²))

/-- Six-anchor conic-free and four-noncollinear common-neighbor algebraic capture:
given a large five-free set `S`, dense `T ⊆ S` of linear four-point-line degree,
a six-element conic-free four-noncollinear anchor set `B ⊆ T`, and a linear-sized
common four-point-line neighborhood `W ⊆ S` disjoint from `B`, linearly many
points of `T` lie on a nonzero bounded-degree algebraic curve. -/
def H2 : Prop :=
  ∀ τ δ : ℝ, 0 < τ → 0 < δ → ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * (S.card : ℝ) ≤ (T.card : ℝ) →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.card : ℝ) ≤ (A.card : ℝ) ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ B W : Finset ℝ², B ⊆ T → B.card = 6 → W ⊆ S → Disjoint B W →
        NonCollinearFor 4 (B : Set ℝ²) →
        (∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
          (∀ a ∈ B, eval (fun i => a i) F = 0) → F = 0) →
        δ * (S.card : ℝ) ≤ (W.card : ℝ) →
        (∀ a ∈ B, ∀ w ∈ W, a ≠ w ∧ line[ℝ, a, w] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ e ∧
          c * (S.card : ℝ) ≤ (T.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Every collinear subset of `ℝ²` lies in the zero locus of a nonzero linear
bivariate polynomial of total degree at most `1`. -/
theorem linear_poly_of_collinear {A : Set ℝ²} (hcol : Collinear ℝ A) :
    ∃ L : MvPolynomial (Fin 2) ℝ, L ≠ 0 ∧ L.totalDegree ≤ 1 ∧
      ∀ p ∈ A, eval (fun i => p i) L = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p0, v, hp0⟩ := hcol
  by_cases hv : v = 0
  · refine ⟨X (0 : Fin 2) - C (p0 0), ?_, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (eval (fun i : Fin 2 => if i = 0 then p0 0 + 1 else 0)) h0
      simp at h1
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> simp
    · intro p hp
      obtain ⟨r, rfl⟩ := hp0 p hp
      simp [hv]
  · let L : MvPolynomial (Fin 2) ℝ :=
      C (-v 1) * X (0 : Fin 2) + C (v 0) * X (1 : Fin 2) + C (v 1 * p0 0 - v 0 * p0 1)
    have hvne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> [exact h.1; exact h.2]
    have hLne : L ≠ 0 := by
      intro h0
      have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
        rcases hvne with h0' | h1'
        · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0') (sq_nonneg _)
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
      let q : Fin 2 → ℝ := ![p0 0 - v 1, p0 1 + v 0]
      have hq := congrArg (eval q) h0
      simp only [L, map_add, map_mul, map_zero, eval_C, eval_X, q, Matrix.cons_val_zero,
        Matrix.cons_val_one] at hq
      nlinarith
    have hLdeg : L.totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by simp)
      · exact (totalDegree_mul _ _).trans (by simp)
    refine ⟨L, hLne, hLdeg, ?_⟩
    intro p hp
    obtain ⟨r, rfl⟩ := hp0 p hp
    simp only [L, map_add, map_mul, eval_C, eval_X, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring

/-- Any six-element conic-free subset `B ⊆ ℝ²` is strictly four-noncollinear:
if four points of `B` lay on a line `L₁`, the remaining two would lie on a line
`L₂`, and the nonzero conic `L₁ * L₂` would vanish on all of `B`. -/
theorem unisolvent_deg2_nonCollinearFor_four {B : Finset ℝ²} (hBcard : B.card = 6)
    (huni : ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ 2 →
      (∀ a ∈ B, eval (fun i => a i) F = 0) → F = 0) :
    NonCollinearFor 4 (B : Set ℝ²) := by
  intro A hAB hAfin hAcard hAcol
  let Af : Finset ℝ² := hAfin.toFinset
  have hAf_sub : Af ⊆ B := fun x hx => hAB ((Set.Finite.mem_toFinset hAfin).mp hx)
  have hAf_card : Af.card = 4 := by
    rw [← Set.ncard_eq_toFinset_card A hAfin]
    exact hAcard
  let R : Finset ℝ² := B \ Af
  have hR_card : R.card = 2 := by
    have h1 : R.card + Af.card = B.card := by
      rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hAf_sub]
    omega
  have hR_col : Collinear ℝ (R : Set ℝ²) := by
    obtain ⟨u, w, huw, hReq⟩ := Finset.card_eq_two.mp hR_card
    have hcoe : (R : Set ℝ²) = {u, w} := by rw [hReq]; simp
    rw [hcoe]
    exact collinear_pair ℝ u w
  obtain ⟨L1, hL1ne, hL1deg, hL1zero⟩ := linear_poly_of_collinear hAcol
  obtain ⟨L2, hL2ne, hL2deg, hL2zero⟩ := linear_poly_of_collinear hR_col
  have hFne : L1 * L2 ≠ 0 := mul_ne_zero hL1ne hL2ne
  have hFdeg : (L1 * L2).totalDegree ≤ 2 :=
    (totalDegree_mul L1 L2).trans (by omega)
  have hFzero : ∀ a ∈ B, eval (fun i => a i) (L1 * L2) = 0 := by
    intro a haB
    rw [map_mul]
    by_cases haA : a ∈ Af
    · rw [hL1zero a ((Set.Finite.mem_toFinset hAfin).mp haA), zero_mul]
    · rw [hL2zero a (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨haB, haA⟩)), mul_zero]
  exact hFne (huni (L1 * L2) hFdeg hFzero)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R6.H2 := by
  intro h1 h2 τ hτ k hk
  obtain ⟨δ, hδ, hextr⟩ := h1 k hk
  obtain ⟨e, c, hc, N, hcap⟩ := h2 τ δ hτ hδ
  refine ⟨2, e, c, hc, N, ?_⟩
  intro S T hN hTS hSnc hTcard hTstars hanch
  obtain ⟨as, hasLen, hasT, hasUni, W, hWS, hWcard, hWlines⟩ := hanch
  obtain ⟨B, hBT, hB6, hBW, hBnc, hBuni, hWδ, hBlines⟩ :=
    hextr S T hTS as hasLen hasT hasUni W hWS hWcard hWlines
  exact hcap S T hN hTS hSnc hTcard hTstars B W hBT hB6 hWS hBW hBnc hBuni hWδ hBlines

end OMA.R_Erdos101_erdos_101_R1_H1_R6_H2_R1
