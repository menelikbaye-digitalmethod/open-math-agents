import OMAReductions.R_Erdos101_erdos_101_R11

-- Reduction Erdos101.erdos_101.R11.H2.R1 of step Erdos101.erdos_101.R11.H2
-- Credit: @Oceanswave

/-!
# Complex Collinear-Quadruple Pair-Packing, Hinge Energy, and Dyadic Bucketing (`R11.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R11.H2` (subquadratic sparsity of five-free complex
collinear-quadruple configurations with real cross-ratios) into three components:
1. `H1`: Pair-packing conservation `12 * |Q| ≤ |Z| * (|Z| - 1)`, star degree cap
   `3 * deg_Q(z) ≤ |Z| - 1`, exact incidence sum `∑ deg_Q(z) = 4 * |Q|`, and Cauchy-Schwarz
   hinge energy `16 * |Q|^2 ≤ |Z| * ∑ deg_Q(z)^2` via `complex_quad_unique_of_two_pts`.
2. `H2`: Dyadic point-degree bucketing extracting a linear-size near-regular subset `W ⊆ Z` and
   scale `D ∈ [c * |Z|, |Z| / 3]` with `D ≤ deg_Q(z) < 2 * D` on `W`.
3. `H3`: Complex collinear-quadruple sparsity equipped with pair-packing conservation,
   Cauchy-Schwarz hinge energy, and the dyadic near-regular bucket `(W, D)`.
-/

namespace OMA.R_Erdos101_erdos_101_R11_H2_R1

open scoped Classical

/-- Pair-packing conservation, star degree cap, incidence sum, and Cauchy-Schwarz hinge energy
for five-free complex collinear-quadruple families `Q` in `Z ⊆ ℂ`. -/
def H1 : Prop :=
  ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)),
    (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
      ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
    (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) →
    12 * Q.card ≤ Z.card * (Z.card - 1) ∧
    (∀ z ∈ Z, 3 * (Q.filter (fun F => z ∈ F)).card ≤ Z.card - 1) ∧
    (∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card = 4 * Q.card) ∧
    16 * Q.card ^ 2 ≤ Z.card *
      ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card ^ 2

/-- Dyadic point-degree bucketing for minimum-degree complex collinear-quadruple configurations. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)), N ≤ Z.card →
      (∀ z ∈ Z, 3 * (Q.filter (fun F => z ∈ F)).card ≤ Z.card - 1) →
      (∀ z ∈ Z, η * (Z.card : ℝ) ≤ (Q.filter (fun F => z ∈ F)).card) →
      ∃ W : Finset ℂ, ∃ D : ℕ,
        W ⊆ Z ∧ c * (Z.card : ℝ) ≤ (W.card : ℝ) ∧
        c * (Z.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ Z.card ∧
        c * (Z.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ z ∈ W,
          D ≤ (Q.filter (fun F => z ∈ F)).card ∧
          (Q.filter (fun F => z ∈ F)).card < 2 * D

/-- Complex collinear-quadruple sparsity equipped with pair-packing conservation, hinge energy,
and a dyadic near-regular degree bucket `W ⊆ Z`. -/
def H3 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ (Z : Finset ℂ) (Q : Finset (Finset ℂ)) (W : Finset ℂ) (D : ℕ), N ≤ Z.card →
      (∀ F : Finset ℂ, F ⊆ Z → F.card = 5 →
        ¬ (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0)) →
      (∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0) ∧
        ∀ z0 ∈ F, ∀ z1 ∈ F, ∀ z2 ∈ F, ∀ z3 ∈ F,
          z0 ≠ z1 → z0 ≠ z2 → z0 ≠ z3 → z1 ≠ z2 → z1 ≠ z3 → z2 ≠ z3 →
          let cr : ℂ := ((z2 - z0) * (z3 - z1)) / ((z2 - z1) * (z3 - z0))
          cr.im = 0 ∧ cr ≠ 0 ∧ cr ≠ 1) →
      (∀ z ∈ Z, η * (Z.card : ℝ) ≤ (Q.filter (fun F => z ∈ F)).card) →
      12 * Q.card ≤ Z.card * (Z.card - 1) →
      16 * Q.card ^ 2 ≤ Z.card * ∑ z ∈ Z, (Q.filter (fun F => z ∈ F)).card ^ 2 →
      W ⊆ Z → c * (Z.card : ℝ) ≤ (W.card : ℝ) →
      c * (Z.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ Z.card →
      c * (Z.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ z ∈ W, D ≤ (Q.filter (fun F => z ∈ F)).card ∧ (Q.filter (fun F => z ∈ F)).card < 2 * D) →
      (Q.card : ℝ) < η * (Z.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R11.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨c, hc, N1, hbuck⟩ := h2 η hη
  obtain ⟨N2, hsparse⟩ := h3 η c hη hc
  refine ⟨max N1 N2, fun Z Q hN h5 hQ hmindeg => ?_⟩
  have hQ3 : ∀ F ∈ Q, F ⊆ Z ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b - a) * starRingEnd ℂ (c - a)).im = 0 :=
    fun F hF => ⟨(hQ F hF).1, (hQ F hF).2.1, (hQ F hF).2.2.1⟩
  obtain ⟨hpack, hstar, _, henergy⟩ := h1 Z Q h5 hQ3
  obtain ⟨W, D, hWZ, hWcard, hDge, hDle, hWD, hWdeg⟩ :=
    hbuck Z Q ((le_max_left N1 N2).trans hN) hstar hmindeg
  exact hsparse Z Q W D ((le_max_right N1 N2).trans hN) h5 hQ hmindeg hpack henergy
    hWZ hWcard hDge hDle hWD hWdeg

end OMA.R_Erdos101_erdos_101_R11_H2_R1
