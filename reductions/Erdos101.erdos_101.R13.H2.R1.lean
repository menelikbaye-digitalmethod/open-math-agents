import OMAReductions.R_Erdos101_erdos_101_R13

-- Reduction Erdos101.erdos_101.R13.H2.R1 of step Erdos101.erdos_101.R13.H2
-- Credit: @Oceanswave

/-!
# Circular-Polarity Pair-Packing, Hinge Energy, and Dyadic Bucketing (`R13.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R13.H2` (subquadratic sparsity of five-free, minimum-degree
unit dot-product `⟨p, q⟩ = 1` four-regular configurations) into three components:
1. `H1`: Pair-packing conservation `12 * |Q| ≤ |P| * (|P| - 1)`, star degree cap
   `3 * deg_Q(p) ≤ |P| - 1`, exact incidence sum `∑ deg_Q(p) = 4 * |Q|`, and Cauchy-Schwarz
   hinge energy `16 * |Q|^2 ≤ |P| * ∑ deg_Q(p)^2` via `polar_unique_of_two_pts`.
2. `H2`: Dyadic point-degree bucketing extracting a linear-size near-regular subset `W ⊆ P` and
   scale `D ∈ [c * |P|, |P| / 3]` with `D ≤ deg_Q(p) < 2 * D` on `W`.
3. `H3`: Unit dot-product sparsity equipped with pair-packing conservation, hinge energy, and
   the dyadic near-regular bucket `(W, D)`.
-/

namespace OMA.R_Erdos101_erdos_101_R13_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Pair-packing conservation, star degree cap, incidence sum, and Cauchy-Schwarz hinge energy
for four-regular unit dot-product (`⟨p, q⟩ = 1`) configurations `(P, Q)` in `ℝ²`. -/
def H1 : Prop :=
  ∀ P Q : Finset ℝ²,
    (∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) →
    12 * Q.card ≤ P.card * (P.card - 1) ∧
    (∀ p ∈ P, 3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ P.card - 1) ∧
    (∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 * Q.card) ∧
    16 * Q.card ^ 2 ≤ P.card *
      ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ^ 2

/-- Dyadic point-degree bucketing on minimum-degree unit dot-product configurations `(P, Q)`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ P Q : Finset ℝ², N ≤ P.card →
      (∀ p ∈ P, 3 * (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ P.card - 1) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤
        (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card) →
      ∃ W : Finset ℝ², ∃ D : ℕ,
        W ⊆ P ∧ c * (P.card : ℝ) ≤ (W.card : ℝ) ∧
        c * (P.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ P.card ∧
        c * (P.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ p ∈ W,
          D ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ∧
          (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card < 2 * D

/-- Subquadratic unit dot-product sparsity equipped with pair-packing conservation, hinge energy,
and a dyadic near-regular degree bucket `W ⊆ P`. -/
def H3 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ P Q W : Finset ℝ², ∀ D : ℕ, N ≤ P.card →
      (∀ q : ℝ², (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      (∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤
        (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card) →
      12 * Q.card ≤ P.card * (P.card - 1) →
      16 * Q.card ^ 2 ≤ P.card *
        ∑ p ∈ P, (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ^ 2 →
      W ⊆ P → c * (P.card : ℝ) ≤ (W.card : ℝ) →
      c * (P.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ P.card →
      c * (P.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ p ∈ W,
        D ≤ (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card ∧
        (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card < 2 * D) →
      (Q.card : ℝ) < η * (P.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R13.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨c, hc, N1, hbuck⟩ := h2 η hη
  obtain ⟨N2, hsparse⟩ := h3 η c hη hc
  refine ⟨max N1 N2, fun P Q hN hle4 hQ4 hmindeg => ?_⟩
  obtain ⟨hpack, hstar, _, henergy⟩ := h1 P Q hQ4
  obtain ⟨W, D, hWP, hWcard, hDge, hDle, hWD, hWdeg⟩ :=
    hbuck P Q ((le_max_left N1 N2).trans hN) hstar hmindeg
  exact hsparse P Q W D ((le_max_right N1 N2).trans hN) hle4 hQ4 hmindeg hpack henergy
    hWP hWcard hDge hDle hWD hWdeg

end OMA.R_Erdos101_erdos_101_R13_H2_R1
