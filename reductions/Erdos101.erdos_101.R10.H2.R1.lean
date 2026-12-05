import OMAReductions.R_Erdos101_erdos_101_R10

-- Reduction Erdos101.erdos_101.R10.H2.R1 of step Erdos101.erdos_101.R10.H2
-- Credit: @Oceanswave

/-!
# Spherical Pair-Packing Conservation, Hinge Energy, and Dyadic Degree Bucketing (`R10.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R10.H2` (subquadratic sparsity of minimum-degree canonical
four-point North-Pole circles on the punctured sphere `S² \ {N}`) into three parts:
1. `H1`: Spherical pair-packing conservation `12 * |C| ≤ |U| * (|U| - 1)`, star degree cap
   `3 * deg_C(u) ≤ |U| - 1`, exact incidence double-counting `∑ deg_C(u) = 4 * |C|`, and
   Cauchy-Schwarz hinge energy `16 * |C|^2 ≤ |U| * ∑ deg_C(u)^2`.
2. `H2`: Dyadic point-degree bucketing extracting a linear-size near-regular subset `W ⊆ U` and
   scale `D ∈ [c * |U|, |U| / 3]` with `D ≤ deg_C(u) < 2 * D` on `W`.
3. `H3`: Spherical four-point North-Pole circle sparsity equipped with pair-packing conservation,
   Cauchy-Schwarz hinge energy, and the dyadic near-regular bucket `(W, D)`.
-/

namespace OMA.R_Erdos101_erdos_101_R10_H2_R1

open scoped Classical

/-- Pair-packing conservation, star degree cap, incidence sum, and Cauchy-Schwarz hinge energy
for canonical four-point North-Pole circles on `S² \ {N}`. -/
def H1 : Prop :=
  ∀ U C : Finset (Fin 3 → ℝ),
    (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
    (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
      (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
    12 * C.card ≤ U.card * (U.card - 1) ∧
    (∀ u ∈ U, 3 * (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ U.card - 1) ∧
    (∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4 * C.card) ∧
    16 * C.card ^ 2 ≤ U.card *
      ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ^ 2

/-- Dyadic point-degree bucketing on minimum-degree spherical North-Pole circle configurations. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U C : Finset (Fin 3 → ℝ), N ≤ U.card →
      (∀ u ∈ U, 3 * (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ U.card - 1) →
      (∀ u ∈ U, η * (U.card : ℝ) ≤
        (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card) →
      ∃ W : Finset (Fin 3 → ℝ), ∃ D : ℕ,
        W ⊆ U ∧ c * (U.card : ℝ) ≤ (W.card : ℝ) ∧
        c * (U.card : ℝ) ≤ (D : ℝ) ∧ 3 * D ≤ U.card ∧
        c * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) ∧
        ∀ u ∈ W,
          D ≤ (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ∧
          (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card < 2 * D

/-- Spherical North-Pole circle sparsity equipped with pair-packing conservation, hinge energy,
and a dyadic near-regular degree bucket `W ⊆ U`. -/
def H3 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ U C W : Finset (Fin 3 → ℝ), ∀ D : ℕ, N ≤ U.card →
      (∀ u ∈ U, u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧ u 2 < 1) →
      (∀ n : Fin 3 → ℝ, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) →
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ≤ 4) →
      (∀ n ∈ C, (n 0 ^ 2 + n 1 ^ 2 = 1 ∧ (0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1))) ∧
        (U.filter (fun u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card = 4) →
      (∀ u ∈ U, η * (U.card : ℝ) ≤
        (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card) →
      12 * C.card ≤ U.card * (U.card - 1) →
      16 * C.card ^ 2 ≤ U.card *
        ∑ u ∈ U, (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ^ 2 →
      W ⊆ U → c * (U.card : ℝ) ≤ (W.card : ℝ) →
      c * (U.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ U.card →
      c * (U.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (D : ℝ) →
      (∀ u ∈ W,
        D ≤ (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card ∧
        (C.filter (fun n => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0)).card < 2 * D) →
      (C.card : ℝ) < η * (U.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R10.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨c, hc, N1, hbuck⟩ := h2 η hη
  obtain ⟨N2, hsparse⟩ := h3 η c hη hc
  refine ⟨max N1 N2, fun U C hN hU hle4 hC hmindeg => ?_⟩
  obtain ⟨hpack, hstar, _, henergy⟩ := h1 U C hU hC
  obtain ⟨W, D, hWU, hWcard, hDge, hDle, hWD, hWdeg⟩ :=
    hbuck U C ((le_max_left N1 N2).trans hN) hstar hmindeg
  exact hsparse U C W D ((le_max_right N1 N2).trans hN) hU hle4 hC hmindeg hpack henergy
    hWU hWcard hDge hDle hWD hWdeg

end OMA.R_Erdos101_erdos_101_R10_H2_R1
