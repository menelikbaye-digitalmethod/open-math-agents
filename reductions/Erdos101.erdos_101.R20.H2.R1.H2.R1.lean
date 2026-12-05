import OMAReductions.R_Erdos101_erdos_101_R20_H2_R1
import Mathlib

/-!
# Four-Point-Line Neighbor Tripling, Codegree Double-Counting, and Rich-Pair Core (`R20.H2.R1.H2.R1`)

Reduces `OMA.R_Erdos101_erdos_101_R20_H2_R1.H2` (`K₂(T)`-bounded minimum-degree five-free
configurations `(T, B)` in `0 < η < 1 / 3`, `6 ≤ D`) by proving unconditionally:

1. **Exact neighbor tripling (`card_neighbors_eq_three_mul_deg`)**:
   every `x ∈ T` lies on `deg_B(x)` four-point lines in `B`, each supplying `3` distinct points of
   `T \ {x}`, and distinct lines through `x` meet only at `x`. Hence the four-point-line
   neighborhood `N(x) := {u ∈ T | u ≠ x ∧ line[ℝ, x, u] ∈ B}` has exact cardinality `3 * deg_B(x)`.
2. **Exact incidence sum (`sum_deg_eq_four_mul`)**: `∑ x ∈ T, deg_B(x) = 4 * |B|`.
3. **Exact common-neighbor double-counting (`sum_codeg_eq_sum_three_deg`)**:
   summing the common four-point-line neighborhood count `codeg(u, v)` over all ordered pairs
   `(u, v) ∈ T.offDiag` equals `∑ x ∈ T, (3 * deg_B(x)) * (3 * deg_B(x) - 1)`. For `|T| ≥ 2 / (3 * η)`
   and `|B| ≥ (η / 4) * |T|^2`, this yields `∑_{(u, v) ∈ T.offDiag} codeg(u, v) ≥ 9 * η ^ 2 * |T| ^ 3 / 2`.

This splits `R20.H2.R1.H2` into:
- `H1`: finite weighted averaging extraction (`α * n^3 ≤ ∑ w → (α / 2) * n^2 ≤ |{x | (α / 2) * n ≤ w x}|`);
- `H2`: ruling out `(T, B)` equipped with `(9 * η ^ 2 / 4) * |T| ^ 2` rich ordered pairs
  `(u, v) ∈ T.offDiag`, each sharing at least `(9 * η ^ 2 / 4) * |T|` common four-point-line
  neighbors in `T`.
-/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1

open EuclideanGeometry Finset
open OMA.R_Erdos101_erdos_101_R20_H2_R1 (four_points line_through)
open scoped BigOperators Classical

/-- Finite weighted averaging extraction: if `|S| ≤ n^2`, every `x ∈ S` has weight `w x ≤ n`,
and `∑ x ∈ S, w x ≥ α * n^3`, then at least `(α / 2) * n^2` elements satisfy `w x ≥ (α / 2) * n`. -/
def H1 : Prop :=
  ∀ (α : ℝ) (n : ℕ) (S : Finset (ℝ² × ℝ²)) (w : ℝ² × ℝ² → ℕ),
    0 < α → 0 < n →
    (S.card : ℝ) ≤ (n : ℝ) ^ 2 →
    (∀ x ∈ S, w x ≤ n) →
    α * (n : ℝ) ^ 3 ≤ ∑ x ∈ S, (w x : ℝ) →
    (α / 2) * (n : ℝ) ^ 2 ≤
      ((S.filter (fun x => (α / 2) * (n : ℝ) ≤ (w x : ℝ))).card : ℝ)

/-- Rich-pair `K₂(T)`-bounded core in `0 < η < 1 / 3`, `6 ≤ D`: no large configuration `(T, B)`
with cubic exclusion and bounded `dim K₂(T) ≤ D` can admit `(9 * η ^ 2 / 4) * |T|^2` ordered pairs
`(u, v) ∈ T.offDiag` each sharing `(9 * η ^ 2 / 4) * |T|` common four-point-line neighbors. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∀ D : ℝ, 6 ≤ D → ∃ N : ℕ,
    ∀ (T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (η / 4) * (T.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      12 * B.card ≤ T.card * (T.card - 1) →
      (∀ p ∈ T, η * (T.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ T.card - 1) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      (9 * η ^ 2 / 4) * (T.card : ℝ) ^ 2 ≤
        ((T.offDiag.filter (fun uv => (9 * η ^ 2 / 4) * (T.card : ℝ) ≤
          ((T.filter (fun x => (x ≠ uv.1 ∧ line[ℝ, x, uv.1] ∈ B) ∧
            (x ≠ uv.2 ∧ line[ℝ, x, uv.2] ∈ B))).card : ℝ))).card : ℝ) →
      ¬ (∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
        (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
        D < m → ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0)

lemma sum_deg_eq_four_mul {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∑ x ∈ T, (B.filter (fun L => x ∈ L)).card = 4 * B.card := by
  calc ∑ x ∈ T, (B.filter (fun L => x ∈ L)).card
      = ∑ x ∈ T, ∑ L ∈ B, if x ∈ L then 1 else 0 :=
        Finset.sum_congr rfl fun x _ => by rw [Finset.card_filter]
    _ = ∑ L ∈ B, ∑ x ∈ T, if x ∈ L then 1 else 0 := Finset.sum_comm
    _ = ∑ L ∈ B, (T.filter (fun x => x ∈ L)).card :=
        Finset.sum_congr rfl fun L _ => by rw [Finset.card_filter]
    _ = ∑ _L ∈ B, 4 := Finset.sum_congr rfl fun L hL => four_points (hB L hL)
    _ = 4 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

lemma card_neighbors_eq_three_mul_deg {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hBiff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {x : ℝ²} (hx : x ∈ T) :
    (T.filter (fun u => u ≠ x ∧ line[ℝ, x, u] ∈ B)).card =
      3 * (B.filter (fun L => x ∈ L)).card := by
  let Bx := B.filter (fun L => x ∈ L)
  let others : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (T.filter (fun u => u ∈ L)).erase x
  have hdisj : (Bx : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun u hu1 hu2 => ?_
    obtain ⟨hux, hu1'⟩ := Finset.mem_erase.mp hu1
    obtain ⟨_, hu2'⟩ := Finset.mem_erase.mp hu2
    have e1 := line_through ((hBiff L1).mp (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hu1').2 hux.symm
    have e2 := line_through ((hBiff L2).mp (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hu2').2 hux.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ Bx, (others L).card = 3 := by
    intro L hL
    dsimp [others]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hL).2⟩),
      four_points ((hBiff L).mp (Finset.mem_filter.mp hL).1)]
  have hunion : T.filter (fun u => u ≠ x ∧ line[ℝ, x, u] ∈ B) = Bx.biUnion others := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_erase, Bx, others]
    constructor
    · rintro ⟨huT, hux, hLB⟩
      exact ⟨line[ℝ, x, u], ⟨hLB, left_mem_affineSpan_pair ℝ x u⟩,
        hux, huT, right_mem_affineSpan_pair ℝ x u⟩
    · rintro ⟨L, ⟨hLB, hxL⟩, hux, huT, huL⟩
      have hLeq := line_through ((hBiff L).mp hLB) hxL huL hux.symm
      exact ⟨huT, hux, hLeq.symm ▸ hLB⟩
  rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard3,
    Finset.sum_const, smul_eq_mul, mul_comm]

lemma sum_codeg_eq_sum_three_deg {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hBiff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    ∑ uv ∈ T.offDiag,
        (T.filter (fun x => (x ≠ uv.1 ∧ line[ℝ, x, uv.1] ∈ B) ∧
          (x ≠ uv.2 ∧ line[ℝ, x, uv.2] ∈ B))).card =
      ∑ x ∈ T, (3 * (B.filter (fun L => x ∈ L)).card) *
        (3 * (B.filter (fun L => x ∈ L)).card - 1) := by
  calc
    ∑ uv ∈ T.offDiag,
        (T.filter (fun x => (x ≠ uv.1 ∧ line[ℝ, x, uv.1] ∈ B) ∧
          (x ≠ uv.2 ∧ line[ℝ, x, uv.2] ∈ B))).card
        = ∑ uv ∈ T.offDiag, ∑ x ∈ T,
            if (x ≠ uv.1 ∧ line[ℝ, x, uv.1] ∈ B) ∧ (x ≠ uv.2 ∧ line[ℝ, x, uv.2] ∈ B)
            then 1 else 0 := Finset.sum_congr rfl fun uv _ => by rw [Finset.card_filter]
    _ = ∑ x ∈ T, ∑ uv ∈ T.offDiag,
            if (x ≠ uv.1 ∧ line[ℝ, x, uv.1] ∈ B) ∧ (x ≠ uv.2 ∧ line[ℝ, x, uv.2] ∈ B)
            then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ T, (T.filter (fun u => u ≠ x ∧ line[ℝ, x, u] ∈ B)).offDiag.card := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.card_filter]; congr 1; ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_offDiag, ne_comm]; tauto
    _ = ∑ x ∈ T, (3 * (B.filter (fun L => x ∈ L)).card) *
          (3 * (B.filter (fun L => x ∈ L)).card - 1) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.offDiag_card, card_neighbors_eq_three_mul_deg hBiff hx]
          set d := 3 * (B.filter (fun L => x ∈ L)).card
          cases d with
          | zero => simp
          | succ m =>
            simp only [Nat.add_sub_cancel]
            rw [Nat.mul_succ, Nat.add_sub_cancel]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20_H2_R1.H2 := by
  intro havg hcore η hη hη3 D hD
  obtain ⟨N0, hN0⟩ := hcore η hη hη3 D hD
  refine ⟨max N0 (Nat.ceil (2 / (3 * η)) + 1), ?_⟩
  intro T B hT hNC hBiff hBcard h12 hdeg hcub
  have hTge_ceil : (Nat.ceil (2 / (3 * η)) + 1 : ℕ) ≤ T.card := (le_max_right _ _).trans hT
  have hTpos_nat : 0 < T.card := by omega
  have h2_le : 2 / (3 * η) ≤ (T.card : ℝ) := by
    have h1 := Nat.le_ceil (2 / (3 * η))
    have h2 : (Nat.ceil (2 / (3 * η)) : ℝ) ≤ (T.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 / (3 * η)) ≤ T.card)
    exact h1.trans h2
  have h3ηT : 2 ≤ 3 * η * (T.card : ℝ) := by
    have := mul_le_mul_of_nonneg_left h2_le (by positivity : (0 : ℝ) ≤ 3 * η)
    rwa [mul_div_cancel₀ 2 (by positivity)] at this
  let w : ℝ² × ℝ² → ℕ := fun uv =>
    (T.filter (fun x => (x ≠ uv.1 ∧ line[ℝ, x, uv.1] ∈ B) ∧
      (x ≠ uv.2 ∧ line[ℝ, x, uv.2] ∈ B))).card
  have hsum_nat := sum_codeg_eq_sum_three_deg hBiff
  have hsum_real : (9 * η ^ 2 / 2) * (T.card : ℝ) ^ 3 ≤ ∑ uv ∈ T.offDiag, (w uv : ℝ) := by
    have hcast : ∑ uv ∈ T.offDiag, (w uv : ℝ) =
        ∑ x ∈ T, (3 * ((B.filter (fun L => x ∈ L)).card : ℝ)) *
          (3 * ((B.filter (fun L => x ∈ L)).card : ℝ) - 1) := by
      rw [← Nat.cast_sum, hsum_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hd_lo := (hdeg x hx).1
      have h3d_ge1 : 1 ≤ 3 * (B.filter (fun L => x ∈ L)).card := by
        by_contra hlt1
        have hdz : (B.filter (fun L => x ∈ L)).card = 0 := by omega
        rw [hdz] at hd_lo; norm_num at hd_lo; nlinarith
      rw [Nat.cast_mul, Nat.cast_sub h3d_ge1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast]
    have hterm : ∀ x ∈ T,
        ((3 * η / 2) * (T.card : ℝ)) * (3 * ((B.filter (fun L => x ∈ L)).card : ℝ)) ≤
          (3 * ((B.filter (fun L => x ∈ L)).card : ℝ)) *
            (3 * ((B.filter (fun L => x ∈ L)).card : ℝ) - 1) := by
      intro x hx
      have hd_lo := (hdeg x hx).1
      nlinarith
    have hsum_ge := Finset.sum_le_sum hterm
    have hsum_T : ∑ x ∈ T, (3 * ((B.filter (fun L => x ∈ L)).card : ℝ)) = 12 * (B.card : ℝ) := by
      rw [← Finset.mul_sum, ← Nat.cast_sum, sum_deg_eq_four_mul (fun L hL => (hBiff L).mp hL),
        Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [← Finset.mul_sum, hsum_T] at hsum_ge
    nlinarith
  have hS_le : (T.offDiag.card : ℝ) ≤ (T.card : ℝ) ^ 2 := by
    have h1 : T.offDiag.card ≤ T.card * T.card := by rw [Finset.offDiag_card]; exact Nat.sub_le _ _
    have h2 : (T.offDiag.card : ℝ) ≤ ((T.card * T.card : ℕ) : ℝ) := Nat.cast_le.mpr h1
    simpa [sq] using h2
  have hw_le : ∀ uv ∈ T.offDiag, w uv ≤ T.card := fun uv _ => Finset.card_filter_le _ _
  have hrich := havg (9 * η ^ 2 / 2) T.card T.offDiag w (by positivity) hTpos_nat hS_le hw_le hsum_real
  have hhalf : (9 * η ^ 2 / 2) / 2 = 9 * η ^ 2 / 4 := by ring
  rw [hhalf] at hrich
  exact hN0 T B ((le_max_left _ _).trans hT) hNC hBiff hBcard h12 hdeg hcub hrich

end OMA.R_Erdos101_erdos_101_R20_H2_R1_H2_R1
