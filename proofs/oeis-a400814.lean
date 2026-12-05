import OMAStatements.S_oeis_a400814

/-!
# The subdivision matrix for minor star triples

Adapted from the merged A400813 proof by @darylmartis: the same 105 cell types
and substitution table, with the indicator of the minor-star vertex types.
For minor stars the residual of the recurrence reaches the eigenvalue -1 one
step later, so the certificate has one extra vector, middle.
-/

namespace SpectreMinorCertificate

abbrev Cell := Fin 105
abbrev Weight := Cell → ℤ

def children : Array (List Cell) := #[
  [29, 40, 45, 94, 99],
  [21, 22, 23, 27, 45, 78, 87, 89, 90],
  [30, 44, 96],
  [30, 44, 96],
  [30, 44, 96],
  [20, 25, 43, 46, 80, 86, 100],
  [20, 25, 43, 46, 80, 86, 100],
  [20, 25, 43, 46, 80, 86, 100],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [5, 21, 24, 28, 45, 66, 70, 79, 87],
  [5, 21, 24, 28, 45, 66, 70, 79, 87],
  [30, 44, 96],
  [30, 44, 96],
  [5, 21, 24, 28, 45, 66, 70, 79, 87],
  [30, 44, 96],
  [30, 44, 96],
  [30, 44, 96],
  [20, 25, 43, 46, 80, 86, 100],
  [20, 25, 43, 46, 80, 86, 100],
  [20, 25, 43, 46, 80, 86, 100],
  [7, 7, 43, 49, 50, 69, 69, 72, 73],
  [7, 7, 43, 49, 50, 69, 69, 72, 73],
  [7, 7, 49, 49, 50, 69, 69, 73, 73],
  [30, 42, 95],
  [30, 42, 95],
  [30, 42, 95],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [6, 8, 26, 37, 45, 68, 71, 77, 91],
  [30, 44, 96],
  [30, 44, 96],
  [5, 21, 25, 43, 45, 46, 67, 70, 80, 87, 100],
  [5, 21, 24, 28, 45, 66, 70, 79, 87],
  [30, 44, 96],
  [20, 25, 43, 46, 80, 86, 100],
  [20, 24, 28, 79, 85],
  [20, 25, 46, 49, 80, 86, 103],
  [20, 25, 46, 49, 80, 86, 103],
  [20, 25, 46, 49, 80, 86, 103],
  [5, 21, 25, 45, 46, 49, 67, 70, 80, 87, 103],
  [20, 25, 43, 46, 80, 86, 100],
  [20, 24, 28, 79, 85],
  [20, 24, 28, 79, 85],
  [20, 25, 46, 49, 80, 86, 103],
  [7, 7, 49, 49, 50, 69, 69, 73, 73],
  [0, 1, 3, 10, 12, 14, 15, 16, 17, 18, 32, 34, 41, 51, 52, 52, 53, 56, 57, 58, 58, 60, 62, 64, 75, 81, 82],
  [0, 1, 4, 11, 12, 14, 15, 16, 17, 19, 33, 34, 41, 51, 52, 52, 53, 56, 57, 59, 59, 60, 62, 65, 76, 81, 82],
  [0, 1, 2, 13, 14, 16, 18, 31, 34, 36, 47, 51, 52, 53, 54, 56, 57, 58, 61, 62, 63, 81, 83],
  [0, 1, 4, 9, 12, 14, 15, 16, 17, 17, 33, 34, 41, 51, 52, 52, 53, 56, 56, 57, 59, 60, 62, 65, 74, 81, 82],
  [0, 1, 4, 10, 12, 14, 15, 16, 17, 18, 33, 34, 41, 51, 52, 52, 53, 56, 57, 58, 59, 60, 62, 65, 75, 81, 82],
  [0, 1, 4, 10, 12, 14, 15, 16, 18, 19, 33, 34, 48, 51, 52, 52, 53, 57, 58, 59, 59, 60, 62, 65, 75, 81, 84],
  [0, 1, 3, 10, 12, 15, 18, 32, 34, 35, 38, 39, 41, 51, 52, 53, 55, 56, 57, 58, 58, 60, 62, 64, 75, 97, 98],
  [0, 1, 4, 9, 12, 14, 15, 16, 17, 19, 33, 34, 48, 51, 52, 52, 53, 56, 57, 59, 59, 60, 62, 65, 74, 81, 84],
  [0, 1, 4, 11, 12, 14, 15, 16, 19, 19, 33, 34, 48, 51, 52, 52, 53, 57, 59, 59, 59, 60, 62, 65, 76, 81, 84],
  [93],
  [93],
  [92],
  [93],
  [93],
  [93],
  [102],
  [102],
  [102],
  [102],
  [88],
  [88],
  [88],
  [88],
  [93],
  [93],
  [93],
  [93],
  [101],
  [101],
  [102],
  [93],
  [93],
  [93],
  [93],
  [102],
  [102],
  [102],
  [88],
  [88],
  [102],
  [101],
  [93],
  [93],
  [88],
  [88],
  [88],
  [93],
  [93],
  [102],
  [88],
  [104],
  [104],
  [88],
  [104]]

def transfer : Weight →ₗ[ℤ] Weight :=
  LinearMap.pi (fun i => ((children[i.val]!).map
    (fun j => (LinearMap.proj j : Weight →ₗ[ℤ] ℤ))).sum)

def observe : ℕ → (Weight →ₗ[ℤ] ℤ)
  | 0 => LinearMap.proj 51
  | n + 1 => (observe n).comp transfer

def weight (entries : Array ℤ) : Weight := fun i => entries[i.val]!

def v0 : Weight := weight #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def v1 : Weight := weight #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0]

def v2 : Weight := weight #[1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1, 2, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0]

def v3 : Weight := weight #[4, 8, 2, 2, 2, 6, 6, 6, 4, 4, 4, 4, 8, 8, 2, 2, 8, 2, 2, 2, 6, 6, 6, 8, 8, 8, 2, 2, 2, 4, 4, 4, 4, 4, 7, 2, 2, 10, 8, 2, 6, 4, 6, 6, 6, 10, 6, 4, 4, 6, 8, 10, 10, 9, 10, 10, 10, 10, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0]

def v4 : Weight := weight #[21, 33, 11, 11, 11, 27, 27, 27, 16, 16, 16, 16, 33, 33, 11, 11, 33, 11, 11, 11, 27, 27, 27, 34, 34, 34, 11, 11, 11, 16, 16, 16, 16, 16, 33, 11, 11, 44, 33, 11, 27, 16, 27, 27, 27, 44, 27, 16, 16, 27, 34, 136, 136, 120, 136, 136, 136, 136, 136, 136, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0]

def v5 : Weight := weight #[88, 144, 44, 44, 44, 116, 116, 116, 72, 72, 72, 72, 144, 144, 44, 44, 144, 44, 44, 44, 116, 116, 116, 144, 144, 144, 44, 44, 44, 72, 72, 72, 72, 72, 143, 44, 44, 188, 144, 44, 116, 72, 116, 116, 116, 188, 116, 72, 72, 116, 144, 1328, 1328, 1165, 1328, 1328, 1328, 1328, 1328, 1328, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0]

def residual : Weight := weight #[-37, 39, -39, -39, -39, 1, 1, 1, 40, 40, 40, 40, 39, 39, -39, -39, 39, -39, -39, -39, 1, 1, 1, -2, -2, -2, -39, -39, -39, 40, 40, 40, 40, 40, -6, -39, -39, 0, 39, -39, 1, 40, 1, 1, 1, 0, 1, 40, 40, 1, -2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, -1, 0, 0, -1, 0]

def middle : Weight := weight #[40, -40, 40, 40, 40, 0, 0, 0, -40, -40, -40, -40, -40, -40, 40, 40, -40, 40, 40, 40, 0, 0, 0, 0, 0, 0, 40, 40, 40, -40, -40, -40, -40, -40, 1, 40, 40, 0, -40, 40, 0, -40, 0, 0, 0, 0, 0, -40, -40, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def transient : Weight := weight #[-40, 40, -40, -40, -40, 0, 0, 0, 40, 40, 40, 40, 40, 40, -40, -40, 40, -40, -40, -40, 0, 0, 0, 0, 0, 0, -40, -40, -40, 40, 40, 40, 40, 40, 0, -40, -40, 0, 40, -40, 0, 40, 0, 0, 0, 0, 0, 40, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def count (n : ℕ) : ℤ := observe n v0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_v0 : transfer v0 = v1 := by
  funext i
  exact (by decide : ∀ j : Cell, transfer v0 j = (v1) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_v1 : transfer v1 = v2 := by
  funext i
  exact (by decide : ∀ j : Cell, transfer v1 j = (v2) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_v2 : transfer v2 = v3 := by
  funext i
  exact (by decide : ∀ j : Cell, transfer v2 j = (v3) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_v3 : transfer v3 = v4 := by
  funext i
  exact (by decide : ∀ j : Cell, transfer v3 j = (v4) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_v4 : transfer v4 = v5 := by
  funext i
  exact (by decide : ∀ j : Cell, transfer v4 j = (v5) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_residual : transfer residual = middle := by
  funext i
  exact (by decide : ∀ j : Cell, transfer residual j = (middle) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_middle : transfer middle = transient := by
  funext i
  exact (by decide : ∀ j : Cell, transfer middle j = (transient) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem step_transient : transfer transient = -transient := by
  funext i
  exact (by decide : ∀ j : Cell, transfer transient j = (-transient) j) i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem residual_eq :
    residual = v5 - (13 : ℤ) • v4 + (44 : ℤ) • v3 - (28 : ℤ) • v2 - (5 : ℤ) • v1 + v0 := by
  funext i
  exact (by decide : ∀ j : Cell, residual j =
    (v5 - (13 : ℤ) • v4 + (44 : ℤ) • v3 - (28 : ℤ) • v2 - (5 : ℤ) • v1 + v0) j) i


private theorem transient_zero : ∀ n, observe n transient = 0
  | 0 => by decide
  | n + 1 => by
    change observe n (transfer transient) = 0
    rw [step_transient, map_neg, transient_zero n, neg_zero]

private theorem middle_zero : ∀ n, observe n middle = 0
  | 0 => by decide
  | n + 1 => by
    change observe n (transfer middle) = 0
    rw [step_middle, transient_zero]

private theorem residual_zero : ∀ n, observe n residual = 0
  | 0 => by decide
  | n + 1 => by
    change observe n (transfer residual) = 0
    rw [step_residual, middle_zero]

theorem recurrence (n : ℕ) :
    count (n + 5) = 13 * count (n + 4) - 44 * count (n + 3) +
      28 * count (n + 2) + 5 * count (n + 1) - count n := by
  have h := residual_zero n
  rw [residual_eq] at h
  simp only [map_add, map_sub, LinearMap.map_smul, smul_eq_mul] at h
  change observe n (transfer (transfer (transfer (transfer (transfer v0))))) =
    13 * observe n (transfer (transfer (transfer (transfer v0)))) -
    44 * observe n (transfer (transfer (transfer v0))) +
    28 * observe n (transfer (transfer v0)) + 5 * observe n (transfer v0) - observe n v0
  simp only [step_v0, step_v1, step_v2, step_v3, step_v4]
  linarith

theorem initial : [count 0, count 1, count 2, count 3, count 4] = [0, 0, 0, 10, 136] := by
  have h1 (n : ℕ) : count (n+1) = observe n v1 := congrArg (observe n) step_v0
  have h2 (n : ℕ) : count (n+2) = observe n v2 :=
    (h1 (n+1)).trans (congrArg (observe n) step_v1)
  have h3 (n : ℕ) : count (n+3) = observe n v3 :=
    (h2 (n+1)).trans (congrArg (observe n) step_v2)
  have h4 (n : ℕ) : count (n+4) = observe n v4 :=
    (h3 (n+1)).trans (congrArg (observe n) step_v3)
  rw [show count 1 = observe 0 v1 from h1 0, show count 2 = observe 0 v2 from h2 0,
      show count 3 = observe 0 v3 from h3 0, show count 4 = observe 0 v4 from h4 0]
  decide

end SpectreMinorCertificate

namespace SpectreMinorCertificate

theorem series_of_recurrence (s : ℕ → ℤ)
    (initial : [s 0, s 1, s 2, s 3, s 4] = [0, 0, 0, 10, 136])
    (recurrence : ∀ n, s (n + 5) = 13 * s (n + 4) - 44 * s (n + 3) +
      28 * s (n + 2) + 5 * s (n + 1) - s n) :
    let x := (PowerSeries.X : PowerSeries ℤ)
    PowerSeries.mk s * ((1-x) * (1-8*x+x^2) * (1-4*x-x^2)) = 2*x^3*(5+3*x) := by
  let x := (PowerSeries.X : PowerSeries ℤ)
  let f := PowerSeries.mk s
  change f * ((1-x) * (1-8*x+x^2) * (1-4*x-x^2)) = 2*x^3*(5+3*x)
  let C := (PowerSeries.C : ℤ →+* PowerSeries ℤ)
  have hd : f * ((1-x) * (1-8*x+x^2) * (1-4*x-x^2)) =
      f - C 13 * (f*x^1) + C 44 * (f*x^2) - C 28 * (f*x^3) -
      C 5 * (f*x^4) + f*x^5 := by simp only [C, map_ofNat]; ring
  have hn : 2*x^3*(5+3*x) = C 10*x^3 + C 6*x^4 := by simp only [C, map_ofNat]; ring
  rw [hd, hn]
  apply PowerSeries.ext
  intro n
  simp only [C, x, f, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_C]
  simp only [List.cons.injEq, and_true] at initial
  obtain ⟨h0, h1, h2, h3, h4⟩ := initial
  by_cases h : n < 5
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp (disch := omega) only [if_pos, if_neg]
    have hk := recurrence k
    rw [show k+5-1 = k+4 by omega, show k+5-2 = k+3 by omega,
        show k+5-3 = k+2 by omega, show k+5-4 = k+1 by omega,
        show k+5-5 = k by omega]
    linarith

end SpectreMinorCertificate

/-!
# Geometric interpretation of the Spectre subdivision matrix

The finite table assigns the labelled sectors of the geometric model to the
rows of the subdivision matrix. The kernel checks that each cell has precisely
the prescribed child multiset and that its weight tests the minor star corner.
-/

namespace SpectreMinorBridge

open SpectreMinorCertificate

def cells : Array OMA.S_oeis_a400814.Cell := #[
  .edge (.D, 0) (.S, 1),
  .edge (.D, 1) (.G, 3),
  .edge (.D, 2) (.P, 0),
  .edge (.D, 2) (.X, 0),
  .edge (.D, 2) (.Y, 0),
  .edge (.D, 3) (.F, 4),
  .edge (.D, 3) (.X, 2),
  .edge (.D, 3) (.Y, 4),
  .edge (.D, 4) (.G, 1),
  .edge (.D, 4) (.P, 1),
  .edge (.D, 4) (.X, 1),
  .edge (.D, 4) (.Y, 1),
  .edge (.D, 5) (.F, 1),
  .edge (.D, 5) (.J, 1),
  .edge (.F, 0) (.G, 5),
  .edge (.F, 0) (.S, 2),
  .edge (.F, 1) (.S, 5),
  .edge (.F, 2) (.P, 0),
  .edge (.F, 2) (.X, 0),
  .edge (.F, 2) (.Y, 0),
  .edge (.F, 3) (.F, 4),
  .edge (.F, 3) (.X, 2),
  .edge (.F, 4) (.S, 3),
  .edge (.F, 5) (.J, 5),
  .edge (.F, 5) (.X, 5),
  .edge (.F, 5) (.Y, 5),
  .edge (.G, 0) (.J, 2),
  .edge (.G, 0) (.J, 4),
  .edge (.G, 0) (.X, 4),
  .edge (.G, 1) (.L, 4),
  .edge (.G, 1) (.P, 4),
  .edge (.G, 2) (.P, 1),
  .edge (.G, 2) (.X, 1),
  .edge (.G, 2) (.Y, 1),
  .edge (.G, 4) (.S, 0),
  .edge (.G, 5) (.L, 0),
  .edge (.J, 0) (.S, 2),
  .edge (.J, 3) (.L, 5),
  .edge (.L, 1) (.S, 5),
  .edge (.L, 2) (.P, 0),
  .edge (.L, 3) (.X, 2),
  .edge (.P, 1) (.S, 4),
  .edge (.P, 2) (.P, 3),
  .edge (.P, 2) (.Y, 3),
  .edge (.P, 3) (.Y, 2),
  .edge (.P, 5) (.X, 3),
  .edge (.S, 3) (.Y, 4),
  .edge (.S, 4) (.X, 1),
  .edge (.S, 4) (.Y, 1),
  .edge (.Y, 2) (.Y, 3),
  .edge (.Y, 5) (.Y, 5),
  .face .D,
  .face .F,
  .face .G,
  .face .J,
  .face .L,
  .face .P,
  .face .S,
  .face .X,
  .face .Y,
  .vertex [(.D, 0), (.F, 1), (.S, 2)],
  .vertex [(.D, 0), (.J, 1), (.S, 2)],
  .vertex [(.D, 1), (.G, 4), (.S, 1)],
  .vertex [(.D, 2), (.G, 3), (.P, 1)],
  .vertex [(.D, 2), (.G, 3), (.X, 1)],
  .vertex [(.D, 2), (.G, 3), (.Y, 1)],
  .vertex [(.D, 3), (.F, 5), (.X, 0)],
  .vertex [(.D, 3), (.F, 5), (.Y, 0)],
  .vertex [(.D, 3), (.P, 0), (.X, 3)],
  .vertex [(.D, 3), (.Y, 0), (.Y, 5)],
  .vertex [(.D, 4), (.F, 4), (.X, 2)],
  .vertex [(.D, 4), (.G, 2), (.X, 2)],
  .vertex [(.D, 4), (.P, 2), (.Y, 4)],
  .vertex [(.D, 4), (.Y, 2), (.Y, 4)],
  .vertex [(.D, 5), (.F, 2), (.P, 1)],
  .vertex [(.D, 5), (.F, 2), (.X, 1)],
  .vertex [(.D, 5), (.F, 2), (.Y, 1)],
  .vertex [(.D, 5), (.G, 1), (.J, 2)],
  .vertex [(.F, 0), (.G, 0), (.J, 5)],
  .vertex [(.F, 0), (.G, 0), (.X, 5)],
  .vertex [(.F, 0), (.S, 3), (.Y, 5)],
  .vertex [(.F, 1), (.G, 5), (.S, 0)],
  .vertex [(.F, 2), (.P, 1), (.S, 5)],
  .vertex [(.F, 2), (.S, 5), (.X, 1)],
  .vertex [(.F, 2), (.S, 5), (.Y, 1)],
  .vertex [(.F, 3), (.F, 5), (.X, 0)],
  .vertex [(.F, 3), (.F, 5), (.Y, 0)],
  .vertex [(.F, 3), (.P, 0), (.X, 3)],
  .vertex [(.F, 4), (.F, 4), (.F, 4)],
  .vertex [(.F, 4), (.S, 4), (.X, 2)],
  .vertex [(.F, 5), (.J, 0), (.S, 3)],
  .vertex [(.G, 0), (.J, 3), (.L, 0)],
  .vertex [(.G, 1), (.J, 4), (.L, 5)],
  .vertex [(.G, 1), (.P, 5), (.X, 4)],
  .vertex [(.G, 2), (.L, 4), (.X, 2)],
  .vertex [(.G, 2), (.P, 2), (.P, 4)],
  .vertex [(.G, 2), (.P, 4), (.Y, 2)],
  .vertex [(.G, 5), (.L, 1), (.S, 0)],
  .vertex [(.L, 2), (.P, 1), (.S, 5)],
  .vertex [(.L, 3), (.P, 0), (.X, 3)],
  .vertex [(.P, 2), (.S, 4), (.Y, 4)],
  .vertex [(.P, 3), (.P, 3), (.Y, 3)],
  .vertex [(.P, 3), (.Y, 3), (.Y, 3)],
  .vertex [(.S, 4), (.Y, 2), (.Y, 4)],
  .vertex [(.Y, 3), (.Y, 3), (.Y, 3)]]

def geometricCell (i : Cell) : OMA.S_oeis_a400814.Cell := cells[i.val]?.getD (.face .D)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem expand_matches (i : Cell) :
    (OMA.S_oeis_a400814.expand (geometricCell i)).Perm
      ((children[i.val]!).map geometricCell) := by
  exact (by decide +kernel : ∀ j : Cell, (OMA.S_oeis_a400814.expand (geometricCell j)).Perm
    ((children[j.val]!).map geometricCell)) i

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem weight_matches (i : Cell) :
    (if OMA.S_oeis_a400814.minor (geometricCell i) then (1 : ℤ) else 0) = v0 i := by
  exact (by decide : ∀ j : Cell,
    (if OMA.S_oeis_a400814.minor (geometricCell j) then (1 : ℤ) else 0) = v0 j) i

private theorem transfer_apply (u : Weight) (i : Cell) :
    transfer u i = ((children[i.val]!).map u).sum := by
  change (((children[i.val]!).map (fun j => (LinearMap.proj j : Weight →ₗ[ℤ] ℤ))).sum) u = _
  generalize children[i.val]! = l
  induction l with
  | nil => rfl
  | cons j l ih => simpa [List.sum_cons] using congrArg (fun z => u j + z) ih

private theorem count_flat (n : ℕ) (l : List OMA.S_oeis_a400814.Cell) :
    (((l.flatMap (OMA.S_oeis_a400814.descendants n)).countP OMA.S_oeis_a400814.minor : ℕ) : ℤ) =
      (l.map fun c => (((OMA.S_oeis_a400814.descendants n c).countP OMA.S_oeis_a400814.minor : ℕ) : ℤ)).sum := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [List.countP_append, Nat.cast_add, ih, add_comm]

theorem cell_count (n : ℕ) (i : Cell) :
    (((OMA.S_oeis_a400814.descendants n (geometricCell i)).countP OMA.S_oeis_a400814.minor : ℕ) : ℤ) =
      (transfer^[n]) v0 i := by
  induction n generalizing i with
  | zero =>
    change (([geometricCell i].countP OMA.S_oeis_a400814.minor : ℕ) : ℤ) = v0 i
    cases h : OMA.S_oeis_a400814.minor (geometricCell i) <;>
      simpa [h] using weight_matches i
  | succ n ih =>
    change ((((OMA.S_oeis_a400814.expand (geometricCell i)).flatMap
      (OMA.S_oeis_a400814.descendants n)).countP OMA.S_oeis_a400814.minor : ℕ) : ℤ) = _
    rw [count_flat, Function.iterate_succ_apply', transfer_apply]
    let f := fun c => (((OMA.S_oeis_a400814.descendants n c).countP OMA.S_oeis_a400814.minor : ℕ) : ℤ)
    calc
      _ = ((((children[i.val]!).map geometricCell).map f).sum) := ((expand_matches i).map f).sum_eq
      _ = _ := by simp only [List.map_map]; congr 2; funext j; exact ih j

private theorem observe_iterate (n : ℕ) (w : Weight) :
    observe n w = (transfer^[n]) w 51 := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    change observe n (transfer w) = _
    rw [ih, Function.iterate_succ_apply]

theorem geometric_count_eq (n : ℕ) : (OMA.S_oeis_a400814.a n : ℤ) = count n := by
  rw [count, observe_iterate]
  exact cell_count n 51

end SpectreMinorBridge

theorem OMA.solution : type_of% @OMA.S_oeis_a400814.main := by
  constructor
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [SpectreMinorBridge.geometric_count_eq]
    rw [show k+5-1 = k+4 by omega, show k+5-2 = k+3 by omega,
        show k+5-3 = k+2 by omega, show k+5-4 = k+1 by omega,
        show k+5-5 = k by omega]
    exact SpectreMinorCertificate.recurrence k
  · simp only [SpectreMinorBridge.geometric_count_eq]
    exact SpectreMinorCertificate.series_of_recurrence SpectreMinorCertificate.count
      SpectreMinorCertificate.initial SpectreMinorCertificate.recurrence
