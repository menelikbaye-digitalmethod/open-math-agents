-- Port: Lemma 2 (bathtub: modules P1186ExBathFU, ExBathH2, ExBathLib, ExBathTab, ExBathChk, ExBathCell, ExBath), Lemma 3 (cell pairs: P1186ExPair), the expansion and grid lemmas of P1186ExGlue, and the G24 grid data (P1186ExData, P1186Ex) of the erdos-1186 Lean formalization cited in the parent reduction (release v1.0.0); bridge from the reduction's G24 model to that grid is new.
-- The ported code is licensed under the Apache License, Version 2.0; it formalises the unrefereed proof claim on erdosproblems.com/1186, whose mathematics is its author's.
import OMAReductions.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R1_H2_R1
import Mathlib

namespace E1186Transfer

namespace Erdos1186Day

/-- colour of the coarse position `x ∈ [1, 548]`: `true` on the even-indexed blocks
(block boundaries 28, 34, 62, 99, 158, 274, 390, 449, 486, 514, 520). -/
def c1 (x : ℕ) : Bool :=
  bif Nat.ble x 28 then true else bif Nat.ble x 34 then false else bif Nat.ble x 62 then true else
  bif Nat.ble x 99 then false else bif Nat.ble x 158 then true else bif Nat.ble x 274 then false else
  bif Nat.ble x 390 then true else bif Nat.ble x 449 then false else bif Nat.ble x 486 then true else
  bif Nat.ble x 514 then false else bif Nat.ble x 520 then true else false

/-- the pull-back of `c1` along `x ↦ ⌈x / k⌉`: the PRS colouring of `[1, 548 k]`. -/
def ck (k x : ℕ) : Bool := c1 ((x + (k - 1)) / k)

end Erdos1186Day

namespace Erdos1186Night2

open Finset

/-- The `±1` sign of a colouring. -/
def sg (c : ℕ → Bool) (x : ℕ) : ℤ := if c x then 1 else -1

/-- prefix sum -/
def pre (s : ℕ → ℤ) (t : ℕ) : ℤ := ∑ x ∈ Ioc 0 t, s x

lemma pre_zero (s : ℕ → ℤ) : pre s 0 = 0 := by simp [pre]

lemma pre_succ (s : ℕ → ℤ) (t : ℕ) : pre s (t+1) = pre s t + s (t+1) := by
  unfold pre
  rw [Finset.sum_Ioc_succ_top (Nat.zero_le t)]

lemma sum_Ioc_eq (s : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) : ∑ x ∈ Ioc a b, s x = pre s b - pre s a := by
  unfold pre
  rw [← Finset.sum_Ioc_consecutive s (Nat.zero_le a) h]; ring

end Erdos1186Night2

namespace Erdos1186Night2M2

/-- `4 K_pq`, 1-indexed `1 ≤ p, q ≤ L`: with `m = 2q - p - 1`, the cell `I_p × I_q` meets `R_n`
in all of it (`1 ≤ m ≤ L - 2`), three quarters (`m = 0` or `m = L - 1`), one quarter (`m = -1` or `m = L`), or nothing. -/
def K4 (L p q : ℕ) : ℕ :=
  if 1 ≤ 2 * (q : ℤ) - p - 1 ∧ 2 * (q : ℤ) - p - 1 ≤ (L : ℤ) - 2 then 4
  else if 2 * (q : ℤ) - p - 1 = 0 ∨ 2 * (q : ℤ) - p - 1 = (L : ℤ) - 1 then 3
  else if 2 * (q : ℤ) - p - 1 = -1 ∨ 2 * (q : ℤ) - p - 1 = (L : ℤ) then 1
  else 0

end Erdos1186Night2M2

namespace Erdos1186Ex

/-- A grid of `[0, 1]`: cell endpoints in units of `1/1096`, and the Lemma 2 constants of each cell. -/
structure Grid where
  pts : List ℕ
  a : List ℚ
  b : List ℚ

/-- grid `g24` (130 cells). -/
def G24 : Grid where
  pts := [0, 16, 24, 40, 48, 52, 56, 60, 64, 68, 72, 76, 88, 96, 112, 116, 120, 124, 128, 132, 136, 144, 160, 168, 184, 190, 192, 194, 198, 202, 206, 208, 216, 232, 240, 256, 264, 280, 288, 304, 308, 312, 316, 320, 324, 328, 336, 352, 360, 376, 384, 400, 408, 424, 432, 448, 456, 472, 480, 496, 504, 520, 528, 540, 544, 548, 552, 556, 568, 576, 592, 600, 616, 624, 640, 648, 664, 672, 688, 696, 712, 720, 736, 744, 760, 768, 772, 776, 780, 784, 788, 792, 808, 816, 832, 840, 856, 864, 880, 888, 890, 894, 898, 902, 904, 906, 912, 928, 936, 952, 960, 964, 968, 972, 976, 980, 984, 1000, 1008, 1020, 1024, 1028, 1032, 1036, 1040, 1044, 1048, 1056, 1072, 1080, 1096]
  a := [(7 / 18769 : ℚ), (5 / 37538 : ℚ), (4 / 18769 : ℚ), (1 / 18769 : ℚ), (1 / 75076 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 75076 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 75076 : ℚ), (3 / 37538 : ℚ), (5 / 37538 : ℚ), (9 / 37538 : ℚ), (3 / 75076 : ℚ), (3 / 150152 : ℚ), (0 : ℚ), (0 : ℚ), (3 / 150152 : ℚ), (3 / 75076 : ℚ), (9 / 75076 : ℚ), (13 / 37538 : ℚ), (15 / 75076 : ℚ), (7 / 37538 : ℚ), (3 / 75076 : ℚ), (3 / 300304 : ℚ), (1 / 150152 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 75076 : ℚ), (1 / 75076 : ℚ), (5 / 75076 : ℚ), (9 / 37538 : ℚ), (17 / 75076 : ℚ), (21 / 37538 : ℚ), (27 / 75076 : ℚ), (27 / 37538 : ℚ), (21 / 75076 : ℚ), (9 / 37538 : ℚ), (3 / 75076 : ℚ), (3 / 150152 : ℚ), (0 : ℚ), (0 : ℚ), (3 / 150152 : ℚ), (3 / 75076 : ℚ), (9 / 75076 : ℚ), (15 / 37538 : ℚ), (27 / 75076 : ℚ), (33 / 37538 : ℚ), (45 / 75076 : ℚ), (51 / 37538 : ℚ), (12 / 18769 : ℚ), (20 / 18769 : ℚ), (9 / 18769 : ℚ), (14 / 18769 : ℚ), (55 / 150152 : ℚ), (31 / 37538 : ℚ), (37 / 75076 : ℚ), (33 / 37538 : ℚ), (27 / 75076 : ℚ), (39 / 75076 : ℚ), (15 / 75076 : ℚ), (9 / 75076 : ℚ), (3 / 150152 : ℚ), (0 : ℚ), (0 : ℚ), (3 / 150152 : ℚ), (9 / 75076 : ℚ), (15 / 75076 : ℚ), (39 / 75076 : ℚ), (27 / 75076 : ℚ), (33 / 37538 : ℚ), (37 / 75076 : ℚ), (31 / 37538 : ℚ), (55 / 150152 : ℚ), (14 / 18769 : ℚ), (9 / 18769 : ℚ), (20 / 18769 : ℚ), (12 / 18769 : ℚ), (51 / 37538 : ℚ), (45 / 75076 : ℚ), (33 / 37538 : ℚ), (27 / 75076 : ℚ), (15 / 37538 : ℚ), (9 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 150152 : ℚ), (0 : ℚ), (0 : ℚ), (3 / 150152 : ℚ), (3 / 75076 : ℚ), (9 / 37538 : ℚ), (21 / 75076 : ℚ), (27 / 37538 : ℚ), (27 / 75076 : ℚ), (21 / 37538 : ℚ), (17 / 75076 : ℚ), (9 / 37538 : ℚ), (5 / 75076 : ℚ), (1 / 75076 : ℚ), (1 / 75076 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 150152 : ℚ), (3 / 300304 : ℚ), (3 / 75076 : ℚ), (7 / 37538 : ℚ), (15 / 75076 : ℚ), (13 / 37538 : ℚ), (9 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 150152 : ℚ), (0 : ℚ), (0 : ℚ), (3 / 150152 : ℚ), (3 / 75076 : ℚ), (9 / 37538 : ℚ), (5 / 37538 : ℚ), (3 / 37538 : ℚ), (1 / 75076 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 75076 : ℚ), (0 : ℚ), (0 : ℚ), (1 / 75076 : ℚ), (1 / 18769 : ℚ), (4 / 18769 : ℚ), (5 / 37538 : ℚ), (7 / 18769 : ℚ)]
  b := [(2 / 18769 : ℚ), (1 / 37538 : ℚ), (2 / 56307 : ℚ), (1 / 37538 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 300304 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (9 / 150152 : ℚ), (1 / 37538 : ℚ), (1 / 18769 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (1 / 37538 : ℚ), (1 / 18769 : ℚ), (1 / 37538 : ℚ), (2 / 18769 : ℚ), (9 / 600608 : ℚ), (1 / 600608 : ℚ), (1 / 600608 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 600608 : ℚ), (1 / 37538 : ℚ), (2 / 18769 : ℚ), (1 / 37538 : ℚ), (1 / 18769 : ℚ), (1 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 18769 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 75076 : ℚ), (3 / 18769 : ℚ), (3 / 75076 : ℚ), (3 / 18769 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (1 / 37538 : ℚ), (2 / 18769 : ℚ), (1 / 37538 : ℚ), (2 / 18769 : ℚ), (1 / 75076 : ℚ), (1 / 18769 : ℚ), (1 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (27 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (27 / 300304 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (1 / 75076 : ℚ), (1 / 18769 : ℚ), (1 / 75076 : ℚ), (2 / 18769 : ℚ), (1 / 37538 : ℚ), (2 / 18769 : ℚ), (1 / 37538 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (3 / 18769 : ℚ), (3 / 75076 : ℚ), (3 / 18769 : ℚ), (3 / 75076 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 18769 : ℚ), (3 / 75076 : ℚ), (3 / 75076 : ℚ), (1 / 75076 : ℚ), (1 / 18769 : ℚ), (1 / 37538 : ℚ), (2 / 18769 : ℚ), (1 / 37538 : ℚ), (1 / 600608 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 600608 : ℚ), (1 / 600608 : ℚ), (9 / 600608 : ℚ), (2 / 18769 : ℚ), (1 / 37538 : ℚ), (1 / 18769 : ℚ), (1 / 37538 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (3 / 300304 : ℚ), (1 / 18769 : ℚ), (1 / 37538 : ℚ), (9 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 300304 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 150152 : ℚ), (1 / 37538 : ℚ), (2 / 56307 : ℚ), (1 / 37538 : ℚ), (2 / 18769 : ℚ)]

end Erdos1186Ex

namespace Erdos1186Ex

open Finset Erdos1186Day Erdos1186Night2 Erdos1186Night2M2

/-- The scale: `n = 1096 w`. -/
def nn (w : ℕ) : ℕ := 1096 * w

/-- `φ*` at scale `n = 1096 w`: the PRS 12-block colouring `ck (2w)` of `[1, n]`, as `±1`. -/
def sstar (w x : ℕ) : ℤ := sg (ck (2 * w)) x

/-- `1` if `1 ≤ 2y - x ≤ n` (`x` an end and `y` the middle of a 3-AP inside `[1, n]`, for `x, y ∈ [1, n]`), else `0`. -/
def rdI (n x y : ℕ) : ℤ := if 1 ≤ 2 * (y : ℤ) - x ∧ 2 * (y : ℤ) - x ≤ n then 1 else 0

/-- `Q_d(u) = Σ_{(x,y) ∈ R_d} u_x u_y` over `[1, n]²`. -/
def Qd (n : ℕ) (u : ℕ → ℤ) : ℤ := ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, rdI n x y * u x * u y

/-- `2 H_x = -s*_x (Σ_{y : (x,y) ∈ R_d} s*_y + Σ_{e : (e,x) ∈ R_d} s*_e)` (the claim's `h`, scaled: `H2 w x ≈ 2 n h(x/n)`). -/
def H2 (w x : ℕ) : ℤ :=
  -sstar w x * (∑ y ∈ Icc 1 (nn w), rdI (nn w) x y * sstar w y + ∑ e ∈ Icc 1 (nn w), rdI (nn w) e x * sstar w e)

/-- `σ` is a 0/1 indicator. -/
def IsInd (σ : ℕ → ℤ) : Prop := ∀ x, σ x = 0 ∨ σ x = 1

namespace Grid

/-- number of cells -/
def N (G : Grid) : ℕ := G.pts.length - 1
/-- left / right endpoint of cell `i` (0-based), in units of `1/1096` -/
def lo (G : Grid) (i : ℕ) : ℕ := G.pts.getD i 0
def hi (G : Grid) (i : ℕ) : ℕ := G.pts.getD (i + 1) 0
/-- length of cell `i` in units of `1/1096` -/
def len (G : Grid) (i : ℕ) : ℕ := G.hi i - G.lo i
/-- `w_i`, the length of cell `i` as a fraction of `[0, 1]` -/
def wt (G : Grid) (i : ℕ) : ℚ := (G.len i : ℚ) / 1096
def ai (G : Grid) (i : ℕ) : ℚ := G.a.getD i 0
def bi (G : Grid) (i : ℕ) : ℚ := G.b.getD i 0
/-- the sign of `φ*` on cell `i` (`c1` index of its first unit cell) -/
def sgn (G : Grid) (i : ℕ) : ℤ := sg c1 (G.lo i / 2 + 1)
/-- `4 · 1096² · area(R ∩ I_i × I_j)` from the exact unit-cell kernel `K4 1096` (`P1186M2.lean`, MODEL2 Lemma 1). -/
def A4 (G : Grid) (i j : ℕ) : ℕ := ∑ p ∈ Ioc (G.lo i) (G.hi i), ∑ q ∈ Ioc (G.lo j) (G.hi j), K4 1096 p q
/-- the points of cell `i` at scale `w`: `(lo_i w, hi_i w]` -/
def cell (G : Grid) (w i : ℕ) : Finset ℕ := Ioc (G.lo i * w) (G.hi i * w)

/-- `y_i(σ)`: the density of `σ` on cell `i` at scale `w`. -/
noncomputable def yv (G : Grid) (w : ℕ) (σ : ℕ → ℤ) (i : ℕ) : ℝ :=
  ((∑ x ∈ G.cell w i, σ x : ℤ) : ℝ) / ((G.len i * w : ℕ) : ℝ)

/-- The claim's Lemma 3 bound for the ordered cell pair `(i, j)`, with `P = w_i w_j y_i y_j`:
`max(0, P - A_out)` if the signs agree and `max(-A_in, -P)` if not (full and empty pairs are the cases
`A_out = 0` and `A_in = 0`). -/
noncomputable def pterm (G : Grid) (i j : ℕ) (yi yj : ℝ) : ℝ :=
  let P : ℝ := (G.wt i : ℝ) * G.wt j * yi * yj
  let Ain : ℝ := (G.A4 i j : ℝ) / (4 * 1096 ^ 2)
  let Aout : ℝ := (G.wt i : ℝ) * G.wt j - Ain
  if G.sgn i * G.sgn j = 1 then max 0 (P - Aout) else max (-Ain) (-P)

/-- The claim's finite lower bound `L(y)` (Lemmas 2-3). -/
noncomputable def Lval (G : Grid) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range G.N, ((G.ai i : ℝ) * y i + (G.bi i : ℝ) * y i ^ 2)
    + ∑ i ∈ range G.N, ∑ j ∈ range G.N, G.pterm i j (y i) (y j)

/-- `m = Σ w_i y_i` -/
noncomputable def mval (G : Grid) (y : ℕ → ℝ) : ℝ := ∑ i ∈ range G.N, (G.wt i : ℝ) * y i

/-- Well-formedness (decidable): endpoints `0 = p_0 < ... < p_N = 1096`, one `a` and one `b` per cell, and `φ*`
constant on every cell. -/
def WF (G : Grid) : Prop :=
  G.pts.head? = some 0 ∧ G.pts.getLast? = some 1096 ∧ G.pts.Pairwise (· < ·) ∧
    G.a.length = G.N ∧ G.b.length = G.N ∧
    ∀ i < G.N, ∀ k ∈ Ico (G.lo i) (G.hi i), c1 (k / 2 + 1) = c1 (G.lo i / 2 + 1)

instance (G : Grid) : Decidable G.WF := by unfold WF; infer_instance

end Grid

/-- Lemma 2 (bathtub), discrete, on every cell of `G`. -/
def BathOK (G : Grid) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ σ : ℕ → ℤ, IsInd σ → ∀ i < G.N,
    2 * (nn w : ℝ) ^ 2 * ((G.ai i : ℝ) * G.yv w σ i + (G.bi i : ℝ) * G.yv w σ i ^ 2) - C * w
      ≤ ((∑ x ∈ G.cell w i, H2 w x * σ x : ℤ) : ℝ)

/-- Lemma 3 (cell pairs), discrete, summed over all ordered pairs of cells of `G`. -/
def PairOK (G : Grid) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ σ : ℕ → ℤ, IsInd σ →
    (nn w : ℝ) ^ 2 * ∑ i ∈ range G.N, ∑ j ∈ range G.N, G.pterm i j (G.yv w σ i) (G.yv w σ j) - C * w
      ≤ (Qd (nn w) (fun x => sstar w x * σ x) : ℝ)

/-- The finite certificates: `L(y) ≥ 0` on `{y ∈ [0,1]^N : lo ≤ m ≤ hi}`. -/
def RegionLB (G : Grid) (lo hi : ℚ) : Prop :=
  ∀ y : ℕ → ℝ, (∀ i < G.N, 0 ≤ y i ∧ y i ≤ 1) → (lo : ℝ) ≤ G.mval y → G.mval y ≤ hi → 0 ≤ G.Lval y


end Erdos1186Ex

namespace Erdos1186Ex

open Finset Erdos1186Day Erdos1186Night2

/-- sign of the `k`-th unit cell (0-indexed, cell `k` = `(k w, (k+1) w]`). -/
def Usg (k : ℕ) : ℤ := sg c1 (k / 2 + 1)

/-- length of `[a, b) ∩ [0, k)`. -/
def segN (a b k : ℕ) : ℕ := (bif Nat.ble k b then k else b) - (bif Nat.ble k a then k else a)

/-- prefix sums of `Usg` (block edges `0, 56, 68, 124, 198, 316, 548, 780, 898, 972, 1028, 1040, 1096`). -/
def FU (k : ℕ) : ℤ :=
  (segN 0 56 k : ℤ) - segN 56 68 k + segN 68 124 k - segN 124 198 k + segN 198 316 k - segN 316 548 k
    + segN 548 780 k - segN 780 898 k + segN 898 972 k - segN 972 1028 k + segN 1028 1040 k - segN 1040 1096 k

theorem FU_zero : FU 0 = 0 := by decide +kernel

def chkFU (a b : ℕ) : Bool := (List.range' a (b - a)).all (fun k => decide (FU (k + 1) = FU k + Usg k))

theorem chkFU_a : chkFU 0 366 = true := by decide +kernel
theorem chkFU_b : chkFU 366 731 = true := by decide +kernel
theorem chkFU_c : chkFU 731 1096 = true := by decide +kernel

theorem FU_succ : ∀ k < 1096, FU (k + 1) = FU k + Usg k := by
  intro k hk
  have h : ∀ a b : ℕ, chkFU a b = true → a ≤ k → k < b → FU (k + 1) = FU k + Usg k := by
    intro a b hc hak hkb
    unfold chkFU at hc
    rw [List.all_eq_true] at hc
    have := hc k (by rw [List.mem_range']; exact ⟨k - a, by omega, by omega⟩)
    exact of_decide_eq_true this
  by_cases h1 : k < 366
  · exact h 0 366 chkFU_a (Nat.zero_le _) h1
  · by_cases h2 : k < 731
    · exact h 366 731 chkFU_b (by omega) h2
    · exact h 731 1096 chkFU_c (by omega) hk

theorem FU_1096 : FU 1096 = 0 := by decide +kernel

lemma Usg_pm (k : ℕ) : Usg k = 1 ∨ Usg k = -1 := by
  unfold Usg sg; split_ifs <;> simp

lemma Usg_pair (k : ℕ) : Usg (2 * k + 1) = Usg (2 * k) := by
  unfold Usg; congr 2; omega

end Erdos1186Ex

namespace Erdos1186Ex

open Finset Erdos1186Day Erdos1186Night2 Erdos1186Night2M2

lemma sstar_eq (w y : ℕ) (hw : 1 ≤ w) (hy : 1 ≤ y) : sstar w y = Usg ((y - 1) / w) := by
  unfold sstar Usg ck sg
  have h1 : (y + (2 * w - 1)) / (2 * w) = (y - 1) / w / 2 + 1 := by
    have e : y + (2 * w - 1) = (y - 1) + 2 * w := by omega
    rw [e, Nat.add_div_right _ (by omega : 0 < 2 * w), Nat.div_div_eq_div_mul, mul_comm w 2]
  show (if c1 ((y + (2 * w - 1)) / (2 * w)) = true then (1 : ℤ) else -1) = _
  rw [h1]

lemma pre_sstar (w : ℕ) (hw : 1 ≤ w) :
    ∀ m, m ≤ 1096 * w → pre (sstar w) m = w * FU (m / w) + ((m % w : ℕ) : ℤ) * Usg (m / w) := by
  intro m
  induction m with
  | zero => intro _; simp [pre_zero, FU_zero]
  | succ m ih =>
    intro hm
    have hm' : m ≤ 1096 * w := by omega
    rw [pre_succ, ih hm', sstar_eq w (m + 1) hw (by omega)]
    simp only [Nat.add_sub_cancel]
    have hqm : m = w * (m / w) + m % w := (Nat.div_add_mod m w).symm
    have hr : m % w < w := Nat.mod_lt _ (by omega)
    have hq : m / w < 1096 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    by_cases hlt : m % w + 1 < w
    · have h1 : (m + 1) / w = m / w ∧ (m + 1) % w = m % w + 1 :=
        (Nat.div_mod_unique (by omega)).2 ⟨by omega, hlt⟩
      rw [h1.1, h1.2]; push_cast; ring
    · have hw1 : m % w + 1 = w := by omega
      have h1 : (m + 1) / w = m / w + 1 ∧ (m + 1) % w = 0 :=
        (Nat.div_mod_unique (by omega)).2 ⟨by rw [Nat.mul_add]; omega, by omega⟩
      rw [h1.1, h1.2, FU_succ _ hq]
      have : ((m % w : ℕ) : ℤ) = (w : ℤ) - 1 := by omega
      rw [this]; push_cast; ring

/-- `pre (sstar w)` at `k w + r`, `0 ≤ r ≤ w`. -/
lemma pre_lin (w : ℕ) (hw : 1 ≤ w) (k r : ℕ) (hk : k ≤ 1095) (hr : r ≤ w) :
    pre (sstar w) (k * w + r) = w * FU k + r * Usg k := by
  rcases Nat.lt_or_ge r w with h | h
  · have h1 : (k * w + r) / w = k ∧ (k * w + r) % w = r :=
      (Nat.div_mod_unique (by omega)).2 ⟨by rw [mul_comm]; omega, h⟩
    rw [pre_sstar w hw _ (by nlinarith), h1.1, h1.2]
  · have hrw : r = w := le_antisymm hr h
    subst hrw
    have h1 : (k * r + r) / r = k + 1 ∧ (k * r + r) % r = 0 :=
      (Nat.div_mod_unique (by omega)).2 ⟨by rw [mul_comm]; ring, by omega⟩
    rw [pre_sstar r hw _ (by nlinarith), h1.1, h1.2, FU_succ k (by omega)]
    push_cast; ring

/-- the same at `2 k w + r`, `0 ≤ r ≤ 2w` (coarse cells have length `2w`). -/
lemma pre_lin2 (w : ℕ) (hw : 1 ≤ w) (k r : ℕ) (hk : k ≤ 547) (hr : r ≤ 2 * w) :
    pre (sstar w) (2 * k * w + r) = w * FU (2 * k) + r * Usg (2 * k) := by
  rcases le_or_gt r w with h | h
  · exact pre_lin w hw (2 * k) r (by omega) h
  · have e : 2 * k * w + r = (2 * k + 1) * w + (r - w) := by
      have : r = w + (r - w) := by omega
      nlinarith
    rw [e, pre_lin w hw (2 * k + 1) (r - w) (by omega) (by omega), Usg_pair, FU_succ (2 * k) (by omega)]
    have : ((r - w : ℕ) : ℤ) = (r : ℤ) - w := by omega
    rw [this]; ring

lemma rowsum (w x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ nn w) :
    ∑ y ∈ Icc 1 (nn w), rdI (nn w) x y * sstar w y
      = pre (sstar w) ((x + nn w) / 2) - pre (sstar w) (x / 2) := by
  have h1 : ∀ y ∈ Icc 1 (nn w), rdI (nn w) x y * sstar w y
      = if (x / 2 < y ∧ y ≤ (x + nn w) / 2) then sstar w y else 0 := by
    intro y _
    unfold rdI
    have hiff : (1 ≤ 2 * (y : ℤ) - x ∧ 2 * (y : ℤ) - x ≤ (nn w : ℤ)) ↔ (x / 2 < y ∧ y ≤ (x + nn w) / 2) := by
      omega
    by_cases h : x / 2 < y ∧ y ≤ (x + nn w) / 2
    · rw [if_pos (hiff.2 h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h2 : (Icc 1 (nn w)).filter (fun y => x / 2 < y ∧ y ≤ (x + nn w) / 2)
      = Ioc (x / 2) ((x + nn w) / 2) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h2, sum_Ioc_eq _ (by omega)]

lemma colsum (w x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ nn w) :
    ∑ e ∈ Icc 1 (nn w), rdI (nn w) e x * sstar w e
      = pre (sstar w) (min (nn w) (2 * x - 1)) - pre (sstar w) (2 * x - nn w - 1) := by
  have h1 : ∀ e ∈ Icc 1 (nn w), rdI (nn w) e x * sstar w e
      = if (2 * x - nn w - 1 < e ∧ e ≤ min (nn w) (2 * x - 1)) then sstar w e else 0 := by
    intro e he
    unfold rdI
    have hiff : (1 ≤ 2 * (x : ℤ) - e ∧ 2 * (x : ℤ) - e ≤ (nn w : ℤ))
        ↔ (2 * x - nn w - 1 < e ∧ e ≤ min (nn w) (2 * x - 1)) := by
      rw [Finset.mem_Icc] at he
      omega
    by_cases h : 2 * x - nn w - 1 < e ∧ e ≤ min (nn w) (2 * x - 1)
    · rw [if_pos (hiff.2 h), if_pos h]; ring
    · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]; ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h2 : (Icc 1 (nn w)).filter (fun e => 2 * x - nn w - 1 < e ∧ e ≤ min (nn w) (2 * x - 1))
      = Ioc (2 * x - nn w - 1) (min (nn w) (2 * x - 1)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [h2, sum_Ioc_eq _ (by omega)]

/-- Closed form of `H2` on the unit cell `p' + 1` (points `p' w + j`, `1 ≤ j ≤ w`), in terms of `Usg`, `FU`. -/
theorem H2_formula (w : ℕ) (hw : 1 ≤ w) (p' j : ℕ) (hp : p' ≤ 1095) (hj1 : 1 ≤ j) (hj2 : j ≤ w) :
    H2 w (p' * w + j)
      = - Usg p' * ((w : ℤ) * (FU (p' / 2 + 548) - FU (p' / 2))
          + ((((p' % 2) * w + j) / 2 : ℕ) : ℤ) * (Usg (p' / 2 + 548) - Usg (p' / 2))
          + (if p' < 548 then ((w : ℤ) * FU (2 * p') + (2 * (j : ℤ) - 1) * Usg (2 * p'))
             else -((w : ℤ) * FU (2 * (p' - 548)) + (2 * (j : ℤ) - 1) * Usg (2 * (p' - 548))))) := by
  have hnn : nn w = 1096 * w := rfl
  have hx1 : 1 ≤ p' * w + j := by omega
  have hpw : p' * w ≤ 1095 * w := Nat.mul_le_mul_right _ hp
  have hx2 : p' * w + j ≤ nn w := by rw [hnn]; nlinarith
  -- the sign at x
  have hs : sstar w (p' * w + j) = Usg p' := by
    rw [sstar_eq w _ hw hx1]
    congr 1
    have : p' * w + j - 1 = p' * w + (j - 1) := by omega
    rw [this]
    exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
  unfold H2
  rw [rowsum w _ hx1 hx2, colsum w _ hx1 hx2, hs]
  -- parity decomposition
  obtain ⟨k2, e, he, rfl⟩ : ∃ k2 e, e ≤ 1 ∧ p' = 2 * k2 + e := ⟨p' / 2, p' % 2, by omega, by omega⟩
  have hk2 : k2 ≤ 547 := by omega
  have hk2' : (2 * k2 + e) / 2 = k2 := by omega
  have he2 : (2 * k2 + e) % 2 = e := by omega
  rw [hk2', he2]
  set r := (e * w + j) / 2 with hr
  have hrw : r ≤ w := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; omega
    · have : e = 1 := by omega
      subst this; omega
  have ea1 : ((2 * k2 + e) * w + j + nn w) / 2 = (k2 + 548) * w + r := by
    have : (2 * k2 + e) * w + j + nn w = 2 * ((k2 + 548) * w) + (e * w + j) := by rw [hnn]; ring
    rw [this]; omega
  have ea2 : ((2 * k2 + e) * w + j) / 2 = k2 * w + r := by
    have : (2 * k2 + e) * w + j = 2 * (k2 * w) + (e * w + j) := by ring
    rw [this]; omega
  rw [ea1, ea2, pre_lin w hw (k2 + 548) r (by omega) hrw, pre_lin w hw k2 r (by omega) hrw]
  by_cases hlt : 2 * k2 + e < 548
  · rw [if_pos hlt]
    have hx : 2 * ((2 * k2 + e) * w + j) ≤ nn w := by
      have : (2 * k2 + e) * w ≤ 547 * w := Nat.mul_le_mul_right _ (by omega)
      rw [hnn]; nlinarith
    have e2 : 2 * (2 * k2 + e) * w = 2 * ((2 * k2 + e) * w) := by ring
    have ea3 : min (nn w) (2 * ((2 * k2 + e) * w + j) - 1) = 2 * (2 * k2 + e) * w + (2 * j - 1) := by
      rw [e2]
      have h : 2 * ((2 * k2 + e) * w + j) - 1 = 2 * ((2 * k2 + e) * w) + (2 * j - 1) := by omega
      rw [h]; exact min_eq_right (by omega)
    have ea4 : 2 * ((2 * k2 + e) * w + j) - nn w - 1 = 0 := by omega
    rw [ea3, ea4, pre_zero, pre_lin2 w hw (2 * k2 + e) (2 * j - 1) (by omega) (by omega)]
    have : ((2 * j - 1 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 := by omega
    rw [this]; ring
  · rw [if_neg hlt]
    obtain ⟨q, hq⟩ : ∃ q, 2 * k2 + e = 548 + q := ⟨2 * k2 + e - 548, by omega⟩
    have hq547 : q ≤ 547 := by omega
    have hx' : (2 * k2 + e) * w + j = 548 * w + (q * w + j) := by rw [hq]; ring
    have ea3 : min (nn w) (2 * ((2 * k2 + e) * w + j) - 1) = nn w := by
      apply min_eq_left; rw [hnn, hx']; omega
    have ea4 : 2 * ((2 * k2 + e) * w + j) - nn w - 1 = 2 * q * w + (2 * j - 1) := by
      rw [hx', hnn]
      have : 2 * (548 * w + (q * w + j)) = 1096 * w + 2 * q * w + 2 * j := by ring
      omega
    have hpre : pre (sstar w) (nn w) = 0 := by
      rw [hnn, pre_sstar w hw _ le_rfl, Nat.mul_div_cancel _ (by omega : 0 < w), Nat.mul_mod_left]
      simp [FU_1096]
    rw [ea3, ea4, hpre, pre_lin2 w hw q (2 * j - 1) hq547 (by omega)]
    have : ((2 * j - 1 : ℕ) : ℤ) = 2 * (j : ℤ) - 1 := by omega
    rw [this, show 2 * k2 + e - 548 = q by omega]; ring

/-- `(Usg (k+548) - Usg k) / 2 ∈ {-1, 0, 1}` for `k = p'/2`. -/
def Dd (p' : ℕ) : ℤ := (Usg (p' / 2 + 548) - Usg (p' / 2)) / 2
def Qa (p' : ℕ) : ℤ := if p' < 548 then FU (2 * p') else -FU (2 * (p' - 548))
def Qb (p' : ℕ) : ℤ := if p' < 548 then Usg (2 * p') else -Usg (2 * (p' - 548))

/-- the intercept `α` of the unit cell `p' + 1`: `H2 w (p' w + j) = α w + β j + ε`. -/
def alphaF (p' : ℕ) : ℤ :=
  - Usg p' * (FU (p' / 2 + 548) - FU (p' / 2) + ((p' % 2 : ℕ) : ℤ) * Dd p' + Qa p')
/-- the slope `β` of the unit cell `p' + 1`. -/
def betaF (p' : ℕ) : ℤ := - Usg p' * (Dd p' + 2 * Qb p')

lemma Dd_two (p' : ℕ) : Usg (p' / 2 + 548) - Usg (p' / 2) = 2 * Dd p' := by
  unfold Dd
  rcases Usg_pm (p' / 2 + 548) with h | h <;> rcases Usg_pm (p' / 2) with h' | h' <;> rw [h, h'] <;> norm_num

lemma Dd_bd (p' : ℕ) : -1 ≤ Dd p' ∧ Dd p' ≤ 1 := by
  have := Dd_two p'
  rcases Usg_pm (p' / 2 + 548) with h | h <;> rcases Usg_pm (p' / 2) with h' | h' <;> constructor <;> omega

lemma Qb_pm (p' : ℕ) : Qb p' = 1 ∨ Qb p' = -1 := by
  unfold Qb; split_ifs
  · exact Usg_pm _
  · rcases Usg_pm (2 * (p' - 548)) with h | h <;> simp [h]

/-- **`H2` is piecewise linear on unit cells**: `H2 w (p' w + j) = α w + β j + ε`, `|ε| ≤ 2`. -/
theorem H2_lin (w : ℕ) (hw : 1 ≤ w) (p' j : ℕ) (hp : p' ≤ 1095) (hj1 : 1 ≤ j) (hj2 : j ≤ w) :
    |(H2 w (p' * w + j) : ℤ) - (alphaF p' * w + betaF p' * j)| ≤ 2 := by
  rw [H2_formula w hw p' j hp hj1 hj2]
  have hQ : (if p' < 548 then ((w : ℤ) * FU (2 * p') + (2 * (j : ℤ) - 1) * Usg (2 * p'))
             else -((w : ℤ) * FU (2 * (p' - 548)) + (2 * (j : ℤ) - 1) * Usg (2 * (p' - 548))))
      = (w : ℤ) * Qa p' + (2 * (j : ℤ) - 1) * Qb p' := by
    unfold Qa Qb; split_ifs <;> ring
  rw [hQ]
  have hr2 : 2 * ((((p' % 2) * w + j) / 2 : ℕ) : ℤ) + ((((p' % 2) * w + j) % 2 : ℕ) : ℤ)
      = ((p' % 2 : ℕ) : ℤ) * w + j := by
    have hX : ∀ X : ℕ, 2 * ((X / 2 : ℕ) : ℤ) + ((X % 2 : ℕ) : ℤ) = (X : ℤ) := fun X => by omega
    have h := hX ((p' % 2) * w + j)
    rw [Nat.cast_add, Nat.cast_mul] at h
    exact h
  have hD := Dd_two p'
  have key : -Usg p' * ((w : ℤ) * (FU (p' / 2 + 548) - FU (p' / 2))
        + ((((p' % 2) * w + j) / 2 : ℕ) : ℤ) * (Usg (p' / 2 + 548) - Usg (p' / 2))
        + ((w : ℤ) * Qa p' + (2 * (j : ℤ) - 1) * Qb p'))
      - (alphaF p' * w + betaF p' * j)
      = Usg p' * ((((p' % 2) * w + j) % 2 : ℕ) * Dd p' + Qb p') := by
    unfold alphaF betaF
    rw [hD]
    linear_combination (-(Usg p') * Dd p') * hr2
  rw [key]
  have hδ : ((((p' % 2) * w + j) % 2 : ℕ) : ℤ) = 0 ∨ ((((p' % 2) * w + j) % 2 : ℕ) : ℤ) = 1 := by omega
  have hb := Dd_bd p'
  rw [abs_le]
  rcases Usg_pm p' with hU | hU <;> rcases Qb_pm p' with hQb | hQb <;> rcases hδ with hd | hd <;>
    rw [hU, hQb, hd] <;> constructor <;> linarith [hb.1, hb.2]

end Erdos1186Ex

namespace Erdos1186Ex

open Finset

/-- Discrete bathtub (layer cake): if `card {x ∈ I : g x < t} ≤ ρ t + κ` for all `t ≥ 0` and `g ≥ 0` on `I`, then every
`S ⊆ I` has `∑_S g ≥ (|S| - κ)₊² / (2ρ)`. -/
theorem bathtub {ι : Type*} [DecidableEq ι] (I : Finset ι) (g : ι → ℝ) (hg : ∀ x ∈ I, 0 ≤ g x)
    (ρ κ : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (hcount : ∀ t : ℝ, 0 ≤ t → ((I.filter fun x => g x < t).card : ℝ) ≤ ρ * t + κ) :
    ∀ S : Finset ι, S ⊆ I → (max ((S.card : ℝ) - κ) 0) ^ 2 / (2 * ρ) ≤ ∑ x ∈ S, g x := by
  intro S
  induction' hk : S.card with k ih generalizing S
  · intro _
    have hS : S = ∅ := Finset.card_eq_zero.mp hk
    subst hS
    simp only [Nat.cast_zero, zero_sub, Finset.sum_empty]
    have : max (-κ) 0 = 0 := max_eq_right (by linarith)
    rw [this]; simp
  · intro hSI
    have hne : S.Nonempty := by
      rw [← Finset.card_pos, hk]; exact Nat.succ_pos k
    obtain ⟨xs, hxs, hmax⟩ := Finset.exists_max_image S g hne
    have hcard' : (S.erase xs).card = k := by
      rw [Finset.card_erase_of_mem hxs, hk]; rfl
    have hsub' : S.erase xs ⊆ I := (Finset.erase_subset _ _).trans hSI
    have ih' := ih (S.erase xs) hcard' hsub'
    have hgx : 0 ≤ g xs := hg xs (hSI hxs)
    -- ρ g(xs) + κ ≥ k + 1
    have hlow : ((k + 1 : ℕ) : ℝ) ≤ ρ * g xs + κ := by
      by_contra hcon
      push_neg at hcon
      set η : ℝ := (((k + 1 : ℕ) : ℝ) - (ρ * g xs + κ)) / (2 * ρ) with hη
      have hηpos : 0 < η := by
        rw [hη]; apply div_pos; linarith; linarith
      have ht0 : 0 ≤ g xs + η := by linarith
      have hc := hcount (g xs + η) ht0
      have hsubf : S ⊆ I.filter fun x => g x < g xs + η := by
        intro x hx
        rw [Finset.mem_filter]
        exact ⟨hSI hx, by have := hmax x hx; linarith⟩
      have h1 : ((S.card : ℕ) : ℝ) ≤ ((I.filter fun x => g x < g xs + η).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubf
      rw [hk] at h1
      have h2 : ρ * (g xs + η) + κ < ((k + 1 : ℕ) : ℝ) := by
        have : ρ * η = (((k + 1 : ℕ) : ℝ) - (ρ * g xs + κ)) / 2 := by
          rw [hη]; field_simp
        nlinarith
      linarith
    rw [← Finset.add_sum_erase S g hxs]
    set A := max (((k + 1 : ℕ) : ℝ) - κ) 0 with hA
    set B := max ((k : ℝ) - κ) 0 with hB
    have hAle : A ≤ ρ * g xs := by
      rw [hA]; apply max_le; linarith; positivity
    have hAB : A ^ 2 ≤ B ^ 2 + 2 * A := by
      rcases le_total ((k : ℝ) - κ) 0 with h | h
      · have hB0 : B = 0 := by rw [hB]; exact max_eq_right h
        rw [hB0]
        rcases le_total ((k : ℝ) + 1 - κ) 0 with h' | h'
        · have : A = 0 := by rw [hA]; push_cast; exact max_eq_right h'
          rw [this]; norm_num
        · have : A = (k : ℝ) + 1 - κ := by rw [hA]; push_cast; exact max_eq_left h'
          rw [this]; nlinarith
      · have hB' : B = (k : ℝ) - κ := by rw [hB]; exact max_eq_left h
        have hA' : A = (k : ℝ) + 1 - κ := by rw [hA]; push_cast; exact max_eq_left (by linarith)
        rw [hB', hA']; nlinarith
    have hfin : A ^ 2 / (2 * ρ) ≤ B ^ 2 / (2 * ρ) + g xs := by
      have h3 : A ^ 2 / (2 * ρ) ≤ (B ^ 2 + 2 * A) / (2 * ρ) :=
        div_le_div_of_nonneg_right hAB (by positivity)
      have h4 : (B ^ 2 + 2 * A) / (2 * ρ) = B ^ 2 / (2 * ρ) + A / ρ := by field_simp
      have h5 : A / ρ ≤ g xs := by rw [div_le_iff₀ hρ]; linarith
      linarith
    linarith

/-- Counting the points of an arithmetic progression `j ↦ u j` (`|u j - u j'| = s |j - j'|`) in a window `[lo, hi)`. -/
theorem card_ap_le (w : ℕ) (u : ℕ → ℝ) (s lo hi : ℝ) (hs : 0 < s)
    (hu : ∀ j j', |u j - u j'| = s * |(j : ℝ) - j'|) :
    (((Icc 1 w).filter (fun j => lo ≤ u j ∧ u j < hi)).card : ℝ) ≤ max 0 ((hi - lo) / s) + 1 := by
  set T := (Icc 1 w).filter (fun j => lo ≤ u j ∧ u j < hi) with hT
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]; simp only [Finset.card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ max 0 ((hi - lo) / s) := le_max_left _ _
    linarith
  · have ha := T.min'_mem h
    have hb := T.max'_mem h
    set a := T.min' h with ha_def
    set b := T.max' h with hb_def
    have hab : a ≤ b := T.min'_le _ hb
    have hsub : T ⊆ Icc a b := fun x hx => mem_Icc.2 ⟨T.min'_le x hx, T.le_max' x hx⟩
    have hcard : T.card ≤ b + 1 - a := by
      have := Finset.card_le_card hsub
      simpa using this
    have hcardR : (T.card : ℝ) ≤ (b : ℝ) + 1 - a := by
      have : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) + 1 - a := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [← this]; exact_mod_cast hcard
    have hmb := (Finset.mem_filter.mp hb).2
    have hma := (Finset.mem_filter.mp ha).2
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hd : s * ((b : ℝ) - a) = |u b - u a| := by
      rw [hu b a, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (b : ℝ) - a)]
    have hlt : |u b - u a| < hi - lo := by
      rw [abs_lt]; constructor <;> linarith [hmb.1, hmb.2, hma.1, hma.2]
    have hpos : 0 < hi - lo := by
      have := abs_nonneg (u b - u a); linarith
    have : ((b : ℝ) - a) < (hi - lo) / s := by
      rw [lt_div_iff₀ hs]; linarith
    have h2 : (hi - lo) / s ≤ max 0 ((hi - lo) / s) := le_max_right _ _
    linarith

/-- The clamp `min 1 (max 0 ((z - d) / s))`. -/
noncomputable def ramp (d s z : ℝ) : ℝ := min 1 (max 0 ((z - d) / s))

/-- `ramp` with integer break-points is affine between consecutive integers. -/
theorem ramp_interp (d s : ℤ) (hs : 0 < s) (c : ℕ) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ramp d s ((c : ℝ) + θ) = (1 - θ) * ramp d s (c : ℝ) + θ * ramp d s ((c : ℝ) + 1) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  unfold ramp
  by_cases ha : (c : ℤ) + 1 ≤ d
  · have haR : (c : ℝ) + 1 ≤ d := by exact_mod_cast ha
    have e1 : max 0 (((c : ℝ) + θ - d) / s) = 0 := by
      apply max_eq_left; apply div_nonpos_of_nonpos_of_nonneg (by linarith) hsR.le
    have e2 : max 0 (((c : ℝ) - d) / s) = 0 := by
      apply max_eq_left; apply div_nonpos_of_nonpos_of_nonneg (by linarith) hsR.le
    have e3 : max 0 (((c : ℝ) + 1 - d) / s) = 0 := by
      apply max_eq_left; apply div_nonpos_of_nonpos_of_nonneg (by linarith) hsR.le
    rw [e1, e2, e3]; simp
  · by_cases hb : d + s ≤ (c : ℤ)
    · have hbR : (d : ℝ) + s ≤ c := by exact_mod_cast hb
      have e1 : min 1 (max 0 (((c : ℝ) + θ - d) / s)) = 1 := by
        apply min_eq_left
        apply le_max_of_le_right
        rw [le_div_iff₀ hsR]; linarith
      have e2 : min 1 (max 0 (((c : ℝ) - d) / s)) = 1 := by
        apply min_eq_left
        apply le_max_of_le_right
        rw [le_div_iff₀ hsR]; linarith
      have e3 : min 1 (max 0 (((c : ℝ) + 1 - d) / s)) = 1 := by
        apply min_eq_left
        apply le_max_of_le_right
        rw [le_div_iff₀ hsR]; linarith
      rw [e1, e2, e3]; ring
    · have hd : d ≤ (c : ℤ) := by omega
      have hcs : (c : ℤ) + 1 ≤ d + s := by omega
      have hdR : (d : ℝ) ≤ c := by exact_mod_cast hd
      have hcsR : (c : ℝ) + 1 ≤ d + s := by exact_mod_cast hcs
      have key : ∀ z : ℝ, (c : ℝ) ≤ z → z ≤ (c : ℝ) + 1 →
          min 1 (max 0 ((z - d) / s)) = (z - d) / s := by
        intro z hz1 hz2
        have hnn : 0 ≤ (z - d) / s := div_nonneg (by linarith) hsR.le
        have hle : (z - d) / s ≤ 1 := by rw [div_le_iff₀ hsR]; linarith
        rw [max_eq_right hnn, min_eq_right hle]
      rw [key _ (by linarith) (by linarith), key _ le_rfl (by linarith), key _ (by linarith) le_rfl]
      field_simp
      ring

/-- Level-count inequality between integers extends to all reals `τ ≥ 0`. -/
theorem ramp_sum_le {ι : Type*} (I : Finset ι) (d s : ι → ℤ) (hs : ∀ p ∈ I, 0 < s p) (ρ : ℝ)
    (h : ∀ c : ℕ, ∑ p ∈ I, ramp (d p) (s p) (c : ℝ) ≤ ρ * c) (τ : ℝ) (hτ : 0 ≤ τ) :
    ∑ p ∈ I, ramp (d p) (s p) τ ≤ ρ * τ := by
  set c := ⌊τ⌋₊ with hc
  set θ := τ - c with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ]; have := Nat.floor_le hτ; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; have := Nat.lt_floor_add_one τ; linarith
  have hτ' : τ = (c : ℝ) + θ := by rw [hθ]; ring
  have e : ∑ p ∈ I, ramp (d p) (s p) τ
      = (1 - θ) * ∑ p ∈ I, ramp (d p) (s p) (c : ℝ) + θ * ∑ p ∈ I, ramp (d p) (s p) ((c : ℝ) + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hτ']; exact ramp_interp (d p) (s p) (hs p hp) c θ hθ0 hθ1
  rw [e]
  have h1 := h c
  have h2 := h (c + 1)
  push_cast at h2
  nlinarith

theorem ramp_nonneg (d s z : ℝ) : 0 ≤ ramp d s z := by
  unfold ramp; exact le_min zero_le_one (le_max_left _ _)

theorem ramp_le_one (d s z : ℝ) : ramp d s z ≤ 1 := by
  unfold ramp; exact min_le_left _ _

theorem ramp_zero_of (d s : ℤ) (hs : 0 < s) (hd : 0 ≤ d) : ramp d s 0 = 0 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hdR : (0 : ℝ) ≤ d := by exact_mod_cast hd
  unfold ramp
  have : max 0 (((0 : ℝ) - d) / s) = 0 :=
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hsR.le)
  rw [this]; norm_num

theorem ramp_one_of (d s : ℤ) (hs : 0 < s) (z : ℝ) (h : (d : ℝ) + s ≤ z) : ramp d s z = 1 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  unfold ramp
  apply min_eq_left
  apply le_max_of_le_right
  rw [le_div_iff₀ hsR]; linarith

/-- one step of the level-count function: it rises by `1/s` while the level is inside the ramp. -/
theorem ramp_succ (d s : ℤ) (hs : 0 < s) (c : ℕ) :
    ramp d s ((c : ℝ) + 1) = ramp d s (c : ℝ) + (if d ≤ (c : ℤ) ∧ (c : ℤ) < d + s then 1 / (s : ℝ) else 0) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  by_cases ha : (c : ℤ) + 1 ≤ d
  · have haR : (c : ℝ) + 1 ≤ d := by exact_mod_cast ha
    have e1 : ramp d s ((c : ℝ) + 1) = 0 := by
      unfold ramp
      have : max 0 ((((c : ℝ) + 1) - d) / s) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hsR.le)
      rw [this]; norm_num
    have e2 : ramp d s (c : ℝ) = 0 := by
      unfold ramp
      have : max 0 (((c : ℝ) - d) / s) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hsR.le)
      rw [this]; norm_num
    have e3 : ¬ (d ≤ (c : ℤ) ∧ (c : ℤ) < d + s) := by omega
    rw [e1, e2, if_neg e3]; ring
  · by_cases hb : d + s ≤ (c : ℤ)
    · have hbR : (d : ℝ) + s ≤ c := by exact_mod_cast hb
      rw [ramp_one_of d s hs _ (by linarith), ramp_one_of d s hs _ hbR]
      have e3 : ¬ (d ≤ (c : ℤ) ∧ (c : ℤ) < d + s) := by omega
      rw [if_neg e3]; ring
    · have hd : d ≤ (c : ℤ) := by omega
      have hcs : (c : ℤ) + 1 ≤ d + s := by omega
      have hdR : (d : ℝ) ≤ c := by exact_mod_cast hd
      have hcsR : (c : ℝ) + 1 ≤ d + s := by exact_mod_cast hcs
      have key : ∀ z : ℝ, (c : ℝ) ≤ z → z ≤ (c : ℝ) + 1 →
          ramp d s z = (z - d) / s := by
        intro z hz1 hz2
        unfold ramp
        have hnn : 0 ≤ (z - d) / s := div_nonneg (by linarith) hsR.le
        have hle : (z - d) / s ≤ 1 := by rw [div_le_iff₀ hsR]; linarith
        rw [max_eq_right hnn, min_eq_right hle]
      rw [key _ (by linarith) le_rfl, key _ le_rfl (by linarith), if_pos ⟨hd, by omega⟩]
      field_simp
      ring

/-- the slope bound at integer levels gives the level-count bound `∑ ramp ≤ ρ c` at every integer `c`. -/
theorem level_count {ι : Type*} (I : Finset ι) (d s : ι → ℤ) (hs : ∀ p ∈ I, 0 < s p) (hd : ∀ p ∈ I, 0 ≤ d p)
    (K : ℕ) (hK : ∀ p ∈ I, d p + s p ≤ (K : ℤ)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hinc : ∀ c : ℕ, c < K →
      ∑ p ∈ I, (if d p ≤ (c : ℤ) ∧ (c : ℤ) < d p + s p then 1 / (s p : ℝ) else 0) ≤ ρ) :
    ∀ c : ℕ, ∑ p ∈ I, ramp (d p) (s p) (c : ℝ) ≤ ρ * c := by
  have step : ∀ c : ℕ, c ≤ K → ∑ p ∈ I, ramp (d p) (s p) (c : ℝ) ≤ ρ * c := by
    intro c
    induction c with
    | zero =>
      intro _
      have : ∑ p ∈ I, ramp (d p) (s p) ((0 : ℕ) : ℝ) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        push_cast
        exact ramp_zero_of _ _ (hs p hp) (hd p hp)
      rw [this]; simp
    | succ c ih =>
      intro hc
      have h1 := ih (by omega)
      have h2 := hinc c (by omega)
      have e : ∑ p ∈ I, ramp (d p) (s p) (((c + 1 : ℕ)) : ℝ)
          = ∑ p ∈ I, ramp (d p) (s p) (c : ℝ)
            + ∑ p ∈ I, (if d p ≤ (c : ℤ) ∧ (c : ℤ) < d p + s p then 1 / (s p : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        push_cast
        exact ramp_succ (d p) (s p) (hs p hp) c
      rw [e]; push_cast; nlinarith
  intro c
  by_cases hc : c ≤ K
  · exact step c hc
  · push_neg at hc
    have hall : ∀ c' : ℕ, K ≤ c' → ∑ p ∈ I, ramp (d p) (s p) (c' : ℝ) = (I.card : ℝ) := by
      intro c' hc'
      have : ∀ p ∈ I, ramp (d p) (s p) (c' : ℝ) = 1 := by
        intro p hp
        apply ramp_one_of _ _ (hs p hp)
        have h1 := hK p hp
        have h2 : ((d p + s p : ℤ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h1
        have h3 : (K : ℝ) ≤ c' := by exact_mod_cast hc'
        push_cast at h2
        linarith
      rw [Finset.sum_congr rfl this]; simp
    rw [hall c hc.le]
    have := step K le_rfl
    rw [hall K le_rfl] at this
    have hKc : (K : ℝ) ≤ c := by exact_mod_cast hc.le
    nlinarith

/-- number of points of an arithmetic progression below `t`, compared with the ramp. -/
theorem piece_count (w : ℕ) (hw : 1 ≤ w) (u : ℕ → ℝ) (d s : ℤ) (hs : 0 < s)
    (hu : ∀ j j', |u j - u j'| = (s : ℝ) * |(j : ℝ) - j'|)
    (hlo : ∀ j ∈ Icc 1 w, (d : ℝ) * w ≤ u j) (t : ℝ) :
    (((Icc 1 w).filter (fun j => u j < t)).card : ℝ) ≤ (w : ℝ) * ramp d s (t / w) + 1 := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  set F := (Icc 1 w).filter (fun j => u j < t) with hF
  have h1 : (F.card : ℝ) ≤ w := by
    have : F.card ≤ (Icc 1 w).card := Finset.card_filter_le _ _
    have h' : F.card ≤ w := by simpa using this
    exact_mod_cast h'
  have h2 : (F.card : ℝ) ≤ max 0 ((t - d * w) / s) + 1 := by
    have hsub : F ⊆ (Icc 1 w).filter (fun j => (d : ℝ) * w ≤ u j ∧ u j < t) := by
      intro j hj
      rw [hF, Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      exact ⟨hj.1, hlo j hj.1, hj.2⟩
    have hc : (F.card : ℝ) ≤ (((Icc 1 w).filter (fun j => (d : ℝ) * w ≤ u j ∧ u j < t)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have := card_ap_le w u (s : ℝ) ((d : ℝ) * w) t hsR hu
    linarith
  have hr0 : 0 ≤ ramp d s (t / w) := ramp_nonneg _ _ _
  have hY : ((t / w) - d) / s = ((t - d * w) / s) / w := by field_simp
  rcases le_or_gt ((t - d * w) / s) 0 with hY0 | hY0
  · have : max 0 ((t - d * w) / s) = 0 := max_eq_left hY0
    rw [this] at h2
    nlinarith
  · rw [max_eq_right hY0.le] at h2
    by_cases hYw : (t - d * w) / s ≤ w
    · have hr : ramp d s (t / w) = ((t - d * w) / s) / w := by
        unfold ramp
        rw [hY]
        have hnn : 0 ≤ ((t - d * w) / s) / w := div_nonneg hY0.le hwR.le
        have hle : ((t - d * w) / s) / w ≤ 1 := by rw [div_le_iff₀ hwR]; linarith
        rw [max_eq_right hnn, min_eq_right hle]
      rw [hr]
      have : (w : ℝ) * (((t - d * w) / s) / w) = (t - d * w) / s := by field_simp
      rw [this]; exact h2
    · push_neg at hYw
      have hr : ramp d s (t / w) = 1 := by
        unfold ramp
        rw [hY]
        have : 1 ≤ ((t - d * w) / s) / w := by rw [le_div_iff₀ hwR]; linarith
        rw [max_eq_right (by linarith)]
        exact min_eq_left this
      rw [hr]; linarith

end Erdos1186Ex

namespace Erdos1186Ex

def nuTab24 : List ℤ := [56, 40, 32, 16, 8, 0, 0, 8, 0, 0, 8, 16, 40, 36, 24, 12, 0, 0, 12, 24, 36, 52, 60, 28, 16, 12, 8, 0, 0, 8, 16, 20, 36, 68, 84, 108, 108, 84, 36, 24, 12, 0, 0, 12, 24, 36, 60, 108, 132, 180, 204, 192, 160, 144, 112, 110, 124, 148, 132, 108, 78, 60, 24, 12, 0, 0, 12, 24, 60, 78, 108, 132, 148, 124, 110, 112, 144, 160, 192, 204, 180, 132, 108, 60, 36, 24, 12, 0, 0, 12, 24, 36, 84, 108, 108, 84, 68, 36, 20, 16, 8, 0, 0, 8, 12, 16, 28, 60, 52, 36, 24, 12, 0, 0, 12, 24, 36, 40, 16, 8, 0, 0, 8, 0, 0, 8, 16, 32, 40, 56]
def tTab24 : List ℕ := [3, 3, 9, 3, 3, 3, 3, 6, 3, 3, 3, 3, 3, 6, 2, 2, 2, 2, 2, 2, 3, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 3, 3, 3, 3, 6, 6, 6, 8, 2, 8, 2, 2, 2, 2, 2, 2, 2, 2, 8, 2, 8, 6, 6, 6, 3, 3, 3, 3, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8, 6, 6, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 3, 2, 2, 2, 2, 2, 2, 6, 3, 3, 3, 3, 3, 6, 3, 3, 3, 3, 9, 3, 3]


end Erdos1186Ex

namespace Erdos1186Ex

/-- the least value of the profile on unit cell `p'`: `min (α, α+β)` (the profile is `α + β θ`, `θ ∈ [0,1]`). -/
def dd (p' : ℕ) : ℤ := if alphaF p' ≤ alphaF p' + betaF p' then alphaF p' else alphaF p' + betaF p'
/-- the absolute slope `|β|` of unit cell `p'`. -/
def ss (p' : ℕ) : ℕ := (betaF p').natAbs

/-- the pieces `(e, s)` of the cells `lo, lo+1, …, lo+n-1`: offset of the least value above `ν`, and `|β|`. -/
def pcsL (ν : ℤ) (lo : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => ((dd lo - ν).toNat, ss lo) :: pcsL ν (lo + 1) n

/-- six times the slope of the level-count function at level `c`. -/
def S6 (l : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  (l.map (fun q => bif Nat.ble q.1 c && Nat.blt c (q.1 + q.2) then 6 / q.2 else 0)).sum

/-- `P 0 && … && P (n-1)` -/
def allBelow (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow P n && P n

/-- the certificate check for cell `i` of `G` with tables `nuT`, `tT`. -/
def cellChk (G : Grid) (nuT : List ℤ) (tT : List ℕ) (i : ℕ) : Bool :=
  decide (0 < G.len i) && decide (G.hi i ≤ 1096) && decide (0 < tT.getD i 0) &&
  decide (G.ai i * (1096 * 2192) ≤ ((G.len i : ℕ) : ℚ) * (nuT.getD i 0)) &&
  decide (G.bi i * (4 * 1096 ^ 2) * ((tT.getD i 0 : ℕ) : ℚ) ≤ 6 * ((G.len i : ℕ) : ℚ) ^ 2) &&
  (List.range' (G.lo i) (G.len i)).all
    (fun p' => decide (nuT.getD i 0 ≤ dd p') && decide (0 < ss p') && (6 % ss p' == 0) &&
      Nat.ble ((dd p' - nuT.getD i 0).toNat + ss p') (3 * G.len i)) &&
  allBelow (fun c => Nat.ble (S6 (pcsL (nuT.getD i 0) (G.lo i) (G.len i)) c) (tT.getD i 0)) (3 * G.len i)

/-- `cellChk` on the cells `a, …, b-1`. -/
def chkRange (G : Grid) (nuT : List ℤ) (tT : List ℕ) (a b : ℕ) : Bool :=
  (List.range' a (b - a)).all (cellChk G nuT tT)

end Erdos1186Ex

namespace Erdos1186Ex

open Finset Erdos1186Day Erdos1186Night2 Erdos1186Night2M2

/-- the linear model of `H2` at the point `x` (unit cell `(x-1)/w`, offset `(x-1)%w + 1`). -/
noncomputable def linX (w x : ℕ) : ℝ :=
  (alphaF ((x - 1) / w) : ℝ) * w + (betaF ((x - 1) / w) : ℝ) * (((x - 1) % w + 1 : ℕ) : ℝ)

lemma split_pt (w : ℕ) (hw : 1 ≤ w) (x : ℕ) (hx : 1 ≤ x) :
    x = ((x - 1) / w) * w + ((x - 1) % w + 1) ∧ (x - 1) % w + 1 ≤ w := by
  have h1 := Nat.div_add_mod (x - 1) w
  have h2 : (x - 1) % w < w := Nat.mod_lt _ (by omega)
  have h3 : (x - 1) / w * w = w * ((x - 1) / w) := Nat.mul_comm _ _
  constructor <;> omega

lemma H2_linX (w : ℕ) (hw : 1 ≤ w) (x : ℕ) (hx1 : 1 ≤ x) (hx2 : x ≤ 1096 * w) :
    |(H2 w x : ℝ) - linX w x| ≤ 2 := by
  obtain ⟨hxe, hj⟩ := split_pt w hw x hx1
  have hp : (x - 1) / w ≤ 1095 := by
    have : (x - 1) / w < 1096 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    omega
  have h := H2_lin w hw ((x - 1) / w) ((x - 1) % w + 1) hp (by omega) hj
  rw [← hxe] at h
  unfold linX
  have h2 : |((H2 w x : ℤ) : ℝ) - ((alphaF ((x - 1) / w) * w
      + betaF ((x - 1) / w) * (((x - 1) % w + 1 : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast h
  push_cast at h2 ⊢
  exact h2

/-- the profile of the unit cell `p'` above the level `ν w`, as a function of the offset `j`. -/
noncomputable def uP (w : ℕ) (ν : ℤ) (p' : ℕ) (j : ℕ) : ℝ :=
  (alphaF p' : ℝ) * w + (betaF p' : ℝ) * j - (ν : ℝ) * w

lemma ss_cast (p' : ℕ) : (((ss p' : ℕ) : ℤ) : ℝ) = |(betaF p' : ℝ)| := by
  unfold ss; rw [Int.natCast_natAbs, Int.cast_abs]

lemma uP_dist (w : ℕ) (ν : ℤ) (p' j j' : ℕ) :
    |uP w ν p' j - uP w ν p' j'| = (((ss p' : ℕ) : ℤ) : ℝ) * |(j : ℝ) - j'| := by
  unfold uP
  have : (alphaF p' : ℝ) * w + betaF p' * j - ν * w - ((alphaF p' : ℝ) * w + betaF p' * j' - ν * w)
      = (betaF p' : ℝ) * ((j : ℝ) - j') := by ring
  rw [this, abs_mul, ss_cast]

lemma uP_lo (w : ℕ) (ν : ℤ) (p' j : ℕ) (hj2 : j ≤ w) :
    (((dd p' - ν : ℤ)) : ℝ) * w ≤ uP w ν p' j := by
  unfold uP dd
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hjw : (j : ℝ) ≤ w := by exact_mod_cast hj2
  split_ifs with h
  · have hb : (0 : ℝ) ≤ betaF p' := by
      have : 0 ≤ betaF p' := by omega
      exact_mod_cast this
    push_cast
    nlinarith
  · have hb : (betaF p' : ℝ) < 0 := by
      have : betaF p' < 0 := by omega
      exact_mod_cast this
    push_cast
    nlinarith

lemma piece_count' (w : ℕ) (hw : 1 ≤ w) (ν : ℤ) (p' : ℕ) (hs : 0 < ss p') (t : ℝ) :
    (((Icc 1 w).filter (fun j => uP w ν p' j < t)).card : ℝ)
      ≤ (w : ℝ) * ramp ((dd p' - ν : ℤ) : ℝ) (((ss p' : ℕ) : ℤ) : ℝ) (t / w) + 1 :=
  piece_count w hw (uP w ν p') (dd p' - ν) ((ss p' : ℕ) : ℤ) (by exact_mod_cast hs) (uP_dist w ν p')
    (fun j hj => uP_lo w ν p' j (Finset.mem_Icc.1 hj).2) t

/-- a point of the cell lies in a unit cell of the cell. -/
lemma mem_piece (w : ℕ) (hw : 1 ≤ w) (lo L x : ℕ) (hx : x ∈ Ioc (lo * w) ((lo + L) * w)) :
    (x - 1) / w ∈ Ico lo (lo + L) := by
  rw [Finset.mem_Ioc] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [Finset.mem_Ico]
  constructor
  · rw [Nat.le_div_iff_mul_le (by omega)]; omega
  · rw [Nat.div_lt_iff_lt_mul (by omega)]; omega

lemma inc_eq (p' : ℕ) (ν : ℤ) (hnu : ν ≤ dd p') (hs : 0 < ss p') (h6 : 6 % ss p' = 0) (c : ℕ) :
    (if dd p' - ν ≤ (c : ℤ) ∧ (c : ℤ) < (dd p' - ν) + ((ss p' : ℕ) : ℤ)
        then 1 / (((ss p' : ℕ) : ℤ) : ℝ) else 0)
      = (((if (dd p' - ν).toNat ≤ c ∧ c < (dd p' - ν).toNat + ss p' then 6 / ss p' else 0 : ℕ)) : ℝ) / 6 := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = dd p' - ν := ⟨(dd p' - ν).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hte : (dd p' - ν).toNat = e := by omega
  rw [hte, ← he]
  have hcond : ((e : ℤ) ≤ (c : ℤ) ∧ (c : ℤ) < (e : ℤ) + ((ss p' : ℕ) : ℤ)) ↔ (e ≤ c ∧ c < e + ss p') := by
    constructor <;> (intro h; omega)
  by_cases h : e ≤ c ∧ c < e + ss p'
  · rw [if_pos (hcond.2 h), if_pos h]
    have hdvd : ss p' ∣ 6 := Nat.dvd_of_mod_eq_zero h6
    have hsR : (ss p' : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [Nat.cast_div hdvd hsR, Int.cast_natCast]
    push_cast
    field_simp
  · rw [if_neg (fun h' => h (hcond.1 h')), if_neg h]
    simp

lemma cell_count (w : ℕ) (hw : 1 ≤ w) (lo L : ℕ) (ν : ℤ) (T : ℕ)
    (hnu : ∀ p' ∈ Ico lo (lo + L), ν ≤ dd p')
    (hpc : ∀ p' ∈ Ico lo (lo + L), 0 < ss p' ∧ 6 % ss p' = 0 ∧ (dd p' - ν).toNat + ss p' ≤ 3 * L)
    (hlev : ∀ c < 3 * L, ∑ p' ∈ Ico lo (lo + L),
        (if (dd p' - ν).toNat ≤ c ∧ c < (dd p' - ν).toNat + ss p' then 6 / ss p' else 0) ≤ T)
    (t : ℝ) (ht : 0 ≤ t) :
    (((Ioc (lo * w) ((lo + L) * w)).filter (fun x => linX w x - ν * w < t)).card : ℝ)
      ≤ (T / 6 : ℝ) * t + L := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hsub : (Ioc (lo * w) ((lo + L) * w)).filter (fun x => linX w x - ν * w < t) ⊆
      (Ico lo (lo + L)).biUnion (fun p' =>
        ((Icc 1 w).filter (fun j => uP w ν p' j < t)).image (fun j => p' * w + j)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hxI, h3⟩ := hx
    have hxI' := Finset.mem_Ioc.1 hxI
    obtain ⟨hxe, hj⟩ := split_pt w hw x (by omega)
    rw [Finset.mem_biUnion]
    refine ⟨(x - 1) / w, mem_piece w hw lo L x hxI, ?_⟩
    rw [Finset.mem_image]
    refine ⟨(x - 1) % w + 1, ?_, hxe.symm⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, hj⟩, ?_⟩
    have : uP w ν ((x - 1) / w) ((x - 1) % w + 1) = linX w x - ν * w := by unfold uP linX; ring
    rw [this]; exact h3
  have hcardN : ((Ioc (lo * w) ((lo + L) * w)).filter (fun x => linX w x - ν * w < t)).card
      ≤ ∑ p' ∈ Ico lo (lo + L), ((Icc 1 w).filter (fun j => uP w ν p' j < t)).card :=
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_biUnion_le
      _ ≤ _ := Finset.sum_le_sum (fun p' _ => Finset.card_image_le)
  have hcardR : (((Ioc (lo * w) ((lo + L) * w)).filter (fun x => linX w x - ν * w < t)).card : ℝ)
      ≤ ∑ p' ∈ Ico lo (lo + L), (((Icc 1 w).filter (fun j => uP w ν p' j < t)).card : ℝ) := by
    exact_mod_cast hcardN
  have hpiece : ∀ p' ∈ Ico lo (lo + L), (((Icc 1 w).filter (fun j => uP w ν p' j < t)).card : ℝ)
      ≤ (w : ℝ) * ramp ((dd p' - ν : ℤ) : ℝ) (((ss p' : ℕ) : ℤ) : ℝ) (t / w) + 1 :=
    fun p' hp => piece_count' w hw ν p' (hpc p' hp).1 t
  have hsum := Finset.sum_le_sum hpiece
  have hinc : ∀ c : ℕ, c < 3 * L → ∑ p' ∈ Ico lo (lo + L),
      (if dd p' - ν ≤ (c : ℤ) ∧ (c : ℤ) < (dd p' - ν) + ((ss p' : ℕ) : ℤ)
        then 1 / (((ss p' : ℕ) : ℤ) : ℝ) else 0) ≤ (T : ℝ) / 6 := by
    intro c hc
    have e : ∑ p' ∈ Ico lo (lo + L),
        (if dd p' - ν ≤ (c : ℤ) ∧ (c : ℤ) < (dd p' - ν) + ((ss p' : ℕ) : ℤ)
          then 1 / (((ss p' : ℕ) : ℤ) : ℝ) else 0)
        = ((∑ p' ∈ Ico lo (lo + L),
            (if (dd p' - ν).toNat ≤ c ∧ c < (dd p' - ν).toNat + ss p' then 6 / ss p' else 0) : ℕ) : ℝ) / 6 := by
      rw [Nat.cast_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro p' hp
      exact inc_eq p' ν (hnu p' hp) (hpc p' hp).1 (hpc p' hp).2.1 c
    rw [e]
    have h1 := hlev c hc
    have h2 : ((∑ p' ∈ Ico lo (lo + L),
            (if (dd p' - ν).toNat ≤ c ∧ c < (dd p' - ν).toNat + ss p' then 6 / ss p' else 0) : ℕ) : ℝ)
        ≤ T := by exact_mod_cast h1
    linarith
  have hramp : ∑ p' ∈ Ico lo (lo + L), ramp ((dd p' - ν : ℤ) : ℝ) (((ss p' : ℕ) : ℤ) : ℝ) (t / w)
      ≤ ((T : ℝ) / 6) * (t / w) := by
    apply ramp_sum_le (Ico lo (lo + L)) (fun p' => dd p' - ν) (fun p' => ((ss p' : ℕ) : ℤ))
      (fun p' hp => by show (0 : ℤ) < ((ss p' : ℕ) : ℤ); exact_mod_cast (hpc p' hp).1) ((T : ℝ) / 6)
      (level_count (Ico lo (lo + L)) (fun p' => dd p' - ν) (fun p' => ((ss p' : ℕ) : ℤ))
        (fun p' hp => by show (0 : ℤ) < ((ss p' : ℕ) : ℤ); exact_mod_cast (hpc p' hp).1)
        (fun p' hp => by have := hnu p' hp; (try simp only); omega)
        (3 * L)
        (fun p' hp => by have := (hpc p' hp).2.2; have := hnu p' hp; (try simp only); omega)
        ((T : ℝ) / 6) (by positivity) hinc)
      (t / w) (div_nonneg ht hwR.le)
  have hconst : ∑ p' ∈ Ico lo (lo + L), (1 : ℝ) = L := by simp
  have hexp : ∑ p' ∈ Ico lo (lo + L),
      ((w : ℝ) * ramp ((dd p' - ν : ℤ) : ℝ) (((ss p' : ℕ) : ℤ) : ℝ) (t / w) + 1)
      = (w : ℝ) * ∑ p' ∈ Ico lo (lo + L), ramp ((dd p' - ν : ℤ) : ℝ) (((ss p' : ℕ) : ℤ) : ℝ) (t / w) + L := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hconst]
  have hmul : (w : ℝ) * ∑ p' ∈ Ico lo (lo + L), ramp ((dd p' - ν : ℤ) : ℝ) (((ss p' : ℕ) : ℤ) : ℝ) (t / w)
      ≤ (T / 6 : ℝ) * t := by
    have h1 := mul_le_mul_of_nonneg_left hramp hwR.le
    have h2 : (w : ℝ) * (((T : ℝ) / 6) * (t / w)) = (T / 6 : ℝ) * t := by field_simp
    linarith
  linarith

/-- **Lemma 2 (bathtub) on one cell, discrete.**  `S` is the support of the indicator `σ` in the cell
`(lo w, (lo+L) w]`. -/
lemma cell_core (w : ℕ) (hw : 1 ≤ w) (lo L : ℕ) (hL : lo + L ≤ 1096) (ν : ℤ) (T : ℕ) (hT : 0 < T)
    (hnu : ∀ p' ∈ Ico lo (lo + L), ν ≤ dd p')
    (hpc : ∀ p' ∈ Ico lo (lo + L), 0 < ss p' ∧ 6 % ss p' = 0 ∧ (dd p' - ν).toNat + ss p' ≤ 3 * L)
    (hlev : ∀ c < 3 * L, ∑ p' ∈ Ico lo (lo + L),
        (if (dd p' - ν).toNat ≤ c ∧ c < (dd p' - ν).toNat + ss p' then 6 / ss p' else 0) ≤ T)
    (σ : ℕ → ℤ) (hσ : IsInd σ) :
    (ν : ℝ) * w * (((Ioc (lo * w) ((lo + L) * w)).filter (fun x => σ x = 1)).card : ℝ)
      + 3 * (((Ioc (lo * w) ((lo + L) * w)).filter (fun x => σ x = 1)).card : ℝ) ^ 2 / T
      - (6 * (L : ℝ) ^ 2 + 2 * L) * w
      ≤ ((∑ x ∈ Ioc (lo * w) ((lo + L) * w), H2 w x * σ x : ℤ) : ℝ) := by
  set I := Ioc (lo * w) ((lo + L) * w) with hI
  set S := I.filter (fun x => σ x = 1) with hS
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hSI : S ⊆ I := Finset.filter_subset _ _
  have hsum : ∑ x ∈ I, H2 w x * σ x = ∑ x ∈ S, H2 w x := by
    rw [hS, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    rcases hσ x with h | h <;> simp [h]
  have hpt : ∀ x ∈ I, 1 ≤ x ∧ x ≤ 1096 * w := by
    intro x hx
    have hx' := Finset.mem_Ioc.1 hx
    refine ⟨by omega, ?_⟩
    calc x ≤ (lo + L) * w := hx'.2
      _ ≤ 1096 * w := Nat.mul_le_mul_right w hL
  have hg : ∀ x ∈ I, 0 ≤ linX w x - ν * w := by
    intro x hx
    have hx' := Finset.mem_Ioc.1 hx
    obtain ⟨hxe, hj⟩ := split_pt w hw x (by omega)
    have hp := mem_piece w hw lo L x hx
    have h1 := uP_lo w ν ((x - 1) / w) ((x - 1) % w + 1) hj
    have h2 : uP w ν ((x - 1) / w) ((x - 1) % w + 1) = linX w x - ν * w := by unfold uP linX; ring
    have h3 : (0 : ℝ) ≤ ((dd ((x - 1) / w) - ν : ℤ) : ℝ) := by
      have := hnu _ hp
      have : (0 : ℤ) ≤ dd ((x - 1) / w) - ν := by omega
      exact_mod_cast this
    have : 0 ≤ ((dd ((x - 1) / w) - ν : ℤ) : ℝ) * w := mul_nonneg h3 hwR.le
    linarith
  have hb := bathtub I (fun x => linX w x - ν * w) hg ((T : ℝ) / 6) (L : ℝ) (by positivity)
    (Nat.cast_nonneg L)
    (fun t ht => cell_count w hw lo L ν T hnu hpc hlev t ht) S hSI
  -- pointwise lower bound for `H2` on `S`
  have hpoint : ∀ x ∈ S, (linX w x - ν * w) + ((ν : ℝ) * w - 2) ≤ (H2 w x : ℝ) := by
    intro x hx
    have hxI := hSI hx
    obtain ⟨h1, h2⟩ := hpt x hxI
    have := H2_linX w hw x h1 h2
    rw [abs_le] at this
    linarith [this.1]
  have hS1 : ∑ x ∈ S, ((linX w x - ν * w) + ((ν : ℝ) * w - 2)) ≤ ∑ x ∈ S, (H2 w x : ℝ) :=
    Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hS1
  have hcast : ((∑ x ∈ I, H2 w x * σ x : ℤ) : ℝ) = ∑ x ∈ S, (H2 w x : ℝ) := by
    rw [hsum]; push_cast; rfl
  rw [hcast]
  -- cardinality bound
  have hcard : (S.card : ℝ) ≤ L * w := by
    have h1 : S.card ≤ I.card := Finset.card_le_card hSI
    have h2 : I.card = L * w := by
      rw [hI, Nat.card_Ioc, Nat.add_mul]; omega
    have : S.card ≤ L * w := by omega
    exact_mod_cast this
  set m : ℝ := (S.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  -- (max (m - L) 0)^2 >= m^2 - 2 L m
  have hMx : m ^ 2 - 2 * L * m ≤ (max (m - L) 0) ^ 2 := by
    rcases le_total (m - L) 0 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hA : (max (m - L) 0) ^ 2 / (2 * ((T : ℝ) / 6)) = 3 * (max (m - L) 0) ^ 2 / T := by
    field_simp; ring
  rw [hA] at hb
  have hq : 0 < (1 : ℝ) / T := by positivity
  have hq1 : (1 : ℝ) / T ≤ 1 := by rw [div_le_one (by positivity)]; exact hTR
  have e1 : 3 * (max (m - L) 0) ^ 2 / T = 3 * (max (m - L) 0) ^ 2 * (1 / T) := by ring
  have e2 : 3 * m ^ 2 / T = 3 * m ^ 2 * (1 / T) := by ring
  have h5 : 3 * (m ^ 2 - 2 * L * m) * (1 / T) ≤ 3 * (max (m - L) 0) ^ 2 * (1 / T) := by
    apply mul_le_mul_of_nonneg_right _ hq.le
    linarith
  have h6 : 6 * L * m * (1 / T) ≤ 6 * L * m := by
    have : 0 ≤ 6 * L * m := by positivity
    nlinarith
  have h7 : 6 * L * m ≤ 6 * L * (L * w) := by
    apply mul_le_mul_of_nonneg_left hcard; positivity
  rw [e1] at hb
  rw [e2]
  nlinarith

/- From the Boolean check to the hypotheses of `cell_core` -/

lemma allBelow_iff (P : ℕ → Bool) (n : ℕ) : allBelow P n = true ↔ ∀ c < n, P c = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ c hc
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | h
      · exact h1 c h
      · rw [h]; exact h2
    · intro h; exact ⟨fun c hc => h c (by omega), h n (by omega)⟩

lemma S6_cons (q : ℕ × ℕ) (l : List (ℕ × ℕ)) (c : ℕ) :
    S6 (q :: l) c = (if q.1 ≤ c ∧ c < q.1 + q.2 then 6 / q.2 else 0) + S6 l c := by
  unfold S6
  rw [List.map_cons, List.sum_cons]
  congr 1
  by_cases h : q.1 ≤ c ∧ c < q.1 + q.2
  · have : (Nat.ble q.1 c && Nat.blt c (q.1 + q.2)) = true := by
      simp [Nat.ble_eq, Nat.blt_eq, h.1, h.2]
    simp [this, h]
  · have : (Nat.ble q.1 c && Nat.blt c (q.1 + q.2)) = false := by
      by_contra hc
      apply h
      have hc' : (Nat.ble q.1 c && Nat.blt c (q.1 + q.2)) = true := by simpa using hc
      simpa [Nat.ble_eq, Nat.blt_eq] using hc'
    simp [this, h]

lemma S6_pcsL (ν : ℤ) (c : ℕ) : ∀ (n lo : ℕ), S6 (pcsL ν lo n) c
    = ∑ k ∈ range n, (if (dd (lo + k) - ν).toNat ≤ c ∧ c < (dd (lo + k) - ν).toNat + ss (lo + k)
        then 6 / ss (lo + k) else 0)
  | 0, lo => by simp [S6, pcsL]
  | n + 1, lo => by
    have ih := S6_pcsL ν c n (lo + 1)
    rw [pcsL, S6_cons, ih, Finset.sum_range_succ', add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [show lo + (k + 1) = lo + 1 + k by omega]

lemma cellChk_spec (G : Grid) (nuT : List ℤ) (tT : List ℕ) (i : ℕ) (h : cellChk G nuT tT i = true) :
    0 < G.len i ∧ G.hi i ≤ 1096 ∧ 0 < tT.getD i 0 ∧
    G.ai i * (1096 * 2192) ≤ ((G.len i : ℕ) : ℚ) * (nuT.getD i 0) ∧
    G.bi i * (4 * 1096 ^ 2) * ((tT.getD i 0 : ℕ) : ℚ) ≤ 6 * ((G.len i : ℕ) : ℚ) ^ 2 ∧
    (∀ p' ∈ Ico (G.lo i) (G.lo i + G.len i), nuT.getD i 0 ≤ dd p') ∧
    (∀ p' ∈ Ico (G.lo i) (G.lo i + G.len i), 0 < ss p' ∧ 6 % ss p' = 0 ∧
        (dd p' - nuT.getD i 0).toNat + ss p' ≤ 3 * G.len i) ∧
    (∀ c < 3 * G.len i, ∑ p' ∈ Ico (G.lo i) (G.lo i + G.len i),
        (if (dd p' - nuT.getD i 0).toNat ≤ c ∧ c < (dd p' - nuT.getD i 0).toNat + ss p'
          then 6 / ss p' else 0) ≤ tT.getD i 0) := by
  unfold cellChk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  simp only [decide_eq_true_eq] at h1 h2 h3 h4 h5
  rw [List.all_eq_true] at h6
  rw [allBelow_iff] at h7
  refine ⟨h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · intro p' hp
    have hp' : p' ∈ List.range' (G.lo i) (G.len i) := by
      rw [List.mem_range'_1]; rw [Finset.mem_Ico] at hp; omega
    have := h6 p' hp'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1.1.1
  · intro p' hp
    have hp' : p' ∈ List.range' (G.lo i) (G.len i) := by
      rw [List.mem_range'_1]; rw [Finset.mem_Ico] at hp; omega
    have := h6 p' hp'
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.ble_eq] at this
    exact ⟨this.1.1.2, this.1.2, this.2⟩
  · intro c hc
    have := h7 c hc
    rw [Nat.ble_eq, S6_pcsL] at this
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact this

/-- `Grid.cell` is the point set `((lo) w, (lo + L) w]` of `cell_core`. -/
lemma cell_eq (G : Grid) (i w : ℕ) (hL : 0 < G.len i) :
    G.cell w i = Ioc (G.lo i * w) ((G.lo i + G.len i) * w) := by
  have hhi' : G.hi i = G.lo i + G.len i := by unfold Grid.len at hL ⊢; omega
  unfold Grid.cell; rw [hhi']

/-- **Lemma 2 (bathtub) on one grid cell**, from a passing `cellChk`. -/
theorem cell_sound (G : Grid) (nuT : List ℤ) (tT : List ℕ) (i : ℕ) (h : cellChk G nuT tT i = true)
    (w : ℕ) (hw : 1 ≤ w) (σ : ℕ → ℤ) (hσ : IsInd σ) :
    2 * (nn w : ℝ) ^ 2 * ((G.ai i : ℝ) * G.yv w σ i + (G.bi i : ℝ) * G.yv w σ i ^ 2)
      - (6 * (G.len i : ℝ) ^ 2 + 2 * (G.len i : ℝ)) * w
      ≤ ((∑ x ∈ G.cell w i, H2 w x * σ x : ℤ) : ℝ) := by
  obtain ⟨hL, hhi, hT, ha, hb, hnu, hpc, hlev⟩ := cellChk_spec G nuT tT i h
  have hhi' : G.hi i = G.lo i + G.len i := by unfold Grid.len at hL ⊢; omega
  have hL1096 : G.lo i + G.len i ≤ 1096 := by rw [← hhi']; exact hhi
  have core := cell_core w hw (G.lo i) (G.len i) hL1096 (nuT.getD i 0) (tT.getD i 0) hT hnu hpc hlev σ hσ
  have hcell := cell_eq G i w hL
  rw [hcell]
  set S := (Ioc (G.lo i * w) ((G.lo i + G.len i) * w)).filter (fun x => σ x = 1) with hS
  have hsumσ : (∑ x ∈ Ioc (G.lo i * w) ((G.lo i + G.len i) * w), σ x) = (S.card : ℤ) := by
    rw [hS, Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro x _
    rcases hσ x with h | h <;> simp [h]
  have hy : G.yv w σ i = (S.card : ℝ) / ((G.len i : ℝ) * w) := by
    unfold Grid.yv
    rw [hcell, hsumσ]
    push_cast
    rfl
  rw [hy]
  have haR : (G.ai i : ℝ) * (1096 * 2192) ≤ (G.len i : ℝ) * (nuT.getD i 0 : ℤ) := by exact_mod_cast ha
  have hbR : (G.bi i : ℝ) * (4 * 1096 ^ 2) * (tT.getD i 0 : ℕ) ≤ 6 * (G.len i : ℝ) ^ 2 := by
    exact_mod_cast hb
  have hLR : (0 : ℝ) < G.len i := by exact_mod_cast hL
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hTR : (0 : ℝ) < (tT.getD i 0 : ℕ) := by exact_mod_cast hT
  have hnn : (nn w : ℝ) = 1096 * w := by unfold nn; push_cast; ring
  rw [hnn]
  set m : ℝ := (S.card : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set a : ℝ := (G.ai i : ℝ)
  set b : ℝ := (G.bi i : ℝ)
  set Lr : ℝ := (G.len i : ℝ)
  set ν : ℝ := ((nuT.getD i 0 : ℤ) : ℝ)
  set T : ℝ := ((tT.getD i 0 : ℕ) : ℝ)
  have key1 : 2 * (1096 * (w : ℝ)) ^ 2 * (a * (m / (Lr * w))) ≤ ν * w * m := by
    have e : 2 * (1096 * (w : ℝ)) ^ 2 * (a * (m / (Lr * w))) = (a * (1096 * 2192)) * (w * m / Lr) := by
      field_simp; ring
    rw [e]
    have h1 : (a * (1096 * 2192)) * (w * m / Lr) ≤ (Lr * ν) * (w * m / Lr) :=
      mul_le_mul_of_nonneg_right haR (by positivity)
    have h2 : (Lr * ν) * (w * m / Lr) = ν * w * m := by field_simp
    linarith
  have key2 : 2 * (1096 * (w : ℝ)) ^ 2 * (b * (m / (Lr * w)) ^ 2) ≤ 3 * m ^ 2 / T := by
    have e : 2 * (1096 * (w : ℝ)) ^ 2 * (b * (m / (Lr * w)) ^ 2)
        = (b * (4 * 1096 ^ 2) * T) * (m ^ 2 / (2 * Lr ^ 2 * T)) := by
      field_simp; ring
    rw [e]
    have h1 : (b * (4 * 1096 ^ 2) * T) * (m ^ 2 / (2 * Lr ^ 2 * T))
        ≤ (6 * Lr ^ 2) * (m ^ 2 / (2 * Lr ^ 2 * T)) :=
      mul_le_mul_of_nonneg_right hbR (by positivity)
    have h2 : (6 * Lr ^ 2) * (m ^ 2 / (2 * Lr ^ 2 * T)) = 3 * m ^ 2 / T := by field_simp; ring
    linarith
  have hcore : ν * w * m + 3 * m ^ 2 / T - (6 * Lr ^ 2 + 2 * Lr) * w
      ≤ ((∑ x ∈ Ioc (G.lo i * w) ((G.lo i + G.len i) * w), H2 w x * σ x : ℤ) : ℝ) := core
  nlinarith

/-- **The bathtub inequality for a grid**, from a passing check on every cell. -/
theorem bathOK_of_chk (G : Grid) (nuT : List ℤ) (tT : List ℕ)
    (h : ∀ i < G.N, cellChk G nuT tT i = true) : BathOK G := by
  refine ⟨∑ i ∈ range G.N, (6 * (G.len i : ℝ) ^ 2 + 2 * (G.len i : ℝ)), ?_⟩
  intro w hw σ hσ i hi
  have h1 := cell_sound G nuT tT i (h i hi) w hw σ hσ
  have h2 : (6 * (G.len i : ℝ) ^ 2 + 2 * (G.len i : ℝ))
      ≤ ∑ i ∈ range G.N, (6 * (G.len i : ℝ) ^ 2 + 2 * (G.len i : ℝ)) :=
    Finset.single_le_sum (f := fun i => (6 * (G.len i : ℝ) ^ 2 + 2 * (G.len i : ℝ)))
      (fun i _ => by positivity) (Finset.mem_range.2 hi)
  have hwR : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  nlinarith

end Erdos1186Ex

namespace Erdos1186Ex

theorem chk24a : chkRange G24 nuTab24 tTab24 0 26 = true := by decide +kernel
theorem chk24b : chkRange G24 nuTab24 tTab24 26 52 = true := by decide +kernel
theorem chk24c : chkRange G24 nuTab24 tTab24 52 78 = true := by decide +kernel
theorem chk24d : chkRange G24 nuTab24 tTab24 78 104 = true := by decide +kernel
theorem chk24e : chkRange G24 nuTab24 tTab24 104 130 = true := by decide +kernel

theorem chkRange_sound {G : Grid} {nuT : List ℤ} {tT : List ℕ} {a b i : ℕ}
    (h : chkRange G nuT tT a b = true) (h1 : a ≤ i) (h2 : i < b) : cellChk G nuT tT i = true := by
  unfold chkRange at h
  rw [List.all_eq_true] at h
  exact h i (List.mem_range'_1.2 ⟨h1, by omega⟩)

theorem cellChk24 (i : ℕ) (hi : i < 130) : cellChk G24 nuTab24 tTab24 i = true := by
  by_cases c1 : i < 26
  · exact chkRange_sound chk24a (by omega) c1
  by_cases c2 : i < 52
  · exact chkRange_sound chk24b (by omega) c2
  by_cases c3 : i < 78
  · exact chkRange_sound chk24c (by omega) c3
  by_cases c4 : i < 104
  · exact chkRange_sound chk24d (by omega) c4
  · exact chkRange_sound chk24e (by omega) hi

end Erdos1186Ex

namespace Erdos1186Ex
namespace Pair

open Finset Erdos1186Day Erdos1186Night2 Erdos1186Night2M2

/- 1. The half-square lattice count `Q(w) = ⌊w²/4⌋` -/

/-- `card {(a, b) ∈ [0, w)² : 2 b + 1 ≤ a}`. -/
def Qc (w : ℕ) : ℕ := ((range w ×ˢ range w).filter fun ab : ℕ × ℕ => 2 * ab.2 + 1 ≤ ab.1).card

/-- `card {(a, b) ∈ [0, w)² : w + a ≤ 2 b}`. -/
def Rc (w : ℕ) : ℕ := ((range w ×ˢ range w).filter fun ab : ℕ × ℕ => w + ab.1 ≤ 2 * ab.2).card

theorem Qc_succ (w : ℕ) : Qc (w + 1) = Qc w + (w + 1) / 2 := by
  unfold Qc
  have h : (range (w + 1) ×ˢ range (w + 1)).filter (fun ab : ℕ × ℕ => 2 * ab.2 + 1 ≤ ab.1) =
      (range w ×ˢ range w).filter (fun ab : ℕ × ℕ => 2 * ab.2 + 1 ≤ ab.1) ∪
        (range ((w + 1) / 2)).image (fun b => (w, b)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_range, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, h⟩
      by_cases haw : a < w
      · left; exact ⟨⟨haw, by omega⟩, h⟩
      · right; exact ⟨b, by omega, by omega, rfl⟩
    · rintro (⟨⟨ha, hb⟩, h⟩ | ⟨b', hb', h1, h2⟩)
      · exact ⟨⟨by omega, by omega⟩, h⟩
      · subst h2; subst h1
        exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [h, card_union_of_disjoint, card_image_of_injective _ (fun b b' hbb => by simpa using hbb), card_range]
  rw [disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq] at h1 h2
  obtain ⟨b', _, h3, _⟩ := h2
  omega

theorem Qc_eq (w : ℕ) : 4 * Qc w + w % 2 = w * w := by
  induction w with
  | zero => simp [Qc]
  | succ w ih =>
    rw [Qc_succ]
    have h : (w + 1) * (w + 1) = w * w + 2 * w + 1 := by ring
    rw [h]
    generalize w * w = s at *
    omega

theorem Rc_eq (w : ℕ) : Rc w = Qc w := by
  unfold Rc Qc
  refine card_nbij' (fun ab => (w - 1 - ab.1, w - 1 - ab.2)) (fun ab => (w - 1 - ab.1, w - 1 - ab.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at h ⊢
    omega
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at h ⊢
    omega
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at h ⊢
    ext <;> simp <;> omega
  · rintro ⟨a, b⟩ h
    simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq] at h ⊢
    ext <;> simp <;> omega


/- 2. Unit-cell pair counts -/

theorem sum_Ioc_shift {M : Type*} [AddCommMonoid M] (c w : ℕ) (f : ℕ → M) :
    ∑ x ∈ Ioc c (c + w), f x = ∑ a ∈ range w, f (c + a + 1) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- `N_pq = card {(x, y) ∈ J_p × J_q : (x, y) ∈ R_d}`, `J_p = ((p-1) w, p w]`. -/
def Npq (w p q : ℕ) : ℤ :=
  ∑ x ∈ Ioc ((p - 1) * w) (p * w), ∑ y ∈ Ioc ((q - 1) * w) (q * w), rdI (nn w) x y

theorem unit_mul (w p : ℕ) (hp : 1 ≤ p) : p * w = (p - 1) * w + w := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  simp [Nat.add_mul]

theorem Npq_eq (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    Npq w p q = (((range w ×ˢ range w).filter fun ab : ℕ × ℕ =>
      0 ≤ ((2 * (q : ℤ) - p - 1) * w) + 2 * ab.2 - ab.1 ∧
        ((2 * (q : ℤ) - p - 1) * w) + 2 * ab.2 - ab.1 + 1 ≤ 1096 * w).card : ℤ) := by
  unfold Npq
  rw [unit_mul w p hp, unit_mul w q hq]
  simp_rw [sum_Ioc_shift]
  rw [← sum_product']
  simp only [rdI]
  rw [sum_boole]
  congr 2
  apply filter_congr
  intro ab _
  simp only [nn]
  push_cast [Nat.cast_sub hp, Nat.cast_sub hq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

theorem Npq_full (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (h1 : 1 ≤ 2 * (q : ℤ) - p - 1)
    (h2 : 2 * (q : ℤ) - p - 1 ≤ 1094) : Npq w p q = (w : ℤ) * w := by
  rw [Npq_eq w p q hp hq]
  have e1 : (2 * (q : ℤ) - p - 1) * w ≥ w := by nlinarith [(Nat.cast_nonneg w : (0 : ℤ) ≤ w)]
  have e2 : (2 * (q : ℤ) - p - 1) * w ≤ 1094 * w := by nlinarith [(Nat.cast_nonneg w : (0 : ℤ) ≤ w)]
  generalize (2 * (q : ℤ) - p - 1) * w = D at *
  rw [filter_true_of_mem, card_product, card_range]
  · push_cast; ring
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_range] at hab
    constructor <;> omega

theorem Npq_zero (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : 2 * (q : ℤ) - p - 1 ≤ -2 ∨ 1097 ≤ 2 * (q : ℤ) - p - 1) : Npq w p q = 0 := by
  rw [Npq_eq w p q hp hq]
  have hw : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  have e : (2 * (q : ℤ) - p - 1) * w ≤ -2 * w ∨ 1097 * w ≤ (2 * (q : ℤ) - p - 1) * w := by
    rcases h with h | h
    · left; nlinarith
    · right; nlinarith
  generalize (2 * (q : ℤ) - p - 1) * w = D at *
  rw [filter_false_of_mem]
  · simp
  · rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_range] at hab
    omega

/-- `m = 0`: the condition is `a ≤ 2 b`, the complement of `2 b + 1 ≤ a`. -/
theorem Npq_m0 (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 2 * (q : ℤ) - p - 1 = 0) :
    Npq w p q = (w : ℤ) * w - Qc w := by
  rw [Npq_eq w p q hp hq, hm]
  have h := card_filter_add_card_filter_not (s := range w ×ˢ range w)
    (fun ab : ℕ × ℕ => 2 * ab.2 + 1 ≤ ab.1)
  rw [card_product, card_range] at h
  have e : (range w ×ˢ range w).filter (fun ab : ℕ × ℕ =>
      0 ≤ (0 : ℤ) * w + 2 * ab.2 - ab.1 ∧ (0 : ℤ) * w + 2 * ab.2 - ab.1 + 1 ≤ 1096 * w) =
      (range w ×ˢ range w).filter (fun ab : ℕ × ℕ => ¬ (2 * ab.2 + 1 ≤ ab.1)) := by
    apply filter_congr
    rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_range] at hab
    omega
  rw [e]
  unfold Qc
  have h' : ((filter (fun ab : ℕ × ℕ => 2 * ab.2 + 1 ≤ ab.1) (range w ×ˢ range w)).card : ℤ) +
      ((filter (fun ab : ℕ × ℕ => ¬ (2 * ab.2 + 1 ≤ ab.1)) (range w ×ˢ range w)).card : ℤ) = (w : ℤ) * w := by
    exact_mod_cast h
  linarith

/-- `m = 1096`: the condition is `2 b + 1 ≤ a`. -/
theorem Npq_m1096 (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 2 * (q : ℤ) - p - 1 = 1096) :
    Npq w p q = Qc w := by
  rw [Npq_eq w p q hp hq, hm]
  unfold Qc
  congr 2
  apply filter_congr
  rintro ⟨a, b⟩ hab
  simp only [mem_product, mem_range] at hab
  omega

/-- `m = -1`: the condition is `w + a ≤ 2 b`. -/
theorem Npq_mm1 (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 2 * (q : ℤ) - p - 1 = -1) :
    Npq w p q = Qc w := by
  rw [Npq_eq w p q hp hq, hm, ← Rc_eq]
  unfold Rc
  congr 2
  apply filter_congr
  rintro ⟨a, b⟩ hab
  simp only [mem_product, mem_range] at hab
  omega

/-- `m = 1095`: the condition is `2 b + 1 ≤ w + a`, the complement of `w + a ≤ 2 b`. -/
theorem Npq_m1095 (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (hm : 2 * (q : ℤ) - p - 1 = 1095) :
    Npq w p q = (w : ℤ) * w - Qc w := by
  rw [Npq_eq w p q hp hq, hm, ← Rc_eq]
  have h := card_filter_add_card_filter_not (s := range w ×ˢ range w)
    (fun ab : ℕ × ℕ => w + ab.1 ≤ 2 * ab.2)
  rw [card_product, card_range] at h
  have e : (range w ×ˢ range w).filter (fun ab : ℕ × ℕ =>
      0 ≤ (1095 : ℤ) * w + 2 * ab.2 - ab.1 ∧ (1095 : ℤ) * w + 2 * ab.2 - ab.1 + 1 ≤ 1096 * w) =
      (range w ×ˢ range w).filter (fun ab : ℕ × ℕ => ¬ (w + ab.1 ≤ 2 * ab.2)) := by
    apply filter_congr
    rintro ⟨a, b⟩ hab
    simp only [mem_product, mem_range] at hab
    omega
  rw [e]
  unfold Rc
  have h' : ((filter (fun ab : ℕ × ℕ => w + ab.1 ≤ 2 * ab.2) (range w ×ˢ range w)).card : ℤ) +
      ((filter (fun ab : ℕ × ℕ => ¬ (w + ab.1 ≤ 2 * ab.2)) (range w ×ˢ range w)).card : ℤ) = (w : ℤ) * w := by
    exact_mod_cast h
  linarith

/-- The unit-cell lattice count against the exact kernel: `|4 N_pq - w² K4 1096 p q| ≤ 3`. -/
theorem Npq_bound (w p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    |4 * Npq w p q - (w : ℤ) ^ 2 * (K4 1096 p q : ℤ)| ≤ 3 := by
  have hQ := Qc_eq w
  have hQ' : 4 * (Qc w : ℤ) + ((w % 2 : ℕ) : ℤ) = (w : ℤ) * w := by exact_mod_cast hQ
  have hw2 : ((w % 2 : ℕ) : ℤ) ≤ 1 := by have := Nat.mod_lt w (show 2 > 0 by norm_num); omega
  have hw0 : (0 : ℤ) ≤ ((w % 2 : ℕ) : ℤ) := Nat.cast_nonneg _
  by_cases hA : 1 ≤ 2 * (q : ℤ) - p - 1 ∧ 2 * (q : ℤ) - p - 1 ≤ 1094
  · have hK : K4 1096 p q = 4 := by unfold K4; split_ifs <;> omega
    rw [Npq_full w p q hp hq hA.1 hA.2, hK]
    have : 4 * ((w : ℤ) * w) - (w : ℤ) ^ 2 * ((4 : ℕ) : ℤ) = 0 := by push_cast; ring
    rw [this]; norm_num
  by_cases hB : 2 * (q : ℤ) - p - 1 = 0 ∨ 2 * (q : ℤ) - p - 1 = 1095
  · have hK : K4 1096 p q = 3 := by unfold K4; split_ifs <;> omega
    have hN : Npq w p q = (w : ℤ) * w - Qc w := by
      rcases hB with hB | hB
      · exact Npq_m0 w p q hp hq hB
      · exact Npq_m1095 w p q hp hq hB
    rw [hN, hK, abs_le]
    push_cast
    constructor <;> nlinarith
  by_cases hC : 2 * (q : ℤ) - p - 1 = -1 ∨ 2 * (q : ℤ) - p - 1 = 1096
  · have hK : K4 1096 p q = 1 := by unfold K4; split_ifs <;> omega
    have hN : Npq w p q = Qc w := by
      rcases hC with hC | hC
      · exact Npq_mm1 w p q hp hq hC
      · exact Npq_m1096 w p q hp hq hC
    rw [hN, hK, abs_le]
    push_cast
    constructor <;> nlinarith
  · have hK : K4 1096 p q = 0 := by unfold K4; split_ifs <;> omega
    have hN : Npq w p q = 0 := Npq_zero w p q hp hq (by omega)
    rw [hN, hK]
    simp

/- 3. Well-formed grids: the cells partition `[1, n]` and `φ*` is constant on each cell -/

section GridFacts

variable (G : Grid)

theorem lo_zero (hG : G.WF) : G.lo 0 = 0 := by
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.1 hG.1
  simp [Grid.lo, hys]

theorem lo_N (hG : G.WF) : G.lo G.N = 1096 := by
  unfold Grid.lo Grid.N
  rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hG.2.1]
  rfl

theorem pts_pos (hG : G.WF) : 0 < G.pts.length := by
  obtain ⟨ys, hys⟩ := List.head?_eq_some_iff.1 hG.1
  simp [hys]

theorem lo_lt (hG : G.WF) {i j : ℕ} (hij : i < j) (hj : j ≤ G.N) : G.lo i < G.lo j := by
  have hl := pts_pos G hG
  have hjl : j < G.pts.length := by unfold Grid.N at hj; omega
  have hil : i < G.pts.length := by omega
  unfold Grid.lo
  rw [List.getD_eq_getElem _ _ hil, List.getD_eq_getElem _ _ hjl]
  exact List.pairwise_iff_getElem.1 hG.2.2.1 i j hil hjl hij

theorem lo_mono (hG : G.WF) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.N) : G.lo i ≤ G.lo j := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · exact le_rfl
  · exact (lo_lt G hG h hj).le

theorem hi_eq (i : ℕ) : G.hi i = G.lo (i + 1) := rfl

theorem len_pos (hG : G.WF) {i : ℕ} (hi : i < G.N) : 0 < G.len i := by
  have := lo_lt G hG (show i < i + 1 by omega) hi
  unfold Grid.len
  rw [hi_eq]
  omega

theorem cell_card (i w : ℕ) : (G.cell w i).card = G.len i * w := by
  unfold Grid.cell Grid.len
  rw [Nat.card_Ioc, Nat.sub_mul]

/-- the cells partition `Ioc 0 (lo_m w)`, for `m ≤ N` -/
theorem sum_cells_aux {M : Type*} [AddCommMonoid M] (hG : G.WF) (w : ℕ) (f : ℕ → M) (m : ℕ) (hm : m ≤ G.N) :
    ∑ i ∈ range m, ∑ x ∈ G.cell w i, f x = ∑ x ∈ Ioc 0 (G.lo m * w), f x := by
  induction m with
  | zero => simp [lo_zero G hG]
  | succ m ih =>
    rw [sum_range_succ, ih (by omega)]
    unfold Grid.cell
    rw [hi_eq]
    exact sum_Ioc_consecutive f (Nat.zero_le _) (Nat.mul_le_mul_right w (lo_mono G hG (Nat.le_succ m) hm))

theorem sum_cells {M : Type*} [AddCommMonoid M] (hG : G.WF) (w : ℕ) (f : ℕ → M) :
    ∑ x ∈ Icc 1 (nn w), f x = ∑ i ∈ range G.N, ∑ x ∈ G.cell w i, f x := by
  rw [sum_cells_aux G hG w f G.N le_rfl, lo_N G hG]
  have : Icc 1 (nn w) = Ioc 0 (1096 * w) := by
    ext x; simp only [mem_Icc, mem_Ioc, nn]; omega
  rw [this]

theorem sum_len (hG : G.WF) : ∑ i ∈ range G.N, G.len i = 1096 := by
  have h := sum_cells G hG 1 (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one, Nat.card_Icc] at h
  have h2 : ∀ i ∈ range G.N, (G.cell 1 i).card = G.len i := by
    intro i _
    rw [cell_card G i 1, mul_one]
  rw [sum_congr rfl h2] at h
  simpa [nn] using h.symm

theorem sg_pm (c : ℕ → Bool) (x : ℕ) : sg c x = 1 ∨ sg c x = -1 := by
  unfold sg; split_ifs <;> simp

theorem sgn_pm (i : ℕ) : G.sgn i = 1 ∨ G.sgn i = -1 := sg_pm _ _

/-- `φ*` is the constant `sgn_i` on cell `i`. -/
theorem sstar_cell (hG : G.WF) (w : ℕ) (hw : 1 ≤ w) {i : ℕ} (hi : i < G.N) {x : ℕ} (hx : x ∈ G.cell w i) :
    sstar w x = G.sgn i := by
  unfold Grid.cell at hx
  rw [mem_Ioc, hi_eq] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hlo : G.lo i ≤ (x - 1) / w := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hhi : (x - 1) / w < G.lo (i + 1) := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  have hc := hG.2.2.2.2.2 i hi ((x - 1) / w) (mem_Ico.2 ⟨hlo, hhi⟩)
  have hck : ck (2 * w) x = c1 (G.lo i / 2 + 1) := by
    rw [← hc]
    unfold ck
    have e1 : x + (2 * w - 1) = (x - 1) + 2 * w := by omega
    rw [e1, Nat.add_div_right _ (by omega : 0 < 2 * w), Nat.div_div_eq_div_mul, mul_comm w 2]
  unfold sstar Grid.sgn sg
  rw [hck]

/-- `Qd (s* σ)` as a sum over ordered pairs of cells. -/
theorem Qd_cells (hG : G.WF) (w : ℕ) (hw : 1 ≤ w) (σ : ℕ → ℤ) :
    Qd (nn w) (fun x => sstar w x * σ x) =
      ∑ i ∈ range G.N, ∑ j ∈ range G.N, G.sgn i * G.sgn j *
        ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y * σ x * σ y := by
  unfold Qd
  rw [sum_cells G hG w]
  have step : ∀ i ∈ range G.N,
      ∑ x ∈ G.cell w i, ∑ y ∈ Icc 1 (nn w), rdI (nn w) x y * (sstar w x * σ x) * (sstar w y * σ y)
      = ∑ j ∈ range G.N, G.sgn i * G.sgn j *
          ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y * σ x * σ y := by
    intro i hi
    rw [mem_range] at hi
    calc ∑ x ∈ G.cell w i, ∑ y ∈ Icc 1 (nn w), rdI (nn w) x y * (sstar w x * σ x) * (sstar w y * σ y)
        = ∑ x ∈ G.cell w i, ∑ j ∈ range G.N, ∑ y ∈ G.cell w j,
            rdI (nn w) x y * (sstar w x * σ x) * (sstar w y * σ y) := by
          apply sum_congr rfl; intro x _; exact sum_cells G hG w _
      _ = ∑ x ∈ G.cell w i, ∑ j ∈ range G.N, ∑ y ∈ G.cell w j,
            G.sgn i * G.sgn j * (rdI (nn w) x y * σ x * σ y) := by
          apply sum_congr rfl; intro x hx
          apply sum_congr rfl; intro j hj
          rw [mem_range] at hj
          apply sum_congr rfl; intro y hy
          rw [sstar_cell G hG w hw hi hx, sstar_cell G hG w hw hj hy]; ring
      _ = ∑ j ∈ range G.N, ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j,
            G.sgn i * G.sgn j * (rdI (nn w) x y * σ x * σ y) := sum_comm
      _ = _ := by
          apply sum_congr rfl; intro j _
          simp only [mul_sum]
  rw [sum_congr rfl step]

end GridFacts

/- 4. The max/min counting bound on one cell pair -/

theorem rdI_01 (n x y : ℕ) : rdI n x y = 0 ∨ rdI n x y = 1 := by
  unfold rdI; split_ifs <;> simp

theorem ind_aux (r a b : ℤ) (hr : r = 0 ∨ r = 1) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    0 ≤ r * a * b ∧ r * a * b ≤ a * b ∧ r * a * b ≤ r ∧ a * b - 1 + r ≤ r * a * b := by
  rcases hr with rfl | rfl <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- For `0/1` indicators: `0 ≤ T ≤ min(k_A k_B, N)` and `T ≥ k_A k_B - (|A||B| - N)`. -/
theorem pair_int (A B : Finset ℕ) (σ : ℕ → ℤ) (hσ : IsInd σ) (n : ℕ) :
    0 ≤ ∑ x ∈ A, ∑ y ∈ B, rdI n x y * σ x * σ y ∧
    ∑ x ∈ A, ∑ y ∈ B, rdI n x y * σ x * σ y ≤ (∑ x ∈ A, σ x) * (∑ y ∈ B, σ y) ∧
    ∑ x ∈ A, ∑ y ∈ B, rdI n x y * σ x * σ y ≤ ∑ x ∈ A, ∑ y ∈ B, rdI n x y ∧
    (∑ x ∈ A, σ x) * (∑ y ∈ B, σ y) - (A.card : ℤ) * B.card + ∑ x ∈ A, ∑ y ∈ B, rdI n x y
      ≤ ∑ x ∈ A, ∑ y ∈ B, rdI n x y * σ x * σ y := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sum_nonneg; intro x _; apply sum_nonneg; intro y _
    exact (ind_aux _ _ _ (rdI_01 n x y) (hσ x) (hσ y)).1
  · rw [sum_mul_sum]
    apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
    exact (ind_aux _ _ _ (rdI_01 n x y) (hσ x) (hσ y)).2.1
  · apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
    exact (ind_aux _ _ _ (rdI_01 n x y) (hσ x) (hσ y)).2.2.1
  · have h1 : ∑ x ∈ A, ∑ y ∈ B, (σ x * σ y - 1 + rdI n x y) ≤ ∑ x ∈ A, ∑ y ∈ B, rdI n x y * σ x * σ y := by
      apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
      exact (ind_aux _ _ _ (rdI_01 n x y) (hσ x) (hσ y)).2.2.2
    have h2 : ∑ x ∈ A, ∑ y ∈ B, (σ x * σ y - 1 + rdI n x y) =
        (∑ x ∈ A, σ x) * (∑ y ∈ B, σ y) - (A.card : ℤ) * B.card + ∑ x ∈ A, ∑ y ∈ B, rdI n x y := by
      simp only [sum_add_distrib, sum_sub_distrib, sum_mul_sum, sum_const]
      simp
    linarith

/- 5. Unit cells inside a cell: `N_ij` against `A4_ij` -/

theorem sum_cell_units {M : Type*} [AddCommMonoid M] (f : ℕ → M) (lo hi w : ℕ) (h : lo ≤ hi) :
    ∑ x ∈ Ioc (lo * w) (hi * w), f x = ∑ p ∈ Ioc lo hi, ∑ x ∈ Ioc ((p - 1) * w) (p * w), f x := by
  induction hi, h using Nat.le_induction with
  | base => simp
  | succ hi h ih =>
    rw [sum_Ioc_succ_top h, ← ih,
      ← sum_Ioc_consecutive f (Nat.mul_le_mul_right w h) (Nat.mul_le_mul_right w (Nat.le_succ hi))]
    simp

section CellPair

variable (G : Grid)

theorem Nc_unit (hG : G.WF) (w : ℕ) {i j : ℕ} (hi : i < G.N) (hj : j < G.N) :
    ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y =
      ∑ p ∈ Ioc (G.lo i) (G.hi i), ∑ q ∈ Ioc (G.lo j) (G.hi j), Npq w p q := by
  have hi' : G.lo i ≤ G.hi i := by
    have := len_pos G hG hi; unfold Grid.len at this; omega
  have hj' : G.lo j ≤ G.hi j := by
    have := len_pos G hG hj; unfold Grid.len at this; omega
  unfold Grid.cell
  rw [sum_cell_units _ _ _ _ hi']
  apply sum_congr rfl
  intro p _
  have : ∀ x ∈ Ioc ((p - 1) * w) (p * w), ∑ y ∈ Ioc (G.lo j * w) (G.hi j * w), rdI (nn w) x y =
      ∑ q ∈ Ioc (G.lo j) (G.hi j), ∑ y ∈ Ioc ((q - 1) * w) (q * w), rdI (nn w) x y := by
    intro x _
    exact sum_cell_units _ _ _ _ hj'
  rw [sum_congr rfl this, sum_comm]
  rfl

theorem Nc_bound (hG : G.WF) (w : ℕ) {i j : ℕ} (hi : i < G.N) (hj : j < G.N) :
    |4 * (∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y) - (w : ℤ) ^ 2 * (G.A4 i j : ℤ)|
      ≤ 3 * ((G.len i : ℤ) * G.len j) := by
  have e : 4 * (∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y) - (w : ℤ) ^ 2 * (G.A4 i j : ℤ) =
      ∑ p ∈ Ioc (G.lo i) (G.hi i), ∑ q ∈ Ioc (G.lo j) (G.hi j),
        (4 * Npq w p q - (w : ℤ) ^ 2 * (K4 1096 p q : ℤ)) := by
    rw [Nc_unit G hG w hi hj]
    unfold Grid.A4
    push_cast
    simp only [mul_sum, ← sum_sub_distrib]
  rw [e]
  calc |∑ p ∈ Ioc (G.lo i) (G.hi i), ∑ q ∈ Ioc (G.lo j) (G.hi j),
          (4 * Npq w p q - (w : ℤ) ^ 2 * (K4 1096 p q : ℤ))|
      ≤ ∑ p ∈ Ioc (G.lo i) (G.hi i), |∑ q ∈ Ioc (G.lo j) (G.hi j),
          (4 * Npq w p q - (w : ℤ) ^ 2 * (K4 1096 p q : ℤ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Ioc (G.lo i) (G.hi i), ∑ q ∈ Ioc (G.lo j) (G.hi j),
          |(4 * Npq w p q - (w : ℤ) ^ 2 * (K4 1096 p q : ℤ))| := by
        apply sum_le_sum; intro p _; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ Ioc (G.lo i) (G.hi i), ∑ q ∈ Ioc (G.lo j) (G.hi j), (3 : ℤ) := by
        apply sum_le_sum; intro p hp
        apply sum_le_sum; intro q hq
        rw [mem_Ioc] at hp hq
        exact Npq_bound w p q (by omega) (by omega)
    _ = 3 * ((G.len i : ℤ) * G.len j) := by
        simp only [sum_const, Nat.card_Ioc]
        unfold Grid.len
        simp
        ring

end CellPair

/- 6. One ordered pair of cells, then the sum -/

section Final

variable (G : Grid)

theorem pair_term (hG : G.WF) (w : ℕ) (hw : 1 ≤ w) (σ : ℕ → ℤ) (hσ : IsInd σ) {i j : ℕ}
    (hi : i < G.N) (hj : j < G.N) :
    (nn w : ℝ) ^ 2 * G.pterm i j (G.yv w σ i) (G.yv w σ j) ≤
      ((G.sgn i * G.sgn j * ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y * σ x * σ y : ℤ) : ℝ)
        + (3 / 4 : ℝ) * ((G.len i : ℝ) * G.len j) := by
  obtain ⟨hTa, hTb, hTc, hTd⟩ := pair_int (G.cell w i) (G.cell w j) σ hσ (nn w)
  have hNb := Nc_bound G hG w hi hj
  rw [cell_card, cell_card] at hTd
  have hLi : (0 : ℝ) < G.len i := by exact_mod_cast len_pos G hG hi
  have hLj : (0 : ℝ) < G.len j := by exact_mod_cast len_pos G hG hj
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hyi : G.yv w σ i = ((∑ x ∈ G.cell w i, σ x : ℤ) : ℝ) / ((G.len i * w : ℕ) : ℝ) := rfl
  have hyj : G.yv w σ j = ((∑ y ∈ G.cell w j, σ y : ℤ) : ℝ) / ((G.len j * w : ℕ) : ℝ) := rfl
  have hnn : (nn w : ℝ) = 1096 * w := by simp [nn]
  have hwi : ((G.wt i : ℚ) : ℝ) = (G.len i : ℝ) / 1096 := by simp [Grid.wt]
  have hwj : ((G.wt j : ℚ) : ℝ) = (G.len j : ℝ) / 1096 := by simp [Grid.wt]
  unfold Grid.pterm
  dsimp only
  rw [hyi, hyj]
  generalize ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y * σ x * σ y = T at *
  generalize ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y = Nc at *
  generalize ∑ x ∈ G.cell w i, σ x = ki at *
  generalize ∑ y ∈ G.cell w j, σ y = kj at *
  have hU : (nn w : ℝ) ^ 2 * (((G.wt i : ℚ) : ℝ) * ((G.wt j : ℚ) : ℝ) *
      ((ki : ℝ) / ((G.len i * w : ℕ) : ℝ)) * ((kj : ℝ) / ((G.len j * w : ℕ) : ℝ))) = (ki : ℝ) * kj := by
    rw [hnn, hwi, hwj]; push_cast; field_simp
  have hV : (nn w : ℝ) ^ 2 * ((G.A4 i j : ℝ) / (4 * 1096 ^ 2)) = (w : ℝ) ^ 2 * (G.A4 i j : ℝ) / 4 := by
    rw [hnn]; field_simp
  have hZ : (nn w : ℝ) ^ 2 * (((G.wt i : ℚ) : ℝ) * ((G.wt j : ℚ) : ℝ)) =
      (w : ℝ) ^ 2 * ((G.len i : ℝ) * G.len j) := by
    rw [hnn, hwi, hwj]; field_simp
  have hn0 : (0 : ℝ) ≤ (nn w : ℝ) ^ 2 := by positivity
  have hTa' : (0 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hTa
  have hTb' : (T : ℝ) ≤ (ki : ℝ) * kj := by exact_mod_cast hTb
  have hTc' : (T : ℝ) ≤ (Nc : ℝ) := by exact_mod_cast hTc
  have hTd' : (ki : ℝ) * kj - (G.len i : ℝ) * w * ((G.len j : ℝ) * w) + Nc ≤ T := by
    exact_mod_cast hTd
  have hNb' := abs_le.1 hNb
  have hNb1 : 4 * (Nc : ℝ) - (w : ℝ) ^ 2 * (G.A4 i j : ℝ) ≤ 3 * ((G.len i : ℝ) * G.len j) := by
    exact_mod_cast hNb'.2
  have hNb2 : -(3 * ((G.len i : ℝ) * G.len j)) ≤ 4 * (Nc : ℝ) - (w : ℝ) ^ 2 * (G.A4 i j : ℝ) := by
    exact_mod_cast hNb'.1
  have hLL : (0 : ℝ) ≤ (G.len i : ℝ) * G.len j := by positivity
  split_ifs with hs
  · rw [hs, one_mul, mul_max_of_nonneg _ _ hn0]
    apply max_le
    · linarith
    · have : (nn w : ℝ) ^ 2 * (((G.wt i : ℚ) : ℝ) * ((G.wt j : ℚ) : ℝ) *
          ((ki : ℝ) / ((G.len i * w : ℕ) : ℝ)) * ((kj : ℝ) / ((G.len j * w : ℕ) : ℝ)) -
          (((G.wt i : ℚ) : ℝ) * ((G.wt j : ℚ) : ℝ) - (G.A4 i j : ℝ) / (4 * 1096 ^ 2))) =
          (ki : ℝ) * kj - (w : ℝ) ^ 2 * ((G.len i : ℝ) * G.len j) + (w : ℝ) ^ 2 * (G.A4 i j : ℝ) / 4 := by
        linear_combination hU - hZ + hV
      rw [this]
      linarith
  · have hs' : G.sgn i * G.sgn j = -1 := by
      have key : G.sgn i * G.sgn j = 1 ∨ G.sgn i * G.sgn j = -1 := by
        rcases sgn_pm G i with h | h <;> rcases sgn_pm G j with h' | h' <;> norm_num [h, h']
      exact key.resolve_left hs
    rw [hs', mul_max_of_nonneg _ _ hn0]
    apply max_le
    · have : (nn w : ℝ) ^ 2 * (-((G.A4 i j : ℝ) / (4 * 1096 ^ 2))) = -((w : ℝ) ^ 2 * (G.A4 i j : ℝ) / 4) := by
        linear_combination (-1 : ℝ) * hV
      rw [this]; push_cast; linarith
    · have : (nn w : ℝ) ^ 2 * (-(((G.wt i : ℚ) : ℝ) * ((G.wt j : ℚ) : ℝ) *
          ((ki : ℝ) / ((G.len i * w : ℕ) : ℝ)) * ((kj : ℝ) / ((G.len j * w : ℕ) : ℝ)))) = -((ki : ℝ) * kj) := by
        linear_combination (-1 : ℝ) * hU
      rw [this]; push_cast; linarith

end Final

theorem G24_WF : G24.WF := by decide +kernel



end Pair

open Finset Erdos1186Day Erdos1186Night2 Erdos1186Night2M2 Pair

/-- **Lemma 3 (cell pairs), discrete, for every well-formed grid.**  `PairOK G` holds with `C = 3 · 1096² / 4`. -/
theorem pair_explicit (G : Grid) (hG : G.WF) (w : ℕ) (hw : 1 ≤ w) (σ : ℕ → ℤ) (hσ : IsInd σ) :
    (nn w : ℝ) ^ 2 * ∑ i ∈ range G.N, ∑ j ∈ range G.N, G.pterm i j (G.yv w σ i) (G.yv w σ j) - (3 * 1096 ^ 2 / 4) * w
      ≤ (Qd (nn w) (fun x => sstar w x * σ x) : ℝ) := by
  have hL : ∑ i ∈ range G.N, (G.len i : ℝ) = 1096 := by exact_mod_cast sum_len G hG
  have hE : ∑ i ∈ range G.N, ∑ j ∈ range G.N, (3 / 4 : ℝ) * ((G.len i : ℝ) * G.len j) = 3 * 1096 ^ 2 / 4 := by
    have : ∑ i ∈ range G.N, ∑ j ∈ range G.N, (3 / 4 : ℝ) * ((G.len i : ℝ) * G.len j) =
        (3 / 4 : ℝ) * ((∑ i ∈ range G.N, (G.len i : ℝ)) * ∑ j ∈ range G.N, (G.len j : ℝ)) := by
      rw [sum_mul_sum, mul_sum]
      apply sum_congr rfl; intro i _
      rw [mul_sum]
    rw [this, hL]; ring
  have hsum : (nn w : ℝ) ^ 2 * ∑ i ∈ range G.N, ∑ j ∈ range G.N, G.pterm i j (G.yv w σ i) (G.yv w σ j) ≤
      ∑ i ∈ range G.N, ∑ j ∈ range G.N,
        (((G.sgn i * G.sgn j * ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y * σ x * σ y : ℤ)) : ℝ) +
      ∑ i ∈ range G.N, ∑ j ∈ range G.N, (3 / 4 : ℝ) * ((G.len i : ℝ) * G.len j) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro i hi
    rw [mem_range] at hi
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro j hj
    rw [mem_range] at hj
    exact pair_term G hG w hw σ hσ hi hj
  have hQ : ((Qd (nn w) (fun x => sstar w x * σ x) : ℤ) : ℝ) =
      ∑ i ∈ range G.N, ∑ j ∈ range G.N,
        (((G.sgn i * G.sgn j * ∑ x ∈ G.cell w i, ∑ y ∈ G.cell w j, rdI (nn w) x y * σ x * σ y : ℤ)) : ℝ) := by
    rw [Qd_cells G hG w hw σ]
    simp only [Int.cast_sum]
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  rw [hQ]
  rw [hE] at hsum
  nlinarith




end Erdos1186Ex

namespace Erdos1186Ex

open Finset Erdos1186Day Erdos1186Night2 Erdos1186Night2M2

/- The expansion identity -/

/-- the two cross terms -/
def crossA (n : ℕ) (s σ : ℕ → ℤ) : ℤ := ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, rdI n x y * (s x * σ x) * s y
def crossB (n : ℕ) (s σ : ℕ → ℤ) : ℤ := ∑ x ∈ Icc 1 n, ∑ y ∈ Icc 1 n, rdI n x y * s x * (s y * σ y)

lemma expansion_gen (n : ℕ) (s σ : ℕ → ℤ) :
    Qd n (fun x => s x * (1 - 2 * σ x))
      = Qd n s - 2 * (crossA n s σ + crossB n s σ) + 4 * Qd n (fun x => s x * σ x) := by
  unfold Qd crossA crossB
  have e : ∀ x y : ℕ, rdI n x y * (s x * (1 - 2 * σ x)) * (s y * (1 - 2 * σ y))
      = rdI n x y * s x * s y - 2 * (rdI n x y * (s x * σ x) * s y + rdI n x y * s x * (s y * σ y))
        + 4 * (rdI n x y * (s x * σ x) * (s y * σ y)) := by
    intro x y; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

lemma H2_sum (n : ℕ) (s σ : ℕ → ℤ) :
    ∑ x ∈ Icc 1 n, (-s x * (∑ y ∈ Icc 1 n, rdI n x y * s y + ∑ e ∈ Icc 1 n, rdI n e x * s e)) * σ x
      = -(crossA n s σ + crossB n s σ) := by
  have hA : crossA n s σ = ∑ x ∈ Icc 1 n, (s x * σ x) * ∑ y ∈ Icc 1 n, rdI n x y * s y := by
    unfold crossA
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
  have hB : crossB n s σ = ∑ x ∈ Icc 1 n, (s x * σ x) * ∑ e ∈ Icc 1 n, rdI n e x * s e := by
    unfold crossB
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
  rw [hA, hB, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro x _
  ring

lemma expansion (w : ℕ) (σ : ℕ → ℤ) :
    Qd (nn w) (fun x => sstar w x * (1 - 2 * σ x))
      = Qd (nn w) (sstar w) + 2 * ∑ x ∈ Icc 1 (nn w), H2 w x * σ x
        + 4 * Qd (nn w) (fun x => sstar w x * σ x) := by
  have h1 := expansion_gen (nn w) (sstar w) σ
  have h2 := H2_sum (nn w) (sstar w) σ
  have h3 : ∑ x ∈ Icc 1 (nn w), H2 w x * σ x
      = -(crossA (nn w) (sstar w) σ + crossB (nn w) (sstar w) σ) := by
    unfold H2; exact h2
  rw [h1, h3]; ring

/- Well-formed grids -/

namespace Grid

lemma length_eq (G : Grid) (hG : G.WF) : G.pts.length = G.N + 1 := by
  obtain ⟨h0, _⟩ := hG
  unfold N
  rcases h : G.pts with _ | ⟨a, t⟩
  · simp [h] at h0
  · simp

lemma lo_zero (G : Grid) (hG : G.WF) : G.lo 0 = 0 := by
  obtain ⟨h0, _⟩ := hG
  unfold lo
  rcases h : G.pts with _ | ⟨a, t⟩
  · simp [h] at h0
  · simp [h] at h0 ⊢; exact h0

lemma lo_N (G : Grid) (hG : G.WF) : G.lo G.N = 1096 := by
  have hlen := length_eq G hG
  obtain ⟨_, h1, _⟩ := hG
  unfold lo
  rw [List.getLast?_eq_getElem?] at h1
  rw [List.getD_eq_getElem?_getD]
  simp only [hlen, Nat.add_sub_cancel] at h1
  rw [h1]; rfl

lemma lo_lt_hi (G : Grid) (hG : G.WF) {i : ℕ} (hiN : i < G.N) : G.lo i < G.hi i := by
  have hlen := length_eq G hG
  obtain ⟨_, _, hp, _⟩ := hG
  unfold lo hi
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact List.pairwise_iff_getElem.mp hp i (i + 1) (by omega) (by omega) (by omega)

/-- the cells `(lo_i w, hi_i w]` of a well-formed grid partition `[1, 1096 w]` -/
lemma cells_sum (G : Grid) (hG : G.WF) (w : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range G.N, ∑ x ∈ G.cell w i, f x = ∑ x ∈ Icc 1 (nn w), f x := by
  have e1 : ∀ i ∈ range G.N,
      ∑ x ∈ G.cell w i, f x = pre f (G.lo (i + 1) * w) - pre f (G.lo i * w) := by
    intro i hi
    have h := (G.lo_lt_hi hG (mem_range.mp hi)).le
    unfold cell
    exact sum_Ioc_eq f (Nat.mul_le_mul_right w h)
  rw [Finset.sum_congr rfl e1, Finset.sum_range_sub (fun i => pre f (G.lo i * w)), G.lo_N hG, G.lo_zero hG]
  unfold pre nn
  have : Ioc 0 (1096 * w) = Icc 1 (1096 * w) := by
    ext x; simp only [mem_Ioc, mem_Icc]; omega
  rw [this]; simp

lemma cell_card (G : Grid) (w i : ℕ) : (G.cell w i).card = G.len i * w := by
  unfold cell len; rw [Nat.card_Ioc, Nat.sub_mul]

lemma yv_mem (G : Grid) (hG : G.WF) (w : ℕ) (hw : 1 ≤ w) (σ : ℕ → ℤ) (hσ : IsInd σ) {i : ℕ}
    (hiN : i < G.N) : 0 ≤ G.yv w σ i ∧ G.yv w σ i ≤ 1 := by
  have hlen : 0 < G.len i := by have := G.lo_lt_hi hG hiN; unfold len; omega
  have hpos : (0 : ℝ) < ((G.len i * w : ℕ) : ℝ) := by
    have : 0 < G.len i * w := Nat.mul_pos hlen (by omega)
    exact_mod_cast this
  have h0 : 0 ≤ ∑ x ∈ G.cell w i, σ x :=
    Finset.sum_nonneg (fun x _ => by rcases hσ x with h | h <;> simp [h])
  have h1 : ∑ x ∈ G.cell w i, σ x ≤ ((G.len i * w : ℕ) : ℤ) := by
    have : ∑ x ∈ G.cell w i, σ x ≤ ∑ _x ∈ G.cell w i, (1 : ℤ) :=
      Finset.sum_le_sum (fun x _ => by rcases hσ x with h | h <;> simp [h])
    simpa [cell_card] using this
  unfold yv
  constructor
  · exact div_nonneg (by exact_mod_cast h0) hpos.le
  · rw [div_le_one hpos]; exact_mod_cast h1

lemma mval_yv (G : Grid) (hG : G.WF) (w : ℕ) (hw : 1 ≤ w) (σ : ℕ → ℤ) :
    G.mval (G.yv w σ) = ((∑ x ∈ Icc 1 (nn w), σ x : ℤ) : ℝ) / (nn w : ℝ) := by
  have hn : (0 : ℝ) < (nn w : ℝ) := by
    have : 0 < nn w := by unfold nn; omega
    exact_mod_cast this
  have e : ∀ i ∈ range G.N, (G.wt i : ℝ) * G.yv w σ i
      = ((∑ x ∈ G.cell w i, σ x : ℤ) : ℝ) / (nn w : ℝ) := by
    intro i hi
    have hlen : 0 < G.len i := by have := G.lo_lt_hi hG (mem_range.mp hi); unfold len; omega
    have hlenR : (0 : ℝ) < (G.len i : ℝ) := by exact_mod_cast hlen
    have hwR : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    unfold wt yv nn
    push_cast
    field_simp
  unfold mval
  rw [Finset.sum_congr rfl e, ← Finset.sum_div]
  congr 1
  rw [← cells_sum G hG w σ]
  push_cast
  rfl

end Grid


end Erdos1186Ex


namespace Bridge

open Finset Erdos1186Day Erdos1186Night2 Erdos1186Night2M2 Erdos1186Ex

/- The G24 model of the reduction, written with named definitions. -/

def digit (word width i : ℕ) : ℕ := (word >>> (width * i)) &&& ((1 <<< width) - 1)
def endpointWord : ℕ := 0x8922087210821f87c1e0761c8701b06a198641805e16858150521445013c4e1344c12046108400f03a0d8340ce328c6308c02f8b82a0a024088210801f0781d0701805813048110400f0380d0300a01804000
def alphaWord : ℕ := 0x3090789c3642128f8373812140606616908361e0480c03000000606120a8d8362a088480a010080000008060c1c0f0d0240601800000303090280c0100000020000004081005070
def betaWord : ℕ := 0x120928890482412030600c30060c01812091202448090120904824120948090480c18060c01800c180c0600c061b600c0c03009048241209048c03036030180c03030180c1810060c0
def endpoint (i : ℕ) : ℕ :=
  if i ≤ 65 then digit endpointWord 10 i else 1096 - digit endpointWord 10 (130-i)
def len (i : ℕ) : ℕ := endpoint (i+1) - endpoint i
noncomputable def α (i : ℕ) : ℝ := (digit alphaWord 9 (min i (129-i)) : ℝ) / 300304
noncomputable def β (i : ℕ) : ℝ := (digit betaWord 9 (min i (129-i)) : ℝ) / 1801824
def shade (i : ℕ) : Bool :=
  let b := endpoint i / 2
  b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
    (274 ≤ b && b < 390) || (449 ≤ b && b < 486) || (514 ≤ b && b < 520)
def quarter (m : ℤ) : ℕ :=
  if 1 ≤ m ∧ m ≤ 1094 then (4 : ℕ)
  else if m = 0 ∨ m = 1095 then 3 else if m = -1 ∨ m = 1096 then 1 else 0
def area (i j : ℕ) : ℕ :=
  ((List.range' (endpoint i+1) (len i)).map fun x : ℕ =>
    ((List.range' (endpoint j+1) (len j)).map fun z : ℕ =>
      quarter (2 * (z : ℤ) - x - 1)).sum).sum
noncomputable def pair (i j : ℕ) (u v : ℝ) : ℝ :=
  let whole := (len i : ℝ) * (len j : ℝ) / 1096^2
  let inside := (area i j : ℝ) / (4 * 1096^2)
  let selected := whole * (u*v)
  if shade i = shade j then max 0 (selected-(whole-inside))
  else max (-inside) (-selected)
noncomputable def M1 (y : ℕ → ℝ) : ℝ := ∑ i ∈ range 130, (len i : ℝ) / 1096 * y i
noncomputable def M2 (y : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range 130, (α i * y i + β i * (y i)^2)) +
    ∑ i ∈ range 130, ∑ j ∈ range 130, pair i j (y i) (y j)

theorem model_eq :
    Classical.choose OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R1_H2_R1.g24_model
      = (M1, M2) :=
  (Classical.choose_spec OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R1_H2_R1.g24_model).trans rfl

/- Finite identities between the reduction data and the grid `G24`, by kernel evaluation. -/

theorem endpoint_eq : ∀ i < 131, endpoint i = G24.lo i := by decide +kernel

theorem ab_eq : ∀ i < 130,
    ((digit alphaWord 9 (min i (129-i)) : ℚ) / 300304 = G24.ai i ∧
      (digit betaWord 9 (min i (129-i)) : ℚ) / 1801824 = G24.bi i) := by decide +kernel

theorem shade_eq : ∀ i < 130, shade i = c1 (G24.lo i / 2 + 1) := by decide +kernel

theorem G24_N : G24.N = 130 := by decide +kernel

theorem const_le : ∑ i ∈ range 130, (6 * G24.len i ^ 2 + 2 * G24.len i) ≤ 203840 := by decide +kernel

theorem c1_ref : ∀ b < 548, c1 (b + 1) = (b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
    (274 ≤ b && b < 390) || (449 ≤ b && b < 486) || (514 ≤ b && b < 520)) := by decide +kernel

theorem len_eq {i : ℕ} (hi : i < 130) : len i = G24.len i := by
  unfold len Grid.len Grid.hi
  rw [endpoint_eq i (by omega), endpoint_eq (i+1) (by omega)]
  rfl

theorem α_eq {i : ℕ} (hi : i < 130) : α i = (G24.ai i : ℝ) := by
  rw [← (ab_eq i hi).1, α]; push_cast; rfl

theorem β_eq {i : ℕ} (hi : i < 130) : β i = (G24.bi i : ℝ) := by
  rw [← (ab_eq i hi).2, β]; push_cast; rfl

theorem quarter_eq (p q : ℕ) : quarter (2 * (q : ℤ) - p - 1) = K4 1096 p q := by
  unfold quarter K4
  split_ifs <;> omega

theorem list_sum_eq (f : ℕ → ℕ) (a : ℕ) : ∀ L : ℕ,
    ((List.range' (a+1) L).map f).sum = ∑ x ∈ Ioc a (a + L), f x := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih, ← Nat.add_assoc,
      Finset.sum_Ioc_succ_top (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.one_mul]
    congr 2
    omega

theorem area_eq {i j : ℕ} (hi : i < 130) (hj : j < 130) : area i j = G24.A4 i j := by
  unfold area Grid.A4
  rw [list_sum_eq]
  have hi' : endpoint i + len i = G24.hi i := by
    rw [len_eq hi, endpoint_eq i (by omega)]
    have := G24.lo_lt_hi Pair.G24_WF (i := i) (by rw [G24_N]; exact hi)
    unfold Grid.len; omega
  have hj' : endpoint j + len j = G24.hi j := by
    rw [len_eq hj, endpoint_eq j (by omega)]
    have := G24.lo_lt_hi Pair.G24_WF (i := j) (by rw [G24_N]; exact hj)
    unfold Grid.len; omega
  rw [hi', endpoint_eq i (by omega)]
  apply Finset.sum_congr rfl
  intro p _
  rw [list_sum_eq, hj', endpoint_eq j (by omega)]
  apply Finset.sum_congr rfl
  intro q _
  exact quarter_eq p q

theorem pair_eq {i j : ℕ} (hi : i < 130) (hj : j < 130) (u v : ℝ) :
    pair i j u v = G24.pterm i j u v := by
  have hw : ∀ k, k < 130 → (G24.wt k : ℝ) = (len k : ℝ) / 1096 := by
    intro k hk
    rw [len_eq hk]; unfold Grid.wt; push_cast; rfl
  have hs : (shade i = shade j) ↔ G24.sgn i * G24.sgn j = 1 := by
    unfold Grid.sgn
    rw [shade_eq i hi, shade_eq j hj]
    unfold sg
    cases c1 (G24.lo i / 2 + 1) <;> cases c1 (G24.lo j / 2 + 1) <;> simp
  unfold pair Grid.pterm
  simp only
  rw [hw i hi, hw j hj, area_eq hi hj]
  by_cases h : shade i = shade j
  · rw [if_pos h, if_pos (hs.1 h)]
    congr 1
    · ring
  · rw [if_neg h, if_neg (fun h' => h (hs.2 h'))]
    congr 1
    · ring

theorem M2_eq (y : ℕ → ℝ) : M2 y = G24.Lval y := by
  unfold M2 Grid.Lval
  rw [G24_N]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [α_eq hi, β_eq hi]
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hi hj
    exact pair_eq hi hj _ _

theorem M1_eq (y : ℕ → ℝ) : M1 y = G24.mval y := by
  unfold M1 Grid.mval
  rw [G24_N]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [len_eq hi]
  unfold Grid.wt
  push_cast
  rfl

/-- The signed cut gain is `-Σ H2 σ - 2 Qd (s* σ)`. -/
theorem gain_eq (w : ℕ) (hw : 1 ≤ w) (d : ℕ → Bool) :
    let n := 1096*w
    let ref := fun x : ℕ =>
      let b := (x - 1) / (2*w)
      b < 28 || (34 ≤ b && b < 62) || (99 ≤ b && b < 158) ||
      (274 ≤ b && b < 390) || (449 ≤ b && b < 486) || (514 ≤ b && b < 520)
    let R := ((Icc 1 n ×ˢ Icc 1 n).filter fun p : ℕ × ℕ =>
      p.1 + 1 ≤ 2*p.2 ∧ 2*p.2 ≤ p.1 + n)
    let σ : ℕ → ℤ := fun x => if d x = true then 1 else 0
    (∑ p ∈ R, (if d p.1 = d p.2 then 0 else
      if ref p.1 = ref p.2 then 1 else -1 : ℤ))
      = -(∑ x ∈ Icc 1 (nn w), H2 w x * σ x) - 2 * Qd (nn w) (fun x => sstar w x * σ x) := by
  intro n ref R σ
  have href : ∀ x ∈ Icc 1 n, sstar w x = if ref x then 1 else -1 := by
    intro x hx
    rw [mem_Icc] at hx
    have hb : (x - 1) / (2 * w) < 548 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hck : ck (2 * w) x = c1 ((x - 1) / (2 * w) + 1) := by
      unfold ck; congr 1
      rw [← Nat.add_div_right _ (by omega : 0 < 2 * w)]
      congr 1; omega
    unfold sstar sg
    rw [hck, c1_ref _ hb]
  have hH : ∑ x ∈ Icc 1 (nn w), H2 w x * σ x
      = -(crossA (nn w) (sstar w) σ + crossB (nn w) (sstar w) σ) := by
    unfold H2; exact H2_sum (nn w) (sstar w) σ
  rw [hH]
  have hnn : nn w = n := rfl
  unfold crossA crossB Qd
  rw [hnn]
  simp only [R]
  rw [Finset.sum_filter, Finset.sum_product]
  rw [neg_neg, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  rw [href x hx, href z hz]
  have hxz : (x + 1 ≤ 2 * z ∧ 2 * z ≤ x + n) ↔ (1 ≤ 2 * (z : ℤ) - x ∧ 2 * (z : ℤ) - x ≤ n) := by
    constructor <;> intro h <;> omega
  unfold rdI
  simp only [σ]
  by_cases hP : x + 1 ≤ 2 * z ∧ 2 * z ≤ x + n
  · rw [if_pos hP, if_pos (hxz.1 hP)]
    cases d x <;> cases d z <;> cases ref x <;> cases ref z <;> simp
  · rw [if_neg hP, if_neg (fun h => hP (hxz.2 h))]
    simp

end Bridge

end E1186Transfer

open Finset E1186Transfer E1186Transfer.Erdos1186Ex E1186Transfer.Bridge in
theorem OMA.solution : OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1186_erdos_1186_variants_prs_conjecture_R1_H1_R1_H2_R1.H2
  intro model
  have hm : model = (M1, M2) := model_eq
  intro w hw d n ref R t gain
  let σ : ℕ → ℤ := fun x => if d x = true then 1 else 0
  have hσ : IsInd σ := by
    intro x; simp only [σ]; split_ifs <;> simp
  have hWF := Pair.G24_WF
  refine ⟨G24.yv w σ, ?_, ?_, ?_⟩
  · intro i hi
    exact Grid.yv_mem G24 hWF w hw σ hσ (by rw [G24_N]; exact hi)
  · rw [hm]
    show M1 _ = _
    rw [M1_eq, Grid.mval_yv G24 hWF w hw σ]
    have : (∑ x ∈ Icc 1 (nn w), σ x) = (t : ℤ) := by
      simp only [σ, t]
      rw [Finset.sum_boole]
      rfl
    rw [this]
    rfl
  · rw [hm]
    show (gain : ℝ) + 2 * (n : ℝ) ^ 2 * M2 _ ≤ 110680 * n
    have hg := gain_eq w hw d
    have hgain : (gain : ℝ) = -((∑ x ∈ Icc 1 (nn w), H2 w x * σ x : ℤ) : ℝ)
        - 2 * ((Qd (nn w) (fun x => sstar w x * σ x) : ℤ) : ℝ) := by
      have : gain = -(∑ x ∈ Icc 1 (nn w), H2 w x * σ x) - 2 * Qd (nn w) (fun x => sstar w x * σ x) := hg
      rw [this]; push_cast; ring
    rw [hgain, M2_eq]
    have hP := pair_explicit G24 hWF w hw σ hσ
    have hcells : ((∑ x ∈ Icc 1 (nn w), H2 w x * σ x : ℤ) : ℝ)
        = ∑ i ∈ range 130, ((∑ x ∈ G24.cell w i, H2 w x * σ x : ℤ) : ℝ) := by
      rw [← Grid.cells_sum G24 hWF w, G24_N]; push_cast; rfl
    have hB : ∑ i ∈ range 130, (2 * (nn w : ℝ) ^ 2 * ((G24.ai i : ℝ) * G24.yv w σ i
          + (G24.bi i : ℝ) * G24.yv w σ i ^ 2) - (6 * (G24.len i : ℝ) ^ 2 + 2 * (G24.len i : ℝ)) * w)
        ≤ ∑ i ∈ range 130, ((∑ x ∈ G24.cell w i, H2 w x * σ x : ℤ) : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      exact cell_sound G24 nuTab24 tTab24 i (cellChk24 i hi) w hw σ hσ
    have hC : ∑ i ∈ range 130, (6 * (G24.len i : ℝ) ^ 2 + 2 * (G24.len i : ℝ)) ≤ 203840 := by
      exact_mod_cast const_le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hB
    rw [G24_N] at hP
    have hnR : (nn w : ℝ) = n := rfl
    have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
    have hn : (n : ℝ) = 1096 * w := by simp only [n]; push_cast; ring
    rw [hnR] at hB hP
    rw [← hcells] at hB
    have hCw := mul_le_mul_of_nonneg_right hC hw0
    unfold Grid.Lval
    rw [G24_N]
    nlinarith
