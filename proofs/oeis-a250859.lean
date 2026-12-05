import OMAStatements.S_oeis_a250859
import Mathlib

/-!
Proof for OEIS A250859.

The column graph of `stepOK` has a self-loop at every column and is otherwise acyclic: along an
edge both `bottom - top` and `min top bottom` are nondecreasing, and they determine the column.
So the transfer matrix is `1 + N` with `N` nilpotent, and `topWays n s e = Σ_i c(s,e,i) C(n,i)`
where `c(s,e,i)` counts strict paths of length `i`. The table `cf` lists these coefficients; the
kernel checks the base values and the Pascal-type step identity
`Σ_t [stepOK s t] c(t,e,i) = c(s,e,i) + c(s,e,i+1)`, and induction on `n` gives the formula.
`extras n w` is the number of weak compositions, with explicit polynomial values for `w ≤ 3`.
Substituting these into `layer` gives explicit polynomials in `n`, hence the closed form,
the recurrence (seventh differences of a sextic vanish) and the generating function.
-/

namespace OMA.S_oeis_a250859

open PowerSeries Finset

/-- Binomial-basis coefficients `cf s e i` of `n ↦ topWays n s e`. -/
def cfT : List (List (List ℕ)) := [[[1], [0, 2], [0, 3, 4], [0, 4, 12, 8], [], [], []], [[1, 1], [0, 3, 3], [0, 4, 11, 7], [0, 4, 21, 31, 14], [], [], []], [[1, 2, 1], [0, 4, 8, 4], [0, 4, 18, 24, 10], [0, 4, 28, 64, 60, 20], [], [], []], [[1, 3, 3, 1], [0, 4, 12, 12, 4], [0, 4, 22, 42, 34, 10], [0, 4, 32, 92, 124, 80, 20], [], [], []], [[], [1], [0, 2], [0, 3, 4], [], [], []], [[], [1], [0, 2], [0, 3, 4], [], [], []], [[], [1, 1], [0, 3, 3], [0, 3, 9, 6], [], [], []], [[], [1, 2, 1], [0, 3, 6, 3], [0, 3, 12, 15, 6], [], [], []], [[], [], [1], [0, 2], [], [], []], [[], [], [1], [0, 2], [], [], []], [[], [], [1], [0, 2], [], [], []], [[], [], [1, 1], [0, 2, 2], [], [], []], [[], [], [], [1], [], [], []], [[], [], [], [1], [], [], []], [[], [], [], [1], [], [], []], [[], [], [], [1], [], [], []]]

def cf (s e i : ℕ) : ℕ := ((cfT.getD s []).getD e []).getD i 0

theorem cf_base : ∀ s < 16, ∀ e < 7, cf s e 0 = (if s / 4 = e then 1 else 0) ∧ cf s e 7 = 0 := by
  decide +kernel

theorem cf_step : ∀ s < 16, ∀ e < 7, ∀ i < 7,
    (∑ t ∈ range 16, if stepOK s t then cf t e i else 0) = cf s e i + cf s e (i + 1) := by
  decide +kernel

theorem shift (f : ℕ → ℚ) (n : ℕ) : ∀ D : ℕ,
    (∑ i ∈ range (D + 1), f i * ((n + 1).choose i : ℚ)) + f (D + 1) * (n.choose D : ℚ) =
      ∑ i ∈ range (D + 1), (f i + f (i + 1)) * (n.choose i : ℚ)
  | 0 => by simp
  | D + 1 => by
    have h := shift f n D
    rw [sum_range_succ, sum_range_succ (fun i => (f i + f (i + 1)) * (n.choose i : ℚ)), ← h,
      Nat.choose_succ_succ']
    push_cast; ring

theorem top_eq (n : ℕ) : ∀ s e, s < 16 → e < 7 →
    topWays n s e = ∑ i ∈ range 7, (cf s e i : ℚ) * (n.choose i : ℚ) := by
  induction n with
  | zero =>
    intro s e hs he
    rw [sum_range_succ']
    simp only [Nat.choose_zero_succ, Nat.cast_zero, mul_zero, sum_const_zero, zero_add,
      Nat.choose_self, Nat.cast_one, mul_one]
    rw [(cf_base s hs e he).1, topWays]
    split_ifs <;> simp
  | succ n ih =>
    intro s e hs he
    rw [topWays]
    have h1 : ∀ t ∈ range 16, (if stepOK s t then topWays n t e else 0) =
        ∑ i ∈ range 7, (if stepOK s t then (cf t e i : ℚ) else 0) * (n.choose i : ℚ) := by
      intro t ht
      rw [ih t e (mem_range.1 ht) he]
      split_ifs <;> simp
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ i ∈ range 7,
        (∑ t ∈ range 16, (if stepOK s t then (cf t e i : ℚ) else 0) * (n.choose i : ℚ)) =
          ((cf s e i : ℚ) + (cf s e (i + 1) : ℚ)) * (n.choose i : ℚ) := by
      intro i hi
      rw [← sum_mul]
      congr 1
      have h := congrArg (Nat.cast : ℕ → ℚ) (cf_step s hs e he i (mem_range.1 hi))
      push_cast at h
      exact h
    rw [sum_congr rfl h2]
    have hs' := shift (fun i => (cf s e i : ℚ)) n 6
    rw [← hs', (cf_base s hs e he).2]
    simp

theorem ch (n : ℕ) : (n.choose 0 : ℚ) = 1 ∧ (n.choose 1 : ℚ) = n ∧
    (n.choose 2 : ℚ) = n * (n - 1) / 2 ∧ (n.choose 3 : ℚ) = n * (n - 1) * (n - 2) / 6 ∧
    (n.choose 4 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) / 24 ∧
    (n.choose 5 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) / 120 ∧
    (n.choose 6 : ℚ) = n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) / 720 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ih
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · push_cast; simp
    · rw [Nat.choose_succ_succ' n 1]; push_cast; rw [h1, h2]; ring
    · rw [Nat.choose_succ_succ' n 2]; push_cast; rw [h2, h3]; ring
    · rw [Nat.choose_succ_succ' n 3]; push_cast; rw [h3, h4]; ring
    · rw [Nat.choose_succ_succ' n 4]; push_cast; rw [h4, h5]; ring
    · rw [Nat.choose_succ_succ' n 5]; push_cast; rw [h5, h6]; ring

theorem ex_eq (n : ℕ) : extras n 0 = 1 ∧ extras n 1 = n ∧ extras n 2 = n * (n + 1) / 2 ∧
    extras n 3 = n * (n + 1) * (n + 2) / 6 := by
  induction n with
  | zero => simp [extras]
  | succ n ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [extras, sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self,
        show (1 : ℕ) - 1 = 0 from rfl, show (2 : ℕ) - 1 = 1 from rfl, show (2 : ℕ) - 2 = 0 from rfl,
        show (3 : ℕ) - 1 = 2 from rfl, show (3 : ℕ) - 2 = 1 from rfl,
        show (3 : ℕ) - 3 = 0 from rfl, h0, h1, h2, h3] <;> push_cast <;> ring

/-- Column sums of the coefficient table for the first layer. -/
def gtab : List (List ℕ) := [[16, 10, 5, 1, 0, 0, 0], [0, 31, 34, 19, 4, 0, 0], [0, 27, 84, 94, 50, 10, 0], [0, 16, 93, 195, 198, 100, 20]]

def gg (u i : ℕ) : ℕ := (gtab.getD u []).getD i 0

theorem gg_eq : ∀ u < 4, ∀ i < 7, (∑ s ∈ range 16, cf s (s / 4 + u) i) = gg u i := by
  decide +kernel

theorem lay0 (n u : ℕ) (hu : u < 4) : layer n 0 u =
    ∑ i ∈ range 7, (gg u i : ℚ) * (n.choose i : ℚ) := by
  rw [layer]
  have h1 : ∀ s ∈ range 16, topWays n s (s / 4 + u) =
      ∑ i ∈ range 7, (cf s (s / 4 + u) i : ℚ) * (n.choose i : ℚ) := by
    intro s hs
    have := mem_range.1 hs
    exact top_eq n s _ this (by omega)
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun i hi => ?_)
  rw [← sum_mul, ← gg_eq u hu i (mem_range.1 hi)]
  push_cast
  rfl

theorem L0_0 (n : ℕ) : layer n 0 0 = (16:ℚ) + (47/6:ℚ)*(n:ℚ)^1 + (2:ℚ)*(n:ℚ)^2 + (1/6:ℚ)*(n:ℚ)^3 := by
  rw [lay0 n 0 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L0_1 (n : ℕ) : layer n 0 1 = (58/3:ℚ)*(n:ℚ)^1 + (28/3:ℚ)*(n:ℚ)^2 + (13/6:ℚ)*(n:ℚ)^3 + (1/6:ℚ)*(n:ℚ)^4 := by
  rw [lay0 n 1 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L0_2 (n : ℕ) : layer n 0 2 = (35/6:ℚ)*(n:ℚ)^1 + (55/4:ℚ)*(n:ℚ)^2 + (73/12:ℚ)*(n:ℚ)^3 + (5/4:ℚ)*(n:ℚ)^4 + (1/12:ℚ)*(n:ℚ)^5 := by
  rw [lay0 n 2 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L0_3 (n : ℕ) : layer n 0 3 = (5/3:ℚ)*(n:ℚ)^1 + (205/36:ℚ)*(n:ℚ)^2 + (71/12:ℚ)*(n:ℚ)^3 + (41/18:ℚ)*(n:ℚ)^4 + (5/12:ℚ)*(n:ℚ)^5 + (1/36:ℚ)*(n:ℚ)^6 := by
  rw [lay0 n 3 (by norm_num)]
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := ch n
  simp only [sum_range_succ, sum_range_zero, gg, gtab, List.getD_cons_succ, List.getD_cons_zero, c0, c1, c2, c3, c4, c5, c6]
  push_cast; ring

theorem L1_0 (n : ℕ) : layer n 1 0 = (64:ℚ) + (94/3:ℚ)*(n:ℚ)^1 + (8:ℚ)*(n:ℚ)^2 + (2/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n]
  push_cast; ring

theorem L1_1 (n : ℕ) : layer n 1 1 = (106:ℚ)*(n:ℚ)^1 + (103/2:ℚ)*(n:ℚ)^2 + (25/2:ℚ)*(n:ℚ)^3 + (1:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n, L0_1 n]
  push_cast; ring

theorem L1_2 (n : ℕ) : layer n 1 2 = (83/3:ℚ)*(n:ℚ)^1 + (90:ℚ)*(n:ℚ)^2 + (122/3:ℚ)*(n:ℚ)^3 + (9:ℚ)*(n:ℚ)^4 + (2/3:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n, L0_1 n, L0_2 n]
  push_cast; ring

theorem L1_3 (n : ℕ) : layer n 1 3 = (7:ℚ)*(n:ℚ)^1 + (1145/36:ℚ)*(n:ℚ)^2 + (165/4:ℚ)*(n:ℚ)^3 + (593/36:ℚ)*(n:ℚ)^4 + (13/4:ℚ)*(n:ℚ)^5 + (2/9:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L0_0 n, L0_1 n, L0_2 n, L0_3 n]
  push_cast; ring

theorem L2_0 (n : ℕ) : layer n 2 0 = (256:ℚ) + (376/3:ℚ)*(n:ℚ)^1 + (32:ℚ)*(n:ℚ)^2 + (8/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n]
  push_cast; ring

theorem L2_1 (n : ℕ) : layer n 2 1 = (510:ℚ)*(n:ℚ)^1 + (497/2:ℚ)*(n:ℚ)^2 + (123/2:ℚ)*(n:ℚ)^3 + (5:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n, L1_1 n]
  push_cast; ring

theorem L2_2 (n : ℕ) : layer n 2 2 = (358/3:ℚ)*(n:ℚ)^1 + (1462/3:ℚ)*(n:ℚ)^2 + (671/3:ℚ)*(n:ℚ)^3 + (155/3:ℚ)*(n:ℚ)^4 + (4:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n, L1_1 n, L1_2 n]
  push_cast; ring

theorem L2_3 (n : ℕ) : layer n 2 3 = (85/3:ℚ)*(n:ℚ)^1 + (1859/12:ℚ)*(n:ℚ)^2 + (239:ℚ)*(n:ℚ)^3 + (1183/12:ℚ)*(n:ℚ)^4 + (62/3:ℚ)*(n:ℚ)^5 + (3/2:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L1_0 n, L1_1 n, L1_2 n, L1_3 n]
  push_cast; ring

theorem L3_0 (n : ℕ) : layer n 3 0 = (1024:ℚ) + (1504/3:ℚ)*(n:ℚ)^1 + (128:ℚ)*(n:ℚ)^2 + (32/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n]
  push_cast; ring

theorem L3_1 (n : ℕ) : layer n 3 1 = (2298:ℚ)*(n:ℚ)^1 + (2243/2:ℚ)*(n:ℚ)^2 + (561/2:ℚ)*(n:ℚ)^3 + (23:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n, L2_1 n]
  push_cast; ring

theorem L3_2 (n : ℕ) : layer n 3 2 = (1484/3:ℚ)*(n:ℚ)^1 + (2376:ℚ)*(n:ℚ)^2 + (3305/3:ℚ)*(n:ℚ)^3 + (261:ℚ)*(n:ℚ)^4 + (62/3:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n, L2_1 n, L2_2 n]
  push_cast; ring

theorem L3_3 (n : ℕ) : layer n 3 3 = (341/3:ℚ)*(n:ℚ)^1 + (25165/36:ℚ)*(n:ℚ)^2 + (14659/12:ℚ)*(n:ℚ)^3 + (18541/36:ℚ)*(n:ℚ)^4 + (449/4:ℚ)*(n:ℚ)^5 + (76/9:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L2_0 n, L2_1 n, L2_2 n, L2_3 n]
  push_cast; ring

theorem L4_0 (n : ℕ) : layer n 4 0 = (4096:ℚ) + (6016/3:ℚ)*(n:ℚ)^1 + (512:ℚ)*(n:ℚ)^2 + (128/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n]
  push_cast; ring

theorem L4_1 (n : ℕ) : layer n 4 1 = (9966:ℚ)*(n:ℚ)^1 + (9737/2:ℚ)*(n:ℚ)^2 + (2451/2:ℚ)*(n:ℚ)^3 + (101:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n, L3_1 n]
  push_cast; ring

theorem L4_2 (n : ℕ) : layer n 4 2 = (6040/3:ℚ)*(n:ℚ)^1 + (32620/3:ℚ)*(n:ℚ)^2 + (15227/3:ℚ)*(n:ℚ)^3 + (3665/3:ℚ)*(n:ℚ)^4 + (98:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n, L3_1 n, L3_2 n]
  push_cast; ring

theorem L4_3 (n : ℕ) : layer n 4 3 = (455:ℚ)*(n:ℚ)^1 + (108785/36:ℚ)*(n:ℚ)^2 + (17314/3:ℚ)*(n:ℚ)^3 + (88877/36:ℚ)*(n:ℚ)^4 + (1655/3:ℚ)*(n:ℚ)^5 + (763/18:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L3_0 n, L3_1 n, L3_2 n, L3_3 n]
  push_cast; ring

theorem L5_0 (n : ℕ) : layer n 5 0 = (16384:ℚ) + (24064/3:ℚ)*(n:ℚ)^1 + (2048:ℚ)*(n:ℚ)^2 + (512/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n]
  push_cast; ring

theorem L5_1 (n : ℕ) : layer n 5 1 = (42186:ℚ)*(n:ℚ)^1 + (41243/2:ℚ)*(n:ℚ)^2 + (10425/2:ℚ)*(n:ℚ)^3 + (431:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n, L4_1 n]
  push_cast; ring

theorem L5_2 (n : ℕ) : layer n 5 2 = (24368/3:ℚ)*(n:ℚ)^1 + (47780:ℚ)*(n:ℚ)^2 + (67217/3:ℚ)*(n:ℚ)^3 + (5449:ℚ)*(n:ℚ)^4 + (1322/3:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n, L4_1 n, L4_2 n]
  push_cast; ring

theorem L5_3 (n : ℕ) : layer n 5 3 = (5461/3:ℚ)*(n:ℚ)^1 + (152815/12:ℚ)*(n:ℚ)^2 + (311015/12:ℚ)*(n:ℚ)^3 + (134351/12:ℚ)*(n:ℚ)^4 + (10173/4:ℚ)*(n:ℚ)^5 + (198:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L4_0 n, L4_1 n, L4_2 n, L4_3 n]
  push_cast; ring

theorem L6_0 (n : ℕ) : layer n 6 0 = (65536:ℚ) + (96256/3:ℚ)*(n:ℚ)^1 + (8192:ℚ)*(n:ℚ)^2 + (2048/3:ℚ)*(n:ℚ)^3 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n]
  push_cast; ring

theorem L6_1 (n : ℕ) : layer n 6 1 = (175710:ℚ)*(n:ℚ)^1 + (171857/2:ℚ)*(n:ℚ)^2 + (43563/2:ℚ)*(n:ℚ)^3 + (1805:ℚ)*(n:ℚ)^4 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n, L5_1 n]
  push_cast; ring

theorem L6_2 (n : ℕ) : layer n 6 2 = (97888/3:ℚ)*(n:ℚ)^1 + (613012/3:ℚ)*(n:ℚ)^2 + (288371/3:ℚ)*(n:ℚ)^3 + (70625/3:ℚ)*(n:ℚ)^4 + (1914:ℚ)*(n:ℚ)^5 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n, L5_1 n, L5_2 n]
  push_cast; ring

theorem L6_3 (n : ℕ) : layer n 6 3 = (21845/3:ℚ)*(n:ℚ)^1 + (1901377/36:ℚ)*(n:ℚ)^2 + (337577/3:ℚ)*(n:ℚ)^3 + (1761709/36:ℚ)*(n:ℚ)^4 + (33722/3:ℚ)*(n:ℚ)^5 + (15887/18:ℚ)*(n:ℚ)^6 := by
  obtain ⟨e0, e1, e2, e3⟩ := ex_eq n
  rw [layer]
  simp only [sum_range_succ, sum_range_zero, Nat.sub_zero, Nat.sub_self, show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl, e0, e1, e2, e3, L5_0 n, L5_1 n, L5_2 n, L5_3 n]
  push_cast; ring

theorem closed (n : ℕ) : a n = (65536:ℚ) + (743119/3:ℚ)*(n:ℚ)^1 + (12645859/36:ℚ)*(n:ℚ)^2 + (462227/2:ℚ)*(n:ℚ)^3 + (2674189/36:ℚ)*(n:ℚ)^4 + (39464/3:ℚ)*(n:ℚ)^5 + (15887/18:ℚ)*(n:ℚ)^6 := by
  simp only [a, sum_range_succ, sum_range_zero, L6_0 n, L6_1 n, L6_2 n, L6_3 n]
  ring

theorem values : a 1 = 983950 ∧ a 2 = 5480917 ∧ a 3 = 20067117 ∧ a 4 = 57570016 ∧ a 5 = 140301126 ∧ a 6 = 303858745 ∧ a 7 = 601566177 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [closed] <;> norm_num

theorem den_rec (m : ℕ) : (1:ℚ) * a (m + 8) + (-7:ℚ) * a (m + 7) + (21:ℚ) * a (m + 6) + (-35:ℚ) * a (m + 5) + (35:ℚ) * a (m + 4) + (-21:ℚ) * a (m + 3) + (7:ℚ) * a (m + 2) + (-1:ℚ) * a (m + 1) = 0 := by
  rw [closed (m + 8), closed (m + 7), closed (m + 6), closed (m + 5), closed (m + 4), closed (m + 3), closed (m + 2), closed (m + 1)]
  push_cast; ring

theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * (1 - PowerSeries.X) ^ 7 =
    PowerSeries.X * (983950 - 1406733*PowerSeries.X + 2363648*PowerSeries.X^2 - 2238796*PowerSeries.X^3 + 1326626*PowerSeries.X^4 - 458751*PowerSeries.X^5 + 65536*PowerSeries.X^6) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) with hA
  have e1 : A * (1 - X) ^ 7 = C (1 : ℚ) * (A * X ^ 0) + C (-7 : ℚ) * (A * X ^ 1) + C (21 : ℚ) * (A * X ^ 2) + C (-35 : ℚ) * (A * X ^ 3) + C (35 : ℚ) * (A * X ^ 4) + C (-21 : ℚ) * (A * X ^ 5) + C (7 : ℚ) * (A * X ^ 6) + C (-1 : ℚ) * (A * X ^ 7) := by
    simp only [map_intCast, map_natCast, map_ofNat, map_neg, map_one, map_zero]; ring
  have e2 : (X * (983950 - 1406733*X + 2363648*X^2 - 2238796*X^3 + 1326626*X^4 - 458751*X^5 + 65536*X^6) : ℚ⟦X⟧) = X ^ 0 * C (0 : ℚ) + X ^ 1 * C (983950 : ℚ) + X ^ 2 * C (-1406733 : ℚ) + X ^ 3 * C (2363648 : ℚ) + X ^ 4 * C (-2238796 : ℚ) + X ^ 5 * C (1326626 : ℚ) + X ^ 6 * C (-458751 : ℚ) + X ^ 7 * C (65536 : ℚ) := by
    simp only [map_intCast, map_natCast, map_ofNat, map_neg, map_one, map_zero]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℚ) else a k := fun k => by rw [hA, coeff_mk]
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := values
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp_all <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have h := den_rec m
    simp only [show m + 8 - 0 = m + 8 by omega, show ¬ m + 8 = 0 by omega, show 0 ≤ m + 8 by omega, show m + 8 - 1 = m + 7 by omega, show ¬ m + 7 = 0 by omega, show 1 ≤ m + 8 by omega, show m + 8 - 2 = m + 6 by omega, show ¬ m + 6 = 0 by omega, show 2 ≤ m + 8 by omega, show m + 8 - 3 = m + 5 by omega, show ¬ m + 5 = 0 by omega, show 3 ≤ m + 8 by omega, show m + 8 - 4 = m + 4 by omega, show ¬ m + 4 = 0 by omega, show 4 ≤ m + 8 by omega, show m + 8 - 5 = m + 3 by omega, show ¬ m + 3 = 0 by omega, show 5 ≤ m + 8 by omega, show m + 8 - 6 = m + 2 by omega, show ¬ m + 2 = 0 by omega, show 6 ≤ m + 8 by omega, show m + 8 - 7 = m + 1 by omega, show ¬ m + 1 = 0 by omega, show 7 ≤ m + 8 by omega, show ¬ m + 8 = 0 by omega, show ¬ m + 8 = 1 by omega, show ¬ m + 8 = 2 by omega, show ¬ m + 8 = 3 by omega, show ¬ m + 8 = 4 by omega, show ¬ m + 8 = 5 by omega, show ¬ m + 8 = 6 by omega, show ¬ m + 8 = 7 by omega, if_true, if_false, Nat.sub_zero, ite_true, ite_false]
    linear_combination h

theorem main_proof : type_of% @main := by
  refine ⟨fun n _ => ?_, fun n hn => ?_, gf⟩
  · rw [closed]; ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    simp only [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega, show k + 8 - 6 = k + 2 by omega, show k + 8 - 7 = k + 1 by omega]
    linear_combination den_rec k

end OMA.S_oeis_a250859

theorem OMA.solution : type_of% @OMA.S_oeis_a250859.main :=
  OMA.S_oeis_a250859.main_proof

