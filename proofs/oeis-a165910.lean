import OMAStatements.S_oeis_a165910
import Mathlib

/-! Proof for OEIS A165910. For `attach s t`, with `len` the number of nodes, `sd` the sum of the
depths and `dd` the sum of the distances over ordered pairs of nodes:
`len = len s + len t`, `sd = sd s + sd t + len t`,
`dd = dd s + dd t + 2 (sd s len t + len s len t + len s sd t)`.
So along the Fibonacci trees `N = len`, `S = sd`, `W = dd / 2` satisfy
`N(j+2) = N(j+1) + N(j)`, `S(j+2) = S(j+1) + S(j) + N(j)`,
`W(j+2) = W(j+1) + W(j) + S(j+1) N(j) + N(j+1) N(j) + N(j+1) S(j)`.
For any sequences with these recurrences (any initial values), `W` satisfies the linear
recurrence with characteristic polynomial `(1 - x - x^2)(1 + x)^2(1 - 3x + x^2)^2` (reversed):
expressing `W(j+2), ..., W(j+8)` in terms of `N(j), N(j+1), S(j), S(j+1), W(j), W(j+1)` this is a
polynomial identity. The g.f. follows by comparing coefficients.
Credit: K. Viswanathan Iyer, K. R. Udaya Kumar Reddy -/

namespace OMA.P165910
open OMA.S_oeis_a165910

def len (t : Tree) : ℕ := (nodes t).length
def sd (t : Tree) : ℕ := ((nodes t).map (depth t)).sum
def dd (t : Tree) : ℕ := ((nodes t).map fun u => ((nodes t).map fun v => dist t u v).sum).sum

lemma sum_add_one (L : List (List Bool)) (f : List Bool → ℕ) :
    (L.map fun p => f p + 1).sum = (L.map f).sum + L.length := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

lemma sum_add (L : List (List Bool)) (f g : List Bool → ℕ) :
    (L.map fun p => f p + g p).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

lemma cross (L M : List (List Bool)) (f g : List Bool → ℕ) :
    (L.map fun p => (M.map fun q => f p + 1 + g q).sum).sum =
      (L.map f).sum * M.length + L.length * M.length + L.length * (M.map g).sum := by
  have hM : ∀ x, (M.map fun q => f x + 1 + g q).sum = (f x + 1) * M.length + (M.map g).sum := by
    intro x
    induction M with
    | nil => simp
    | cons y M ihM => simp only [List.map_cons, List.sum_cons, ihM, List.length_cons]; ring
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [ih, hM]
    ring

lemma len_attach (s t : Tree) : len (.attach s t) = len s + len t := by
  simp [len, nodes]

lemma sd_attach (s t : Tree) : sd (.attach s t) = sd s + sd t + len t := by
  simp only [sd, len, nodes, List.map_append, List.sum_append, List.map_map, Function.comp_def, depth]
  rw [sum_add_one]; ring

lemma dd_attach (s t : Tree) :
    dd (.attach s t) = dd s + dd t + 2 * (sd s * len t + len s * len t + len s * sd t) := by
  simp only [dd, sd, len, nodes, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    OMA.S_oeis_a165910.dist]
  rw [sum_add, sum_add, cross, cross]
  ring

lemma fib_rec (j : ℕ) : fibTree (j + 2) = .attach (fibTree (j + 1)) (fibTree j) := rfl

lemma dd_even (j : ℕ) : 2 ∣ dd (fibTree j) ∧ 2 ∣ dd (fibTree (j + 1)) := by
  induction j with
  | zero => exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  | succ j ih =>
    refine ⟨ih.2, ?_⟩
    rw [fib_rec, dd_attach]
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := ih
    rw [hx, hy]
    exact ⟨y + x + (sd (fibTree (j + 1)) * len (fibTree j) + len (fibTree (j + 1)) * len (fibTree j) +
      len (fibTree (j + 1)) * sd (fibTree j)), by ring⟩

noncomputable def Nq (j : ℕ) : ℚ := len (fibTree j)
noncomputable def Sq (j : ℕ) : ℚ := sd (fibTree j)
noncomputable def Wq (j : ℕ) : ℚ := (dd (fibTree j) : ℚ) / 2

lemma hNq (i : ℕ) : Nq (i + 2) = Nq (i + 1) + Nq i := by
  simp only [Nq]; rw [fib_rec, len_attach]; push_cast; ring

lemma hSq (i : ℕ) : Sq (i + 2) = Sq (i + 1) + Sq i + Nq i := by
  simp only [Sq, Nq]; rw [fib_rec, sd_attach]; push_cast; ring

lemma hWq (i : ℕ) : Wq (i + 2) = Wq (i + 1) + Wq i + Sq (i + 1) * Nq i + Nq (i + 1) * Nq i +
    Nq (i + 1) * Sq i := by
  simp only [Wq, Sq, Nq]; rw [fib_rec, dd_attach]; push_cast; ring

lemma a_eq (k : ℕ) : (a k : ℚ) = Wq (k + 1) := by
  unfold a wiener Wq
  change ((dd (fibTree (k + 1)) / 2 : ℕ) : ℚ) = _
  rw [Nat.cast_div (dd_even (k + 1)).1 (by norm_num)]
  norm_num

lemma a0 : a 0 = 0 := by decide
lemma a1 : a 1 = 1 := by decide
lemma a2 : a 2 = 4 := by decide
lemma a3 : a 3 = 18 := by decide
lemma a4 : a 4 = 62 := by decide
lemma a5 : a 5 = 210 := by decide
lemma a6 : a 6 = 666 := by decide
lemma a7 : a 7 = 2063 := by decide

lemma key (N S W : ℕ → ℚ) (hN : ∀ i, N (i + 2) = N (i + 1) + N i)
    (hS : ∀ i, S (i + 2) = S (i + 1) + S i + N i)
    (hW : ∀ i, W (i + 2) = W (i + 1) + W i + S (i + 1) * N i + N (i + 1) * N i + N (i + 1) * S i)
    (j : ℕ) : W (j + 8) = 5 * W (j + 7) - 3 * W (j + 6) - 14 * W (j + 5) + 10 * W (j + 4) +
      14 * W (j + 3) - 5 * W (j + 2) - 3 * W (j + 1) + W j := by
  have hn2 : N (j + 2) = N (j + 1) + N j := hN j
  have n2 : N (j + 2) = N j + N (j + 1) := by
    rw [hn2]; ring
  have hs2 : S (j + 2) = S (j + 1) + S j + N j := hS j
  have s2 : S (j + 2) = N j + S j + S (j + 1) := by
    rw [hs2]; ring
  have hw2 : W (j + 2) = W (j + 1) + W j + S (j + 1) * N j + N (j + 1) * N j + N (j + 1) * S j := hW j
  have w2 : W (j + 2) = N j * N (j + 1) + N j * S (j + 1) + N (j + 1) * S j + W j + W (j + 1) := by
    rw [hw2]; ring
  have hn3 : N (j + 3) = N (j + 2) + N (j + 1) := hN (j + 1)
  have n3 : N (j + 3) = N j + 2 * N (j + 1) := by
    rw [hn3, n2]; ring
  have hs3 : S (j + 3) = S (j + 2) + S (j + 1) + N (j + 1) := hS (j + 1)
  have s3 : S (j + 3) = N j + N (j + 1) + S j + 2 * S (j + 1) := by
    rw [hs3, s2]; ring
  have hw3 : W (j + 3) = W (j + 2) + W (j + 1) + S (j + 2) * N (j + 1) + N (j + 2) * N (j + 1) + N (j + 2) * S (j + 1) := hW (j + 1)
  have w3 : W (j + 3) = 3 * N j * N (j + 1) + 2 * N j * S (j + 1) + N (j + 1) * N (j + 1) + 2 * N (j + 1) * S j + 2 * N (j + 1) * S (j + 1) + W j + 2 * W (j + 1) := by
    rw [hw3, w2, s2, n2]; ring
  have hn4 : N (j + 4) = N (j + 3) + N (j + 2) := hN (j + 2)
  have n4 : N (j + 4) = 2 * N j + 3 * N (j + 1) := by
    rw [hn4, n3, n2]; ring
  have hs4 : S (j + 4) = S (j + 3) + S (j + 2) + N (j + 2) := hS (j + 2)
  have s4 : S (j + 4) = 3 * N j + 2 * N (j + 1) + 2 * S j + 3 * S (j + 1) := by
    rw [hs4, s3, s2, n2]; ring
  have hw4 : W (j + 4) = W (j + 3) + W (j + 2) + S (j + 3) * N (j + 2) + N (j + 3) * N (j + 2) + N (j + 3) * S (j + 2) := hW (j + 2)
  have w4 : W (j + 4) = 3 * N j * N j + 11 * N j * N (j + 1) + 2 * N j * S j + 6 * N j * S (j + 1) + 4 * N (j + 1) * N (j + 1) + 6 * N (j + 1) * S j + 6 * N (j + 1) * S (j + 1) + 2 * W j + 3 * W (j + 1) := by
    rw [hw4, w3, w2, s3, s2, n3, n2]; ring
  have hn5 : N (j + 5) = N (j + 4) + N (j + 3) := hN (j + 3)
  have n5 : N (j + 5) = 3 * N j + 5 * N (j + 1) := by
    rw [hn5, n4, n3]; ring
  have hs5 : S (j + 5) = S (j + 4) + S (j + 3) + N (j + 3) := hS (j + 3)
  have s5 : S (j + 5) = 5 * N j + 5 * N (j + 1) + 3 * S j + 5 * S (j + 1) := by
    rw [hs5, s4, s3, n3]; ring
  have hw5 : W (j + 5) = W (j + 4) + W (j + 3) + S (j + 4) * N (j + 3) + N (j + 4) * N (j + 3) + N (j + 4) * S (j + 3) := hW (j + 3)
  have w5 : W (j + 5) = 10 * N j * N j + 34 * N j * N (j + 1) + 6 * N j * S j + 15 * N j * S (j + 1) + 18 * N (j + 1) * N (j + 1) + 15 * N (j + 1) * S j + 20 * N (j + 1) * S (j + 1) + 3 * W j + 5 * W (j + 1) := by
    rw [hw5, w4, w3, s4, s3, n4, n3]; ring
  have hn6 : N (j + 6) = N (j + 5) + N (j + 4) := hN (j + 4)
  have n6 : N (j + 6) = 5 * N j + 8 * N (j + 1) := by
    rw [hn6, n5, n4]; ring
  have hs6 : S (j + 6) = S (j + 5) + S (j + 4) + N (j + 4) := hS (j + 4)
  have s6 : S (j + 6) = 10 * N j + 10 * N (j + 1) + 5 * S j + 8 * S (j + 1) := by
    rw [hs6, s5, s4, n4]; ring
  have hw6 : W (j + 6) = W (j + 5) + W (j + 4) + S (j + 5) * N (j + 4) + N (j + 5) * N (j + 4) + N (j + 5) * S (j + 4) := hW (j + 4)
  have w6 : W (j + 6) = 38 * N j * N j + 110 * N j * N (j + 1) + 20 * N j * S j + 40 * N j * S (j + 1) + 62 * N (j + 1) * N (j + 1) + 40 * N (j + 1) * S j + 56 * N (j + 1) * S (j + 1) + 5 * W j + 8 * W (j + 1) := by
    rw [hw6, w5, w4, s5, s4, n5, n4]; ring
  have hn7 : N (j + 7) = N (j + 6) + N (j + 5) := hN (j + 5)
  have n7 : N (j + 7) = 8 * N j + 13 * N (j + 1) := by
    rw [hn7, n6, n5]; ring
  have hs7 : S (j + 7) = S (j + 6) + S (j + 5) + N (j + 5) := hS (j + 5)
  have s7 : S (j + 7) = 18 * N j + 20 * N (j + 1) + 8 * S j + 13 * S (j + 1) := by
    rw [hs7, s6, s5, n5]; ring
  have hw7 : W (j + 7) = W (j + 6) + W (j + 5) + S (j + 6) * N (j + 5) + N (j + 6) * N (j + 5) + N (j + 6) * S (j + 5) := hW (j + 5)
  have w7 : W (j + 7) = 118 * N j * N j + 338 * N j * N (j + 1) + 56 * N j * S j + 104 * N j * S (j + 1) + 210 * N (j + 1) * N (j + 1) + 104 * N (j + 1) * S j + 156 * N (j + 1) * S (j + 1) + 8 * W j + 13 * W (j + 1) := by
    rw [hw7, w6, w5, s6, s5, n6, n5]; ring
  have hn8 : N (j + 8) = N (j + 7) + N (j + 6) := hN (j + 6)
  have n8 : N (j + 8) = 13 * N j + 21 * N (j + 1) := by
    rw [hn8, n7, n6]; ring
  have hs8 : S (j + 8) = S (j + 7) + S (j + 6) + N (j + 6) := hS (j + 6)
  have s8 : S (j + 8) = 33 * N j + 38 * N (j + 1) + 13 * S j + 21 * S (j + 1) := by
    rw [hs8, s7, s6, n6]; ring
  have hw8 : W (j + 8) = W (j + 7) + W (j + 6) + S (j + 7) * N (j + 6) + N (j + 7) * N (j + 6) + N (j + 7) * S (j + 6) := hW (j + 6)
  have w8 : W (j + 8) = 366 * N j * N j + 1031 * N j * N (j + 1) + 156 * N j * S j + 273 * N j * S (j + 1) + 666 * N (j + 1) * N (j + 1) + 273 * N (j + 1) * S j + 420 * N (j + 1) * S (j + 1) + 13 * W j + 21 * W (j + 1) := by
    rw [hw8, w7, w6, s7, s6, n7, n6]; ring
  rw [w8, w7, w6, w5, w4, w3, w2]; ring
lemma rec9 (j : ℕ) : Wq (j + 9) = 5 * Wq (j + 8) - 3 * Wq (j + 7) - 14 * Wq (j + 6) + 10 * Wq (j + 5) +
    14 * Wq (j + 4) - 5 * Wq (j + 3) - 3 * Wq (j + 2) + Wq (j + 1) :=
  key Nq Sq Wq hNq hSq hWq (j + 1)

end OMA.P165910

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a165910.main := by
  have hD : ((1 - X ^ 2 - X) * (1 + X) ^ 2 * (X ^ 2 - 3 * X + 1) ^ 2 : PowerSeries ℚ) =
      1 - C (5 : ℚ) * X ^ 1 + C (3 : ℚ) * X ^ 2 + C (14 : ℚ) * X ^ 3 - C (10 : ℚ) * X ^ 4 -
        C (14 : ℚ) * X ^ 5 + C (5 : ℚ) * X ^ 6 + C (3 : ℚ) * X ^ 7 - X ^ 8 := by
    simp only [map_ofNat]; ring
  have hN : (X * (1 - X + X ^ 2 - 2 * X ^ 3) : PowerSeries ℚ) =
      X ^ 1 - X ^ 2 + X ^ 3 - C (2 : ℚ) * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext m
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, coeff_mk, mul_left_comm _ (C _),
    coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_C]
  rcases Nat.lt_or_ge m 8 with hm | hm
  · interval_cases m <;> norm_num [OMA.P165910.a0, OMA.P165910.a1, OMA.P165910.a2, OMA.P165910.a3, OMA.P165910.a4, OMA.P165910.a5, OMA.P165910.a6, OMA.P165910.a7]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 8 := ⟨m - 8, by omega⟩
    simp only [if_pos (show 1 ≤ j + 8 by omega), if_pos (show 2 ≤ j + 8 by omega), if_pos (show 3 ≤ j + 8 by omega), if_pos (show 4 ≤ j + 8 by omega), if_pos (show 5 ≤ j + 8 by omega), if_pos (show 6 ≤ j + 8 by omega), if_pos (show 7 ≤ j + 8 by omega), if_pos (show 8 ≤ j + 8 by omega)]
    simp only [if_neg (show ¬ (j + 8 = 1) by omega), if_neg (show ¬ (j + 8 = 2) by omega), if_neg (show ¬ (j + 8 = 3) by omega), if_neg (show ¬ (j + 8 - 4 = 0) by omega)]
    rw [show j + 8 - 1 = j + 7 by omega, show j + 8 - 2 = j + 6 by omega, show j + 8 - 3 = j + 5 by omega, show j + 8 - 4 = j + 4 by omega, show j + 8 - 5 = j + 3 by omega, show j + 8 - 6 = j + 2 by omega, show j + 8 - 7 = j + 1 by omega, show j + 8 - 8 = j by omega]
    rw [show (OMA.S_oeis_a165910.a (j + 8) : ℚ) = OMA.P165910.Wq (j + 9) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a (j + 7) : ℚ) = OMA.P165910.Wq (j + 8) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a (j + 6) : ℚ) = OMA.P165910.Wq (j + 7) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a (j + 5) : ℚ) = OMA.P165910.Wq (j + 6) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a (j + 4) : ℚ) = OMA.P165910.Wq (j + 5) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a (j + 3) : ℚ) = OMA.P165910.Wq (j + 4) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a (j + 2) : ℚ) = OMA.P165910.Wq (j + 3) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a (j + 1) : ℚ) = OMA.P165910.Wq (j + 2) from OMA.P165910.a_eq _, show (OMA.S_oeis_a165910.a j : ℚ) = OMA.P165910.Wq (j + 1) from OMA.P165910.a_eq _]
    linear_combination OMA.P165910.rec9 j
