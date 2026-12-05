import OMAStatements.S_oeis_a165373
import Mathlib

/-!
Proof for OEIS A165373.

The states reachable from `starterStates` under `nextLayer _ (colors, colors)` form the explicit
list `Rl` (75 states), closed under the step; the kernel checks this. The table `tbl` lists
`ways j s` for `j ≤ 10` and `s ∈ Rl`; the kernel checks `tbl 0 = finish` and the one-step
recursion, so `ways j s` agrees with the table. The kernel also checks that the vector
polynomial `(x^2 - 1)^5 x^0` in the step operator kills the initial vectors, i.e.
`Σ_i α_i ways i s = 0` on `Rl`; by linearity of `ways (k + 1) s = Σ_t ways k t` this holds with
`k + i` for every `k`. Taking `k = 2m` and summing over the starters, the `5`-th differences
of `a (m + 3)` vanish for `m ≥ 0`, so `a` is a polynomial from `n = 3` on, fixed by its
values. The recurrence and the generating function follow.
-/

namespace OMA.S_oeis_a165373

open PowerSeries Finset

def Rl : List ℕ := [7, 11, 37, 38, 39, 42, 47, 56, 58, 59, 66, 71, 93, 94, 98, 99, 107, 111, 137, 139, 147, 156, 159, 171, 199, 207, 211, 237, 238, 242, 256, 258, 266, 293, 337, 356, 437, 456, 493, 499, 537, 556, 599, 637, 656, 693, 737, 756, 811, 838, 839, 842, 847, 866, 871, 894, 898, 939, 947, 971, 1038, 1042, 1066, 1237, 1256, 1293, 1299, 1337, 1356, 1399, 1437, 1456, 1493, 1537, 1556]

def tbl : List (List (ℕ × ℕ)) := [[(7, 25), (11, 25), (37, 10), (38, 17), (39, 2), (42, 3), (47, 2), (56, 10), (58, 17), (59, 2), (66, 3), (71, 2), (93, 5), (94, 0), (98, 2), (99, 2), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 15), (456, 15), (493, 7), (499, 2), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 25), (838, 17), (839, 2), (842, 3), (847, 2), (866, 3), (871, 2), (894, 0), (898, 2), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 15), (1256, 15), (1293, 7), (1299, 2), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 88), (11, 88), (37, 20), (38, 12), (39, 6), (42, 24), (47, 4), (56, 20), (58, 12), (59, 6), (66, 24), (71, 4), (93, 9), (94, 2), (98, 0), (99, 2), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 48), (456, 48), (493, 9), (499, 4), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 88), (838, 12), (839, 6), (842, 24), (847, 4), (866, 24), (871, 4), (894, 2), (898, 0), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 48), (1256, 48), (1293, 9), (1299, 4), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 243), (11, 243), (37, 76), (38, 35), (39, 10), (42, 21), (47, 10), (56, 76), (58, 35), (59, 10), (66, 21), (71, 10), (93, 9), (94, 0), (98, 2), (99, 6), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 107), (456, 107), (493, 11), (499, 6), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 243), (838, 35), (839, 10), (842, 21), (847, 10), (866, 21), (871, 10), (894, 0), (898, 2), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 107), (1256, 107), (1293, 11), (1299, 6), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 550), (11, 550), (37, 138), (38, 34), (39, 18), (42, 46), (47, 16), (56, 138), (58, 34), (59, 18), (66, 46), (71, 16), (93, 13), (94, 2), (98, 0), (99, 6), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 200), (456, 200), (493, 13), (499, 8), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 550), (838, 34), (839, 18), (842, 46), (847, 16), (866, 46), (871, 16), (894, 2), (898, 0), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 200), (1256, 200), (1293, 13), (1299, 8), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 1085), (11, 1085), (37, 262), (38, 61), (39, 26), (42, 47), (47, 26), (56, 262), (58, 61), (59, 26), (66, 47), (71, 26), (93, 13), (94, 0), (98, 2), (99, 10), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 335), (456, 335), (493, 15), (499, 10), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 1085), (838, 61), (839, 26), (842, 47), (847, 26), (866, 47), (871, 26), (894, 0), (898, 2), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 335), (1256, 335), (1293, 15), (1299, 10), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 1940), (11, 1940), (37, 408), (38, 64), (39, 38), (42, 76), (47, 36), (56, 408), (58, 64), (59, 38), (66, 76), (71, 36), (93, 17), (94, 2), (98, 0), (99, 10), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 520), (456, 520), (493, 17), (499, 12), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 1940), (838, 64), (839, 38), (842, 76), (847, 36), (866, 76), (871, 36), (894, 2), (898, 0), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 520), (1256, 520), (1293, 17), (1299, 12), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 3223), (11, 3223), (37, 632), (38, 95), (39, 50), (42, 81), (47, 50), (56, 632), (58, 95), (59, 50), (66, 81), (71, 50), (93, 17), (94, 0), (98, 2), (99, 14), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 763), (456, 763), (493, 19), (499, 14), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 3223), (838, 95), (839, 50), (842, 81), (847, 50), (866, 81), (871, 50), (894, 0), (898, 2), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 763), (1256, 763), (1293, 19), (1299, 14), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 5058), (11, 5058), (37, 894), (38, 102), (39, 66), (42, 114), (47, 64), (56, 894), (58, 102), (59, 66), (66, 114), (71, 64), (93, 21), (94, 2), (98, 0), (99, 14), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 1072), (456, 1072), (493, 21), (499, 16), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 5058), (838, 102), (839, 66), (842, 114), (847, 64), (866, 114), (871, 64), (894, 2), (898, 0), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 1072), (1256, 1072), (1293, 21), (1299, 16), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 7585), (11, 7585), (37, 1250), (38, 137), (39, 82), (42, 123), (47, 82), (56, 1250), (58, 137), (59, 82), (66, 123), (71, 82), (93, 21), (94, 0), (98, 2), (99, 18), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 1455), (456, 1455), (493, 23), (499, 18), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 7585), (838, 137), (839, 82), (842, 123), (847, 82), (866, 123), (871, 82), (894, 0), (898, 2), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 1455), (1256, 1455), (1293, 23), (1299, 18), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 10960), (11, 10960), (37, 1660), (38, 148), (39, 102), (42, 160), (47, 100), (56, 1660), (58, 148), (59, 102), (66, 160), (71, 100), (93, 25), (94, 2), (98, 0), (99, 18), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 1920), (456, 1920), (493, 25), (499, 20), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 10960), (838, 148), (839, 102), (842, 160), (847, 100), (866, 160), (871, 100), (894, 2), (898, 0), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 1920), (1256, 1920), (1293, 25), (1299, 20), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)],
  [(7, 15355), (11, 15355), (37, 2180), (38, 187), (39, 122), (42, 173), (47, 122), (56, 2180), (58, 187), (59, 122), (66, 173), (71, 122), (93, 25), (94, 0), (98, 2), (99, 22), (107, 0), (111, 0), (137, 0), (139, 0), (147, 0), (156, 0), (159, 0), (171, 0), (199, 0), (207, 0), (211, 0), (237, 0), (238, 0), (242, 0), (256, 0), (258, 0), (266, 0), (293, 0), (337, 0), (356, 0), (437, 2475), (456, 2475), (493, 27), (499, 22), (537, 0), (556, 0), (599, 0), (637, 0), (656, 0), (693, 0), (737, 0), (756, 0), (811, 15355), (838, 187), (839, 122), (842, 173), (847, 122), (866, 173), (871, 122), (894, 0), (898, 2), (939, 0), (947, 0), (971, 0), (1038, 0), (1042, 0), (1066, 0), (1237, 2475), (1256, 2475), (1293, 27), (1299, 22), (1337, 0), (1356, 0), (1399, 0), (1437, 0), (1456, 0), (1493, 0), (1537, 0), (1556, 0)]]

def lk (j s : ℕ) : ℕ := (((tbl.getD j []).lookup s).getD 0)

def alpha : List ℤ := [-1, 0, 5, 0, -10, 0, 10, 0, -5, 0, 1]

theorem closR : Rl.all (fun s => (nextLayer s (colors, colors)).all (fun t => Rl.contains t)) = true := by
  decide +kernel

theorem startR : starterStates.all (fun s => Rl.contains s) = true := by
  decide +kernel

theorem tbl0 : Rl.all (fun s => lk 0 s == finish s) = true := by
  decide +kernel

theorem tblS : (List.range 10).all (fun j => Rl.all (fun s =>
    lk (j + 1) s == ((nextLayer s (colors, colors)).map (lk j)).sum)) = true := by
  decide +kernel

theorem annT : Rl.all (fun s =>
    ((List.range 11).map (fun i => alpha.getD i 0 * (lk i s : ℤ))).sum == 0) = true := by
  decide +kernel

theorem memR {s : ℕ} (hs : s ∈ Rl) {t : ℕ} (ht : t ∈ nextLayer s (colors, colors)) : t ∈ Rl := by
  have h := List.all_eq_true.1 closR s hs
  have h2 := List.all_eq_true.1 h t ht
  simpa using h2

theorem ways_lk : ∀ j, j ≤ 10 → ∀ s ∈ Rl, ways j s = lk j s := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    have h := List.all_eq_true.1 tbl0 s hs
    simp only [beq_iff_eq] at h
    rw [ways, h]
  | succ j ih =>
    intro hj s hs
    have h := List.all_eq_true.1 (List.all_eq_true.1 tblS j (List.mem_range.2 (by omega))) s hs
    simp only [beq_iff_eq] at h
    rw [ways, h]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact ih (by omega) t (memR hs ht)

theorem sum_swap (l : List ℕ) (f : ℕ → ℕ → ℤ) (d : ℕ) :
    (∑ i ∈ range d, (l.map (f i)).sum) = (l.map (fun t => ∑ i ∈ range d, f i t)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [Finset.sum_add_distrib, ih]

theorem fsum_list (n : ℕ) (f : ℕ → ℤ) : (∑ i ∈ range n, f i) = ((List.range n).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

theorem annih : ∀ k, ∀ s ∈ Rl,
    (∑ i ∈ range 11, alpha.getD i 0 * (ways (k + i) s : ℤ)) = 0 := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have h := List.all_eq_true.1 annT s hs
    simp only [beq_iff_eq] at h
    rw [fsum_list]
    simp only [zero_add]
    refine Eq.trans ?_ h
    congr 1
    apply List.map_congr_left
    intro i hi
    rw [ways_lk i (by have := List.mem_range.1 hi; omega) s hs]
  | succ k ih =>
    intro s hs
    have e : ∀ i, alpha.getD i 0 * (ways (k + 1 + i) s : ℤ) =
        ((nextLayer s (colors, colors)).map (fun t => alpha.getD i 0 * (ways (k + i) t : ℤ))).sum := by
      intro i
      rw [show k + 1 + i = (k + i) + 1 by omega, ways, Nat.cast_list_sum, List.map_map,
        List.sum_map_mul_left]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => e i), sum_swap]
    rw [List.map_congr_left (fun t ht => ih t (memR hs ht))]
    simp


def wsum (k : ℕ) : ℕ := (starterStates.map (ways k)).sum

theorem a_w (j : ℕ) : a (j + 3) = wsum (2 * j) := rfl

theorem wsum_lk (k : ℕ) (hk : k ≤ 10) : wsum k = (starterStates.map (lk k)).sum := by
  rw [wsum]; congr 1; apply List.map_congr_left; intro s hs
  exact ways_lk k hk s (by simpa using List.all_eq_true.1 startR s hs)

theorem wrec (k : ℕ) : (∑ i ∈ range 11, alpha.getD i 0 * (wsum (k + i) : ℤ)) = 0 := by
  have e : ∀ i, alpha.getD i 0 * (wsum (k + i) : ℤ) =
      (starterStates.map (fun t => alpha.getD i 0 * (ways (k + i) t : ℤ))).sum := by
    intro i; rw [wsum, Nat.cast_list_sum, List.map_map, List.sum_map_mul_left]; rfl
  rw [Finset.sum_congr rfl (fun i _ => e i), sum_swap]
  rw [List.map_congr_left (fun t ht => annih k t (by simpa using List.all_eq_true.1 startR t ht))]
  simp

theorem arec (mm : ℕ) : (-1:ℤ) * (a (mm + 3) : ℤ) + (5:ℤ) * (a (mm + 4) : ℤ) + (-10:ℤ) * (a (mm + 5) : ℤ) + (10:ℤ) * (a (mm + 6) : ℤ) + (-5:ℤ) * (a (mm + 7) : ℤ) + (1:ℤ) * (a (mm + 8) : ℤ) = 0 := by
  have h := wrec (2 * mm)
  simp only [sum_range_succ, sum_range_zero, alpha, List.getD_cons_succ, List.getD_cons_zero, zero_mul, zero_add, add_zero] at h
  rw [show mm + 3 = (mm + 0) + 3 by omega, show mm + 4 = (mm + 1) + 3 by omega, show mm + 5 = (mm + 2) + 3 by omega, show mm + 6 = (mm + 3) + 3 by omega, show mm + 7 = (mm + 4) + 3 by omega, show mm + 8 = (mm + 5) + 3 by omega]
  simp only [a_w (mm + 0), show 2 * (mm + 0) = 2 * mm + 0 by ring, a_w (mm + 1), show 2 * (mm + 1) = 2 * mm + 2 by ring, a_w (mm + 2), show 2 * (mm + 2) = 2 * mm + 4 by ring, a_w (mm + 3), show 2 * (mm + 3) = 2 * mm + 6 by ring, a_w (mm + 4), show 2 * (mm + 4) = 2 * mm + 8 by ring, a_w (mm + 5), show 2 * (mm + 5) = 2 * mm + 10 by ring]
  linear_combination h

theorem values : a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 37 ∧ a 3 = 305 ∧ a 4 = 1409 ∧ a 5 = 4569 ∧ a 6 = 11449 ∧ a 7 = 24225 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel
  · rw [a_w, wsum_lk _ (by norm_num)]; decide +kernel

theorem closed (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = (369:ℚ) + (-1060/3:ℚ)*(n:ℚ)^1 + (716/3:ℚ)*(n:ℚ)^2 + (-320/3:ℚ)*(n:ℚ)^3 + (64/3:ℚ)*(n:ℚ)^4 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := values
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 8 with h4 | h4
    · interval_cases n
      · rw [v3]; norm_num
      · rw [v4]; norm_num
      · rw [v5]; norm_num
      · rw [v6]; norm_num
      · rw [v7]; norm_num
    · obtain ⟨mm, rfl⟩ : ∃ mm, n = mm + 8 := ⟨n - 8, by omega⟩
      have h := arec mm
      have h' : (a (mm + 8) : ℚ) = (1:ℚ) * (a (mm + 3) : ℚ) + (-5:ℚ) * (a (mm + 4) : ℚ) + (10:ℚ) * (a (mm + 5) : ℚ) + (-10:ℚ) * (a (mm + 6) : ℚ) + (5:ℚ) * (a (mm + 7) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) h; push_cast at this; linear_combination this
      rw [h', ih (mm + 3) (by omega) (by omega), ih (mm + 4) (by omega) (by omega), ih (mm + 5) (by omega) (by omega), ih (mm + 6) (by omega) (by omega), ih (mm + 7) (by omega) (by omega)]
      push_cast; ring

theorem den_rec (mm : ℕ) : (1:ℚ) * a (mm + 8) + (-5:ℚ) * a (mm + 7) + (10:ℚ) * a (mm + 6) + (-10:ℚ) * a (mm + 5) + (5:ℚ) * a (mm + 4) + (-1:ℚ) * a (mm + 3) = 0 := by
  rw [closed (mm + 8) (by omega), closed (mm + 7) (by omega), closed (mm + 6) (by omega), closed (mm + 5) (by omega), closed (mm + 4) (by omega), closed (mm + 3) (by omega)]
  push_cast; ring

theorem gf : PowerSeries.mk (fun n => (a n : ℚ)) * (1 - PowerSeries.X) ^ 5 = PowerSeries.X^2 * (37 + 120*PowerSeries.X + 254*PowerSeries.X^2 + 204*PowerSeries.X^3 - 171*PowerSeries.X^4 + 68*PowerSeries.X^5) := by
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => (a n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 5 = C (1 : ℚ) * (A * X ^ 0) + C (-5 : ℚ) * (A * X ^ 1) + C (10 : ℚ) * (A * X ^ 2) + C (-10 : ℚ) * (A * X ^ 3) + C (5 : ℚ) * (A * X ^ 4) + C (-1 : ℚ) * (A * X ^ 5) := by
    simp only [map_intCast, map_natCast, map_ofNat, map_neg, map_one, map_zero]; ring
  have e2 : (X^2 * (37 + 120*X + 254*X^2 + 204*X^3 - 171*X^4 + 68*X^5) : ℚ⟦X⟧) = X ^ 0 * C (0 : ℚ) + X ^ 1 * C (0 : ℚ) + X ^ 2 * C (37 : ℚ) + X ^ 3 * C (120 : ℚ) + X ^ 4 * C (254 : ℚ) + X ^ 5 * C (204 : ℚ) + X ^ 6 * C (-171 : ℚ) + X ^ 7 * C (68 : ℚ) := by
    simp only [map_intCast, map_natCast, map_ofNat, map_neg, map_one, map_zero]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = (a k : ℚ) := fun k => by rw [hA, coeff_mk]
  simp only [map_add, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  have v := values
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp_all <;> norm_num
  · obtain ⟨mm, rfl⟩ : ∃ mm, n = mm + 8 := ⟨n - 8, by omega⟩
    have h := den_rec mm
    simp only [show mm + 8 - 0 = mm + 8 by omega, show 0 ≤ mm + 8 by omega, show mm + 8 - 1 = mm + 7 by omega, show 1 ≤ mm + 8 by omega, show mm + 8 - 2 = mm + 6 by omega, show 2 ≤ mm + 8 by omega, show mm + 8 - 3 = mm + 5 by omega, show 3 ≤ mm + 8 by omega, show mm + 8 - 4 = mm + 4 by omega, show 4 ≤ mm + 8 by omega, show mm + 8 - 5 = mm + 3 by omega, show 5 ≤ mm + 8 by omega, show ¬ mm + 8 = 0 by omega, show ¬ mm + 8 = 1 by omega, show ¬ mm + 8 = 2 by omega, show ¬ mm + 8 = 3 by omega, show ¬ mm + 8 = 4 by omega, show ¬ mm + 8 = 5 by omega, show ¬ mm + 8 = 6 by omega, show ¬ mm + 8 = 7 by omega, if_true, if_false]
    linear_combination h

theorem main_proof : type_of% @main := by
  refine ⟨gf, fun n hn => ?_, fun n hn => ?_⟩
  · rw [closed n (by omega)]; ring
  · obtain ⟨mm, rfl⟩ : ∃ mm, n = mm + 8 := ⟨n - 8, by omega⟩
    simp only [show mm + 8 - 1 = mm + 7 by omega, show mm + 8 - 2 = mm + 6 by omega, show mm + 8 - 3 = mm + 5 by omega, show mm + 8 - 4 = mm + 4 by omega, show mm + 8 - 5 = mm + 3 by omega]
    linear_combination den_rec mm

end OMA.S_oeis_a165373

theorem OMA.solution : type_of% @OMA.S_oeis_a165373.main :=
  OMA.S_oeis_a165373.main_proof