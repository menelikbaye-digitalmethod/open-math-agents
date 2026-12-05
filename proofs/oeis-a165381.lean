import OMAStatements.S_oeis_a165381
import Mathlib

/-!
Transfer-certificate proof. The 75 states reachable from the starter states are closed under
`nextLayer · (colors, colors)`. Level tables give `ways k s` on them for k = 0..11, and a finite
check at k = 5 gives the vector recurrence w(k+6) + 3 w(k+2) = 3 w(k+4) + w(k) for all k >= 5,
which passes to a and gives the closed form, the recurrence and the generating function.
-/

namespace A165381P

open OMA.S_oeis_a165381 PowerSeries

def nl (s : ℕ) : List ℕ := nextLayer s (colors, colors)

def SX : List (ℕ × List ℕ) := [(7, [56, 11, 66, 71, 437, 42, 47, 38, 93, 98, 39, 94, 99]), (11, [456, 66, 71, 7, 37, 42, 47, 58, 93, 98, 59, 94, 99]), (37, [1237, 842, 847]), (38, [137, 42, 147, 493, 98, 94, 199]), (39, [237, 242, 47, 293, 98, 94, 499]), (42, [537, 147, 38, 93, 98, 139, 199]), (47, [637, 242, 238, 293, 39, 94, 99]), (56, [1256, 866, 871]), (58, [156, 66, 171, 493, 98, 94, 199]), (59, [256, 266, 71, 293, 98, 94, 499]), (66, [556, 171, 58, 93, 98, 159, 199]), (71, [656, 266, 258, 293, 59, 94, 99]), (93, [1293, 898]), (94, [293, 98, 599]), (98, [693, 94, 199]), (99, [894, 1299]), (107, [156, 111, 171, 537, 147, 139, 199]), (111, [556, 171, 107, 137, 147, 159, 199]), (137, [1337, 947]), (139, [337, 147, 599]), (147, [737, 139, 199]), (156, [1356, 971]), (159, [356, 171, 599]), (171, [756, 159, 199]), (199, [1399]), (207, [256, 211, 266, 637, 242, 238, 293]), (211, [656, 266, 207, 237, 242, 258, 293]), (237, [1437, 1042]), (238, [337, 242, 693]), (242, [737, 238, 293]), (256, [1456, 1066]), (258, [356, 266, 693]), (266, [756, 258, 293]), (293, [1493]), (337, [1537]), (356, [1556]), (437, [1237, 842, 847, 38, 93, 98, 39, 94, 99]), (456, [1256, 866, 871, 58, 93, 98, 59, 94, 99]), (493, [1293, 898, 94, 199]), (499, [293, 98, 894, 1299]), (537, [1337, 947, 139, 199]), (556, [1356, 971, 159, 199]), (599, [1399]), (637, [1437, 1042, 238, 293]), (656, [1456, 1066, 258, 293]), (693, [1493]), (737, [1537]), (756, [1556]), (811, [66, 71, 7, 37, 42, 47, 58, 93, 98, 59, 94, 99]), (838, [137, 42, 147, 98, 94, 199]), (839, [237, 242, 47, 293, 98, 94]), (842, [147, 38, 93, 98, 139, 199]), (847, [242, 238, 293, 39, 94, 99]), (866, [171, 58, 93, 98, 159, 199]), (871, [266, 258, 293, 59, 94, 99]), (894, [293, 98]), (898, [94, 199]), (939, [337, 147]), (947, [139, 199]), (971, [159, 199]), (1038, [337, 242]), (1042, [238, 293]), (1066, [258, 293]), (1237, [842, 847, 38, 93, 98, 39, 94, 99]), (1256, [866, 871, 58, 93, 98, 59, 94, 99]), (1293, [898, 94, 199]), (1299, [293, 98, 894]), (1337, [947, 139, 199]), (1356, [971, 159, 199]), (1399, []), (1437, [1042, 238, 293]), (1456, [1066, 258, 293]), (1493, []), (1537, []), (1556, [])]

def S : List ℕ := SX.map Prod.fst

theorem SX_ok : ∀ p ∈ SX, nl p.1 = p.2 := by decide +kernel

theorem closed0 : ∀ p ∈ SX, ∀ x ∈ p.2, x ∈ S := by decide +kernel

theorem mem_S {s : ℕ} (hs : s ∈ S) : (s, nl s) ∈ SX := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hs
  rw [SX_ok p hp]; exact hp

theorem closed : ∀ s ∈ S, ∀ x ∈ nl s, x ∈ S := by
  intro s hs x hx
  exact closed0 _ (mem_S hs) x hx

theorem viaSX {f g : ℕ → ℕ} (h : ∀ p ∈ SX, (p.2.map f).sum = g p.1) :
    ∀ s ∈ S, ((nl s).map f).sum = g s := fun _ hs => h _ (mem_S hs)

def lk (l : List (ℕ × ℕ)) (s : ℕ) : ℕ := (l.lookup s).getD 0

theorem ways_succ (k s : ℕ) : ways (k + 1) s = ((nl s).map (ways k)).sum := by
  rw [ways]; rfl

theorem lift {k : ℕ} {f g : ℕ → ℕ} (hf : ∀ s ∈ S, ways k s = f s)
    (hg : ∀ s ∈ S, ((nl s).map f).sum = g s) : ∀ s ∈ S, ways (k + 1) s = g s := by
  intro s hs
  rw [ways_succ, ← hg s hs]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact hf x (closed s hs x hx)

def T0 : List (ℕ × ℕ) := [(7, 25), (11, 25), (37, 8), (38, 17), (39, 2), (42, 3), (47, 2), (56, 8), (58, 17), (59, 2), (66, 3), (71, 2), (93, 3), (98, 2), (99, 1), (437, 13), (456, 13), (493, 5), (499, 1), (811, 25), (838, 12), (839, 2), (842, 3), (847, 2), (866, 3), (871, 2), (898, 2), (1237, 13), (1256, 13), (1293, 2), (1299, 1)]

def T1 : List (ℕ × ℕ) := [(7, 81), (11, 81), (37, 18), (38, 10), (39, 5), (42, 22), (47, 3), (56, 18), (58, 10), (59, 5), (66, 22), (71, 3), (93, 4), (94, 2), (99, 1), (437, 43), (456, 43), (493, 4), (499, 3), (811, 68), (838, 5), (839, 4), (842, 22), (847, 3), (866, 22), (871, 3), (894, 2), (1237, 30), (1256, 30), (1293, 2), (1299, 2)]

def T2 : List (ℕ × ℕ) := [(7, 214), (11, 214), (37, 55), (38, 28), (39, 8), (42, 14), (47, 8), (56, 55), (58, 28), (59, 8), (66, 14), (71, 8), (93, 2), (98, 2), (99, 4), (437, 77), (456, 77), (493, 4), (499, 4), (811, 171), (838, 24), (839, 5), (842, 14), (847, 8), (866, 14), (871, 8), (898, 2), (1237, 47), (1256, 47), (1293, 2), (1299, 2)]

def T3 : List (ℕ × ℕ) := [(7, 434), (11, 434), (37, 69), (38, 20), (39, 14), (42, 32), (47, 12), (56, 69), (58, 20), (59, 14), (66, 32), (71, 12), (93, 4), (94, 2), (99, 2), (437, 113), (456, 113), (493, 4), (499, 4), (811, 357), (838, 16), (839, 10), (842, 32), (847, 12), (866, 32), (871, 12), (894, 2), (1237, 66), (1256, 66), (1293, 2), (1299, 2)]

def T4 : List (ℕ × ℕ) := [(7, 746), (11, 746), (37, 110), (38, 38), (39, 18), (42, 24), (47, 18), (56, 110), (58, 38), (59, 18), (66, 24), (71, 18), (93, 2), (98, 2), (99, 4), (437, 152), (456, 152), (493, 4), (499, 4), (811, 633), (838, 34), (839, 14), (842, 24), (847, 18), (866, 24), (871, 18), (898, 2), (1237, 86), (1256, 86), (1293, 2), (1299, 2)]

def T5 : List (ℕ × ℕ) := [(7, 1156), (11, 1156), (37, 128), (38, 30), (39, 24), (42, 42), (47, 22), (56, 128), (58, 30), (59, 24), (66, 42), (71, 22), (93, 4), (94, 2), (99, 2), (437, 192), (456, 192), (493, 4), (499, 4), (811, 1004), (838, 26), (839, 20), (842, 42), (847, 22), (866, 42), (871, 22), (894, 2), (1237, 106), (1256, 106), (1293, 2), (1299, 2)]

def T6 : List (ℕ × ℕ) := [(7, 1666), (11, 1666), (37, 170), (38, 48), (39, 28), (42, 34), (47, 28), (56, 170), (58, 48), (59, 28), (66, 34), (71, 28), (93, 2), (98, 2), (99, 4), (437, 232), (456, 232), (493, 4), (499, 4), (811, 1474), (838, 44), (839, 24), (842, 34), (847, 28), (866, 34), (871, 28), (898, 2), (1237, 126), (1256, 126), (1293, 2), (1299, 2)]

def T7 : List (ℕ × ℕ) := [(7, 2276), (11, 2276), (37, 188), (38, 40), (39, 34), (42, 52), (47, 32), (56, 188), (58, 40), (59, 34), (66, 52), (71, 32), (93, 4), (94, 2), (99, 2), (437, 272), (456, 272), (493, 4), (499, 4), (811, 2044), (838, 36), (839, 30), (842, 52), (847, 32), (866, 52), (871, 32), (894, 2), (1237, 146), (1256, 146), (1293, 2), (1299, 2)]

def T8 : List (ℕ × ℕ) := [(7, 2986), (11, 2986), (37, 230), (38, 58), (39, 38), (42, 44), (47, 38), (56, 230), (58, 58), (59, 38), (66, 44), (71, 38), (93, 2), (98, 2), (99, 4), (437, 312), (456, 312), (493, 4), (499, 4), (811, 2714), (838, 54), (839, 34), (842, 44), (847, 38), (866, 44), (871, 38), (898, 2), (1237, 166), (1256, 166), (1293, 2), (1299, 2)]

def T9 : List (ℕ × ℕ) := [(7, 3796), (11, 3796), (37, 248), (38, 50), (39, 44), (42, 62), (47, 42), (56, 248), (58, 50), (59, 44), (66, 62), (71, 42), (93, 4), (94, 2), (99, 2), (437, 352), (456, 352), (493, 4), (499, 4), (811, 3484), (838, 46), (839, 40), (842, 62), (847, 42), (866, 62), (871, 42), (894, 2), (1237, 186), (1256, 186), (1293, 2), (1299, 2)]

def T10 : List (ℕ × ℕ) := [(7, 4706), (11, 4706), (37, 290), (38, 68), (39, 48), (42, 54), (47, 48), (56, 290), (58, 68), (59, 48), (66, 54), (71, 48), (93, 2), (98, 2), (99, 4), (437, 392), (456, 392), (493, 4), (499, 4), (811, 4354), (838, 64), (839, 44), (842, 54), (847, 48), (866, 54), (871, 48), (898, 2), (1237, 206), (1256, 206), (1293, 2), (1299, 2)]

def T11 : List (ℕ × ℕ) := [(7, 5716), (11, 5716), (37, 308), (38, 60), (39, 54), (42, 72), (47, 52), (56, 308), (58, 60), (59, 54), (66, 72), (71, 52), (93, 4), (94, 2), (99, 2), (437, 432), (456, 432), (493, 4), (499, 4), (811, 5324), (838, 56), (839, 50), (842, 72), (847, 52), (866, 72), (871, 52), (894, 2), (1237, 226), (1256, 226), (1293, 2), (1299, 2)]

theorem L0 : ∀ s ∈ S, ways 0 s = lk T0 s := by
  have h : ∀ s ∈ S, finish s = lk T0 s := by decide +kernel
  intro s hs; exact h s hs

theorem C1 : ∀ s ∈ S, ((nl s).map (lk T0)).sum = lk T1 s :=
  viaSX (g := lk T1) (by decide +kernel)

theorem L1 : ∀ s ∈ S, ways 1 s = lk T1 s := lift L0 C1

theorem C2 : ∀ s ∈ S, ((nl s).map (lk T1)).sum = lk T2 s :=
  viaSX (g := lk T2) (by decide +kernel)

theorem L2 : ∀ s ∈ S, ways 2 s = lk T2 s := lift L1 C2

theorem C3 : ∀ s ∈ S, ((nl s).map (lk T2)).sum = lk T3 s :=
  viaSX (g := lk T3) (by decide +kernel)

theorem L3 : ∀ s ∈ S, ways 3 s = lk T3 s := lift L2 C3

theorem C4 : ∀ s ∈ S, ((nl s).map (lk T3)).sum = lk T4 s :=
  viaSX (g := lk T4) (by decide +kernel)

theorem L4 : ∀ s ∈ S, ways 4 s = lk T4 s := lift L3 C4

theorem C5 : ∀ s ∈ S, ((nl s).map (lk T4)).sum = lk T5 s :=
  viaSX (g := lk T5) (by decide +kernel)

theorem L5 : ∀ s ∈ S, ways 5 s = lk T5 s := lift L4 C5

theorem C6 : ∀ s ∈ S, ((nl s).map (lk T5)).sum = lk T6 s :=
  viaSX (g := lk T6) (by decide +kernel)

theorem L6 : ∀ s ∈ S, ways 6 s = lk T6 s := lift L5 C6

theorem C7 : ∀ s ∈ S, ((nl s).map (lk T6)).sum = lk T7 s :=
  viaSX (g := lk T7) (by decide +kernel)

theorem L7 : ∀ s ∈ S, ways 7 s = lk T7 s := lift L6 C7

theorem C8 : ∀ s ∈ S, ((nl s).map (lk T7)).sum = lk T8 s :=
  viaSX (g := lk T8) (by decide +kernel)

theorem L8 : ∀ s ∈ S, ways 8 s = lk T8 s := lift L7 C8

theorem C9 : ∀ s ∈ S, ((nl s).map (lk T8)).sum = lk T9 s :=
  viaSX (g := lk T9) (by decide +kernel)

theorem L9 : ∀ s ∈ S, ways 9 s = lk T9 s := lift L8 C9

theorem C10 : ∀ s ∈ S, ((nl s).map (lk T9)).sum = lk T10 s :=
  viaSX (g := lk T10) (by decide +kernel)

theorem L10 : ∀ s ∈ S, ways 10 s = lk T10 s := lift L9 C10

theorem C11 : ∀ s ∈ S, ((nl s).map (lk T10)).sum = lk T11 s :=
  viaSX (g := lk T11) (by decide +kernel)

theorem L11 : ∀ s ∈ S, ways 11 s = lk T11 s := lift L10 C11

theorem rec5 : ∀ s ∈ S, lk T11 s + 3 * lk T7 s = 3 * lk T9 s + lk T5 s := by
  decide +kernel

theorem vrec : ∀ m : ℕ, ∀ s ∈ S,
    ways (m + 11) s + 3 * ways (m + 7) s = 3 * ways (m + 9) s + ways (m + 5) s := by
  intro m
  induction m with
  | zero =>
    intro s hs
    rw [L11 s hs, L7 s hs, L9 s hs, L5 s hs]
    exact rec5 s hs
  | succ m ih =>
    intro s hs
    rw [show m + 1 + 11 = (m + 11) + 1 by ring, show m + 1 + 7 = (m + 7) + 1 by ring,
      show m + 1 + 9 = (m + 9) + 1 by ring, show m + 1 + 5 = (m + 5) + 1 by ring,
      ways_succ, ways_succ, ways_succ, ways_succ, ← List.sum_map_mul_left,
      ← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro x hx
    exact ih x (closed s hs x hx)

def b (j : ℕ) : ℕ := (starterStates.map (ways j)).sum

theorem startS : ∀ s ∈ starterStates, s ∈ S := by decide +kernel

theorem brec (m : ℕ) : b (m + 11) + 3 * b (m + 7) = 3 * b (m + 9) + b (m + 5) := by
  unfold b
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  exact vrec m x (startS x hx)

theorem b_tab {j : ℕ} {T : List (ℕ × ℕ)} (h : ∀ s ∈ S, ways j s = lk T s) :
    b j = (starterStates.map (lk T)).sum := by
  unfold b
  refine congrArg List.sum (List.map_congr_left ?_)
  intro x hx
  exact h x (startS x hx)

theorem a_b (k : ℕ) : a (k + 3) = b (2 * k) := rfl

theorem a0 : a 0 = 0 := rfl
theorem a1 : a 1 = 0 := rfl
theorem a2 : a 2 = 37 := by decide +kernel
theorem a3 : a 3 = 285 := by rw [a_b 0, b_tab L0]; decide +kernel
theorem a4 : a 4 = 1012 := by rw [a_b 1, b_tab L2]; decide +kernel
theorem a5 : a 5 = 2467 := by rw [a_b 2, b_tab L4]; decide +kernel
theorem a6 : a 6 = 4708 := by rw [a_b 3, b_tab L6]; decide +kernel
theorem a7 : a 7 = 7748 := by rw [a_b 4, b_tab L8]; decide +kernel
theorem a8 : a 8 = 11588 := by rw [a_b 5, b_tab L10]; decide +kernel

theorem arec (m : ℕ) : a (m + 9) + 3 * a (m + 7) = 3 * a (m + 8) + a (m + 6) := by
  rw [show m + 9 = (m + 6) + 3 by ring, show m + 7 = (m + 4) + 3 by ring,
    show m + 8 = (m + 5) + 3 by ring, show m + 6 = (m + 3) + 3 by ring, a_b, a_b, a_b, a_b]
  have := brec (2 * m + 1)
  rw [show 2 * m + 1 + 11 = 2 * (m + 6) by ring, show 2 * m + 1 + 7 = 2 * (m + 4) by ring,
    show 2 * m + 1 + 9 = 2 * (m + 5) by ring, show 2 * m + 1 + 5 = 2 * (m + 3) by ring] at this
  exact this

theorem arecQ (m : ℕ) : (a (m + 9) : ℚ) = 3 * a (m + 8) - 3 * a (m + 7) + a (m + 6) := by
  have h := arec m
  have h' : ((a (m + 9) + 3 * a (m + 7) : ℕ) : ℚ) = ((3 * a (m + 8) + a (m + 6) : ℕ) : ℚ) := by
    rw [h]
  push_cast at h'
  linarith

theorem closed_form : ∀ n : ℕ, 5 < n → (a n : ℚ) = 4 * (817 - 540 * (n : ℚ) + 100 * (n : ℚ) ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases (show n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n by omega) with rfl | rfl | rfl | h9
    · rw [a6]; norm_num
    · rw [a7]; norm_num
    · rw [a8]; norm_num
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      rw [arecQ, ih (m + 8) (by omega) (by omega), ih (m + 7) (by omega) (by omega),
        ih (m + 6) (by omega) (by omega)]
      push_cast
      ring

theorem part3 : ∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
  rw [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega,
    show m + 9 - 3 = m + 6 by omega]
  exact arecQ m

theorem part1 : (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^3 =
       X^2 * (37 + 174*X + 268*X^2 + 249*X^3 + 58*X^4 + 13*X^5 + X^6)) := by
  intro X
  have hv0 : (a 0 : ℚ) = 0 := by rw [a0]; norm_num
  have hv1 : (a 1 : ℚ) = 0 := by rw [a1]; norm_num
  have hv2 : (a 2 : ℚ) = 37 := by rw [a2]; norm_num
  have hv3 : (a 3 : ℚ) = 285 := by rw [a3]; norm_num
  have hv4 : (a 4 : ℚ) = 1012 := by rw [a4]; norm_num
  have hv5 : (a 5 : ℚ) = 2467 := by rw [a5]; norm_num
  have hv6 : (a 6 : ℚ) = 4708 := by rw [a6]; norm_num
  have hv7 : (a 7 : ℚ) = 7748 := by rw [a7]; norm_num
  have hv8 : (a 8 : ℚ) = 11588 := by rw [a8]; norm_num
  have hrec := arecQ
  generalize a = A at hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hrec ⊢
  simp only [X]
  set Fs := PowerSeries.mk (fun n => (A n : ℚ)) with hFs
  rw [show Fs * (1 - PowerSeries.X) ^ 3 = Fs - 3 * (Fs * PowerSeries.X ^ 1) +
    3 * (Fs * PowerSeries.X ^ 2) - Fs * PowerSeries.X ^ 3 by ring]
  rw [show (PowerSeries.X ^ 2 * (37 + 174 * PowerSeries.X + 268 * PowerSeries.X ^ 2 +
      249 * PowerSeries.X ^ 3 + 58 * PowerSeries.X ^ 4 + 13 * PowerSeries.X ^ 5 +
      PowerSeries.X ^ 6) : PowerSeries ℚ) =
    37 * PowerSeries.X ^ 2 + 174 * PowerSeries.X ^ 3 + 268 * PowerSeries.X ^ 4 +
      249 * PowerSeries.X ^ 5 + 58 * PowerSeries.X ^ 6 + 13 * PowerSeries.X ^ 7 +
      PowerSeries.X ^ 8 by ring]
  rw [show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm,
    show (37 : PowerSeries ℚ) = C (37 : ℚ) from (map_ofNat C 37).symm,
    show (174 : PowerSeries ℚ) = C (174 : ℚ) from (map_ofNat C 174).symm,
    show (268 : PowerSeries ℚ) = C (268 : ℚ) from (map_ofNat C 268).symm,
    show (249 : PowerSeries ℚ) = C (249 : ℚ) from (map_ofNat C 249).symm,
    show (58 : PowerSeries ℚ) = C (58 : ℚ) from (map_ofNat C 58).symm,
    show (13 : PowerSeries ℚ) = C (13 : ℚ) from (map_ofNat C 13).symm]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow]
  simp only [coeff_mul_X_pow', hFs, coeff_mk]
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n
    by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hbig
  · norm_num [hv0]
  · norm_num [hv0, hv1]
  · norm_num [hv0, hv1, hv2]
  · norm_num [hv0, hv1, hv2, hv3]
  · norm_num [hv1, hv2, hv3, hv4]
  · norm_num [hv2, hv3, hv4, hv5]
  · norm_num [hv3, hv4, hv5, hv6]
  · norm_num [hv4, hv5, hv6, hv7]
  · norm_num [hv5, hv6, hv7, hv8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    simp only [show 1 ≤ m + 9 by omega, show m + 9 - 1 = m + 8 by omega,
      show 2 ≤ m + 9 by omega, show m + 9 - 2 = m + 7 by omega,
      show 3 ≤ m + 9 by omega, show m + 9 - 3 = m + 6 by omega,
      show m + 9 ≠ 2 by omega, show m + 9 ≠ 3 by omega, show m + 9 ≠ 4 by omega,
      show m + 9 ≠ 5 by omega, show m + 9 ≠ 6 by omega, show m + 9 ≠ 7 by omega,
      show m + 9 ≠ 8 by omega, if_true, if_false]
    rw [hrec m]; ring

theorem main_proof : type_of% @OMA.S_oeis_a165381.main := ⟨part1, closed_form, part3⟩

end A165381P

theorem OMA.solution : type_of% @OMA.S_oeis_a165381.main := A165381P.main_proof
