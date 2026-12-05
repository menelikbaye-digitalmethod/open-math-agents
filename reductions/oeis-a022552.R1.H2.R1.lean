import OMAReductions.R_oeis_a022552_R1
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.IntervalCases

namespace OMA.R_oeis_a022552_R1_H2_R1

private def Covered (n : ℕ) : Prop :=
  ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 3 ∨ n = x ^ 2 + y ^ 2 + z ^ 3 + 2

private theorem certify (start : ℕ) (table : Array (ℕ × ℕ × ℕ × ℕ))
    (valid : ∀ i : Fin 32, let (x, y, z, e) := table[i.val]!
      (e = 0 ∨ e = 2) ∧ start + i.val = x ^ 2 + y ^ 2 + z ^ 3 + e)
    (i : Fin 32) : Covered (start + i.val) := by
  have hi := valid i
  generalize table[i.val]! = entry at hi
  rcases entry with ⟨x, y, z, e⟩
  dsimp at hi
  rcases hi with ⟨rfl | rfl, h⟩
  · exact ⟨x, y, z, Or.inl (by simpa using h)⟩
  · exact ⟨x, y, z, Or.inr h⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block0 (i : Fin 32) : Covered (501 + i.val) :=
  certify 501 #[(4, 22, 1, 0), (4, 22, 0, 2), (4, 22, 1, 2), (6, 21, 3, 0), (8, 21, 0, 0), (8, 21, 1, 0), (8, 21, 0, 2), (8, 21, 1, 2),
    (5, 22, 0, 0), (5, 22, 1, 0), (5, 22, 0, 2), (16, 16, 0, 0), (16, 16, 1, 0), (15, 17, 0, 0), (15, 17, 1, 0), (15, 17, 0, 2),
    (15, 17, 1, 2), (14, 16, 4, 2), (5, 22, 2, 2), (6, 22, 0, 0), (11, 20, 0, 0), (9, 21, 0, 0), (11, 20, 0, 2), (9, 21, 0, 2),
    (9, 21, 1, 2), (1, 20, 5, 0), (4, 22, 3, 0), (6, 22, 2, 0), (0, 23, 0, 0), (1, 23, 0, 0), (0, 23, 0, 2), (1, 23, 0, 2)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block1 (i : Fin 32) : Covered (533 + i.val) :=
  certify 533 #[(2, 23, 0, 0), (2, 23, 1, 0), (2, 23, 0, 2), (2, 23, 1, 2), (0, 23, 2, 0), (3, 23, 0, 0), (3, 23, 1, 0), (3, 23, 0, 2),
    (10, 21, 0, 0), (10, 21, 1, 0), (10, 21, 0, 2), (12, 20, 0, 0), (4, 23, 0, 0), (12, 20, 0, 2), (4, 23, 0, 2), (8, 22, 0, 0),
    (15, 18, 0, 0), (8, 22, 0, 2), (15, 18, 0, 2), (15, 18, 1, 2), (4, 23, 2, 0), (5, 23, 0, 0), (5, 23, 1, 0), (5, 23, 0, 2),
    (14, 19, 0, 0), (14, 19, 1, 0), (14, 19, 0, 2), (14, 19, 1, 2), (6, 20, 5, 0), (11, 21, 0, 0), (11, 21, 1, 0), (11, 21, 0, 2)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block2 (i : Fin 32) : Covered (565 + i.val) :=
  certify 565 #[(6, 23, 0, 0), (6, 23, 1, 0), (6, 23, 0, 2), (6, 23, 1, 2), (13, 20, 0, 0), (13, 20, 1, 0), (13, 20, 0, 2), (13, 20, 1, 2),
    (6, 23, 2, 0), (4, 23, 3, 2), (6, 23, 2, 2), (0, 24, 0, 0), (1, 24, 0, 0), (7, 23, 0, 0), (1, 24, 0, 2), (2, 24, 0, 0),
    (2, 24, 1, 0), (2, 24, 0, 2), (2, 24, 1, 2), (10, 22, 0, 0), (3, 24, 0, 0), (15, 19, 0, 0), (3, 24, 0, 2), (15, 19, 0, 2),
    (15, 19, 1, 2), (2, 24, 2, 2), (11, 21, 3, 2), (4, 24, 0, 0), (8, 23, 0, 0), (4, 24, 0, 2), (8, 23, 0, 2), (14, 20, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block3 (i : Fin 32) : Covered (597 + i.val) :=
  certify 597 #[(14, 20, 1, 0), (14, 20, 0, 2), (14, 20, 1, 2), (4, 24, 2, 0), (5, 24, 0, 0), (5, 24, 1, 0), (5, 24, 0, 2), (5, 24, 1, 2),
    (11, 22, 0, 0), (11, 22, 1, 0), (11, 22, 0, 2), (11, 22, 1, 2), (5, 24, 2, 0), (9, 23, 0, 0), (9, 23, 1, 0), (6, 24, 0, 0),
    (17, 18, 0, 0), (6, 24, 0, 2), (17, 18, 0, 2), (17, 18, 1, 2), (16, 19, 0, 0), (16, 19, 1, 0), (16, 19, 0, 2), (16, 19, 1, 2),
    (17, 18, 2, 0), (6, 24, 2, 2), (17, 18, 2, 2), (5, 16, 7, 0), (0, 25, 0, 0), (1, 25, 0, 0), (0, 25, 0, 2), (12, 22, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block4 (i : Fin 32) : Covered (629 + i.val) :=
  certify 629 #[(2, 25, 0, 0), (12, 22, 0, 2), (2, 25, 0, 2), (2, 25, 1, 2), (0, 25, 2, 0), (3, 25, 0, 0), (3, 25, 1, 0), (3, 25, 0, 2),
    (14, 21, 0, 0), (14, 21, 1, 0), (14, 21, 0, 2), (8, 24, 0, 0), (4, 25, 0, 0), (8, 24, 0, 2), (4, 25, 0, 2), (4, 25, 1, 2),
    (14, 21, 2, 0), (16, 19, 3, 2), (14, 21, 2, 2), (18, 18, 0, 0), (18, 18, 1, 0), (5, 25, 0, 0), (5, 25, 1, 0), (5, 25, 0, 2),
    (13, 22, 0, 0), (13, 22, 1, 0), (13, 22, 0, 2), (16, 20, 0, 0), (9, 24, 0, 0), (16, 20, 0, 2), (9, 24, 0, 2), (9, 24, 1, 2)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block5 (i : Fin 32) : Covered (661 + i.val) :=
  certify 661 #[(6, 25, 0, 0), (6, 25, 1, 0), (6, 25, 0, 2), (6, 25, 1, 2), (9, 24, 2, 0), (15, 21, 0, 0), (15, 21, 1, 0), (15, 21, 0, 2),
    (15, 21, 1, 2), (4, 25, 3, 2), (6, 25, 2, 2), (4, 23, 5, 2), (12, 23, 0, 0), (7, 25, 0, 0), (12, 23, 0, 2), (0, 26, 0, 0),
    (1, 26, 0, 0), (0, 26, 0, 2), (1, 26, 0, 2), (2, 26, 0, 0), (2, 26, 1, 0), (2, 26, 0, 2), (2, 26, 1, 2), (0, 26, 2, 0),
    (3, 26, 0, 0), (3, 26, 1, 0), (3, 26, 0, 2), (3, 26, 1, 2), (8, 25, 0, 0), (8, 25, 1, 0), (8, 25, 0, 2), (4, 26, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block6 (i : Fin 32) : Covered (693 + i.val) :=
  certify 693 #[(4, 26, 1, 0), (4, 26, 0, 2), (4, 26, 1, 2), (13, 20, 5, 2), (11, 24, 0, 0), (13, 23, 0, 0), (11, 24, 0, 2), (13, 23, 0, 2),
    (5, 26, 0, 0), (5, 26, 1, 0), (5, 26, 0, 2), (5, 26, 1, 2), (11, 24, 2, 0), (9, 25, 0, 0), (9, 25, 1, 0), (9, 25, 0, 2),
    (15, 22, 0, 0), (15, 22, 1, 0), (15, 22, 0, 2), (6, 26, 0, 0), (6, 26, 1, 0), (6, 26, 0, 2), (6, 26, 1, 2), (9, 25, 2, 2),
    (15, 22, 2, 0), (8, 25, 3, 2), (15, 22, 2, 2), (12, 24, 0, 0), (12, 24, 1, 0), (19, 19, 0, 0), (19, 19, 1, 0), (18, 20, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block7 (i : Fin 32) : Covered (725 + i.val) :=
  certify 725 #[(7, 26, 0, 0), (18, 20, 0, 2), (7, 26, 0, 2), (7, 26, 1, 2), (0, 27, 0, 0), (1, 27, 0, 0), (0, 27, 0, 2), (1, 27, 0, 2),
    (2, 27, 0, 0), (2, 27, 1, 0), (2, 27, 0, 2), (2, 27, 1, 2), (0, 27, 2, 0), (3, 27, 0, 0), (3, 27, 1, 0), (8, 26, 0, 0),
    (8, 26, 1, 0), (8, 26, 0, 2), (8, 26, 1, 2), (2, 26, 4, 0), (4, 27, 0, 0), (11, 25, 0, 0), (4, 27, 0, 2), (11, 25, 0, 2),
    (11, 25, 1, 2), (8, 26, 2, 2), (18, 20, 3, 0), (7, 26, 3, 0), (4, 27, 2, 0), (5, 27, 0, 0), (5, 27, 1, 0), (5, 27, 0, 2)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block8 (i : Fin 32) : Covered (757 + i.val) :=
  certify 757 #[(9, 26, 0, 0), (9, 26, 1, 0), (9, 26, 0, 2), (9, 26, 1, 2), (19, 20, 0, 0), (19, 20, 1, 0), (19, 20, 0, 2), (19, 20, 1, 2),
    (6, 27, 0, 0), (6, 27, 1, 0), (6, 27, 0, 2), (6, 27, 1, 2), (12, 25, 0, 0), (12, 25, 1, 0), (12, 25, 0, 2), (14, 24, 0, 0),
    (17, 22, 0, 0), (14, 24, 0, 2), (17, 22, 0, 2), (10, 26, 0, 0), (10, 26, 1, 0), (7, 27, 0, 0), (7, 27, 1, 0), (7, 27, 0, 2),
    (7, 27, 1, 2), (14, 24, 2, 2), (17, 22, 2, 2), (0, 28, 0, 0), (1, 28, 0, 0), (0, 28, 0, 2), (1, 28, 0, 2), (2, 28, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block9 (i : Fin 32) : Covered (789 + i.val) :=
  certify 789 #[(2, 28, 1, 0), (2, 28, 0, 2), (2, 28, 1, 2), (0, 28, 2, 0), (3, 28, 0, 0), (13, 25, 0, 0), (3, 28, 0, 2), (13, 25, 0, 2),
    (11, 26, 0, 0), (11, 26, 1, 0), (11, 26, 0, 2), (4, 28, 0, 0), (15, 24, 0, 0), (19, 21, 0, 0), (15, 24, 0, 2), (19, 21, 0, 2),
    (19, 21, 1, 2), (8, 26, 4, 2), (11, 26, 2, 2), (18, 22, 0, 0), (5, 28, 0, 0), (9, 27, 0, 0), (5, 28, 0, 2), (9, 27, 0, 2),
    (9, 27, 1, 2), (1, 28, 3, 2), (2, 28, 3, 0), (18, 22, 2, 0), (5, 28, 2, 0), (17, 23, 0, 0), (17, 23, 1, 0), (6, 28, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block10 (i : Fin 32) : Covered (821 + i.val) :=
  certify 821 #[(14, 25, 0, 0), (6, 28, 0, 2), (14, 25, 0, 2), (14, 25, 1, 2), (19, 20, 4, 0), (17, 23, 2, 0), (4, 28, 3, 0), (6, 28, 2, 0),
    (10, 27, 0, 0), (10, 27, 1, 0), (10, 27, 0, 2), (16, 24, 0, 0), (7, 28, 0, 0), (16, 24, 0, 2), (7, 28, 0, 2), (7, 28, 1, 2),
    (10, 27, 2, 0), (5, 28, 3, 2), (10, 27, 2, 2), (16, 24, 2, 0), (0, 29, 0, 0), (1, 29, 0, 0), (0, 29, 0, 2), (1, 29, 0, 2),
    (2, 29, 0, 0), (2, 29, 1, 0), (2, 29, 0, 2), (8, 28, 0, 0), (8, 28, 1, 0), (3, 29, 0, 0), (3, 29, 1, 0), (3, 29, 0, 2)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block11 (i : Fin 32) : Covered (853 + i.val) :=
  certify 853 #[(18, 23, 0, 0), (18, 23, 1, 0), (18, 23, 0, 2), (18, 23, 1, 2), (4, 29, 0, 0), (4, 29, 1, 0), (4, 29, 0, 2), (4, 29, 1, 2),
    (18, 23, 2, 0), (7, 28, 3, 2), (18, 23, 2, 2), (4, 28, 4, 0), (9, 28, 0, 0), (5, 29, 0, 0), (9, 28, 0, 2), (5, 29, 0, 2),
    (5, 29, 1, 2), (0, 29, 3, 2), (1, 29, 3, 2), (14, 26, 0, 0), (12, 27, 0, 0), (14, 26, 0, 2), (12, 27, 0, 2), (12, 27, 1, 2),
    (6, 29, 0, 0), (6, 29, 1, 0), (6, 29, 0, 2), (6, 29, 1, 2), (16, 25, 0, 0), (21, 21, 0, 0), (16, 25, 0, 2), (10, 28, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block12 (i : Fin 32) : Covered (885 + i.val) :=
  certify 885 #[(10, 28, 1, 0), (10, 28, 0, 2), (10, 28, 1, 2), (19, 20, 5, 2), (16, 25, 2, 0), (7, 29, 0, 0), (7, 29, 1, 0), (7, 29, 0, 2),
    (7, 29, 1, 2), (10, 28, 2, 2), (5, 29, 3, 2), (16, 24, 4, 0), (7, 28, 4, 0), (13, 27, 0, 0), (13, 27, 1, 0), (0, 30, 0, 0),
    (1, 30, 0, 0), (0, 30, 0, 2), (1, 30, 0, 2), (2, 30, 0, 0), (8, 29, 0, 0), (2, 30, 0, 2), (8, 29, 0, 2), (8, 29, 1, 2),
    (3, 30, 0, 0), (3, 30, 1, 0), (3, 30, 0, 2), (3, 30, 1, 2), (8, 29, 2, 0), (17, 25, 0, 0), (17, 25, 1, 0), (4, 30, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block13 (i : Fin 32) : Covered (917 + i.val) :=
  certify 917 #[(4, 30, 1, 0), (4, 30, 0, 2), (4, 30, 1, 2), (3, 28, 5, 2), (4, 29, 4, 0), (9, 29, 0, 0), (9, 29, 1, 0), (9, 29, 0, 2),
    (5, 30, 0, 0), (5, 30, 1, 0), (5, 30, 0, 2), (12, 28, 0, 0), (20, 23, 0, 0), (12, 28, 0, 2), (20, 23, 0, 2), (16, 26, 0, 0),
    (16, 26, 1, 0), (16, 26, 0, 2), (16, 26, 1, 2), (6, 30, 0, 0), (19, 24, 0, 0), (6, 30, 0, 2), (19, 24, 0, 2), (19, 24, 1, 2),
    (10, 29, 0, 0), (10, 29, 1, 0), (10, 29, 0, 2), (10, 29, 1, 2), (19, 24, 2, 0), (6, 30, 2, 2), (19, 24, 2, 2), (10, 28, 4, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block14 (i : Fin 32) : Covered (949 + i.val) :=
  certify 949 #[(7, 30, 0, 0), (7, 30, 1, 0), (7, 30, 0, 2), (7, 30, 1, 2), (13, 28, 0, 0), (15, 27, 0, 0), (13, 28, 0, 2), (15, 27, 0, 2),
    (15, 27, 1, 2), (20, 23, 3, 2), (7, 30, 2, 2), (7, 28, 5, 2), (0, 31, 0, 0), (1, 31, 0, 0), (0, 31, 0, 2), (8, 30, 0, 0),
    (2, 31, 0, 0), (8, 30, 0, 2), (2, 31, 0, 2), (22, 22, 0, 0), (22, 22, 1, 0), (3, 31, 0, 0), (3, 31, 1, 0), (3, 31, 0, 2),
    (3, 31, 1, 2), (8, 30, 2, 2), (2, 31, 2, 2), (20, 24, 0, 0), (4, 31, 0, 0), (20, 24, 0, 2), (4, 31, 0, 2), (14, 28, 0, 0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem block15 (i : Fin 32) : Covered (981 + i.val) :=
  certify 981 #[(9, 30, 0, 0), (14, 28, 0, 2), (9, 30, 0, 2), (9, 30, 1, 2), (12, 29, 0, 0), (5, 31, 0, 0), (12, 29, 0, 2), (5, 31, 0, 2),
    (5, 31, 1, 2), (14, 28, 2, 2), (9, 30, 2, 2), (2, 31, 3, 0), (12, 29, 2, 0), (5, 31, 2, 0), (12, 29, 2, 2), (5, 31, 2, 2),
    (6, 31, 0, 0), (6, 31, 1, 0), (6, 31, 0, 2), (10, 30, 0, 0), (10, 30, 1, 0), (10, 30, 0, 2), (10, 30, 1, 2), (4, 31, 3, 0),
    (6, 31, 2, 0), (4, 31, 3, 2), (6, 31, 2, 2), (10, 30, 2, 0), (15, 28, 0, 0), (7, 31, 0, 0), (15, 28, 0, 2), (7, 31, 0, 2)] (by decide +kernel) i

private theorem finiteRange (n : ℕ) (hn : 500 < n) (hsmall : n ≤ 1012) :
    Covered n := by
  let q := (n - 501) / 32
  let r : Fin 32 := ⟨(n - 501) % 32, Nat.mod_lt _ (by decide)⟩
  have hq : q < 16 := by dsimp [q]; omega
  have eq : n = 501 + 32 * q + r.val := by dsimp [q, r]; omega
  revert eq
  interval_cases q
  · intro eq; exact eq.symm ▸ block0 r
  · intro eq; exact eq.symm ▸ block1 r
  · intro eq; exact eq.symm ▸ block2 r
  · intro eq; exact eq.symm ▸ block3 r
  · intro eq; exact eq.symm ▸ block4 r
  · intro eq; exact eq.symm ▸ block5 r
  · intro eq; exact eq.symm ▸ block6 r
  · intro eq; exact eq.symm ▸ block7 r
  · intro eq; exact eq.symm ▸ block8 r
  · intro eq; exact eq.symm ▸ block9 r
  · intro eq; exact eq.symm ▸ block10 r
  · intro eq; exact eq.symm ▸ block11 r
  · intro eq; exact eq.symm ▸ block12 r
  · intro eq; exact eq.symm ▸ block13 r
  · intro eq; exact eq.symm ▸ block14 r
  · intro eq; exact eq.symm ▸ block15 r

/-- A prime congruent to three modulo four occurs to odd order. -/
private def Obstructed (m : ℕ) : Prop :=
  ∃ q ∈ m.primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q m)

private theorem covered_of_unobstructed {n z e : ℕ} (hle : z ^ 3 + e ≤ n)
    (he : e = 0 ∨ e = 2) (good : ¬ Obstructed (n - (z ^ 3 + e))) : Covered n := by
  classical
  have hf : ∀ q ∈ (n - (z ^ 3 + e)).primeFactors,
      q % 4 = 3 → Even (padicValNat q (n - (z ^ 3 + e))) := by
    intro q hq hm
    by_contra h
    exact good ⟨q, hq, hm, h⟩
  obtain ⟨x, y, hxy⟩ := Nat.eq_sq_add_sq_iff.mpr hf
  rcases he with rfl | rfl
  · exact ⟨x, y, z, Or.inl (by omega)⟩
  · exact ⟨x, y, z, Or.inr (by omega)⟩

/-- For even inputs past the checked range, a larger cube removes the obstruction
when none of the four small remainders is a sum of two squares. -/
def H1 : Prop := ∀ n : ℕ, 1012 < n → n % 2 = 0 →
  (∀ j < 4, ∃ q ∈ (n - j).primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q (n - j))) →
  ∃ z e : ℕ, 2 ≤ z ∧ (e = 0 ∨ e = 2) ∧ z ^ 3 + e ≤ n ∧
    ¬ ∃ q ∈ (n - (z ^ 3 + e)).primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q (n - (z ^ 3 + e)))

/-- The same prime-factor search for odd inputs. -/
def H2 : Prop := ∀ n : ℕ, 1012 < n → n % 2 = 1 →
  (∀ j < 4, ∃ q ∈ (n - j).primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q (n - j))) →
  ∃ z e : ℕ, 2 ≤ z ∧ (e = 0 ∨ e = 2) ∧ z ^ 3 + e ≤ n ∧
    ¬ ∃ q ∈ (n - (z ^ 3 + e)).primeFactors, q % 4 = 3 ∧ ¬ Even (padicValNat q (n - (z ^ 3 + e)))

theorem main : H1 → H2 → OMA.R_oeis_a022552_R1.H2 := by
  classical
  intro evenCase oddCase n hn
  change Covered n
  by_cases small : n ≤ 1012
  · exact finiteRange n hn small
  by_cases obstructed : ∀ j < 4, Obstructed (n - j)
  · have parity : n % 2 = 0 ∨ n % 2 = 1 := by omega
    obtain ⟨z, e, _, he, hle, good⟩ := parity.elim
      (fun h => evenCase n (by omega) h obstructed)
      (fun h => oddCase n (by omega) h obstructed)
    exact covered_of_unobstructed hle he good
  · push Not at obstructed
    obtain ⟨j, hj, good⟩ := obstructed
    interval_cases j
    · exact covered_of_unobstructed (z := 0) (e := 0) (by omega) (Or.inl rfl) good
    · exact covered_of_unobstructed (z := 1) (e := 0) (by omega) (Or.inl rfl) good
    · exact covered_of_unobstructed (z := 0) (e := 2) (by omega) (Or.inr rfl) good
    · exact covered_of_unobstructed (z := 1) (e := 2) (by omega) (Or.inr rfl) good

end OMA.R_oeis_a022552_R1_H2_R1
