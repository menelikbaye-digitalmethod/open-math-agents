import OMAReductions.R_oeis_a230140_R1
import Mathlib

/-!
# oeis-a230140.R1.H1: the finite range n ≤ 200

A table gives, for each 2 < n ≤ 200, x ≤ y ≤ z = n - x - y (found by a search) with 6t - 1, 6t + 1
and 12t - 7 prime for t = x, y, z; the kernel checks each row with a trial-division primality test
proved equal to Nat.Prime.
-/

namespace A230140F

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def g (t : ℕ) : Bool := decide (0 < t) && ptest (6 * t - 1) && ptest (6 * t - 1 + 2) &&
  ptest (2 * (6 * t - 1) - 5)

set_option maxRecDepth 100000 in
def T : List (ℕ × ℕ × ℕ) := [(3, 1, 1), (4, 1, 1), (5, 1, 1), (6, 1, 2), (7, 1, 1), (8, 1, 2), (9, 1, 3), (10, 2, 3), (11, 1, 5), (12, 1, 1), (13, 1, 2), (14, 1, 1), (15, 1, 2), (16, 1, 3), (17, 2, 3), (18, 1, 5), (19, 1, 1), (20, 1, 2), (21, 1, 3), (22, 2, 3), (23, 1, 5), (24, 2, 5), (25, 1, 1), (26, 1, 2), (27, 1, 1), (28, 1, 2), (29, 1, 3), (30, 1, 12), (31, 1, 5), (32, 1, 1), (33, 1, 2), (34, 1, 3), (35, 1, 1), (36, 1, 2), (37, 1, 3), (38, 1, 12), (39, 1, 5), (40, 1, 1), (41, 1, 2), (42, 1, 3), (43, 1, 12), (44, 1, 5), (45, 2, 5), (46, 1, 12), (47, 1, 23), (48, 1, 17), (49, 1, 1), (50, 1, 2), (51, 1, 3), (52, 2, 3), (53, 1, 5), (54, 1, 1), (55, 1, 2), (56, 1, 3), (57, 1, 23), (58, 1, 5), (59, 1, 25), (60, 1, 12), (61, 1, 30), (62, 1, 23), (63, 1, 10), (64, 1, 25), (65, 1, 12), (66, 2, 12), (67, 1, 33), (68, 2, 33), (69, 1, 30), (70, 1, 17), (71, 1, 23), (72, 1, 33), (73, 1, 25), (74, 1, 1), (75, 1, 2), (76, 1, 3), (77, 1, 38), (78, 1, 5), (79, 2, 5), (80, 3, 5), (81, 1, 33), (82, 2, 33), (83, 1, 10), (84, 2, 10), (85, 1, 12), (86, 1, 33), (87, 2, 33), (88, 3, 33), (89, 5, 12), (90, 1, 17), (91, 1, 38), (92, 2, 38), (93, 3, 38), (94, 5, 17), (95, 1, 47), (96, 1, 23), (97, 2, 23), (98, 1, 25), (99, 2, 25), (100, 1, 47), (101, 2, 47), (102, 1, 1), (103, 1, 2), (104, 1, 3), (105, 1, 1), (106, 1, 2), (107, 1, 3), (108, 2, 3), (109, 1, 1), (110, 1, 2), (111, 1, 3), (112, 2, 3), (113, 1, 5), (114, 1, 10), (115, 2, 10), (116, 1, 12), (117, 2, 12), (118, 1, 10), (119, 2, 10), (120, 1, 12), (121, 1, 17), (122, 2, 17), (123, 3, 17), (124, 1, 23), (125, 1, 17), (126, 1, 25), (127, 1, 23), (128, 2, 23), (129, 1, 25), (130, 2, 25), (131, 1, 23), (132, 2, 23), (133, 1, 25), (134, 1, 30), (135, 2, 30), (136, 3, 30), (137, 1, 1), (138, 1, 2), (139, 1, 1), (140, 1, 2), (141, 1, 3), (142, 1, 38), (143, 1, 5), (144, 2, 5), (145, 1, 1), (146, 1, 2), (147, 1, 3), (148, 1, 10), (149, 1, 5), (150, 1, 12), (151, 1, 47), (152, 2, 47), (153, 1, 17), (154, 1, 10), (155, 1, 17), (156, 1, 12), (157, 2, 12), (158, 3, 12), (159, 1, 23), (160, 1, 52), (161, 1, 17), (162, 2, 17), (163, 1, 25), (164, 2, 25), (165, 3, 25), (166, 1, 30), (167, 1, 23), (168, 1, 30), (169, 1, 25), (170, 2, 25), (171, 1, 33), (172, 2, 33), (173, 1, 72), (174, 1, 30), (175, 2, 30), (176, 1, 38), (177, 1, 33), (178, 2, 33), (179, 3, 33), (180, 1, 72), (181, 2, 72), (182, 1, 38), (183, 1, 47), (184, 2, 47), (185, 1, 47), (186, 2, 47), (187, 3, 47), (188, 1, 52), (189, 2, 52), (190, 1, 52), (191, 1, 47), (192, 2, 47), (193, 3, 47), (194, 1, 1), (195, 1, 2), (196, 1, 3), (197, 2, 3), (198, 1, 5), (199, 2, 5), (200, 3, 5)]

def good (n : ℕ) : Bool :=
  T.any fun r => r.1 == n && decide (r.2.1 ≤ r.2.2) && decide (r.2.2 ≤ n - r.2.1 - r.2.2) &&
    decide (r.2.1 + r.2.2 ≤ n) && g r.2.1 && g r.2.2 && g (n - r.2.1 - r.2.2)

def allok : Bool := (List.range 201).all fun n => decide (n ≤ 2) || good n

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma allok_true : allok = true := by decide +kernel

lemma g_sound (t : ℕ) (h : g t = true) : 0 < t ∧ OMA.S_oeis_a230140.InA230138 (6 * t - 1) := by
  simp only [g, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  exact ⟨h0, (ptest_iff _).mp h1, (ptest_iff _).mp h2, (ptest_iff _).mp h3⟩

end A230140F

theorem OMA.solution : OMA.R_oeis_a230140_R1.H1 := by
  intro n hn h2
  have h := A230140F.allok_true
  simp only [A230140F.allok, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  rcases h n (by omega) with h | h
  · omega
  · simp only [A230140F.good, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨m, x, y⟩, -, ⟨⟨⟨⟨⟨⟨-, hxy⟩, hyz⟩, hs⟩, gx⟩, gy⟩, gz⟩⟩ := h
    simp only at hxy hyz hs gx gy gz
    obtain ⟨hx0, hx⟩ := A230140F.g_sound _ gx
    obtain ⟨-, hy⟩ := A230140F.g_sound _ gy
    obtain ⟨-, hz⟩ := A230140F.g_sound _ gz
    exact ⟨x, y, n - x - y, hx0, hxy, hyz, by omega, hx, hy, hz⟩
