import OMAReductions.R_oeis_a368196_R1

-- Step oeis-a368196.R1.H1: hypothesis H1 of reduction oeis-a368196.R1
-- Credit: @grigiq
-- H1 := ∀ n : ℕ, n ≤ 100 → 4 ≤ n → ∃ k : ℕ, f^[k] n = 2
namespace A368196Cert

open OMA.S_oeis_a368196

def sp : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def isP (n : ℕ) : Bool := decide (2 ≤ n) && sp.all (fun d => decide (n < d * d ∨ n % d ≠ 0))

lemma sp_complete (q : ℕ) (hq : q < 71) (hp : q.Prime) : q ∈ sp := by
  interval_cases q <;> first | decide | (exfalso; norm_num at hp)

lemma isP_sound {n : ℕ} (hn : n < 5041) (h : isP n = true) : n.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h2, hall⟩ := h
  by_contra hnp
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hlt : n.minFac < 71 := by
    by_contra hc
    rw [not_lt] at hc
    have := Nat.pow_le_pow_left hc 2
    omega
  have h' := hall _ (sp_complete _ hlt hq)
  rcases h' with h1 | h1
  · rw [sq] at hsq; omega
  · exact h1 (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

lemma isP_complete {n : ℕ} (h : n.Prime) : isP n = true := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨h.two_le, fun d hd => ?_⟩
  by_cases hdn : n < d * d
  · exact Or.inl hdn
  · right
    intro hmod
    have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hd2 : 2 ≤ d := by simp [sp] at hd; omega
    rcases h.eq_one_or_self_of_dvd d hdvd with h1 | h1
    · omega
    · subst h1
      have := Nat.mul_le_mul_left d hd2
      omega

lemma isP_false {n : ℕ} (hn : n < 5041) (h : ¬ n.Prime) : isP n = false := by
  cases hc : isP n
  · rfl
  · exact absurd (isP_sound hn hc) h

noncomputable def cnt (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k acc => acc + if isP k = true then 1 else 0) n

lemma cnt_eq : ∀ n, n ≤ 5041 → cnt n = Nat.count Nat.Prime n := by
  intro n
  induction n with
  | zero => intro; rfl
  | succ k ih =>
    intro hk
    rw [Nat.count_succ]
    show cnt k + (if isP k = true then 1 else 0) = _
    rw [ih (by omega)]
    congr 1
    by_cases hp : k.Prime
    · simp [hp, isP_complete hp]
    · simp [hp, isP_false (by omega) hp]

def pv (x : ℕ) : ℕ := Nat.findGreatest (fun p => isP p = true) (x - 1)

lemma prevPrime_eq {x : ℕ} (h3 : 3 ≤ x) (hx : x < 5041) : prevPrime x = pv x := by
  unfold prevPrime pv
  have hP2 : isP 2 = true := isP_complete Nat.prime_two
  have hspec : isP (Nat.findGreatest (fun p => isP p = true) (x - 1)) = true :=
    Nat.findGreatest_spec (P := fun p => isP p = true) (show 2 ≤ x - 1 by omega) hP2
  have hle : Nat.findGreatest (fun p => isP p = true) (x - 1) ≤ x - 1 := Nat.findGreatest_le _
  apply IsGreatest.csSup_eq
  refine ⟨⟨isP_sound (by omega) hspec, by omega⟩, ?_⟩
  rintro p ⟨hp, hpx⟩
  exact Nat.le_findGreatest (P := fun p => isP p = true) (by omega) (isP_complete hp)

noncomputable def g (x : ℕ) : ℕ :=
  if x = 2 then 2 else if isP x = true then x - pv x else x + cnt (x + 1)

lemma f_eq {x : ℕ} (hx : x < 5041) (h2 : 2 ≤ x) : f x = g x := by
  unfold f g
  by_cases hx2 : x = 2
  · simp [hx2]
  · rw [if_neg hx2, if_neg hx2]
    by_cases hp : x.Prime
    · rw [if_pos hp, if_pos (isP_complete hp), prevPrime_eq (by omega) hx]
    · rw [if_neg hp, if_neg (by simp [isP_false hx hp]), cnt_eq (x + 1) (by omega)]
      rfl

noncomputable def good : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, y) :: rest => (decide (2 ≤ x) && decide (x < 5041) && decide (g x = y) &&
      (decide (y = 2) || rest.any (fun p => decide (p.1 = y)))) && good rest

lemma good_reach : ∀ L : List (ℕ × ℕ), good L = true → ∀ p ∈ L, ∃ k, f^[k] p.1 = 2
  | [], _, p, hp => by simp at hp
  | (x, y) :: rest, h, p, hp => by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.any_eq_true] at h
    obtain ⟨⟨⟨⟨h2, h5⟩, hg⟩, hy⟩, hrest⟩ := h
    have ih := good_reach rest hrest
    rcases List.mem_cons.mp hp with rfl | hp'
    · have hfx : f x = y := (f_eq h5 h2).trans hg
      rcases hy with hy2 | ⟨q, hq, hqy⟩
      · exact ⟨1, by simp [hfx, hy2]⟩
      · obtain ⟨k, hk⟩ := ih q hq
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, hfx, ← hqy]
        exact hk
    · exact ih p hp'

def T : List (ℕ × ℕ) := [(94, 118), (118, 148), (148, 182), (78, 99), (182, 224), (99, 124), (224, 272), (124, 154), (272, 330), (154, 190), (330, 396), (190, 232), (396, 473), (232, 282), (473, 564), (282, 342), (564, 667), (342, 410), (667, 788), (410, 490), (788, 926), (490, 583), (926, 1083), (583, 689), (1083, 1263), (24, 33), (689, 813), (1263, 1468), (26, 35), (33, 44), (56, 72), (813, 954), (1468, 1700), (35, 46), (44, 58), (72, 92), (85, 108), (954, 1116), (1700, 1966), (46, 60), (58, 74), (62, 80), (92, 116), (108, 136), (1116, 1302), (1966, 2263), (60, 77), (69, 88), (74, 95), (80, 102), (100, 125), (116, 146), (136, 168), (1302, 1514), (2263, 2598), (77, 98), (88, 111), (95, 119), (102, 128), (125, 155), (146, 180), (168, 207), (1514, 1754), (2598, 2976), (75, 96), (98, 123), (111, 140), (119, 149), (128, 159), (155, 191), (180, 221), (207, 253), (1754, 2027), (2976, 3405), (16, 22), (39, 51), (49, 64), (76, 97), (90, 114), (96, 120), (123, 153), (140, 174), (149, 10), (159, 196), (191, 10), (221, 268), (253, 307), (2027, 10), (3405, 3883), (10, 14), (18, 25), (22, 30), (38, 50), (51, 66), (64, 82), (97, 8), (114, 144), (120, 150), (153, 189), (174, 214), (196, 240), (268, 324), (307, 14), (3883, 4421), (8, 12), (14, 20), (25, 34), (27, 36), (30, 40), (42, 55), (50, 65), (66, 84), (82, 104), (91, 115), (144, 178), (150, 185), (189, 231), (214, 261), (240, 292), (324, 390), (4421, 12), (12, 17), (15, 21), (20, 28), (34, 45), (36, 47), (40, 52), (54, 70), (55, 71), (65, 83), (84, 107), (104, 131), (115, 145), (178, 218), (185, 227), (231, 281), (261, 316), (292, 353), (390, 467), (11, 4), (17, 4), (21, 29), (23, 4), (28, 37), (41, 4), (45, 59), (47, 4), (52, 67), (70, 89), (71, 4), (83, 4), (107, 4), (131, 4), (145, 179), (218, 265), (227, 4), (281, 4), (316, 381), (353, 4), (467, 4), (4, 6), (29, 6), (37, 6), (48, 63), (53, 6), (59, 6), (67, 6), (68, 87), (79, 6), (89, 6), (93, 117), (179, 6), (265, 321), (381, 456), (6, 9), (63, 81), (87, 110), (117, 147), (321, 387), (456, 543), (9, 13), (32, 43), (57, 73), (81, 103), (86, 109), (110, 139), (147, 181), (387, 463), (543, 643), (5, 2), (7, 2), (13, 2), (19, 2), (31, 2), (43, 2), (61, 2), (73, 2), (103, 2), (109, 2), (139, 2), (181, 2), (463, 2), (643, 2)]

lemma T_good : good T = true := by decide +kernel

lemma T_cover : (List.range 101).all
    (fun n => decide (n < 4) || T.any (fun p => decide (p.1 = n))) = true := by decide +kernel

end A368196Cert

open A368196Cert in
theorem OMA.solution : OMA.R_oeis_a368196_R1.H1 := by
  intro n hn h4
  have hc := T_cover
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hc
  rcases hc n (by omega) with h | ⟨p, hp, hpn⟩
  · omega
  · obtain ⟨k, hk⟩ := good_reach T T_good p hp
    exact ⟨k, hpn ▸ hk⟩
