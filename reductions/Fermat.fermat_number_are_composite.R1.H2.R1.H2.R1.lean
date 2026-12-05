import OMAReductions.R_Fermat_fermat_number_are_composite_R1_H2_R1

-- Credit: @pRizz
/-!
Lean certificates for 159 additional Fermat numbers, using one factor
from the Fermat Search catalog for each index. The earlier 52 certified
indices have already been removed in the parent step.
-/

open Nat

namespace OMA.R_Fermat_fermat_number_are_composite_R1_H2_R1_H2_R1

private theorem iter_square_spec (d n x : ℕ) :
    (((fun a : ℕ => a * a % d)^[n]) x) % d = x ^ (2 ^ n) % d := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, pow_succ, pow_mul', Nat.pow_mod (x ^ 2) (2 ^ n) d,
      pow_two]

private theorem dvd_fermat_of_iter (d n : ℕ) (hd : 1 < d)
    (h : (((fun a : ℕ => a * a % d)^[n]) 2) % d = d - 1) :
    d ∣ n.fermatNumber := by
  rw [Nat.fermatNumber, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← iter_square_spec d n 2,
    h, Nat.mod_eq_of_lt hd, Nat.sub_add_cancel (by omega : 1 ≤ d), Nat.mod_self]

private theorem exponent_bound {n : ℕ} (hn : 4 ≤ n) : 4 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

private theorem composite_of_iter (n d : ℕ) (hn : 4 ≤ n)
    (h : 1 < d ∧ d < 2 ^ (4 * n) ∧ (((fun a : ℕ => a * a % d)^[n]) 2) % d = d - 1) :
    ¬ Nat.Prime n.fermatNumber := by
  obtain ⟨hd, hsize, hiter⟩ := h
  have hproper : d < n.fermatNumber := calc
    d < 2 ^ (4 * n) := hsize
    _ ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (exponent_bound hn)
    _ < n.fermatNumber := by rw [Nat.fermatNumber]; omega
  have hdiv := dvd_fermat_of_iter d n hd hiter
  intro hp
  rcases (Nat.dvd_prime hp).mp hdiv with h1 | he <;> omega

/-- The factored form in the source table gives a proper divisor of F₁₀₃. -/
theorem factor_103 : (7595155767819149 * 2 ^ 105 + 1) ∣ (103 : ℕ).fermatNumber := by
  apply dvd_fermat_of_iter _ 103 (by decide +kernel)
  decide +kernel

theorem decimal_value_103 :
    (7595155767819149 * 2 ^ 105 + 1 : ℕ) = 308096120572890968848095925369777111595921440769 := by
  decide +kernel

/-- The adjacent even decimal printed in the same row cannot divide F₁₀₃. -/
theorem decimal_not_factor_103 :
    ¬308096120572890968848095925369777111595921440768 ∣ (103 : ℕ).fermatNumber := by
  intro h
  have heven : 2 ∣ (308096120572890968848095925369777111595921440768 : ℕ) := by decide
  exact (Nat.odd_fermatNumber 103).not_two_dvd_nat (heven.trans h)


set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_1 (n : ℕ) (hn : n ∈ ({40, 65, 83, 86, 88, 90, 93, 94, 96, 103, 116, 118} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 40 (74327396788321657 * 2 ^ 42 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 65 (1210895760431083 * 2 ^ 68 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 83 (1595863660157 * 2 ^ 87 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 86 (20018578522347 * 2 ^ 88 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 88 (119942751127 * 2 ^ 90 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 90 (198922467387 * 2 ^ 92 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 93 (92341 * 2 ^ 96 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 94 (482524552001 * 2 ^ 97 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 96 (3334131633063 * 2 ^ 101 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 103 (7595155767819149 * 2 ^ 105 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 116 (3433149787 * 2 ^ 120 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 118 (1527888802614951 * 2 ^ 120 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_2 (n : ℕ) (hn : n ∈ ({132, 133, 160, 164, 166, 172, 178, 184, 195, 201, 205, 215} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 132 (1075441212722595 * 2 ^ 135 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 133 (88075576149 * 2 ^ 135 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 160 (43390164659167 * 2 ^ 164 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 164 (1835601567 * 2 ^ 167 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 166 (2674670937447 * 2 ^ 171 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 172 (20569603303 * 2 ^ 174 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 178 (313047661 * 2 ^ 180 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 184 (117012935 * 2 ^ 187 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 195 (48595346636925 * 2 ^ 197 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 201 (4845 * 2 ^ 204 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 205 (232905 * 2 ^ 207 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 215 (32111 * 2 ^ 217 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_3 (n : ℕ) (hn : n ∈ ({230, 232, 251, 256, 259, 274, 275, 286, 287, 297, 299, 301} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 230 (372236097 * 2 ^ 232 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 232 (70899775 * 2 ^ 236 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 251 (85801657 * 2 ^ 254 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 256 (36986355 * 2 ^ 258 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 259 (36654265 * 2 ^ 262 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 274 (58130105122923 * 2 ^ 277 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 275 (22347 * 2 ^ 279 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 286 (78472588395 * 2 ^ 288 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 287 (5915 * 2 ^ 289 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 297 (72677552745 * 2 ^ 301 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 299 (272392805475 * 2 ^ 304 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 301 (7183437 * 2 ^ 304 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_4 (n : ℕ) (hn : n ∈ ({316, 329, 334, 338, 343, 353, 370, 375, 376, 380, 398, 416} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 316 (7 * 2 ^ 320 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 329 (1211 * 2 ^ 333 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 334 (27609 * 2 ^ 341 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 338 (27654487 * 2 ^ 342 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 343 (4844391185 * 2 ^ 345 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 353 (18908555 * 2 ^ 355 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 370 (573230511 * 2 ^ 373 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 375 (733251 * 2 ^ 377 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 376 (810373 * 2 ^ 378 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 380 (321116871 * 2 ^ 385 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 398 (120845 * 2 ^ 401 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 416 (8619 * 2 ^ 418 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_5 (n : ℕ) (hn : n ∈ ({417, 425, 431, 452, 459, 468, 480, 517, 544, 547, 556, 569} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 417 (118086729 * 2 ^ 421 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 425 (44893411020831 * 2 ^ 427 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 431 (5769285 * 2 ^ 434 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 452 (27 * 2 ^ 455 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 459 (5449229488169 * 2 ^ 465 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 468 (27114089 * 2 ^ 471 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 480 (5673968845 * 2 ^ 484 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 517 (84977118993 * 2 ^ 520 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 544 (225 * 2 ^ 547 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 547 (77377 * 2 ^ 550 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 556 (127 * 2 ^ 558 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 569 (6616590375 * 2 ^ 575 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_6 (n : ℕ) (hn : n ∈ ({579, 600, 620, 635, 637, 642, 666, 667, 692, 723, 744, 851} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 579 (63856313 * 2 ^ 581 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 600 (6213186413 * 2 ^ 605 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 620 (10084141 * 2 ^ 624 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 635 (4258979 * 2 ^ 645 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 637 (11969 * 2 ^ 643 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 642 (52943971 * 2 ^ 644 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 666 (217924552867 * 2 ^ 668 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 667 (491628159 * 2 ^ 669 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 692 (717 * 2 ^ 695 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 723 (554815 * 2 ^ 730 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 744 (17 * 2 ^ 747 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 851 (497531 * 2 ^ 859 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_7 (n : ℕ) (hn : n ∈ ({885, 906, 931, 943, 971, 1069, 1082, 1114, 1123, 1132, 1160, 1201} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 885 (16578999 * 2 ^ 887 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 906 (57063 * 2 ^ 908 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 931 (1985 * 2 ^ 933 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 943 (4785972759 * 2 ^ 954 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 971 (541664191 * 2 ^ 976 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1069 (137883 * 2 ^ 1073 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1082 (82165 * 2 ^ 1084 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1114 (11618577 * 2 ^ 1116 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1123 (25835 * 2 ^ 1125 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1132 (10111717305 * 2 ^ 1136 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1160 (2018719057 * 2 ^ 1162 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1201 (837747239 * 2 ^ 1203 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_8 (n : ℕ) (hn : n ∈ ({1225, 1229, 1296, 1379, 1394, 1436, 1451, 1493, 1551, 1598, 1680, 1710} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 1225 (79707 * 2 ^ 1231 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1229 (29139 * 2 ^ 1233 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1296 (58951871175 * 2 ^ 1299 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1379 (205071338665 * 2 ^ 1382 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1394 (62705223 * 2 ^ 1396 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1436 (713828860473 * 2 ^ 1438 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1451 (13143 * 2 ^ 1454 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1493 (623619365837 * 2 ^ 1495 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1551 (291 * 2 ^ 1553 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1598 (10923781 * 2 ^ 1600 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1680 (26778342591 * 2 ^ 1683 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1710 (351276975 * 2 ^ 1719 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_9 (n : ℕ) (hn : n ∈ ({1722, 1784, 1849, 1945, 1990, 2023, 2059, 2089, 2123, 2144, 2286, 2420} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 1722 (364182745 * 2 ^ 1724 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1784 (321941255325 * 2 ^ 1788 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1849 (98855 * 2 ^ 1851 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1945 (5 * 2 ^ 1947 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 1990 (150863 * 2 ^ 1993 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2023 (29 * 2 ^ 2027 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2059 (591909 * 2 ^ 2063 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2089 (431 * 2 ^ 2099 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2123 (9659599821 * 2 ^ 2125 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2144 (19789270693 * 2 ^ 2148 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2286 (4004779405 * 2 ^ 2288 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2420 (103257279 * 2 ^ 2422 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_10 (n : ℕ) (hn : n ∈ ({2456, 2587, 2606, 3056, 3135, 3310, 3314, 3335, 3345, 3506, 3576, 3703} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 2456 (85 * 2 ^ 2458 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2587 (15249465809 * 2 ^ 2591 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 2606 (238451805 * 2 ^ 2608 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3056 (3370842847 * 2 ^ 3058 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3135 (36812439837 * 2 ^ 3144 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3310 (5 * 2 ^ 3313 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3314 (406860969 * 2 ^ 3322 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3335 (43714055 * 2 ^ 3337 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3345 (6604326057 * 2 ^ 3347 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3506 (501 * 2 ^ 3508 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3576 (1132007355 * 2 ^ 3578 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3703 (262254673 * 2 ^ 3706 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_11 (n : ℕ) (hn : n ∈ ({3723, 3730, 3850, 4184, 4250, 4258, 4260, 4265, 4332, 4652, 4724, 5199} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 3723 (13308899 * 2 ^ 3725 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3730 (1127899657 * 2 ^ 3732 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 3850 (787703529 * 2 ^ 3854 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4184 (465917283 * 2 ^ 4189 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4250 (173373 * 2 ^ 4252 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4258 (1435 * 2 ^ 4262 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4260 (209161375 * 2 ^ 4262 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4265 (72179955 * 2 ^ 4269 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4332 (2466157 * 2 ^ 4334 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4652 (143918649 * 2 ^ 4654 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 4724 (29 * 2 ^ 4727 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 5199 (1488947679 * 2 ^ 5201 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_12 (n : ℕ) (hn : n ∈ ({5320, 5531, 5792, 5957, 6208, 6355, 6390, 6537, 6835, 6909, 7137, 7181} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 5320 (21341 * 2 ^ 5323 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 5531 (1503975 * 2 ^ 5533 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 5792 (8872947 * 2 ^ 5794 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 5957 (421435 * 2 ^ 5960 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 6208 (763 * 2 ^ 6210 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 6355 (115185 * 2 ^ 6358 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 6390 (303 * 2 ^ 6393 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 6537 (17 * 2 ^ 6539 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 6835 (19 * 2 ^ 6838 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 6909 (6021 * 2 ^ 6912 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 7137 (118807331 * 2 ^ 7139 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 7181 (168329 * 2 ^ 7187 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_13 (n : ℕ) (hn : n ∈ ({7220, 7309, 8239, 8269, 8298, 8555, 9322, 9428, 9447, 9448, 9549, 9552} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_of_iter 7220 (1995420873 * 2 ^ 7222 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 7309 (145 * 2 ^ 7312 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 8239 (7473 * 2 ^ 8242 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 8269 (592131 * 2 ^ 8271 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 8298 (1054057 * 2 ^ 8300 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 8555 (645 * 2 ^ 8557 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9322 (8247 * 2 ^ 9324 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9428 (9 * 2 ^ 9431 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9447 (5505161 * 2 ^ 9449 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9448 (19 * 2 ^ 9450 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9549 (1211 * 2 ^ 9551 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9552 (60567741 * 2 ^ 9555 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 60000 in
set_option maxHeartbeats 10000000 in
private theorem checked_group_14 (n : ℕ) (hn : n ∈ ({9691, 9747, 9863} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact composite_of_iter 9691 (260435 * 2 ^ 9693 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9747 (44670651 * 2 ^ 9749 + 1) (by decide) (by decide +kernel)
  · exact composite_of_iter 9863 (332436749 * 2 ^ 9865 + 1) (by decide) (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem checked_catalog (n : ℕ) (hn : n ∈ ({40, 65, 83, 86, 88, 90, 93, 94, 96, 103, 116, 118, 132, 133, 160, 164, 166, 172, 178, 184, 195, 201, 205, 215, 230, 232, 251, 256, 259, 274, 275, 286, 287, 297, 299, 301, 316, 329, 334, 338, 343, 353, 370, 375, 376, 380, 398, 416, 417, 425, 431, 452, 459, 468, 480, 517, 544, 547, 556, 569, 579, 600, 620, 635, 637, 642, 666, 667, 692, 723, 744, 851, 885, 906, 931, 943, 971, 1069, 1082, 1114, 1123, 1132, 1160, 1201, 1225, 1229, 1296, 1379, 1394, 1436, 1451, 1493, 1551, 1598, 1680, 1710, 1722, 1784, 1849, 1945, 1990, 2023, 2059, 2089, 2123, 2144, 2286, 2420, 2456, 2587, 2606, 3056, 3135, 3310, 3314, 3335, 3345, 3506, 3576, 3703, 3723, 3730, 3850, 4184, 4250, 4258, 4260, 4265, 4332, 4652, 4724, 5199, 5320, 5531, 5792, 5957, 6208, 6355, 6390, 6537, 6835, 6909, 7137, 7181, 7220, 7309, 8239, 8269, 8298, 8555, 9322, 9428, 9447, 9448, 9549, 9552, 9691, 9747, 9863} : Finset ℕ)) :
    ¬ Nat.Prime n.fermatNumber := by
  have hgroups : n ∈ ({40, 65, 83, 86, 88, 90, 93, 94, 96, 103, 116, 118} : Finset ℕ) ∨
      n ∈ ({132, 133, 160, 164, 166, 172, 178, 184, 195, 201, 205, 215} : Finset ℕ) ∨
      n ∈ ({230, 232, 251, 256, 259, 274, 275, 286, 287, 297, 299, 301} : Finset ℕ) ∨
      n ∈ ({316, 329, 334, 338, 343, 353, 370, 375, 376, 380, 398, 416} : Finset ℕ) ∨
      n ∈ ({417, 425, 431, 452, 459, 468, 480, 517, 544, 547, 556, 569} : Finset ℕ) ∨
      n ∈ ({579, 600, 620, 635, 637, 642, 666, 667, 692, 723, 744, 851} : Finset ℕ) ∨
      n ∈ ({885, 906, 931, 943, 971, 1069, 1082, 1114, 1123, 1132, 1160, 1201} : Finset ℕ) ∨
      n ∈ ({1225, 1229, 1296, 1379, 1394, 1436, 1451, 1493, 1551, 1598, 1680, 1710} : Finset ℕ) ∨
      n ∈ ({1722, 1784, 1849, 1945, 1990, 2023, 2059, 2089, 2123, 2144, 2286, 2420} : Finset ℕ) ∨
      n ∈ ({2456, 2587, 2606, 3056, 3135, 3310, 3314, 3335, 3345, 3506, 3576, 3703} : Finset ℕ) ∨
      n ∈ ({3723, 3730, 3850, 4184, 4250, 4258, 4260, 4265, 4332, 4652, 4724, 5199} : Finset ℕ) ∨
      n ∈ ({5320, 5531, 5792, 5957, 6208, 6355, 6390, 6537, 6835, 6909, 7137, 7181} : Finset ℕ) ∨
      n ∈ ({7220, 7309, 8239, 8269, 8298, 8555, 9322, 9428, 9447, 9448, 9549, 9552} : Finset ℕ) ∨
      n ∈ ({9691, 9747, 9863} : Finset ℕ) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, or_assoc] using hn
  rcases hgroups with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact checked_group_1 n h
  · exact checked_group_2 n h
  · exact checked_group_3 n h
  · exact checked_group_4 n h
  · exact checked_group_5 n h
  · exact checked_group_6 n h
  · exact checked_group_7 n h
  · exact checked_group_8 n h
  · exact checked_group_9 n h
  · exact checked_group_10 n h
  · exact checked_group_11 n h
  · exact checked_group_12 n h
  · exact checked_group_13 n h
  · exact checked_group_14 n h

/-- The two published Pépin computations remain to be certified in Lean. -/
def H1 : Prop :=
  ¬ Nat.Prime (20 : ℕ).fermatNumber ∧ ¬ Nat.Prime (24 : ℕ).fermatNumber

/-- All indices outside both checked catalogs and the two Pépin cases. -/
def H2 : Prop :=
  ∀ n : ℕ, 20 ≤ n → n ≠ 20 → n ≠ 24 →
    n ∉ ({21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 36, 37, 38, 39, 42, 43, 48, 52, 55, 58, 61, 62, 63, 64, 66, 71, 72, 73, 75, 77, 81, 91, 99, 107, 117, 122, 125, 142, 144, 146, 147, 150, 207, 226, 228, 250, 255, 267, 268, 284, 298} : Finset ℕ) →
    n ∉ ({40, 65, 83, 86, 88, 90, 93, 94, 96, 103, 116, 118, 132, 133, 160, 164, 166, 172, 178, 184, 195, 201, 205, 215, 230, 232, 251, 256, 259, 274, 275, 286, 287, 297, 299, 301, 316, 329, 334, 338, 343, 353, 370, 375, 376, 380, 398, 416, 417, 425, 431, 452, 459, 468, 480, 517, 544, 547, 556, 569, 579, 600, 620, 635, 637, 642, 666, 667, 692, 723, 744, 851, 885, 906, 931, 943, 971, 1069, 1082, 1114, 1123, 1132, 1160, 1201, 1225, 1229, 1296, 1379, 1394, 1436, 1451, 1493, 1551, 1598, 1680, 1710, 1722, 1784, 1849, 1945, 1990, 2023, 2059, 2089, 2123, 2144, 2286, 2420, 2456, 2587, 2606, 3056, 3135, 3310, 3314, 3335, 3345, 3506, 3576, 3703, 3723, 3730, 3850, 4184, 4250, 4258, 4260, 4265, 4332, 4652, 4724, 5199, 5320, 5531, 5792, 5957, 6208, 6355, 6390, 6537, 6835, 6909, 7137, 7181, 7220, 7309, 8239, 8269, 8298, 8555, 9322, 9428, 9447, 9448, 9549, 9552, 9691, 9747, 9863} : Finset ℕ) →
    ¬ Nat.Prime n.fermatNumber

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_Fermat_fermat_number_are_composite_R1_H2_R1.H2 := by
  intro hPepin hRest n hn hOld
  rw [← Nat.prime_iff]
  by_cases h20 : n = 20
  · subst n
    exact hPepin.1
  by_cases h24 : n = 24
  · subst n
    exact hPepin.2
  by_cases hNew : n ∈ ({40, 65, 83, 86, 88, 90, 93, 94, 96, 103, 116, 118, 132, 133, 160, 164, 166, 172, 178, 184, 195, 201, 205, 215, 230, 232, 251, 256, 259, 274, 275, 286, 287, 297, 299, 301, 316, 329, 334, 338, 343, 353, 370, 375, 376, 380, 398, 416, 417, 425, 431, 452, 459, 468, 480, 517, 544, 547, 556, 569, 579, 600, 620, 635, 637, 642, 666, 667, 692, 723, 744, 851, 885, 906, 931, 943, 971, 1069, 1082, 1114, 1123, 1132, 1160, 1201, 1225, 1229, 1296, 1379, 1394, 1436, 1451, 1493, 1551, 1598, 1680, 1710, 1722, 1784, 1849, 1945, 1990, 2023, 2059, 2089, 2123, 2144, 2286, 2420, 2456, 2587, 2606, 3056, 3135, 3310, 3314, 3335, 3345, 3506, 3576, 3703, 3723, 3730, 3850, 4184, 4250, 4258, 4260, 4265, 4332, 4652, 4724, 5199, 5320, 5531, 5792, 5957, 6208, 6355, 6390, 6537, 6835, 6909, 7137, 7181, 7220, 7309, 8239, 8269, 8298, 8555, 9322, 9428, 9447, 9448, 9549, 9552, 9691, 9747, 9863} : Finset ℕ)
  · exact checked_catalog n hNew
  · exact hRest n hn h20 h24 hOld hNew

end OMA.R_Fermat_fermat_number_are_composite_R1_H2_R1_H2_R1
