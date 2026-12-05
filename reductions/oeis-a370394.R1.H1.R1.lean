import OMAReductions.R_oeis_a370394_R1

-- Reduction oeis-a370394.R1.H1.R1 of step oeis-a370394.R1.H1
-- Credit: @Cameron-Lyons

/-!
# Affine-orbit descent on `n ≡ 9 (mod 54)` modulo `4374`

For `f(x) = 5x + 1` (odd `x`) and `⌊x / 3⌋` (even `x`), we refine the residue class
`n ≡ 9 (mod 54)` (`n = 54 q + 9`) up to modulus `4374 = 54 · 81` (using lifts modulo `13122`
where `3^8` divides the leading coefficient) and prove unconditionally that `76` of the `81`
subclasses descend strictly below `n` in `8` to `15` steps, leaving only the five classes
`n ≡ 873, 1359, 2817, 3303, 4275 (mod 4374)`.
-/

namespace OMA.R_oeis_a370394_R1_H1_R1

open OMA.S_oeis_a370394
open OMA.R_oeis_a370394_R1 (st)

def H1 : Prop := ∀ n : ℕ, (n % 4374 = 873 ∨ n % 4374 = 1359) → ∃ k : ℕ, f^[k] n < n

def H2 : Prop := ∀ n : ℕ, (n % 4374 = 2817 ∨ n % 4374 = 3303) → ∃ k : ℕ, f^[k] n < n

def H3 : Prop := ∀ n : ℕ, n % 4374 = 4275 → ∃ k : ℕ, f^[k] n < n

set_option maxHeartbeats 800000 in
lemma drop_9_0 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 9) < 486 * u + 9 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 9) (2430 * u + 46) (by omega)]
  rw [st (2430 * u + 46) (810 * u + 15) (by omega)]
  rw [st (810 * u + 15) (4050 * u + 76) (by omega)]
  rw [st (4050 * u + 76) (1350 * u + 25) (by omega)]
  rw [st (1350 * u + 25) (6750 * u + 126) (by omega)]
  rw [st (6750 * u + 126) (2250 * u + 42) (by omega)]
  rw [st (2250 * u + 42) (750 * u + 14) (by omega)]
  rw [st (750 * u + 14) (250 * u + 4) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_2 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 117) < 486 * u + 117 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 117) (2430 * u + 586) (by omega)]
  rw [st (2430 * u + 586) (810 * u + 195) (by omega)]
  rw [st (810 * u + 195) (4050 * u + 976) (by omega)]
  rw [st (4050 * u + 976) (1350 * u + 325) (by omega)]
  rw [st (1350 * u + 325) (6750 * u + 1626) (by omega)]
  rw [st (6750 * u + 1626) (2250 * u + 542) (by omega)]
  rw [st (2250 * u + 542) (750 * u + 180) (by omega)]
  rw [st (750 * u + 180) (250 * u + 60) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_3 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 171) < 486 * u + 171 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 171) (2430 * u + 856) (by omega)]
  rw [st (2430 * u + 856) (810 * u + 285) (by omega)]
  rw [st (810 * u + 285) (4050 * u + 1426) (by omega)]
  rw [st (4050 * u + 1426) (1350 * u + 475) (by omega)]
  rw [st (1350 * u + 475) (6750 * u + 2376) (by omega)]
  rw [st (6750 * u + 2376) (2250 * u + 792) (by omega)]
  rw [st (2250 * u + 792) (750 * u + 264) (by omega)]
  rw [st (750 * u + 264) (250 * u + 88) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_5 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 279) < 486 * u + 279 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 279) (2430 * u + 1396) (by omega)]
  rw [st (2430 * u + 1396) (810 * u + 465) (by omega)]
  rw [st (810 * u + 465) (4050 * u + 2326) (by omega)]
  rw [st (4050 * u + 2326) (1350 * u + 775) (by omega)]
  rw [st (1350 * u + 775) (6750 * u + 3876) (by omega)]
  rw [st (6750 * u + 3876) (2250 * u + 1292) (by omega)]
  rw [st (2250 * u + 1292) (750 * u + 430) (by omega)]
  rw [st (750 * u + 430) (250 * u + 143) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_6 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 333) < 486 * u + 333 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 333) (2430 * u + 1666) (by omega)]
  rw [st (2430 * u + 1666) (810 * u + 555) (by omega)]
  rw [st (810 * u + 555) (4050 * u + 2776) (by omega)]
  rw [st (4050 * u + 2776) (1350 * u + 925) (by omega)]
  rw [st (1350 * u + 925) (6750 * u + 4626) (by omega)]
  rw [st (6750 * u + 4626) (2250 * u + 1542) (by omega)]
  rw [st (2250 * u + 1542) (750 * u + 514) (by omega)]
  rw [st (750 * u + 514) (250 * u + 171) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_8 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 441) < 486 * u + 441 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 441) (2430 * u + 2206) (by omega)]
  rw [st (2430 * u + 2206) (810 * u + 735) (by omega)]
  rw [st (810 * u + 735) (4050 * u + 3676) (by omega)]
  rw [st (4050 * u + 3676) (1350 * u + 1225) (by omega)]
  rw [st (1350 * u + 1225) (6750 * u + 6126) (by omega)]
  rw [st (6750 * u + 6126) (2250 * u + 2042) (by omega)]
  rw [st (2250 * u + 2042) (750 * u + 680) (by omega)]
  rw [st (750 * u + 680) (250 * u + 226) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_1 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 63) < 1458 * u + 63 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 63) (7290 * u + 316) (by omega)]
  rw [st (7290 * u + 316) (2430 * u + 105) (by omega)]
  rw [st (2430 * u + 105) (12150 * u + 526) (by omega)]
  rw [st (12150 * u + 526) (4050 * u + 175) (by omega)]
  rw [st (4050 * u + 175) (20250 * u + 876) (by omega)]
  rw [st (20250 * u + 876) (6750 * u + 292) (by omega)]
  rw [st (6750 * u + 292) (2250 * u + 97) (by omega)]
  rw [st (2250 * u + 97) (11250 * u + 486) (by omega)]
  rw [st (11250 * u + 486) (3750 * u + 162) (by omega)]
  rw [st (3750 * u + 162) (1250 * u + 54) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_10 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 549) < 1458 * u + 549 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 549) (7290 * u + 2746) (by omega)]
  rw [st (7290 * u + 2746) (2430 * u + 915) (by omega)]
  rw [st (2430 * u + 915) (12150 * u + 4576) (by omega)]
  rw [st (12150 * u + 4576) (4050 * u + 1525) (by omega)]
  rw [st (4050 * u + 1525) (20250 * u + 7626) (by omega)]
  rw [st (20250 * u + 7626) (6750 * u + 2542) (by omega)]
  rw [st (6750 * u + 2542) (2250 * u + 847) (by omega)]
  rw [st (2250 * u + 847) (11250 * u + 4236) (by omega)]
  rw [st (11250 * u + 4236) (3750 * u + 1412) (by omega)]
  rw [st (3750 * u + 1412) (1250 * u + 470) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_19 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1035) < 1458 * u + 1035 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1035) (7290 * u + 5176) (by omega)]
  rw [st (7290 * u + 5176) (2430 * u + 1725) (by omega)]
  rw [st (2430 * u + 1725) (12150 * u + 8626) (by omega)]
  rw [st (12150 * u + 8626) (4050 * u + 2875) (by omega)]
  rw [st (4050 * u + 2875) (20250 * u + 14376) (by omega)]
  rw [st (20250 * u + 14376) (6750 * u + 4792) (by omega)]
  rw [st (6750 * u + 4792) (2250 * u + 1597) (by omega)]
  rw [st (2250 * u + 1597) (11250 * u + 7986) (by omega)]
  rw [st (11250 * u + 7986) (3750 * u + 2662) (by omega)]
  rw [st (3750 * u + 2662) (1250 * u + 887) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_4 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 225) < 1458 * u + 225 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 225) (7290 * u + 1126) (by omega)]
  rw [st (7290 * u + 1126) (2430 * u + 375) (by omega)]
  rw [st (2430 * u + 375) (12150 * u + 1876) (by omega)]
  rw [st (12150 * u + 1876) (4050 * u + 625) (by omega)]
  rw [st (4050 * u + 625) (20250 * u + 3126) (by omega)]
  rw [st (20250 * u + 3126) (6750 * u + 1042) (by omega)]
  rw [st (6750 * u + 1042) (2250 * u + 347) (by omega)]
  rw [st (2250 * u + 347) (11250 * u + 1736) (by omega)]
  rw [st (11250 * u + 1736) (3750 * u + 578) (by omega)]
  rw [st (3750 * u + 578) (1250 * u + 192) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_13 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 711) < 1458 * u + 711 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 711) (7290 * u + 3556) (by omega)]
  rw [st (7290 * u + 3556) (2430 * u + 1185) (by omega)]
  rw [st (2430 * u + 1185) (12150 * u + 5926) (by omega)]
  rw [st (12150 * u + 5926) (4050 * u + 1975) (by omega)]
  rw [st (4050 * u + 1975) (20250 * u + 9876) (by omega)]
  rw [st (20250 * u + 9876) (6750 * u + 3292) (by omega)]
  rw [st (6750 * u + 3292) (2250 * u + 1097) (by omega)]
  rw [st (2250 * u + 1097) (11250 * u + 5486) (by omega)]
  rw [st (11250 * u + 5486) (3750 * u + 1828) (by omega)]
  rw [st (3750 * u + 1828) (1250 * u + 609) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_22 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1197) < 1458 * u + 1197 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1197) (7290 * u + 5986) (by omega)]
  rw [st (7290 * u + 5986) (2430 * u + 1995) (by omega)]
  rw [st (2430 * u + 1995) (12150 * u + 9976) (by omega)]
  rw [st (12150 * u + 9976) (4050 * u + 3325) (by omega)]
  rw [st (4050 * u + 3325) (20250 * u + 16626) (by omega)]
  rw [st (20250 * u + 16626) (6750 * u + 5542) (by omega)]
  rw [st (6750 * u + 5542) (2250 * u + 1847) (by omega)]
  rw [st (2250 * u + 1847) (11250 * u + 9236) (by omega)]
  rw [st (11250 * u + 9236) (3750 * u + 3078) (by omega)]
  rw [st (3750 * u + 3078) (1250 * u + 1026) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_7 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 387) < 13122 * u + 387 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 387) (65610 * u + 1936) (by omega)]
  rw [st (65610 * u + 1936) (21870 * u + 645) (by omega)]
  rw [st (21870 * u + 645) (109350 * u + 3226) (by omega)]
  rw [st (109350 * u + 3226) (36450 * u + 1075) (by omega)]
  rw [st (36450 * u + 1075) (182250 * u + 5376) (by omega)]
  rw [st (182250 * u + 5376) (60750 * u + 1792) (by omega)]
  rw [st (60750 * u + 1792) (20250 * u + 597) (by omega)]
  rw [st (20250 * u + 597) (101250 * u + 2986) (by omega)]
  rw [st (101250 * u + 2986) (33750 * u + 995) (by omega)]
  rw [st (33750 * u + 995) (168750 * u + 4976) (by omega)]
  rw [st (168750 * u + 4976) (56250 * u + 1658) (by omega)]
  rw [st (56250 * u + 1658) (18750 * u + 552) (by omega)]
  rw [st (18750 * u + 552) (6250 * u + 184) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_88 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 4761) < 13122 * u + 4761 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 4761) (65610 * u + 23806) (by omega)]
  rw [st (65610 * u + 23806) (21870 * u + 7935) (by omega)]
  rw [st (21870 * u + 7935) (109350 * u + 39676) (by omega)]
  rw [st (109350 * u + 39676) (36450 * u + 13225) (by omega)]
  rw [st (36450 * u + 13225) (182250 * u + 66126) (by omega)]
  rw [st (182250 * u + 66126) (60750 * u + 22042) (by omega)]
  rw [st (60750 * u + 22042) (20250 * u + 7347) (by omega)]
  rw [st (20250 * u + 7347) (101250 * u + 36736) (by omega)]
  rw [st (101250 * u + 36736) (33750 * u + 12245) (by omega)]
  rw [st (33750 * u + 12245) (168750 * u + 61226) (by omega)]
  rw [st (168750 * u + 61226) (56250 * u + 20408) (by omega)]
  rw [st (56250 * u + 20408) (18750 * u + 6802) (by omega)]
  rw [st (18750 * u + 6802) (6250 * u + 2267) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_169 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 9135) < 13122 * u + 9135 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 9135) (65610 * u + 45676) (by omega)]
  rw [st (65610 * u + 45676) (21870 * u + 15225) (by omega)]
  rw [st (21870 * u + 15225) (109350 * u + 76126) (by omega)]
  rw [st (109350 * u + 76126) (36450 * u + 25375) (by omega)]
  rw [st (36450 * u + 25375) (182250 * u + 126876) (by omega)]
  rw [st (182250 * u + 126876) (60750 * u + 42292) (by omega)]
  rw [st (60750 * u + 42292) (20250 * u + 14097) (by omega)]
  rw [st (20250 * u + 14097) (101250 * u + 70486) (by omega)]
  rw [st (101250 * u + 70486) (33750 * u + 23495) (by omega)]
  rw [st (33750 * u + 23495) (168750 * u + 117476) (by omega)]
  rw [st (168750 * u + 117476) (56250 * u + 39158) (by omega)]
  rw [st (56250 * u + 39158) (18750 * u + 13052) (by omega)]
  rw [st (18750 * u + 13052) (6250 * u + 4350) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_34 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 1845) < 13122 * u + 1845 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 1845) (65610 * u + 9226) (by omega)]
  rw [st (65610 * u + 9226) (21870 * u + 3075) (by omega)]
  rw [st (21870 * u + 3075) (109350 * u + 15376) (by omega)]
  rw [st (109350 * u + 15376) (36450 * u + 5125) (by omega)]
  rw [st (36450 * u + 5125) (182250 * u + 25626) (by omega)]
  rw [st (182250 * u + 25626) (60750 * u + 8542) (by omega)]
  rw [st (60750 * u + 8542) (20250 * u + 2847) (by omega)]
  rw [st (20250 * u + 2847) (101250 * u + 14236) (by omega)]
  rw [st (101250 * u + 14236) (33750 * u + 4745) (by omega)]
  rw [st (33750 * u + 4745) (168750 * u + 23726) (by omega)]
  rw [st (168750 * u + 23726) (56250 * u + 7908) (by omega)]
  rw [st (56250 * u + 7908) (18750 * u + 2636) (by omega)]
  rw [st (18750 * u + 2636) (6250 * u + 878) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_115 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 6219) < 13122 * u + 6219 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 6219) (65610 * u + 31096) (by omega)]
  rw [st (65610 * u + 31096) (21870 * u + 10365) (by omega)]
  rw [st (21870 * u + 10365) (109350 * u + 51826) (by omega)]
  rw [st (109350 * u + 51826) (36450 * u + 17275) (by omega)]
  rw [st (36450 * u + 17275) (182250 * u + 86376) (by omega)]
  rw [st (182250 * u + 86376) (60750 * u + 28792) (by omega)]
  rw [st (60750 * u + 28792) (20250 * u + 9597) (by omega)]
  rw [st (20250 * u + 9597) (101250 * u + 47986) (by omega)]
  rw [st (101250 * u + 47986) (33750 * u + 15995) (by omega)]
  rw [st (33750 * u + 15995) (168750 * u + 79976) (by omega)]
  rw [st (168750 * u + 79976) (56250 * u + 26658) (by omega)]
  rw [st (56250 * u + 26658) (18750 * u + 8886) (by omega)]
  rw [st (18750 * u + 8886) (6250 * u + 2962) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_196 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 10593) < 13122 * u + 10593 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 10593) (65610 * u + 52966) (by omega)]
  rw [st (65610 * u + 52966) (21870 * u + 17655) (by omega)]
  rw [st (21870 * u + 17655) (109350 * u + 88276) (by omega)]
  rw [st (109350 * u + 88276) (36450 * u + 29425) (by omega)]
  rw [st (36450 * u + 29425) (182250 * u + 147126) (by omega)]
  rw [st (182250 * u + 147126) (60750 * u + 49042) (by omega)]
  rw [st (60750 * u + 49042) (20250 * u + 16347) (by omega)]
  rw [st (20250 * u + 16347) (101250 * u + 81736) (by omega)]
  rw [st (101250 * u + 81736) (33750 * u + 27245) (by omega)]
  rw [st (33750 * u + 27245) (168750 * u + 136226) (by omega)]
  rw [st (168750 * u + 136226) (56250 * u + 45408) (by omega)]
  rw [st (56250 * u + 45408) (18750 * u + 15136) (by omega)]
  rw [st (18750 * u + 15136) (6250 * u + 5045) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_43 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 2331) < 13122 * u + 2331 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 2331) (65610 * u + 11656) (by omega)]
  rw [st (65610 * u + 11656) (21870 * u + 3885) (by omega)]
  rw [st (21870 * u + 3885) (109350 * u + 19426) (by omega)]
  rw [st (109350 * u + 19426) (36450 * u + 6475) (by omega)]
  rw [st (36450 * u + 6475) (182250 * u + 32376) (by omega)]
  rw [st (182250 * u + 32376) (60750 * u + 10792) (by omega)]
  rw [st (60750 * u + 10792) (20250 * u + 3597) (by omega)]
  rw [st (20250 * u + 3597) (101250 * u + 17986) (by omega)]
  rw [st (101250 * u + 17986) (33750 * u + 5995) (by omega)]
  rw [st (33750 * u + 5995) (168750 * u + 29976) (by omega)]
  rw [st (168750 * u + 29976) (56250 * u + 9992) (by omega)]
  rw [st (56250 * u + 9992) (18750 * u + 3330) (by omega)]
  rw [st (18750 * u + 3330) (6250 * u + 1110) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_124 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 6705) < 13122 * u + 6705 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 6705) (65610 * u + 33526) (by omega)]
  rw [st (65610 * u + 33526) (21870 * u + 11175) (by omega)]
  rw [st (21870 * u + 11175) (109350 * u + 55876) (by omega)]
  rw [st (109350 * u + 55876) (36450 * u + 18625) (by omega)]
  rw [st (36450 * u + 18625) (182250 * u + 93126) (by omega)]
  rw [st (182250 * u + 93126) (60750 * u + 31042) (by omega)]
  rw [st (60750 * u + 31042) (20250 * u + 10347) (by omega)]
  rw [st (20250 * u + 10347) (101250 * u + 51736) (by omega)]
  rw [st (101250 * u + 51736) (33750 * u + 17245) (by omega)]
  rw [st (33750 * u + 17245) (168750 * u + 86226) (by omega)]
  rw [st (168750 * u + 86226) (56250 * u + 28742) (by omega)]
  rw [st (56250 * u + 28742) (18750 * u + 9580) (by omega)]
  rw [st (18750 * u + 9580) (6250 * u + 3193) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_205 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 11079) < 13122 * u + 11079 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 11079) (65610 * u + 55396) (by omega)]
  rw [st (65610 * u + 55396) (21870 * u + 18465) (by omega)]
  rw [st (21870 * u + 18465) (109350 * u + 92326) (by omega)]
  rw [st (109350 * u + 92326) (36450 * u + 30775) (by omega)]
  rw [st (36450 * u + 30775) (182250 * u + 153876) (by omega)]
  rw [st (182250 * u + 153876) (60750 * u + 51292) (by omega)]
  rw [st (60750 * u + 51292) (20250 * u + 17097) (by omega)]
  rw [st (20250 * u + 17097) (101250 * u + 85486) (by omega)]
  rw [st (101250 * u + 85486) (33750 * u + 28495) (by omega)]
  rw [st (33750 * u + 28495) (168750 * u + 142476) (by omega)]
  rw [st (168750 * u + 142476) (56250 * u + 47492) (by omega)]
  rw [st (56250 * u + 47492) (18750 * u + 15830) (by omega)]
  rw [st (18750 * u + 15830) (6250 * u + 5276) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_70 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 3789) < 13122 * u + 3789 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 3789) (65610 * u + 18946) (by omega)]
  rw [st (65610 * u + 18946) (21870 * u + 6315) (by omega)]
  rw [st (21870 * u + 6315) (109350 * u + 31576) (by omega)]
  rw [st (109350 * u + 31576) (36450 * u + 10525) (by omega)]
  rw [st (36450 * u + 10525) (182250 * u + 52626) (by omega)]
  rw [st (182250 * u + 52626) (60750 * u + 17542) (by omega)]
  rw [st (60750 * u + 17542) (20250 * u + 5847) (by omega)]
  rw [st (20250 * u + 5847) (101250 * u + 29236) (by omega)]
  rw [st (101250 * u + 29236) (33750 * u + 9745) (by omega)]
  rw [st (33750 * u + 9745) (168750 * u + 48726) (by omega)]
  rw [st (168750 * u + 48726) (56250 * u + 16242) (by omega)]
  rw [st (56250 * u + 16242) (18750 * u + 5414) (by omega)]
  rw [st (18750 * u + 5414) (6250 * u + 1804) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_151 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 8163) < 13122 * u + 8163 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 8163) (65610 * u + 40816) (by omega)]
  rw [st (65610 * u + 40816) (21870 * u + 13605) (by omega)]
  rw [st (21870 * u + 13605) (109350 * u + 68026) (by omega)]
  rw [st (109350 * u + 68026) (36450 * u + 22675) (by omega)]
  rw [st (36450 * u + 22675) (182250 * u + 113376) (by omega)]
  rw [st (182250 * u + 113376) (60750 * u + 37792) (by omega)]
  rw [st (60750 * u + 37792) (20250 * u + 12597) (by omega)]
  rw [st (20250 * u + 12597) (101250 * u + 62986) (by omega)]
  rw [st (101250 * u + 62986) (33750 * u + 20995) (by omega)]
  rw [st (33750 * u + 20995) (168750 * u + 104976) (by omega)]
  rw [st (168750 * u + 104976) (56250 * u + 34992) (by omega)]
  rw [st (56250 * u + 34992) (18750 * u + 11664) (by omega)]
  rw [st (18750 * u + 11664) (6250 * u + 3888) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_232 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 12537) < 13122 * u + 12537 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 12537) (65610 * u + 62686) (by omega)]
  rw [st (65610 * u + 62686) (21870 * u + 20895) (by omega)]
  rw [st (21870 * u + 20895) (109350 * u + 104476) (by omega)]
  rw [st (109350 * u + 104476) (36450 * u + 34825) (by omega)]
  rw [st (36450 * u + 34825) (182250 * u + 174126) (by omega)]
  rw [st (182250 * u + 174126) (60750 * u + 58042) (by omega)]
  rw [st (60750 * u + 58042) (20250 * u + 19347) (by omega)]
  rw [st (20250 * u + 19347) (101250 * u + 96736) (by omega)]
  rw [st (101250 * u + 96736) (33750 * u + 32245) (by omega)]
  rw [st (33750 * u + 32245) (168750 * u + 161226) (by omega)]
  rw [st (168750 * u + 161226) (56250 * u + 53742) (by omega)]
  rw [st (56250 * u + 53742) (18750 * u + 17914) (by omega)]
  rw [st (18750 * u + 17914) (6250 * u + 5971) (by omega)]
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1.H1 := by
  intro h1 h2 h3 n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = 54 * q + 9 := ⟨n / 54, by omega⟩
  have hq9 : q % 9 < 9 := Nat.mod_lt q (by norm_num)
  generalize hr1 : q % 9 = r1 at hq9
  interval_cases r1
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 0 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 9 = 486 * u + 9 := by omega
    rw [hneq]; exact drop_9_0 u
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 1 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 9 = 1458 * u + 63 := by omega
      rw [hneq]; exact drop_27_1 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 9 = 1458 * u + 549 := by omega
      rw [hneq]; exact drop_27_10 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 9 = 1458 * u + 1035 := by omega
      rw [hneq]; exact drop_27_19 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 2 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 9 = 486 * u + 117 := by omega
    rw [hneq]; exact drop_9_2 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 3 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 9 = 486 * u + 171 := by omega
    rw [hneq]; exact drop_9_3 u
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 4 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 9 = 1458 * u + 225 := by omega
      rw [hneq]; exact drop_27_4 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 9 = 1458 * u + 711 := by omega
      rw [hneq]; exact drop_27_13 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 9 = 1458 * u + 1197 := by omega
      rw [hneq]; exact drop_27_22 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 5 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 9 = 486 * u + 279 := by omega
    rw [hneq]; exact drop_9_5 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 6 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 9 = 486 * u + 333 := by omega
    rw [hneq]; exact drop_9_6 u
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 7 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 9 < 9 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 9 = r2 at hq1
    interval_cases r2
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 0 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 387 := by omega
        rw [hneq]; exact drop_243_7 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 4761 := by omega
        rw [hneq]; exact drop_243_88 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 9135 := by omega
        rw [hneq]; exact drop_243_169 u
    · exact h1 (54 * q + 9) (Or.inl (by omega))
    · exact h1 (54 * q + 9) (Or.inr (by omega))
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 3 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 1845 := by omega
        rw [hneq]; exact drop_243_34 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 6219 := by omega
        rw [hneq]; exact drop_243_115 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 10593 := by omega
        rw [hneq]; exact drop_243_196 u
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 4 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 2331 := by omega
        rw [hneq]; exact drop_243_43 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 6705 := by omega
        rw [hneq]; exact drop_243_124 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 11079 := by omega
        rw [hneq]; exact drop_243_205 u
    · exact h2 (54 * q + 9) (Or.inl (by omega))
    · exact h2 (54 * q + 9) (Or.inr (by omega))
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 7 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 3789 := by omega
        rw [hneq]; exact drop_243_70 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 8163 := by omega
        rw [hneq]; exact drop_243_151 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 9 = 13122 * u + 12537 := by omega
        rw [hneq]; exact drop_243_232 u
    · exact h3 (54 * q + 9) (by omega)
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 8 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 9 = 486 * u + 441 := by omega
    rw [hneq]; exact drop_9_8 u

end OMA.R_oeis_a370394_R1_H1_R1
