import OMAReductions.R_oeis_a000330_R3

/-!
The square pyramidal branch already has witnesses through 2048.
We supply additional witnesses between 4097 and 8192, leaving the
earlier interval and the explicitly listed gaps as separate steps.

To find a pair with prescribed sum, write t = a+b+1 and d = a-b.
Twelve times P(a)+P(b) then equals t*(t^2-1+3*d^2).
Congruences in t identify which pairs can match a fixed third term.
The proof below checks the resulting witnesses directly.
-/

namespace OMA.R_oeis_a000330_R3_H1_R2

open OMA.S_oeis_a000330

private abbrev Represented (z : ℤ) : Prop :=
  ∃ a b c : ℤ, z = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

private def residual : List ℕ := [5323, 5557, 5883, 6312, 7872]

private abbrev Triple := ℤ × ℤ × ℤ

private def rowChecks (n : ℕ) : Option Triple → Bool
  | none => residual.contains n
  | some (a,b,c) => decide ((n : ℤ) = generalizedPolygonalPyramidal 4 a +
      generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c)

private theorem row_sound {n : ℕ} {row : Option Triple} (valid : rowChecks n row = true) :
    n ∈ residual ∨ Represented n := by
  cases row with
  | none => exact Or.inl (List.contains_iff_mem.mp valid)
  | some row =>
    obtain ⟨a,b,c⟩ := row
    exact Or.inr ⟨a,b,c,of_decide_eq_true valid⟩

private def blockChecks : ℕ → List (Option Triple) → Bool
  | _, [] => true
  | n, row :: rest => rowChecks n row && blockChecks (n+1) rest

private theorem block_sound {start n : ℕ} {rows : List (Option Triple)}
    (valid : blockChecks start rows = true) (lo : start ≤ n) (hi : n < start+rows.length) :
    n ∈ residual ∨ Represented n := by
  induction rows generalizing start with
  | nil => simp at hi; omega
  | cons row tail ih =>
    obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp valid
    by_cases same : n = start
    · subst n
      exact row_sound first
    · apply ih rest (by omega)
      simp only [List.length_cons] at hi
      omega

private def data0 : List (Option Triple) := [
  some (22, 11, -9), some (63, -52, -48), some (23, 14, -16), some (21, 13, -5),
  some (-44, 41, 28), some (27, 16, -24), some (23, 9, -12), some (38, -36, -3),
  some (20, 15, -3), some (23, -9, -4), some (4781, -4776, -744), some (38, -36, -2),
  some (38, -36, -1), some (20, 15, -1), some (46, -45, -5), some (129, -129, -34),
  some (-156, 143, 93), some (-61, 59, 28), some (23, -9, -3), some (21, 13, -4),
  some (-39, 36, 27), some (28, -22, -10), some (23, -9, -2), some (23, -9, -1),
  some (47, -46, -9), some (21, 14, -9), some (28, 8, -23), some (31, -27, -7),
  some (21, 13, -3), some (89, -89, -23), some (46, -45, -4), some (48, -47, -11),
  some (21, 13, -2), some (21, 13, -1), some (26, -18, -10), some (79, -79, -19),
  some (-1027, 838, 789), some (65, -65, -7), some (-123, 121, 38), some (46, -45, -3),
  some (41, -38, -19), some (1103, -1047, -583), some (34, -31, -7), some (46, -45, -2),
  some (46, -45, -1), some (23, -7, -7), some (23, 8, -11), some (77, -77, -18),
  some (25, -16, -8), some (46, 2, -45), some (26, 5, -19), some (-2060, 2058, 233),
  some (20, 17, -12), some (22, 10, -5), some (31, -23, -20), some (66, -66, -9),
  some (2520, -2187, -1772), some (23, -8, -5), some (23, 12, -14), some (55, -54, -18),
  some (21, 16, -13), some (83, -82, -31), some (24, -13, -7), some (31, -27, -6),
  some (22, 11, -8), some (20, 16, -9), some (18, 18, -6), some (19, 17, -7),
  some (33, -29, -13), some (22, 10, -4), some (109, -109, -29), some (36, -29, -24),
  some (72, -72, -15), some (23, -8, -4), some (27, -19, -13), some (24, 6, -14),
  some (34, -27, -22), some (56, -52, -32), some (22, 10, -3), some (29, -24, -6)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block0 : blockChecks 4097 data0 = true := by decide +kernel

private def data1 : List (Option Triple) := [
  some (56, -54, -25), some (23, -7, -6), some (22, 10, -2), some (22, 10, -1),
  some (485, -485, -89), some (-174, 169, 71), some (23, -8, -2), some (23, -8, -1),
  some (31, -27, -5), some (21, 14, -8), some (-65, 56, 46), some (18, 18, -5),
  some (23, 2, -8), some (24, -12, -9), some (51, -49, -22), some (111, -93, -84),
  some (-79, 76, 36), some (25, -16, -7), some (65, -65, -5), some (46, 5, -45),
  some (86696, -80944, -49503), some (23, 3, -8), some (28, -22, -9), some (34, -31, -5),
  some (31, -27, -4), some (1388726, -1345079, -625460), some (23, -7, -5), some (18, 18, -4),
  some (86, -85, -32), some (-744, 598, 581), some (-986, 981, 226), some (-66, 63, 33),
  some (35, -32, -10), some (31, -27, -3), some (65, -65, -4), some (26, -18, -9),
  some (18, 18, -3), some (31, -27, -2), some (31, -27, -1), some (34, -31, -4),
  some (18, 18, -2), some (18, 18, -1), some (23, -7, -4), some (65, -65, -3),
  some (24, 7, -14), some (71, -71, -14), some (24, 13, -17), some (65, -65, -2),
  some (65, -65, -1), some (29, -24, -3), some (37, -34, -14), some (23, -7, -3),
  some (34, -31, -2), some (34, -31, -1), some (29, -24, -1), some (23, -7, -2),
  some (23, -7, -1), some (47, -46, -7), some (21, 14, -7), some (24, -13, -4),
  some (26, 11, -20), some (23, 2, -7), some (23, -6, -5), some (163, -154, -91),
  some (19, 17, -4), some (-3544, 3459, 1456), some (39, -37, -7), some (20, 20, -17),
  some (24, -13, -3), some (22, 11, -6), some (23, 3, -7), some (-92, 90, 33),
  some (24, -13, -2), some (24, -13, -1), some (50, -49, -13), some (-114, 107, 61),
  some (449, -447, -122), some (19, 17, -2), some (19, 17, -1), some (27, -20, -9)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block1 : blockChecks 4177 data1 = true := by decide +kernel

private def data2 : List (Option Triple) := [
  some (66, -65, -24), some (87, -87, -22), some (33, 9, -30), some (23, 7, -9),
  some (29, 4, -24), some (-334119, 334116, 8749), some (23, 4, -7), some (23, -6, -3),
  some (66, -66, -7), some (21, 15, -10), some (-859, 824, 416), some (23, -6, -2),
  some (23, -6, -1), some (47, -46, -6), some (25, -16, -4), some (31, 21, -31),
  some (53, -52, -16), some (23, 2, -6), some (20, 16, -7), some (26, -18, -8),
  some (21, 17, -14), some (253, -207, -196), some (39, -37, -6), some (25, -16, -3),
  some (36, -31, -20), some (51, -50, -14), some (23, 3, -6), some (25, -16, -2),
  some (25, -16, -1), some (25, 1, -16), some (22, 11, -4), some (23, 5, -7),
  some (23, -5, -3), some (35, -32, -9), some (80, -80, -19), some (46, -44, -18),
  some (23, -5, -2), some (23, -5, -1), some (47, -46, -5), some (22, 11, -3),
  some (-65, 61, 36), some (28, 18, -26), some (23, 2, -5), some (22, 11, -2),
  some (22, 11, -1), some (138, -137, -47), some (24, -12, -7), some (39, -37, -5),
  some (23, -4, -3), some (32, -28, -9), some (31, -24, -18), some (23, 3, -5),
  some (23, -4, -2), some (23, -4, -1), some (47, -46, -4), some (21, 14, -4),
  some (38, 8, -36), some (23, -3, -3), some (23, 2, -4), some (96, -96, -25),
  some (-72, 68, 38), some (23, -3, -2), some (23, -3, -1), some (47, -46, -3),
  some (21, 14, -3), some (23, -2, -2), some (23, -2, -1), some (23, -1, -1),
  some (47, -46, -1), some (21, 14, -1), some (36, 12, -34), some (23, 2, -2),
  some (23, 2, -1), some (24, -10, -10), some (31, 19, -30), some (-79, 77, 31),
  some (39, -37, -2), some (39, -37, -1), some (50, -48, -21), some (20, 16, -5)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block2 : blockChecks 4257 data2 = true := by decide +kernel

private def data3 : List (Option Triple) := [
  some (23, 3, -2), some (23, 3, -1), some (24, -12, -6), some (23, 4, -4),
  some (24, 6, -13), some (66, -66, -4), some (1160, -982, -852), some (173, -173, -43),
  some (27, 9, -21), some (26, 14, -21), some (21, 15, -9), some (28, -22, -6),
  some (23, 4, -3), some (37, -33, -18), some (66, -66, -3), some (20, 16, -4),
  some (23, 4, -2), some (23, 4, -1), some (66, -66, -2), some (66, -66, -1),
  some (66, 1, -66), some (278, -222, -221), some (33, -28, -16), some (23, 6, -6),
  some (20, 16, -3), some (41, -34, -28), some (-137, 127, 78), some (24, -12, -5),
  some (20, 16, -2), some (20, 16, -1), some (26, -15, -14), some (-954, 771, 741),
  some (27, -20, -7), some (32, -28, -8), some (29, 7, -24), some (-243, 236, 101),
  some (28, -22, -5), some (23, 5, -3), some (24, -11, -8), some (69, -69, -11),
  some (26, 9, -19), some (23, 5, -2), some (23, 5, -1), some (24, -12, -4),
  some (36, -33, -11), some (-59, 51, 42), some (28, 20, -27), some (-85, 83, 32),
  some (23, 6, -5), some (26, -18, -5), some (-179, 157, 121), some (23, 8, -8),
  some (24, -12, -3), some (22, 12, -6), some (71, -71, -13), some (-14479, 14410, 3491),
  some (24, -12, -2), some (24, -12, -1), some (50, -49, -12), some (37, -34, -13),
  some (-74, 71, 35), some (28, -22, -3), some (24, 2, -12), some (33, 21, -33),
  some (23, 6, -4), some (28, -22, -2), some (28, -22, -1), some (28, 1, -22),
  some (27, -20, -6), some (81, -80, -30), some (51, -44, -35), some (24, 3, -12),
  some (23, 7, -6), some (23, 6, -3), some (26, -18, -3), some (206, -206, -49),
  some (53, -50, -27), some (23, 6, -2), some (23, 6, -1), some (26, -18, -1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block3 : blockChecks 4337 data3 = true := by decide +kernel

private def data4 : List (Option Triple) := [
  some (41, -39, -11), some (-712, 683, 344), some (32, -28, -7), some (68, -68, -9),
  some (25, -14, -10), some (48, -47, -7), some (-397, 395, 78), some (24, -11, -7),
  some (40, -38, -8), some (55, -53, -24), some (-1615, 1441, 1066), some (123, -122, -43),
  some (-91, 89, 33), some (27, -20, -5), some (22, 12, -4), some (43, 13, -42),
  some (77, -77, -17), some (23, 7, -5), some (29, 8, -24), some (27, -19, -11),
  some (23, 8, -7), some (40, -37, -17), some (35, -32, -6), some (22, 12, -3),
  some (46, -41, -28), some (-305, 291, 151), some (2935, -2922, -712), some (22, 12, -2),
  some (22, 12, -1), some (27, -20, -4), some (66, 6, -66), some (214, -192, -142),
  some (24, 5, -12), some (23, 7, -4), some (20, 17, -9), some (81, -81, -19),
  some (-277, 220, 218), some (24, 8, -13), some (27, -20, -3), some (79, -79, -18),
  some (42, -39, -19), some (48, -47, -6), some (27, -20, -2), some (27, -20, -1),
  some (74, -74, -15), some (-139, 130, 76), some (23, 7, -2), some (23, 7, -1),
  some (27, 2, -20), some (24, 10, -14), some (34, 21, -34), some (23, 12, -12),
  some (23, 9, -8), some (40, 20, -40), some (26, 5, -18), some (22, 16, -14),
  some (23, 8, -6), some (40, -38, -7), some (67, -67, -4), some (69, -69, -10),
  some (26, 10, -19), some (10758, -10757, -886), some (24, 13, -16), some (35, -32, -4),
  some (36, -33, -10), some (-41, 36, 31), some (48, -47, -5), some (67, -67, -3),
  some (24, -11, -5), some (52, -51, -14), some (31, 17, -29), some (67, -67, -2),
  some (67, -67, -1), some (25, -13, -11), some (47, -44, -23), some (24, -9, -9),
  some (35, -32, -2), some (35, -32, -1), some (27, -18, -13), some (32, -28, -4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block4 : blockChecks 4417 data4 = true := by decide +kernel

private def data5 : List (Option Triple) := [
  some (4666, -4630, -1339), some (23, 8, -5), some (48, -47, -4), some (30, -25, -6),
  some (24, -11, -4), some (25, -14, -9), some (67, 3, -67), some (58, -57, -19),
  some (32, -28, -3), some (31, -26, -11), some (26, 6, -18), some (48, -47, -3),
  some (32, -28, -2), some (32, -28, -1), some (25, 1, -15), some (48, -47, -2),
  some (48, -47, -1), some (24, -11, -2), some (24, -11, -1), some (50, -49, -11),
  some (41, -39, -10), some (23, 9, -7), some (107, -107, -28), some (24, 2, -11),
  some (21, 15, -5), some (21, 16, -10), some (23, 8, -3), some (19, 18, -6),
  some (30, -25, -5), some (86, -86, -21), some (23, 8, -2), some (23, 8, -1),
  some (24, 3, -11), some (33, -29, -10), some (-80, 69, 56), some (-94, 77, 71),
  some (68, -68, -7), some (24, 7, -12), some (40, -38, -5), some (27, -19, -10),
  some (21, 15, -4), some (39, 8, -37), some (42, -40, -12), some (37, -34, -12),
  some (30, -25, -4), some (-109, 107, 36), some (33, -27, -18), some (-107, 102, 52),
  some (23, 11, -10), some (21, 15, -3), some (6025, -5994, -1514), some (-327, 322, 108),
  some (19, 18, -5), some (21, 15, -2), some (21, 15, -1), some (-229, 221, 102),
  some (-650, 648, 108), some (30, -25, -2), some (30, -25, -1), some (24, -9, -8),
  some (69, -69, -9), some (-633, 628, 168), some (22, 13, -6), some (40, -38, -3),
  some (-3544, 3421, 1643), some (36, -33, -9), some (26, -14, -14), some (40, -38, -2),
  some (40, -38, -1), some (25, -14, -8), some (1131, -1070, -609), some (48, 5, -47),
  some (68, -68, -6), some (24, 5, -11), some (26, 15, -21), some (-69, 66, 34),
  some (-162, 158, 62), some (19, 18, -3), some (361, -360, -92), some (26, -16, -11)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block5 : blockChecks 4497 data5 = true := by decide +kernel

private def data6 : List (Option Triple) := [
  some (-454, 451, 107), some (19, 18, -2), some (19, 18, -1), some (23, 16, -16),
  some (46, -44, -17), some (656, -656, -109), some (33, 19, -32), some (22, 13, -5),
  some (24, -10, -5), some (84, -84, -20), some (24, 11, -14), some (78, -78, -17),
  some (23, 12, -11), some (25, -13, -10), some (-65, 59, 41), some (81, -75, -49),
  some (-41, 38, 28), some (68, -68, -5), some (23, 9, -4), some (31, -24, -17),
  some (-6019, 6011, 912), some (41, -39, -9), some (28, 17, -25), some (22, 13, -4),
  some (24, -10, -4), some (65, -54, -49), some (21, 16, -9), some (23, 9, -3),
  some (24, -9, -7), some (22, 14, -9), some (28, 8, -22), some (23, 9, -2),
  some (23, 9, -1), some (24, -10, -3), some (33, -29, -9), some (26, 21, -25),
  some (22, 13, -2), some (22, 13, -1), some (24, -10, -1), some (50, -49, -10),
  some (27, -19, -9), some (23, 10, -7), some (68, -68, -3), some (29, -23, -8),
  some (69, -69, -8), some (1026561, -1024334, -191553), some (68, -68, -2), some (68, -68, -1),
  some (20, 17, -5), some (36, -33, -8), some (121, -109, -80), some (43, 14, -42),
  some (24, 3, -10), some (28, 15, -24), some (27, 16, -23), some (51, -49, -21),
  some (-152, 150, 43), some (25, -12, -11), some (24, 10, -13), some (35, -31, -14),
  some (23, 13, -12), some (68, 3, -68), some (27, -18, -12), some (28, -21, -9),
  some (20, 17, -4), some (36, -31, -19), some (-4372, 4008, 2674), some (43, -41, -13),
  some (24, 4, -10), some (34, -28, -19), some (46, 11, -45), some (30, -22, -17),
  some (789, -692, -545), some (20, 17, -3), some (25, -14, -6), some (-509, 427, 376),
  some (-42, 38, 30), some (20, 17, -2), some (20, 17, -1), some (71, -71, -11)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block6 : blockChecks 4577 data6 = true := by decide +kernel

private def data7 : List (Option Triple) := [
  some (74, -74, -14), some (-4522, 3665, 3508), some (28, 19, -26), some (42, -40, -11),
  some (37, -34, -11), some (41, -39, -8), some (-61, 53, 43), some (22, 18, -16),
  some (56, -55, -17), some (24, -9, -5), some (21, 16, -8), some (-88, 78, 58),
  some (29, -23, -7), some (69, -69, -7), some (25, -13, -9), some (-64, 60, 36),
  some (-289, 231, 226), some (-257, 255, 59), some (49, -48, -5), some (25, -14, -5),
  some (139, -134, -69), some (72, -72, -12), some (23, 10, -5), some (26, -15, -12),
  some (27, -19, -8), some (24, -9, -4), some (-1012, 1008, 209), some (38, -35, -13),
  some (21, 20, -17), some (106, -105, -38), some (31, -26, -9), some (28, 9, -22),
  some (23, 12, -10), some (23, 11, -8), some (24, -9, -3), some (25, -14, -4),
  some (67, 8, -67), some (20, 18, -10), some (24, -9, -2), some (24, -9, -1),
  some (50, -49, -9), some (35, 8, -32), some (87, -87, -21), some (49, -48, -3),
  some (25, -14, -3), some (-11552, 9523, 8783), some (1199, -1112, -707), some (49, -48, -2),
  some (49, -48, -1), some (25, -14, -1), some (25, 1, -14), some (23, 10, -2),
  some (23, 10, -1), some (24, 3, -9), some (36, -33, -6), some (-114, 106, 64),
  some (123, -123, -32), some (25, 8, -15), some (27, 18, -24), some (21, 16, -7),
  some (-51, 41, 41), some (24, -7, -7), some (22, 14, -7), some (25, 3, -14),
  some (31, 11, -27), some (28, -17, -17), some (-65, 58, 43), some (33, -29, -7),
  some (20, 20, -15), some (24, 4, -9), some (-5984, 5851, 2402), some (-250, 248, 58),
  some (-510, 508, 92), some (29, -23, -5), some (69, -69, -5), some (26, -14, -13),
  some (32, -27, -12), some (25, -12, -10), some (25, -13, -8), some (36, -33, -5)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block7 : blockChecks 4657 data7 = true := by decide +kernel

private def data8 : List (Option Triple) := [
  some (29, 11, -24), some (29, -22, -12), some (23, 11, -7), some (169, -169, -42),
  some (-29, 27, 25), some (26, 12, -19), some (167, -152, -107), some (-177, 175, 47),
  some (34, -30, -11), some (29, -23, -4), some (69, -69, -4), some (48, -42, -31),
  some (30, 13, -26), some (22, 15, -10), some (31, -26, -8), some (36, -33, -4),
  some (28, -21, -7), some (24, -7, -6), some (29, -23, -3), some (69, -69, -3),
  some (26, -16, -9), some (23, 13, -11), some (29, -23, -2), some (29, -23, -1),
  some (69, -69, -1), some (91, -76, -69), some (-18992, 17473, 11484), some (25, 18, -21),
  some (36, -33, -2), some (36, -33, -1), some (36, 1, -33), some (-302, 288, 150),
  some (22, 19, -17), some (23, 12, -9), some (36, 2, -33), some (41, -39, -5),
  some (45, -37, -32), some (24, 3, -8), some (23, 11, -6), some (81, -81, -18),
  some (21, 16, -5), some (548, -485, -372), some (24, -7, -5), some (22, 14, -5),
  some (42, -39, -18), some (1275, -1274, -214), some (-1264, 1246, 431), some (25, -13, -7),
  some (33, -29, -5), some (28, -19, -14), some (24, 6, -9), some (41, -39, -4),
  some (28, -21, -6), some (24, -6, -6), some (27, -19, -5), some (606, -603, -164),
  some (21, 16, -4), some (40, -32, -28), some (24, -7, -4), some (22, 14, -4),
  some (41, -39, -3), some (-55, 53, 28), some (72, -72, -11), some (23, 11, -5),
  some (41, -39, -2), some (41, -39, -1), some (53, -51, -22), some (24, -7, -3),
  some (22, 14, -3), some (21, 16, -2), some (21, 16, -1), some (24, -7, -2),
  some (24, -7, -1), some (22, 14, -1), some (21, 17, -10), some (-119, 109, 71),
  some (52, 18, -52), some (33, -29, -2), some (33, -29, -1), some (27, -19, -3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block8 : blockChecks 4737 data8 = true := by decide +kernel

private def data9 : List (Option Triple) := [
  some (-34, 31, 27), some (32, -22, -22), some (24, 8, -10), some (27, -19, -2),
  some (27, -19, -1), some (27, 1, -19), some (24, 3, -7), some (105, -105, -27),
  some (23, 11, -3), some (74, -74, -13), some (26, 16, -21), some (38, -35, -12),
  some (23, 11, -2), some (23, 11, -1), some (24, -6, -4), some (33, -27, -17),
  some (23, 14, -12), some (23, 12, -8), some (27, 3, -19), some (31, -26, -6),
  some (71, -71, -9), some (287, -287, -62), some (28, -21, -3), some (24, -6, -3),
  some (42, -40, -9), some (37, -34, -9), some (28, -21, -2), some (28, -21, -1),
  some (24, -6, -1), some (50, -49, -6), some (141, -139, -55), some (25, 13, -17),
  some (19, 19, -7), some (24, 2, -6), some (24, 6, -8), some (31, -24, -16),
  some (23, 23, -23), some (32, -27, -11), some (25, -11, -10), some (24, -5, -4),
  some (36, 6, -33), some (23, 13, -10), some (24, 3, -6), some (27, -18, -10),
  some (25, -13, -4), some (66, 11, -66), some (53, -52, -13), some (24, 5, -7),
  some (24, -5, -3), some (31, -25, -13), some (-45, 41, 31), some (-628, 563, 408),
  some (24, -5, -2), some (24, -5, -1), some (50, -49, -5), some (24, -4, -4),
  some (265, -242, -167), some (25, -13, -2), some (25, -13, -1), some (26, -14, -12),
  some (31, -26, -4), some (-37, 33, 29), some (25, -12, -8), some (25, 2, -13),
  some (24, -4, -3), some (8541, -7314, -6145), some (23, 12, -7), some (24, 3, -5),
  some (24, -4, -2), some (24, -4, -1), some (50, -49, -4), some (20, 18, -7),
  some (25, 3, -13), some (31, -26, -2), some (31, -26, -1), some (21, 17, -9),
  some (41, 6, -39), some (24, -3, -2), some (24, -3, -1), some (50, -49, -3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block9 : blockChecks 4817 data9 = true := by decide +kernel

private def data10 : List (Option Triple) := [
  some (51, -50, -9), some (24, -2, -2), some (24, -2, -1), some (70, -70, -1),
  some (50, -49, -1), some (50, 1, -49), some (-54, 51, 31), some (24, 2, -2),
  some (24, 2, -1), some (26, -16, -6), some (111, -109, -46), some (-132, 119, 83),
  some (24, 3, -3), some (19, 19, -5), some (26, 13, -19), some (27, 6, -19),
  some (24, 3, -2), some (24, 3, -1), some (-126, 124, 39), some (24, 4, -4),
  some (36, 15, -34), some (53, 18, -53), some (23, 12, -6), some (52, -51, -11),
  some (20, 20, -14), some (26, 11, -18), some (28, 18, -25), some (20, 18, -6),
  some (24, 4, -3), some (19, 19, -4), some (30, -24, -9), some (25, -12, -7),
  some (24, 4, -2), some (24, 4, -1), some (26, -16, -5), some (-144811, 144786, 11471),
  some (-1414, 1386, 541), some (28, 14, -23), some (19, 19, -3), some (24, 6, -6),
  some (23, 18, -17), some (-5039, 4246, 3716), some (19, 19, -2), some (19, 19, -1),
  some (24, 5, -4), some (-44, 41, 29), some (63, -62, -21), some (23, 12, -5),
  some (30, 14, -26), some (31, 5, -26), some (26, -16, -4), some (643, -632, -245),
  some (20, 18, -5), some (24, 5, -3), some (109, -109, -28), some (36, -28, -24),
  some (200, -162, -157), some (24, 5, -2), some (24, 5, -1), some (26, -16, -3),
  some (76, -76, -14), some (73, -67, -45), some (29, -22, -10), some (26, -16, -2),
  some (26, -16, -1), some (21, 19, -14), some (66, -64, -29), some (25, -12, -6),
  some (20, 18, -4), some (25, 6, -13), some (-850, 846, 186), some (-3117, 2693, 2205),
  some (23, 12, -3), some (74, -74, -12), some (36, -32, -14), some (60, -59, -19),
  some (23, 12, -2), some (23, 12, -1), some (75, -75, -13), some (-36, 34, 26)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block10 : blockChecks 4897 data10 = true := by decide +kernel

private def data11 : List (Option Triple) := [
  some (24, 6, -4), some (20, 18, -2), some (20, 18, -1), some (22, 15, -6),
  some (24, 9, -9), some (26, -15, -9), some (33, 20, -32), some (28, 7, -21),
  some (24, 7, -6), some (24, 6, -3), some (-4732, 3973, 3508), some (73, -72, -26),
  some (25, -12, -5), some (24, 6, -2), some (24, 6, -1), some (41, 21, -41),
  some (99, -97, -42), some (38, -34, -17), some (30, 19, -28), some (31, -22, -19),
  some (26, -14, -11), some (-281, 278, 78), some (26, 18, -22), some (25, -11, -8),
  some (23, 16, -14), some (-128, 121, 66), some (23, 13, -8), some (75, -67, -50),
  some (25, -12, -4), some (22, 16, -10), some (53, -52, -12), some (1138, -1136, -227),
  some (43, -41, -10), some (24, 7, -5), some (71, -71, -5), some (-32, 28, 28),
  some (24, 8, -7), some (25, -12, -3), some (42, -40, -5), some (37, -34, -5),
  some (-154, 122, 121), some (25, -12, -2), some (25, -12, -1), some (52, -51, -10),
  some (22, 15, -4), some (611, -599, -243), some (778, -682, -538), some (25, 2, -12),
  some (22, 19, -16), some (24, 7, -4), some (71, -71, -4), some (-122, 118, 52),
  some (-75, 68, 47), some (22, 15, -3), some (42, -40, -4), some (37, -34, -4),
  some (25, 3, -12), some (22, 15, -2), some (22, 15, -1), some (71, -71, -3),
  some (34, -24, -24), some (328, -285, -232), some (24, 7, -2), some (24, 7, -1),
  some (71, -71, -1), some (71, 1, -71), some (44, -42, -12), some (42, -40, -2),
  some (42, -40, -1), some (37, -34, -1), some (37, 1, -34), some (28, 8, -21),
  some (24, 8, -6), some (37, -32, -19), some (89, -89, -21), some (23, 13, -7),
  some (28, 12, -22), some (27, -18, -7), some (20, 19, -10), some (46, -43, -21)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block11 : blockChecks 4977 data11 = true := by decide +kernel

private def data12 : List (Option Triple) := [
  some (-143, 136, 71), some (23, 15, -12), some (28, 20, -26), some (59, -58, -18),
  some (69, -68, -24), some (46, -44, -15), some (273, -272, -76), some (452, -451, -107),
  some (81, -81, -17), some (21, 17, -5), some (26046, -25118, -12219), some (-92, 88, 44),
  some (24, 13, -13), some (35, -31, -11), some (51, -50, -5), some (844, -844, -129),
  some (408, -362, -276), some (24, 8, -5), some (34, -30, -6), some (30, -24, -6),
  some (31, -24, -15), some (53, -42, -41), some (25, 8, -13), some (111, -103, -67),
  some (24, 10, -9), some (21, 17, -4), some (78, -77, -28), some (25, 20, -22),
  some (25, -11, -6), some (57, -55, -24), some (51, -50, -4), some (23, 13, -6),
  some (30, -21, -17), some (24, 8, -4), some (21, 17, -3), some (190, -189, -59),
  some (72, -72, -7), some (24, 9, -7), some (21, 17, -2), some (21, 17, -1),
  some (26, -14, -10), some (522, -512, -207), some (24, 8, -3), some (51, -50, -2),
  some (51, -50, -1), some (51, 1, -50), some (24, 8, -2), some (24, 8, -1),
  some (36, -27, -25), some (27, 9, -19), some (26, 14, -19), some (28, 23, -28),
  some (43, -40, -18), some (25, -11, -5), some (-53, 50, 31), some (-34, 32, 26),
  some (23, 13, -5), some (-222, 220, 54), some (27, -18, -5), some (34, -30, -4),
  some (30, -24, -4), some (54, -52, -22), some (75, -75, -12), some (37, -33, -15),
  some (24, 11, -10), some (55, -54, -14), some (524, -517, -187), some (39, -36, -12),
  some (34, -30, -3), some (30, -24, -3), some (96, -89, -58), some (53, -52, -11),
  some (34, -30, -2), some (34, -30, -1), some (30, -24, -1), some (30, 1, -24),
  some (48, -46, -17), some (117, -117, -30), some (25, -11, -3), some (20, 19, -9)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block12 : blockChecks 5057 data12 = true := by decide +kernel

private def data13 : List (Option Triple) := [
  some (37, 6, -34), some (23, 13, -3), some (25, -11, -2), some (25, -11, -1),
  some (25, 1, -11), some (23, 13, -2), some (23, 13, -1), some (27, -18, -2),
  some (27, -18, -1), some (56, -55, -15), some (-64, 55, 46), some (32, -27, -7),
  some (25, -10, -7), some (27, 2, -18), some (22, 16, -8), some (34, -29, -14),
  some (29, -22, -7), some (72, -72, -5), some (24, 9, -5), some (26, -15, -5),
  some (2541, -2500, -929), some (79488, -77317, -34216), some (25, 7, -12), some (45, -43, -13),
  some (30, 4, -24), some (-41599, 41597, 1731), some (48, 12, -47), some (44, -42, -11),
  some (52, -51, -8), some (26, -13, -11), some (81, -74, -51), some (552, -552, -97),
  some (22, 20, -17), some (72, -72, -4), some (24, 9, -4), some (26, -15, -4),
  some (37, -27, -27), some (-116, 113, 45), some (27, 4, -18), some (31, 9, -26),
  some (-33, 31, 26), some (26, -14, -9), some (72, -72, -3), some (24, 9, -3),
  some (26, -15, -3), some (-239, 221, 139), some (72, -72, -2), some (72, -72, -1),
  some (24, 9, -1), some (26, -15, -1), some (26, 1, -15), some (26, 21, -24),
  some (29, -22, -6), some (83, -75, -54), some (74, -74, -10), some (66, -61, -39),
  some (23, 18, -16), some (24, 10, -7), some (25, 5, -11), some (60, -54, -38),
  some (-141, 116, 106), some (72, 3, -72), some (23, 14, -8), some (22, 16, -7),
  some (25, 17, -19), some (24, 11, -9), some (43, -41, -7), some (-100, 88, 67),
  some (30, 12, -25), some (29, -19, -16), some (-134, 110, 101), some (-62, 59, 33),
  some (32, -27, -5), some (25, -10, -5), some (26, 11, -17), some (25, 11, -14),
  some (24, 13, -12), some (29, -22, -5), some (40, 12, -38), some (21, 18, -9)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block13 : blockChecks 5137 data13 = true := by decide +kernel

private def data14 : List (Option Triple) := [
  some (61, 16, -61), some (144, -122, -107), some (54, -53, -12), some (28, -19, -11),
  some (34, 6, -30), some (28, 13, -22), some (25, 8, -12), some (24, 18, -18),
  some (32, -27, -4), some (25, -10, -4), some (26, 16, -20), some (53, -52, -10),
  some (28, 10, -21), some (29, -22, -4), some (31, -25, -10), some (-73, 71, 31),
  some (-150, 148, 43), some (32, -27, -3), some (25, -10, -3), some (22, 16, -6),
  some (30, -19, -19), some (32, -27, -2), some (32, -27, -1), some (25, -10, -1),
  some (25, 1, -10), some (26, -14, -8), some (29, -22, -2), some (29, -22, -1),
  some (25, -8, -8), some (26, 9, -16), some (81, -80, -29), some (23, 14, -7),
  some (20, 19, -7), some (52, -51, -6), some (35, -31, -9), some (-1534, 1530, 276),
  some (55, -52, -27), some (25, 3, -10), some (24, 10, -5), some (-55, 51, 34),
  some (46, -40, -29), some (46, -44, -14), some (34, -28, -17), some (25, 10, -13),
  some (22, 16, -5), some (152, -149, -64), some (-77, 73, 40), some (43, -41, -5),
  some (24, 12, -10), some (25, -9, -6), some (69, 11, -69), some (-1347, 1313, 559),
  some (25, 15, -17), some (25, 4, -10), some (24, 10, -4), some (74, -74, -9),
  some (31, -24, -14), some (73, -73, -6), some (52, -51, -5), some (26, 20, -23),
  some (22, 16, -4), some (-367, 364, 93), some (38, -35, -6), some (24, 10, -3),
  some (44, 16, -43), some (56, -54, -23), some (38, 19, -37), some (24, 10, -2),
  some (24, 10, -1), some (22, 16, -3), some (86, -86, -19), some (268, -267, -75),
  some (43, -41, -3), some (22, 16, -2), some (22, 16, -1), some (27, -14, -14),
  some (43, -41, -2), some (43, -41, -1), some (25, 5, -10), some (60, -59, -18)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block14 : blockChecks 5217 data14 = true := by decide +kernel

private def data15 : List (Option Triple) := [
  some (187, -184, -74), some (23, 19, -17), some (73, -73, -5), some (52, -51, -3),
  some (101, -101, -25), some (-2124, 2111, 544), some (100, -97, -47), some (52, -51, -2),
  some (52, -51, -1), some (52, -49, -25), some (25, -9, -4), some (28, 22, -27),
  some (23, 14, -5), some (20, 19, -5), some (151, -146, -73), some (31, -25, -9),
  some (33, -27, -15), some (33, -28, -10), some (73, -73, -4), some (25, -9, -3),
  some (156, -156, -39), some (68, -67, -23), some (69, -67, -30), some (25, -9, -2),
  some (25, -9, -1), some (25, 1, -9), none, some (73, -73, -3),
  some (23, 14, -4), some (20, 19, -4), some (26, -14, -6), some (73, -73, -2),
  some (73, -73, -1), some (25, -8, -6), some (25, 6, -10), some (26, 15, -19),
  some (38, -35, -2), some (38, -35, -1), some (20, 19, -3), some (74, -74, -8),
  some (23, 23, -22), some (23, 14, -2), some (23, 14, -1), some (20, 19, -1),
  some (24, 21, -21), some (56, -55, -14), some (27, -17, -7), some (25, 8, -11),
  some (44, -42, -9), some (24, 12, -9), some (26, -13, -9), some (32, 23, -32),
  some (59, -58, -17), some (28, 11, -21), some (24, 11, -6), some (26, -14, -5),
  some (163, -158, -77), some (-72, 59, 55), some (25, -8, -5), some (25, 12, -14),
  some (-414, 336, 319), some (57, 18, -57), some (39, -35, -17), some (23, 15, -9),
  some (385, -384, -96), some (21, 20, -14), some (30, 18, -27), some (35, -31, -7),
  some (21, 18, -6), some (46, -42, -24), some (-750, 696, 436), some (26, -14, -4),
  some (118, -118, -30), some (57, -56, -15), some (25, -8, -4), some (-509, 502, 166),
  some (53, -52, -8), some (37, -32, -18), some (30, -23, -10), some (24, 11, -5)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block15 : blockChecks 5297 data15 = true := by decide +kernel

private def data16 : List (Option Triple) := [
  some (26, -14, -3), some (34, 18, -32), some (27, -17, -6), some (25, -8, -3),
  some (26, -14, -2), some (26, -14, -1), some (26, 1, -14), some (25, -8, -2),
  some (25, -8, -1), some (25, 1, -8), some (26, 2, -14), some (83, -78, -47),
  some (48, -46, -16), some (21, 18, -5), some (76, -76, -11), some (24, 11, -4),
  some (83, -83, -17), some (-73, 62, 53), some (33, -28, -9), some (21, 19, -11),
  some (31, 11, -26), some (22, 18, -12), some (25, 3, -8), some (35, -31, -6),
  some (24, 11, -3), some (111, -110, -39), some (147, -147, -37), some (27, -17, -5),
  some (24, 11, -2), some (24, 11, -1), some (50, 11, -49), some (75, -72, -37),
  some (44, -42, -8), some (24, 12, -8), some (26, -13, -8), some (25, 6, -9),
  some (33, 23, -33), some (157, -152, -75), some (21, 18, -3), some (47, -44, -21),
  some (-29, 27, 26), some (23, 18, -15), some (21, 18, -2), some (21, 18, -1),
  some (74, -74, -6), some (53, -52, -7), some (77, -77, -12), some (23, 15, -8),
  some (35, -31, -5), some (39, -36, -9), some (46, -44, -13), some (40, -37, -12),
  some (27, -17, -3), some (27, 9, -18), some (26, -11, -11), some (-144, 127, 96),
  some (27, -17, -2), some (27, -17, -1), some (25, 1, -7), some (156, -155, -51),
  some (26, 5, -14), some (943, -942, -175), some (25, 2, -7), some (25, -6, -5),
  some (35, -31, -4), some (31, -24, -13), some (32, 8, -27), some (25, 8, -10),
  some (24, 17, -16), some (74, -74, -5), some (631, -614, -276), some (25, 3, -7),
  some (123, -108, -86), some (35, -31, -3), some (89, -89, -20), some (41, 12, -39),
  some (-317, 294, 183), some (35, -31, -2), some (35, -31, -1), some (25, -6, -4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block16 : blockChecks 5377 data16 = true := by decide +kernel

private def data17 : List (Option Triple) := [
  some (45, 16, -44), some (53, -52, -6), some (24, 12, -7), some (26, -13, -7),
  some (31, -25, -6), some (74, -74, -4), some (108, -108, -27), some (25, 4, -7),
  some (25, -6, -3), some (416, -344, -317), some (26, 11, -16), some (48, -41, -32),
  some (25, -6, -2), some (25, -6, -1), some (74, -74, -3), some (-28, 26, 26),
  some (23, 15, -7), some (34, -25, -22), some (74, -74, -2), some (74, -74, -1),
  some (99, -99, -24), some (-1227, 1185, 563), some (115, -113, -47), some (34, 23, -34),
  some (25, -5, -4), some (51, -48, -24), some (53, -52, -5), some (25, 3, -6),
  some (75, -75, -8), some (31, -25, -5), some (776, -749, -366), some (-2267, 2264, 313),
  some (25, 5, -7), some (25, -5, -3), some (26, -12, -9), some (228, -227, -67),
  some (-207, 164, 163), some (25, -5, -2), some (25, -5, -1), some (25, 1, -5),
  some (25, -4, -4), some (43, 8, -41), some (53, -52, -4), some (25, 2, -5),
  some (-98, 96, 35), some (31, -25, -4), some (64, -57, -42), some (102, -102, -25),
  some (36, -32, -10), some (25, -4, -3), some (-10958, 10956, 711), some (53, -52, -3),
  some (25, 3, -5), some (25, -4, -2), some (25, -4, -1), some (53, -52, -2),
  some (53, -52, -1), some (28, -19, -7), some (31, -25, -2), some (31, -25, -1),
  some (31, 1, -25), some (53, 2, -52), some (25, -3, -2), some (25, -3, -1),
  some (25, 1, -3), some (26, 7, -14), some (25, -2, -2), some (25, -2, -1),
  some (25, -1, -1), some (25, 1, -1), some (53, 3, -52), some (48, 14, -47),
  some (25, 2, -2), some (25, 2, -1), some (26, -11, -10), some (12891, -12716, -4424),
  some (73, 8, -73), some (25, 3, -3), some (44, -42, -4), some (24, 12, -4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block17 : blockChecks 5457 data17 = true := by decide +kernel

private def data18 : List (Option Triple) := [
  some (26, -13, -4), some (25, 3, -2), some (25, 3, -1), some (42, -38, -20),
  some (25, 4, -4), some (36, -30, -19), some (53, 4, -52), some (44, -42, -3),
  some (24, 12, -3), some (26, -13, -3), some (71, 11, -71), some (44, -42, -2),
  some (44, -42, -1), some (24, 12, -1), some (26, -13, -1), some (26, 1, -13),
  some (472253, -471677, -72785), some (25, 4, -2), some (25, 4, -1), some (55, -54, -11),
  none, some (173, -172, -55), some (23, 15, -3), some (84, -84, -17),
  some (25, 6, -6), some (-79, 76, 37), some (23, 15, -2), some (23, 15, -1),
  some (26, 3, -13), some (25, 5, -4), some (-80, 76, 41), some (28, -17, -13),
  some (33, -28, -5), some (75, -75, -6), some (46, -44, -12), some (76, -76, -9),
  some (74, -72, -32), some (25, 7, -7), some (25, 5, -3), some (75, -74, -26),
  some (21, 19, -9), some (78, -78, -12), some (25, 5, -2), some (25, 5, -1),
  some (26, 4, -13), some (861, -845, -334), some (228, -223, -97), some (42, -37, -23),
  some (33, -28, -4), some (25, 6, -5), some (-254, 241, 130), some (26, 16, -19),
  some (25, 8, -8), some (69, -68, -23), some (28, -19, -4), some (-54, 49, 36),
  some (-106, 103, 43), some (33, -28, -3), some (75, -75, -5), some (41, -38, -13),
  some (-104, 102, 36), some (33, -28, -2), some (33, -28, -1), some (28, -19, -3),
  some (-34, 31, 28), some (25, 6, -4), some (23, 17, -12), some (28, -19, -2),
  some (28, -19, -1), some (45, -43, -9), some (21, 21, -15), some (-23682, 23633, 4319),
  some (31, -22, -17), some (25, 7, -6), some (25, 6, -3), some (26, -11, -9),
  some (73, -72, -25), some (23, 18, -14), some (25, 6, -2), some (25, 6, -1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block18 : blockChecks 5537 data18 = true := by decide +kernel

private def data19 : List (Option Triple) := [
  some (71, -70, -24), some (180, -177, -72), some (22, 18, -10), some (75, -75, -3),
  some (41, 13, -39), some (36, -29, -21), some (-27172, 27123, 4734), some (75, -75, -2),
  some (75, -75, -1), some (91, -75, -70), some (29, -19, -14), some (24, 13, -7),
  some (39, -36, -2), some (39, -36, -1), some (26, -10, -10), some (269, -269, -59),
  some (2407218, -2404940, -340797), some (54, -53, -7), some (25, 7, -5), some (76, -76, -8),
  some (30, 11, -24), some (25, 8, -7), some (-55, 53, 29), some (26, -12, -6),
  some (21, 19, -8), some (26, 6, -13), some (28, 15, -22), some (77, -77, -10),
  some (94, -75, -75), some (30, -23, -4), some (-3421, 3356, 1301), some (48, -42, -30),
  some (20, 20, -7), some (36, -32, -8), some (25, 7, -4), some (-234, 197, 171),
  some (53, 7, -52), some (43, -40, -16), some (30, -23, -3), some (55, -54, -10),
  some (209, -209, -49), some (12580, -11442, -7902), some (30, -23, -2), some (30, -23, -1),
  some (24, 20, -19), some (106, -103, -49), some (37, -32, -17), some (25, 7, -2),
  some (25, 7, -1), some (-65, 61, 37), some (26, 9, -14), some (-976, 963, 323),
  some (25, 12, -12), some (54, -53, -6), some (29, -21, -4), some (26, 22, -24),
  some (93, -92, -33), some (25, 8, -6), some (21, 20, -12), some (27, -16, -4),
  some (253, -252, -72), some (33, -27, -13), some (63, -60, -31), some (29, -21, -3),
  some (26, -12, -4), some (111, -99, -75), some (38, 20, -37), some (29, -21, -2),
  some (29, -21, -1), some (34, -29, -10), some (-238, 226, 121), some (-822, 778, 435),
  some (27, -16, -2), some (27, -16, -1), some (26, 7, -13), some (46, -44, -11),
  some (-74, 71, 36), some (26, -12, -2), some (26, -12, -1), some (26, 1, -12)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block19 : blockChecks 5617 data19 = true := by decide +kernel

private def data20 : List (Option Triple) := [
  some (17116, -17084, -3071), some (23, 20, -17), some (25, 8, -5), some (22, 18, -9),
  some (69, -66, -34), some (-4338, 3551, 3326), some (43, -37, -26), some (27, 3, -16),
  some (24, 13, -4), some (25, 10, -9), some (31, -24, -11), some (64, -62, -27),
  some (26, 3, -12), some (20, 20, -5), some (54, -53, -4), some (26, -10, -9),
  some (127, -127, -32), some (24, 13, -3), some (25, 8, -4), some (75, 6, -75),
  some (51, -49, -18), some (24, 13, -2), some (24, 13, -1), some (54, -53, -3),
  some (76, -76, -6), some (43, 18, -42), some (76683, -76102, -21680), some (54, -53, -2),
  some (54, -53, -1), some (20, 20, -4), some (29, 16, -24), some (25, 8, -2),
  some (25, 8, -1), some (40, -37, -9), some (44, 22, -44), some (-79, 64, 61),
  some (38, -32, -21), some (44, -41, -17), some (20, 20, -3), some (36, -31, -15),
  some (55, -54, -9), some (-152, 149, 53), some (20, 20, -2), some (20, 20, -1),
  some (24, 21, -20), some (81, -81, -14), some (133, -132, -45), some (177, -177, -43),
  some (30, -20, -16), some (76, -76, -5), some (42, -39, -14), some (-1852, 1788, 855),
  some (167, -167, -41), some (37, -33, -11), some (21, 19, -5), some (-320566, 319606, 66551),
  some (44, 8, -42), some (85, -82, -41), some (45, -43, -6), some (49, -41, -34),
  some (-87, 83, 43), some (-1687, 1675, 453), some (30, -22, -11), some (36, -32, -5),
  some (26, -11, -6), some (76, -76, -4), some (172, -172, -42), some (22, 18, -8),
  some (23, 16, -6), some (30, -21, -14), some (21, 19, -4), some (38, 23, -38),
  some (24, 18, -16), some (25, 10, -8), some (76, -76, -3), some (-543, 541, 96),
  some (63, -58, -37), some (27, -13, -12), some (76, -76, -2), some (76, -76, -1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block20 : blockChecks 5697 data20 = true := by decide +kernel

private def data21 : List (Option Triple) := [
  some (76, 1, -76), some (23, 23, -21), some (23, 19, -15), some (21, 19, -2),
  some (21, 19, -1), some (68, -62, -42), some (23, 18, -13), some (87, -87, -18),
  some (36, -32, -3), some (26, -11, -5), some (976, -954, -401), some (2217, -2202, -617),
  some (36, -32, -2), some (36, -32, -1), some (36, 1, -32), some (46, -44, -10),
  some (26, -9, -9), some (40, -37, -8), some (27, 12, -18), some (45, -43, -4),
  some (-69, 66, 35), some (53, 9, -52), some (78, -78, -10), some (29, -20, -10),
  some (55, -54, -8), some (26, -11, -4), some (21, 21, -14), some (36, 3, -32),
  some (45, -43, -3), some (23, 16, -4), some (31, -24, -10), some (273, -252, -166),
  some (45, -43, -2), some (45, -43, -1), some (26, -11, -3), some (89, -89, -19),
  some (22, 18, -7), some (25, 17, -17), some (26, -11, -2), some (26, -11, -1),
  some (26, 1, -11), some (-477, 420, 323), some (23, 16, -2), some (23, 16, -1),
  some (26, 2, -11), some (33, -27, -12), some (183, -147, -145), some (32, -26, -7),
  some (26, -10, -7), some (27, -14, -10), some (25, 11, -9), some (-176, 173, 58),
  some (47, -37, -35), some (26, 3, -11), some (34, -29, -8), some (36, 21, -35),
  some (28, -17, -11), some (39, 8, -36), some (26, 7, -12), some (26, 9, -13),
  some (31, -20, -19), some (77, -77, -7), some (35, -27, -21), some (38, -34, -13),
  some (60, -59, -16), some (-44, 41, 30), some (40, -37, -7), some (47, -45, -12),
  some (27, 17, -21), some (26, 4, -11), some (323, -307, -172), some (-118492, 117748, 31447),
  some (22, 18, -6), some (55, -54, -7), some (65, -64, -20), some (191, -190, -59),
  some (-32, 29, 28), some (193, -193, -46), some (25, 10, -6), some (79, -79, -11)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block21 : blockChecks 5777 data21 = true := by decide +kernel

private def data22 : List (Option Triple) := [
  some (26, -9, -8), some (88, -87, -31), some (30, -22, -10), some (32, -26, -6),
  some (26, -10, -6), some (-603, 596, 186), some (-82, 73, 54), some (33, -23, -21),
  some (31, -22, -16), some (24, 17, -14), some (76, 6, -76), some (777, -777, -122),
  some (-2566, 2563, 340), some (-78, 75, 37), some (26, 5, -11), some (-64, 61, 34),
  some (46, -44, -9), some (22, 18, -5), some (50, -41, -36), some (56, -55, -10),
  some (26, 17, -19), some (-2287, 2265, 688), some (40, -37, -6), some (25, 10, -5),
  some (29, -20, -9), some (52, -49, -24), none, some (33, 9, -28),
  some (32, -26, -5), some (26, -10, -5), some (-3564, 3562, 336), some (31, -24, -9),
  some (29, 8, -21), some (22, 18, -4), some (25, 11, -8), some (78, -72, -47),
  some (-737, 728, 234), some (80, -80, -12), some (27, -13, -11), some (25, 10, -4),
  some (660, -589, -439), some (-119, 116, 46), some (22, 18, -3), some (86, -86, -17),
  some (32, -26, -4), some (26, -10, -4), some (22, 18, -2), some (22, 18, -1),
  some (25, 10, -3), some (26, -9, -7), some (27, -14, -9), some (33, 22, -32),
  some (25, 10, -2), some (25, 10, -1), some (26, -10, -3), some (26, 16, -18),
  some (24, 23, -22), some (32, -26, -2), some (32, -26, -1), some (26, -10, -1),
  some (26, 1, -10), some (27, -12, -12), some (37, -32, -16), some (40, -37, -4),
  some (26, -8, -8), some (-36, 31, 31), some (-337, 334, 88), some (77, -77, -3),
  some (25, 20, -20), some (46, 17, -45), some (55, -54, -4), some (77, -77, -2),
  some (77, -77, -1), some (26, 3, -10), some (37, -33, -9), some (36, -31, -14),
  some (40, -37, -2), some (40, -37, -1), some (30, -21, -13), some (55, -54, -3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block22 : blockChecks 5857 data22 = true := by decide +kernel

private def data23 : List (Option Triple) := [
  some (46, -44, -8), some (130, -127, -57), some (40, 2, -37), some (55, -54, -2),
  some (55, -54, -1), some (26, -9, -6), some (33, -27, -11), some (78, -78, -8),
  some (29, -20, -8), some (26, 4, -10), some (1950, -1949, -284), some (40, 3, -37),
  some (29, 23, -28), some (30, 13, -24), some (29, -18, -14), some (31, -24, -8),
  some (62, 18, -62), some (23, 20, -16), some (45, -40, -25), some (79, -79, -10),
  some (34, -29, -4), some (4432, -4272, -2092), some (25, 13, -11), some (44, -40, -21),
  some (41, -38, -10), some (-3454, 2881, 2584), some (58, -57, -13), some (27, 13, -18),
  some (47, -45, -11), some (34, -29, -3), some (26, -9, -5), some (28, -16, -12),
  some (23, 17, -8), some (34, -29, -2), some (34, -29, -1), some (21, 21, -13),
  some (-31, 28, 28), some (-60, 58, 30), some (23, 19, -14), some (25, 11, -6),
  some (21, 20, -9), some (-92, 87, 48), some (48, -46, -13), some (22, 19, -10),
  some (-73, 70, 36), some (-58, 51, 41), some (26, -9, -4), some (38, -34, -12),
  some (85, -85, -16), some (46, -44, -7), some (-158, 151, 76), some (34, -27, -17),
  some (33, -26, -15), some (44, -41, -16), some (90, -90, -19), some (26, -9, -3),
  some (78, -78, -7), some (29, -20, -7), some (37, -33, -8), some (26, -9, -2),
  some (26, -9, -1), some (26, 1, -9), some (37, 18, -35), some (24, 15, -8),
  some (25, 11, -5), some (26, 2, -9), some (227, -227, -52), some (30, -22, -8),
  some (26, 13, -15), some (26, -8, -6), some (26, 6, -10), some (115, -112, -52),
  some (25, 22, -22), some (23, 22, -19), some (26, 3, -9), some (-2217, 2213, 353),
  some (31, 21, -29), some (28, -17, -9), some (80, -80, -11), some (29, 17, -24)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block23 : blockChecks 5937 data23 = true := by decide +kernel

private def data24 : List (Option Triple) := [
  some (25, 11, -4), some (23, 17, -7), some (26, -7, -7), some (27, -14, -7),
  some (56, -55, -8), some (46, -44, -6), some (-115, 113, 38), some (-1235, 1229, 283),
  some (40, 6, -37), some (25, 11, -3), some (26, 4, -9), some (63, -62, -18),
  some (78, -78, -6), some (25, 11, -2), some (25, 11, -1), some (26, 12, -14),
  some (-42, 40, 28), some (32, -25, -12), some (25, 12, -8), some (39, -35, -14),
  some (31, -24, -6), some (123153, -103993, -90582), some (27, -12, -11), some (34, 22, -33),
  some (21, 20, -8), some (41, -38, -9), some (33, -27, -10), some (37, -33, -7),
  some (30, 10, -23), some (80, -71, -54), some (26, -8, -4), some (23, 18, -11),
  some (24, 15, -7), some (31, -21, -17), some (34, -26, -19), some (26, 5, -9),
  some (30, -22, -7), some (78, -78, -5), some (29, -20, -5), some (26, -8, -3),
  some (26, 11, -13), some (32, 13, -27), some (25, 13, -10), some (26, -8, -2),
  some (26, -8, -1), some (31, -24, -5), some (46, -44, -4), some (43, -38, -23),
  some (47, -45, -10), some (26, 2, -8), some (-3781, 3696, 1521), some (42, -37, -22),
  some (62, -61, -17), some (78, -78, -4), some (29, -20, -4), some (46, -44, -3),
  some (87, -87, -17), some (82, -82, -13), some (26, 3, -8), some (46, -44, -2),
  some (46, -44, -1), some (31, -24, -4), some (78, -78, -3), some (29, -20, -3),
  some (27, -14, -5), some (-40, 36, 31), some (78, -78, -2), some (78, -78, -1),
  some (29, -20, -1), some (29, 1, -20), some (31, -24, -3), some (26, 6, -9),
  some (30, -22, -6), some (21, 20, -7), some (31, -24, -2), some (31, -24, -1),
  some (31, 1, -24), some (22, 22, -17), some (23, 17, -4), some (26, -7, -4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block24 : blockChecks 6017 data24 = true := by decide +kernel

private def data25 : List (Option Triple) := [
  some (27, -14, -4), some (97, -97, -22), some (29, 3, -20), some (57, -56, -10),
  some (79, -79, -8), some (24, 21, -19), some (50, -47, -22), some (23, 17, -3),
  some (26, -7, -3), some (27, -14, -3), some (58, -57, -12), some (23, 17, -2),
  some (23, 17, -1), some (26, -7, -1), some (27, -14, -1), some (27, 1, -14),
  some (43, 13, -41), some (30, -22, -5), some (26, 2, -7), some (26, -6, -5),
  some (-69, 61, 47), some (-147, 145, 43), some (27, 8, -15), some (25, 12, -6),
  some (37, -33, -4), some (31, 4, -24), some (48, -46, -12), some (26, 3, -7),
  some (22, 19, -8), some (24, 15, -4), some (28, -17, -7), some (-90, 83, 53),
  some (-81, 79, 33), some (37, -33, -3), some (56, -55, -5), some (26, -6, -4),
  some (33, -25, -17), some (37, -33, -2), some (37, -33, -1), some (89, -89, -18),
  some (26, 7, -9), some (25, 18, -17), some (24, 15, -2), some (24, 15, -1),
  some (26, -6, -3), some (211, -204, -101), some (30, -22, -2), some (30, -22, -1),
  some (26, -6, -2), some (26, -6, -1), some (56, -55, -4), some (23, 18, -10),
  some (32, -23, -17), some (79, -79, -7), some (21, 20, -5), some (26, 6, -8),
  some (38, 13, -35), some (-50, 48, 29), some (41, -38, -7), some (56, -55, -3),
  some (26, -5, -4), some (30, 3, -22), some (22, 20, -12), some (56, -55, -2),
  some (56, -55, -1), some (56, 1, -55), some (28, -17, -6), some (52, -47, -30),
  some (26, 5, -7), some (26, -5, -3), some (21, 20, -4), some (46, 6, -44),
  some (27, 18, -21), some (26, -5, -2), some (26, -5, -1), some (26, 1, -5),
  some (26, -4, -4), some (25, 12, -2), some (25, 12, -1), some (21, 20, -3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block25 : blockChecks 6097 data25 = true := by decide +kernel

private def data26 : List (Option Triple) := [
  some (47, -44, -19), some (23, 23, -20), some (24, 17, -12), some (21, 20, -2),
  some (21, 20, -1), some (26, -4, -3), some (31, 6, -24), some (48, -45, -20),
  some (26, 3, -5), some (26, -4, -2), some (26, -4, -1), some (26, 1, -4),
  some (27, -13, -7), some (24, 18, -14), some (26, -3, -3), some (26, 2, -4),
  some (28, -15, -12), some (-113, 93, 85), some (26, -3, -2), some (26, -3, -1),
  some (26, 1, -3), some (31, -19, -19), some (26, -2, -2), some (26, -2, -1),
  some (26, -1, -1), some (26, 1, -1), some (-517, 515, 93), some (28, -17, -4),
  some (26, 2, -2), some (26, 2, -1), some (56, -54, -21), some (-311772, 310324, 74888),
  some (63, -57, -39), some (26, 3, -3), some (79, -79, -5), some (65, -64, -19),
  some (28, -17, -3), some (26, 3, -2), some (26, 3, -1), some (41, -38, -5),
  some (28, -17, -2), some (28, -17, -1), some (28, 1, -17), some (27, -12, -9),
  some (82, -69, -61), some (-144, 136, 75), some (28, 2, -17), some (63, -56, -41),
  some (27, -13, -6), some (26, 4, -3), some (79, -79, -4), some (58, -57, -11),
  some (23, 18, -9), some (26, 4, -2), some (26, 4, -1), some (41, -38, -4),
  some (-3013, 2953, 1163), some (44, -37, -28), some (22, 19, -5), some (79, -79, -3),
  some (26, 6, -6), some (48, -43, -27), some (83, -83, -13), some (79, -79, -2),
  some (79, -79, -1), some (26, 5, -4), some (68, -67, -21), some (48, -46, -11),
  some (41, -38, -2), some (41, -38, -1), some (41, 1, -38), some (88, -88, -17),
  some (34, -28, -12), some (27, -13, -5), some (26, 5, -3), some (56, 6, -55),
  some (25, 13, -7), some (32, 14, -27), some (26, 5, -2), some (26, 5, -1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block26 : blockChecks 6177 data26 = true := by decide +kernel

private def data27 : List (Option Triple) := [
  some (-109, 106, 44), some (-1012, 973, 482), some (47, -45, -7), some (22, 19, -3),
  some (-94, 92, 35), some (26, 6, -5), some (506, -494, -214), some (22, 19, -2),
  some (22, 19, -1), some (27, -13, -4), some (81, -78, -39), some (199, -192, -97),
  some (37, 24, -37), some (28, -16, -9), some (79, 4, -79), some (-207, 203, 73),
  some (33, -27, -6), some (24, 20, -17), some (27, -13, -3), some (81, -81, -10),
  some (-868, 866, 131), some (26, 6, -4), some (27, -13, -2), some (27, -13, -1),
  some (42, -39, -10), some (26, 9, -9), some (-42, 37, 33), some (27, -12, -8),
  some (27, 2, -13), some (26, 7, -6), some (26, 6, -3), some (23, 19, -12),
  some (25, 13, -6), some (53, -50, -24), some (26, 6, -2), some (26, 6, -1),
  some (23, 18, -8), some (57, -56, -7), some (47, -45, -6), some (31, 8, -24),
  some (32, -24, -14), some (33, -27, -5), some (59, -57, -23), some (35, -30, -6),
  some (26, 10, -10), some (-3434, 3426, 627), some (-122, 113, 70), some (-145, 139, 68),
  some (24, 16, -7), some (29, -19, -8), some (-39, 35, 31), some (-152, 148, 60),
  some (80, -80, -7), some (27, 4, -13), some (26, 7, -5), none,
  some (54, -42, -42), some (33, -27, -4), some (27, 8, -14), some (36, 22, -35),
  some (63, -62, -17), some (176, -164, -104), some (-57, 55, 30), some (47, -45, -5),
  some (37, -28, -24), some (26, 11, -11), some (33, -27, -3), some (31, 18, -27),
  some (35, -30, -5), some (55, 10, -54), some (33, -27, -2), some (33, -27, -1),
  some (87, -87, -16), some (25, 13, -4), some (30, -19, -15), some (53, 13, -52),
  some (27, -12, -7), some (28, -16, -8), some (30, -20, -13), some (26, 7, -3)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block27 : blockChecks 6257 data27 = true := by decide +kernel

private def data28 : List (Option Triple) := [
  some (21, 21, -10), some (-151, 148, 53), some (25, 13, -3), some (26, 7, -2),
  some (26, 7, -1), some (23, 18, -7), some (25, 13, -2), some (25, 13, -1),
  some (47, -45, -3), some (26, 9, -8), some (-44, 37, 36), some (33, -22, -21),
  some (47, -45, -2), some (47, -45, -1), some (42, -36, -24), some (767, -629, -589),
  some (-182, 149, 138), some (35, -30, -2), some (35, -30, -1), some (109, -109, -26),
  some (81, -81, -9), some (28, 7, -17), some (24, 18, -13), some (27, -10, -10),
  some (56, -53, -26), some (42, -39, -9), some (-247, 222, 158), some (-62, 59, 34),
  some (56, 8, -55), some (24, 16, -5), some (-47279, 47220, 7296), some (-57, 54, 33),
  some (27, -12, -6), some (80, -80, -5), some (57, -56, -4), some (76, -69, -48),
  some (-197, 190, 88), some (47, -42, -26), some (26, 8, -5), some (40, -33, -24),
  some (35, -29, -14), some (23, 18, -6), some (46, -42, -22), some (57, -56, -3),
  some (30, -21, -9), some (24, 16, -4), some (28, -16, -7), some (57, -56, -2),
  some (57, -56, -1), some (80, -80, -4), some (31, 16, -26), some (43, -40, -12),
  some (28, -14, -12), some (57, 2, -56), some (24, 16, -3), some (41, -34, -25),
  some (-19102, 18684, 7643), some (27, -12, -5), some (24, 16, -2), some (24, 16, -1),
  some (26, 14, -14), some (-14157, 14142, 2033), some (80, -80, -2), some (80, -80, -1),
  some (27, 22, -24), some (341, -334, -140), some (23, 18, -5), some (26, 8, -2),
  some (26, 8, -1), some (84, -84, -13), some (-110504, 107937, 45116), some (49, -47, -12),
  some (58, -57, -9), some (27, -12, -4), some (44, -41, -14), some (-17987, 16063, 11873),
  some (28, 24, -27), some (28, -15, -10), some (82, -75, -51), some (29, -19, -5)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block28 : blockChecks 6337 data28 = true := by decide +kernel

private def data29 : List (Option Triple) := [
  some (31, -23, -9), some (21, 21, -9), some (27, -12, -3), some (27, 7, -13),
  some (81, -81, -8), some (26, 11, -10), some (27, -12, -2), some (27, -12, -1),
  some (48, -46, -9), some (42, -39, -8), some (55, -49, -34), some (23, 18, -3),
  some (27, 2, -12), some (30, -18, -16), some (26, 9, -6), some (23, 18, -2),
  some (23, 18, -1), some (47, 18, -46), some (38, -34, -6), some (-101, 91, 64),
  some (33, 23, -32), some (27, 3, -12), some (82, -82, -10), some (80, -79, -27),
  some (29, -19, -3), some (-34, 31, 29), some (39, 18, -37), some (28, -16, -5),
  some (29, -19, -2), some (29, -19, -1), some (29, 1, -19), some (258, -258, -57),
  some (32, -25, -7), some (31, -20, -17), some (29, 2, -19), some (61, -58, -29),
  some (-303942, 298794, 111933), some (27, -11, -7), some (31, -22, -13), some (26, 9, -5),
  some (26, 16, -16), some (228, -228, -52), some (345, -343, -102), some (28, -16, -4),
  some (22, 20, -9), some (46, 10, -44), some (30, -17, -17), some (-398, 318, 312),
  some (-185, 182, 60), some (36, -31, -10), some (-10519, 10431, 3059), some (33, 7, -27),
  some (28, -16, -3), some (81, -81, -7), some (46, -41, -25), some (26, 9, -4),
  some (28, -16, -2), some (28, -16, -1), some (42, -39, -7), some (38, -34, -4),
  some (31, 10, -24), some (61, -59, -24), some (30, -20, -12), some (25, 15, -10),
  some (26, 9, -3), some (21, 21, -8), some (43, 20, -42), some (27, 8, -13),
  some (26, 9, -2), some (26, 9, -1), some (51, -49, -15), some (28, 3, -16),
  some (38, -34, -2), some (38, -34, -1), some (25, 17, -14), some (104, -104, -24),
  some (784, -782, -177), some (30, -21, -7), some (26, 10, -7), some (29, -16, -14)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block29 : blockChecks 6417 data29 = true := by decide +kernel

private def data30 : List (Option Triple) := [
  some (31, 22, -29), some (33, -26, -12), some (25, 19, -17), some (32, -20, -20),
  some (47, -44, -18), some (61, -60, -14), some (26, 11, -9), some (83, -83, -11),
  some (27, -10, -8), some (81, -81, -6), some (1086, -1084, -220), some (90, -82, -57),
  some (23, 19, -10), some (32, -25, -5), some (42, -39, -6), some (28, 18, -22),
  some (28, 23, -26), some (26, 13, -12), some (27, -11, -5), some (134, -134, -33),
  some (-98, 91, 56), some (80, -72, -52), some (277, -277, -60), some (82, -82, -9),
  some (543, -539, -164), some (58, -57, -7), some (-127, 124, 48), some (252, -252, -56),
  some (22, 20, -8), some (32, -25, -4), some (30, -19, -14), some (53, 14, -52),
  some (49, -47, -11), some (30, -21, -6), some (27, -11, -4), some (33, 8, -27),
  some (47, 23, -47), some (74, -72, -31), some (32, -25, -3), some (42, -39, -5),
  some (29, 6, -19), some (48, -46, -7), some (32, -25, -2), some (32, -25, -1),
  some (32, 1, -25), some (37, 16, -34), some (8863, -7373, -6662), some (27, -11, -2),
  some (27, -11, -1), some (27, 1, -11), some (81, -81, -4), some (43, -38, -22),
  some (107, -107, -25), some (27, 2, -11), some (34, -28, -9), some (42, -39, -4),
  some (29, -17, -12), some (27, -10, -7), some (30, -21, -5), some (81, -81, -3),
  some (66, -54, -50), some (58, -57, -6), some (28, -15, -8), some (81, -81, -2),
  some (81, -81, -1), some (26, 19, -19), some (-98452, 96238, 39772), some (27, 7, -12),
  some (42, -39, -2), some (42, -39, -1), some (21, 21, -6), some (113, -113, -27),
  some (64, -63, -17), some (39, -35, -10), some (30, -21, -4), some (26, 10, -4),
  some (63, -62, -16), some (48, -46, -6), some (27, 4, -11), some (406, -390, -201)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block30 : blockChecks 6497 data30 = true := by decide +kernel

private def data31 : List (Option Triple) := [
  some (86, -86, -14), some (81, -69, -59), some (28, 12, -18), some (30, -21, -3),
  some (26, 10, -3), some (-93265, 93031, 18236), some (58, -57, -5), some (30, -21, -2),
  some (30, -21, -1), some (26, 10, -1), some (41, 17, -39), some (-56, 53, 33),
  some (-66, 63, 35), some (27, -10, -6), some (31, -23, -5), some (21, 21, -5),
  some (68, -57, -50), some (24, 17, -7), some (32, 5, -25), some (32, 20, -29),
  some (51, 16, -50), some (31, 11, -24), some (58, -57, -4), some (30, -20, -11),
  some (26, 20, -20), some (43, -32, -32), some (28, 10, -17), some (83, -83, -10),
  some (117, -116, -40), some (27, 17, -19), some (31, -23, -4), some (58, -57, -3),
  some (43, -40, -10), some (22, 20, -6), some (36, -31, -8), some (58, -57, -2),
  some (58, -57, -1), some (33, -25, -15), some (48, -46, -4), some (31, -23, -3),
  some (21, 21, -3), some (53, -51, -17), some (33, -26, -11), some (31, -23, -2),
  some (31, -23, -1), some (21, 21, -1), some (23, 22, -17), some (48, -46, -3),
  some (25, 15, -8), some (31, 2, -23), some (30, 16, -24), some (48, -46, -2),
  some (48, -46, -1), some (24, 17, -6), some (27, -10, -4), some (-283, 246, 196),
  some (82, -82, -7), some (63, -61, -25), some (22, 20, -5), some (27, 6, -11),
  some (-94, 86, 57), some (-42, 38, 32), some (162, -161, -52), some (27, -10, -3),
  some (59, -58, -9), some (26, 21, -21), some (68, -67, -20), some (27, -10, -2),
  some (27, -10, -1), some (27, 1, -10), some (26, 12, -9), some (548, -537, -220),
  some (-51, 43, 40), some (27, -8, -8), some (22, 20, -4), some (26, 11, -6),
  some (37, -32, -12), some (23, 19, -8), some (24, 17, -5), some (111, -91, -86)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block31 : blockChecks 6577 data31 = true := by decide +kernel

private def data32 : List (Option Triple) := [
  some (42, 6, -39), some (-363, 318, 248), some (27, 3, -10), some (22, 20, -3),
  some (-89, 85, 44), some (1303556, -1245154, -657766), some (103, -97, -58), some (22, 20, -2),
  some (22, 20, -1), some (-70, 66, 39), some (56, 11, -55), some (58, 5, -57),
  some (28, -15, -5), some (40, -35, -18), some (24, 17, -4), some (-127, 113, 83),
  some (81, -79, -34), some (25, 15, -7), some (27, 4, -10), some (34, -25, -19),
  some (26, 11, -5), some (28, 8, -16), some (29, -18, -7), some (24, 17, -3),
  some (89, -89, -16), some (26, 16, -15), some (51, -49, -14), some (24, 17, -2),
  some (24, 17, -1), some (46, -43, -16), some (2341, -2299, -886), some (23, 20, -12),
  some (100, -100, -22), some (43, -40, -9), some (28, -14, -9), some (2918146, -2853980, -1170454),
  some (26, 11, -4), some (28, -15, -3), some (35, 15, -31), some (27, -9, -5),
  some (93, -92, -32), some (28, -15, -2), some (28, -15, -1), some (34, -28, -6),
  some (105, -105, -24), some (26, 11, -3), some (23, 19, -7), some (28, 2, -15),
  some (59, -58, -8), some (26, 11, -2), some (26, 11, -1), some (-94, 91, 41),
  some (27, 9, -12), some (82, -82, -4), some (26, 12, -8), some (27, -9, -4),
  some (28, 3, -15), some (62, 20, -62), some (29, -18, -6), some (206, -206, -48),
  some (-198, 196, 51), some (73, -72, -23), some (82, -82, -3), some (31, -22, -11),
  some (27, -9, -3), some (-319, 316, 85), some (82, -82, -2), some (82, -82, -1),
  some (27, -9, -2), some (27, -9, -1), some (27, 1, -9), some (229, -227, -77),
  some (88, -88, -15), some (26, 23, -23), some (27, 2, -9), some (-67, 58, 48),
  some (68, 18, -68), some (27, 13, -15), some (25, 15, -5), some (27, 6, -10)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block32 : blockChecks 6657 data32 = true := by decide +kernel

private def data33 : List (Option Triple) := [
  some (36, -31, -4), some (82, 3, -82), some (23, 19, -6), some (29, -18, -5),
  some (34, -28, -4), some (31, 12, -24), some (143, -122, -105), some (32, 8, -25),
  some (131, -131, -32), some (36, -31, -3), some (79, 11, -79), some (27, -7, -7),
  some (83, -83, -8), some (36, -31, -2), some (36, -31, -1), some (36, 1, -31),
  some (-32, 30, 28), some (34, -28, -2), some (34, -28, -1), some (29, -18, -4),
  some (-990, 986, 206), some (88, -87, -30), some (28, 9, -16), some (25, 15, -3),
  some (27, 12, -14), some (-259, 241, 147), some (173, -151, -122), some (25, 15, -2),
  some (25, 15, -1), some (424, -421, -129), some (86, -84, -36), some (-215, 203, 113),
  some (29, -18, -2), some (29, -18, -1), some (84, -84, -10), some (396, -329, -300),
  some (-62, 58, 37), some (49, -47, -8), some (29, 2, -18), some (27, -8, -4),
  some (75, -74, -24), some (46, -39, -29), some (28, -13, -10), some (23, 19, -4),
  some (30, -20, -9), some (-239, 201, 175), some (59, -57, -22), some (27, -7, -6),
  some (27, -8, -3), some (27, 11, -13), some (131, -114, -93), some (60, -47, -47),
  some (27, -8, -2), some (27, -8, -1), some (27, 1, -8), some (139, -139, -34),
  some (23, 19, -2), some (23, 19, -1), some (27, 2, -8), some (26, 12, -6),
  some (31, 21, -28), some (83, -83, -7), some (395, -395, -77), some (39, -35, -6),
  some (57, -54, -26), some (41, -36, -19), some (43, -40, -7), some (28, -14, -7),
  some (24, 18, -9), some (36, -28, -20), some (2206, -1956, -1484), some (1609, -1312, -1242),
  some (27, -7, -5), some (33, -25, -14), some (35, -29, -11), some (-454, 381, 335),
  some (39, -32, -22), some (26, 18, -17), some (59, -58, -5), some (26, 13, -9)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block33 : blockChecks 6737 data33 = true := by decide +kernel

private def data34 : List (Option Triple) := [
  some (27, 6, -9), some (38, -32, -18), some (53, -50, -23), some (27, -6, -6),
  some (26, 12, -5), some (-134, 114, 96), some (49, -47, -7), some (47, -43, -22),
  some (27, -7, -4), some (32, -23, -14), some (-43, 36, 36), some (1349, -1342, -352),
  some (-103, 100, 43), some (27, 9, -11), some (59, -58, -4), some (36, -30, -14),
  some (48, 8, -46), some (27, -7, -3), some (-101, 92, 62), some (44, 24, -44),
  some (26, 12, -4), some (27, -7, -2), some (27, -7, -1), some (59, -58, -3),
  some (39, -35, -4), some (36, 6, -31), some (1073, -1030, -527), some (59, -58, -2),
  some (59, -58, -1), some (26, 12, -3), some (-965, 861, 636), some (-252, 249, 73),
  some (27, 8, -10), some (26, 12, -2), some (26, 12, -1), some (84, -84, -9),
  some (27, 3, -7), some (39, -35, -2), some (39, -35, -1), some (41, -33, -26),
  some (1876, -1858, -584), some (-567, 563, 142), some (83, -83, -5), some (28, -13, -9),
  some (27, -6, -4), some (-461, 456, 136), some (23, 23, -18), some (43, -40, -5),
  some (28, -14, -5), some (27, 7, -9), some (-918, 916, 136), some (28, 12, -17),
  some (27, 4, -7), some (27, -6, -3), some (63, -54, -44), some (453, -452, -107),
  some (28, 19, -22), some (27, -6, -2), some (27, -6, -1), some (27, 1, -6),
  some (60, -59, -9), some (26, 16, -14), some (23, 22, -16), some (43, -40, -4),
  some (28, -14, -4), some (-458, 456, 86), some (-62, 55, 43), some (83, -83, -3),
  some (32, 24, -31), some (27, -5, -4), some (89, -84, -49), some (83, -83, -2),
  some (83, -83, -1), some (28, -14, -3), some (34, -24, -20), some (-19569, 17946, 11965),
  some (43, -40, -2), some (43, -40, -1), some (28, -14, -1), some (31, -21, -13)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block34 : blockChecks 6817 data34 = true := by decide +kernel

private def data35 : List (Option Triple) := [
  some (-399, 389, 161), some (152, -152, -37), some (27, -5, -2), some (27, -5, -1),
  some (27, 1, -5), some (27, -4, -4), some (28, 8, -15), some (29, 13, -20),
  some (27, 2, -5), some (89, -89, -15), some (86, -85, -29), some (48, -37, -36),
  some (49, -47, -3), some (29, 7, -18), some (27, -4, -3), some (32, -24, -9),
  some (49, -47, -2), some (49, -47, -1), some (27, -4, -2), some (27, -4, -1),
  some (27, 1, -4), some (24, 18, -7), some (29, -17, -8), some (27, -3, -3),
  some (27, 2, -4), some (21696, -21695, -1414), some (28, -12, -10), some (27, -3, -2),
  some (27, -3, -1), some (27, 1, -3), some (121, -121, -29), some (27, -2, -2),
  some (27, -2, -1), some (27, -1, -1), some (27, 1, -1), some (62, -59, -29),
  some (54, -52, -17), some (27, 2, -2), some (27, 2, -1), some (61, -60, -11),
  some (-84, 79, 46), some (-15581, 15578, 1133), some (27, 3, -3), some (85, -85, -10),
  some (60, -59, -8), some (-164, 162, 46), some (27, 3, -2), some (27, 3, -1),
  some (44, -41, -10), some (27, 4, -4), some (-129, 116, 82), some (188, -187, -58),
  some (33, -26, -6), some (28, 5, -14), some (24, 20, -14), some (29, 11, -19),
  some (28, 18, -21), some (24, 18, -6), some (27, 4, -3), some (94, -88, -54),
  some (-1183, 1181, 161), some (93, -80, -67), some (27, 4, -2), some (27, 4, -1),
  some (30, -19, -11), some (26, 20, -19), some (30, 13, -22), some (35, 19, -32),
  some (26, 13, -6), some (27, 6, -6), some (1673, -1477, -1137), some (29, -17, -7),
  some (38, 25, -38), some (30, 10, -21), some (30, -20, -4), some (74, 16, -74),
  some (28, -13, -7), some (33, -26, -5), some (30, -16, -16), some (32, -24, -8)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block35 : blockChecks 6897 data35 = true := by decide +kernel

private def data36 : List (Option Triple) := [
  some (1202, -1199, -259), some (34, -27, -12), some (24, 18, -5), some (30, -20, -3),
  some (38, -29, -24), some (36, -25, -24), some (48, 19, -47), some (30, -20, -2),
  some (30, -20, -1), some (52, -50, -14), some (4878, -4717, -2237), some (71, -69, -29),
  some (43, -38, -21), some (33, -26, -4), some (27, 6, -5), some (35, -29, -9),
  some (108, -102, -60), some (27, 8, -8), some (24, 18, -4), some (51, -49, -12),
  some (-8504, 8460, 2101), some (58, 10, -57), some (33, -26, -3), some (34, -25, -18),
  some (84, -84, -6), some (-133, 116, 91), some (33, -26, -2), some (33, -26, -1),
  some (33, 1, -26), some (26, 13, -4), some (27, 6, -4), some (24, 18, -2),
  some (24, 18, -1), some (74, -73, -23), some (27, 9, -9), some (26, 14, -9),
  some (33, 24, -32), some (31, -22, -7), some (26, 13, -3), some (27, 6, -3),
  some (84786, -84641, -14649), some (33, 3, -26), some (26, 13, -2), some (26, 13, -1),
  some (27, 6, -1), some (-1404, 1186, 1030), some (-126, 123, 48), some (115, -115, -27),
  some (32, -24, -7), some (84, -84, -5), some (-1779, 1771, 404), some (89, -87, -37),
  some (29, -17, -5), some (29, -16, -10), some (-166, 157, 86), some (61, 21, -61),
  some (-355, 353, 73), some (28, -13, -5), some (28, 7, -14), some (61, -60, -10),
  some (28, 13, -17), some (28, 25, -27), some (283, -255, -185), some (27, 7, -5),
  some (91, -91, -16), some (84, -84, -4), some (27, 8, -7), some (28, -11, -10),
  some (29, -17, -4), some (47, -44, -16), some (26, 16, -13), some (-177, 175, 48),
  some (30, 22, -27), some (28, -13, -4), some (84, -84, -3), some (-59, 57, 31),
  some (-75, 73, 33), some (29, -17, -3), some (84, -84, -2), some (84, -84, -1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block36 : blockChecks 6977 data36 = true := by decide +kernel

private def data37 : List (Option Triple) := [
  some (84, 1, -84), some (29, -17, -2), some (29, -17, -1), some (29, 1, -17),
  some (32, -24, -6), some (-74, 71, 37), some (28, -13, -2), some (28, -13, -1),
  some (27, 7, -3), some (-146, 141, 64), some (60, -59, -4), some (37, -32, -7),
  some (27, 7, -2), some (27, 7, -1), some (71, -70, -21), some (-59, 56, 34),
  some (38, -33, -12), some (27, 12, -12), some (31, -22, -5), some (60, -59, -3),
  some (76, -75, -24), some (28, 3, -13), some (27, 8, -6), some (60, -59, -2),
  some (60, -59, -1), some (60, 1, -59), some (-67047, 63453, 35805), some (22, 22, -12),
  some (85, -85, -8), some (32, -24, -5), some (-1159, 1156, 200), some (-247, 243, 82),
  some (29, 4, -17), some (44, -41, -8), some (31, -22, -4), some (22, 21, -4),
  some (102, -102, -22), some (88, -88, -13), some (33, 6, -26), some (29, 12, -19),
  some (-64, 61, 35), some (43, 8, -40), some (34, -27, -11), some (31, -22, -3),
  some (22, 21, -3), some (32, -24, -4), some (23, 20, -7), some (31, -22, -2),
  some (31, -22, -1), some (22, 21, -1), some (46, -43, -14), some (-1060912, 1060623, 99064),
  some (41, -37, -12), some (31, 2, -22), some (32, -24, -3), some (53, -47, -32),
  some (78, -77, -25), some (50, -48, -7), some (32, -24, -2), some (32, -24, -1),
  some (28, -12, -7), some (49, 8, -47), some (28, 5, -13), some (27, 8, -4),
  some (32, 2, -24), some (71, -64, -45), some (33, -25, -12), some (27, 9, -7),
  some (26, 14, -7), some (27, 14, -14), some (31, -20, -14), some (25, 18, -12),
  some (27, 8, -3), some (100, -100, -21), some (177, -158, -119), some (12480, -12374, -3674),
  some (27, 8, -2), some (27, 8, -1), some (31, -18, -17), some (36, 10, -31)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block37 : blockChecks 7057 data37 = true := by decide +kernel

private def data38 : List (Option Triple) := [
  some (38, 23, -37), some (28, 23, -25), some (23, 20, -6), some (30, -17, -14),
  some (35, -29, -6), some (30, -19, -9), some (169, -167, -62), some (28, -10, -10),
  some (37, -32, -4), some (45, -41, -19), some (33, 13, -27), some (111, -104, -64),
  some (49, -42, -31), some (50, -48, -6), some (27, 11, -10), some (23, 23, -17),
  some (28, -12, -6), some (37, -32, -3), some (29, -15, -11), some (26, 15, -10),
  some (26153, -26057, -5832), some (37, -32, -2), some (37, -32, -1), some (27, 9, -6),
  some (26, 14, -6), some (31, 26, -31), some (63, -62, -13), some (23, 20, -5),
  some (144, -140, -66), some (35, -29, -5), some (26, 17, -14), some (273, -218, -217),
  some (28, 15, -18), some (85, -85, -6), some (32, 5, -24), some (61, -51, -44),
  some (37, 3, -32), some (35, 13, -30), some (50, -48, -5), some (25, 19, -14),
  some (436, -415, -229), some (28, -12, -5), some (43, 9, -40), some (23, 20, -4),
  some (61, -60, -8), some (35, -29, -4), some (198, -187, -110), some (87, -87, -11),
  some (27, 9, -5), some (26, 14, -5), some (196, -163, -149), some (58, -48, -42),
  some (23, 20, -3), some (33, -24, -15), some (35, -29, -3), some (86, -86, -9),
  some (23, 20, -2), some (23, 20, -1), some (35, -29, -2), some (35, -29, -1),
  some (35, 1, -29), some (5054, -4757, -2782), some (34, -27, -10), some (50, -48, -3),
  some (27, 9, -4), some (26, 14, -4), some (28, -12, -3), some (50, -48, -2),
  some (50, -48, -1), some (30, -19, -8), some (28, -12, -2), some (28, -12, -1),
  some (28, 1, -12), some (27, 9, -3), some (26, 14, -3), some (-519, 491, 274),
  some (28, 2, -12), some (27, 9, -2), some (27, 9, -1), some (26, 14, -1)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block38 : blockChecks 7137 data38 = true := by decide +kernel

private def data39 : List (Option Triple) := [
  some (51, -49, -10), some (-189, 186, 61), some (25, 17, -7), some (85, -85, -3),
  some (54, 16, -53), some (28, 3, -12), some (1778, -1727, -783), some (85, -85, -2),
  some (85, -85, -1), some (35, 4, -29), some (-313, 286, 191), some (443860, -443827, -27187),
  some (44, -41, -2), some (44, -41, -1), some (119, -119, -28), some (27, 11, -9),
  some (28, 14, -17), some (-332, 330, 70), some (37, -30, -18), some (61, -58, -28),
  some (26, 15, -9), some (28, -11, -7), some (34, 18, -30), some (95, -95, -18),
  some (30, 21, -26), some (-11608, 10096, 8116), some (27, 13, -12), some (33, -25, -11),
  some (49, -46, -18), some (64, -63, -14), some (-4434, 3667, 3356), some (-262, 218, 195),
  some (25, 18, -11), some (23, 21, -11), some (87, -86, -29), some (36, -29, -16),
  some (-44111, 44108, 2268), some (55, -53, -17), some (25, 17, -6), some (86, -86, -8),
  some (36, 11, -31), some (149, -132, -102), some (-37, 35, 29), some (29, -16, -6),
  some (31, -21, -10), some (-194, 191, 62), some (28, 5, -12), some (24, 20, -12),
  some (29, 13, -19), some (61, -60, -6), some (-163, 161, 46), some (28, 8, -13),
  some (484, -388, -382), some (42, -37, -19), some (89, -89, -13), some (100, -99, -34),
  some (28, 20, -22), some (28, -11, -6), some (35, -24, -22), some (46, -43, -13),
  some (151, -150, -49), some (68, -65, -32), some (24, 19, -7), some (25, 17, -5),
  some (90, -90, -14), some (-108, 96, 71), some (-2785, 2748, 938), some (87, -87, -10),
  some (29, -16, -5), some (26, 20, -18), some (35, 6, -29), some (-396, 393, 98),
  some (28, -10, -8), some (39, -31, -23), some (61, -60, -5), some (31, -19, -15),
  some (28, 13, -16), some (38, -33, -10), some (27, 12, -10), some (25, 17, -4)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block39 : blockChecks 7217 data39 = true := by decide +kernel

private def data40 : List (Option Triple) := [
  some (46, -35, -34), some (51, -49, -9), some (28, -11, -5), some (23, 22, -14),
  some (29, -16, -4), some (-155, 151, 61), some (53, -50, -22), some (-80, 64, 63),
  some (25, 17, -3), some (28, -9, -9), some (61, -60, -4), some (-1200, 1183, 408),
  some (25, 17, -2), some (25, 17, -1), some (106, -101, -56), some (26, 16, -11),
  some (1064, -1062, -217), some (29, -16, -2), some (29, -16, -1), some (61, -60, -3),
  some (46, 15, -44), some (-385339567, 385339565, 763723), some (1368, -1368, -178), some (61, -60, -2),
  some (61, -60, -1), some (61, 1, -60), some (400, -392, -162), some (28, -11, -3),
  some (29, 15, -20), some (65, -61, -34), some (-134, 111, 100), some (28, -11, -2),
  some (28, -11, -1), some (41, -37, -10), some (99, -99, -20), some (30, -19, -4),
  some (-75, 68, 48), some (28, 2, -11), some (-48, 44, 34), some (29, -15, -9),
  some (91, -84, -55), some (28, -10, -7), some (-47, 45, 30), some (24, 19, -5),
  some (30, -19, -3), some (31, -21, -9), some (28, 3, -11), some (34, -27, -8),
  some (30, -19, -2), some (30, -19, -1), some (30, 1, -19), some (28, 7, -12),
  some (25, 18, -10), some (26, 15, -7), some (29, -14, -11), some (141, -141, -34),
  some (28, 18, -20), some (29, 23, -26), some (72, -71, -21), some (24, 19, -4),
  some (72, -69, -34), some (-210, 208, 53), some (88, -88, -11), some (32, -23, -10),
  some (62, -61, -9), some (51, -49, -8), some (38, -32, -16), some (27, 13, -11),
  some (24, 19, -3), some (86, -86, -5), some (-159, 156, 55), some (-557, 478, 397),
  some (24, 19, -2), some (24, 19, -1), some (27, 21, -21), some (19146, -18381, -9319),
  some (78, -76, -32), some (28, -10, -6), some (38, -33, -9), some (27, 12, -9)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block40 : blockChecks 7297 data40 = true := by decide +kernel

private def data41 : List (Option Triple) := [
  some (221, -219, -75), some (418, -402, -205), some (25, 23, -20), some (25, 20, -15),
  some (27, 11, -6), some (86, -86, -4), some (48, 20, -47), some (28, 5, -11),
  some (30, -18, -10), some (26, 15, -6), some (116, -99, -85), some (669, -622, -392),
  some (43, -38, -20), some (28, 17, -19), some (86, -86, -3), some (24, 21, -14),
  some (34, -27, -7), some (81, -77, -42), some (86, -86, -2), some (86, -86, -1),
  some (86, 1, -86), some (33, 23, -31), some (28, -10, -5), some (29, -15, -8),
  some (28, 11, -14), some (26, 25, -24), some (26, 21, -19), some (30, 13, -21),
  some (34, 12, -28), some (27, 11, -5), some (64, 21, -64), some (23, 23, -16),
  some (93, -93, -16), some (75, 17, -75), some (26, 15, -5), some (26, 16, -10),
  some (-82, 67, 63), some (54, -52, -15), some (28, -10, -4), some (-409, 407, 80),
  some (-1458, 1451, 336), some (1088, -1080, -317), some (28, -9, -7), some (52, -50, -11),
  some (111, -111, -25), some (27, 11, -4), some (57, -52, -32), some (28, -10, -3),
  some (62, -61, -8), some (57, -54, -25), some (26, 15, -4), some (28, -10, -2),
  some (28, -10, -1), some (25, 18, -9), some (27, 11, -3), some (71, -58, -54),
  some (33, -22, -18), some (45, -42, -8), some (27, 11, -2), some (27, 11, -1),
  some (30, 6, -19), some (-72, 68, 40), some (38, -33, -8), some (26, 15, -2),
  some (26, 15, -1), some (-154, 151, 54), some (28, 3, -10), some (29, 10, -17),
  some (30, 17, -23), some (46, -40, -26), some (51, -49, -6), some (48, 13, -46),
  some (29, -15, -7), some (22, 22, -8), some (29, -14, -10), some (46, 21, -45),
  some (30, -17, -12), some (34, -27, -5), some (28, -9, -6), some (-56, 52, 36)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block41 : blockChecks 7377 data41 = true := by decide +kernel

private def data42 : List (Option Triple) := [
  some (56062, -56059, -3354), some (28, 15, -17), some (88, -88, -10), some (56, 23, -56),
  some (29, 14, -19), some (91, -91, -14), some (68, -62, -41), some (27, 13, -10),
  some (224, -220, -90), some (30, -18, -9), some (47, -44, -14), some (-17637, 16227, 10663),
  some (28, 7, -11), some (34, -27, -4), some (71, -70, -20), some (51, -49, -5),
  some (61, -54, -39), some (62, -61, -7), some (41, -37, -8), some (45, -39, -25),
  some (36, -29, -15), some (87, -87, -7), some (34, -27, -3), some (28, -9, -5),
  some (44, -39, -21), some (121, -119, -48), some (34, -27, -2), some (34, -27, -1),
  some (29, -15, -6), some (30, 7, -19), some (86, 6, -86), some (51, -49, -4),
  some (27, 12, -7), some (31, 10, -22), some (31, -21, -6), some (106, -104, -43),
  some (26, 16, -9), some (25, 18, -8), some (23, 21, -8), some (28, -9, -4),
  some (51, -49, -3), some (34, 3, -27), some (22, 22, -7), some (-55, 53, 31),
  some (51, -49, -2), some (51, -49, -1), some (51, 1, -49), some (42, -38, -12),
  some (28, -9, -3), some (27, 24, -24), some (51, 2, -49), some (177, -177, -42),
  some (28, -9, -2), some (28, -9, -1), some (36, -30, -8), some (1608, -1522, -862),
  some (90, -87, -42), some (87, -87, -6), some (28, 2, -9), some (31, -21, -5),
  some (791, -735, -464), some (28, 13, -15), some (45, -42, -6), some (52, -50, -10),
  some (32, 22, -29), some (116, -94, -91), some (725, -647, -482), some (38, -33, -6),
  some (27, 12, -6), some (29, -15, -4), some (374, -374, -74), some (63, -62, -10),
  some (95, -95, -17), some (30, -18, -8), some (42, -34, -26), some (31, -21, -4),
  some (28, 8, -11), some (49, -46, -17), some (29, -15, -3), some (89, -89, -11)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block42 : blockChecks 7457 data42 = true := by decide +kernel

private def data43 : List (Option Triple) := [
  some (216, -215, -64), some (33, -25, -7), some (29, -15, -2), some (29, -15, -1),
  some (31, -21, -3), some (29, 21, -24), some (25, 18, -7), some (45, -42, -5),
  some (31, -21, -2), some (31, -21, -1), some (31, 1, -21), some (43, -35, -27),
  some (38, -33, -5), some (27, 12, -5), some (62, -61, -4), some (70, -69, -19),
  some (-142, 140, 43), some (32, -23, -7), some (87, -87, -4), some (-192, 161, 141),
  some (26, 16, -8), some (36, -24, -24), some (64, -63, -12), some (62, -61, -3),
  some (31, -20, -11), some (56, -53, -24), some (43, -32, -31), some (62, -61, -2),
  some (62, -61, -1), some (27, 12, -4), some (-2169, 1892, 1506), some (87, -87, -2),
  some (87, -87, -1), some (28, 11, -13), some (51, 19, -50), some (265, -264, -74),
  some (45, -42, -2), some (45, -42, -1), some (27, 12, -3), some (22, 22, -4),
  some (996, -960, -474), some (38, -33, -2), some (38, -33, -1), some (27, 12, -1),
  some (56, -54, -17), some (131, -125, -69), some (87, 3, -87), some (38, 2, -33),
  some (22, 22, -3), some (56, -47, -39), some (-83, 76, 51), some (28, 3, -8),
  some (22, 22, -2), some (22, 22, -1), some (-59, 50, 45), some (-339, 337, 71),
  some (28, -7, -5), some (90, -90, -12), some (35, -28, -11), some (36, -30, -6),
  some (587446, -587443, -16059), some (58, -51, -37), some (33, -25, -5), some (29, 9, -16),
  some (41, -37, -4), some (31, 24, -29), some (-39, 36, 31), some (25, 18, -5),
  some (23, 21, -5), some (26, 16, -7), some (27, 16, -14), some (53, -51, -12),
  some (28, -7, -4), some (41, -37, -3), some (31, 11, -22), some (1520, -1504, -489),
  some (23, 22, -12), some (41, -37, -2), some (41, -37, -1), some (31, -18, -15)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block43 : blockChecks 7537 data43 = true := by decide +kernel

private def data44 : List (Option Triple) := [
  some (68, -67, -17), some (28, -7, -3), some (45, -38, -27), some (25, 18, -4),
  some (23, 21, -4), some (28, -7, -2), some (28, -7, -1), some (33, -25, -3),
  some (42, -38, -11), some (39, -34, -11), some (116, -109, -66), some (33, -25, -2),
  some (33, -25, -1), some (23, 21, -3), some (32, -23, -4), some (-4427, 4368, 1498),
  some (25, 18, -2), some (25, 18, -1), some (23, 21, -1), some (89, -89, -10),
  some (36, -30, -4), some (33, 25, -32), some (48, -45, -15), some (32, -23, -3),
  some (46, -43, -10), some (26, 16, -6), some (73, -72, -21), some (32, -23, -2),
  some (32, -23, -1), some (36, -30, -3), some (2466, -2394, -1090), some (-47, 40, 38),
  some (-142, 131, 83), some (36, -30, -2), some (36, -30, -1), some (36, 1, -30),
  some (88, -88, -7), some (28, -6, -3), some (26, 23, -21), some (30, -18, -4),
  some (31, -19, -13), some (28, -6, -2), some (28, -6, -1), some (28, 1, -6),
  some (31, -20, -10), some (124, -124, -29), some (1395, -1142, -1072), some (28, 2, -6),
  some (30, -18, -3), some (41, -35, -20), some (26, 16, -5), some (5987, -5262, -4102),
  some (30, -18, -2), some (30, -18, -1), some (65, -64, -13), some (101, -100, -34),
  some (28, 3, -6), some (30, -17, -10), some (30, 2, -18), some (51, -44, -32),
  some (-5378, 4756, 3631), some (28, 5, -7), some (28, -5, -3), some (64, -63, -11),
  some (29, -14, -6), some (411, -411, -79), some (28, -5, -2), some (28, -5, -1),
  some (28, 1, -5), some (28, -4, -4), some (-66, 61, 41), some (34, 8, -27),
  some (28, 2, -5), some (78, -68, -54), some (27, 20, -19), some (26, 16, -3),
  some (-87, 83, 44), some (27, 13, -6), some (28, -4, -3), some (26, 16, -2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block44 : blockChecks 7617 data44 = true := by decide +kernel

private def data45 : List (Option Triple) := [
  some (26, 16, -1), some (28, 3, -5), some (28, -4, -2), some (28, -4, -1),
  some (28, 1, -4), some (35, 11, -29), some (103, -100, -47), some (28, -3, -3),
  some (28, 2, -4), some (29, -14, -5), some (-274, 261, 137), some (28, -3, -2),
  some (28, -3, -1), some (28, 1, -3), some (121, -121, -28), some (28, -2, -2),
  some (28, -2, -1), some (28, -1, -1), some (28, 1, -1), some (35, -24, -21),
  some (89, -89, -9), some (28, 2, -2), some (28, 2, -1), some (96, -96, -17),
  some (49, -39, -35), some (29, -14, -4), some (28, 3, -3), some (-96, 93, 42),
  some (42, -38, -10), some (39, -34, -10), some (28, 3, -2), some (28, 3, -1),
  some (53, -51, -11), some (88, -88, -4), some (29, -14, -3), some (-439, 416, 229),
  some (49, 13, -47), some (23, 22, -11), some (29, -14, -2), some (29, -14, -1),
  some (29, 1, -14), some (113, -112, -38), some (88, -88, -3), some (24, 20, -5),
  some (27, 14, -9), some (31, -20, -9), some (88, -88, -2), some (88, -88, -1),
  some (25, 20, -13), some (-58, 51, 42), some (-1074, 1072, 151), some (27, 13, -2),
  some (27, 13, -1), some (52, -50, -6), some (32, -21, -14), some (37, -29, -19),
  some (-3013, 2398, 2383), some (207, -206, -62), some (28, 5, -4), some (24, 20, -4),
  some (97, -84, -69), some (63, -62, -6), some (45, -41, -17), some (82, -81, -26),
  some (30, 6, -18), some (66, -65, -14), some (28, 7, -7), some (28, 5, -3),
  some (24, 20, -3), some (29, 4, -14), some (27640, -27444, -7654), some (28, 5, -2),
  some (28, 5, -1), some (24, 20, -1), some (27, 21, -20), some (71, -69, -28),
  some (87, 8, -87), some (39, -31, -22), some (52, -50, -5), some (35, -28, -9)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block45 : blockChecks 7697 data45 = true := by decide +kernel

private def data46 : List (Option Triple) := [
  some (66, -64, -25), some (28, 8, -8), some (54, -52, -13), some (64, -63, -10),
  some (89, -89, -8), some (26, 17, -9), some (63, -62, -5), some (38, -32, -14),
  some (29, -11, -11), some (46, -43, -8), some (51, 9, -49), some (-121, 98, 93),
  some (52, -47, -28), some (30, -15, -13), some (52, -50, -4), some (171, -168, -69),
  some (148, -147, -48), some (29, 18, -21), some (28, 9, -9), some (-79, 75, 42),
  some (-224, 217, 96), some (-1007, 923, 614), some (63, -62, -4), some (52, -50, -3),
  some (31, -19, -12), some (-2229, 1887, 1631), some (198, -197, -60), some (52, -50, -2),
  some (52, -50, -1), some (31, -20, -8), some (39, -34, -9), some (63, -62, -3),
  some (135, -135, -32), some (30, 7, -18), some (36, -26, -21), some (63, -62, -2),
  some (63, -62, -1), some (29, -13, -7), some (90, -90, -10), some (54, 24, -54),
  some (30, -14, -14), some (63, 2, -62), some (30, -17, -8), some (33, -24, -11),
  some (94, -94, -15), some (-504, 491, 207), some (33, 13, -26), some (28, 7, -5),
  some (29, 9, -15), some (24, 21, -11), some (28, 8, -7), some (113, -93, -87),
  some (53, -51, -10), some (89, -89, -7), some (26, 20, -16), some (71, -70, -19),
  some (33, 8, -25), some (23, 22, -10), some (46, -43, -7), some (207, -174, -155),
  some (56, -54, -16), some (79, -77, -32), some (-91, 78, 65), some (28, 7, -4),
  some (150, -144, -76), some (36, -29, -13), some (63, 4, -62), some (32, -22, -10),
  some (29, -12, -9), some (26, 17, -8), some (117, -109, -69), some (-251, 248, 73),
  some (28, 7, -3), some (29, -13, -6), some (35, 16, -30), some (26, 19, -14),
  some (28, 7, -2), some (28, 7, -1), some (31, -20, -7), some (86, -82, -44)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block46 : blockChecks 7777 data46 = true := by decide +kernel

private def data47 : List (Option Triple) := [
  some (18363, -16202, -12472), some (28, 12, -12), some (28, 9, -8), some (39, -33, -16),
  some (64, -63, -9), some (101, -99, -41), some (28, 8, -6), some (38, 9, -33),
  some (34, -24, -17), some (89, -89, -6), some (166, -164, -61), some (30, -17, -7),
  some (108, -108, -23), some (42, -38, -8), some (46, -43, -6), none,
  some (68, -67, -16), some (33, -21, -18), some (29, -13, -5), some (29, 7, -14),
  some (31, 17, -24), some (29, 13, -17), some (29, 25, -27), some (41, -32, -26),
  some (44, -39, -20), some (41, 26, -41), some (28, 13, -13), some (98, -95, -45),
  some (29, -11, -10), some (71, -68, -33), some (26, 22, -19), some (28, 8, -5),
  some (35, -28, -7), some (27, 14, -6), some (29, -13, -4), some (-114, 110, 51),
  some (-1042, 1040, 148), some (-2543, 2535, 513), some (26, 17, -7), some (46, -43, -5),
  some (-219, 216, 67), some (1623, -1617, -381), some (36, 18, -32), some (29, -13, -3),
  some (47, -44, -11), some (86, 11, -86), some (378, -337, -253), some (29, -13, -2),
  some (29, -13, -1), some (29, 1, -13), some (89, -89, -4), some (28, 9, -7),
  some (29, -12, -8), some (53, -51, -9), some (125, -125, -29), some (46, -43, -4),
  some (28, 8, -3), some (57, -55, -17), some (27, 14, -5), some (89, -89, -3),
  some (28, 8, -2), some (28, 8, -1), some (42, -38, -7), some (89, -89, -2),
  some (89, -89, -1), some (31, -19, -11), some (54, -52, -12), some (31, 13, -22),
  some (46, -43, -2), some (46, -43, -1), some (46, 1, -43), some (193, -182, -108),
  some (30, -17, -5), some (30, -16, -10), some (27, 14, -4), some (31, -20, -4),
  some (3540, -3512, -1027), some (30, -15, -12), some (28, 11, -10), some (65, -64, -11)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block47 : blockChecks 7857 data47 = true := by decide +kernel

private def data48 : List (Option Triple) := [
  some (-49, 41, 40), some (448, -406, -287), some (28, 15, -15), some (27, 14, -3),
  some (31, -20, -3), some (29, 16, -19), some (27, 23, -22), some (27, 14, -2),
  some (27, 14, -1), some (31, -20, -1), some (31, 1, -20), some (88, 8, -88),
  some (40, -35, -12), some (35, -28, -5), some (31, 2, -20), some (-149, 141, 77),
  some (38, -32, -13), some (30, -17, -3), some (42, -38, -6), some (26, 17, -5),
  some (-219, 215, 76), some (30, -17, -2), some (30, -17, -1), some (90, -90, -8),
  some (66, -62, -34), some (-157, 148, 83), some (-997, 993, 207), some (30, 2, -17),
  some (25, 19, -5), some (35, -28, -4), some (3206, -3206, -314), some (1238, -1232, -318),
  some (28, 9, -5), some (28, 16, -16), some (44, -35, -29), some (26, 17, -4),
  some (30, 3, -17), some (64, -63, -7), some (35, -28, -3), some (96, -96, -16),
  some (141, -136, -69), some (33, -22, -16), some (35, -28, -2), some (35, -28, -1),
  some (26, 17, -3), some (121, -114, -68), some (53, 19, -52), some (24, 23, -16),
  some (26, 17, -2), some (26, 17, -1), some (-434, 426, 157), some (1548, -1335, -1102),
  some (32, -22, -8), some (25, 19, -3), some (36, 15, -31), some (86, -84, -35),
  some (3122, -2897, -1832), some (25, 19, -2), some (25, 19, -1), some (42, -38, -4),
  some (39, -34, -4), some (28, 9, -2), some (28, 9, -1), some (30, 14, -20),
  some (33, -24, -9), some (57, -54, -24), some (28, 17, -17), some (48, -45, -13),
  some (42, -38, -3), some (39, -34, -3), some (24, 21, -9), some (28, 10, -7),
  some (42, -38, -2), some (42, -38, -1), some (39, -34, -1), some (39, 1, -34),
  some (49, -37, -37), some (30, 5, -17), some (49, -46, -15), some (28, 11, -9)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block48 : blockChecks 7937 data48 = true := by decide +kernel

private def data49 : List (Option Triple) := [
  some (94, -94, -14), some (452, -437, -212), some (29, -12, -5), some (34, -26, -8),
  some (26, 19, -13), some (31, -19, -10), some (53, -51, -7), some (27, 18, -15),
  some (26, 18, -10), some (67, -66, -14), some (28, 13, -12), some (23, 22, -7),
  some (37, -31, -7), some (29, -11, -8), some (41, 17, -38), some (-3328, 3326, 321),
  some (-117, 110, 63), some (188, -173, -116), some (29, -12, -4), some (65, -64, -10),
  some (31, 6, -20), some (32, -22, -7), some (1692, -1662, -640), some (-68, 66, 33),
  some (27, 16, -11), some (-173, 166, 81), some (73, -72, -20), some (29, -12, -3),
  some (90, -90, -6), some (29, 11, -15), some (-39447, 39108, 11608), some (29, -12, -2),
  some (29, -12, -1), some (29, 1, -12), some (64, -63, -4), some (31, 11, -21),
  some (133, -122, -83), some (29, 2, -12), some (30, -15, -11), some (26, 20, -15),
  some (41, -33, -24), some (96, -94, -39), some (53, -51, -6), some (64, -63, -3),
  some (81, -80, -25), some (56, -54, -15), some (29, 3, -12), some (64, -63, -2),
  some (64, -63, -1), some (29, -10, -9), some (165556, -162251, -64349), some (38, -31, -17),
  some (28, 10, -5), some (90, -90, -5), some (24, 21, -8), some (-81, 71, 56),
  some (53, -47, -31), some (32, -22, -6), some (30, -16, -8), some (37, -29, -18),
  some (91, -91, -9), some (26, 26, -24), some (29, -11, -7), some (28, 11, -8),
  some (30, 16, -21), some (47, -44, -9), some (58, -53, -32), some (53, -51, -5),
  some (28, 10, -4), some (90, -90, -4), some (36, -24, -23), some (83, -82, -26),
  some (23, 22, -5), some (37, -31, -5), some (32, -19, -16), some (41, -36, -14),
  some (-177, 158, 115), some (28, 10, -3), some (90, -90, -3), some (114, -114, -25)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block49 : blockChecks 8017 data49 = true := by decide +kernel

private def data50 : List (Option Triple) := [
  some (38, -32, -12), some (28, 10, -2), some (28, 10, -1), some (90, -90, -1),
  some (31, -17, -14), some (39, 6, -34), some (31, -19, -9), some (29, 5, -12),
  some (23, 22, -4), some (37, -31, -4), some (36, -29, -11), some (98, -98, -17),
  some (53, -51, -3), some (25, 20, -10), some (-63, 56, 44), some (-49, 47, 31),
  some (53, -51, -2), some (53, -51, -1), some (37, -31, -3), some (72, -71, -19),
  some (65, -64, -9), some (23, 22, -2), some (23, 22, -1), some (37, -31, -1),
  some (29, 10, -14), some (9031, -8610, -4619), some (1355, -1332, -507), some (32, -22, -3),
  some (31, -18, -12), some (33, 21, -29), some (-269, 219, 206), some (32, -22, -2),
  some (32, -22, -1), some (34, -26, -5), some (32, 14, -24), some (27, 21, -19),
  some (48, -37, -35), some (29, 13, -16), some (34, -25, -13), some (-45, 41, 34),
  some (44, 26, -44), some (107, -107, -22), some (42, -37, -16), some (29, -11, -5),
  some (91, -91, -8), some (23, 23, -12), some (93, -93, -12), some (54, -52, -10),
  some (69, -68, -16), some (34, -26, -4), some (29, -9, -9), some (28, 13, -11),
  some (57, -46, -42), some (33, -24, -6), some (32, -20, -14), some (51, 12, -49),
  some (331, -329, -99), some (30, 24, -27), some (34, -26, -3), some (29, -11, -4),
  some (36, 11, -30), some (-395, 358, 248), some (34, -26, -2), some (34, -26, -1),
  some (31, -16, -15), some (126, -126, -29), some (33, -21, -17), some (117, -117, -26),
  some (29, -11, -3), some (-98, 96, 37), some (31, -19, -8), some (122, -117, -62),
  some (29, -11, -2), some (29, -11, -1), some (29, 1, -11), some (-54, 51, 34),
  some (-67, 65, 33), some (50, -47, -16), some (33, -24, -5), some (30, 11, -18)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block50 : blockChecks 8097 data50 = true := by decide +kernel

private def data51 : List (Option Triple) := [
  some (246, -234, -131), some (3368, -2920, -2372), some (29, -10, -7), some (44, -40, -13),
  some (24, 21, -5), some (3606, -3124, -2543), some (-303, 258, 218), some (29, 3, -11),
  some (30, -16, -5), some (94, -94, -13), some (306, -299, -130), some (4358, -3762, -3093),
  some (29, 7, -12), some (28, 11, -5), some (33, -24, -4), some (-5174, 4999, 2381)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem block51 : blockChecks 8177 data51 = true := by decide +kernel

private theorem verified_interval (n : ℕ) (lo : 4097 ≤ n) (hi : n < 8193) :
    n ∈ residual ∨ Represented n := by
  by_cases h0 : n < 4177
  · exact block_sound (start := 4097) (n := n) block0
      (by omega) (by change n < 4177; omega)
  by_cases h1 : n < 4257
  · exact block_sound (start := 4177) (n := n) block1
      (by omega) (by change n < 4257; omega)
  by_cases h2 : n < 4337
  · exact block_sound (start := 4257) (n := n) block2
      (by omega) (by change n < 4337; omega)
  by_cases h3 : n < 4417
  · exact block_sound (start := 4337) (n := n) block3
      (by omega) (by change n < 4417; omega)
  by_cases h4 : n < 4497
  · exact block_sound (start := 4417) (n := n) block4
      (by omega) (by change n < 4497; omega)
  by_cases h5 : n < 4577
  · exact block_sound (start := 4497) (n := n) block5
      (by omega) (by change n < 4577; omega)
  by_cases h6 : n < 4657
  · exact block_sound (start := 4577) (n := n) block6
      (by omega) (by change n < 4657; omega)
  by_cases h7 : n < 4737
  · exact block_sound (start := 4657) (n := n) block7
      (by omega) (by change n < 4737; omega)
  by_cases h8 : n < 4817
  · exact block_sound (start := 4737) (n := n) block8
      (by omega) (by change n < 4817; omega)
  by_cases h9 : n < 4897
  · exact block_sound (start := 4817) (n := n) block9
      (by omega) (by change n < 4897; omega)
  by_cases h10 : n < 4977
  · exact block_sound (start := 4897) (n := n) block10
      (by omega) (by change n < 4977; omega)
  by_cases h11 : n < 5057
  · exact block_sound (start := 4977) (n := n) block11
      (by omega) (by change n < 5057; omega)
  by_cases h12 : n < 5137
  · exact block_sound (start := 5057) (n := n) block12
      (by omega) (by change n < 5137; omega)
  by_cases h13 : n < 5217
  · exact block_sound (start := 5137) (n := n) block13
      (by omega) (by change n < 5217; omega)
  by_cases h14 : n < 5297
  · exact block_sound (start := 5217) (n := n) block14
      (by omega) (by change n < 5297; omega)
  by_cases h15 : n < 5377
  · exact block_sound (start := 5297) (n := n) block15
      (by omega) (by change n < 5377; omega)
  by_cases h16 : n < 5457
  · exact block_sound (start := 5377) (n := n) block16
      (by omega) (by change n < 5457; omega)
  by_cases h17 : n < 5537
  · exact block_sound (start := 5457) (n := n) block17
      (by omega) (by change n < 5537; omega)
  by_cases h18 : n < 5617
  · exact block_sound (start := 5537) (n := n) block18
      (by omega) (by change n < 5617; omega)
  by_cases h19 : n < 5697
  · exact block_sound (start := 5617) (n := n) block19
      (by omega) (by change n < 5697; omega)
  by_cases h20 : n < 5777
  · exact block_sound (start := 5697) (n := n) block20
      (by omega) (by change n < 5777; omega)
  by_cases h21 : n < 5857
  · exact block_sound (start := 5777) (n := n) block21
      (by omega) (by change n < 5857; omega)
  by_cases h22 : n < 5937
  · exact block_sound (start := 5857) (n := n) block22
      (by omega) (by change n < 5937; omega)
  by_cases h23 : n < 6017
  · exact block_sound (start := 5937) (n := n) block23
      (by omega) (by change n < 6017; omega)
  by_cases h24 : n < 6097
  · exact block_sound (start := 6017) (n := n) block24
      (by omega) (by change n < 6097; omega)
  by_cases h25 : n < 6177
  · exact block_sound (start := 6097) (n := n) block25
      (by omega) (by change n < 6177; omega)
  by_cases h26 : n < 6257
  · exact block_sound (start := 6177) (n := n) block26
      (by omega) (by change n < 6257; omega)
  by_cases h27 : n < 6337
  · exact block_sound (start := 6257) (n := n) block27
      (by omega) (by change n < 6337; omega)
  by_cases h28 : n < 6417
  · exact block_sound (start := 6337) (n := n) block28
      (by omega) (by change n < 6417; omega)
  by_cases h29 : n < 6497
  · exact block_sound (start := 6417) (n := n) block29
      (by omega) (by change n < 6497; omega)
  by_cases h30 : n < 6577
  · exact block_sound (start := 6497) (n := n) block30
      (by omega) (by change n < 6577; omega)
  by_cases h31 : n < 6657
  · exact block_sound (start := 6577) (n := n) block31
      (by omega) (by change n < 6657; omega)
  by_cases h32 : n < 6737
  · exact block_sound (start := 6657) (n := n) block32
      (by omega) (by change n < 6737; omega)
  by_cases h33 : n < 6817
  · exact block_sound (start := 6737) (n := n) block33
      (by omega) (by change n < 6817; omega)
  by_cases h34 : n < 6897
  · exact block_sound (start := 6817) (n := n) block34
      (by omega) (by change n < 6897; omega)
  by_cases h35 : n < 6977
  · exact block_sound (start := 6897) (n := n) block35
      (by omega) (by change n < 6977; omega)
  by_cases h36 : n < 7057
  · exact block_sound (start := 6977) (n := n) block36
      (by omega) (by change n < 7057; omega)
  by_cases h37 : n < 7137
  · exact block_sound (start := 7057) (n := n) block37
      (by omega) (by change n < 7137; omega)
  by_cases h38 : n < 7217
  · exact block_sound (start := 7137) (n := n) block38
      (by omega) (by change n < 7217; omega)
  by_cases h39 : n < 7297
  · exact block_sound (start := 7217) (n := n) block39
      (by omega) (by change n < 7297; omega)
  by_cases h40 : n < 7377
  · exact block_sound (start := 7297) (n := n) block40
      (by omega) (by change n < 7377; omega)
  by_cases h41 : n < 7457
  · exact block_sound (start := 7377) (n := n) block41
      (by omega) (by change n < 7457; omega)
  by_cases h42 : n < 7537
  · exact block_sound (start := 7457) (n := n) block42
      (by omega) (by change n < 7537; omega)
  by_cases h43 : n < 7617
  · exact block_sound (start := 7537) (n := n) block43
      (by omega) (by change n < 7617; omega)
  by_cases h44 : n < 7697
  · exact block_sound (start := 7617) (n := n) block44
      (by omega) (by change n < 7697; omega)
  by_cases h45 : n < 7777
  · exact block_sound (start := 7697) (n := n) block45
      (by omega) (by change n < 7777; omega)
  by_cases h46 : n < 7857
  · exact block_sound (start := 7777) (n := n) block46
      (by omega) (by change n < 7857; omega)
  by_cases h47 : n < 7937
  · exact block_sound (start := 7857) (n := n) block47
      (by omega) (by change n < 7937; omega)
  by_cases h48 : n < 8017
  · exact block_sound (start := 7937) (n := n) block48
      (by omega) (by change n < 8017; omega)
  by_cases h49 : n < 8097
  · exact block_sound (start := 8017) (n := n) block49
      (by omega) (by change n < 8097; omega)
  by_cases h50 : n < 8177
  · exact block_sound (start := 8097) (n := n) block50
      (by omega) (by change n < 8177; omega)
  exact block_sound (start := 8177) (n := n) block51
      (by omega) (by change n < 8193; omega)

def H1 : Prop := ∀ z : ℤ, 2048 < z → z ≤ 4096 →
  ∃ a b c : ℤ, z = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

def H2 : Prop := ∀ n : ℕ, n ∈ ([5323, 5557, 5883, 6312, 7872] : List ℕ) →
  ∃ a b c : ℤ, (n : ℤ) = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

def H3 : Prop := ∀ z : ℤ, 8192 < z →
  ∃ a b c : ℤ, z = generalizedPolygonalPyramidal 4 a +
    generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000330_R3.H1 := by
  intro earlier missing later z hz
  by_cases early : z ≤ 4096
  · exact earlier z hz early
  by_cases late : 8192 < z
  · exact later z late
  have positive : 0 ≤ z := by omega
  obtain gap | proof := verified_interval z.toNat (by omega) (by omega)
  · simpa [Int.toNat_of_nonneg positive] using missing z.toNat gap
  · simpa [Int.toNat_of_nonneg positive] using proof

end OMA.R_oeis_a000330_R3_H1_R2
