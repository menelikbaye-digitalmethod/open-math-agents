import OMAStatements.S_arxiv_2403_18384
import Mathlib

namespace OMA.P_arxiv_2403_18384

open OMA.S_arxiv_2403_18384 Finset

/-! ## Concrete data for G37 (HoG 51092) and G41 = Th(G37, qc) -/

private def g41MaskArr : Array Nat := #[
  622592, 409600, 3145736, 12292, 1050656, 2098192,
  4295491712, 2147745856, 17179873792, 8589943040, 1073872928, 1073807376,
  268435720, 536871432, 2155872258, 4299161601, 268437505, 536871938,
  1073741954, 1073741889, 268435476, 536870948, 17448337408, 9126821888,
  6576668672, 25836912640, 240551723008, 652851806208, 5312512, 10625024,
  789504, 68736270464, 34376548416, 68761420288, 34397487360, 296554070016,
  1110450372608, 1374456643584, 721554505728, 1374523752448, 755914244096
]

private def g41EdgesArr : Array (Nat × Nat) := #[
  (0, 15), (0, 16), (0, 19), (1, 14), (1, 17), (1, 18),
  (2, 3), (2, 20), (2, 21), (3, 12), (3, 13), (4, 5),
  (4, 11), (4, 20), (5, 10), (5, 21), (6, 7), (6, 19),
  (6, 32), (7, 18), (7, 31), (8, 9), (8, 12), (8, 34),
  (9, 13), (9, 33), (10, 17), (10, 30), (11, 16), (11, 30),
  (12, 28), (13, 29), (14, 23), (14, 31), (15, 22), (15, 32),
  (16, 28), (17, 29), (18, 30), (19, 30), (20, 28), (21, 29),
  (22, 28), (22, 34), (23, 29), (23, 33), (24, 27), (24, 31),
  (24, 32), (25, 26), (25, 33), (25, 34), (26, 35), (26, 36),
  (26, 37), (27, 35), (27, 36), (27, 39), (31, 36), (32, 35),
  (33, 36), (34, 35), (35, 38), (36, 40), (37, 38), (37, 40),
  (38, 39), (39, 40)
]

private def g41CoordsArr : Array (Int × Int) := #[
  (0, 0), (39, 7), (22, 13), (29, 15), (17, 14), (14, 10),
  (72, 2), (67, 6), (35, 24), (35, 21), (12, 8), (16, 15),
  (25, 16), (31, 14), (41, 9), (78, 0), (29, 29), (35, 9),
  (38, 5), (6, 3), (20, 15), (22, 12), (41, 37), (39, 16),
  (57, 18), (48, 12), (50, 13), (56, 17), (31, 27), (34, 11),
  (6, 4), (66, 8), (74, 1), (45, 11), (44, 33), (56, 20),
  (64, 10), (53, 15), (55, 18), (54, 16), (58, 14)
]

private def g41CyclesArr : Array (Array Nat) := #[
  #[15, 22, 28, 16, 11, 4, 20, 2, 3, 12, 8, 9, 13, 29, 21, 5, 10, 17, 1, 14, 23, 33, 25, 34, 35, 26, 37, 38, 39, 40, 36, 27, 24, 31, 7, 18, 30, 19, 6, 32],
  #[14, 23, 29, 17, 10, 5, 21, 2, 3, 13, 9, 8, 12, 28, 20, 4, 11, 16, 0, 15, 22, 34, 25, 33, 36, 26, 37, 40, 39, 38, 35, 27, 24, 32, 6, 19, 30, 18, 7, 31],
  #[3, 12, 8, 9, 33, 23, 14, 31, 24, 32, 35, 27, 36, 40, 39, 38, 37, 26, 25, 34, 22, 15, 0, 16, 28, 20, 4, 11, 30, 19, 6, 7, 18, 1, 17, 10, 5, 21, 29, 13],
  #[2, 20, 4, 5, 10, 17, 1, 14, 23, 33, 25, 26, 37, 38, 39, 40, 36, 27, 35, 34, 22, 15, 0, 19, 6, 32, 24, 31, 7, 18, 30, 11, 16, 28, 12, 8, 9, 13, 29, 21],
  #[5, 10, 17, 1, 14, 23, 29, 13, 3, 12, 8, 9, 33, 25, 34, 22, 15, 0, 19, 6, 32, 24, 27, 35, 26, 37, 38, 39, 40, 36, 31, 7, 18, 30, 11, 16, 28, 20, 2, 21],
  #[4, 11, 16, 0, 15, 22, 28, 12, 3, 13, 9, 8, 34, 25, 33, 23, 14, 1, 18, 7, 31, 24, 27, 36, 26, 37, 40, 39, 38, 35, 32, 6, 19, 30, 10, 17, 29, 21, 2, 20],
  #[7, 18, 1, 14, 23, 29, 17, 10, 5, 21, 2, 20, 4, 11, 30, 19, 0, 16, 28, 12, 3, 13, 9, 8, 34, 22, 15, 32, 24, 27, 35, 38, 39, 40, 37, 26, 25, 33, 36, 31],
  #[6, 19, 0, 15, 22, 28, 16, 11, 4, 20, 2, 21, 5, 10, 30, 18, 1, 17, 29, 13, 3, 12, 8, 9, 33, 23, 14, 31, 24, 27, 36, 40, 39, 38, 37, 26, 25, 34, 35, 32],
  #[9, 13, 3, 12, 28, 16, 0, 15, 22, 34, 25, 26, 37, 38, 39, 40, 36, 27, 35, 32, 24, 31, 14, 1, 18, 7, 6, 19, 30, 11, 4, 20, 2, 21, 5, 10, 17, 29, 23, 33],
  #[8, 12, 3, 13, 29, 17, 1, 14, 23, 33, 25, 26, 37, 38, 39, 40, 36, 27, 24, 31, 7, 18, 30, 10, 5, 21, 2, 20, 4, 11, 16, 28, 22, 15, 0, 19, 6, 32, 35, 34],
  #[5, 4, 11, 30, 19, 6, 7, 18, 1, 17, 29, 13, 3, 12, 8, 9, 33, 23, 14, 31, 24, 32, 35, 27, 36, 40, 39, 38, 37, 26, 25, 34, 22, 15, 0, 16, 28, 20, 2, 21],
  #[4, 5, 10, 30, 18, 7, 6, 19, 0, 16, 28, 12, 3, 13, 9, 8, 34, 22, 15, 32, 24, 31, 36, 27, 35, 38, 39, 40, 37, 26, 25, 33, 23, 14, 1, 17, 29, 21, 2, 20],
  #[3, 2, 20, 4, 5, 21, 29, 17, 10, 30, 11, 16, 28, 22, 15, 0, 19, 6, 32, 24, 27, 39, 38, 37, 40, 36, 31, 7, 18, 1, 14, 23, 33, 25, 26, 35, 34, 8, 9, 13],
  #[3, 2, 20, 4, 5, 21, 29, 17, 10, 30, 11, 16, 0, 19, 6, 7, 18, 1, 14, 23, 33, 9, 8, 34, 25, 26, 37, 38, 39, 40, 36, 31, 24, 27, 35, 32, 15, 22, 28, 12],
  #[1, 17, 10, 5, 4, 11, 16, 0, 15, 22, 28, 20, 2, 21, 29, 23, 33, 9, 13, 3, 12, 8, 34, 25, 26, 37, 38, 39, 40, 36, 27, 35, 32, 24, 31, 7, 6, 19, 30, 18],
  #[0, 16, 11, 4, 5, 10, 17, 1, 14, 23, 29, 21, 2, 20, 28, 22, 34, 8, 12, 3, 13, 9, 33, 25, 26, 37, 38, 39, 40, 36, 31, 24, 27, 35, 32, 6, 7, 18, 30, 19],
  #[0, 15, 22, 28, 12, 3, 2, 20, 4, 11, 30, 18, 1, 17, 10, 5, 21, 29, 13, 9, 8, 34, 25, 26, 37, 38, 35, 32, 24, 27, 39, 40, 36, 33, 23, 14, 31, 7, 6, 19],
  #[1, 14, 23, 29, 13, 3, 2, 21, 5, 10, 30, 19, 0, 16, 11, 4, 20, 28, 12, 8, 9, 33, 25, 26, 37, 38, 39, 40, 36, 31, 24, 27, 35, 34, 22, 15, 32, 6, 7, 18],
  #[1, 14, 23, 29, 13, 3, 2, 21, 5, 4, 20, 28, 12, 8, 9, 33, 25, 34, 22, 15, 32, 24, 27, 35, 26, 37, 38, 39, 40, 36, 31, 7, 6, 19, 0, 16, 11, 30, 10, 17],
  #[0, 15, 22, 28, 12, 3, 2, 20, 4, 5, 21, 29, 13, 9, 8, 34, 25, 33, 23, 14, 31, 24, 27, 36, 26, 37, 40, 39, 38, 35, 32, 6, 7, 18, 1, 17, 10, 30, 11, 16],
  #[2, 3, 12, 8, 9, 13, 29, 17, 10, 30, 18, 1, 14, 23, 33, 25, 26, 37, 38, 39, 40, 36, 27, 24, 31, 7, 6, 19, 0, 15, 32, 35, 34, 22, 28, 16, 11, 4, 5, 21],
  #[2, 3, 12, 8, 9, 13, 29, 17, 1, 14, 23, 33, 25, 34, 22, 15, 0, 19, 6, 32, 24, 27, 35, 26, 37, 38, 39, 40, 36, 31, 7, 18, 30, 10, 5, 4, 11, 16, 28, 20],
  #[15, 0, 16, 11, 4, 5, 10, 17, 1, 14, 23, 29, 21, 2, 20, 28, 12, 3, 13, 9, 8, 34, 25, 33, 36, 26, 37, 40, 39, 38, 35, 27, 24, 31, 7, 18, 30, 19, 6, 32],
  #[14, 1, 17, 10, 5, 4, 11, 16, 0, 15, 22, 28, 20, 2, 21, 29, 13, 3, 12, 8, 9, 33, 25, 34, 35, 26, 37, 38, 39, 40, 36, 27, 24, 32, 6, 19, 30, 18, 7, 31],
  #[0, 15, 22, 28, 16, 11, 4, 20, 2, 3, 12, 8, 34, 25, 26, 37, 38, 39, 40, 36, 27, 35, 32, 6, 7, 31, 14, 23, 33, 9, 13, 29, 21, 5, 10, 17, 1, 18, 30, 19],
  #[0, 15, 22, 34, 8, 9, 13, 3, 12, 28, 16, 11, 4, 20, 2, 21, 5, 10, 17, 29, 23, 33, 36, 26, 37, 40, 39, 38, 35, 27, 24, 32, 6, 7, 31, 14, 1, 18, 30, 19],
  #[25, 33, 9, 8, 12, 3, 13, 29, 23, 14, 1, 17, 10, 5, 21, 2, 20, 4, 11, 16, 28, 22, 15, 0, 19, 30, 18, 7, 6, 32, 24, 31, 36, 27, 39, 40, 37, 38, 35, 34],
  #[24, 31, 7, 6, 19, 30, 18, 1, 14, 23, 29, 17, 10, 5, 21, 2, 3, 13, 9, 8, 12, 28, 20, 4, 11, 16, 0, 15, 22, 34, 25, 33, 36, 26, 37, 40, 39, 38, 35, 32],
  #[12, 3, 2, 20, 4, 11, 16, 0, 15, 22, 34, 25, 26, 37, 38, 35, 32, 6, 19, 30, 18, 7, 31, 24, 27, 39, 40, 36, 33, 23, 14, 1, 17, 10, 5, 21, 29, 13, 9, 8],
  #[13, 3, 2, 21, 5, 10, 17, 1, 14, 23, 33, 25, 26, 37, 38, 39, 40, 36, 27, 24, 31, 7, 18, 30, 19, 6, 32, 35, 34, 22, 15, 0, 16, 11, 4, 20, 28, 12, 8, 9],
  #[10, 5, 4, 11, 16, 0, 19, 6, 7, 18, 1, 14, 23, 33, 9, 13, 3, 12, 8, 34, 25, 26, 37, 38, 39, 40, 36, 31, 24, 27, 35, 32, 15, 22, 28, 20, 2, 21, 29, 17],
  #[7, 6, 19, 0, 16, 11, 4, 5, 21, 2, 20, 28, 22, 15, 32, 24, 27, 39, 38, 37, 40, 36, 26, 35, 34, 25, 33, 9, 8, 12, 3, 13, 29, 23, 14, 1, 17, 10, 30, 18],
  #[6, 7, 18, 1, 17, 10, 5, 4, 20, 2, 21, 29, 23, 14, 31, 24, 27, 39, 38, 37, 40, 36, 33, 25, 26, 35, 34, 8, 9, 13, 3, 12, 28, 22, 15, 0, 16, 11, 30, 19],
  #[9, 8, 12, 3, 2, 21, 5, 4, 20, 28, 16, 11, 30, 10, 17, 1, 18, 7, 6, 19, 0, 15, 22, 34, 25, 26, 37, 38, 39, 40, 36, 27, 35, 32, 24, 31, 14, 23, 29, 13],
  #[8, 9, 13, 3, 2, 20, 4, 5, 21, 29, 17, 10, 30, 11, 16, 0, 19, 6, 7, 18, 1, 14, 23, 33, 25, 26, 37, 38, 39, 40, 36, 31, 24, 27, 35, 32, 15, 22, 28, 12],
  #[38, 37, 26, 25, 34, 8, 9, 33, 23, 14, 1, 17, 10, 5, 4, 20, 2, 21, 29, 13, 3, 12, 28, 22, 15, 32, 6, 19, 0, 16, 11, 30, 18, 7, 31, 24, 27, 36, 40, 39],
  #[40, 39, 38, 35, 27, 24, 31, 7, 6, 32, 15, 0, 19, 30, 18, 1, 14, 23, 33, 9, 8, 12, 3, 13, 29, 17, 10, 5, 21, 2, 20, 4, 11, 16, 28, 22, 34, 25, 26, 37],
  #[38, 39, 40, 36, 26, 25, 33, 9, 8, 34, 22, 15, 0, 16, 11, 4, 5, 21, 2, 20, 28, 12, 3, 13, 29, 23, 14, 31, 7, 18, 1, 17, 10, 30, 19, 6, 32, 24, 27, 35],
  #[37, 40, 39, 27, 24, 31, 36, 33, 9, 8, 12, 3, 13, 29, 23, 14, 1, 17, 10, 5, 21, 2, 20, 4, 11, 16, 28, 22, 15, 0, 19, 30, 18, 7, 6, 32, 35, 34, 25, 26],
  #[38, 37, 40, 36, 26, 25, 33, 9, 8, 34, 22, 15, 0, 16, 11, 4, 5, 21, 2, 20, 28, 12, 3, 13, 29, 23, 14, 31, 7, 18, 1, 17, 10, 30, 19, 6, 32, 24, 27, 35],
  #[37, 38, 39, 27, 24, 31, 36, 33, 9, 8, 12, 3, 13, 29, 23, 14, 1, 17, 10, 5, 21, 2, 20, 4, 11, 16, 28, 22, 15, 0, 19, 30, 18, 7, 6, 32, 35, 34, 25, 26]
]

private def g37MaskArr : Array Nat := #[
  622592, 409600, 3145736, 12292, 1050656, 2098192,
  4295491712, 2147745856, 17179873792, 8589943040, 1073872928, 1073807376,
  268435720, 536871432, 2155872258, 4299161601, 268437505, 536871938,
  1073741954, 1073741889, 268435476, 536870948, 17448337408, 9126821888,
  6576668672, 25836912640, 103112769536, 103095992320, 5312512, 10625024,
  789504, 68736270464, 34376548416, 68761420288, 34397487360, 21676163072,
  10938744832
]

private def g37EdgesArr : Array (Nat × Nat) := #[
  (0, 15), (0, 16), (0, 19), (1, 14), (1, 17), (1, 18),
  (2, 3), (2, 20), (2, 21), (3, 12), (3, 13), (4, 5),
  (4, 11), (4, 20), (5, 10), (5, 21), (6, 7), (6, 19),
  (6, 32), (7, 18), (7, 31), (8, 9), (8, 12), (8, 34),
  (9, 13), (9, 33), (10, 17), (10, 30), (11, 16), (11, 30),
  (12, 28), (13, 29), (14, 23), (14, 31), (15, 22), (15, 32),
  (16, 28), (17, 29), (18, 30), (19, 30), (20, 28), (21, 29),
  (22, 28), (22, 34), (23, 29), (23, 33), (24, 27), (24, 31),
  (24, 32), (25, 26), (25, 33), (25, 34), (26, 35), (26, 36),
  (27, 35), (27, 36), (31, 36), (32, 35), (33, 36), (34, 35)
]

private def g37E2FArr : Array (Nat × Nat) := #[
  (0, 2), (1, 2), (0, 1), (3, 5), (4, 5), (3, 4), (6, 8), (6, 7),
  (7, 8), (6, 9), (8, 9), (7, 10), (10, 11), (7, 11), (10, 12), (7, 12),
  (13, 14), (0, 13), (0, 14), (3, 13), (3, 14), (9, 15), (9, 16), (15, 16),
  (9, 17), (15, 17), (4, 12), (4, 10), (1, 11), (1, 10), (6, 16), (8, 17),
  (5, 18), (3, 18), (2, 19), (0, 19), (2, 11), (5, 12), (4, 13), (1, 13),
  (6, 11), (8, 12), (2, 16), (16, 19), (5, 17), (17, 18), (20, 21), (14, 20),
  (14, 21), (22, 23), (15, 22), (15, 23), (23, 24), (22, 24), (21, 24), (20, 24),
  (18, 20), (19, 21), (18, 22), (19, 23)
]

private def g37PathMaskArr : Array Nat := #[
  0, 13297487183872, 13228499271680, 270216020591902720, 14122120904704,
  270268788560101376, 14396730376192, 270268925999087616, 270271125022310400, 270251196390834176,
  13298024054784, 13297218748416, 270268925999054848, 13847242997760, 144396697412304896,
  578712586476847104, 8830452760576, 270251196374056960, 270216012001968128, 34359738368,
  198158417964040192, 144115222435594240, 558446388153679872, 576460786663161856, 162129620945076224
]

private def g37D37Mask : Nat := 1137510724684251136

private def g37PeelArr : Array (Nat × Nat) := #[
  (11, 12), (16, 1), (21, 8), (22, 34), (15, 0), (0, 2),
  (19, 17), (23, 32), (14, 3), (27, 46), (24, 47), (28, 30),
  (29, 31), (13, 10), (30, 27), (31, 20), (32, 18), (6, 16),
  (7, 19), (18, 5), (1, 4), (17, 26), (10, 14), (5, 11),
  (4, 13), (20, 7), (2, 6), (3, 9), (12, 22), (34, 23),
  (8, 21), (9, 25), (33, 50), (25, 49), (35, 52), (26, 53)
]

private def g37DualParentArr : Array Nat := #[
  0, 11, 16, 18, 13, 17, 11, 12, 12, 17, 1, 2, 5,
  1, 21, 23, 19, 18, 20, 0, 24, 19, 18, 19, 21
]

private def g37DualPEdgeArr : Array Nat := #[
  0, 28, 42, 33, 38, 44, 40, 15, 41, 24, 29, 36, 37,
  39, 48, 51, 43, 45, 56, 35, 55, 57, 58, 59, 54
]

private def g37DualDepthArr : Array Nat := #[
  0, 5, 3, 6, 7, 7, 5, 9, 9, 7, 6, 4, 8,
  6, 3, 3, 2, 6, 5, 1, 4, 2, 6, 2, 3
]

private def g41AdjB (u v : Nat) : Bool :=
  Nat.testBit (g41MaskArr.getD u 0) v

private def g37AdjB (u v : Nat) : Bool :=
  Nat.testBit (g37MaskArr.getD u 0) v

private lemma g41AdjB_symm : ∀ u v : Fin 41, g41AdjB u.val v.val = g41AdjB v.val u.val := by
  decide

private lemma g41AdjB_irrefl : ∀ u : Fin 41, g41AdjB u.val u.val = false := by
  decide

private def G41 : SimpleGraph (Fin 41) where
  Adj u v := g41AdjB u.val v.val = true
  symm := ⟨fun u v h => by rw [← g41AdjB_symm u v]; exact h⟩
  loopless := ⟨fun u h => by rw [g41AdjB_irrefl u] at h; cases h⟩

private lemma g37AdjB_symm : ∀ u v : Fin 37, g37AdjB u.val v.val = g37AdjB v.val u.val := by
  decide

private lemma g37AdjB_irrefl : ∀ u : Fin 37, g37AdjB u.val u.val = false := by
  decide

private def G37 : SimpleGraph (Fin 37) where
  Adj u v := g37AdjB u.val v.val = true
  symm := ⟨fun u v h => by rw [← g37AdjB_symm u v]; exact h⟩
  loopless := ⟨fun u h => by rw [g37AdjB_irrefl u] at h; cases h⟩

/-! ## Part A: Planarity of G41 via integer straight-line embedding -/

private def ofZ (p : Int × Int) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

private def pos41 (v : Fin 41) : ℝ × ℝ := ofZ (g41CoordsArr.getD v.val (0, 0))

private def orientZ (a b p : Int × Int) : Int :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

private def ptNotInOpenSegB (a b p : Int × Int) : Bool :=
  orientZ a b p != 0 ||
  !(decide (min a.1 b.1 ≤ p.1) && decide (p.1 ≤ max a.1 b.1) &&
    decide (min a.2 b.2 ≤ p.2) && decide (p.2 ≤ max a.2 b.2)) ||
  (p == a) || (p == b)

private def sameSideStrictB (o1 o2 : Int) : Bool :=
  (decide (0 ≤ o1) && decide (0 ≤ o2) && (decide (0 < o1) || decide (0 < o2))) ||
  (decide (o1 ≤ 0) && decide (o2 ≤ 0) && (decide (o1 < 0) || decide (o2 < 0)))

private def segDisjointB (a b c d : Int × Int) : Bool :=
  sameSideStrictB (orientZ a b c) (orientZ a b d) ||
  sameSideStrictB (orientZ c d a) (orientZ c d b) ||
  (decide (max a.1 b.1 ≤ min c.1 d.1) && (a.1 != b.1 || c.1 != d.1)) ||
  (decide (max c.1 d.1 ≤ min a.1 b.1) && (a.1 != b.1 || c.1 != d.1)) ||
  (decide (max a.2 b.2 ≤ min c.2 d.2) && (a.2 != b.2 || c.2 != d.2)) ||
  (decide (max c.2 d.2 ≤ min a.2 b.2) && (a.2 != b.2 || c.2 != d.2))

private lemma openSeg_symm (p q : ℝ × ℝ) : openSeg p q = openSeg q p := by
  ext r; simp only [openSeg, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨t, ht0, ht1, hrt⟩ <;> refine ⟨1 - t, by linarith, by linarith, ?_⟩ <;>
    rw [hrt] <;> ext <;> dsimp <;> ring

private lemma orientR_eq (a b p : Int × Int) :
    ((b.1 : ℝ) - a.1) * ((p.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((p.1 : ℝ) - a.1) =
    (orientZ a b p : ℝ) := by
  simp only [orientZ]; push_cast; ring

private lemma ptNotInOpenSeg_sound {a b p : Int × Int} (hab : a ≠ b)
    (h : ptNotInOpenSegB a b p = true) :
    ofZ p ∉ openSeg (ofZ a) (ofZ b) := by
  rintro ⟨t, ht0, ht1, hpt⟩
  have h1 : (p.1 : ℝ) = (1 - t) * a.1 + t * b.1 := congrArg Prod.fst hpt
  have h2 : (p.2 : ℝ) = (1 - t) * a.2 + t * b.2 := congrArg Prod.snd hpt
  have horR : ((b.1 : ℝ) - a.1) * ((p.2 : ℝ) - a.2) - ((b.2 : ℝ) - a.2) * ((p.1 : ℝ) - a.1) = 0 := by
    rw [h1, h2]; ring
  rw [orientR_eq] at horR
  have horZ : orientZ a b p = 0 := Int.cast_eq_zero.mp horR
  have hx_lo : (min a.1 b.1 : ℝ) ≤ p.1 := by
    rw [h1]
    have ha : (min a.1 b.1 : ℝ) ≤ a.1 := by exact_mod_cast min_le_left a.1 b.1
    have hb : (min a.1 b.1 : ℝ) ≤ b.1 := by exact_mod_cast min_le_right a.1 b.1
    nlinarith
  have hx_hi : (p.1 : ℝ) ≤ max a.1 b.1 := by
    rw [h1]
    have ha : (a.1 : ℝ) ≤ max a.1 b.1 := by exact_mod_cast le_max_left a.1 b.1
    have hb : (b.1 : ℝ) ≤ max a.1 b.1 := by exact_mod_cast le_max_right a.1 b.1
    nlinarith
  have hy_lo : (min a.2 b.2 : ℝ) ≤ p.2 := by
    rw [h2]
    have ha : (min a.2 b.2 : ℝ) ≤ a.2 := by exact_mod_cast min_le_left a.2 b.2
    have hb : (min a.2 b.2 : ℝ) ≤ b.2 := by exact_mod_cast min_le_right a.2 b.2
    nlinarith
  have hy_hi : (p.2 : ℝ) ≤ max a.2 b.2 := by
    rw [h2]
    have ha : (a.2 : ℝ) ≤ max a.2 b.2 := by exact_mod_cast le_max_left a.2 b.2
    have hb : (b.2 : ℝ) ≤ max a.2 b.2 := by exact_mod_cast le_max_right a.2 b.2
    nlinarith
  have hx1 : min a.1 b.1 ≤ p.1 := by exact_mod_cast hx_lo
  have hx2 : p.1 ≤ max a.1 b.1 := by exact_mod_cast hx_hi
  have hy1 : min a.2 b.2 ≤ p.2 := by exact_mod_cast hy_lo
  have hy2 : p.2 ≤ max a.2 b.2 := by exact_mod_cast hy_hi
  have hpa : p ≠ a := by
    intro heq; subst heq
    have h1' : (p.1 : ℝ) = b.1 := by nlinarith
    have h2' : (p.2 : ℝ) = b.2 := by nlinarith
    exact hab (Prod.ext (Int.cast_injective h1') (Int.cast_injective h2'))
  have hpb : p ≠ b := by
    intro heq; subst heq
    have h1' : (a.1 : ℝ) = p.1 := by nlinarith
    have h2' : (a.2 : ℝ) = p.2 := by nlinarith
    exact hab (Prod.ext (Int.cast_injective h1') (Int.cast_injective h2'))
  simp only [ptNotInOpenSegB, horZ, bne_self_eq_false, decide_eq_true hx1,
    decide_eq_true hx2, decide_eq_true hy1, decide_eq_true hy2, Bool.and_self, Bool.not_true,
    beq_eq_false_iff_ne.mpr hpa, beq_eq_false_iff_ne.mpr hpb, Bool.or_self] at h
  cases h

private lemma sameSide_no_inter {a b c d : Int × Int}
    (hs : sameSideStrictB (orientZ a b c) (orientZ a b d) = true)
    {r : ℝ × ℝ} (hr1 : r ∈ openSeg (ofZ a) (ofZ b)) (hr2 : r ∈ openSeg (ofZ c) (ofZ d)) :
    False := by
  rcases hr1 with ⟨t, ht0, ht1, hrt⟩
  rcases hr2 with ⟨s, hs0, hs1, hrs⟩
  have rx1 : r.1 = (1 - t) * a.1 + t * b.1 := congrArg Prod.fst hrt
  have ry1 : r.2 = (1 - t) * a.2 + t * b.2 := congrArg Prod.snd hrt
  have rx2 : r.1 = (1 - s) * c.1 + s * d.1 := congrArg Prod.fst hrs
  have ry2 : r.2 = (1 - s) * c.2 + s * d.2 := congrArg Prod.snd hrs
  have hzero : ((b.1 : ℝ) - a.1) * (r.2 - a.2) - ((b.2 : ℝ) - a.2) * (r.1 - a.1) = 0 := by
    rw [rx1, ry1]; ring
  have hlin : ((b.1 : ℝ) - a.1) * (r.2 - a.2) - ((b.2 : ℝ) - a.2) * (r.1 - a.1) =
      (1 - s) * (orientZ a b c : ℝ) + s * (orientZ a b d : ℝ) := by
    rw [rx2, ry2, ← orientR_eq, ← orientR_eq]; ring
  rw [hlin] at hzero
  simp only [sameSideStrictB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩
  · have h1' : (0 : ℝ) ≤ orientZ a b c := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ orientZ a b d := by exact_mod_cast h2
    have h3' : (0 : ℝ) < orientZ a b c := by exact_mod_cast h3
    nlinarith
  · have h1' : (0 : ℝ) ≤ orientZ a b c := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ orientZ a b d := by exact_mod_cast h2
    have h3' : (0 : ℝ) < orientZ a b d := by exact_mod_cast h3
    nlinarith
  · have h1' : (orientZ a b c : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2' : (orientZ a b d : ℝ) ≤ 0 := by exact_mod_cast h2
    have h3' : (orientZ a b c : ℝ) < 0 := by exact_mod_cast h3
    nlinarith
  · have h1' : (orientZ a b c : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2' : (orientZ a b d : ℝ) ≤ 0 := by exact_mod_cast h2
    have h3' : (orientZ a b d : ℝ) < 0 := by exact_mod_cast h3
    nlinarith

private lemma boxSep_no_inter {x1 x2 y1 y2 : Int} (hle : max x1 x2 ≤ min y1 y2)
    (hne : x1 ≠ x2 ∨ y1 ≠ y2) {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (heq : (1 - t) * (x1 : ℝ) + t * (x2 : ℝ) = (1 - s) * (y1 : ℝ) + s * (y2 : ℝ)) : False := by
  have hleR : ((max x1 x2 : Int) : ℝ) ≤ ((min y1 y2 : Int) : ℝ) := Int.cast_le.mpr hle
  have hx1 : (x1 : ℝ) ≤ ((max x1 x2 : Int) : ℝ) := Int.cast_le.mpr (le_max_left x1 x2)
  have hx2 : (x2 : ℝ) ≤ ((max x1 x2 : Int) : ℝ) := Int.cast_le.mpr (le_max_right x1 x2)
  have hy1 : ((min y1 y2 : Int) : ℝ) ≤ (y1 : ℝ) := Int.cast_le.mpr (min_le_left y1 y2)
  have hy2 : ((min y1 y2 : Int) : ℝ) ≤ (y2 : ℝ) := Int.cast_le.mpr (min_le_right y1 y2)
  have hlhs : (1 - t) * (x1 : ℝ) + t * (x2 : ℝ) ≤ ((max x1 x2 : Int) : ℝ) := by nlinarith
  have hrhs : ((min y1 y2 : Int) : ℝ) ≤ (1 - s) * (y1 : ℝ) + s * (y2 : ℝ) := by nlinarith
  rcases hne with h | h
  · rcases lt_or_gt_of_ne h with hlt | hlt
    · have hsx : (x1 : ℝ) < ((max x1 x2 : Int) : ℝ) := Int.cast_lt.mpr (lt_of_lt_of_le hlt (le_max_right x1 x2))
      have hstr : (1 - t) * (x1 : ℝ) + t * (x2 : ℝ) < ((max x1 x2 : Int) : ℝ) := by nlinarith
      linarith
    · have hsx : (x2 : ℝ) < ((max x1 x2 : Int) : ℝ) := Int.cast_lt.mpr (lt_of_lt_of_le hlt (le_max_left x1 x2))
      have hstr : (1 - t) * (x1 : ℝ) + t * (x2 : ℝ) < ((max x1 x2 : Int) : ℝ) := by nlinarith
      linarith
  · rcases lt_or_gt_of_ne h with hlt | hlt
    · have hsy : ((min y1 y2 : Int) : ℝ) < (y2 : ℝ) := Int.cast_lt.mpr (lt_of_le_of_lt (min_le_left y1 y2) hlt)
      have hstr : ((min y1 y2 : Int) : ℝ) < (1 - s) * (y1 : ℝ) + s * (y2 : ℝ) := by nlinarith
      linarith
    · have hsy : ((min y1 y2 : Int) : ℝ) < (y1 : ℝ) := Int.cast_lt.mpr (lt_of_le_of_lt (min_le_right y1 y2) hlt)
      have hstr : ((min y1 y2 : Int) : ℝ) < (1 - s) * (y1 : ℝ) + s * (y2 : ℝ) := by nlinarith
      linarith

private lemma segDisjoint_sound {a b c d : Int × Int}
    (h : segDisjointB a b c d = true) :
    openSeg (ofZ a) (ofZ b) ∩ openSeg (ofZ c) (ofZ d) = ∅ := by
  ext r; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hr1 hr2
  simp only [segDisjointB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  rcases h with (((((h1 | h2) | ⟨hle, hne⟩) | ⟨hle, hne⟩) | ⟨hle, hne⟩) | ⟨hle, hne⟩)
  · exact sameSide_no_inter h1 hr1 hr2
  · exact sameSide_no_inter h2 hr2 hr1
  · rcases hr1 with ⟨t, ht0, ht1, hrt⟩; rcases hr2 with ⟨s, hs0, hs1, hrs⟩
    exact boxSep_no_inter hle hne ht0 ht1 hs0 hs1 ((congrArg Prod.fst hrt).symm.trans (congrArg Prod.fst hrs))
  · rcases hr1 with ⟨t, ht0, ht1, hrt⟩; rcases hr2 with ⟨s, hs0, hs1, hrs⟩
    exact boxSep_no_inter hle hne.symm hs0 hs1 ht0 ht1 ((congrArg Prod.fst hrs).symm.trans (congrArg Prod.fst hrt))
  · rcases hr1 with ⟨t, ht0, ht1, hrt⟩; rcases hr2 with ⟨s, hs0, hs1, hrs⟩
    exact boxSep_no_inter hle hne ht0 ht1 hs0 hs1 ((congrArg Prod.snd hrt).symm.trans (congrArg Prod.snd hrs))
  · rcases hr1 with ⟨t, ht0, ht1, hrt⟩; rcases hr2 with ⟨s, hs0, hs1, hrs⟩
    exact boxSep_no_inter hle hne.symm hs0 hs1 ht0 ht1 ((congrArg Prod.snd hrs).symm.trans (congrArg Prod.snd hrt))

private def checkInj41 : Bool :=
  (List.finRange 41).all (fun i => (List.finRange 41).all (fun j =>
    i == j || g41CoordsArr.getD i.val (0, 0) != g41CoordsArr.getD j.val (0, 0)))

private def checkAdjEdges41 : Bool :=
  (List.finRange 41).all (fun u => (List.finRange 41).all (fun v =>
    !g41AdjB u.val v.val || (List.finRange 68).any (fun k =>
      let e := g41EdgesArr.getD k.val (0, 0)
      (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val))))

private def checkPtSeg41 : Bool :=
  (List.finRange 68).all (fun k =>
    let e := g41EdgesArr.getD k.val (0, 0)
    (g41CoordsArr.getD e.1 (0, 0) != g41CoordsArr.getD e.2 (0, 0)) &&
    (List.finRange 41).all (fun w =>
      ptNotInOpenSegB (g41CoordsArr.getD e.1 (0, 0)) (g41CoordsArr.getD e.2 (0, 0)) (g41CoordsArr.getD w.val (0, 0))))

private def checkSegDisj41 : Bool :=
  (List.finRange 68).all (fun i => (List.finRange 68).all (fun j =>
    decide (j.val ≤ i.val) ||
    let e1 := g41EdgesArr.getD i.val (0, 0)
    let e2 := g41EdgesArr.getD j.val (0, 0)
    segDisjointB (g41CoordsArr.getD e1.1 (0, 0)) (g41CoordsArr.getD e1.2 (0, 0))
                 (g41CoordsArr.getD e2.1 (0, 0)) (g41CoordsArr.getD e2.2 (0, 0))))

private lemma checkInj41_ok : checkInj41 = true := by decide
private lemma checkAdjEdges41_ok : checkAdjEdges41 = true := by decide
private lemma checkPtSeg41_ok : checkPtSeg41 = true := by decide
private lemma checkSegDisj41_ok : checkSegDisj41 = true := by decide

private lemma g41_adj_edge (u v : Fin 41) (h : G41.Adj u v) :
    ∃ k : Fin 68,
      let e := g41EdgesArr.getD k.val (0, 0)
      (e.1 = u.val ∧ e.2 = v.val) ∨ (e.1 = v.val ∧ e.2 = u.val) := by
  have h1 := List.all_eq_true.mp checkAdjEdges41_ok u (List.mem_finRange u)
  have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
  have hadj : g41AdjB u.val v.val = true := h
  simp only [hadj, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨k, -, hk⟩
  exact ⟨k, hk⟩

private lemma G41_planar : IsPlanar G41 := by
  refine ⟨pos41, ?_, ?_, ?_⟩
  · intro u v huv
    by_contra hne
    have h1 := List.all_eq_true.mp checkInj41_ok u (List.mem_finRange u)
    have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h2
    rcases h2 with heq | hcne
    · exact hne heq
    · apply hcne
      have hx : ((g41CoordsArr.getD u.val (0, 0)).1 : ℝ) = (g41CoordsArr.getD v.val (0, 0)).1 := congrArg Prod.fst huv
      have hy : ((g41CoordsArr.getD u.val (0, 0)).2 : ℝ) = (g41CoordsArr.getD v.val (0, 0)).2 := congrArg Prod.snd huv
      exact Prod.ext (Int.cast_injective hx) (Int.cast_injective hy)
  · intro u v w huv
    rcases g41_adj_edge u v huv with ⟨k, hk⟩
    have h1 := List.all_eq_true.mp checkPtSeg41_ok k (List.mem_finRange k)
    simp only [Bool.and_eq_true, bne_iff_ne] at h1
    have hpt := List.all_eq_true.mp h1.2 w (List.mem_finRange w)
    have hsound := ptNotInOpenSeg_sound h1.1 hpt
    rcases hk with ⟨he1, he2⟩ | ⟨he1, he2⟩
    · simp only [pos41, ← he1, ← he2]; exact hsound
    · rw [openSeg_symm]; simp only [pos41, ← he1, ← he2]; exact hsound
  · intro u₁ v₁ u₂ v₂ h12 h34 hne1 hne2
    rcases g41_adj_edge u₁ v₁ h12 with ⟨k₁, hk₁⟩
    rcases g41_adj_edge u₂ v₂ h34 with ⟨k₂, hk₂⟩
    have hk_ne : k₁ ≠ k₂ := by
      intro heq; subst heq
      rcases hk₁ with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hk₂ with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact hne1.elim (fun h => h (Fin.ext (a1.symm.trans b1))) (fun h => h (Fin.ext (a2.symm.trans b2)))
      · exact hne2.elim (fun h => h (Fin.ext (a1.symm.trans b1))) (fun h => h (Fin.ext (a2.symm.trans b2)))
      · exact hne2.elim (fun h => h (Fin.ext (a2.symm.trans b2))) (fun h => h (Fin.ext (a1.symm.trans b1)))
      · exact hne1.elim (fun h => h (Fin.ext (a2.symm.trans b2))) (fun h => h (Fin.ext (a1.symm.trans b1)))
    have hseg_eq : ∀ (a b : Fin 41) (k : Fin 68),
        ((g41EdgesArr.getD k.val (0, 0)).1 = a.val ∧ (g41EdgesArr.getD k.val (0, 0)).2 = b.val) ∨
        ((g41EdgesArr.getD k.val (0, 0)).1 = b.val ∧ (g41EdgesArr.getD k.val (0, 0)).2 = a.val) →
        openSeg (pos41 a) (pos41 b) =
        openSeg (ofZ (g41CoordsArr.getD (g41EdgesArr.getD k.val (0, 0)).1 (0, 0)))
                (ofZ (g41CoordsArr.getD (g41EdgesArr.getD k.val (0, 0)).2 (0, 0))) := by
      intro a b k hk
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp only [pos41, ← h1, ← h2]
      · rw [openSeg_symm]; simp only [pos41, ← h1, ← h2]
    rw [hseg_eq u₁ v₁ k₁ hk₁, hseg_eq u₂ v₂ k₂ hk₂]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk_ne) with hlt | hlt
    · have h1 := List.all_eq_true.mp checkSegDisj41_ok k₁ (List.mem_finRange k₁)
      have h2 := List.all_eq_true.mp h1 k₂ (List.mem_finRange k₂)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      exact segDisjoint_sound (h2.resolve_left (by omega))
    · rw [Set.inter_comm]
      have h1 := List.all_eq_true.mp checkSegDisj41_ok k₂ (List.mem_finRange k₂)
      have h2 := List.all_eq_true.mp h1 k₁ (List.mem_finRange k₁)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
      exact segDisjoint_sound (h2.resolve_left (by omega))

/-! ## Part B: Every vertex-deleted subgraph G41 - v is Hamiltonian -/

private def checkDistinctMask (c : Array Nat) : Nat → Nat → Bool
  | 0, _ => true
  | k + 1, mask =>
    let x := c.getD k 0
    !Nat.testBit mask x && checkDistinctMask c k (mask ||| (1 <<< x))

private lemma checkDistinctMask_not_in (c : Array Nat) (n : Nat) :
    ∀ mask y : Nat, checkDistinctMask c n mask = true → Nat.testBit mask y = true →
      ∀ i : Nat, i < n → c.getD i 0 ≠ y := by
  induction n with
  | zero => intro _ _ _ _ _ hi; omega
  | succ k ih =>
    intro mask y hchk hbit i hi
    simp only [checkDistinctMask, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    by_cases hik : i < k
    · apply ih (mask ||| (1 <<< c.getD k 0)) y hchk.2 _ i hik
      rw [Nat.testBit_or, hbit, Bool.true_or]
    · have hieq : i = k := by omega
      subst hieq
      intro heq; rw [heq, hbit] at hchk; cases hchk.1

private lemma checkDistinctMask_inj (c : Array Nat) (n : Nat) :
    ∀ mask : Nat, checkDistinctMask c n mask = true →
      ∀ i j : Nat, i < j → j < n → c.getD i 0 ≠ c.getD j 0 := by
  induction n with
  | zero => intro _ _ _ _ _ hj; omega
  | succ k ih =>
    intro mask hchk i j hij hj
    simp only [checkDistinctMask, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    by_cases hjk : j < k
    · exact ih _ hchk.2 i j hij hjk
    · have hjeq : j = k := by omega
      subst hjeq
      apply checkDistinctMask_not_in c j (mask ||| (1 <<< c.getD j 0)) (c.getD j 0) hchk.2 _ i hij
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, decide_eq_true (le_refl _), Nat.sub_self]
      simp

private def checkCycles41 : Bool :=
  (List.finRange 41).all (fun v =>
    let c := g41CyclesArr.getD v.val #[]
    (c.size == 40) &&
    checkDistinctMask c 40 0 &&
    (List.finRange 40).all (fun i =>
      let a := c.getD i.val 0
      let b := c.getD ((i.val + 1) % 40) 0
      decide (a < 41) && (a != v.val) && g41AdjB a b))

private lemma checkCycles41_ok : checkCycles41 = true := by decide

private lemma G41_minus_ham (v : Fin 41) : IsHamiltonian (G41.induce {w : Fin 41 | w ≠ v}) := by
  have hcard : Fintype.card {w : Fin 41 | w ≠ v} = 40 := by
    have h1 : Fintype.card {w : Fin 41 | w ≠ v} = (Finset.univ.filter (fun w : Fin 41 => w ≠ v)).card :=
      Fintype.card_subtype _
    rw [h1]
    have h2 : Finset.univ.filter (fun w : Fin 41 => w ≠ v) = (Finset.univ : Finset (Fin 41)).erase v := by
      ext x; simp [Finset.mem_erase]
    rw [h2, Finset.card_erase_of_mem (Finset.mem_univ v)]
    decide
  have hchk := List.all_eq_true.mp checkCycles41_ok v (List.mem_finRange v)
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨_, hnodup⟩, hstep⟩
  have hlt : ∀ i : Fin 40, (g41CyclesArr.getD v.val #[]).getD i.val 0 < 41 := by
    intro i
    have hi := List.all_eq_true.mp hstep i (List.mem_finRange i)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.1.1
  have hnev : ∀ i : Fin 40, (⟨(g41CyclesArr.getD v.val #[]).getD i.val 0, hlt i⟩ : Fin 41) ≠ v := by
    intro i
    have hi := List.all_eq_true.mp hstep i (List.mem_finRange i)
    simp only [Bool.and_eq_true, bne_iff_ne] at hi
    intro heq; exact hi.1.2 (congrArg Fin.val heq)
  let g : Fin 40 → {w : Fin 41 | w ≠ v} := fun i =>
    ⟨⟨(g41CyclesArr.getD v.val #[]).getD i.val 0, hlt i⟩, hnev i⟩
  have hginj : Function.Injective g := by
    intro i j hij
    by_contra hne
    have hval : (g41CyclesArr.getD v.val #[]).getD i.val 0 = (g41CyclesArr.getD v.val #[]).getD j.val 0 :=
      congrArg (fun x => x.val.val) hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hlt'
    · exact checkDistinctMask_inj _ 40 0 hnodup i.val j.val hlt' j.isLt hval
    · exact checkDistinctMask_inj _ 40 0 hnodup j.val i.val hlt' i.isLt hval.symm
  have hgbij : Function.Bijective g := by
    have hcard_eq : Fintype.card (Fin 40) = Fintype.card {w : Fin 41 | w ≠ v} := by
      rw [Fintype.card_fin, hcard]
    exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hginj, hcard_eq⟩
  let e : Fin (Fintype.card {w : Fin 41 | w ≠ v}) ≃ {w : Fin 41 | w ≠ v} :=
    (finCongr hcard).trans (Equiv.ofBijective g hgbij)
  refine ⟨by omega, e, ?_⟩
  intro i
  have hi := List.all_eq_true.mp hstep (finCongr hcard i) (List.mem_finRange _)
  simp only [Bool.and_eq_true] at hi
  have heq_idx : (finCongr hcard ⟨(i.val + 1) % Fintype.card {w : Fin 41 | w ≠ v}, Nat.mod_lt _ (by omega)⟩).val =
      ((finCongr hcard i).val + 1) % 40 := by
    simp [finCongr, hcard]
  show g41AdjB (g (finCongr hcard i)).val.val
               (g (finCongr hcard ⟨(i.val + 1) % Fintype.card {w : Fin 41 | w ≠ v}, Nat.mod_lt _ (by omega)⟩)).val.val = true
  dsimp only [g]
  rw [heq_idx]
  exact hi.2

/-! ## Part C: G37 is not Hamiltonian (Algebraic Grinberg Theorem) -/

private def e37U (e : Fin 60) : Nat := (g37EdgesArr.getD e.val (0, 0)).1
private def e37V (e : Fin 60) : Nat := (g37EdgesArr.getD e.val (0, 0)).2
private def f37_1 (e : Fin 60) : Nat := (g37E2FArr.getD e.val (0, 0)).1
private def f37_2 (e : Fin 60) : Nat := (g37E2FArr.getD e.val (0, 0)).2

private def inc37 (v : Fin 37) (e : Fin 60) : Bool :=
  (e37U e == v.val) || (e37V e == v.val)

private def faceHas (fa : Fin 25) (e : Fin 60) : Bool :=
  (f37_1 e == fa.val) || (f37_2 e == fa.val)

private def xorList {α : Type*} (f : α → Bool) (l : List α) : Bool :=
  l.foldl (fun acc x => xor acc (f x)) false

private lemma foldl_xor_shift {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (xorList f l) := by
  induction l generalizing init with
  | nil => simp [xorList]
  | cons a tl ih =>
    simp only [xorList, List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

private lemma xorList_cons {α : Type*} (f : α → Bool) (a : α) (l : List α) :
    xorList f (a :: l) = xor (f a) (xorList f l) := by
  simp only [xorList, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_shift f l (f a)

private lemma xorList_xor {α : Type*} (f g : α → Bool) (l : List α) :
    xorList (fun x => xor (f x) (g x)) l = xor (xorList f l) (xorList g l) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [xorList_cons, xorList_cons, xorList_cons, ih]
    cases f a <;> cases g a <;> cases xorList f tl <;> cases xorList g tl <;> rfl

private lemma xorList_false {α : Type*} (f : α → Bool) (l : List α) (h : ∀ x ∈ l, f x = false) :
    xorList f l = false := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [xorList_cons, h a (List.mem_cons_self), Bool.false_xor]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private lemma xorList_congr {α : Type*} {f g : α → Bool} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : xorList f l = xorList g l := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [xorList_cons, xorList_cons, h a (List.mem_cons_self)]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma xorList_single {α : Type*} {f : α → Bool} {l : List α} (hl : l.Nodup)
    {a : α} (ha : a ∈ l) (h0 : ∀ x ∈ l, x ≠ a → f x = false) :
    xorList f l = f a := by
  induction l with
  | nil => cases ha
  | cons b tl ih =>
    rw [List.nodup_cons] at hl
    rw [xorList_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · rw [xorList_false f tl (fun x hx => h0 x (List.mem_cons_of_mem _ hx) (fun heq => hl.1 (heq ▸ hx))),
          Bool.xor_false]
    · have hba : b ≠ a := fun heq => hl.1 (heq ▸ hmem)
      rw [h0 b (List.mem_cons_self) hba, Bool.false_xor]
      exact ih hl.2 hmem (fun x hx hne => h0 x (List.mem_cons_of_mem _ hx) hne)

private lemma xorList_pair {α : Type*} {f : α → Bool} {l : List α} (hl : l.Nodup)
    {a b : α} (hab : a ≠ b) (ha : a ∈ l) (hb : b ∈ l)
    (h0 : ∀ x ∈ l, x ≠ a → x ≠ b → f x = false) :
    xorList f l = xor (f a) (f b) := by
  induction l with
  | nil => cases ha
  | cons c tl ih =>
    rw [List.nodup_cons] at hl
    rw [xorList_cons]
    rcases List.mem_cons.mp ha with rfl | ham
    · have hbm : b ∈ tl := (List.mem_cons.mp hb).resolve_left hab.symm
      rw [xorList_single hl.2 hbm (fun x hx hxb =>
        h0 x (List.mem_cons_of_mem _ hx) (fun hxa => hl.1 (hxa ▸ hx)) hxb)]
    · rcases List.mem_cons.mp hb with rfl | hbm
      · rw [xorList_single hl.2 ham (fun x hx hxa =>
          h0 x (List.mem_cons_of_mem _ hx) hxa (fun hxb => hl.1 (hxb ▸ hx))), Bool.xor_comm]
      · have hca : c ≠ a := fun h => hl.1 (h ▸ ham)
        have hcb : c ≠ b := fun h => hl.1 (h ▸ hbm)
        rw [h0 c (List.mem_cons_self) hca hcb, Bool.false_xor]
        exact ih hl.2 ham hbm (fun x hx h1 h2 => h0 x (List.mem_cons_of_mem _ hx) h1 h2)

private lemma xorList_swap {α β : Type*} (f : α → β → Bool) (la : List α) (lb : List β) :
    xorList (fun a => xorList (fun b => f a b) lb) la =
    xorList (fun b => xorList (fun a => f a b) la) lb := by
  induction la with
  | nil => symm; exact xorList_false _ lb (fun _ _ => rfl)
  | cons a tl ih =>
    rw [xorList_cons, ih]
    have hstep : xorList (fun b => xorList (fun x => f x b) (a :: tl)) lb =
        xorList (fun b => xor (f a b) (xorList (fun x => f x b) tl)) lb :=
      xorList_congr (fun b _ => xorList_cons (fun x => f x b) a tl)
    rw [hstep, xorList_xor]

private lemma xorList_and_const {α : Type*} (c : Bool) (f : α → Bool) (l : List α) :
    xorList (fun x => c && f x) l = (c && xorList f l) := by
  cases c
  · simp only [Bool.false_and]; exact xorList_false _ l (fun _ _ => rfl)
  · simp only [Bool.true_and]

private def checkG37Edges : Bool :=
  (List.finRange 60).all (fun e =>
    decide (e37U e < 37) && decide (e37V e < 37) && decide (e37U e < e37V e) &&
    decide (f37_1 e < 25) && decide (f37_2 e < 25) && (f37_1 e != f37_2 e) &&
    g37AdjB (e37U e) (e37V e)) &&
  (List.finRange 60).all (fun e1 => (List.finRange 60).all (fun e2 =>
    e1 == e2 || !(e37U e1 == e37U e2 && e37V e1 == e37V e2))) &&
  (List.finRange 37).all (fun u => (List.finRange 37).all (fun v =>
    !g37AdjB u.val v.val || (List.finRange 60).any (fun e =>
      (e37U e == u.val && e37V e == v.val) || (e37U e == v.val && e37V e == u.val))))

private def faceParityAux (fa : Fin 25) (l : List (Fin 60)) : Nat :=
  l.foldl (fun m e => if faceHas fa e then m ^^^ (1 <<< e37U e) ^^^ (1 <<< e37V e) else m) 0

private def checkG37FacesEvenFast : Bool :=
  (List.finRange 25).all (fun fa => faceParityAux fa (List.finRange 60) == 0)

private lemma checkG37FacesEvenFast_ok : checkG37FacesEvenFast = true := by decide

private lemma testBit_faceParityAux (fa : Fin 25) (v : Fin 37) (l : List (Fin 60))
    (hlt : ∀ e ∈ l, e37U e ≠ e37V e) :
    ∀ init : Nat,
      Nat.testBit (l.foldl (fun m e => if faceHas fa e then m ^^^ (1 <<< e37U e) ^^^ (1 <<< e37V e) else m) init) v.val =
      xor (Nat.testBit init v.val) (xorList (fun e => inc37 v e && faceHas fa e) l) := by
  induction l with
  | nil => intro init; simp [xorList]
  | cons e tl ih =>
    intro init
    rw [List.foldl_cons, xorList_cons, ih (fun e' he' => hlt e' (List.mem_cons_of_mem e he'))]
    have hne : e37U e ≠ e37V e := hlt e List.mem_cons_self
    cases hfa : faceHas fa e
    · simp
    · simp only [Bool.and_true, ite_true, Nat.testBit_xor, Nat.testBit_shiftLeft, Bool.xor_assoc]
      congr 1
      rw [← Bool.xor_assoc]
      congr 1
      have hbit : ∀ a : Nat, (decide (v.val ≥ a) && Nat.testBit 1 (v.val - a)) = (a == v.val) := by
        intro a; by_cases h : a = v.val
        · subst h; simp
        · by_cases hle : a ≤ v.val
          · have h0 : Nat.testBit 1 (v.val - a) = false := by
              rcases Nat.exists_eq_succ_of_ne_zero (by omega : v.val - a ≠ 0) with ⟨m, hm⟩
              rw [hm]; simp [Nat.testBit_succ]
            simp [h, h0]
          · have hnot : ¬ (v.val ≥ a) := by omega
            simp [h, hnot]
      rw [hbit (e37U e), hbit (e37V e)]
      dsimp only [inc37]
      cases h1 : (e37U e == v.val) <;> cases h2 : (e37V e == v.val)
      · rfl
      · rfl
      · rfl
      · exfalso; exact hne ((beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm)

private def checkG37DualPaths : Bool :=
  (List.finRange 60).all (fun e0 =>
    !Nat.testBit g37D37Mask e0.val ||
    (List.finRange 60).all (fun e =>
      xor (Nat.testBit (g37PathMaskArr.getD (f37_1 e0) 0) e.val)
          (Nat.testBit (g37PathMaskArr.getD (f37_2 e0) 0) e.val) == (e == e0)))

private def inc37Nat (v e : Nat) : Bool :=
  let ep := g37EdgesArr.getD e (0, 0)
  (ep.1 == v) || (ep.2 == v)

private def checkG37PeelClean : Bool :=
  (List.finRange 36).all (fun k =>
    let p := g37PeelArr.getD k.val (0, 0)
    decide (p.1 < 37) && decide (p.2 < 60) && inc37Nat p.1 p.2 &&
    (List.finRange 60).all (fun e =>
      !inc37Nat p.1 e.val || (e.val == p.2) ||
      Nat.testBit g37D37Mask e.val ||
      (List.finRange 36).any (fun j => decide (j.val < k.val) && (g37PeelArr.getD j.val (0, 0)).2 == e.val))) &&
  (List.finRange 60).all (fun e =>
    Nat.testBit g37D37Mask e.val ||
    (List.finRange 36).any (fun k => (g37PeelArr.getD k.val (0, 0)).2 == e.val))

private def checkG37DualTree : Bool :=
  (g37DualDepthArr.getD 0 0 == 0) &&
  (List.finRange 25).all (fun fa =>
    fa.val == 0 ||
    let par := g37DualParentArr.getD fa.val 0
    let pe := g37DualPEdgeArr.getD fa.val 0
    let ef := g37E2FArr.getD pe (0, 0)
    decide (par < 25) && decide (pe < 60) &&
    decide (g37DualDepthArr.getD par 0 < g37DualDepthArr.getD fa.val 0) &&
    ((ef.1 == fa.val && ef.2 == par) || (ef.1 == par && ef.2 == fa.val)))

private def faceDeg37 (fa : Fin 25) : Nat :=
  (Finset.univ.filter (fun e : Fin 60 => faceHas fa e = true)).card

private def checkG37FaceDegs : Bool :=
  (List.finRange 25).all (fun fa =>
    let deg := (List.finRange 60).countP (fun e => faceHas fa e)
    if fa.val < 20 then deg == 5 else deg == 4)

private lemma checkG37Edges_ok : checkG37Edges = true := by decide
private lemma checkG37DualPaths_ok : checkG37DualPaths = true := by decide
private lemma checkG37PeelClean_ok : checkG37PeelClean = true := by decide
private lemma checkG37DualTree_ok : checkG37DualTree = true := by decide
private lemma checkG37FaceDegs_ok : checkG37FaceDegs = true := by decide

private lemma f37_ne (e : Fin 60) : f37_1 e ≠ f37_2 e := by
  have h := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp checkG37Edges_ok).1
  have h1 := List.all_eq_true.mp h.1 e (List.mem_finRange e)
  simp only [Bool.and_eq_true, bne_iff_ne] at h1
  exact h1.1.2

private lemma f37_1_lt (e : Fin 60) : f37_1 e < 25 := by
  have h := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp checkG37Edges_ok).1
  have h1 := List.all_eq_true.mp h.1 e (List.mem_finRange e)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1.1.1.2

private lemma f37_2_lt (e : Fin 60) : f37_2 e < 25 := by
  have h := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp checkG37Edges_ok).1
  have h1 := List.all_eq_true.mp h.1 e (List.mem_finRange e)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1.1.2

private lemma e37_lt (e : Fin 60) : e37U e < 37 ∧ e37V e < 37 ∧ e37U e < e37V e := by
  have h := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp checkG37Edges_ok).1
  have h1 := List.all_eq_true.mp h.1 e (List.mem_finRange e)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1.1.1.1.1, h1.1.1.1.1.1.2, h1.1.1.1.1.2⟩

private lemma e37_unique {e1 e2 : Fin 60} (hu : e37U e1 = e37U e2) (hv : e37V e1 = e37V e2) : e1 = e2 := by
  have h := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp checkG37Edges_ok).1
  have h1 := List.all_eq_true.mp h.2 e1 (List.mem_finRange e1)
  have h2 := List.all_eq_true.mp h1 e2 (List.mem_finRange e2)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h2
  rcases h2 with heq | (hnu | hnv)
  · exact heq
  · exact absurd hu hnu
  · exact absurd hv hnv

private lemma e37_of_adj (u v : Fin 37) (h : G37.Adj u v) :
    ∃! e : Fin 60, (e37U e = u.val ∧ e37V e = v.val) ∨ (e37U e = v.val ∧ e37V e = u.val) := by
  have hall := ((Bool.and_eq_true _ _).mp checkG37Edges_ok).2
  have h1 := List.all_eq_true.mp hall u (List.mem_finRange u)
  have h2 := List.all_eq_true.mp h1 v (List.mem_finRange v)
  have hadj : g37AdjB u.val v.val = true := h
  simp only [hadj, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h2
  rcases h2 with ⟨e, -, he⟩
  refine ⟨e, he, ?_⟩
  intro e' he'
  have hlt := e37_lt e
  have hlt' := e37_lt e'
  rcases he with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases he' with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact e37_unique (b1.trans a1.symm) (b2.trans a2.symm)
  · omega
  · omega
  · exact e37_unique (b1.trans a1.symm) (b2.trans a2.symm)

private def f37_1F (e : Fin 60) : Fin 25 := ⟨f37_1 e, f37_1_lt e⟩
private def f37_2F (e : Fin 60) : Fin 25 := ⟨f37_2 e, f37_2_lt e⟩

private lemma g37_face_even (fa : Fin 25) (v : Fin 37) :
    xorList (fun e => inc37 v e && faceHas fa e) (List.finRange 60) = false := by
  have hzero := beq_iff_eq.mp (List.all_eq_true.mp checkG37FacesEvenFast_ok fa (List.mem_finRange fa))
  have htb := testBit_faceParityAux fa v (List.finRange 60) (fun e _ => ne_of_lt (e37_lt e).2.2) 0
  change Nat.testBit (faceParityAux fa (List.finRange 60)) v.val = _ at htb
  rw [hzero, Nat.zero_testBit, Bool.false_xor] at htb
  exact htb.symm

private lemma cut_even (A : Fin 25 → Bool) (v : Fin 37) :
    xorList (fun e => inc37 v e && xor (A (f37_1F e)) (A (f37_2F e))) (List.finRange 60) = false := by
  have hrep : ∀ e : Fin 60, xor (A (f37_1F e)) (A (f37_2F e)) =
      xorList (fun fa => faceHas fa e && A fa) (List.finRange 25) := by
    intro e
    have hne : f37_1F e ≠ f37_2F e := fun h => f37_ne e (congrArg Fin.val h)
    rw [xorList_pair (List.nodup_finRange 25) hne (List.mem_finRange _) (List.mem_finRange _) (by
      intro fa _ h1 h2
      have hf : faceHas fa e = false := by
        simp only [faceHas, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h => h1 (Fin.ext h.symm), fun h => h2 (Fin.ext h.symm)⟩
      simp [hf])]
    have hf1 : faceHas (f37_1F e) e = true := by simp [faceHas, f37_1F]
    have hf2 : faceHas (f37_2F e) e = true := by simp [faceHas, f37_2F]
    simp [hf1, hf2]
  have hcongr : xorList (fun e => inc37 v e && xor (A (f37_1F e)) (A (f37_2F e))) (List.finRange 60) =
      xorList (fun e => xorList (fun fa => A fa && (inc37 v e && faceHas fa e)) (List.finRange 25)) (List.finRange 60) := by
    apply xorList_congr; intro e _
    rw [hrep e, ← xorList_and_const (inc37 v e)]
    apply xorList_congr; intro fa _
    cases inc37 v e <;> cases faceHas fa e <;> cases A fa <;> rfl
  rw [hcongr, xorList_swap]
  apply xorList_false; intro fa _
  rw [xorList_and_const, g37_face_even fa v, Bool.and_false]

private lemma dual_const_of_edges {P : Fin 25 → Bool}
    (h : ∀ e : Fin 60, P (f37_1F e) = P (f37_2F e)) : ∀ fa : Fin 25, P fa = P 0 := by
  have haux : ∀ d : Nat, ∀ fa : Fin 25, g37DualDepthArr.getD fa.val 0 ≤ d → P fa = P 0 := by
    intro d
    induction d with
    | zero =>
      intro fa hd
      have h0 := ((Bool.and_eq_true _ _).mp checkG37DualTree_ok).2
      by_cases hfa : fa.val = 0
      · exact congrArg P (Fin.ext hfa)
      · exfalso
        have h1 := List.all_eq_true.mp h0 fa (List.mem_finRange fa)
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
        have hlt := (h1.resolve_left hfa).1.2
        omega
    | succ d ih =>
      intro fa hd
      by_cases hfa : fa.val = 0
      · exact congrArg P (Fin.ext hfa)
      · have h0 := ((Bool.and_eq_true _ _).mp checkG37DualTree_ok).2
        have h1 := List.all_eq_true.mp h0 fa (List.mem_finRange fa)
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h1
        rcases h1.resolve_left hfa with ⟨⟨⟨hpar, hpe⟩, hdep⟩, hef⟩
        let parF : Fin 25 := ⟨g37DualParentArr.getD fa.val 0, hpar⟩
        let peF : Fin 60 := ⟨g37DualPEdgeArr.getD fa.val 0, hpe⟩
        have hstep : P fa = P parF := by
          have he := h peF
          rcases hef with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hf1 : f37_1F peF = fa := Fin.ext h1
            have hf2 : f37_2F peF = parF := Fin.ext h2
            rw [hf1, hf2] at he; exact he
          · have hf1 : f37_1F peF = parF := Fin.ext h1
            have hf2 : f37_2F peF = fa := Fin.ext h2
            rw [hf1, hf2] at he; exact he.symm
        rw [hstep]
        exact ih parF (by dsimp [parF]; omega)
  intro fa
  exact haux (g37DualDepthArr.getD fa.val 0) fa (le_refl _)

private lemma dual_connected_edges_ge (U : Finset (Fin 25)) (hU : U.Nonempty)
    (hconn : ∀ A : Finset (Fin 25), A ⊆ U → A.Nonempty → (U \ A).Nonempty →
      ∃ e : Fin 60, (f37_1F e ∈ A ∧ f37_2F e ∈ U \ A) ∨ (f37_2F e ∈ A ∧ f37_1F e ∈ U \ A)) :
    U.card - 1 ≤ (Finset.univ.filter (fun e : Fin 60 => f37_1F e ∈ U ∧ f37_2F e ∈ U)).card := by
  have hbuild : ∀ k : Nat, ∀ W : Finset (Fin 25), W ⊆ U → W.Nonempty → (U \ W).card = k →
      ∃ E : Finset (Fin 60),
        (∀ e ∈ E, f37_1F e ∈ U ∧ f37_2F e ∈ U) ∧
        (∀ e ∈ E, ¬ (f37_1F e ∈ W ∧ f37_2F e ∈ W)) ∧
        E.card = k := by
    intro k
    induction k with
    | zero =>
      intro W _ _ _
      exact ⟨∅, by simp, by simp, rfl⟩
    | succ k ih =>
      intro W hWU hWne hcard
      have hdiff_ne : (U \ W).Nonempty := Finset.card_pos.mp (by omega)
      rcases hconn W hWU hWne hdiff_ne with ⟨e0, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · let x := f37_2F e0
        have hxU : x ∈ U := (Finset.mem_sdiff.mp h2).1
        have hxW : x ∉ W := (Finset.mem_sdiff.mp h2).2
        have hW'U : insert x W ⊆ U := Finset.insert_subset hxU hWU
        have hdiff' : U \ insert x W = (U \ W).erase x := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hcard' : (U \ insert x W).card = k := by
          rw [hdiff', Finset.card_erase_of_mem h2, hcard]; omega
        rcases ih (insert x W) hW'U (Finset.insert_nonempty x W) hcard' with ⟨E', hE'U, hE'out, hE'c⟩
        have he0_notE' : e0 ∉ E' := by
          intro hmem
          exact hE'out e0 hmem ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_self x W⟩
        refine ⟨insert e0 E', ?_, ?_, by rw [Finset.card_insert_of_notMem he0_notE', hE'c]⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | hmem
          · exact ⟨hWU h1, hxU⟩
          · exact hE'U e hmem
        · intro e he ⟨ha, hb⟩; rcases Finset.mem_insert.mp he with rfl | hmem
          · exact hxW hb
          · exact hE'out e hmem ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
      · let x := f37_1F e0
        have hxU : x ∈ U := (Finset.mem_sdiff.mp h2).1
        have hxW : x ∉ W := (Finset.mem_sdiff.mp h2).2
        have hW'U : insert x W ⊆ U := Finset.insert_subset hxU hWU
        have hdiff' : U \ insert x W = (U \ W).erase x := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hcard' : (U \ insert x W).card = k := by
          rw [hdiff', Finset.card_erase_of_mem h2, hcard]; omega
        rcases ih (insert x W) hW'U (Finset.insert_nonempty x W) hcard' with ⟨E', hE'U, hE'out, hE'c⟩
        have he0_notE' : e0 ∉ E' := by
          intro hmem
          exact hE'out e0 hmem ⟨Finset.mem_insert_self x W, Finset.mem_insert_of_mem h1⟩
        refine ⟨insert e0 E', ?_, ?_, by rw [Finset.card_insert_of_notMem he0_notE', hE'c]⟩
        · intro e he; rcases Finset.mem_insert.mp he with rfl | hmem
          · exact ⟨hxU, hWU h1⟩
          · exact hE'U e hmem
        · intro e he ⟨ha, hb⟩; rcases Finset.mem_insert.mp he with rfl | hmem
          · exact hxW ha
          · exact hE'out e hmem ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb⟩
  rcases hU with ⟨u0, hu0⟩
  have hsub : ({u0} : Finset (Fin 25)) ⊆ U := Finset.singleton_subset_iff.mpr hu0
  have hdiff_c : (U \ {u0}).card = U.card - 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_singleton]
  rcases hbuild (U.card - 1) {u0} hsub (Finset.singleton_nonempty u0) hdiff_c with ⟨E, hEU, _, hEc⟩
  rw [← hEc]
  apply Finset.card_le_card
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hEU e he⟩

private lemma G37_not_ham : ¬ IsHamiltonian G37 := by
  rintro ⟨_, f, hf⟩
  have hcard37 : Fintype.card (Fin 37) = 37 := Fintype.card_fin 37
  let g : Fin 37 ≃ Fin 37 := (finCongr hcard37.symm).trans f
  let next37 : Fin 37 → Fin 37 := fun i => ⟨(i.val + 1) % 37, Nat.mod_lt _ (by decide)⟩
  let prev37 : Fin 37 → Fin 37 := fun i => ⟨(i.val + 36) % 37, Nat.mod_lt _ (by decide)⟩
  have hg : ∀ i : Fin 37, G37.Adj (g i) (g (next37 i)) := by
    intro i
    have h1 := hf (finCongr hcard37.symm i)
    have h2 : (finCongr hcard37.symm (next37 i)) = ⟨((finCongr hcard37.symm i).val + 1) % Fintype.card (Fin 37), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [finCongr, next37, hcard37]
    simpa [g, h2] using h1
  have hprev_next : ∀ i : Fin 37, next37 (prev37 i) = i := by
    intro i; ext; dsimp [next37, prev37]; omega
  have hnext_prev : ∀ i : Fin 37, prev37 (next37 i) = i := by
    intro i; ext; dsimp [next37, prev37]; omega
  let cycE : Fin 37 → Fin 60 := fun i => Classical.choose (e37_of_adj (g i) (g (next37 i)) (hg i))
  have hcycE_spec : ∀ i : Fin 37,
      (e37U (cycE i) = (g i).val ∧ e37V (cycE i) = (g (next37 i)).val) ∨
      (e37U (cycE i) = (g (next37 i)).val ∧ e37V (cycE i) = (g i).val) :=
    fun i => (Classical.choose_spec (e37_of_adj (g i) (g (next37 i)) (hg i))).1
  have hcycE_inj : Function.Injective cycE := by
    intro i j hij
    have hi := hcycE_spec i
    have hj := hcycE_spec j
    rw [hij] at hi
    rcases hi with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hj with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact g.injective (Fin.ext (a1.symm.trans b1))
    · have h1 : i = next37 j := g.injective (Fin.ext (a1.symm.trans b1))
      have h2 : next37 i = j := g.injective (Fin.ext (a2.symm.trans b2))
      exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp [next37] at *; omega
    · have h1 : next37 i = j := g.injective (Fin.ext (a1.symm.trans b1))
      have h2 : i = next37 j := g.injective (Fin.ext (a2.symm.trans b2))
      exfalso; have := congrArg Fin.val h1; have := congrArg Fin.val h2; dsimp [next37] at *; omega
    · exact g.injective (Fin.ext (a2.symm.trans b2))
  let inC : Fin 60 → Bool := fun e => (List.finRange 37).any (fun i => cycE i == e)
  have hinC_iff : ∀ e : Fin 60, inC e = true ↔ ∃ i : Fin 37, cycE i = e := by
    intro e; simp [inC]
  have hinC_card : (Finset.univ.filter (fun e : Fin 60 => inC e = true)).card = 37 := by
    have heq : Finset.univ.filter (fun e : Fin 60 => inC e = true) = Finset.univ.image cycE := by
      ext e; simp [hinC_iff]
    rw [heq, Finset.card_image_of_injective _ hcycE_inj, Finset.card_fin]
  have hinc_cyc : ∀ (v : Fin 37) (e : Fin 60), inc37 v e = true → inC e = true →
      e = cycE (g.symm v) ∨ e = cycE (prev37 (g.symm v)) := by
    intro v e hinc hc
    rcases (hinC_iff e).mp hc with ⟨i, rfl⟩
    have hsp := hcycE_spec i
    simp only [inc37, Bool.or_eq_true, beq_iff_eq] at hinc
    rcases hsp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hinc with hu | hv
    · left; congr 1; apply g.injective; rw [g.apply_symm_apply]; exact Fin.ext (a1.symm.trans hu)
    · right; congr 1; rw [← hnext_prev i]; congr 1; apply g.injective; rw [g.apply_symm_apply]; exact Fin.ext (a2.symm.trans hv)
    · right; congr 1; rw [← hnext_prev i]; congr 1; apply g.injective; rw [g.apply_symm_apply]; exact Fin.ext (a1.symm.trans hu)
    · left; congr 1; apply g.injective; rw [g.apply_symm_apply]; exact Fin.ext (a2.symm.trans hv)
  have hinc_cyc_self : ∀ i : Fin 37, inc37 (g i) (cycE i) = true ∧ inc37 (g (next37 i)) (cycE i) = true := by
    intro i; rcases hcycE_spec i with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [inc37, a1, a2]
  have hcyc_two_ne : ∀ v : Fin 37, cycE (g.symm v) ≠ cycE (prev37 (g.symm v)) := by
    intro v h
    have h1 := congrArg Fin.val (hcycE_inj h)
    dsimp [prev37] at h1; omega
  have hinC_deg2 : ∀ v : Fin 37,
      (Finset.univ.filter (fun e : Fin 60 => inc37 v e = true ∧ inC e = true)).card = 2 := by
    intro v
    have heq : Finset.univ.filter (fun e : Fin 60 => inc37 v e = true ∧ inC e = true) =
        {cycE (g.symm v), cycE (prev37 (g.symm v))} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact hinc_cyc v e h1 h2
      · rintro (rfl | rfl)
        · exact ⟨by simpa using (hinc_cyc_self (g.symm v)).1, (hinC_iff _).mpr ⟨_, rfl⟩⟩
        · exact ⟨by simpa [hprev_next] using (hinc_cyc_self (prev37 (g.symm v))).2, (hinC_iff _).mpr ⟨_, rfl⟩⟩
    rw [heq, Finset.card_pair (hcyc_two_ne v)]
  have hinC_even : ∀ v : Fin 37, xorList (fun e => inc37 v e && inC e) (List.finRange 60) = false := by
    intro v
    rw [xorList_pair (List.nodup_finRange 60) (hcyc_two_ne v) (List.mem_finRange _) (List.mem_finRange _) (by
      intro e _ h1 h2
      cases hinc : inc37 v e <;> cases hc : inC e <;> simp only [Bool.false_and, Bool.and_false, Bool.true_and]
      exfalso; rcases hinc_cyc v e hinc hc with rfl | rfl
      · exact h1 rfl
      · exact h2 rfl)]
    have h1 : inc37 v (cycE (g.symm v)) = true := by simpa using (hinc_cyc_self (g.symm v)).1
    have h2 : inc37 v (cycE (prev37 (g.symm v))) = true := by simpa [hprev_next] using (hinc_cyc_self (prev37 (g.symm v))).2
    have c1 : inC (cycE (g.symm v)) = true := (hinC_iff _).mpr ⟨_, rfl⟩
    have c2 : inC (cycE (prev37 (g.symm v))) = true := (hinC_iff _).mpr ⟨_, rfl⟩
    simp [h1, h2, c1, c2]
  have hsub_const : ∀ Y : Fin 60 → Bool,
      (∀ e, Y e = true → inC e = true) →
      (∀ v : Fin 37, xorList (fun e => inc37 v e && Y e) (List.finRange 60) = false) →
      (∀ e, Y e = false) ∨ (∀ e, Y e = inC e) := by
    intro Y hsub heven
    have hstep : ∀ i : Fin 37, Y (cycE i) = Y (cycE (prev37 i)) := by
      intro i
      let v := g i
      have hv := heven v
      have hsym : g.symm v = i := g.symm_apply_apply i
      rw [xorList_pair (List.nodup_finRange 60) (hcyc_two_ne v) (List.mem_finRange _) (List.mem_finRange _) (by
        intro e _ h1 h2
        cases hinc : inc37 v e <;> cases hy : Y e <;> simp only [Bool.false_and, Bool.and_false, Bool.true_and]
        exfalso; rcases hinc_cyc v e hinc (hsub e hy) with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl)] at hv
      have h1 : inc37 v (cycE i) = true := (hinc_cyc_self i).1
      have h2 : inc37 v (cycE (prev37 i)) = true := by simpa [hprev_next] using (hinc_cyc_self (prev37 i)).2
      rw [hsym, h1, h2] at hv
      simp only [Bool.true_and] at hv
      cases a : Y (cycE i) <;> cases b : Y (cycE (prev37 i)) <;> rw [a, b] at hv <;> first | rfl | cases hv
    have hall : ∀ k : Nat, (hk : k < 37) → Y (cycE ⟨k, hk⟩) = Y (cycE 0) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h1 := hstep ⟨k + 1, hk⟩
        have hpr : prev37 ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by ext; dsimp [prev37]; omega
        rw [hpr] at h1
        exact h1.trans (ih (by omega))
    cases h0 : Y (cycE 0)
    · left; intro e
      cases hy : Y e
      · rfl
      · rcases (hinC_iff e).mp (hsub e hy) with ⟨i, rfl⟩
        have := hall i.val i.isLt
        rw [h0] at this; exact absurd (hy.symm.trans this) (by decide)
    · right; intro e
      cases hc : inC e
      · cases hy : Y e
        · rfl
        · exact absurd (hsub e hy) (by rw [hc]; decide)
      · rcases (hinC_iff e).mp hc with ⟨i, rfl⟩
        have := hall i.val i.isLt
        rw [h0] at this; exact this
  -- Step C2: Construct face side assignment S : Fin 25 → Bool via dual spanning tree D37
  let S : Fin 25 → Bool := fun fa =>
    xorList (fun e => Nat.testBit (g37PathMaskArr.getD fa.val 0) e.val && inC e) (List.finRange 60)
  let X : Fin 60 → Bool := fun e => xor (inC e) (xor (S (f37_1F e)) (S (f37_2F e)))
  have hX_D37 : ∀ e0 : Fin 60, Nat.testBit g37D37Mask e0.val = true → X e0 = false := by
    intro e0 hd
    have hp := List.all_eq_true.mp checkG37DualPaths_ok e0 (List.mem_finRange e0)
    simp only [hd, Bool.not_true, Bool.false_or] at hp
    have hSxor : xor (S (f37_1F e0)) (S (f37_2F e0)) = inC e0 := by
      dsimp only [S]
      rw [← xorList_xor]
      have hc : xorList (fun e => xor (Nat.testBit (g37PathMaskArr.getD (f37_1 e0) 0) e.val && inC e)
          (Nat.testBit (g37PathMaskArr.getD (f37_2 e0) 0) e.val && inC e)) (List.finRange 60) =
          xorList (fun e => (e == e0) && inC e) (List.finRange 60) := by
        apply xorList_congr; intro e _
        have he := List.all_eq_true.mp hp e (List.mem_finRange e)
        rw [beq_iff_eq] at he
        rw [← he]
        cases Nat.testBit (g37PathMaskArr.getD (f37_1 e0) 0) e.val <;>
          cases Nat.testBit (g37PathMaskArr.getD (f37_2 e0) 0) e.val <;>
          cases inC e <;> rfl
      change xorList (fun e => xor (Nat.testBit (g37PathMaskArr.getD (f37_1 e0) 0) e.val && inC e)
          (Nat.testBit (g37PathMaskArr.getD (f37_2 e0) 0) e.val && inC e)) (List.finRange 60) = inC e0
      rw [hc, xorList_single (List.nodup_finRange 60) (List.mem_finRange e0) (by
        intro e _ hne; simp [beq_eq_false_iff_ne.mpr hne])]
      simp
    simp only [X, hSxor, Bool.xor_self]
  have hX_even : ∀ v : Fin 37, xorList (fun e => inc37 v e && X e) (List.finRange 60) = false := by
    intro v
    have hc : xorList (fun e => inc37 v e && X e) (List.finRange 60) =
        xor (xorList (fun e => inc37 v e && inC e) (List.finRange 60))
            (xorList (fun e => inc37 v e && xor (S (f37_1F e)) (S (f37_2F e))) (List.finRange 60)) := by
      rw [← xorList_xor]
      apply xorList_congr; intro e _
      dsimp only [X]; cases inc37 v e <;> cases inC e <;> cases xor (S (f37_1F e)) (S (f37_2F e)) <;> rfl
    rw [hc, hinC_even v, cut_even S v]; rfl
  have hpeel_zero : ∀ k : Nat, k ≤ 36 → ∀ j : Fin 36, j.val < k →
      ∀ e : Fin 60, e.val = (g37PeelArr.getD j.val (0, 0)).2 → X e = false := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj e he
      by_cases hjk : j.val < k
      · exact ih (by omega) j hjk e he
      · have hjeq_val : j.val = k := by omega
        rw [hjeq_val] at he
        have hpc := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp checkG37PeelClean_ok).1 ⟨k, by omega⟩ (List.mem_finRange _)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpc
        rcases hpc with ⟨⟨⟨hvlt, _⟩, hinc_pe⟩, hall_e⟩
        let vF : Fin 37 := ⟨(g37PeelArr.getD k (0, 0)).1, hvlt⟩
        have hvev := hX_even vF
        rw [xorList_single (List.nodup_finRange 60) (List.mem_finRange e) (by
          intro e' _ hne
          cases hinc' : inc37 vF e'
          · rfl
          · simp only [Bool.true_and]
            have he' := List.all_eq_true.mp hall_e e' (List.mem_finRange e')
            have hincNat : inc37Nat (g37PeelArr.getD k (0, 0)).1 e'.val = true := by
              simpa [inc37, inc37Nat, e37U, e37V, vF] using hinc'
            have hneval : e'.val ≠ (g37PeelArr.getD k (0, 0)).2 := by
              intro h; exact hne (Fin.ext (h.trans he.symm))
            simp only [hincNat, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq,
              List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he'
            rcases he' with (heq | hd) | ⟨j', -, hjlt, hjeq'⟩
            · exact absurd heq hneval
            · exact hX_D37 e' hd
            · exact ih (by omega) j' hjlt e' hjeq'.symm)] at hvev
        have hince : inc37 vF e = true := by
          simpa [inc37, inc37Nat, e37U, e37V, vF, he] using hinc_pe
        rw [hince, Bool.true_and] at hvev
        exact hvev
  have hinC_eq_cut : ∀ e : Fin 60, inC e = xor (S (f37_1F e)) (S (f37_2F e)) := by
    intro e
    have hXe : X e = false := by
      have hall := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp checkG37PeelClean_ok).2 e (List.mem_finRange e)
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hall
      rcases hall with hd | ⟨j, -, hje⟩
      · exact hX_D37 e hd
      · exact hpeel_zero 36 (le_refl 36) j j.isLt e hje.symm
    dsimp only [X] at hXe
    cases a : inC e <;> cases b : xor (S (f37_1F e)) (S (f37_2F e)) <;> rw [a, b] at hXe <;> first | rfl | cases hXe
  -- Step C3: Both sides of S are nonempty and connected in G37*!
  let Utrue : Finset (Fin 25) := Finset.univ.filter (fun fa => S fa = true)
  let Ufalse : Finset (Fin 25) := Finset.univ.filter (fun fa => S fa = false)
  have hU_sum : Utrue.card + Ufalse.card = 25 := by
    have h1 : Ufalse = Finset.univ.filter (fun fa => ¬ (S fa = true)) := by
      ext fa; simp [Ufalse]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_fin]
  have hUtrue_ne : Utrue.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hallF : ∀ fa : Fin 25, S fa = false := by
      intro fa; cases h : S fa
      · rfl
      · exfalso; have : fa ∈ Utrue := Finset.mem_filter.mpr ⟨Finset.mem_univ fa, h⟩; rw [hemp] at this; exact Finset.notMem_empty fa this
    have hallC : ∀ e : Fin 60, inC e = false := by intro e; rw [hinC_eq_cut e, hallF, hallF]; rfl
    have : (Finset.univ.filter (fun e : Fin 60 => inC e = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e _; rw [hallC e]; decide
    omega
  have hUfalse_ne : Ufalse.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hallT : ∀ fa : Fin 25, S fa = true := by
      intro fa; cases h : S fa
      · exfalso; have : fa ∈ Ufalse := Finset.mem_filter.mpr ⟨Finset.mem_univ fa, h⟩; rw [hemp] at this; exact Finset.notMem_empty fa this
      · rfl
    have hallC : ∀ e : Fin 60, inC e = false := by intro e; rw [hinC_eq_cut e, hallT, hallT]; rfl
    have : (Finset.univ.filter (fun e : Fin 60 => inC e = true)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e _; rw [hallC e]; decide
    omega
  have hside_conn : ∀ b : Bool,
      let Ub := Finset.univ.filter (fun fa : Fin 25 => S fa = b)
      ∀ A : Finset (Fin 25), A ⊆ Ub → A.Nonempty → (Ub \ A).Nonempty →
        ∃ e : Fin 60, (f37_1F e ∈ A ∧ f37_2F e ∈ Ub \ A) ∨ (f37_2F e ∈ A ∧ f37_1F e ∈ Ub \ A) := by
    intro b Ub A hAU hAne hdiff
    by_contra hno
    let fA : Fin 25 → Bool := fun fa => decide (fa ∈ A)
    let Y : Fin 60 → Bool := fun e => xor (fA (f37_1F e)) (fA (f37_2F e))
    have hYsub : ∀ e : Fin 60, Y e = true → inC e = true := by
      intro e hye
      rw [hinC_eq_cut e]
      by_contra hnc
      have hSeq : S (f37_1F e) = S (f37_2F e) := by
        cases h1 : S (f37_1F e) <;> cases h2 : S (f37_2F e) <;> rw [h1, h2] at hnc <;>
          first | rfl | exact (hnc rfl).elim
      dsimp only [Y, fA] at hye
      by_cases h1 : f37_1F e ∈ A <;> by_cases h2 : f37_2F e ∈ A
      · simp [h1, h2] at hye
      · have hb1 : S (f37_1F e) = b := (Finset.mem_filter.mp (hAU h1)).2
        have hb2 : f37_2F e ∈ Ub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSeq.symm.trans hb1⟩
        exact hno ⟨e, Or.inl ⟨h1, Finset.mem_sdiff.mpr ⟨hb2, h2⟩⟩⟩
      · have hb2 : S (f37_2F e) = b := (Finset.mem_filter.mp (hAU h2)).2
        have hb1 : f37_1F e ∈ Ub := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSeq.trans hb2⟩
        exact hno ⟨e, Or.inr ⟨h2, Finset.mem_sdiff.mpr ⟨hb1, h1⟩⟩⟩
      · simp [h1, h2] at hye
    rcases hsub_const Y hYsub (cut_even fA) with hY0 | hYC
    · have hfA_const : ∀ fa : Fin 25, fA fa = fA 0 := dual_const_of_edges (fun e => by
        have hye := hY0 e; dsimp only [Y] at hye
        cases h1 : fA (f37_1F e) <;> cases h2 : fA (f37_2F e) <;> rw [h1, h2] at hye <;> first | rfl | cases hye)
      rcases hAne with ⟨a, ha⟩; rcases hdiff with ⟨d, hd⟩
      have h1 : fA a = true := by simp [fA, ha]
      have h2 : fA d = false := by simp [fA, (Finset.mem_sdiff.mp hd).2]
      have heq := (hfA_const a).trans (hfA_const d).symm
      rw [h1, h2] at heq; cases heq
    · have hAS_const : ∀ fa : Fin 25, xor (fA fa) (S fa) = xor (fA 0) (S 0) :=
        dual_const_of_edges (fun e => by
          have hye := hYC e; rw [hinC_eq_cut e] at hye; dsimp only [Y] at hye
          cases h1 : fA (f37_1F e) <;> cases h2 : fA (f37_2F e) <;>
            cases h3 : S (f37_1F e) <;> cases h4 : S (f37_2F e) <;>
            rw [h1, h2, h3, h4] at hye <;> first | rfl | cases hye)
      rcases hAne with ⟨a, ha⟩; rcases hdiff with ⟨d, hd⟩
      have haS : S a = b := (Finset.mem_filter.mp (hAU ha)).2
      have hdS : S d = b := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).2
      have haA : fA a = true := by simp [fA, ha]
      have hdA : fA d = false := by simp [fA, (Finset.mem_sdiff.mp hd).2]
      have heq := (hAS_const a).trans (hAS_const d).symm
      rw [haA, hdA, haS, hdS] at heq
      cases b <;> cases heq
  let Etrue := Finset.univ.filter (fun e : Fin 60 => f37_1F e ∈ Utrue ∧ f37_2F e ∈ Utrue)
  let Efalse := Finset.univ.filter (fun e : Fin 60 => f37_1F e ∈ Ufalse ∧ f37_2F e ∈ Ufalse)
  have hEt_ge : Utrue.card - 1 ≤ Etrue.card := dual_connected_edges_ge Utrue hUtrue_ne (hside_conn true)
  have hEf_ge : Ufalse.card - 1 ≤ Efalse.card := dual_connected_edges_ge Ufalse hUfalse_ne (hside_conn false)
  have hE_sum : Etrue.card + Efalse.card + (Finset.univ.filter (fun e : Fin 60 => inC e = true)).card = 60 := by
    have hdisj1 : Disjoint Etrue Efalse := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have a := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.1).2
      have b := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.1).2
      rw [a] at b; cases b
    have hdisj2 : Disjoint (Etrue ∪ Efalse) (Finset.univ.filter (fun e : Fin 60 => inC e = true)) := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have hc := (Finset.mem_filter.mp h2).2
      rw [hinC_eq_cut e] at hc
      rcases Finset.mem_union.mp h1 with ht | hf'
      · have a := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2.1).2
        have b := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2.2).2
        rw [a, b] at hc; cases hc
      · have a := (Finset.mem_filter.mp (Finset.mem_filter.mp hf').2.1).2
        have b := (Finset.mem_filter.mp (Finset.mem_filter.mp hf').2.2).2
        rw [a, b] at hc; cases hc
    have hunion : (Etrue ∪ Efalse) ∪ Finset.univ.filter (fun e : Fin 60 => inC e = true) = Finset.univ := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Etrue, Efalse, Utrue, Ufalse]
      rw [hinC_eq_cut e]
      cases S (f37_1F e) <;> cases S (f37_2F e) <;> simp
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion, Finset.card_fin]
  have hUt_pos : 1 ≤ Utrue.card := Finset.card_pos.mpr hUtrue_ne
  have hUf_pos : 1 ≤ Ufalse.card := Finset.card_pos.mpr hUfalse_ne
  have hEt_eq : Etrue.card = Utrue.card - 1 := by omega
  have hinc_count : ∑ fa ∈ Utrue, faceDeg37 fa = 37 + 2 * Etrue.card := by
    have h1 : ∑ fa ∈ Utrue, faceDeg37 fa =
        ∑ e : Fin 60, (Finset.univ.filter (fun fa : Fin 25 => fa ∈ Utrue ∧ faceHas fa e = true)).card := by
      simp only [faceDeg37, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro e _
      have hUeq : Utrue = Finset.univ.filter (fun fa : Fin 25 => fa ∈ Utrue) := by ext; simp
      conv_lhs => rw [hUeq, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro fa _
      by_cases h1 : fa ∈ Utrue <;> by_cases h2 : faceHas fa e = true <;> simp [h1, h2]
    rw [h1]
    have hterm : ∀ e : Fin 60,
        (Finset.univ.filter (fun fa : Fin 25 => fa ∈ Utrue ∧ faceHas fa e = true)).card =
        (if inC e = true then 1 else 0) + 2 * (if e ∈ Etrue then 1 else 0) := by
      intro e
      have hne : f37_1F e ≠ f37_2F e := fun h => f37_ne e (congrArg Fin.val h)
      have hset : Finset.univ.filter (fun fa : Fin 25 => fa ∈ Utrue ∧ faceHas fa e = true) =
          ({f37_1F e, f37_2F e} : Finset (Fin 25)).filter (fun fa => fa ∈ Utrue) := by
        ext fa; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, faceHas, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hu, h1 | h2⟩
          · exact ⟨Or.inl (Fin.ext h1.symm), hu⟩
          · exact ⟨Or.inr (Fin.ext h2.symm), hu⟩
        · rintro ⟨rfl | rfl, hu⟩
          · exact ⟨hu, Or.inl rfl⟩
          · exact ⟨hu, Or.inr rfl⟩
      rw [hset]
      have hmem : ∀ fa : Fin 25, fa ∈ Utrue ↔ S fa = true := by intro fa; simp [Utrue]
      have hE : e ∈ Etrue ↔ S (f37_1F e) = true ∧ S (f37_2F e) = true := by simp [Etrue, Utrue]
      rw [hinC_eq_cut e]
      cases h1 : S (f37_1F e) <;> cases h2 : S (f37_2F e)
      · simp [hmem, hE, h1, h2]
      · have hfilt : ({f37_1F e, f37_2F e} : Finset (Fin 25)).filter (fun fa => fa ∈ Utrue) = {f37_2F e} := by
          ext fa; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem]
          constructor
          · rintro ⟨rfl | rfl, hs⟩; rw [h1] at hs; cases hs; rfl
          · rintro rfl; exact ⟨Or.inr rfl, h2⟩
        rw [hfilt, Finset.card_singleton]; simp [hE, h1, h2]
      · have hfilt : ({f37_1F e, f37_2F e} : Finset (Fin 25)).filter (fun fa => fa ∈ Utrue) = {f37_1F e} := by
          ext fa; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem]
          constructor
          · rintro ⟨rfl | rfl, hs⟩; rfl; rw [h2] at hs; cases hs
          · rintro rfl; exact ⟨Or.inl rfl, h1⟩
        rw [hfilt, Finset.card_singleton]; simp [hE, h1, h2]
      · have hfilt : ({f37_1F e, f37_2F e} : Finset (Fin 25)).filter (fun fa => fa ∈ Utrue) = {f37_1F e, f37_2F e} := by
          ext fa; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hmem]
          constructor
          · exact fun x => x.1
          · rintro (rfl | rfl); exact ⟨Or.inl rfl, h1⟩; exact ⟨Or.inr rfl, h2⟩
        rw [hfilt, Finset.card_pair hne]; simp [hE, h1, h2]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, hinC_card]
    have hEf_id : (Finset.univ.filter (fun e : Fin 60 => e ∈ Etrue)).card = Etrue.card := by
      apply congrArg Finset.card; ext e; simp
    rw [hEf_id]
  have hfaceDeg_val : ∀ fa : Fin 25, faceDeg37 fa = if fa.val < 20 then 5 else 4 := by
    intro fa
    have h1 := List.all_eq_true.mp checkG37FaceDegs_ok fa (List.mem_finRange fa)
    have hcnt : faceDeg37 fa = (List.finRange 60).countP (fun e => faceHas fa e) := by
      unfold faceDeg37
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange 60).filter _)]
      apply congrArg Finset.card; ext e; simp
    rw [hcnt]
    split_ifs at h1 ⊢ <;> exact beq_iff_eq.mp h1
  have hgrinberg : ∑ fa ∈ Utrue, (faceDeg37 fa - 2) = 35 := by
    have hge2 : ∀ fa ∈ Utrue, 2 ≤ faceDeg37 fa := by
      intro fa _; rw [hfaceDeg_val fa]; split_ifs <;> omega
    have hsub_sum : ∑ fa ∈ Utrue, (faceDeg37 fa - 2) + ∑ _fa ∈ Utrue, 2 = ∑ fa ∈ Utrue, faceDeg37 fa := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro fa hfa
      have := hge2 fa hfa; omega
    simp only [Finset.sum_const, smul_eq_mul] at hsub_sum
    omega
  have hmod3 : (2 * (Utrue.filter (fun fa : Fin 25 => 20 ≤ fa.val)).card) % 3 = 2 := by
    have hsplit : ∑ fa ∈ Utrue, (faceDeg37 fa - 2) =
        ∑ fa ∈ Utrue.filter (fun fa : Fin 25 => fa.val < 20), 3 +
        ∑ fa ∈ Utrue.filter (fun fa : Fin 25 => 20 ≤ fa.val), 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Utrue (fun fa : Fin 25 => fa.val < 20)]
      apply congrArg₂ (· + ·)
      · apply Finset.sum_congr rfl; intro fa hfa
        rw [hfaceDeg_val fa, if_pos (Finset.mem_filter.mp hfa).2]
      · have hfilt : Utrue.filter (fun fa : Fin 25 => ¬ fa.val < 20) = Utrue.filter (fun fa : Fin 25 => 20 ≤ fa.val) := by
          ext fa; simp only [Finset.mem_filter, not_lt]
        rw [hfilt]
        apply Finset.sum_congr rfl; intro fa hfa
        have hnot : ¬ fa.val < 20 := by have := (Finset.mem_filter.mp hfa).2; omega
        rw [hfaceDeg_val fa, if_neg hnot]
    rw [hgrinberg] at hsplit
    simp only [Finset.sum_const, smul_eq_mul] at hsplit
    omega
  have h4cnt : (Utrue.filter (fun fa : Fin 25 => 20 ≤ fa.val)).card =
      (if S ⟨20, by decide⟩ then 1 else 0) + (if S ⟨21, by decide⟩ then 1 else 0) +
      (if S ⟨22, by decide⟩ then 1 else 0) + (if S ⟨23, by decide⟩ then 1 else 0) +
      (if S ⟨24, by decide⟩ then 1 else 0) := by
    have hset : Utrue.filter (fun fa : Fin 25 => 20 ≤ fa.val) =
        ({⟨20, by decide⟩, ⟨21, by decide⟩, ⟨22, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩} : Finset (Fin 25)).filter
          (fun fa => S fa = true) := by
      ext fa; simp only [Finset.mem_filter, Utrue, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hs, hge⟩; refine ⟨?_, hs⟩
        have hlt := fa.isLt; have : fa.val = 20 ∨ fa.val = 21 ∨ fa.val = 22 ∨ fa.val = 23 ∨ fa.val = 24 := by omega
        rcases this with h | h | h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; left; exact Fin.ext h
        · right; right; right; left; exact Fin.ext h
        · right; right; right; right; exact Fin.ext h
      · rintro ⟨rfl | rfl | rfl | rfl | rfl, hs⟩ <;> exact ⟨hs, by decide⟩
    rw [hset, Finset.card_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have he52 : f37_1F ⟨52, by decide⟩ = ⟨23, by decide⟩ ∧ f37_2F ⟨52, by decide⟩ = ⟨24, by decide⟩ ∨
              f37_1F ⟨52, by decide⟩ = ⟨24, by decide⟩ ∧ f37_2F ⟨52, by decide⟩ = ⟨23, by decide⟩ := by decide
  have he53 : f37_1F ⟨53, by decide⟩ = ⟨22, by decide⟩ ∧ f37_2F ⟨53, by decide⟩ = ⟨24, by decide⟩ ∨
              f37_1F ⟨53, by decide⟩ = ⟨24, by decide⟩ ∧ f37_2F ⟨53, by decide⟩ = ⟨22, by decide⟩ := by decide
  have he54 : f37_1F ⟨54, by decide⟩ = ⟨21, by decide⟩ ∧ f37_2F ⟨54, by decide⟩ = ⟨24, by decide⟩ ∨
              f37_1F ⟨54, by decide⟩ = ⟨24, by decide⟩ ∧ f37_2F ⟨54, by decide⟩ = ⟨21, by decide⟩ := by decide
  have he55 : f37_1F ⟨55, by decide⟩ = ⟨20, by decide⟩ ∧ f37_2F ⟨55, by decide⟩ = ⟨24, by decide⟩ ∨
              f37_1F ⟨55, by decide⟩ = ⟨24, by decide⟩ ∧ f37_2F ⟨55, by decide⟩ = ⟨20, by decide⟩ := by decide
  have hv26_inc : ∀ e : Fin 60, inc37 ⟨26, by decide⟩ e = true →
      e = ⟨49, by decide⟩ ∨ e = ⟨52, by decide⟩ ∨ e = ⟨53, by decide⟩ := by decide
  have hv27_inc : ∀ e : Fin 60, inc37 ⟨27, by decide⟩ e = true →
      e = ⟨46, by decide⟩ ∨ e = ⟨54, by decide⟩ ∨ e = ⟨55, by decide⟩ := by decide
  have hcase :
      (S ⟨22, by decide⟩ = S ⟨24, by decide⟩ ∧ S ⟨23, by decide⟩ = S ⟨24, by decide⟩) ∨
      (S ⟨20, by decide⟩ = S ⟨24, by decide⟩ ∧ S ⟨21, by decide⟩ = S ⟨24, by decide⟩) ∨
      (S ⟨20, by decide⟩ ≠ S ⟨24, by decide⟩ ∧ S ⟨21, by decide⟩ ≠ S ⟨24, by decide⟩ ∧
       S ⟨22, by decide⟩ ≠ S ⟨24, by decide⟩ ∧ S ⟨23, by decide⟩ ≠ S ⟨24, by decide⟩) := by
    rw [h4cnt] at hmod3
    cases h20 : S ⟨20, by decide⟩ <;> cases h21 : S ⟨21, by decide⟩ <;>
      cases h22 : S ⟨22, by decide⟩ <;> cases h23 : S ⟨23, by decide⟩ <;>
      cases h24 : S ⟨24, by decide⟩ <;>
      rw [h20, h21, h22, h23, h24] at hmod3 <;>
      first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr (Or.inl ⟨rfl, rfl⟩) |
              exact Or.inr (Or.inr ⟨by decide, by decide, by decide, by decide⟩) |
              (exfalso; norm_num at hmod3)
  rcases hcase with ⟨h22, h23⟩ | ⟨h20, h21⟩ | ⟨h20, h21, h22, h23⟩
  · have h52 : inC ⟨52, by decide⟩ = false := by
      rw [hinC_eq_cut]; rcases he52 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, h23] <;> simp
    have h53 : inC ⟨53, by decide⟩ = false := by
      rw [hinC_eq_cut]; rcases he53 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, h22] <;> simp
    have hsub : Finset.univ.filter (fun e : Fin 60 => inc37 ⟨26, by decide⟩ e = true ∧ inC e = true) ⊆
        {⟨49, by decide⟩} := by
      intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨hi, hc⟩
      rcases hv26_inc e hi with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · rw [h52] at hc; cases hc
      · rw [h53] at hc; cases hc
    have := Finset.card_le_card hsub
    rw [hinC_deg2 ⟨26, by decide⟩, Finset.card_singleton] at this; omega
  · have h54 : inC ⟨54, by decide⟩ = false := by
      rw [hinC_eq_cut]; rcases he54 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, h21] <;> simp
    have h55 : inC ⟨55, by decide⟩ = false := by
      rw [hinC_eq_cut]; rcases he55 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b, h20] <;> simp
    have hsub : Finset.univ.filter (fun e : Fin 60 => inc37 ⟨27, by decide⟩ e = true ∧ inC e = true) ⊆
        {⟨46, by decide⟩} := by
      intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨hi, hc⟩
      rcases hv27_inc e hi with rfl | rfl | rfl
      · exact Finset.mem_singleton_self _
      · rw [h54] at hc; cases hc
      · rw [h55] at hc; cases hc
    have := Finset.card_le_card hsub
    rw [hinC_deg2 ⟨27, by decide⟩, Finset.card_singleton] at this; omega
  · have hne_xor : ∀ a b : Bool, a ≠ b → xor a b = true := by decide
    have h52 : inC ⟨52, by decide⟩ = true := by
      rw [hinC_eq_cut]; rcases he52 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact hne_xor _ _ h23
      · exact hne_xor _ _ h23.symm
    have h53 : inC ⟨53, by decide⟩ = true := by
      rw [hinC_eq_cut]; rcases he53 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact hne_xor _ _ h22
      · exact hne_xor _ _ h22.symm
    have h54 : inC ⟨54, by decide⟩ = true := by
      rw [hinC_eq_cut]; rcases he54 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact hne_xor _ _ h21
      · exact hne_xor _ _ h21.symm
    have h55 : inC ⟨55, by decide⟩ = true := by
      rw [hinC_eq_cut]; rcases he55 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact hne_xor _ _ h20
      · exact hne_xor _ _ h20.symm
    let Q4 : Finset (Fin 37) := {⟨26, by decide⟩, ⟨35, by decide⟩, ⟨27, by decide⟩, ⟨36, by decide⟩}
    have h2in : ∀ v ∈ Q4, (Finset.univ.filter (fun e : Fin 60 => inc37 v e = true ∧
        (e = ⟨52, by decide⟩ ∨ e = ⟨53, by decide⟩ ∨ e = ⟨54, by decide⟩ ∨ e = ⟨55, by decide⟩))).card = 2 := by
      decide
    have h52_55 : ∀ e : Fin 60, (e = ⟨52, by decide⟩ ∨ e = ⟨53, by decide⟩ ∨ e = ⟨54, by decide⟩ ∨ e = ⟨55, by decide⟩) →
        ∀ u : Fin 37, inc37 u e = true → u ∈ Q4 := by decide
    have hQ4_closed : ∀ i : Fin 37, g i ∈ Q4 → g (next37 i) ∈ Q4 := by
      intro i hi
      have hsub : Finset.univ.filter (fun e : Fin 60 => inc37 (g i) e = true ∧
          (e = ⟨52, by decide⟩ ∨ e = ⟨53, by decide⟩ ∨ e = ⟨54, by decide⟩ ∨ e = ⟨55, by decide⟩)) ⊆
          Finset.univ.filter (fun e : Fin 60 => inc37 (g i) e = true ∧ inC e = true) := by
        intro e he; rcases (Finset.mem_filter.mp he).2 with ⟨h1, h2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, ?_⟩
        rcases h2 with rfl | rfl | rfl | rfl <;> assumption
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hinC_deg2, h2in _ hi])
      have hmem : cycE i ∈ Finset.univ.filter (fun e : Fin 60 => inc37 (g i) e = true ∧ inC e = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hinc_cyc_self i).1, (hinC_iff _).mpr ⟨i, rfl⟩⟩
      rw [← heq] at hmem
      exact h52_55 (cycE i) (Finset.mem_filter.mp hmem).2.2 (g (next37 i)) (hinc_cyc_self i).2
    have hstart : g (g.symm ⟨26, by decide⟩) ∈ Q4 := by simp [Q4]
    have hallQ4 : ∀ k : Nat, g (next37^[k] (g.symm ⟨26, by decide⟩)) ∈ Q4 := by
      intro k; induction k with
      | zero => exact hstart
      | succ k ih => rw [Function.iterate_succ_apply']; exact hQ4_closed _ ih
    have hiter : ∀ k : Nat, (next37^[k] (g.symm ⟨26, by decide⟩)).val =
        ((g.symm ⟨26, by decide⟩).val + k) % 37 := by
      intro k; induction k with
      | zero => simp only [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt (g.symm ⟨26, by decide⟩).isLt]
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        change ((next37^[k] (g.symm ⟨26, by decide⟩)).val + 1) % 37 = _
        rw [ih]; omega
    have hsurj : ∀ j : Fin 37, g j ∈ Q4 := by
      intro j
      let k := (j.val + 37 - (g.symm ⟨26, by decide⟩).val) % 37
      have hk := hallQ4 k
      have heq : next37^[k] (g.symm ⟨26, by decide⟩) = j := by
        ext; rw [hiter k]; dsimp [k]; omega
      rwa [heq] at hk
    have h37le4 : (Finset.univ : Finset (Fin 37)).card ≤ Q4.card := by
      have : Finset.univ.image g ⊆ Q4 := by intro x hx; rcases Finset.mem_image.mp hx with ⟨j, -, rfl⟩; exact hsurj j
      calc (Finset.univ : Finset (Fin 37)).card = (Finset.univ.image g).card :=
            (Finset.card_image_of_injective _ g.injective).symm
        _ ≤ Q4.card := Finset.card_le_card this
    have hQ4c : Q4.card = 4 := by decide
    rw [Finset.card_fin, hQ4c] at h37le4; omega

/-! ## Part D: G41 is not Hamiltonian (Thomassen 4-cycle contraction to G37) -/

private lemma g41_restrict_g37_aux : ∀ u v : Fin 37, g41AdjB u.val v.val = g37AdjB u.val v.val := by
  decide

private lemma g41_restrict_g37 (u v : Fin 37) :
    G41.Adj ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ ↔ G37.Adj u v := by
  change g41AdjB u.val v.val = true ↔ g37AdjB u.val v.val = true
  rw [g41_restrict_g37_aux u v]

private def qMap (x : Fin 41) : Nat :=
  if x.val == 37 then 26 else if x.val == 38 then 35 else if x.val == 39 then 27 else 36

private lemma g41_high_unique_low_aux : ∀ x : Fin 4, ∀ u : Fin 37,
    g41AdjB (37 + x.val) u.val = true → u.val = qMap ⟨37 + x.val, by omega⟩ := by
  decide

private lemma g41_high_unique_low (x : Fin 41) (hx : 37 ≤ x.val) (u : Fin 41) (hu : u.val < 37)
    (hadj : G41.Adj x u) : u.val = qMap x := by
  have h1 := g41_high_unique_low_aux ⟨x.val - 37, by omega⟩ ⟨u.val, hu⟩
  have hxeq : 37 + (x.val - 37) = x.val := by omega
  have hxfin : (⟨37 + (x.val - 37), by omega⟩ : Fin 41) = x := Fin.ext hxeq
  rw [hxfin] at h1
  have hadj' : g41AdjB x.val u.val = true := hadj
  exact h1 (by simpa [hxeq] using hadj')

private lemma g41_high_adj_q_adj_aux : ∀ x y : Fin 4,
    g41AdjB (37 + x.val) (37 + y.val) = true →
    g37AdjB (qMap ⟨37 + x.val, by omega⟩) (qMap ⟨37 + y.val, by omega⟩) = true := by
  decide

private lemma g41_high_adj_q_adj (x y : Fin 41) (hx : 37 ≤ x.val) (hy : 37 ≤ y.val)
    (hadj : G41.Adj x y) : g37AdjB (qMap x) (qMap y) = true := by
  have h1 := g41_high_adj_q_adj_aux ⟨x.val - 37, by omega⟩ ⟨y.val - 37, by omega⟩
  have hxeq : 37 + (x.val - 37) = x.val := by omega
  have hyeq : 37 + (y.val - 37) = y.val := by omega
  have hxfin : (⟨37 + (x.val - 37), by omega⟩ : Fin 41) = x := Fin.ext hxeq
  have hyfin : (⟨37 + (y.val - 37), by omega⟩ : Fin 41) = y := Fin.ext hyeq
  rw [hxfin, hyfin] at h1
  have hadj' : g41AdjB x.val y.val = true := hadj
  exact h1 (by simpa [hxeq, hyeq] using hadj')

private lemma g41_high_4path_ends_adj_aux : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    g41AdjB (37 + a.val) (37 + b.val) = true →
    g41AdjB (37 + b.val) (37 + c.val) = true →
    g41AdjB (37 + c.val) (37 + d.val) = true →
    g41AdjB (37 + a.val) (37 + d.val) = true := by
  decide

private lemma g41_high_4path_ends_adj (a b c d : Fin 41)
    (ha : 37 ≤ a.val) (hb : 37 ≤ b.val) (hc : 37 ≤ c.val) (hd : 37 ≤ d.val)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : G41.Adj a b) (h2 : G41.Adj b c) (h3 : G41.Adj c d) : G41.Adj a d := by
  have haux := g41_high_4path_ends_adj_aux
    ⟨a.val - 37, by omega⟩ ⟨b.val - 37, by omega⟩ ⟨c.val - 37, by omega⟩ ⟨d.val - 37, by omega⟩
    (fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    (fun h => hac (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    (fun h => had (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    (fun h => hbc (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    (fun h => hbd (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    (fun h => hcd (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  have ea : 37 + (a.val - 37) = a.val := by omega
  have eb : 37 + (b.val - 37) = b.val := by omega
  have ec : 37 + (c.val - 37) = c.val := by omega
  have ed : 37 + (d.val - 37) = d.val := by omega
  have h1' : g41AdjB a.val b.val = true := h1
  have h2' : g41AdjB b.val c.val = true := h2
  have h3' : g41AdjB c.val d.val = true := h3
  have hres := haux (by simpa [ea, eb] using h1') (by simpa [eb, ec] using h2') (by simpa [ec, ed] using h3')
  show g41AdjB a.val d.val = true
  simpa [ea, ed] using hres

private lemma G41_not_ham : ¬ IsHamiltonian G41 := by
  rintro ⟨_, f, hf⟩
  apply G37_not_ham
  have hcard41 : Fintype.card (Fin 41) = 41 := Fintype.card_fin 41
  let h : Fin 41 ≃ Fin 41 := (finCongr hcard41.symm).trans f
  let nxt : Fin 41 → Fin 41 := fun i => ⟨(i.val + 1) % 41, Nat.mod_lt _ (by decide)⟩
  let add41 : Fin 41 → Nat → Fin 41 := fun i k => ⟨(i.val + k) % 41, Nat.mod_lt _ (by decide)⟩
  have hh : ∀ i : Fin 41, G41.Adj (h i) (h (nxt i)) := by
    intro i
    have h1 := hf (finCongr hcard41.symm i)
    have h2 : (finCongr hcard41.symm (nxt i)) = ⟨((finCongr hcard41.symm i).val + 1) % Fintype.card (Fin 41), Nat.mod_lt _ (by omega)⟩ := by
      ext; simp [finCongr, nxt, hcard41]
    simpa [h, h2] using h1
  let lowIdxs : List (Fin 41) := (List.finRange 41).filter (fun i => decide ((h i).val < 37))
  have hlow_nodup : lowIdxs.Nodup := (List.nodup_finRange 41).filter _
  have hlow_mem : ∀ i : Fin 41, i ∈ lowIdxs ↔ (h i).val < 37 := by
    intro i; simp [lowIdxs]
  have hlow_len : lowIdxs.length = 37 := by
    have h1 : lowIdxs.length = (Finset.univ.filter (fun i : Fin 41 => (h i).val < 37)).card := by
      rw [← List.toFinset_card_of_nodup hlow_nodup]
      congr 1; ext i; simp [lowIdxs]
    rw [h1]
    have h2 : (Finset.univ.filter (fun i : Fin 41 => (h i).val < 37)).card =
        (Finset.univ.filter (fun v : Fin 41 => v.val < 37)).card := by
      apply Finset.card_bij (fun i _ => h i)
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i1 _ i2 _ heq; exact h.injective heq
      · intro v hv; exact ⟨h.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hv).2⟩, h.apply_symm_apply v⟩
    rw [h2]; decide
  have hlow_sorted : lowIdxs.Pairwise (fun a b => a.val < b.val) := by
    apply List.Pairwise.filter
    have : ∀ n : Nat, (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
      intro n
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt
      simp [hlt]
    exact this 41
  let idxAt : Fin 37 → Fin 41 := fun k => lowIdxs.get ⟨k.val, by rw [hlow_len]; exact k.isLt⟩
  have hidx_lt : ∀ k : Fin 37, (h (idxAt k)).val < 37 := by
    intro k; exact (hlow_mem _).mp (List.get_mem _ _)
  let g37Fun : Fin 37 → Fin 37 := fun k => ⟨(h (idxAt k)).val, hidx_lt k⟩
  have hg37_inj : Function.Injective g37Fun := by
    intro k1 k2 heq
    have h1 : h (idxAt k1) = h (idxAt k2) := Fin.ext (by simpa [g37Fun] using congrArg Fin.val heq)
    have h2 : idxAt k1 = idxAt k2 := h.injective h1
    have h3 := (List.Nodup.get_inj_iff hlow_nodup).mp h2
    exact Fin.ext (by simpa using congrArg Fin.val h3)
  have hg37_bij : Function.Bijective g37Fun :=
    (Fintype.bijective_iff_injective_and_card g37Fun).mpr ⟨hg37_inj, rfl⟩
  let g37Equiv : Fin (Fintype.card (Fin 37)) ≃ Fin 37 :=
    (finCongr (Fintype.card_fin 37)).trans (Equiv.ofBijective g37Fun hg37_bij)
  refine ⟨by simp, g37Equiv, ?_⟩
  intro k0
  let k : Fin 37 := finCongr (Fintype.card_fin 37) k0
  let k' : Fin 37 := ⟨(k.val + 1) % 37, Nat.mod_lt _ (by decide)⟩
  have hk'_eq : finCongr (Fintype.card_fin 37) ⟨(k0.val + 1) % Fintype.card (Fin 37), Nat.mod_lt _ (by simp)⟩ = k' := by
    ext; simp [k, k', finCongr]
  change G37.Adj (g37Fun k) (g37Fun (finCongr (Fintype.card_fin 37) _))
  rw [hk'_eq]
  let i1 := idxAt k
  let i2 := idxAt k'
  let gap : Nat := (i2.val + 41 - i1.val) % 41
  have hgap_pos : 1 ≤ gap := by
    have hne : i1 ≠ i2 := fun heq => by
      have := (List.Nodup.get_inj_iff hlow_nodup).mp heq
      have hkv : k.val = k'.val := by simpa using congrArg Fin.val this
      dsimp [k'] at hkv; omega
    have : i1.val ≠ i2.val := Fin.val_ne_of_ne hne
    dsimp [gap]; omega
  have hadd_gap : add41 i1 gap = i2 := by
    ext; dsimp [add41, gap]; omega
  have hmid_high : ∀ t : Nat, 1 ≤ t → t < gap → 37 ≤ (h (add41 i1 t)).val := by
    intro t ht1 htg
    by_contra hlt; push Not at hlt
    have hmem : add41 i1 t ∈ lowIdxs := (hlow_mem _).mpr hlt
    rcases List.mem_iff_get.mp hmem with ⟨m, hm⟩
    let m37 : Fin 37 := ⟨m.val, by rw [← hlow_len]; exact m.isLt⟩
    have hm_eq : idxAt m37 = add41 i1 t := hm
    have hpair := List.pairwise_iff_getElem.mp hlow_sorted
    by_cases hk36 : k.val < 36
    · have hk'v : k'.val = k.val + 1 := by dsimp [k']; omega
      have hi12 : i1.val < i2.val := hpair k.val k'.val (by rw [hlow_len]; exact k.isLt) (by rw [hlow_len]; exact k'.isLt) (by omega)
      have hgv : gap = i2.val - i1.val := by dsimp [gap]; omega
      have hmv : (idxAt m37).val = i1.val + t := by rw [hm_eq]; dsimp [add41]; omega
      have h1 : k.val < m37.val := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt'
        · have : idxAt m37 = i1 := by congr 1; exact Fin.ext heq
          omega
        · have := hpair m37.val k.val (by rw [hlow_len]; exact m37.isLt) (by rw [hlow_len]; exact k.isLt) hlt'
          change (idxAt m37).val < i1.val at this; omega
      have h2 : m37.val < k'.val := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt'
        · have : idxAt m37 = i2 := by congr 1; exact Fin.ext heq.symm
          omega
        · have := hpair k'.val m37.val (by rw [hlow_len]; exact k'.isLt) (by rw [hlow_len]; exact m37.isLt) hlt'
          change i2.val < (idxAt m37).val at this; omega
      omega
    · have hk36' : k.val = 36 := by omega
      have hk'v : k'.val = 0 := by dsimp [k']; omega
      have hi21 : i2.val < i1.val := hpair k'.val k.val (by rw [hlow_len]; exact k'.isLt) (by rw [hlow_len]; exact k.isLt) (by omega)
      have hgv : gap = 41 - i1.val + i2.val := by dsimp [gap]; omega
      have hadd_range : i1.val < (add41 i1 t).val ∨ (add41 i1 t).val < i2.val := by
        dsimp [add41]; omega
      by_cases hm0 : m37.val = 0
      · have : idxAt m37 = i2 := by congr 1; exact Fin.ext (hm0.trans hk'v.symm)
        rw [this] at hm_eq; have := congrArg Fin.val hm_eq; rcases hadd_range with h | h <;> omega
      · by_cases hm36 : m37.val = 36
        · have : idxAt m37 = i1 := by congr 1; exact Fin.ext (hm36.trans hk36'.symm)
          rw [this] at hm_eq; have := congrArg Fin.val hm_eq; rcases hadd_range with h | h <;> omega
        · have hlt1 := hpair k'.val m37.val (by rw [hlow_len]; exact k'.isLt) (by rw [hlow_len]; exact m37.isLt) (by omega)
          have hlt2 := hpair m37.val k.val (by rw [hlow_len]; exact m37.isLt) (by rw [hlow_len]; exact k.isLt) (by omega)
          change i2.val < (idxAt m37).val at hlt1
          change (idxAt m37).val < i1.val at hlt2
          rw [hm_eq] at hlt1 hlt2
          rcases hadd_range with h | h <;> omega
  have hgap_le5 : gap ≤ 5 := by
    by_contra hgt; push Not at hgt
    let S5 : Finset (Fin 41) := (Finset.Icc 1 5).image (fun t => h (add41 i1 t))
    have hsub : S5 ⊆ {⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩} := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
      have ht1 := (Finset.mem_Icc.mp ht).1
      have ht5 := (Finset.mem_Icc.mp ht).2
      have hge := hmid_high t ht1 (by omega)
      have hlt := (h (add41 i1 t)).isLt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : (h (add41 i1 t)).val = 37 ∨ (h (add41 i1 t)).val = 38 ∨ (h (add41 i1 t)).val = 39 ∨ (h (add41 i1 t)).val = 40 := by omega
      rcases this with hv | hv | hv | hv
      · left; exact Fin.ext hv
      · right; left; exact Fin.ext hv
      · right; right; left; exact Fin.ext hv
      · right; right; right; exact Fin.ext hv
    have hinj : Set.InjOn (fun t : Nat => h (add41 i1 t)) (Finset.Icc 1 5 : Set Nat) := by
      intro a ha b hb heq
      have h1 := congrArg Fin.val (h.injective heq)
      simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
      dsimp [add41] at h1; omega
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj] at hc
    have h5 : (Finset.Icc 1 5 : Finset Nat).card = 5 := by decide
    have h4 : ({⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩} : Finset (Fin 41)).card = 4 := by decide
    rw [h5, h4] at hc; omega
  have hadj_step : ∀ t : Nat, G41.Adj (h (add41 i1 t)) (h (add41 i1 (t + 1))) := by
    intro t
    have : nxt (add41 i1 t) = add41 i1 (t + 1) := by ext; dsimp [nxt, add41]; omega
    rw [← this]; exact hh (add41 i1 t)
  have h1ne2 : h i1 ≠ h i2 := fun heq => by
    have h12 : i1 = i2 := h.injective heq
    have h2 := congrArg Fin.val (h12.trans hadd_gap.symm)
    dsimp [add41] at h2; omega
  have h0eq : add41 i1 0 = i1 := by ext; dsimp [add41]; omega
  have hcases : gap = 1 ∨ gap = 2 ∨ gap = 3 ∨ gap = 4 ∨ gap = 5 := by omega
  rcases hcases with hg1 | hg2 | hg3 | hg4 | hg5
  · have hadj := hadj_step 0
    rw [h0eq, show (0 : Nat) + 1 = gap by omega, hadd_gap] at hadj
    exact (g41_restrict_g37 (g37Fun k) (g37Fun k')).mp hadj
  · exfalso
    have hx := hmid_high 1 (by omega) (by omega)
    have ha1 := hadj_step 0; rw [h0eq] at ha1
    have ha2 := hadj_step 1; rw [show (1 : Nat) + 1 = gap by omega, hadd_gap] at ha2
    have hq1 := g41_high_unique_low _ hx (h i1) (hidx_lt k) ha1.symm
    have hq2 := g41_high_unique_low _ hx (h i2) (hidx_lt k') ha2
    exact h1ne2 (Fin.ext (hq1.trans hq2.symm))
  · have hx := hmid_high 1 (by omega) (by omega)
    have hy := hmid_high 2 (by omega) (by omega)
    have ha0 := hadj_step 0; rw [h0eq] at ha0
    have ha1 := hadj_step 1
    have ha2 := hadj_step 2; rw [show (2 : Nat) + 1 = gap by omega, hadd_gap] at ha2
    have hq1 := g41_high_unique_low _ hx (h i1) (hidx_lt k) ha0.symm
    have hq2 := g41_high_unique_low _ hy (h i2) (hidx_lt k') ha2
    have hqa := g41_high_adj_q_adj _ _ hx hy ha1
    show g37AdjB (g37Fun k).val (g37Fun k').val = true
    dsimp only [g37Fun]
    rw [hq1, hq2]; exact hqa
  · exfalso
    let x1 := h (add41 i1 1)
    let x2 := h (add41 i1 2)
    let x3 := h (add41 i1 3)
    have hx1 := hmid_high 1 (by omega) (by omega)
    have hx2 := hmid_high 2 (by omega) (by omega)
    have hx3 := hmid_high 3 (by omega) (by omega)
    have hex_w : ∃ w : Fin 41, 37 ≤ w.val ∧ w ≠ x1 ∧ w ≠ x2 ∧ w ≠ x3 := by
      have hlt : ({x1, x2, x3} : Finset (Fin 41)).card < ({⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩} : Finset (Fin 41)).card := by
        have h3 : ({x1, x2, x3} : Finset (Fin 41)).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
        have h4 : ({⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩} : Finset (Fin 41)).card = 4 := by decide
        omega
      rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, hw4, hwnot⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw4 hwnot
      refine ⟨w, ?_, hwnot.1, hwnot.2.1, hwnot.2.2⟩
      rcases hw4 with rfl | rfl | rfl | rfl <;> decide
    rcases hex_w with ⟨w, hw37, hwx1, hwx2, hwx3⟩
    let j := h.symm w
    let jprev : Fin 41 := ⟨(j.val + 40) % 41, Nat.mod_lt _ (by decide)⟩
    let jnext : Fin 41 := nxt j
    have hjp_adj : G41.Adj (h jprev) w := by
      have : nxt jprev = j := by ext; dsimp [nxt, jprev]; omega
      simpa [this, j] using hh jprev
    have hjn_adj : G41.Adj w (h jnext) := by
      simpa [j, jnext] using hh j
    have hjp_ne_jn : h jprev ≠ h jnext := by
      intro heq; have := congrArg Fin.val (h.injective heq); dsimp [jprev, jnext, nxt] at this; omega
    have hj_not : j ≠ add41 i1 0 ∧ j ≠ add41 i1 1 ∧ j ≠ add41 i1 2 ∧ j ≠ add41 i1 3 ∧ j ≠ add41 i1 4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro heq; have hval := congrArg (fun z => (h z).val) heq; dsimp only [j] at hval; rw [h0eq, h.apply_symm_apply] at hval; have hlt1 : (h i1).val < 37 := hidx_lt k; omega
      · intro heq; exact hwx1 (by simpa [j, x1] using congrArg h heq)
      · intro heq; exact hwx2 (by simpa [j, x2] using congrArg h heq)
      · intro heq; exact hwx3 (by simpa [j, x3] using congrArg h heq)
      · intro heq; have hval := congrArg (fun z => (h z).val) heq; dsimp only [j] at hval; rw [show (4 : Nat) = gap by omega, hadd_gap, h.apply_symm_apply] at hval; have hlt2 : (h i2).val < 37 := hidx_lt k'; omega
    have h4eq : ({x1, x2, x3, w} : Finset (Fin 41)) = {⟨37, by decide⟩, ⟨38, by decide⟩, ⟨39, by decide⟩, ⟨40, by decide⟩} := by
      have h12 : x1 ≠ x2 := fun e => by have := congrArg Fin.val (h.injective e); dsimp [add41] at this; omega
      have h13 : x1 ≠ x3 := fun e => by have := congrArg Fin.val (h.injective e); dsimp [add41] at this; omega
      have h23 : x2 ≠ x3 := fun e => by have := congrArg Fin.val (h.injective e); dsimp [add41] at this; omega
      have hc4 : ({x1, x2, x3, w} : Finset (Fin 41)).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, hwx1.symm]),
            Finset.card_insert_of_notMem (by simp [h23, hwx2.symm]),
            Finset.card_pair hwx3.symm]
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        have hz37 : 37 ≤ z.val := by rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hzlt := z.isLt
        have : z.val = 37 ∨ z.val = 38 ∨ z.val = 39 ∨ z.val = 40 := by omega
        rcases this with hv | hv | hv | hv
        · left; exact Fin.ext hv
        · right; left; exact Fin.ext hv
        · right; right; left; exact Fin.ext hv
        · right; right; right; exact Fin.ext hv
      · rw [hc4]; decide
    have hjp_low : (h jprev).val < 37 := by
      by_contra hge; push Not at hge
      have hne_w : h jprev ≠ w := hjp_adj.ne
      have hmem : h jprev ∈ ({x1, x2, x3, w} : Finset (Fin 41)) := by
        rw [h4eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hlt := (h jprev).isLt
        have : (h jprev).val = 37 ∨ (h jprev).val = 38 ∨ (h jprev).val = 39 ∨ (h jprev).val = 40 := by omega
        rcases this with hv | hv | hv | hv
        · left; exact Fin.ext hv
        · right; left; exact Fin.ext hv
        · right; right; left; exact Fin.ext hv
        · right; right; right; exact Fin.ext hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have hnj : nxt jprev = j := by ext; dsimp [nxt, jprev]; omega
      rcases hmem with he | he | he | he
      · have hjp := h.injective he
        have : j = add41 i1 2 := by rw [← hnj, hjp]; ext; dsimp [nxt, add41]; omega
        exact hj_not.2.2.1 this
      · have hjp := h.injective he
        have : j = add41 i1 3 := by rw [← hnj, hjp]; ext; dsimp [nxt, add41]; omega
        exact hj_not.2.2.2.1 this
      · have hjp := h.injective he
        have : j = add41 i1 4 := by rw [← hnj, hjp]; ext; dsimp [nxt, add41]; omega
        exact hj_not.2.2.2.2 this
      · exact absurd he hne_w
    have hjn_low : (h jnext).val < 37 := by
      by_contra hge; push Not at hge
      have hne_w : h jnext ≠ w := hjn_adj.ne.symm
      have hmem : h jnext ∈ ({x1, x2, x3, w} : Finset (Fin 41)) := by
        rw [h4eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        have hlt := (h jnext).isLt
        have : (h jnext).val = 37 ∨ (h jnext).val = 38 ∨ (h jnext).val = 39 ∨ (h jnext).val = 40 := by omega
        rcases this with hv | hv | hv | hv
        · left; exact Fin.ext hv
        · right; left; exact Fin.ext hv
        · right; right; left; exact Fin.ext hv
        · right; right; right; exact Fin.ext hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with he | he | he | he
      · have hjn := h.injective he
        have : j = add41 i1 0 := by ext; have := congrArg Fin.val hjn; dsimp [jnext, nxt, add41] at this ⊢; omega
        exact hj_not.1 this
      · have hjn := h.injective he
        have : j = add41 i1 1 := by ext; have := congrArg Fin.val hjn; dsimp [jnext, nxt, add41] at this ⊢; omega
        exact hj_not.2.1 this
      · have hjn := h.injective he
        have : j = add41 i1 2 := by ext; have := congrArg Fin.val hjn; dsimp [jnext, nxt, add41] at this ⊢; omega
        exact hj_not.2.2.1 this
      · exact absurd he hne_w
    have hq1 := g41_high_unique_low w hw37 (h jprev) hjp_low hjp_adj.symm
    have hq2 := g41_high_unique_low w hw37 (h jnext) hjn_low hjn_adj
    exact hjp_ne_jn (Fin.ext (hq1.trans hq2.symm))
  · have hx1 := hmid_high 1 (by omega) (by omega)
    have hx2 := hmid_high 2 (by omega) (by omega)
    have hx3 := hmid_high 3 (by omega) (by omega)
    have hx4 := hmid_high 4 (by omega) (by omega)
    have ha0 := hadj_step 0; rw [h0eq] at ha0
    have ha1 := hadj_step 1
    have ha2 := hadj_step 2
    have ha3 := hadj_step 3
    have ha4 := hadj_step 4; rw [show (4 : Nat) + 1 = gap by omega, hadd_gap] at ha4
    have hne : ∀ a b : Nat, 1 ≤ a → a < b → b ≤ 4 → h (add41 i1 a) ≠ h (add41 i1 b) := by
      intro a b _ _ _ heq
      have := congrArg Fin.val (h.injective heq); dsimp [add41] at this; omega
    have h14 := g41_high_4path_ends_adj _ _ _ _ hx1 hx2 hx3 hx4
      (hne 1 2 (by omega) (by omega) (by omega))
      (hne 1 3 (by omega) (by omega) (by omega))
      (hne 1 4 (by omega) (by omega) (by omega))
      (hne 2 3 (by omega) (by omega) (by omega))
      (hne 2 4 (by omega) (by omega) (by omega))
      (hne 3 4 (by omega) (by omega) (by omega))
      ha1 ha2 ha3
    have hq1 := g41_high_unique_low _ hx1 (h i1) (hidx_lt k) ha0.symm
    have hq4 := g41_high_unique_low _ hx4 (h i2) (hidx_lt k') ha4
    have hqa := g41_high_adj_q_adj _ _ hx1 hx4 h14
    show g37AdjB (g37Fun k).val (g37Fun k').val = true
    dsimp only [g37Fun]
    rw [hq1, hq4]; exact hqa

private theorem main_proof : ∃ G : SimpleGraph (Fin 41), IsPlanar G ∧ IsHypohamiltonian G :=
  ⟨G41, G41_planar, G41_not_ham, G41_minus_ham⟩

end OMA.P_arxiv_2403_18384

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_18384.main :=
  OMA.P_arxiv_2403_18384.main_proof
