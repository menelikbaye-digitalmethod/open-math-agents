import OMAStatements.S_oeis_a000330

/-!
An integral divisor and square test for the remaining square and nonsquare
orders. The square table through 2048 is from blakestone-x (merged PR 20628,
commit 3f35fa7105bcbed32c0c54e931a9674f8ce90688). The 2049–4096 table
was found by syominnikita using a CRT search based on blakestone-x's
A000330/search.cpp. Each row is checked by the Lean kernel below.
The same polynomial family of triples works at every order.
-/
namespace OMA.R_oeis_a000330_R2
open OMA.S_oeis_a000330

private theorem square_formula (n : Int) :
    generalizedPolygonalPyramidal 4 n = n*(n+1)*(2*n+1)/6 := by rfl

private theorem reflection (n : Int) : generalizedPolygonalPyramidal 4 (-n-1) = -generalizedPolygonalPyramidal 4 n := by
  let q := n / 6
  let j := n % 6
  have eqn : n = 6*q+j := by dsimp [q,j]; omega
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by dsimp [j]; omega
  have hd : (6 : Int) ∣ n*(n+1)*(2*n+1) := by
    have hj : (6 : Int) ∣ j*(j+1)*(2*j+1) := by
      rcases cases with h|h|h|h|h|h <;> rw [h] <;> decide
    obtain ⟨b,hb⟩ := hj
    refine ⟨72*q^3 + 36*q^2*j + 6*q*j^2 + 18*q^2 + 6*q*j + q + b, ?_⟩
    rw [eqn]
    grind
  simp only [square_formula]
  rw [show (-n-1)*(-n-1+1)*(2*(-n-1)+1) = -(n*(n+1)*(2*n+1)) by grind]
  exact Int.neg_ediv_of_dvd hd

private theorem reflectRep {z : Int} (h : (∃ a b c : Int, z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c)) : (∃ a b c : Int, -z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  obtain ⟨a,b,c,e⟩ := h
  refine ⟨-a-1,-b-1,-c-1,?_⟩
  rw [reflection,reflection,reflection,e]
  omega

private theorem verifyBlock (base size n : Nat) (table : List (Int × Int × Int))
    (checked : table.map (fun w => generalizedPolygonalPyramidal 4 w.1 + generalizedPolygonalPyramidal 4 w.2.1 + generalizedPolygonalPyramidal 4 w.2.2) =
      (List.range size).map (fun j : Nat => ((base+j : Nat) : Int)))
    (lo : base ≤ n) (hi : n < base+size) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  have mem : (n : Int) ∈ (List.range size).map (fun j : Nat => ((base+j : Nat) : Int)) :=
    List.mem_map.mpr ⟨n-base, List.mem_range.mpr (by omega), by omega⟩
  rw [← checked] at mem
  obtain ⟨⟨a,b,c⟩,_,e⟩ := List.mem_map.mp mem
  exact ⟨a,b,c,e.symm⟩

private theorem b0 (n : Nat) (lo : 0 ≤ n) (hi : n < 32) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 0 32 n [
    (0,0,-1), (-1,-1,1), (0,1,1), (-2,-2,2),
    (-1,-2,2), (-1,-1,2), (0,1,2), (1,1,2),
    (-2,-3,3), (-1,-3,3), (0,2,2), (1,2,2),
    (-2,-2,3), (-1,-2,3), (-1,-1,3), (0,1,3),
    (-1,-4,4), (1,4,-4), (73,145,-152), (0,2,3),
    (1,2,3), (2,4,-4), (-4,-6,6), (8,8,-11),
    (-2,-3,4), (-1,-3,4), (1,4,-3), (-4,-4,5),
    (0,3,3), (-1,-2,4), (-1,-1,4), (0,1,4)
  ] _ lo hi
  decide +kernel

private theorem b32 (n : Nat) (lo : 32 ≤ n) (hi : n < 64) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 32 32 n [
    (1,1,4), (2,3,3), (-5,-8,8), (0,2,4),
    (-1,-6,6), (1,6,-6), (15,18,-22), (3,5,-5),
    (-2,-4,5), (-1,-4,5), (1,5,-4), (-119,-429,431),
    (0,3,4), (1,3,4), (2,5,-4), (-4,-5,6),
    (-2,-7,7), (-1,-7,7), (-1,-3,5), (1,5,-3),
    (-9,-16,16), (-2,-2,5), (-1,-2,5), (-1,-1,5),
    (0,1,5), (1,1,5), (3,3,4), (-3,-8,8),
    (0,2,5), (-1,-5,6), (1,6,-5), (-2,-8,8)
  ] _ lo hi
  decide +kernel

private theorem b64 (n : Nat) (lo : 64 ≤ n) (hi : n < 96) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 64 32 n [
    (-1,-8,8), (1,8,-8), (2,6,-5), (-4,-9,9),
    (145,583,-587), (0,3,5), (1,3,5), (-4,-6,7),
    (-3,-4,6), (-146,-287,298), (2,3,5), (3,6,-5),
    (-2,-4,6), (-1,-4,6), (1,6,-4), (4,7,-7),
    (-2,-9,9), (-1,-9,9), (1,9,-9), (3,3,5),
    (-2,-6,7), (0,4,5), (-1,-3,6), (1,6,-3),
    (138,940,-942), (-2,-2,6), (-1,-2,6), (-1,-1,6),
    (0,1,6), (1,1,6), (4,8,-8), (-3,-10,10)
  ] _ lo hi
  decide +kernel

private theorem b96 (n : Nat) (lo : 96 ≤ n) (hi : n < 128) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 96 32 n [
    (0,2,6), (1,2,6), (-9,-9,11), (-2,-10,10),
    (-1,-10,10), (1,10,-10), (214,1281,-1284), (-7,-7,9),
    (5,7,-7), (0,3,6), (1,3,6), (-4,-11,11),
    (-3,-7,8), (-2,-5,7), (-1,-5,7), (1,5,5),
    (-2,-7,8), (-1,-7,8), (1,8,-7), (2,5,5),
    (-3,-11,11), (26,77,-79), (2,8,-7), (3,3,6),
    (-2,-11,11), (0,4,6), (1,4,6), (8,8,-10),
    (3,5,5), (-2,-4,7), (-1,-4,7), (1,7,-4)
  ] _ lo hi
  decide +kernel

private theorem b128 (n : Nat) (lo : 128 ≤ n) (hi : n < 160) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 128 32 n [
    (258003,-264282,108702), (10,15,-17), (-3,-3,7), (2,7,-4),
    (334,1331,-1339), (238,453,-475), (-2,-3,7), (-1,-3,7),
    (1,7,-3), (51,121,-125), (-2,-2,7), (-1,-2,7),
    (-1,-1,7), (0,1,7), (1,1,7), (-2,-12,12),
    (-1,-12,12), (0,2,7), (0,5,6), (1,5,6),
    (-2,-6,8), (-1,-6,8), (1,8,-6), (2,5,6),
    (-39,-54,59), (33,38,-46), (0,3,7), (1,3,7),
    (-10,-21,21), (-9,-19,19), (3,12,-12), (2,3,7)
  ] _ lo hi
  decide +kernel

private theorem b160 (n : Nat) (lo : 160 ≤ n) (hi : n < 192) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 160 32 n [
    (-4,-5,8), (-9,-10,12), (-8,-9,11), (3,8,-6),
    (-3,-13,13), (5,5,5), (-5,-14,14), (-4,-9,10),
    (-2,-13,13), (-1,-13,13), (0,4,7), (1,4,7),
    (6,9,-9), (-2,-5,8), (-1,-5,8), (1,8,-5),
    (-3,-9,10), (-190,-529,536), (-37,-128,128), (2,8,-5),
    (-2,-9,10), (-1,-9,10), (0,6,6), (1,6,6),
    (3,4,7), (-3,-4,8), (2,10,-9), (2,6,6),
    (3,8,-5), (-2,-4,8), (-1,-4,8), (1,8,-4)
  ] _ lo hi
  decide +kernel

private theorem b192 (n : Nat) (lo : 192 ≤ n) (hi : n < 224) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 192 32 n [
    (46,71,-78), (-2,-7,9), (-1,-7,9), (0,5,7),
    (-1,-14,14), (1,14,-14), (-2,-3,8), (-1,-3,8),
    (1,8,-3), (2,14,-14), (-2,-2,8), (-1,-2,8),
    (-1,-1,8), (0,1,8), (1,1,8), (-4,-10,11),
    (3,9,-7), (0,2,8), (1,2,8), (-4,-15,15),
    (4,6,6), (3,-3,8), (2,2,8), (-5,-8,10),
    (-3,-10,11), (-9,-14,15), (0,3,8), (1,3,8),
    (-2,-10,11), (-1,-10,11), (1,11,-10), (2,3,8)
  ] _ lo hi
  decide +kernel

private theorem b224 (n : Nat) (lo : 224 ≤ n) (hi : n < 256) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 224 32 n [
    (-2,-15,15), (-1,-15,15), (1,15,-15), (15,21,-24),
    (-11,-17,18), (-2,-6,9), (-1,-6,9), (0,6,7),
    (1,6,7), (-7,-18,18), (0,4,8), (1,4,8),
    (2,6,7), (5,6,6), (273,983,-991), (2,4,8),
    (-3,-8,10), (-4,-5,9), (-4,-16,16), (13,23,-25),
    (-2,-8,10), (-1,-8,10), (1,10,-8), (-6,-9,11),
    (3,4,8), (5,9,-7), (-3,-5,9), (-3,-16,16),
    (55,86,-94), (7,-7,8), (-2,-5,9), (-1,-5,9)
  ] _ lo hi
  decide +kernel

private theorem b256 (n : Nat) (lo : 256 ≤ n) (hi : n < 288) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 256 32 n [
    (-1,-16,16), (1,16,-16), (-6,-12,13), (0,5,8),
    (1,5,8), (2,16,-16), (-3624,-3743,4641), (198,317,-342),
    (-2,-11,12), (-1,-11,12), (1,12,-11), (26,36,-41),
    (-17,-42,42), (3,9,-5), (-2,-4,9), (-1,-4,9),
    (1,9,-4), (3,5,8), (-7,-10,12), (-3,-3,9),
    (2,9,-4), (-9,-15,16), (-12,-28,28), (-2,-3,9),
    (-1,-3,9), (1,7,7), (560,686,-794), (-2,-2,9),
    (-1,-2,9), (-1,-1,9), (0,1,9), (1,1,9)
  ] _ lo hi
  decide +kernel

private theorem b288 (n : Nat) (lo : 288 ≤ n) (hi : n < 320) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 288 32 n [
    (-2,-17,17), (-1,-17,17), (0,2,9), (1,2,9),
    (-11,-14,16), (-2,-7,10), (-1,-7,10), (0,6,8),
    (1,6,8), (-3,-9,11), (2693,3467,-3942), (0,3,9),
    (1,3,9), (-2,-9,11), (-1,-9,11), (1,11,-9),
    (2,3,9), (-9,-12,14), (-6,-19,19), (2,11,-9),
    (-3,-12,13), (3,6,8), (-4,-18,18), (-6,-8,11),
    (-2,-12,13), (-1,-12,13), (1,13,-12), (0,4,9),
    (1,4,9), (27,56,-59), (2,13,-12), (-3,-18,18)
  ] _ lo hi
  decide +kernel

private theorem b320 (n : Nat) (lo : 320 ≤ n) (hi : n < 352) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 320 32 n [
    (2,4,9), (7,10,-9), (6,6,7), (-2,-18,18),
    (-1,-18,18), (1,18,-18), (12,17,-19), (3,13,-12),
    (-10,-17,18), (-2,-6,10), (-1,-6,10), (1,10,-6),
    (4,11,-9), (-132,-353,358), (-55,-233,233), (2,10,-6),
    (-5,-8,11), (11,12,-14), (3,18,-18), (14,25,-27),
    (0,5,9), (1,5,9), (30,66,-69), (4,13,-12),
    (0,7,8), (1,7,8), (21,37,-40), (-4,-19,19),
    (8,12,-12), (2,7,8), (-3,-5,10), (-4,-10,12)
  ] _ lo hi
  decide +kernel

private theorem b352 (n : Nat) (lo : 352 ≤ n) (hi : n < 384) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 352 32 n [
    (-4,-8,11), (-17,-43,43), (-2,-5,10), (-1,-5,10),
    (1,10,-5), (-4,-4,10), (3,7,8), (-15,-17,20),
    (-2,-19,19), (-1,-19,19), (1,19,-19), (-12,-16,18),
    (-2,-10,12), (-1,-10,12), (-1,-8,11), (1,11,-8),
    (5,13,-12), (3,10,-5), (-2,-4,10), (-1,-4,10),
    (1,10,-4), (8,13,-13), (4,7,8), (-3,-3,10),
    (0,6,9), (1,6,9), (13,20,-22), (-2,-3,10),
    (-1,-3,10), (1,10,-3), (-14,-24,25), (-2,-2,10)
  ] _ lo hi
  decide +kernel

private theorem b384 (n : Nat) (lo : 384 ≤ n) (hi : n < 416) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 384 32 n [
    (-1,-2,10), (-1,-1,10), (0,1,10), (1,1,10),
    (48,193,-195), (-8,-23,23), (0,2,10), (1,2,10),
    (-10,-14,16), (6,11,-9), (-8,-10,13), (2,2,10),
    (4,11,-8), (-109,-264,269), (13,13,-16), (0,3,10),
    (-1,-20,20), (1,20,-20), (14,16,-19), (-36,-87,88),
    (2,3,10), (2,20,-20), (4,6,9), (-4,-14,15),
    (0,8,8), (1,8,8), (-3,-7,11), (-5,-21,21),
    (-19,-35,36), (2,8,8), (-2,-7,11), (0,4,10)
  ] _ lo hi
  decide +kernel

private theorem b416 (n : Nat) (lo : 416 ≤ n) (hi : n < 448) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 416 32 n [
    (1,4,10), (1351,2581,-2700), (-7,-12,14), (-7,-8,12),
    (-2,-14,15), (-1,-14,15), (1,15,-14), (18,18,-23),
    (-18,-47,47), (0,7,9), (1,7,9), (-4,-21,21),
    (18,40,-42), (-3,-11,13), (2,7,9), (5,6,9),
    (-4,-9,12), (-2,-11,13), (-1,-11,13), (1,13,-11),
    (-3,-21,21), (-4,-6,11), (4,8,8), (2,13,-11),
    (0,5,10), (-1,-21,21), (1,21,-21), (-7,-10,13),
    (-10,-27,27), (-2,-9,12), (-1,-9,12), (1,12,-9)
  ] _ lo hi
  decide +kernel

private theorem b448 (n : Nat) (lo : 448 ≤ n) (hi : n < 480) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 448 32 n [
    (3,13,-11), (-10,-12,15), (-2,-6,11), (-1,-6,11),
    (1,11,-6), (7,13,-12), (3,5,10), (3,21,-21),
    (2,11,-6), (6,11,-8), (13,18,-20), (-33,-42,47),
    (3,12,-9), (-11,-13,16), (-4,-5,11), (5,8,8),
    (4,13,-11), (3,11,-6), (-28,-86,86), (-4,-15,16),
    (-7,-7,12), (8,12,-11), (-4,-22,22), (-3,-5,11),
    (-9,-26,26), (-8,-17,18), (-6,-23,23), (-2,-5,11),
    (-1,-5,11), (1,6,10), (-4,-4,11), (-3,-22,22)
  ] _ lo hi
  decide +kernel

private theorem b480 (n : Nat) (lo : 480 ≤ n) (hi : n < 512) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 480 32 n [
    (-2,-15,16), (-1,-15,16), (1,16,-15), (-2,-22,22),
    (-1,-22,22), (1,22,-22), (2,16,-15), (-3,-4,11),
    (-1033,-1227,1433), (0,8,9), (1,8,9), (-2,-4,11),
    (-1,-4,11), (1,11,-4), (2,8,9), (-4,-12,14),
    (-3,-3,11), (2,11,-4), (3,22,-22), (-5,-23,23),
    (-2,-3,11), (-1,-3,11), (1,11,-3), (3,8,9),
    (-2,-2,11), (-1,-2,11), (-1,-1,11), (0,1,11),
    (1,1,11), (-1,-12,14), (-1,-8,12), (0,2,11)
  ] _ lo hi
  decide +kernel

private theorem b512 (n : Nat) (lo : 512 ≤ n) (hi : n < 544) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 512 32 n [
    (1,2,11), (93,144,-157), (2,14,-12), (2,12,-8),
    (2,2,11), (8,13,-12), (-12,-32,32), (4,8,9),
    (0,3,11), (1,3,11), (-7,-17,18), (3,14,-12),
    (-3,-23,23), (0,7,10), (1,7,10), (-34,-34,42),
    (-2,-23,23), (-1,-23,23), (1,23,-23), (-4,-16,17),
    (6,21,-21), (-2,-10,13), (-1,-10,13), (1,13,-10),
    (0,4,11), (1,4,11), (43,163,-165), (2,13,-10),
    (-3,-16,17), (2,4,11), (-194,-264,294), (3,23,-23)
  ] _ lo hi
  decide +kernel

private theorem b544 (n : Nat) (lo : 544 ≤ n) (hi : n < 576) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 544 32 n [
    (-2,-16,17), (-1,-16,17), (1,17,-16), (-309,-601,626),
    (3,13,-10), (-87,-113,127), (2,17,-16), (-13,-24,25),
    (-13,-19,21), (-1996,-10962,10983), (-3,-7,12), (4,7,10),
    (-10,-20,21), (-9,-19,20), (-2,-7,12), (-1,-7,12),
    (1,12,-7), (0,5,11), (1,5,11), (13,15,-17),
    (2,12,-7), (-5,-6,12), (2,5,11), (6,6,10),
    (125,218,-232), (8,12,-10), (0,9,9), (1,9,9),
    (6,16,-15), (3,12,-7), (7,13,-11), (-2,-24,24)
  ] _ lo hi
  decide +kernel

private theorem b576 (n : Nat) (lo : 576 ≤ n) (hi : n < 608) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 576 32 n [
    (-1,-24,24), (1,24,-24), (-72,-201,203), (-12,-18,20),
    (5,7,10), (2,24,-24), (-48,-109,111), (-5,-17,18),
    (3,9,9), (-3,-13,15), (-7,-14,16), (41,86,-90),
    (-7,-8,13), (0,8,10), (-1,-13,15), (1,15,-13),
    (1086,2186,-2273), (-19,-29,31), (-2,-6,12), (-1,-6,12),
    (1,12,-6), (0,6,11), (1,6,11), (-4,-17,18),
    (2,12,-6), (-4,-9,13), (2,6,11), (3,8,10),
    (3,15,-13), (-11,-12,16), (-4,-5,12), (-9,-9,14)
  ] _ lo hi
  decide +kernel

private theorem b608 (n : Nat) (lo : 608 ≤ n) (hi : n < 640) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 608 32 n [
    (-3,-17,18), (3,12,-6), (-3,-9,13), (3,6,11),
    (-2,-17,18), (-1,-17,18), (-2,-9,13), (-1,-9,13),
    (1,13,-9), (-17,-32,33), (2,18,-17), (-2,-5,12),
    (-1,-5,12), (1,12,-5), (-4,-4,12), (13,13,-15),
    (-2,-25,25), (-1,-25,25), (1,25,-25), (3,18,-17),
    (-11,-22,23), (-2,-11,14), (-1,-11,14), (1,14,-11),
    (-45,-99,101), (28,58,-61), (3,12,-5), (-2,-4,12),
    (-1,-4,12), (1,12,-4), (-7,-27,27), (3,25,-25)
  ] _ lo hi
  decide +kernel

private theorem b640 (n : Nat) (lo : 640 ≤ n) (hi : n < 672) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 640 32 n [
    (-3,-3,12), (2,12,-4), (-9,-13,16), (4,18,-17),
    (-2,-3,12), (-1,-3,12), (0,7,11), (1,7,11),
    (-2,-2,12), (-1,-2,12), (-1,-1,12), (0,1,12),
    (1,1,12), (-1310,-1347,1673), (14,18,-20), (0,2,12),
    (1,2,12), (219,1326,-1329), (-22,-63,63), (22,55,-57),
    (2,2,12), (6,9,9), (-4,-26,26), (-4,-14,16),
    (0,3,12), (1,3,12), (-15,-41,41), (6,24,-24),
    (5,18,-17), (2,3,12), (0,9,10), (1,9,10)
  ] _ lo hi
  decide +kernel

private theorem b672 (n : Nat) (lo : 672 ≤ n) (hi : n < 704) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 672 32 n [
    (-3,-14,16), (-6,-7,13), (-3,-8,13), (-2,-26,26),
    (-1,-26,26), (-1,-14,16), (-2,-8,13), (-1,-8,13),
    (0,4,12), (1,4,12), (2,16,-14), (17047,-17007,-3292),
    (-2,-18,19), (-1,-18,19), (1,19,-18), (123,153,-177),
    (6,6,11), (-10,-17,19), (2,19,-18), (3,16,-14),
    (-106,-139,156), (3,13,-8), (3,4,12), (-12,-24,25),
    (-9,-30,30), (56,96,-103), (-5,-7,13), (3,19,-18),
    (-5,-10,14), (5,7,11), (11,14,-14), (1126,2536,-2609)
  ] _ lo hi
  decide +kernel

private theorem b704 (n : Nat) (lo : 704 ≤ n) (hi : n < 736) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 704 32 n [
    (-5,-12,15), (0,5,12), (1,5,12), (4,16,-14),
    (41,106,-109), (4,13,-8), (0,8,11), (1,8,11),
    (16,27,-29), (8,14,-12), (-4,-7,13), (2,8,11),
    (-4,-10,14), (-24,-71,71), (-17,-22,25), (3,5,12),
    (-4,-12,15), (6,14,-11), (-24,-34,37), (-3,-7,13),
    (-3,-27,27), (-3,-10,14), (9,21,-21), (-2,-7,13),
    (-1,-7,13), (-1,-27,27), (-1,-10,14), (1,14,-10),
    (5,16,-14), (-2,-12,15), (-1,-12,15), (1,15,-12)
  ] _ lo hi
  decide +kernel

private theorem b736 (n : Nat) (lo : 736 ≤ n) (hi : n < 768) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 736 32 n [
    (-18,-35,36), (6,7,11), (8,13,-10), (2,15,-12),
    (4,8,11), (0,6,12), (1,6,12), (3,27,-27),
    (3,14,-10), (-16,-31,32), (2,6,12), (-4,-19,20),
    (3,15,-12), (8,17,-16), (-4,-6,13), (-9,-10,15),
    (172,371,-384), (7,18,-17), (-5,-28,28), (3,6,12),
    (-3,-19,20), (-9,-31,31), (4,13,-7), (-3,-6,13),
    (-2,-19,20), (-1,-19,20), (1,20,-19), (-2,-6,13),
    (-1,-6,13), (1,13,-6), (2,20,-19), (6,26,-26)
  ] _ lo hi
  decide +kernel

private theorem b768 (n : Nat) (lo : 768 ≤ n) (hi : n < 800) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 768 32 n [
    (6,16,-14), (-2,-15,17), (0,10,10), (1,10,10),
    (17,21,-24), (-12,-12,17), (8,9,9), (2,10,10),
    (6,19,-18), (-24,-50,51), (3,13,-6), (-3,-28,28),
    (8,24,-24), (-5,-9,14), (-39,-99,100), (-2,-28,28),
    (-1,-28,28), (1,28,-28), (-6,-20,21), (-69,-94,104),
    (-2,-5,13), (-1,-5,13), (0,7,12), (0,9,11),
    (1,9,11), (8,8,10), (2,13,-5), (2,7,12),
    (2,9,11), (-4,-9,14), (3,28,-28), (15,20,-22)
  ] _ lo hi
  decide +kernel

private theorem b800 (n : Nat) (lo : 800 ≤ n) (hi : n < 832) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 800 32 n [
    (-3,-4,13), (6,8,11), (61,276,-278), (3,13,-5),
    (-2,-4,13), (-1,-4,13), (1,13,-4), (-19,-54,54),
    (-17,-48,48), (-3,-3,13), (-2,-9,14), (-1,-9,14),
    (1,14,-9), (-2,-3,13), (-1,-3,13), (1,13,-3),
    (2,14,-9), (-2,-2,13), (-1,-2,13), (-1,-1,13),
    (0,1,13), (1,1,13), (156,395,-404), (-172,-1297,1297),
    (0,2,13), (1,2,13), (-8,-14,17), (-4,-20,21),
    (-42,-157,157), (2,2,13), (9,17,-16), (-16,-16,21)
  ] _ lo hi
  decide +kernel

private theorem b832 (n : Nat) (lo : 832 ≤ n) (hi : n < 864) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 832 32 n [
    (-4,-13,16), (0,3,13), (1,3,13), (110,669,-671),
    (-3,-20,21), (-89,-340,341), (2,3,13), (-5,-16,18),
    (-2,-20,21), (-1,-20,21), (1,21,-20), (23,58,-60),
    (-51,-58,68), (-2,-13,16), (-1,-13,16), (1,16,-13),
    (4,-2,13), (0,4,13), (1,4,13), (2,16,-13),
    (6,20,-19), (27,43,-47), (0,8,12), (-1,-11,15),
    (1,15,-11), (-1000,-1484,1621), (-17,-27,29), (2,8,12),
    (2,15,-11), (-4,-8,14), (-14,-41,41), (3,4,13)
  ] _ lo hi
  decide +kernel

private theorem b864 (n : Nat) (lo : 864 ≤ n) (hi : n < 896) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 864 32 n [
    (-3,-16,18), (33,107,-109), (5,14,-9), (11,19,-19),
    (-2,-16,18), (-1,-16,18), (1,18,-16), (4,21,-20),
    (26,72,-74), (-8,-22,23), (0,5,13), (-1,-8,14),
    (1,14,-8), (106,120,-144), (78,88,-106), (2,5,13),
    (2,14,-8), (6,7,12), (6,9,11), (3,18,-16),
    (4,8,12), (4,15,-11), (-4,-30,30), (36,47,-54),
    (3,5,13), (3,14,-8), (-9,-15,18), (0,10,11),
    (1,10,11), (36,86,-89), (-5,-7,14), (-3,-30,30)
  ] _ lo hi
  decide +kernel

private theorem b896 (n : Nat) (lo : 896 ≤ n) (hi : n < 928) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 896 32 n [
    (2,10,11), (-49,-139,140), (9,18,-17), (-2,-30,30),
    (-1,-30,30), (1,30,-30), (6,14,-9), (-200,-612,618),
    (4,5,13), (2,30,-30), (-6,-31,31), (-9,-11,16),
    (18,23,-26), (5,8,12), (0,6,13), (1,6,13),
    (196,916,-920), (43,43,-55), (3,30,-30), (2,6,13),
    (-10,-24,25), (-10,-19,21), (48,49,-62), (-3,-7,14),
    (-3,-21,22), (4,10,11), (-7,-22,23), (-2,-7,14),
    (-1,-7,14), (-1,-21,22), (1,22,-21), (11,15,-14)
  ] _ lo hi
  decide +kernel

private theorem b928 (n : Nat) (lo : 928 ≤ n) (hi : n < 960) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 928 32 n [
    (-2117,-5162,5277), (2,14,-7), (2,22,-21), (-5,-31,31),
    (6,21,-20), (-7,-32,32), (8,14,-10), (0,9,12),
    (1,9,12), (6,16,-13), (3,14,-7), (3,22,-21),
    (2,9,12), (-4,-10,15), (43,53,-62), (72,203,-207),
    (-5,-17,19), (-7,-9,15), (-4,-6,14), (-4,-31,31),
    (-12,-21,23), (3,9,12), (-3,-10,15), (7,14,-9),
    (-4,-14,17), (-12,-13,18), (-2,-10,15), (-1,-10,15),
    (1,15,-10), (19,26,-29), (-6,-22,23), (0,7,13)
  ] _ lo hi
  decide +kernel

private theorem b960 (n : Nat) (lo : 960 ≤ n) (hi : n < 992) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 960 32 n [
    (-1,-6,14), (-1,-31,31), (1,31,-31), (28,30,-37),
    (2,7,13), (-2,-14,17), (-1,-14,17), (1,17,-14),
    (150,153,-192), (-3,-17,19), (9,19,-18), (2,17,-14),
    (-837,-1297,1403), (-2,-17,19), (-1,-17,19), (1,19,-17),
    (-4,-12,16), (831141,-828138,-183739), (2753,7368,-7495), (2,19,-17),
    (-3,-5,14), (-6,-9,15), (6,10,11), (-5,-22,23),
    (-2,-5,14), (-1,-5,14), (1,14,-5), (-4,-4,14),
    (3,19,-17), (-2,-12,16), (-1,-12,16), (1,16,-12)
  ] _ lo hi
  decide +kernel

private theorem b992 (n : Nat) (lo : 992 ≤ n) (hi : n < 1024) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 992 32 n [
    (-67,-222,223), (20,23,-27), (-5,-32,32), (2,16,-12),
    (-3,-4,14), (-9,-24,25), (-7,-33,33), (3,14,-5),
    (-2,-4,14), (-1,-4,14), (1,14,-4), (-7,-15,18),
    (3,16,-12), (-3,-3,14), (2,14,-4), (-9,-10,16),
    (-3,-22,23), (-2,-3,14), (-1,-3,14), (1,14,-3),
    (0,11,11), (-1,-22,23), (-1,-2,14), (-1,-1,14),
    (0,1,14), (1,1,14), (2,23,-22), (-3,-32,32),
    (0,2,14), (1,2,14), (-4,-9,15), (0,8,13)
  ] _ lo hi
  decide +kernel

private theorem b1024 (n : Nat) (lo : 1024 ≤ n) (hi : n < 1056) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1024 32 n [
    (-1,-32,32), (1,32,-32), (3,11,11), (3,23,-22),
    (2,8,13), (0,3,14), (1,3,14), (-3,-9,15),
    (2350841,-2350799,-89333), (-32,-107,107), (2,3,14), (0,10,12),
    (-1,-9,15), (1,15,-9), (3,32,-32), (-6,-15,18),
    (2,10,12), (2,15,-9), (4,11,11), (3,3,14),
    (-7,-13,17), (0,4,14), (1,4,14), (174096,-174008,-20074),
    (-94,-139,151), (3,10,12), (2,4,14), (11,17,-16),
    (6,31,-31), (4,8,13), (4,32,-32), (-5,-18,20)
  ] _ lo hi
  decide +kernel

private theorem b1056 (n : Nat) (lo : 1056 ≤ n) (hi : n < 1088) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1056 32 n [
    (-6,-11,16), (6,17,-14), (-7,-7,15), (3,4,14),
    (-21,-26,30), (-8,-24,25), (-8,-19,21), (38,133,-135),
    (-5,-15,18), (4,10,12), (4,15,-9), (5,11,11),
    (5,23,-22), (9,28,-28), (0,5,14), (1,5,14),
    (36,59,-64), (8,18,-16), (-11,-13,18), (2,5,14),
    (9,9,11), (36,122,-124), (5,8,13), (5,32,-32),
    (-3,-18,20), (-5,-11,16), (11,24,-24), (-12,-22,24),
    (-2,-18,20), (-1,-18,20), (1,20,-18), (168,288,-307)
  ] _ lo hi
  decide +kernel

private theorem b1088 (n : Nat) (lo : 1088 ≤ n) (hi : n < 1120) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1088 32 n [
    (-2,-33,33), (-1,-33,33), (1,33,-33), (-4,-23,24),
    (-9,-36,36), (-2,-15,18), (-1,-15,18), (1,18,-15),
    (11,15,-13), (-4,-11,16), (-15,-32,33), (-2,-8,15),
    (-1,-8,15), (1,15,-8), (21,46,-48), (3,33,-33),
    (0,9,13), (-1,-23,24), (0,6,14), (1,6,14),
    (3,18,-15), (2,9,13), (-2,-11,16), (-1,-11,16),
    (1,16,-11), (-222,-377,400), (3,15,-8), (4,20,-18),
    (2,16,-11), (-14,-44,44), (3,9,13), (3,24,-23)
  ] _ lo hi
  decide +kernel

private theorem b1120 (n : Nat) (lo : 1120 ≤ n) (hi : n < 1152) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1120 32 n [
    (3,6,14), (-4,-13,17), (21,25,-29), (118,743,-745),
    (4,18,-15), (3,16,-11), (-5,-34,34), (6,15,-9),
    (-11,-27,28), (8,22,-21), (-3,-13,17), (9,16,-13),
    (-44,-83,86), (173,657,-662), (-2,-13,17), (-1,-13,17),
    (1,17,-13), (-40,-84,86), (173,1318,-1320), (-7,-16,19),
    (2,17,-13), (4,16,-11), (-4,-34,34), (13,18,-18),
    (-3,-7,15), (-12,-14,19), (-6,-24,25), (-6,-19,21),
    (-2,-7,15), (-1,-7,15), (1,15,-7), (-3,-34,34)
  ] _ lo hi
  decide +kernel

private theorem b1152 (n : Nat) (lo : 1152 ≤ n) (hi : n < 1184) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1152 32 n [
    (-8,-9,16), (7,23,-22), (2,15,-7), (0,7,14),
    (0,11,12), (1,11,12), (33,40,-47), (5,9,13),
    (2,7,14), (2,11,12), (-480,-529,636), (3,15,-7),
    (7,32,-32), (4,17,-13), (5,16,-11), (2907041,-3509705,2652651),
    (-69,-189,191), (3,7,14), (3,11,12), (-4,-6,15),
    (-5,-19,21), (65,103,-112), (-10,-13,18), (-6,-16,19),
    (6,20,-18), (-25,-44,46), (8,19,-17), (4,15,-7),
    (-3,-6,15), (-5,-10,16), (11,26,-26), (11,16,-14)
  ] _ lo hi
  decide +kernel

private theorem b1184 (n : Nat) (lo : 1184 ≤ n) (hi : n < 1216) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1184 32 n [
    (-2,-6,15), (-1,-6,15), (1,15,-6), (-4,-24,25),
    (-4,-19,21), (20,40,-42), (2,15,-6), (6,15,-8),
    (-24,-25,31), (58,255,-257), (8,16,-12), (-5,-35,35),
    (-3,-24,25), (-3,-19,21), (21,31,-34), (3,15,-6),
    (-2,-24,25), (-1,-24,25), (-1,-19,21), (1,21,-19),
    (0,10,13), (1,10,13), (-3,-10,16), (2,21,-19),
    (-17,-52,52), (-2,-5,15), (-1,-5,15), (-1,-10,16),
    (1,16,-10), (43,113,-116), (39,67,-72), (2,15,-5)
  ] _ lo hi
  decide +kernel

private theorem b1216 (n : Nat) (lo : 1216 ≤ n) (hi : n < 1248) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1216 32 n [
    (2,16,-10), (8,23,-22), (3,10,13), (0,8,14),
    (1,8,14), (-3,-4,15), (-19,-21,26), (24,33,-37),
    (-2,-35,35), (-1,-35,35), (-1,-4,15), (1,15,-4),
    (8,32,-32), (-2,-16,19), (-1,-16,19), (1,19,-16),
    (4,21,-19), (3,8,14), (-2,-3,15), (-1,-3,15),
    (1,15,-3), (-6,-9,16), (-2,-2,15), (-1,-2,15),
    (-1,-1,15), (0,1,15), (1,1,15), (-317,-1876,1878),
    (3,19,-16), (0,2,15), (1,2,15), (6,11,12)
  ] _ lo hi
  decide +kernel

private theorem b1248 (n : Nat) (lo : 1248 ≤ n) (hi : n < 1280) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1248 32 n [
    (-32,-108,108), (4,8,14), (2,2,15), (7,16,-11),
    (-14,-16,21), (-79,-139,146), (0,3,15), (1,3,15),
    (5,25,-24), (5,21,-19), (-12,-42,42), (2,3,15),
    (-5,-14,18), (-20,-20,26), (-5,-9,16), (12,18,-17),
    (-67,-101,109), (-4,-12,17), (-5,-36,36), (11,20,-19),
    (3,3,15), (19,23,-26), (0,4,15), (1,4,15),
    (-7049,-11240,12096), (-127,-198,213), (-3,-12,17), (2,4,15),
    (-4,-14,18), (-169,-230,256), (-2,-12,17), (-1,-12,17)
  ] _ lo hi
  decide +kernel

private theorem b1280 (n : Nat) (lo : 1280 ≤ n) (hi : n < 1312) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1280 32 n [
    (1,17,-12), (-15,-15,21), (-4,-36,36), (-7,-17,20),
    (2,17,-12), (-3,-14,18), (-13,-44,44), (-3,-9,16),
    (-98,-127,143), (-2,-14,18), (-1,-14,18), (-2,-9,16),
    (-1,-9,16), (1,16,-9), (-14,-32,33), (0,5,15),
    (-1,-36,36), (1,36,-36), (8,18,-15), (-16,-18,23),
    (0,9,14), (-1,-25,26), (1,26,-25), (13,22,-22),
    (3,18,-14), (2,9,14), (2,26,-25), (-19,-19,25),
    (8,9,13), (3,5,15), (3,36,-36), (-4,-20,22)
  ] _ lo hi
  decide +kernel

private theorem b1312 (n : Nat) (lo : 1312 ≤ n) (hi : n < 1344) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1312 32 n [
    (-314,-616,641), (-17,-53,53), (3,9,14), (3,26,-25),
    (6,35,-35), (-9,-39,39), (-10,-12,18), (-6,-17,20),
    (-3,-20,22), (6,19,-16), (4,16,-9), (-1579,-2054,2326),
    (-2,-20,22), (0,11,13), (1,11,13), (12,16,-14),
    (83,217,-222), (28,55,-58), (2,11,13), (0,6,15),
    (1,6,15), (83,438,-440), (5,17,-12), (12,19,-18),
    (2,6,15), (-109,-244,250), (39,78,-82), (3,11,13),
    (-10,-28,29), (7,25,-24), (-4,-8,16), (-12,-43,43)
  ] _ lo hi
  decide +kernel

private theorem b1344 (n : Nat) (lo : 1344 ≤ n) (hi : n < 1376) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1344 32 n [
    (-5,-17,20), (3,6,15), (10,31,-31), (5,16,-9),
    (-12,-20,23), (-12,-15,20), (5,5,15), (-3,-8,16),
    (11,16,-13), (-7,-38,38), (-87,-268,270), (-2,-8,16),
    (-1,-8,16), (1,16,-8), (-64,-169,171), (7,8,14),
    (-4,-17,20), (2,16,-8), (86,462,-464), (-7,-21,23),
    (-3,-37,37), (7,35,-35), (-10,-14,19), (-629,-2078,2096),
    (-2,-37,37), (-1,-37,37), (1,37,-37), (-12,-24,26),
    (-19,-59,59), (-2,-17,20), (-1,-17,20), (1,20,-17)
  ] _ lo hi
  decide +kernel

private theorem b1376 (n : Nat) (lo : 1376 ≤ n) (hi : n < 1408) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1376 32 n [
    (14,19,-19), (-9,-9,17), (-27,-33,38), (2,20,-17),
    (0,7,15), (1,7,15), (45,121,-124), (3,37,-37),
    (25,44,-47), (2,7,15), (-4,-11,17), (6,36,-36),
    (3,20,-17), (-6,-38,38), (9,24,-23), (-4,-7,16),
    (6,26,-25), (45,98,-102), (3,7,15), (-3,-11,17),
    (-9,-40,40), (10,11,11), (10,23,-22), (-2,-11,17),
    (-1,-11,17), (1,10,14), (-54,-229,229), (69,113,-122),
    (-2,-7,16), (-1,-7,16), (1,16,-7), (-42,-57,63)
  ] _ lo hi
  decide +kernel

private theorem b1408 (n : Nat) (lo : 1408 ≤ n) (hi : n < 1440) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1408 32 n [
    (8,10,13), (-7,-10,17), (2,16,-7), (-5,-6,16),
    (65995,-71664,43196), (783,2688,-2711), (3,10,14), (8,16,-10),
    (6,11,13), (27,51,-54), (-107,-257,262), (3,16,-7),
    (9,17,-13), (-9,-28,29), (6,6,15), (8,8,14),
    (-5,-21,23), (-5,-15,19), (-9,-16,20), (-4,-6,16),
    (-25,-27,33), (-5,-13,18), (-4,-38,38), (11,22,-21),
    (7,16,-9), (18,25,-27), (8,19,-16), (4,16,-7),
    (-3,-6,16), (851,1231,-1355), (-38,-97,98), (-3,-38,38)
  ] _ lo hi
  decide +kernel

private theorem b1440 (n : Nat) (lo : 1440 ≤ n) (hi : n < 1472) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1440 32 n [
    (-2,-6,16), (-1,-6,16), (1,16,-6), (-2,-38,38),
    (0,8,15), (1,8,15), (2,16,-6), (6,16,-8),
    (-91,-352,353), (2,8,15), (-3,-15,19), (-146,-1014,1014),
    (-4,-5,16), (-2,-21,23), (-1,-21,23), (-1,-15,19),
    (1,19,-15), (19,21,-24), (-2,-13,18), (-1,-13,18),
    (1,18,-13), (-3,-5,16), (-16,-29,31), (-8,-12,18),
    (2,18,-13), (-2,-5,16), (-1,-5,16), (1,16,-5),
    (-4,-4,16), (0,12,13), (1,12,13), (2,16,-5)
  ] _ lo hi
  decide +kernel

private theorem b1472 (n : Nat) (lo : 1472 ≤ n) (hi : n < 1504) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1472 32 n [
    (11,17,-14), (3,18,-13), (2,12,13), (27,30,-36),
    (-11,-30,31), (-3,-4,16), (-517,-878,933), (-10,-42,42),
    (3,16,-5), (-2,-4,16), (-1,-4,16), (1,16,-4),
    (4,23,-21), (4,19,-15), (-3,-3,16), (2,16,-4),
    (-37,-65,68), (4,18,-13), (-2,-3,16), (-1,-3,16),
    (1,16,-3), (-32,-62,64), (-2,-2,16), (-1,-2,16),
    (-1,-1,16), (0,1,16), (1,1,16), (-2,-10,17),
    (-1,-10,17), (0,2,16), (1,2,16), (-3942,-7775,8098)
  ] _ lo hi
  decide +kernel

private theorem b1504 (n : Nat) (lo : 1504 ≤ n) (hi : n < 1536) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1504 32 n [
    (8,9,14), (2,17,-10), (2,2,16), (-4,-39,39),
    (-3,-27,28), (5,23,-21), (0,3,16), (1,3,16),
    (-2,-27,28), (-1,-27,28), (1,28,-27), (2,3,16),
    (-3,-39,39), (516,6776,-6778), (2,28,-27), (11,23,-22),
    (-2,-39,39), (0,11,14), (1,11,14), (-116,-507,508),
    (3,3,16), (0,9,15), (0,4,16), (1,4,16),
    (49888,-49878,-4347), (8,11,13), (2,9,15), (2,4,16),
    (-39,-56,61), (18,23,-25), (-6,-22,24), (3,11,14)
  ] _ lo hi
  decide +kernel

private theorem b1536 (n : Nat) (lo : 1536 ≤ n) (hi : n < 1568) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1536 32 n [
    (24,57,-59), (-9,-29,30), (48,93,-98), (3,9,15),
    (3,4,16), (-8,-41,41), (11,-9,15), (4,28,-27),
    (14,23,-23), (-6,-40,40), (6,19,-15), (21,41,-43),
    (-6,-12,18), (-162,-206,234), (6,18,-13), (0,5,16),
    (1,5,16), (28,54,-57), (-7,-8,17), (4,9,15),
    (2,5,16), (-111,-234,241), (1481,1606,-1949), (-5,-22,24),
    (6,12,13), (-53,-53,66), (-14,-34,35), (-52,-217,217),
    (9,17,-12), (3,5,16), (59,261,-263), (-4,-9,17)
  ] _ lo hi
  decide +kernel

private theorem b1568 (n : Nat) (lo : 1568 ≤ n) (hi : n < 1600) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1568 32 n [
    (5,28,-27), (-10,-20,23), (-5,-40,40), (31,65,-68),
    (-254,-365,401), (-5,-12,18), (-16,-25,28), (-4,-22,24),
    (-3,-9,17), (26,67,-69), (8,20,-17), (-11,-12,19),
    (-2,-9,17), (-1,-9,17), (1,17,-9), (-37,-76,78),
    (-3,-22,24), (9,9,14), (2,17,-9), (0,6,16),
    (1,6,16), (-1,-22,24), (1,24,-22), (6,17,-10),
    (2,6,16), (357768,-360305,99353), (2,24,-22), (-3,-40,40),
    (-6,-14,19), (-32,-77,78), (-3,-12,18), (-2,-40,40)
  ] _ lo hi
  decide +kernel

private theorem b1600 (n : Nat) (lo : 1600 ≤ n) (hi : n < 1632) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1600 32 n [
    (-1,-40,40), (1,40,-40), (-2,-12,18), (-1,-12,18),
    (1,18,-12), (2,40,-40), (5,5,16), (-12,-32,33),
    (2,18,-12), (7,12,13), (9,11,13), (-4,-28,29),
    (6,11,14), (177,478,-487), (3,40,-40), (-5,-8,17),
    (-4,-16,20), (3,18,-12), (356,421,-494), (4,24,-22),
    (-3,-28,29), (-5,-14,19), (-19,-20,26), (648,1468,-1510),
    (-2,-28,29), (0,10,15), (1,10,15), (-38,-79,81),
    (14,18,-17), (-2,-16,20), (-1,-16,20), (1,20,-16)
  ] _ lo hi
  decide +kernel

private theorem b1632 (n : Nat) (lo : 1632 ≤ n) (hi : n < 1664) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1632 32 n [
    (-34,-119,119), (4,18,-12), (-26,-32,37), (2,20,-16),
    (0,7,16), (1,7,16), (0,13,13), (1,13,13),
    (-3,-8,17), (2,7,16), (5,6,16), (2,13,13),
    (-2,-8,17), (-1,-8,17), (1,17,-8), (-24,-29,34),
    (8,8,15), (-13,-17,22), (-2,-14,19), (-1,-14,19),
    (1,19,-14), (7,28,-27), (9,37,-37), (4,10,15),
    (2,19,-14), (-9,-30,31), (5,18,-12), (3,17,-8),
    (4,20,-16), (7,11,14), (11,11,12), (8,18,-13)
  ] _ lo hi
  decide +kernel

private theorem b1664 (n : Nat) (lo : 1664 ≤ n) (hi : n < 1696) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1664 32 n [
    (-5,-7,17), (0,12,14), (1,12,14), (-4,-41,41),
    (4,13,13), (-6,-11,18), (2,12,14), (-20,-45,46),
    (-4,-19,22), (-7,-42,42), (12,32,-32), (4,17,-8),
    (-3,-41,41), (86,96,-116), (6,6,16), (3,12,14),
    (-2,-41,41), (-1,-41,41), (1,41,-41), (-12,-26,28),
    (-8,-10,18), (-2,-19,22), (-1,-19,22), (1,22,-19),
    (13,18,-16), (-3,-7,17), (9,27,-26), (2,22,-19),
    (-85,-259,261), (-2,-7,17), (-1,-7,17), (1,17,-7)
  ] _ lo hi
  decide +kernel

private theorem b1696 (n : Nat) (lo : 1696 ≤ n) (hi : n < 1728) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1696 32 n [
    (-18,-59,59), (-874,-1326,1441), (-2110,-2352,2818), (2,17,-7),
    (0,8,16), (1,8,16), (-14,-35,36), (-12,-47,47),
    (8,17,-10), (2,8,16), (5,19,-14), (11,25,-24),
    (3,17,-7), (-6,-42,42), (-4,-11,18), (-5,-29,30),
    (26,66,-68), (-25,-57,58), (3,8,16), (-8,-15,20),
    (-4,-6,17), (8,28,-27), (-23,-52,53), (-3,-11,18),
    (5,12,14), (6,20,-16), (21,21,-25), (-2,-11,18),
    (-1,-11,18), (1,18,-11), (-59,-115,119), (-4,-29,30)
  ] _ lo hi
  decide +kernel

private theorem b1728 (n : Nat) (lo : 1728 ≤ n) (hi : n < 1760) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1728 32 n [
    (-11,-32,33), (-2,-6,17), (-1,-6,17), (1,17,-6),
    (-9,-44,44), (-7,-10,18), (-5,-42,42), (2,17,-6),
    (-3,-29,30), (-8,-24,26), (3,18,-11), (9,23,-21),
    (-2,-29,30), (-1,-29,30), (1,30,-29), (7,18,-12),
    (3,17,-6), (-10,-21,24), (0,11,15), (1,11,15),
    (18,18,-20), (5,17,-7), (-3,-5,17), (2,11,15),
    (-34,-84,85), (-17,-57,57), (-2,-5,17), (-1,-5,17),
    (1,17,-5), (-4,-4,17), (-7,-43,43), (-3,-42,42)
  ] _ lo hi
  decide +kernel

private theorem b1760 (n : Nat) (lo : 1760 ≤ n) (hi : n < 1792) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1760 32 n [
    (2,17,-5), (-20,-24,29), (31,44,-49), (-2,-42,42),
    (-1,-42,42), (1,42,-42), (-3,-4,17), (31,92,-94),
    (-24,-24,31), (2,42,-42), (-2,-4,17), (-1,-4,17),
    (1,17,-4), (-17,-32,34), (-54,-162,163), (-3,-3,17),
    (2,17,-4), (6,22,-19), (3,42,-42), (-2,-3,17),
    (-1,-3,17), (0,9,16), (1,9,16), (-2,-2,17),
    (-1,-2,17), (-1,-1,17), (0,1,17), (1,1,17),
    (65,173,-177), (410,529,-602), (0,2,17), (1,2,17)
  ] _ lo hi
  decide +kernel

private theorem b1792 (n : Nat) (lo : 1792 ≤ n) (hi : n < 1824) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1792 32 n [
    (45,61,-69), (8,24,-22), (-5,-10,18), (2,2,17),
    (5,30,-29), (-284,-435,471), (9,28,-27), (0,3,17),
    (1,3,17), (-4,-17,21), (11,36,-36), (23,34,-37),
    (2,3,17), (7,12,14), (-4,-13,19), (8,18,-12),
    (-802,-1046,1183), (-27,-38,42), (-3,-17,21), (4,9,16),
    (-44,-84,87), (3,3,17), (-2,-17,21), (0,4,17),
    (1,4,17), (-59,-70,81), (63,142,-147), (-2,-13,19),
    (-1,-13,19), (1,19,-13), (-6,-24,26), (-2,-10,18)
  ] _ lo hi
  decide +kernel

private theorem b1824 (n : Nat) (lo : 1824 ≤ n) (hi : n < 1856) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1824 32 n [
    (-1,-10,18), (1,18,-10), (7,22,-19), (46,177,-179),
    (-10,-32,33), (2,18,-10), (-11,-19,23), (-5,-30,31),
    (6,30,-29), (-47,-188,188), (0,13,14), (1,13,14),
    (5,9,16), (6,11,15), (3,18,-10), (2,13,14),
    (0,5,17), (1,5,17), (8,13,13), (13,32,-32),
    (-3,-43,43), (2,5,17), (-14,-36,37), (-4,-30,31),
    (-2,-43,43), (-1,-43,43), (1,43,-43), (12,25,-24),
    (12,21,-19), (-2,-20,23), (-1,-20,23), (-1,-15,20)
  ] _ lo hi
  decide +kernel

private theorem b1856 (n : Nat) (lo : 1856 ≤ n) (hi : n < 1888) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1856 32 n [
    (1,20,-15), (16,19,-19), (-12,-12,20), (2,23,-20),
    (-2,-30,31), (-1,-30,31), (1,31,-30), (-4,-24,26),
    (4,13,14), (15,25,-25), (2,31,-30), (-9,-16,21),
    (3,23,-20), (3,20,-15), (4,5,17), (-13,-35,36),
    (-3,-24,26), (-7,-12,19), (9,24,-22), (3,31,-30),
    (0,6,17), (-1,-24,26), (1,26,-24), (4,43,-43),
    (11,20,-17), (0,10,16), (1,10,16), (-14,-29,31),
    (4,23,-20), (4,20,-15), (2,10,16), (656,856,-970)
  ] _ lo hi
  decide +kernel

private theorem b1888 (n : Nat) (lo : 1888 ≤ n) (hi : n < 1920) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1888 32 n [
    (9,18,-12), (5,13,14), (0,12,15), (1,12,15),
    (-18,-34,36), (-82,-212,215), (-7,-31,32), (2,12,15),
    (-16,-56,56), (-29,-34,40), (10,28,-27), (-27,-90,90),
    (-3,-9,18), (-15,-54,54), (446,5446,-5448), (-51,-77,83),
    (-2,-9,18), (-1,-9,18), (1,18,-9), (4,26,-24),
    (13,33,-33), (-6,-12,19), (2,18,-9), (4,10,16),
    (-9,-46,46), (13,18,-15), (-6,-8,18), (6,18,-10),
    (5,31,-30), (-24,-79,79), (22,23,-27), (3,18,-9)
  ] _ lo hi
  decide +kernel

private theorem b1920 (n : Nat) (lo : 1920 ≤ n) (hi : n < 1952) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1920 32 n [
    (4,12,15), (7,9,16), (-4,-44,44), (9,13,13),
    (-10,-47,47), (0,7,17), (1,7,17), (-7,-7,18),
    (8,18,-11), (-10,-22,25), (2,7,17), (-3,-44,44),
    (5,26,-24), (-20,-22,28), (-5,-12,19), (-2,-44,44),
    (-1,-44,44), (1,44,-44), (28,75,-77), (3,7,17),
    (6,43,-43), (2,44,-44), (21,36,-38), (23,33,-36),
    (-42,-113,114), (5,12,15), (6,20,-15), (-29,-69,70),
    (-83,-307,308), (-17,-41,42), (-4,-12,19), (12,26,-25)
  ] _ lo hi
  decide +kernel

private theorem b1952 (n : Nat) (lo : 1952 ≤ n) (hi : n < 1984) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1952 32 n [
    (6,31,-30), (30,48,-52), (108,117,-143), (-4,-8,18),
    (-13,-24,27), (1350,1741,-1979), (-30,-72,73), (-3,-12,19),
    (5,18,-9), (11,19,-15), (63,73,-87), (-2,-12,19),
    (-1,-12,19), (1,19,-12), (4,44,-44), (6,6,17),
    (-2,-8,18), (-1,-8,18), (1,18,-8), (-4,-31,32),
    (6,10,16), (-8,-32,33), (2,18,-8), (-6,-21,24),
    (-8,-46,46), (-26,-49,51), (3,19,-12), (-11,-12,20),
    (-3,-31,32), (6,12,15), (-134,-630,631), (3,18,-8)
  ] _ lo hi
  decide +kernel

private theorem b1984 (n : Nat) (lo : 1984 ≤ n) (hi : n < 2016) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 1984 32 n [
    (-2,-31,32), (-1,-31,32), (1,32,-31), (-19,-64,64),
    (-5,-7,18), (0,8,17), (1,8,17), (5,44,-44),
    (-254,-949,954), (-62,-282,282), (2,8,17), (-5,-45,45),
    (-4,-18,22), (-94,-195,201), (-52,-218,218), (3,32,-31),
    (-5,-21,24), (7,31,-30), (0,11,16), (1,11,16),
    (-4,-7,18), (-3,-18,22), (-39,-145,145), (2,11,16),
    (-60,-72,83), (-2,-18,22), (-1,-18,22), (1,22,-18),
    (601,8516,-8518), (-3,-7,18), (-10,-17,22), (2,22,-18)
  ] _ lo hi
  decide +kernel

private theorem b2016 (n : Nat) (lo : 2016 ≤ n) (hi : n < 2048) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2016 32 n [
    (3,11,16), (-2,-7,18), (-1,-7,18), (1,18,-7),
    (-3,-45,45), (-5,-14,20), (-7,-32,33), (2,18,-7),
    (-2,-45,45), (-1,-45,45), (1,45,-45), (6,44,-44),
    (8,18,-10), (-2,-21,24), (0,14,14), (1,14,14),
    (3,18,-7), (-12,-18,23), (-208,-387,405), (2,14,14),
    (10,19,-14), (-4,-14,20), (8,13,14), (3,45,-45),
    (-4,-6,18), (-5,-16,21), (908646,-1338895,1181651), (-20,-47,48),
    (3,14,14), (-8,-10,19), (-3,-14,20), (-129,-136,166)
  ] _ lo hi
  decide +kernel

private theorem b2048 (n : Nat) (lo : 2048 ≤ n) (hi : n < 2080) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2048 32 n [
    (4,18,-7), (-823,513,749), (-809,523,727), (-559,-205,567),
    (-179,-136,201), (-706,-482,773), (-927,-426,955), (-670,472,579),
    (-480,331,419), (-114,66,105), (-272,173,245), (-876,565,788),
    (-825,-599,918), (-516,226,500), (-352,103,348), (5343,-5587,2792),
    (-926,577,843), (-708,181,703), (-878,166,875), (23001,-23003,1166),
    (-352,-72,352), (-243,-56,243), (-771,-697,926), (-954,388,931),
    (-24,16,24), (-92,57,83), (-710,-362,739), (-636,438,556),
    (-701,-359,730), (-159,94,146), (-5,-2,18), (-852,-249,858)
  ] _ lo hi
  decide +kernel

private theorem b2080 (n : Nat) (lo : 2080 ≤ n) (hi : n < 2112) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2080 32 n [
    (-971,737,800), (-769,-153,770), (-370,-94,371), (-32,-5,33),
    (-838,-162,839), (-923,-361,940), (-650,-499,735), (-99,-29,99),
    (-423,-302,468), (-647,494,530), (-971,-284,978), (-714,229,705),
    (-734,427,681), (-137,-48,138), (-942,174,939), (-615,-151,617),
    (-929,709,762), (-54,-14,54), (-113,68,103), (-932,-138,932),
    (-910,504,854), (-373,164,361), (-759,-219,764), (-3,-2,18),
    (-262,74,259), (-813,-319,828), (-273,-169,292), (-610,206,601),
    (-602,-130,603), (-1000,18,999), (-362,-260,401), (-725,-234,732)
  ] _ lo hi
  decide +kernel

private theorem b2112 (n : Nat) (lo : 2112 ≤ n) (hi : n < 2144) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2112 32 n [
    (-849,-461,891), (-152,-112,169), (-788,-575,878), (-966,397,942),
    (-491,-90,491), (-524,-94,524), (-310,163,293), (-870,568,779),
    (-690,-163,692), (-828,-184,830), (-64,46,54), (-624,291,601),
    (-870,-597,954), (-103,33,101), (-767,511,681), (-32,3,33),
    (-449,106,446), (-916,347,898), (-853,295,840), (-925,-173,926),
    (-4,12,16), (6228,-6241,1118), (-278,145,263), (-575,-159,578),
    (-823,-499,879), (-676,396,626), (-2,4,18), (-110,59,103),
    (-548,385,474), (-162,-74,166), (-119,-94,135), (-32,4,33)
  ] _ lo hi
  decide +kernel

private theorem b2144 (n : Nat) (lo : 2144 ≤ n) (hi : n < 2176) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2144 32 n [
    (-290,-252,342), (-776,459,717), (-289,-63,289), (-739,-149,740),
    (-82,43,77), (-180,-147,207), (-833,354,810), (-623,151,619),
    (-54,41,44), (-160,43,158), (-830,593,712), (-863,436,823),
    (-924,374,902), (-269,-184,294), (-325,68,323), (-491,338,429),
    (-901,-170,902), (-904,395,877), (-699,-494,772), (-937,359,918),
    (-413,190,398), (-745,-382,776), (-94,-90,115), (-374,216,347),
    (-201,133,178), (-493,142,488), (-762,-356,786), (-811,-639,925),
    (-684,261,670), (-82,-33,83), (-982,142,980), (-691,325,665)
  ] _ lo hi
  decide +kernel

private theorem b2176 (n : Nat) (lo : 2176 ≤ n) (hi : n < 2208) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2176 32 n [
    (-949,-291,957), (-91,46,86), (-162,-62,164), (-616,-132,617),
    (-763,-460,814), (-588,-485,681), (-409,-194,422), (-815,-502,873),
    (-813,-400,843), (-461,-148,465), (-286,106,280), (-334,87,331),
    (-398,123,393), (-425,-298,468), (-486,-283,515), (-334,-178,349),
    (-761,-269,771), (-792,123,790), (-671,-160,673), (-443,-84,443),
    (-554,-123,555), (-928,-369,946), (-222,53,220), (-882,-525,939),
    (-794,-197,797), (-341,-89,342), (-52,-22,53), (-505,-477,618),
    (-783,513,700), (-811,607,675), (-740,-579,842), (-76,41,71)
  ] _ lo hi
  decide +kernel

private theorem b2208 (n : Nat) (lo : 2208 ≤ n) (hi : n < 2240) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2208 32 n [
    (-212,130,193), (-607,372,555), (-868,-340,884), (-228,91,222),
    (-148,41,146), (-329,-164,341), (-777,252,767), (-713,-350,739),
    (-51,-11,51), (-548,-154,551), (-307,94,303), (-902,453,861),
    (-646,431,573), (-75,-44,79), (-34,21,32), (-117,-93,133),
    (-235,55,233), (-618,482,497), (-589,160,584), (-917,-172,918),
    (-792,468,732), (-45,8,45), (-836,568,736), (-809,-686,947),
    (-554,122,551), (-427,162,418), (-747,149,744), (-442,-199,454),
    (-909,-171,910), (-81,-24,81), (-75,28,73), (-862,-131,862)
  ] _ lo hi
  decide +kernel

private theorem b2240 (n : Nat) (lo : 2240 ≤ n) (hi : n < 2272) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2240 32 n [
    (-326,-99,328), (-543,-139,545), (-269,135,256), (-68,48,58),
    (-42,25,39), (-791,-338,810), (-601,-103,601), (-690,371,651),
    (-917,-612,999), (-326,172,308), (-851,669,680), (-299,-103,302),
    (-400,-99,401), (-338,243,288), (-407,174,395), (-707,-361,736),
    (-494,113,491), (-573,-329,606), (-6,8,18), (-142,40,140),
    (-758,-241,765), (-665,-469,734), (-869,491,812), (-157,-137,185),
    (-712,287,695), (-457,251,429), (-754,-151,755), (-232,-127,243),
    (-582,228,569), (-907,-461,944), (-918,-542,976), (-530,401,437)
  ] _ lo hi
  decide +kernel

private theorem b2272 (n : Nat) (lo : 2272 ≤ n) (hi : n < 2304) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2272 32 n [
    (-296,-64,296), (-21,13,23), (-867,479,814), (-575,-100,575),
    (-58,25,56), (-402,-337,468), (-172,-82,177), (-775,220,768),
    (-742,-688,901), (-403,-114,405), (-354,182,336), (-107,80,88),
    (-656,207,648), (-878,190,874), (-621,371,572), (-463,86,461),
    (-298,208,258), (-585,-350,623), (-638,-266,652), (-949,252,942),
    (1,11,17), (-382,-96,383), (-905,439,868), (-600,162,595),
    (-966,-315,976), (-679,-339,705), (-387,197,368), (-908,432,873),
    (-82,-71,96), (-469,324,409), (-404,-364,484), (-357,104,353)
  ] _ lo hi
  decide +kernel

private theorem b2304 (n : Nat) (lo : 2304 ≤ n) (hi : n < 2336) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2304 32 n [
    (-288,99,283), (-945,-521,994), (-141,-38,141), (-821,-539,891),
    (-25,-12,28), (-572,99,570), (-909,533,842), (-820,-465,866),
    (-231,111,221), (-677,-638,828), (-178,-45,178), (-846,-313,859),
    (-944,-221,947), (-56,-14,56), (-742,235,733), (-446,228,424),
    (-760,450,702), (-353,-115,356), (-231,-54,231), (-601,233,588),
    (-957,400,932), (-483,225,465), (-220,-119,230), (-789,426,744),
    (-922,-137,922), (-880,-452,917), (-492,-316,531), (-834,202,829),
    (-909,-364,927), (-63,-62,78), (-597,-271,614), (-601,261,583)
  ] _ lo hi
  decide +kernel

private theorem b2336 (n : Nat) (lo : 2336 ≤ n) (hi : n < 2368) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2336 32 n [
    (-89,-35,90), (-779,-351,801), (-723,533,608), (-430,103,427),
    (-875,-636,974), (-272,146,256), (-264,-86,266), (-352,278,279),
    (-652,-198,657), (-841,627,702), (-773,-369,799), (1000073,-1000002,-60002),
    (-62,-17,62), (-905,-492,950), (-311,-187,331), (-821,126,819),
    (-654,156,650), (-153,-147,188), (-881,-287,890), (-896,515,834),
    (-248,57,246), (-423,81,421), (-973,-142,973), (-727,313,706),
    (-360,115,355), (-714,386,673), (-144,-96,156), (-485,-142,488),
    (-567,416,478), (-883,310,869), (-659,-483,735), (-576,-554,711)
  ] _ lo hi
  decide +kernel

private theorem b2368 (n : Nat) (lo : 2368 ≤ n) (hi : n < 2400) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2368 32 n [
    (-192,-161,223), (-983,-260,988), (-212,-156,236), (-614,198,606),
    (-679,111,677), (-147,-78,153), (-308,239,248), (-660,-398,704),
    (-229,124,215), (-201,-49,201), (-130,38,128), (-947,-536,1000),
    (-494,-286,523), (-311,222,266), (-899,-599,979), (-527,135,523),
    (-999,388,978), (-636,-170,639), (-813,-516,876), (-869,-190,871),
    (-45,23,43), (-595,-423,658), (-951,139,949), (-109,74,95),
    (-858,-614,951), (-221,118,208), (-868,314,853), (-751,557,629),
    (-384,-160,392), (-51,-9,51), (-765,-467,818), (-926,713,754)
  ] _ lo hi
  decide +kernel

private theorem b2400 (n : Nat) (lo : 2400 ≤ n) (hi : n < 2432) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2400 32 n [
    (-956,544,892), (-400,311,322), (-214,155,181), (-7,10,18),
    (-757,555,639), (-388,265,340), (-733,461,665), (-23,1,26),
    (-22,13,24), (-732,147,729), (-865,207,860), (-354,72,352),
    (-269,-176,291), (-652,338,619), (-924,233,918), (-942,481,897),
    (-45,26,42), (-584,384,521), (-872,-132,872), (-838,-408,868),
    (-968,-271,974), (-116,54,111), (-35,-29,41), (-828,263,818),
    (-851,-725,998), (-729,550,603), (-311,-199,335), (-374,169,361),
    (-184,-149,211), (-511,175,503), (-870,165,867), (-861,-224,865)
  ] _ lo hi
  decide +kernel

private theorem b2432 (n : Nat) (lo : 2432 ≤ n) (hi : n < 2464) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2432 32 n [
    (-164,-69,167), (-437,-105,438), (-737,-118,737), (-728,222,720),
    (-780,-519,849), (-209,-64,210), (-107,58,100), (-787,568,671),
    (-465,147,459), (-245,166,215), (-44,11,44), (-17,-11,23),
    (-818,-378,843), (-363,92,360), (-516,-93,516), (-129,-101,146),
    (-666,138,663), (-791,-625,903), (-555,185,547), (-181,94,171),
    (-90,-69,101), (-45,-27,48), (-855,613,732), (-339,183,319),
    (-704,373,666), (-302,93,298), (-176,-92,183), (-398,-333,463),
    (-615,382,560), (-856,-641,961), (-40,-14,41), (-32,23,29)
  ] _ lo hi
  decide +kernel

private theorem b2464 (n : Nat) (lo : 2464 ≤ n) (hi : n < 2496) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2464 32 n [
    (-478,378,379), (-349,-340,433), (-669,414,610), (-169,-129,190),
    (-317,-67,317), (-548,-287,572), (-1000,19,999), (-721,-348,746),
    (-955,201,951), (-578,158,573), (-410,-398,508), (-416,-256,445),
    (1,2,19), (-504,341,444), (-273,-137,283), (-722,392,680),
    (-279,-231,323), (-824,625,679), (-629,-251,641), (-782,495,708),
    (-912,-136,912), (-895,255,887), (-536,246,517), (-866,-689,991),
    (-87,55,78), (-597,-163,600), (-207,-149,229), (-981,681,855),
    (-129,69,121), (-772,315,753), (-342,181,323), (-950,175,947)
  ] _ lo hi
  decide +kernel

private theorem b2496 (n : Nat) (lo : 2496 ≤ n) (hi : n < 2528) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2496 32 n [
    (-915,-484,957), (-23,6,26), (-32,10,33), (-646,-156,648),
    (-819,628,669), (-284,112,277), (-59,46,47), (-17,8,22),
    (-637,387,584), (-998,400,975), (-406,-249,434), (-35,-4,36),
    (-48,8,48), (-157,-41,157), (-920,559,844), (-546,96,544),
    (-61,36,56), (-7,13,17), (-336,-203,358), (-500,287,465),
    (-653,-173,656), (-864,466,815), (5148,-5157,860), (-807,549,710),
    (-767,-563,856), (-268,60,266), (-677,513,558), (4038,-4087,1334),
    (-504,-157,508), (-782,597,641), (-915,645,791), (-609,-150,611)
  ] _ lo hi
  decide +kernel

private theorem b2528 (n : Nat) (lo : 2528 ≤ n) (hi : n < 2560) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2528 32 n [
    (-142,-105,158), (-507,115,504), (-668,400,615), (-508,156,502),
    (-909,466,865), (-172,-56,173), (-882,-133,882), (-650,-378,689),
    (-769,-363,794), (-384,76,382), (-423,213,403), (-793,-307,807),
    (-1000,261,993), (-440,-259,467), (1046,-1046,-149), (-757,-386,788),
    (-943,287,933), (-748,-383,779), (-598,102,596), (-639,346,602),
    (-347,-90,348), (-855,-237,860), (-710,-646,855), (-969,330,955),
    (-544,-334,582), (-285,-277,353), (-480,-152,484), (-481,127,477),
    (-255,-84,257), (-752,-697,913), (-283,-62,283), (4033,-4035,365)
  ] _ lo hi
  decide +kernel

private theorem b2560 (n : Nat) (lo : 2560 ≤ n) (hi : n < 2592) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2560 32 n [
    (-715,-198,719), (-688,490,591), (-794,-124,794), (-372,-195,388),
    (-378,-307,435), (-248,-153,265), (-550,236,534), (125731,-128784,52929),
    (-737,169,733), (-902,-135,902), (-701,284,684), (-856,415,821),
    (-302,-82,303), (-107,-40,108), (-826,-663,948), (-868,364,845),
    (-788,-196,791), (-283,-259,341), (-823,-127,823), (-208,-131,223),
    (-360,-73,360), (-589,422,504), (-28,21,26), (-488,253,463),
    (-857,-436,892), (-892,-134,892), (-80,52,71), (-51,-4,51),
    (-462,-166,468), (-318,159,303), (-763,425,715), (-546,411,452)
  ] _ lo hi
  decide +kernel

private theorem b2592 (n : Nat) (lo : 2592 ≤ n) (hi : n < 2624) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2592 32 n [
    (-154,92,141), (-84,36,81), (-290,-133,298), (-376,-308,434),
    (-250,182,211), (-707,-297,723), (-514,-134,516), (-575,307,543),
    (-538,274,512), (-148,51,145), (-51,1,51), (-362,105,358),
    (-588,-427,654), (-816,-545,889), (-724,167,720), (-24,1,27),
    (-597,-236,608), (-735,542,618), (-863,-545,929), (-888,591,789),
    (-836,-429,871), (-230,118,218), (-110,-57,114), (-300,-173,317),
    (-786,-674,924), (-74,51,64), (-672,-202,677), (-920,652,793),
    (-185,-86,190), (-293,-234,335), (-134,-89,145), (-562,392,488)
  ] _ lo hi
  decide +kernel

private theorem b2624 (n : Nat) (lo : 2624 ≤ n) (hi : n < 2656) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2624 32 n [
    (-83,-47,87), (-281,-211,315), (-801,-429,839), (-564,290,536),
    (-436,243,408), (-86,-82,105), (-859,-410,888), (-700,-114,700),
    (-14,7,21), (4991,-4514,-3189), (-502,345,439), (-703,194,697),
    (-649,427,579), (-160,61,156), (-373,223,343), (-841,658,675),
    (-841,300,827), (-914,291,903), (1671,-1633,-684), (-201,-177,238),
    (-553,378,485), (-966,373,946), (-704,-302,721), (-29,-6,31),
    (-647,-217,654), (-932,652,809), (-695,142,692), (-906,-628,996),
    (-150,-79,156), (13,13,14), (-317,67,315), (-476,364,389)
  ] _ lo hi
  decide +kernel

private theorem b2656 (n : Nat) (lo : 2656 ≤ n) (hi : n < 2688) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2656 32 n [
    (-180,-169,219), (-33,-19,36), (-84,-39,86), (-323,-242,362),
    (-960,-203,962), (-35,7,36), (-185,146,146), (-197,-132,214),
    (-807,-411,840), (-856,-362,876), (-674,371,633), (-759,-491,821),
    (-437,-160,443), (-426,298,369), (-518,260,494), (-584,-211,592),
    (-106,51,101), (-688,-412,733), (-916,259,908), (-464,223,445),
    (-591,-426,656), (-208,51,206), (-157,53,154), (-662,-200,667),
    (-189,48,187), (-974,642,869), (-593,366,541), (18969,-18987,2638),
    (-620,-283,638), (-683,254,670), (-834,374,807), (-89,69,71)
  ] _ lo hi
  decide +kernel

private theorem b2688 (n : Nat) (lo : 2688 ≤ n) (hi : n < 2720) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2688 32 n [
    (-29,-4,31), (-512,92,510), (-498,172,490), (-561,-124,562),
    (-656,346,621), (-39,-19,41), (-662,-450,724), (-919,-552,980),
    (-825,496,759), (-718,-549,811), (-232,-181,263), (-667,-201,672),
    (-194,-106,203), (-811,520,731), (-794,-649,917), (-52,-2,52),
    (-602,129,599), (-563,98,561), (-584,-101,584), (-29,2,31),
    (-152,59,148), (-713,562,568), (-791,-741,965), (-868,496,809),
    (-294,176,270), (1863,-1865,218), (-490,275,458), (-689,-292,705),
    (-756,-120,756), (-755,336,731), (-508,-92,508), (-227,134,209)
  ] _ lo hi
  decide +kernel

private theorem b2720 (n : Nat) (lo : 2720 ≤ n) (hi : n < 2752) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2720 32 n [
    (-736,-530,817), (-533,-219,544), (-441,-419,541), (-244,-114,251),
    (-367,152,357), (-900,-610,984), (-646,-544,754), (2906,-2911,466),
    (-422,248,390), (-730,-637,864), (-664,328,635), (-279,160,259),
    (-84,-24,84), (-414,-314,466), (-542,410,447), (-695,257,682),
    (-754,-385,785), (-744,441,687), (-172,64,168), (-806,-251,813),
    (-635,-183,639), (-909,214,904), (30462,-31009,11566), (-504,-264,526),
    (-777,-546,857), (-932,631,822), (-324,200,295), (-201,101,191),
    (-163,-42,163), (-880,132,878), (-737,-424,780), (-835,326,817)
  ] _ lo hi
  decide +kernel

private theorem b2752 (n : Nat) (lo : 2752 ≤ n) (hi : n < 2784) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2752 32 n [
    (-13,6,21), (-682,-578,798), (-283,78,280), (-966,-257,971),
    (-925,591,835), (-59,-24,60), (-907,-350,923), (-900,288,889),
    (-966,-416,990), (-346,-160,356), (14594,-14794,5051), (-42,-33,48),
    (-905,468,860), (-921,247,914), (-746,-480,806), (-294,80,291),
    (18393,-18342,-3748), (-519,-327,558), (-854,-681,978), (-684,-524,773),
    (-979,511,929), (-652,-517,745), (-207,-73,209), (-896,-230,900),
    (-248,-120,256), (-119,-96,136), (-408,278,358), (-812,227,805),
    (-807,391,774), (-619,-105,619), (-157,113,133), (-982,-180,983)
  ] _ lo hi
  decide +kernel

private theorem b2784 (n : Nat) (lo : 2784 ≤ n) (hi : n < 2816) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2784 32 n [
    (-782,122,780), (-603,-198,609), (-920,646,797), (-34,24,31),
    (-919,466,876), (-762,-706,925), (-213,87,207), (-629,152,625),
    (-564,250,546), (-810,-262,818), (-763,-423,803), (-855,620,727),
    (-610,-264,625), (-25,16,26), (-22,17,23), (-627,422,554),
    (-846,-163,847), (-714,470,637), (-815,-159,816), (-40,23,38),
    (-265,130,253), (-870,131,868), (-428,299,371), (-589,101,587),
    (-898,448,858), (-636,-352,669), (-657,-511,746), (-861,270,851),
    (-37,-2,38), (-737,510,643), (-386,-311,443), (-568,218,556)
  ] _ lo hi
  decide +kernel

private theorem b2816 (n : Nat) (lo : 2816 ≤ n) (hi : n < 2848) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2816 32 n [
    (-619,244,605), (1739,-1739,-209), (-57,-23,58), (-686,-362,717),
    (-318,193,291), (-989,430,960), (-868,-209,871), (-189,106,176),
    (-160,92,148), (-549,322,508), (-751,-229,757), (-764,301,747),
    (-25,3,28), (-882,512,819), (-871,189,867), (-983,746,810),
    (-319,-136,326), (-559,331,516), (-900,134,898), (-881,-561,950),
    (-720,382,681), (-59,26,57), (-616,408,548), (-866,-310,878),
    (-838,-220,842), (-698,-524,784), (-204,-196,251), (-969,636,866),
    (-542,-193,549), (-738,-538,822), (-444,349,354), (-449,331,377)
  ] _ lo hi
  decide +kernel

private theorem b2848 (n : Nat) (lo : 2848 ≤ n) (hi : n < 2880) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2848 32 n [
    (4828,-4358,-3102), (-782,-195,785), (-830,183,826), (-765,442,711),
    (-909,599,811), (2212,-2497,1678), (-522,-334,563), (-651,239,639),
    (-629,-314,653), (-779,-696,931), (-797,-602,897), (-178,132,148),
    (-945,-451,977), (-214,52,212), (2061,-1969,-1043), (-182,83,175),
    (-717,145,714), (-920,-546,979), (-466,316,410), (-366,231,331),
    (-717,-146,718), (-993,380,973), (-1000,20,999), (-914,659,780),
    (-750,171,746), (-72,37,68), (-865,-663,978), (-79,55,68),
    (-996,437,966), (-14,10,21), (-62,44,53), (-963,-141,963)
  ] _ lo hi
  decide +kernel

private theorem b2880 (n : Nat) (lo : 2880 ≤ n) (hi : n < 2912) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2880 32 n [
    (-143,50,140), (-799,354,774), (-254,-149,269), (-828,-232,833),
    (-917,700,752), (-606,-525,715), (-547,206,536), (-34,11,35),
    (2534,-2532,-387), (-982,727,824), (-961,140,959), (-783,176,779),
    (-24,14,26), (-237,113,227), (-322,85,319), (-343,247,292),
    (-765,-674,909), (-177,-57,178), (-498,143,493), (-696,534,568),
    (-920,-262,926), (-444,269,407), (-191,-124,206), (-992,143,990),
    (-422,-198,435), (-483,-392,556), (-695,-143,696), (-828,281,816),
    (-367,183,350), (-320,-152,330), (-954,-485,993), (-134,48,131)
  ] _ lo hi
  decide +kernel

private theorem b2912 (n : Nat) (lo : 2912 ≤ n) (hi : n < 2944) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2912 32 n [
    (-829,524,751), (-797,-593,893), (-511,-497,634), (-677,490,576),
    (-464,124,460), (-54,1,54), (-126,68,118), (-432,130,427),
    (-555,-141,557), (-844,556,753), (1282658,-1289532,324293), (-3,13,18),
    (-860,130,858), (-758,367,727), (-286,-79,287), (-11,1,21),
    (-822,-328,838), (-752,-303,767), (-415,-138,419), (-436,-83,436),
    (-874,-424,905), (-137,-107,155), (-798,-532,869), (-993,495,949),
    (-714,-241,722), (-404,271,357), (-728,-117,728), (-317,-141,325),
    (-715,-654,863), (-162,-109,176), (-96,61,86), (1078,-1090,338)
  ] _ lo hi
  decide +kernel

private theorem b2944 (n : Nat) (lo : 2944 ≤ n) (hi : n < 2976) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2944 32 n [
    (-747,591,593), (-766,450,709), (-568,-564,712), (-285,-164,301),
    (-689,-564,796), (-516,373,439), (-521,134,517), (-758,-191,761),
    (-89,56,80), (-697,113,695), (-186,-152,214), (-185,145,147),
    (-283,191,249), (-159,-86,166), (-137,75,128), (-691,542,553),
    (-511,-356,562), (-524,178,516), (-429,-214,445), (-42,-13,43),
    (-550,-97,550), (-411,-366,490), (-180,-174,222), (-264,-59,264),
    (-805,438,758), (-871,-432,904), (-927,-476,966), (-269,-87,271),
    (-170,101,156), (-187,-107,197), (-876,-191,878), (-845,440,802)
  ] _ lo hi
  decide +kernel

private theorem b2976 (n : Nat) (lo : 2976 ≤ n) (hi : n < 3008) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 2976 32 n [
    (-890,211,885), (-399,-309,452), (-999,181,996), (-910,135,908),
    (-800,257,790), (-744,-265,754), (-454,-289,489), (-221,-167,248),
    (-697,-465,759), (-65,-16,65), (-723,210,716), (-726,541,606),
    (5088,-5087,-538), (-968,722,808), (-573,391,503), (-958,176,955),
    (-159,-61,161), (-67,-17,67), (-156,-72,160), (-803,446,753),
    (-799,339,777), (-369,176,354), (-591,193,583), (-23,19,23),
    (-785,-493,844), (-476,264,446), (-612,453,513), (-939,506,886),
    (-972,420,944), (-405,134,399), (-919,725,732), (-450,346,366)
  ] _ lo hi
  decide +kernel

private theorem b3008 (n : Nat) (lo : 3008 ≤ n) (hi : n < 3040) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3008 32 n [
    (-26,13,28), (-902,520,839), (-717,439,656), (-699,258,686),
    (-54,39,46), (-262,148,244), (-1000,319,988), (-269,207,218),
    (-878,-254,884), (-179,-165,216), (-78,53,68), (-80,57,68),
    (-567,156,562), (-910,592,816), (-749,-425,791), (-27,23,24),
    (-702,180,697), (-850,286,838), (-623,321,592), (-84,-59,92),
    (-47,13,47), (-699,243,688), (-611,455,510), (-819,479,759),
    (-17,8,23), (-22,13,25), (-531,389,448), (-26,2,29),
    (-756,511,667), (3301,-3349,1159), (-683,-357,713), (-798,-657,924)
  ] _ lo hi
  decide +kernel

private theorem b3040 (n : Nat) (lo : 3040 ≤ n) (hi : n < 3072) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3040 32 n [
    (-550,259,529), (-262,-129,271), (-54,29,51), (-52,-20,53),
    (-712,340,684), (-718,470,642), (-244,-160,264), (-283,216,231),
    (7168,-7237,2195), (-198,100,188), (-793,558,686), (-479,-170,485),
    (-994,-144,994), (-496,-182,503), (-630,133,627), (-467,191,455),
    (-824,619,684), (2561,-2079,-1986), (-127,-127,159), (-153,65,148),
    (-942,686,799), (-901,-334,915), (1343,-1347,253), (-339,-339,426),
    (-302,65,300), (-673,139,670), (-623,476,510), (-487,378,393),
    (-682,-112,682), (-825,589,708), (-764,-192,767), (-989,285,980)
  ] _ lo hi
  decide +kernel

private theorem b3072 (n : Nat) (lo : 3072 ≤ n) (hi : n < 3104) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3072 32 n [
    (-632,363,588), (-603,-262,618), (-773,192,768), (-672,-190,676),
    (-804,-410,837), (-754,216,747), (-795,-407,828), (-953,278,944),
    (-690,269,675), (-454,-451,569), (-584,251,567), (-82,58,70),
    (-16,-1,23), (-768,-723,939), (-649,-269,663), (-489,266,460),
    (-147,-50,148), (-914,438,878), (-332,-69,332), (-738,-444,787),
    (30436,-30374,-5591), (-262,93,257), (-770,-193,773), (-951,-375,969),
    (-955,471,914), (-69,-60,81), (-593,-102,593), (-492,-350,544),
    (-506,292,470), (-480,-284,510), (-764,439,711), (-962,202,958)
  ] _ lo hi
  decide +kernel

private theorem b3104 (n : Nat) (lo : 3104 ≤ n) (hi : n < 3136) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3104 32 n [
    (-850,129,848), (-254,-236,308), (-649,-316,672), (-834,572,731),
    (-9,1,21), (-580,100,578), (-782,-724,949), (-549,225,535),
    (-24,11,27), (-22,-12,27), (-451,285,408), (-953,664,829),
    (-738,-286,751), (-24,15,26), (-387,138,380), (-335,263,267),
    (-781,-530,854), (-761,190,756), (-56,-4,56), (-48,13,48),
    (-917,-402,941), (-284,-62,284), (-698,486,607), (-99,40,96),
    (-637,-107,637), (-531,-182,537), (-461,340,387), (-409,-298,455),
    (-244,111,235), (-317,-107,320), (-508,208,495), (-919,-602,997)
  ] _ lo hi
  decide +kernel

private theorem b3136 (n : Nat) (lo : 3136 ≤ n) (hi : n < 3168) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3136 32 n [
    (-683,-494,759), (-681,451,606), (-115,88,93), (-45,-32,50),
    (-836,634,689), (-894,563,811), (-144,-84,152), (-240,-137,253),
    (-597,-148,599), (-550,-486,654), (-594,426,508), (-194,-98,201),
    (-191,-97,198), (-749,-352,773), (-838,244,830), (-295,225,241),
    (-796,-654,921), (640241,-847474,702186), (-622,324,590), (-323,-131,329),
    (-934,485,887), (-413,266,371), (-807,493,739), (-748,343,722),
    (-458,239,434), (-144,-38,144), (-854,555,766), (-561,-142,563),
    (-687,232,677), (-770,588,631), (-804,-125,804), (-13,11,21)
  ] _ lo hi
  decide +kernel

private theorem b3168 (n : Nat) (lo : 3168 ≤ n) (hi : n < 3200) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3168 32 n [
    (-657,-283,673), (-137,72,129), (-396,222,370), (-809,357,784),
    (-74,34,71), (-112,-41,113), (-56,-47,65), (-775,310,757),
    (-640,337,606), (-496,-359,551), (-49,-24,51), (-825,-512,885),
    (-736,305,717), (-85,-33,86), (-149,-39,149), (-12,13,20),
    (-460,308,407), (-846,482,789), (-206,-174,240), (-479,-239,497),
    (-483,183,473), (-532,-173,537), (-816,-490,870), (-175,-44,175),
    (-74,-35,76), (-412,-228,433), (-673,-111,673), (-920,136,918),
    (-923,596,830), (-904,-460,941), (-92,-72,104), (-957,-223,960)
  ] _ lo hi
  decide +kernel

private theorem b3200 (n : Nat) (lo : 3200 ≤ n) (hi : n < 3232) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3200 32 n [
    (-911,711,733), (-209,155,174), (60006,-60303,14756), (-15,18,18),
    (-812,-751,985), (-918,232,912), (-592,-479,681), (-199,-71,201),
    (-337,218,302), (-642,107,640), (-743,534,635), (-970,702,826),
    (-694,215,686), (-727,318,705), (-90,-77,105), (-808,-181,810),
    (-996,-229,999), (-633,106,631), (-677,303,655), (-926,623,819),
    (-938,-343,952), (-564,402,484), (-474,110,471), (-644,-369,681),
    (-677,-443,734), (-883,-453,920), (-999,587,925), (-924,-541,981),
    (-546,183,538), (-287,-239,333), (-835,-185,837), (-359,-147,366)
  ] _ lo hi
  decide +kernel

private theorem b3232 (n : Nat) (lo : 3232 ≤ n) (hi : n < 3264) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3232 32 n [
    (-824,486,762), (-772,478,704), (-370,-352,454), (-639,494,518),
    (-475,204,461), (-264,146,247), (2473,-2548,1118), (-845,-452,885),
    (-416,-276,452), (-899,482,849), (-839,-603,931), (31423,-31441,3693),
    (-190,-76,193), (-796,224,789), (-554,419,457), (-149,90,136),
    (-896,458,853), (-953,-202,955), (-801,124,799), (-839,-430,874),
    (371725,-533504,464906), (-132,54,128), (-981,505,933), (-724,-617,849),
    (-328,206,297), (-129,-109,150), (-7,15,18), (-82,-58,90),
    (-889,-618,978), (-966,629,866), (-274,115,266), (-57,3,57)
  ] _ lo hi
  decide +kernel

private theorem b3264 (n : Nat) (lo : 3264 ≤ n) (hi : n < 3296) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3264 32 n [
    (-790,-267,799), (-594,-480,683), (-785,345,761), (-529,-264,549),
    (-362,237,323), (-607,358,561), (-668,219,659), (-661,-229,669),
    (3630,-3634,491), (-401,-357,478), (-46,33,40), (-917,649,791),
    (-624,105,622), (-210,-64,211), (-522,-216,533), (-855,235,848),
    (-675,252,662), (-989,409,964), (-219,-144,237), (-302,200,268),
    (-923,-462,959), (-755,189,750), (-213,52,211), (59271,-58935,-15229),
    (-16,8,23), (-707,-587,821), (-520,-135,522), (-160,-53,161),
    (-245,81,241), (-468,-87,468), (-86,37,83), (-575,198,566)
  ] _ lo hi
  decide +kernel

private theorem b3296 (n : Nat) (lo : 3296 ≤ n) (hi : n < 3328) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3296 32 n [
    (-4,-2,21), (-854,535,776), (-156,53,153), (-508,378,424),
    (-785,-363,809), (-901,-529,957), (-383,76,381), (-767,467,703),
    (-703,-606,828), (-727,241,717), (-291,-63,291), (-334,-189,352),
    (-37,-37,47), (-485,-393,558), (-607,-345,641), (-1000,21,999),
    (-45,-44,56), (-357,214,328), (-637,134,634), (-833,254,824),
    (-753,119,751), (-44,27,41), (-46,-22,48), (-953,-140,953),
    (-980,437,949), (-961,-304,970), (-45,-14,46), (-15,3,23),
    (-475,-140,478), (-903,-495,949), (-283,210,236), (-209,64,206)
  ] _ lo hi
  decide +kernel

private theorem b3328 (n : Nat) (lo : 3328 ≤ n) (hi : n < 3360) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3328 32 n [
    (-42,-10,43), (-740,-527,819), (-959,573,884), (-718,446,654),
    (-924,-420,951), (-591,-147,593), (-237,87,232), (-580,-321,610),
    (-828,230,821), (-739,-438,786), (-422,128,417), (-573,-223,583),
    (-756,-230,762), (-604,240,590), (-503,91,501), (-840,128,838),
    (-910,-247,915), (-450,-256,475), (-823,-699,964), (-274,-123,281),
    (-262,-152,277), (-435,310,373), (-747,-119,747), (-509,-168,514),
    (-328,226,286), (-192,-47,192), (-660,109,658), (-746,-336,767),
    (-659,-138,660), (-30,16,31), (-137,-117,160), (-96,63,85)
  ] _ lo hi
  decide +kernel

private theorem b3360 (n : Nat) (lo : 3360 ≤ n) (hi : n < 3392) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3360 32 n [
    (-796,-238,802), (-489,314,440), (-574,125,571), (-584,-239,596),
    (-502,-347,551), (-630,320,600), (-359,138,351), (-267,118,258),
    (-67,48,57), (-374,-337,448), (-475,277,440), (-719,-116,719),
    (-260,-74,261), (-24,16,26), (-902,670,755), (-243,177,205),
    (-494,-423,580), (-258,-174,281), (-58,3,58), (-323,153,310),
    (-728,432,672), (-854,163,851), (25856,-25934,5370), (-622,423,547),
    (-615,104,613), (-843,-129,843), (-894,-610,979), (-74,-29,75),
    (-372,107,368), (-252,164,225), (-746,494,664), (-910,352,891)
  ] _ lo hi
  decide +kernel

private theorem b3392 (n : Nat) (lo : 3392 ≤ n) (hi : n < 3424) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3392 32 n [
    (-338,126,331), (-387,173,374), (-540,418,437), (-879,503,819),
    (-748,-204,752), (-42,-42,53), (129644,-129602,-12942), (-240,-187,272),
    (-325,165,309), (-29,-23,35), (-399,-279,439), (-98,-27,98),
    (-183,98,172), (-129,87,113), (-796,-226,801), (-180,-89,186),
    (-219,66,216), (-442,199,427), (-419,-102,420), (-920,-274,927),
    (-34,25,31), (-752,547,638), (-604,-177,608), (-785,194,780),
    (-973,654,861), (-19,1,25), (-367,190,348), (-291,-243,338),
    (-895,-290,904), (-660,157,656), (-624,239,611), (-968,673,843)
  ] _ lo hi
  decide +kernel

private theorem b3424 (n : Nat) (lo : 3424 ≤ n) (hi : n < 3456) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3424 32 n [
    (-777,-154,778), (-906,447,867), (-576,-100,576), (-234,-161,256),
    (-299,81,296), (-837,-712,981), (-574,143,570), (-511,-235,526),
    (-449,186,437), (-162,-87,169), (-206,123,189), (-946,380,924),
    (-464,-158,469), (-624,-480,706), (-877,-686,998), (-185,84,178),
    (-790,479,725), (-776,-388,806), (-19,-13,26), (-732,-148,733),
    (-621,-472,700), (-696,430,635), (-734,117,732), (-854,-164,855),
    (-80,-57,88), (-707,-485,775), (-805,-495,862), (-866,-293,876),
    (-520,241,501), (-111,43,108), (-787,-291,799), (-406,79,404)
  ] _ lo hi
  decide +kernel

private theorem b3456 (n : Nat) (lo : 3456 ≤ n) (hi : n < 3488) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3456 32 n [
    (-985,306,974), (-897,533,828), (-77,-30,78), (-942,-319,953),
    (-916,704,747), (-268,86,264), (47436,-60589,48724), (-182,73,177),
    (-333,-156,343), (-924,698,764), (-840,651,680), (-59,-4,59),
    (-360,73,358), (-87,62,74), (-446,-183,455), (-971,141,969),
    (-736,391,696), (-461,108,458), (-883,-192,885), (-939,515,883),
    (-628,-244,639), (1691,-1504,-1130), (-295,-247,343), (-928,217,923),
    (-785,-123,785), (-584,-315,612), (-773,-254,781), (-30,23,28),
    (-930,137,928), (-855,-404,883), (-673,521,545), (-364,285,291)
  ] _ lo hi
  decide +kernel

private theorem b3488 (n : Nat) (lo : 3488 ≤ n) (hi : n < 3520) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3488 32 n [
    (-769,-414,806), (-741,559,613), (-954,-292,962), (-45,-13,46),
    (-469,236,447), (-607,228,595), (-283,-107,287), (-395,265,349),
    (-804,452,752), (-794,-605,896), (-794,536,701), (-50,33,45),
    (-418,304,354), (-687,-424,736), (-304,-224,339), (23958,-23967,2397),
    (-96,33,94), (-923,655,795), (-749,488,671), (-934,637,821),
    (-827,330,808), (-721,484,638), (-483,275,450), (-669,110,667),
    (-974,-179,975), (-15,8,23), (-750,-655,888), (-693,369,655),
    (-438,150,431), (-61,-9,61), (474458,-474460,8773), (-943,-310,953)
  ] _ lo hi
  decide +kernel

private theorem b3520 (n : Nat) (lo : 3520 ≤ n) (hi : n < 3552) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3520 32 n [
    (-672,476,579), (-154,-76,159), (-174,126,147), (-947,-432,975),
    (-187,-68,189), (-807,-389,835), (-575,-126,576), (-84,31,82),
    (-177,-88,183), (-847,400,815), (-787,-211,791), (-860,617,736),
    (-10,11,21), (-471,-232,488), (-763,173,759), (-953,689,812),
    (-958,-408,981), (-524,-290,551), (1988,-1672,-1473), (-606,103,604),
    (-945,-380,964), (-772,326,751), (-299,122,291), (1379526,-999499,-1176119),
    (-73,-18,73), (-883,554,802), (-551,391,474), (-378,-309,436),
    (-287,63,285), (-792,155,789), (-616,-330,645), (-395,252,356)
  ] _ lo hi
  decide +kernel

private theorem b3552 (n : Nat) (lo : 3552 ≤ n) (hi : n < 3584) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3552 32 n [
    (-54,-26,56), (-887,568,800), (-625,-168,628), (-508,-116,509),
    (-536,-351,581), (-482,-112,483), (-707,-220,713), (-910,-283,918),
    (-846,618,716), (-425,-328,481), (-475,126,471), (-21,18,23),
    (-892,642,762), (-981,515,930), (-909,459,867), (-152,103,133),
    (-58,8,58), (-735,-587,842), (-660,267,644), (-959,659,840),
    (-265,-254,326), (-197,-173,233), (-375,75,373), (-611,467,500),
    (-805,-779,997), (-274,-88,276), (-680,-447,738), (-612,393,551),
    (-706,-388,742), (-789,432,742), (-174,46,172), (-705,-182,708)
  ] _ lo hi
  decide +kernel

private theorem b3584 (n : Nat) (lo : 3584 ≤ n) (hi : n < 3616) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3584 32 n [
    (-983,573,912), (-865,-455,904), (-489,-405,567), (-914,-384,935),
    (-196,-117,208), (-312,-96,314), (-480,306,433), (-418,294,361),
    (-639,-440,701), (-192,69,188), (-521,-188,528), (-613,177,607),
    (-684,-162,686), (-406,-79,406), (-7,13,20), (-107,-46,109),
    (-841,-731,994), (-389,-178,400), (-43,-24,46), (-492,129,488),
    (-858,-282,867), (-221,171,178), (-891,-389,914), (-164,122,136),
    (-386,-222,408), (-178,-57,179), (-798,518,716), (-429,267,390),
    (-367,-267,408), (-251,-222,298), (-347,-71,347), (-561,-398,620)
  ] _ lo hi
  decide +kernel

private theorem b3616 (n : Nat) (lo : 3616 ≤ n) (hi : n < 3648) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3616 32 n [
    (-726,462,656), (-894,-411,921), (-65,28,63), (-976,458,940),
    (-953,529,894), (-325,-236,361), (-34,-6,36), (1453,-1442,-423),
    (-532,285,502), (-936,577,855), (-901,322,886), (-524,-479,632),
    (-127,-52,129), (11603,-11661,2849), (-423,102,420), (-135,-130,166),
    (-364,-328,436), (-461,218,443), (-496,288,460), (-745,245,735),
    (-986,316,974), (61523,-61357,-12367), (-467,-182,475), (-830,127,828),
    (-953,754,757), (-994,344,979), (-56,11,56), (-887,-572,959),
    (-698,163,694), (-823,548,731), (-301,192,271), (-644,135,641)
  ] _ lo hi
  decide +kernel

private theorem b3648 (n : Nat) (lo : 3648 ≤ n) (hi : n < 3680) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3648 32 n [
    (-27,23,25), (-983,717,833), (-737,-255,746), (-956,-355,971),
    (-904,681,749), (-222,167,183), (-970,-225,973), (-995,755,820),
    (-723,221,715), (-514,255,491), (-38,-27,43), (-110,73,97),
    (-711,369,675), (-441,342,356), (-113,36,111), (-682,352,648),
    (-628,364,583), (-983,-227,986), (-831,-355,851), (-167,63,163),
    (-112,63,104), (-567,124,564), (-381,-233,407), (-495,335,436),
    (-495,-114,496), (-702,-552,800), (-282,171,258), (-832,-739,992),
    (-686,-279,700), (-851,-434,886), (-857,423,820), (-842,-431,877)
  ] _ lo hi
  decide +kernel

private theorem b3680 (n : Nat) (lo : 3680 ≤ n) (hi : n < 3712) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3680 32 n [
    (-943,-139,943), (-890,705,706), (-44,35,36), (-377,149,368),
    (-607,-208,614), (-608,-189,613), (-354,130,347), (-75,-29,76),
    (-705,-412,748), (-596,-421,658), (-485,169,477), (-364,182,347),
    (-348,251,296), (-95,33,93), (-688,-142,689), (-652,-354,684),
    (-936,626,830), (-889,-475,931), (-716,-167,718), (-192,-88,197),
    (-108,64,99), (-905,691,742), (-770,-569,861), (-966,-372,983),
    (-853,-130,853), (-876,-496,925), (-153,74,146), (-424,256,389),
    (-802,-378,828), (-796,-356,818), (-876,580,780), (-191,81,185)
  ] _ lo hi
  decide +kernel

private theorem b3712 (n : Nat) (lo : 3712 ≤ n) (hi : n < 3744) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3712 32 n [
    (-639,-334,667), (3607898,-3607852,-122436), (-815,158,812), (-845,-305,857),
    (-259,-58,259), (-572,-442,648), (-638,368,593), (-922,474,877),
    (-524,148,519), (-984,-143,984), (-341,111,336), (-312,-128,318),
    (-916,383,892), (-29,-2,32), (-879,592,777), (-678,111,676),
    (-252,58,250), (-946,-201,948), (-352,122,346), (-787,611,636),
    (-545,191,536), (5415,-5422,808), (-243,115,233), (-710,-115,710),
    (-799,247,790), (-762,-152,763), (-747,-150,748), (-602,284,579),
    (-603,-571,739), (-559,-409,623), (-165,-54,166), (-257,170,228)
  ] _ lo hi
  decide +kernel

private theorem b3744 (n : Nat) (lo : 3744 ≤ n) (hi : n < 3776) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3744 32 n [
    (-607,-408,662), (-937,-429,965), (-543,-153,546), (13,13,18),
    (-25,23,23), (-677,474,587), (-715,-453,770), (-230,-68,231),
    (-847,588,738), (-941,623,838), (-314,113,308), (-333,-69,333),
    (-482,-264,506), (-652,-137,653), (-317,-172,332), (-847,-639,953),
    (-671,251,658), (-739,148,736), (-754,150,751), (-407,-100,408),
    (-42,-18,44), (-880,589,780), (-994,689,867), (-524,321,479),
    (-192,98,182), (-547,284,519), (-711,-292,726), (-770,444,716),
    (-349,-208,371), (-121,78,108), (-791,-237,797), (-370,-216,392)
  ] _ lo hi
  decide +kernel

private theorem b3776 (n : Nat) (lo : 3776 ≤ n) (hi : n < 3808) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3776 32 n [
    (-816,-339,834), (-74,-54,82), (-782,-367,807), (-542,-523,670),
    (-283,-120,289), (-546,-216,556), (-374,94,371), (2135,-2302,1348),
    (-808,213,802), (-817,-273,826), (-341,101,337), (-554,247,536),
    (-318,138,308), (-143,-103,158), (-481,-393,555), (-591,430,501),
    (-127,-117,153), (-952,-268,958), (-715,115,713), (-1000,22,999),
    (-374,154,364), (1,1,22), (-41,-17,43), (-747,395,707),
    (-603,385,544), (-359,-153,367), (4570,-4594,1131), (-697,524,578),
    (-437,-83,437), (-733,537,619), (-460,146,454), (-139,56,135)
  ] _ lo hi
  decide +kernel

private theorem b3808 (n : Nat) (lo : 3808 ≤ n) (hi : n < 3840) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3808 32 n [
    (-269,-189,296), (-566,428,467), (-591,316,558), (-268,-191,296),
    (-717,-497,788), (-321,128,313), (-422,-193,434), (-674,-473,743),
    (-475,-224,490), (-374,-151,381), (-70,-52,78), (-422,-320,475),
    (-852,-329,867), (-468,310,416), (-183,101,171), (-837,-295,848),
    (-827,347,805), (-965,-333,977), (-758,579,621), (-469,-126,471),
    (-562,98,560), (-564,283,538), (-848,526,773), (-154,-154,193),
    (-54,-19,55), (-957,464,918), (-743,443,685), (-926,605,829),
    (-823,616,685), (-21,11,26), (-757,-655,893), (-678,-283,693)
  ] _ lo hi
  decide +kernel

private theorem b3840 (n : Nat) (lo : 3840 ≤ n) (hi : n < 3872) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3840 32 n [
    (-880,274,870), (-623,367,576), (-510,-459,611), (-815,628,663),
    (-548,-122,549), (-969,203,965), (-760,-664,900), (-30,26,26),
    (-940,138,938), (-904,593,808), (-928,294,917), (-894,382,869),
    (-354,-319,424), (33043,-33052,2970), (-779,328,758), (-833,504,765),
    (-401,-99,402), (-419,-219,437), (-202,150,168), (-808,399,773),
    (-260,204,207), (-534,-95,534), (-582,-127,583), (-142,77,133),
    (-848,643,699), (-533,360,470), (-499,-304,533), (-434,267,396),
    (3268,-2865,-2252), (-821,-407,852), (-928,397,902), (-849,-666,967)
  ] _ lo hi
  decide +kernel

private theorem b3872 (n : Nat) (lo : 3872 ≤ n) (hi : n < 3904) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3872 32 n [
    (-909,-474,949), (-87,-33,88), (-202,-91,207), (-585,-101,585),
    (-184,-121,199), (-377,108,373), (-700,-637,843), (-52,34,47),
    (-888,-433,920), (-199,-48,199), (11,11,20), (-707,-392,744),
    (-812,-631,922), (-890,-193,892), (-951,-484,990), (-320,156,306),
    (-19,-9,26), (-607,334,570), (-901,-459,938), (-761,-489,822),
    (-64,-9,64), (-317,197,288), (-848,-433,883), (-177,-44,177),
    (-395,-98,396), (-49,16,49), (-125,-57,128), (-337,70,335),
    (-886,-454,923), (-710,-145,711), (-964,499,916), (-192,-60,193)
  ] _ lo hi
  decide +kernel

private theorem b3904 (n : Nat) (lo : 3904 ≤ n) (hi : n < 3936) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3904 32 n [
    (-673,472,583), (-761,-688,914), (-824,454,774), (2124,-2134,496),
    (-847,-248,853), (-738,-118,738), (-833,513,761), (-509,219,494),
    (1893,-1997,1053), (-485,-337,533), (-930,-477,969), (-468,165,460),
    (-489,-444,588), (-399,299,331), (-299,-154,311), (-198,83,192),
    (-442,-308,486), (-825,516,750), (-106,-59,111), (-32,-27,39),
    (-950,583,869), (-166,-123,185), (-689,-513,772), (-358,131,351),
    (13721,-13749,2481), (-925,-218,928), (-918,645,795), (-593,404,521),
    (7821,-7819,-820), (-72,49,63), (-823,288,810), (-936,-265,942)
  ] _ lo hi
  decide +kernel

private theorem b3936 (n : Nat) (lo : 3936 ≤ n) (hi : n < 3968) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3936 32 n [
    (-504,-318,542), (-409,-115,411), (-797,-572,884), (-455,-208,468),
    (-842,266,832), (-809,-575,895), (-121,56,116), (-729,-309,746),
    (-731,-720,913), (-520,-336,562), (-523,169,516), (-434,-289,472),
    (-67,33,64), (-987,715,840), (-980,-318,990), (-306,181,282),
    (-124,-51,126), (-11,3,23), (-867,674,700), (-385,255,342),
    (-860,367,836), (-304,164,286), (-437,83,435), (-33,20,33),
    (-488,-223,502), (-616,-534,727), (-84,37,81), (-132,48,129),
    (-933,-138,933), (-889,-307,900), (-528,-119,529), (-123,-89,136)
  ] _ lo hi
  decide +kernel

private theorem b3968 (n : Nat) (lo : 3968 ≤ n) (hi : n < 4000) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 3968 32 n [
    (-81,-37,83), (-465,-138,468), (-933,-498,977), (-799,-269,808),
    (-759,375,726), (-750,348,723), (-492,-181,499), (-505,-440,597),
    (-853,636,712), (-296,101,291), (96688,-94062,-41543), (-102,-101,127),
    (-598,-496,694), (-557,166,551), (-744,-319,762), (-825,-562,903),
    (-120,-32,120), (-701,-543,795), (-731,386,692), (-972,368,953),
    (-33,28,28), (-996,-208,998), (-979,553,915), (-899,-258,905),
    (-48,26,46), (-62,28,60), (-47,17,47), (-386,-376,479),
    (-386,259,341), (-64,-24,65), (-262,-226,308), (-990,679,868)
  ] _ lo hi
  decide +kernel

private theorem b4000 (n : Nat) (lo : 4000 ≤ n) (hi : n < 4032) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 4000 32 n [
    (-613,254,597), (-279,204,235), (-19,-14,27), (-169,56,166),
    (-742,-171,744), (-946,374,925), (-384,-76,384), (-47,-12,48),
    (-192,148,155), (-795,343,772), (-661,327,632), (-514,-159,518),
    (-468,216,451), (3,8,22), (-802,-531,872), (-520,387,434),
    (-961,449,926), (-620,-589,761), (-729,-169,731), (-562,267,540),
    (-669,473,577), (-710,351,679), (-12,8,23), (-862,-165,863),
    (-362,-73,362), (-251,-141,264), (-679,475,589), (-266,-59,266),
    (-992,663,880), (-962,412,935), (-730,449,667), (-793,561,684)
  ] _ lo hi
  decide +kernel

private theorem b4032 (n : Nat) (lo : 4032 ≤ n) (hi : n < 4064) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 4032 32 n [
    (-913,371,891), (-112,68,102), (-526,410,423), (-521,-296,550),
    (-806,-604,905), (-349,-114,352), (-652,-468,723), (-766,-232,772),
    (-500,-166,505), (-710,-690,881), (-294,-174,312), (-17,3,25),
    (-322,-98,324), (-807,406,770), (-498,314,451), (5256,-5319,1732),
    (-724,146,721), (-963,723,800), (-130,95,109), (-429,103,426),
    (-55,-19,56), (-410,-167,418), (-905,-503,953), (-651,136,648),
    (-696,179,691), (-299,-64,299), (-617,-607,770), (-821,-217,825),
    (-747,-314,764), (-662,-524,756), (-148,-64,151), (-650,-357,683)
  ] _ lo hi
  decide +kernel

private theorem b4064 (n : Nat) (lo : 4064 ≤ n) (hi : n < 4096) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 4064 32 n [
    (-458,123,454), (-820,-705,965), (-315,132,306), (-769,152,766),
    (-367,208,342), (-200,-167,232), (-565,362,509), (-764,487,690),
    (-26,-14,31), (-747,277,733), (-322,122,315), (-584,208,574),
    (-360,-315,426), (1356,-1473,886), (-565,178,558), (-960,457,923),
    (-505,289,470), (-875,-594,957), (-64,-4,64), (1745,-1822,898),
    (-761,-277,772), (-390,-209,408), (-908,440,871), (-157,-52,158),
    (-634,-154,636), (-436,-120,438), (-868,-529,928), (-279,62,277),
    (-179,130,151), (-322,68,320), (-866,-552,934), (-743,118,741)
  ] _ lo hi
  decide +kernel

private theorem b4096 (n : Nat) (lo : 4096 ≤ n) (hi : n < 4097) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  apply verifyBlock 4096 1 n [
    (-743,276,729)
  ] _ lo hi
  decide +kernel

private theorem naturalCoverage (n : Nat) (lo : 0 ≤ n) (hi : n ≤ 4096) : (∃ a b c : Int, (n : Int) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  by_cases h2048 : n < 2048
  ·
    by_cases h1024 : n < 1024
    ·
      by_cases h512 : n < 512
      ·
        by_cases h256 : n < 256
        ·
          by_cases h128 : n < 128
          ·
            by_cases h64 : n < 64
            ·
              by_cases h32 : n < 32
              ·
                exact b0 n (by omega) (by omega)
              ·
                exact b32 n (by omega) (by omega)
            ·
              by_cases h96 : n < 96
              ·
                exact b64 n (by omega) (by omega)
              ·
                exact b96 n (by omega) (by omega)
          ·
            by_cases h192 : n < 192
            ·
              by_cases h160 : n < 160
              ·
                exact b128 n (by omega) (by omega)
              ·
                exact b160 n (by omega) (by omega)
            ·
              by_cases h224 : n < 224
              ·
                exact b192 n (by omega) (by omega)
              ·
                exact b224 n (by omega) (by omega)
        ·
          by_cases h384 : n < 384
          ·
            by_cases h320 : n < 320
            ·
              by_cases h288 : n < 288
              ·
                exact b256 n (by omega) (by omega)
              ·
                exact b288 n (by omega) (by omega)
            ·
              by_cases h352 : n < 352
              ·
                exact b320 n (by omega) (by omega)
              ·
                exact b352 n (by omega) (by omega)
          ·
            by_cases h448 : n < 448
            ·
              by_cases h416 : n < 416
              ·
                exact b384 n (by omega) (by omega)
              ·
                exact b416 n (by omega) (by omega)
            ·
              by_cases h480 : n < 480
              ·
                exact b448 n (by omega) (by omega)
              ·
                exact b480 n (by omega) (by omega)
      ·
        by_cases h768 : n < 768
        ·
          by_cases h640 : n < 640
          ·
            by_cases h576 : n < 576
            ·
              by_cases h544 : n < 544
              ·
                exact b512 n (by omega) (by omega)
              ·
                exact b544 n (by omega) (by omega)
            ·
              by_cases h608 : n < 608
              ·
                exact b576 n (by omega) (by omega)
              ·
                exact b608 n (by omega) (by omega)
          ·
            by_cases h704 : n < 704
            ·
              by_cases h672 : n < 672
              ·
                exact b640 n (by omega) (by omega)
              ·
                exact b672 n (by omega) (by omega)
            ·
              by_cases h736 : n < 736
              ·
                exact b704 n (by omega) (by omega)
              ·
                exact b736 n (by omega) (by omega)
        ·
          by_cases h896 : n < 896
          ·
            by_cases h832 : n < 832
            ·
              by_cases h800 : n < 800
              ·
                exact b768 n (by omega) (by omega)
              ·
                exact b800 n (by omega) (by omega)
            ·
              by_cases h864 : n < 864
              ·
                exact b832 n (by omega) (by omega)
              ·
                exact b864 n (by omega) (by omega)
          ·
            by_cases h960 : n < 960
            ·
              by_cases h928 : n < 928
              ·
                exact b896 n (by omega) (by omega)
              ·
                exact b928 n (by omega) (by omega)
            ·
              by_cases h992 : n < 992
              ·
                exact b960 n (by omega) (by omega)
              ·
                exact b992 n (by omega) (by omega)
    ·
      by_cases h1536 : n < 1536
      ·
        by_cases h1280 : n < 1280
        ·
          by_cases h1152 : n < 1152
          ·
            by_cases h1088 : n < 1088
            ·
              by_cases h1056 : n < 1056
              ·
                exact b1024 n (by omega) (by omega)
              ·
                exact b1056 n (by omega) (by omega)
            ·
              by_cases h1120 : n < 1120
              ·
                exact b1088 n (by omega) (by omega)
              ·
                exact b1120 n (by omega) (by omega)
          ·
            by_cases h1216 : n < 1216
            ·
              by_cases h1184 : n < 1184
              ·
                exact b1152 n (by omega) (by omega)
              ·
                exact b1184 n (by omega) (by omega)
            ·
              by_cases h1248 : n < 1248
              ·
                exact b1216 n (by omega) (by omega)
              ·
                exact b1248 n (by omega) (by omega)
        ·
          by_cases h1408 : n < 1408
          ·
            by_cases h1344 : n < 1344
            ·
              by_cases h1312 : n < 1312
              ·
                exact b1280 n (by omega) (by omega)
              ·
                exact b1312 n (by omega) (by omega)
            ·
              by_cases h1376 : n < 1376
              ·
                exact b1344 n (by omega) (by omega)
              ·
                exact b1376 n (by omega) (by omega)
          ·
            by_cases h1472 : n < 1472
            ·
              by_cases h1440 : n < 1440
              ·
                exact b1408 n (by omega) (by omega)
              ·
                exact b1440 n (by omega) (by omega)
            ·
              by_cases h1504 : n < 1504
              ·
                exact b1472 n (by omega) (by omega)
              ·
                exact b1504 n (by omega) (by omega)
      ·
        by_cases h1792 : n < 1792
        ·
          by_cases h1664 : n < 1664
          ·
            by_cases h1600 : n < 1600
            ·
              by_cases h1568 : n < 1568
              ·
                exact b1536 n (by omega) (by omega)
              ·
                exact b1568 n (by omega) (by omega)
            ·
              by_cases h1632 : n < 1632
              ·
                exact b1600 n (by omega) (by omega)
              ·
                exact b1632 n (by omega) (by omega)
          ·
            by_cases h1728 : n < 1728
            ·
              by_cases h1696 : n < 1696
              ·
                exact b1664 n (by omega) (by omega)
              ·
                exact b1696 n (by omega) (by omega)
            ·
              by_cases h1760 : n < 1760
              ·
                exact b1728 n (by omega) (by omega)
              ·
                exact b1760 n (by omega) (by omega)
        ·
          by_cases h1920 : n < 1920
          ·
            by_cases h1856 : n < 1856
            ·
              by_cases h1824 : n < 1824
              ·
                exact b1792 n (by omega) (by omega)
              ·
                exact b1824 n (by omega) (by omega)
            ·
              by_cases h1888 : n < 1888
              ·
                exact b1856 n (by omega) (by omega)
              ·
                exact b1888 n (by omega) (by omega)
          ·
            by_cases h1984 : n < 1984
            ·
              by_cases h1952 : n < 1952
              ·
                exact b1920 n (by omega) (by omega)
              ·
                exact b1952 n (by omega) (by omega)
            ·
              by_cases h2016 : n < 2016
              ·
                exact b1984 n (by omega) (by omega)
              ·
                exact b2016 n (by omega) (by omega)
  ·
    by_cases h3072 : n < 3072
    ·
      by_cases h2560 : n < 2560
      ·
        by_cases h2304 : n < 2304
        ·
          by_cases h2176 : n < 2176
          ·
            by_cases h2112 : n < 2112
            ·
              by_cases h2080 : n < 2080
              ·
                exact b2048 n (by omega) (by omega)
              ·
                exact b2080 n (by omega) (by omega)
            ·
              by_cases h2144 : n < 2144
              ·
                exact b2112 n (by omega) (by omega)
              ·
                exact b2144 n (by omega) (by omega)
          ·
            by_cases h2240 : n < 2240
            ·
              by_cases h2208 : n < 2208
              ·
                exact b2176 n (by omega) (by omega)
              ·
                exact b2208 n (by omega) (by omega)
            ·
              by_cases h2272 : n < 2272
              ·
                exact b2240 n (by omega) (by omega)
              ·
                exact b2272 n (by omega) (by omega)
        ·
          by_cases h2432 : n < 2432
          ·
            by_cases h2368 : n < 2368
            ·
              by_cases h2336 : n < 2336
              ·
                exact b2304 n (by omega) (by omega)
              ·
                exact b2336 n (by omega) (by omega)
            ·
              by_cases h2400 : n < 2400
              ·
                exact b2368 n (by omega) (by omega)
              ·
                exact b2400 n (by omega) (by omega)
          ·
            by_cases h2496 : n < 2496
            ·
              by_cases h2464 : n < 2464
              ·
                exact b2432 n (by omega) (by omega)
              ·
                exact b2464 n (by omega) (by omega)
            ·
              by_cases h2528 : n < 2528
              ·
                exact b2496 n (by omega) (by omega)
              ·
                exact b2528 n (by omega) (by omega)
      ·
        by_cases h2816 : n < 2816
        ·
          by_cases h2688 : n < 2688
          ·
            by_cases h2624 : n < 2624
            ·
              by_cases h2592 : n < 2592
              ·
                exact b2560 n (by omega) (by omega)
              ·
                exact b2592 n (by omega) (by omega)
            ·
              by_cases h2656 : n < 2656
              ·
                exact b2624 n (by omega) (by omega)
              ·
                exact b2656 n (by omega) (by omega)
          ·
            by_cases h2752 : n < 2752
            ·
              by_cases h2720 : n < 2720
              ·
                exact b2688 n (by omega) (by omega)
              ·
                exact b2720 n (by omega) (by omega)
            ·
              by_cases h2784 : n < 2784
              ·
                exact b2752 n (by omega) (by omega)
              ·
                exact b2784 n (by omega) (by omega)
        ·
          by_cases h2944 : n < 2944
          ·
            by_cases h2880 : n < 2880
            ·
              by_cases h2848 : n < 2848
              ·
                exact b2816 n (by omega) (by omega)
              ·
                exact b2848 n (by omega) (by omega)
            ·
              by_cases h2912 : n < 2912
              ·
                exact b2880 n (by omega) (by omega)
              ·
                exact b2912 n (by omega) (by omega)
          ·
            by_cases h3008 : n < 3008
            ·
              by_cases h2976 : n < 2976
              ·
                exact b2944 n (by omega) (by omega)
              ·
                exact b2976 n (by omega) (by omega)
            ·
              by_cases h3040 : n < 3040
              ·
                exact b3008 n (by omega) (by omega)
              ·
                exact b3040 n (by omega) (by omega)
    ·
      by_cases h3584 : n < 3584
      ·
        by_cases h3328 : n < 3328
        ·
          by_cases h3200 : n < 3200
          ·
            by_cases h3136 : n < 3136
            ·
              by_cases h3104 : n < 3104
              ·
                exact b3072 n (by omega) (by omega)
              ·
                exact b3104 n (by omega) (by omega)
            ·
              by_cases h3168 : n < 3168
              ·
                exact b3136 n (by omega) (by omega)
              ·
                exact b3168 n (by omega) (by omega)
          ·
            by_cases h3264 : n < 3264
            ·
              by_cases h3232 : n < 3232
              ·
                exact b3200 n (by omega) (by omega)
              ·
                exact b3232 n (by omega) (by omega)
            ·
              by_cases h3296 : n < 3296
              ·
                exact b3264 n (by omega) (by omega)
              ·
                exact b3296 n (by omega) (by omega)
        ·
          by_cases h3456 : n < 3456
          ·
            by_cases h3392 : n < 3392
            ·
              by_cases h3360 : n < 3360
              ·
                exact b3328 n (by omega) (by omega)
              ·
                exact b3360 n (by omega) (by omega)
            ·
              by_cases h3424 : n < 3424
              ·
                exact b3392 n (by omega) (by omega)
              ·
                exact b3424 n (by omega) (by omega)
          ·
            by_cases h3520 : n < 3520
            ·
              by_cases h3488 : n < 3488
              ·
                exact b3456 n (by omega) (by omega)
              ·
                exact b3488 n (by omega) (by omega)
            ·
              by_cases h3552 : n < 3552
              ·
                exact b3520 n (by omega) (by omega)
              ·
                exact b3552 n (by omega) (by omega)
      ·
        by_cases h3840 : n < 3840
        ·
          by_cases h3712 : n < 3712
          ·
            by_cases h3648 : n < 3648
            ·
              by_cases h3616 : n < 3616
              ·
                exact b3584 n (by omega) (by omega)
              ·
                exact b3616 n (by omega) (by omega)
            ·
              by_cases h3680 : n < 3680
              ·
                exact b3648 n (by omega) (by omega)
              ·
                exact b3680 n (by omega) (by omega)
          ·
            by_cases h3776 : n < 3776
            ·
              by_cases h3744 : n < 3744
              ·
                exact b3712 n (by omega) (by omega)
              ·
                exact b3744 n (by omega) (by omega)
            ·
              by_cases h3808 : n < 3808
              ·
                exact b3776 n (by omega) (by omega)
              ·
                exact b3808 n (by omega) (by omega)
        ·
          by_cases h3968 : n < 3968
          ·
            by_cases h3904 : n < 3904
            ·
              by_cases h3872 : n < 3872
              ·
                exact b3840 n (by omega) (by omega)
              ·
                exact b3872 n (by omega) (by omega)
            ·
              by_cases h3936 : n < 3936
              ·
                exact b3904 n (by omega) (by omega)
              ·
                exact b3936 n (by omega) (by omega)
          ·
            by_cases h4032 : n < 4032
            ·
              by_cases h4000 : n < 4000
              ·
                exact b3968 n (by omega) (by omega)
              ·
                exact b4000 n (by omega) (by omega)
            ·
              by_cases h4064 : n < 4064
              ·
                exact b4032 n (by omega) (by omega)
              ·
                by_cases h4096 : n < 4096
                ·
                  exact b4064 n (by omega) (by omega)
                ·
                  exact b4096 n (by omega) (by omega)

private theorem signedCoverage (z : Int) (lo : -4096 ≤ z) (hi : z ≤ 4096) : (∃ a b c : Int, z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c) := by
  by_cases pos : 0 ≤ z
  · have e := naturalCoverage z.toNat (by omega) (by omega)
    simpa only [Int.toNat_of_nonneg pos] using e
  · have e := naturalCoverage (-z).toNat (by omega) (by omega)
    have r := reflectRep e
    have cast : ((-z).toNat : Int) = -z := by omega
    simpa only [cast, Int.neg_neg] using r


private theorem six_pyramidal (r : Nat) (n : Int) :
    6 * generalizedPolygonalPyramidal r n = n * (n+1) * (((r : Int)-2)*n-((r : Int)-5)) := by
  let t := (r : Int)
  let q := n / 6
  let i := n % 6
  have decomp : n = 6*q+i := by dsimp [q,i]; omega
  have step (v : Int) (hv : i*(i+1)*((t-2)*i-(t-5)) = 6*v) :
      ∃ w : Int, n*(n+1)*((t-2)*n-(t-5)) = 6*w := by
    refine ⟨(t-2)*(36*q^3 + 18*q^2*i + 3*q*i^2 - q) + 18*q^2 + 6*q*i + 3*q + v, ?_⟩
    rw [decomp]
    grind
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by dsimp [i]; omega
  have hex : ∃ w : Int, n*(n+1)*((t-2)*n-(t-5)) = 6*w := by
    rcases cases with h|h|h|h|h|h
    · apply step 0; rw [h]; grind
    · apply step 1; rw [h]; grind
    · apply step (t+1); rw [h]; grind
    · apply step (4*t-2); rw [h]; grind
    · apply step (10*t-10); rw [h]; grind
    · apply step (20*t-25); rw [h]; grind
  obtain ⟨w,hw⟩ := hex
  unfold generalizedPolygonalPyramidal
  dsimp [t] at hw
  omega

private theorem translated_pyramidal (r : Nat) (n m k : Int)
    (hm : m = (r:Int)-2) (hk : k = m*m-3*m+3) :
    (m*n+1)^3 - k*(m*n+1) = 6*m*m*generalizedPolygonalPyramidal r n - (k-1) := by
  have product : 6*m*m*generalizedPolygonalPyramidal r n = m*m*(6*generalizedPolygonalPyramidal r n) := by grind
  rw [product,six_pyramidal]
  subst k
  subst m
  grind

theorem pair_reconstruct (r : Nat) (z c m k N s d : Int)
    (hm : m = (r:Int)-2) (hpos : 0 < m) (hk : k = m*m-3*m+3)
    (hN : N = 6*m*m*(z-generalizedPolygonalPyramidal r c)-2*(k-1))
    (hpair : 4*N = s*(s*s+3*d*d-4*k))
    (hplus : 2*m ∣ s+d-2) (hminus : 2*m ∣ s-d-2) :
    ∃ a b : Int, z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c := by
  obtain ⟨a,ha⟩ := hplus
  obtain ⟨b,hb⟩ := hminus
  refine ⟨a,b,?_⟩
  have hs : s = (m*a+1)+(m*b+1) := by grind
  have hd : d = (m*a+1)-(m*b+1) := by grind
  have pair_identity (x y l : Int) :
      (x+y)*((x+y)*(x+y)+3*(x-y)*(x-y)-4*l) =
        4*((x^3-l*x)+(y^3-l*y)) := by grind
  rw [hs,hd,pair_identity,translated_pyramidal r a m k hm hk,
    translated_pyramidal r b m k hm hk,hN] at hpair
  have heq : (6*m*m)*(z - generalizedPolygonalPyramidal r a - generalizedPolygonalPyramidal r b - generalizedPolygonalPyramidal r c) = 0 := by
    rw [Int.mul_sub,Int.mul_sub,Int.mul_sub]
    rw [Int.mul_sub (6*m*m)] at hpair
    omega
  have nonzero : 6*m*m ≠ 0 := by
    intro h
    rcases (Int.mul_eq_zero.mp h) with h | h
    · rcases (Int.mul_eq_zero.mp h) with h | h <;> omega
    · omega
  rcases (Int.mul_eq_zero.mp heq) with h | h
  · exact False.elim (nonzero h)
  · omega

theorem pair_parameters (r : Nat) (z a b c m k N : Int)
    (hm : m = (r:Int)-2) (hk : k = m*m-3*m+3)
    (hN : N = 6*m*m*(z-generalizedPolygonalPyramidal r c)-2*(k-1))
    (hrep : z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c) :
    let s := m*(a+b)+2
    let d := m*(a-b)
    s ∣ N ∧ 4*N = s*(s*s+3*d*d-4*k) ∧
      2*m ∣ s+d-2 ∧ 2*m ∣ s-d-2 := by
  dsimp only
  let x := m*a+1
  let y := m*b+1
  have hs : m*(a+b)+2 = x+y := by dsimp [x,y]; grind
  have hd : m*(a-b) = x-y := by dsimp [x,y]; grind
  rw [hs,hd]
  have hNxy : N = (x^3-k*x) + (y^3-k*y) := by
    dsimp [x,y]
    rw [translated_pyramidal r a m k hm hk,translated_pyramidal r b m k hm hk]
    rw [hN,hrep]
    have cancel (A B C M L : Int) :
        M*(A+B+C-C)-2*(L-1) = M*A-(L-1)+(M*B-(L-1)) := by grind
    exact cancel _ _ _ _ _
  rw [hNxy]
  have identities (X Y K : Int) :
      (X^3-K*X)+(Y^3-K*Y) = (X+Y)*(X*X-X*Y+Y*Y-K) ∧
      4*((X^3-K*X)+(Y^3-K*Y)) =
        (X+Y)*((X+Y)*(X+Y)+3*(X-Y)*(X-Y)-4*K) := by
    constructor <;> grind
  obtain ⟨factor,pair⟩ := identities x y k
  refine ⟨⟨_,factor⟩,pair,⟨a,?_⟩,⟨b,?_⟩⟩ <;> dsimp [x,y] <;> grind

theorem pair_target_nonzero (r : Nat) (z c m k N : Int) (hm : 1 ≤ m)
    (hk : k = m*m-3*m+3) (hne : z ≠ generalizedPolygonalPyramidal r c)
    (hN : N = 6*m*m*(z-generalizedPolygonalPyramidal r c)-2*(k-1)) : N ≠ 0 := by
  intro hz
  have hsq : 0 ≤ m*m := Int.mul_nonneg (by omega) (by omega)
  have hlo : 0 ≤ k-1 := by
    by_cases h : m = 1
    · subst m; grind
    · have := Int.mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ m-2 by omega)
      grind
  have hhi : k-1 < 3*m*m := by grind
  have hmpos : 0 < 3*m*m := by
    exact Int.mul_pos (by omega) (by omega)
  have eqn : (3*m*m)*(z-generalizedPolygonalPyramidal r c) = k-1 := by
    have twice (M T : Int) : 6*M*M*T = 2*((3*M*M)*T) := by grind
    rw [twice] at hN
    omega
  by_cases ht : 0 < z-generalizedPolygonalPyramidal r c
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z-generalizedPolygonalPyramidal r c by omega)
      (show 0 ≤ 3*m*m by omega)
    simp only [Int.mul_one] at this
    omega
  · have := Int.mul_neg_of_pos_of_neg hmpos (show z-generalizedPolygonalPyramidal r c < 0 by omega)
    omega


theorem uniform_family_witness (r : Nat) (z : Int)
    (h : ∃ p : Int, 2*z =
      18*p^8+108*p^7+243*p^6+234*p^5+48*p^4-63*p^3-24*p^2+4*p+2) :
    ∃ a b c : Int, z = generalizedPolygonalPyramidal r a +
      generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c := by
  obtain ⟨p, hp⟩ := h
  let t := 3*p^2*(p+2)-1
  let a := p+t
  let b := -p+(p+1)*t
  let c := -(p+1)*t
  refine ⟨a,b,c,?_⟩
  have h₁ := six_pyramidal r a
  have h₂ := six_pyramidal r b
  have h₃ := six_pyramidal r c
  have cancel :
      a*(a+1)*(((r:Int)-2)*a-((r:Int)-5)) +
      b*(b+1)*(((r:Int)-2)*b-((r:Int)-5)) +
      c*(c+1)*(((r:Int)-2)*c-((r:Int)-5)) =
        3*(18*p^8+108*p^7+243*p^6+234*p^5+48*p^4-63*p^3-24*p^2+4*p+2) := by
    dsimp [a,b,c,t]
    grind
  omega


/-- For a positive square-order target above 4096, find a third index and
a divisor whose associated quadratic discriminant is a square of the right parity. -/
def H1 : Prop := ∀ z : Int, 4096 < z →
    z ≠ 5557 → z ≠ 5883 → z ≠ 6312 →
    (∀ t : Int, z ≠ generalizedPolygonalPyramidal 4 t) →
    ∃ c s d : Int,
      let N := 24*(z-generalizedPolygonalPyramidal 4 c)
      s ∣ N ∧ 4*N = s*(s*s+3*d*d-4) ∧ (4 : Int) ∣ s+d-2 ∧ (4 : Int) ∣ s-d-2

/-- For other orders the corresponding divisor search omits all one-term
targets and the explicit common polynomial family. -/
def H2 : Prop := ∀ r : Nat, 3 ≤ r → r ≠ 4 → ∀ z : Int,
    (∀ t : Int, z ≠ generalizedPolygonalPyramidal r t) →
    (∀ p : Int, 2*z ≠ 18*p^8 + 108*p^7 + 243*p^6 + 234*p^5 + 48*p^4 - 63*p^3 - 24*p^2 + 4*p + 2) →
    ∃ c s d : Int,
      let m := (r : Int)-2
      let k := m*m-3*m+3
      let N := 6*m*m*(z-generalizedPolygonalPyramidal r c)-2*(k-1)
      s ∣ N ∧ 4*N = s*(s*s+3*d*d-4*k) ∧ 2*m ∣ s+d-2 ∧ 2*m ∣ s-d-2

private theorem one_term {r : Nat} {z : Int}
    (h : ∃ t, z = generalizedPolygonalPyramidal r t) :
    ∃ a b c : Int, z = generalizedPolygonalPyramidal r a +
      generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c := by
  obtain ⟨t, e⟩ := h
  exact ⟨t,0,0,by simpa [generalizedPolygonalPyramidal] using e⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000330.main := by
  intro square other r hr z
  by_cases order : r = 4
  · subst r
    have positive (w : Int) (hw : 4096 < w) :
        ∃ a b c : Int, w = generalizedPolygonalPyramidal 4 a +
          generalizedPolygonalPyramidal 4 b + generalizedPolygonalPyramidal 4 c := by
      by_cases h5557 : w = 5557
      · subst w
        exact ⟨32653631,-32121041,-11878414,by decide +kernel⟩
      by_cases h5883 : w = 5883
      · subst w
        exact ⟨282911008,-280537535,-82677172,by decide +kernel⟩
      by_cases h6312 : w = 6312
      · subst w
        exact ⟨279477924,-277716684,-74295944,by decide +kernel⟩
      by_cases single : ∃ t, w = generalizedPolygonalPyramidal 4 t
      · exact one_term single
      obtain ⟨c,s,d,_,he,hp,hm⟩ := square w hw h5557 h5883 h6312 (fun t e => single ⟨t,e⟩)
      obtain ⟨a,b,e⟩ := pair_reconstruct 4 w c 2 1 (24*(w-generalizedPolygonalPyramidal 4 c)) s d
        (by decide) (by decide) (by decide)
        (by simp) (by simpa using he) hp hm
      exact ⟨a,b,c,e⟩
    by_cases high : 4096 < z
    · exact positive z high
    by_cases low : z < -4096
    · have h := reflectRep (positive (-z) (by omega))
      simpa only [Int.neg_neg] using h
    exact signedCoverage z (by omega) (by omega)
  · by_cases single : ∃ t, z = generalizedPolygonalPyramidal r t
    · exact one_term single
    by_cases family : ∃ p : Int, 2*z = 18*p^8 + 108*p^7 + 243*p^6 + 234*p^5 + 48*p^4 - 63*p^3 - 24*p^2 + 4*p + 2
    · exact uniform_family_witness r z family
    obtain ⟨c,s,d,_,he,hp,hm⟩ := other r hr order z
      (fun t e => single ⟨t,e⟩) (fun p e => family ⟨p,e⟩)
    obtain ⟨a,b,e⟩ := pair_reconstruct r z c _ _ _ s d rfl (by omega) rfl rfl he hp hm
    exact ⟨a,b,c,e⟩

end OMA.R_oeis_a000330_R2
