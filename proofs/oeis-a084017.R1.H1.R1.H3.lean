-- split of proofs/oeis-a084017.lean (1 068 065 B > 512 KiB lint) via the reductions mechanism
import OMAReductions.R_oeis_a084017_R1_H1_R1
import Mathlib

/-!
# OEIS A084017 : no term is zero (Murthy and Srikanth, 2003)

Proof = the kernel-verified chain from the DemosMathNT project,
inlined because a submission may only import Mathlib besides
OMAStatements. Sections, in dependency order :
  - section A084013src : palindromic-multiple toolkit of A084013.lean
    (its `import A077727` was dead - no reference in the body)
  - section A084017src : A084017.lean, the Murthy-Srikanth
    construction (assemble_* + hres_* + residual machinery)
  - section A084017R2src : A084017R2.lean, the residualHard family
    and the capstone A084017.A084017 for `~ 10 | n`
  - section SpecA084017src : Spec_A084017.lean (SpecPropA084017N,
    SpecPropA084017)
  - section PinnedTensrc : Pinned_A084017_ten.lean, the `10 | n`
    case, ending in proven_A084017_full

Adaptations vs the kernel sources (identical to the sibling port
oeis-a084023, whose body covers the same dependency cone) :
  - local `import`s and file-scope `set_option autoImplicit` /
    `relaxedAutoImplicit` dropped (not allowed at top level) ;
  - `set_option maxHeartbeats 800000` (file scope in the source)
    propagated per-declaration in the `in` form ;
  - `@[irreducible]` on `seg` dropped (attributes other than simp are
    not allowed ; dropping it only makes `seg` more reducible, every
    use unfolds via `simp [seg]`) ;
  - `end DeadCount` added to close a section left open at kernel
    file end (no `variable` inside, so a pure marker) ;
  - the whole cone is wrapped in `namespace OMA.A084017Port` so no
    name can collide with other submissions : internal namespaces
    become OMA.A084017Port.A084017 / .PinnedTen / .DeadCount ... and
    the internal `open A084017` inside PinnedTen resolves to
    OMA.A084017Port.A084017.

The bridge below is a definitional-equality cast, no re-proof :
`OMA.S_oeis_a084017.qualifies n` unfolds to the same conjunction as
`SpecPropA084017N n`, the clause `z = tz n` being the def
`((Nat.digits 10 n).takeWhile (. = 0)).length` on both sides.
-/

namespace OMA.A084017Port

section A084013src





open scoped Pointwise


section DeadCount


section PalDiag


end PalDiag







end DeadCount

end A084013src

section A084017src



open Classical Finset




open scoped Pointwise


namespace A084017

open Finset List Nat BigOperators Pointwise


variable {m : ℕ} [NeZero m]



open Finset List Nat BigOperators Pointwise



open Finset List Nat BigOperators Pointwise



open Finset List Nat BigOperators Pointwise



end A084017



namespace A084017

open Finset List Nat BigOperators Pointwise


variable {m : ℕ} [NeZero m]


end A084017



namespace A084017


end A084017


namespace A084017


end A084017

namespace A084017


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise
variable {m : ℕ} [NeZero m]


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise
variable {m : ℕ} [NeZero m]


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise
variable {M : ℕ} [NeZero M]


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise
variable {M : ℕ} [NeZero M]


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017

end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017
namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise



end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise

end A084017
namespace A084017
open Finset List Nat BigOperators Pointwise

end A084017
namespace A084017
open Finset List Nat BigOperators Pointwise

end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

namespace A084017
open Finset List Nat BigOperators Pointwise
end A084017
namespace A084017
open Finset List Nat BigOperators Pointwise

end A084017



namespace A084017


set_option maxHeartbeats 800000 in
theorem le_two_pow (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 ≤ 2 ^ k + 1 := by omega
      _ ≤ 2 * 2 ^ k := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
        omega
      _ = 2 ^ (k + 1) := by ring


set_option maxHeartbeats 800000 in
theorem le_five_pow (b : ℕ) : b ≤ 5 ^ b := by
  induction b with
  | zero => norm_num
  | succ k ih =>
    calc k + 1 ≤ 5 ^ k + 1 := by omega
      _ ≤ 5 * 5 ^ k := by
        have : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num)
        omega
      _ = 5 ^ (k + 1) := by ring


set_option maxHeartbeats 800000 in
theorem pow5_ge_8b44 {b : ℕ} (hb : 4 ≤ b) : 8 * b + 44 ≤ 5 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk5 : 5 ^ 4 ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 8 * (k + 1) + 44 = 8 * k + 44 + 8 := by ring
      _ ≤ 5 ^ k + 8 := by omega
      _ ≤ 5 * 5 ^ k := by omega
      _ = 5 ^ (k + 1) := by ring


set_option maxHeartbeats 800000 in
theorem pow5_ge_8b45 {b : ℕ} (hb : 3 ≤ b) : 8 * b + 45 ≤ 5 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk5 : 5 ^ 3 ≤ 5 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 8 * (k + 1) + 45 = 8 * k + 45 + 8 := by ring
      _ ≤ 5 ^ k + 8 := by omega
      _ ≤ 5 * 5 ^ k := by omega
      _ = 5 ^ (k + 1) := by ring


set_option maxHeartbeats 800000 in
theorem pow2_ge_4a6 {a : ℕ} (ha : 6 ≤ a) : 4 * a + 6 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 4 * (k + 1) + 6 = 4 * k + 6 + 4 := by ring
      _ ≤ 2 ^ k + 4 := by omega
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring


set_option maxHeartbeats 800000 in
theorem pow2_ge_a44 {a : ℕ} (ha : 6 ≤ a) : a + 44 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc k + 1 + 44 = k + 44 + 1 := by ring
      _ ≤ 2 ^ k + 1 := by omega
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring


set_option maxHeartbeats 800000 in
theorem pow2_ge_8a12 {a : ℕ} (ha : 6 ≤ a) : 8 * a + 12 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk2 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    calc 8 * (k + 1) + 12 = 8 * k + 12 + 8 := by ring
      _ ≤ 2 ^ k + 8 := by omega
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring


set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab01 : List (ℕ × ℕ × List ℕ) := [
  (6, 0, [12,10,11]),
  (42, 0, [16,109,10,19,13,29,50]),
  (66, 0, [12,259,10,19,10,11,39]),
  (78, 0, [12,209,16,109,10,29,20,17,19]),
  (114, 0, [12,309,16,13,29,14,19,10,69,10,69,10,19,10,39]),
  (45, 0, [15,29,10,99,10,14,70,19]),
  (63, 0, [13,159,16,19,10,12,29,10,19,10,19,20,39,15]),
  (99, 0, [16,39,17,40,19,390,11]),
  (117, 0, [13,59,12,15,270,11,220,15]),
  (135, 0, [15,109,14,99,10,209,10,99,10,49,10,49,20,39,10]),
  (153, 0, [14,109,10,19,10,39,10,29,13,410,11,130,12]),
  (171, 0, [12,109,10,59,11,239,11,89,18,340,13]),
  (189, 0, [16,109,10,59,10,369,17,390,11]),
  (207, 0, [13,109,10,509,20,59,10,39,10,11,119,16,11,150,15]),
  (225, 0, [15,12,139,10,249,10,119,10,209,10,139,20,59,13,170,17]),
  (261, 0, [15,209,12,39,11,89,10,49,10,79,11,820,19]),
  (279, 0, [13,209,10,39,11,89,10,149,10,329,12,419,10,19,10,49,11,70,14]),
  (297, 0, [12,159,15,40,15,1260,13])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab02 : List (ℕ × ℕ × List ℕ) := [
  (315, 0, [15,209,10,129,11,479,10,259,13,490]),
  (333, 0, [12,209,10,129,13,229,17,1080,13]),
  (351, 0, [16,209,10,129,10,899,10,19,13,109,10,39,14,330,11]),
  (369, 0, [16,199,13,11,120,13,1490,11]),
  (387, 0, [16,209,10,16,1010,11,680,11]),
  (405, 0, [15,209,10,699,14,1110]),
  (90, 1, [12,59,10,29,10,119,10,69,16,150,12]),
  (18, 0, [12,39,17,40]),
  (36, 0, [14,18,29,20,16,110]),
  (54, 0, [12,199,10,19,10,17,39]),
  (72, 0, [12,59,10,29,10,17,250]),
  (108, 0, [12,59,10,189,17,280]),
  (144, 0, [14,16,90,19,10,19,30,19,70,19,360,18,19,50,19,20]),
  (30, 1, [16,39,10,39,70]),
  (60, 1, [12,29,10,79,16,170,12])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab03 : List (ℕ × ℕ × List ℕ) := [
  (120, 1, [12,59,10,249,20,29,10,19,10,19,200,12]),
  (240, 1, [12,109,10,299,16,770,12]),
  (480, 1, [12,29,10,589,10,289,20,459,10,469,10,59,10,29,12,440,14]),
  (15, 0, [15,29,17,40]),
  (75, 0, [15,17,40,19,20,19,110,13,150,19]),
  (105, 0, [15,59,10,59,18,220,12,170]),
  (165, 0, [15,109,10,59,10,219,11,430]),
  (195, 0, [15,109,10,59,10,169,11,270,12,100,11,230,19]),
  (255, 0, [15,109,10,579,10,39,10,11,129,10,139,10,109,12,29,10,59,14,60]),
  (285, 0, [15,209,11,39,11,89,10,149,10,179,15,750]),
  (345, 0, [15,209,10,129,10,249,12,640,11,120,11,340,19]),
  (435, 0, [15,209,10,1029,10,19,10,109,12,89,20,39,12,660])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab04 : List (ℕ × ℕ × List ℕ) := [
  (465, 0, [15,209,11,309,18,840,11,950]),
  (555, 0, [15,409,10,89,10,179,10,289,16,659,10,259,17,880]),
  (615, 0, [15,409,10,269,10,949,10,849,10,39,15,219,10,39,16,150,15,130]),
  (645, 0, [15,409,12,269,10,769,14,1020,11,740])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab05 : List (ℕ × ℕ × List ℕ) := [
  (705, 0, [15,379,17,2350,12,160,11,600,19]),
  (3, 0, [21]),
  (21, 0, [13,29,16,14,10,19,30,14]),
  (33, 0, [13,19,14,59,10,19,30,11,10,19,15]),
  (39, 0, [12,29,10,29,10,49,10,19,14,10,19,30,13]),
  (51, 0, [16,39,11,19,100,19,10,19,20,11,17,10,17,11]),
  (57, 0, [13,39,15,110,19,10,18,19,20,15,10,18,10,19,10,15]),
  (69, 0, [12,59,10,49,12,49,12,49,10,49,10,29,10,29,10,19,13]),
  (87, 0, [12,59,11,29,10,119,10,59,14,70,11,50,11,10,13]),
  (93, 0, [16,59,11,29,10,179,18,90,11,80,11]),
  (111, 0, [13,59,14,249,20,29,10,19,10,69,10,49,11,50,15]),
  (123, 0, [18,59,11,259,10,29,10,19,10,69,24,150,12]),
  (129, 0, [18,59,11,289,12,19,11,69,10,69,10,29,14,90,17]),
  (141, 0, [14,109,10,19,10,39,10,169,15,270,12,70,12]),
  (147, 0, [13,109,10,19,10,39,12,19,14,420,11,100,14]),
  (159, 0, [12,109,11,59,10,239,10,209,20,39,11,50,12,50,13]),
  (177, 0, [16,89,17,10,11,50,11,450,11,240,11]),
  (183, 0, [16,109,10,59,10,449,20,59,10,39,20,39,13,80,11,30,11]),
  (201, 0, [16,109,10,12,490,21,360,11]),
  (213, 0, [13,109,10,18,500,11,50,12,360,15])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab06 : List (ℕ × ℕ × List ℕ) := [
  (219, 0, [13,109,10,499,16,11,100,14,350,15]),
  (231, 0, [18,109,12,519,10,59,10,39,15,10,129,10,139,10,69,18,60,12]),
  (237, 0, [18,109,10,279,17,330,11,270,13,160,17]),
  (249, 0, [18,109,12,29,11,970,12,110,17]),
  (267, 0, [15,139,14,190,11,40,12,930,19]),
  (273, 0, [15,139,12,190,18,1010,19]),
  (291, 0, [13,209,10,39,11,89,10,14,130,11,760,11,180,14]),
  (303, 0, [13,339,10,479,10,419,10,19,10,109,16,19,14,110,14]),
  (309, 0, [12,209,10,129,10,479,10,409,14,220,11,12,60,13]),
  (321, 0, [12,209,10,129,10,209,18,700,12,330,13])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab07 : List (ℕ × ℕ × List ℕ) := [
  (327, 0, [12,209,10,129,10,479,12,119,11,510,11,160,13]),
  (339, 0, [16,179,17,1070,12,390,11,20,11]),
  (357, 0, [16,209,10,129,10,899,10,19,11,109,12,59,17,340,11]),
  (363, 0, [14,209,10,1029,12,19,10,109,10,89,20,199,15,130,12]),
  (381, 0, [16,209,10,129,10,739,180,11,630,11]),
  (393, 0, [16,209,10,17,1030,11,190,21,480,11]),
  (399, 0, [16,209,10,129,13,899,10,19,12,109,10,89,20,139,17,120,11,240,11])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab08 : List (ℕ × ℕ × List ℕ) := [
  (411, 0, [13,209,10,929,16,90,18,800,15]),
  (417, 0, [13,209,10,959,90,11,190,11,610,15]),
  (429, 0, [13,209,12,489,17,550,19,470,18,390,15]),
  (447, 0, [13,209,10,1029,11,19,10,109,10,89,10,12,269,10,59,18,420,15]),
  (453, 0, [18,209,10,799,11,350,13,80,12,790,12]),
  (471, 0, [18,209,11,49,14,1190,12,11,870,17])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab09 : List (ℕ × ℕ × List ℕ) := [
  (483, 0, [18,209,10,589,17,560,12,920,12,100,17]),
  (489, 0, [18,209,10,59,14,1180,21,530,12,420,17]),
  (501, 0, [18,209,10,1159,10,29,16,830,11,50,11,190,17]),
  (507, 0, [18,209,10,1159,12,49,40,13,1060,17]),
  (519, 0, [15,409,12,89,10,179,12,89,11,119,18,1690,19])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab10 : List (ℕ × ℕ × List ℕ) := [
  (537, 0, [15,409,11,89,10,179,11,89,10,159,11,30,11,1700,19]),
  (543, 0, [15,409,10,89,10,179,12,89,11,199,10,659,10,529,17,540,19]),
  (561, 0, [13,409,11,89,10,179,10,289,12,309,17,1510,14]),
  (573, 0, [13,409,10,89,10,179,10,289,11,339,14,1200,11,210,11,110,14]),
  (579, 0, [13,409,10,89,10,159,13,10,11,280,11,650,11,880,11,360,14])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab11 : List (ℕ × ℕ × List ℕ) := [
  (591, 0, [12,409,10,269,11,949,10,699,11,570,12,30,13]),
  (597, 0, [12,409,10,269,10,949,10,719,12,380,13,190,12,30,13]),
  (609, 0, [12,409,10,269,10,349,16,590,12,1100,11,190,11,90,13]),
  (627, 0, [12,339,18,1280,15,1490,13])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab12 : List (ℕ × ℕ × List ℕ) := [
  (633, 0, [12,349,13,320,12,940,11,880,11,630,13]),
  (651, 0, [12,409,10,269,10,949,10,209,11,1060,13,330,13]),
  (663, 0, [12,409,10,269,10,949,10,239,12,860,11,160,13,20,11,360,13]),
  (669, 0, [16,409,10,269,11,1189,16,640,11,410,12,390,11])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab13 : List (ℕ × ℕ × List ℕ) := [
  (681, 0, [16,369,18,2100,11,30,11,870,11]),
  (687, 0, [16,409,12,269,10,1799,10,39,10,189,610,12,100,11]),
  (699, 0, [16,409,10,269,13,499,13,1330,11,960,11]),
  (717, 0, [16,409,10,269,10,1319,16,510,16,210,11,830,11])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab14 : List (ℕ × ℕ × List ℕ) := [
  (723, 0, [16,389,17,10,11,260,14,1830,11,1080,11]),
  (741, 0, [16,409,10,269,10,1799,10,39,10,219,11,169,13,29,760,11]),
  (753, 0, [16,409,10,17,2510,13,810,11])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab15 : List (ℕ × ℕ × List ℕ) := [
  (759, 0, [16,409,10,269,16,1799,11,39,11,219,10,169,10,29,10,69,14,460,11,300,11]),
  (771, 0, [16,409,10,19,17,240,11,2790,12,360,11]),
  (777, 0, [16,409,18,19,13,240,12,3190,11])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab16 : List (ℕ × ℕ × List ℕ) := [
  (789, 0, [16,409,12,269,10,1799,10,39,10,219,10,169,10,29,11,189,16,340,11,450,11]),
  (807, 0, [13,409,11,939,14,1160,12,410,11,1080,15]),
  (813, 0, [13,1339,17,1170,15,1480,15,40,15])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab17 : List (ℕ × ℕ × List ℕ) := [
  (831, 0, [13,409,12,2069,10,39,10,219,12,169,10,29,12,339,18,860,15]),
  (843, 0, [13,409,10,1939,12,580,12,1060,11,190,15]),
  (849, 0, [13,409,10,1949,17,150,12,950,12,750,15])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab18 : List (ℕ × ℕ × List ℕ) := [
  (861, 0, [13,409,16,1019,17,1300,14,1550,15]),
  (867, 0, [13,409,10,2069,10,39,10,219,10,169,12,29,10,489,11,570,12,310,15]),
  (879, 0, [13,409,10,2069,10,39,10,219,10,169,12,29,11,529,18,910,15])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab19 : List (ℕ × ℕ × List ℕ) := [
  (897, 0, [18,409,12,589,11,1900,12,1550,11,12]),
  (903, 0, [18,409,13,2109,10,219,12,169,10,29,10,539,10,529,10,59,17,430,12]),
  (921, 0, [18,409,10,99,14,2220,12,190,11,1640,11,17])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab20 : List (ℕ × ℕ × List ℕ) := [
  (933, 0, [18,409,10,2179,17,1990,11,60,17]),
  (939, 0, [18,409,10,2199,14,290,11,1770,17])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab21 : List (ℕ × ℕ × List ℕ) := [
  (951, 0, [18,409,10,119,12,2400,12,1060,11,730,17]),
  (957, 0, [18,409,10,1179,12,1140,14,190,15,1830,17])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab22 : List (ℕ × ℕ × List ℕ) := [
  (969, 0, [18,409,11,129,11,2360,11,560,11,980,11,360,17]),
  (987, 0, [18,409,10,2329,11,14,150,12,20,11,1980,17])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab23 : List (ℕ × ℕ × List ℕ) := [
  (993, 0, [18,409,12,2329,10,169,10,29,11,539,10,419,14,560,11,480,17]),
  (1011, 0, [18,409,11,1269,17,1050,11,730,11,1100,11,450,17])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab24 : List (ℕ × ℕ × List ℕ) := [
  (1023, 0, [18,409,10,2329,12,169,10,29,11,539,10,529,10,19,440,12,630,17]),
  (1029, 0, [15,819,10,179,10,359,11,169,11,219,1510,11,1680,11,180,19])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab25 : List (ℕ × ℕ × List ℕ) := [
  (1041, 0, [15,569,12,420,12,350,11,560,11,3010,11,240,19]),
  (1047, 0, [15,569,15,420,11,350,12,3660,12,190,19])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab26 : List (ℕ × ℕ × List ℕ) := [
  (1059, 0, [15,579,14,230,11,700,11,1720,11,2020,19]),
  (1077, 0, [15,819,11,179,10,359,10,169,10,399,10,1099,17,220,11,1680,11,420,19])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab27 : List (ℕ × ℕ × List ℕ) := [
  (1083, 0, [15,819,10,179,10,359,10,169,11,399,12,1329,10,999,13,760,14,370,19]),
  (1101, 0, [13,819,10,179,10,359,10,569,11,549,17,2460,11,510,11,20,14])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab28 : List (ℕ × ℕ × List ℕ) := [
  (1113, 0, [13,819,10,179,12,359,17,569,10,569,17,3050,14]),
  (1119, 0, [13,819,11,179,11,359,11,569,10,1329,10,1689,10,79,22,540,14])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab29 : List (ℕ × ℕ × List ℕ) := [
  (1137, 0, [13,819,11,179,11,359,10,569,12,629,15,2460,11,640,14]),
  (1149, 0, [13,819,10,179,10,359,10,569,11,659,14,660,12,2470,14])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab30 : List (ℕ × ℕ × List ℕ) := [
  (1167, 0, [14,819,10,179,10,359,10,1899,10,1689,10,79,10,209,16,220,14,350,12]),
  (1173, 0, [14,819,11,179,10,359,11,1269,18,3220,12])
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
def witTab31 : List (ℕ × ℕ × List ℕ) := [
  (1191, 0, [12,819,10,539,10,1899,10,69,18,1610,11,510,13,340,11,120,13]),
  (1221, 0, [12,1359,11,1899,10,1509,13,1320,13]),
  (12, 0, [12,19,11,30]),
  (24, 0, [14,18,19,17,10,29,12,40]),
  (48, 0, [16,19,28,10,19,100,18,70]),
  (96, 0, [16,19,18,30,19,20,19,210,17,160])
  ]


set_option maxHeartbeats 800000 in
def witTab : List (ℕ × ℕ × List ℕ) :=
  witTab01 ++ witTab02 ++ witTab03 ++ witTab04 ++ witTab05 ++ witTab06 ++ witTab07 ++ witTab08 ++ witTab09 ++ witTab10 ++ witTab11 ++ witTab12 ++ witTab13 ++ witTab14 ++ witTab15 ++ witTab16 ++ witTab17 ++ witTab18 ++ witTab19 ++ witTab20 ++ witTab21 ++ witTab22 ++ witTab23 ++ witTab24 ++ witTab25 ++ witTab26 ++ witTab27 ++ witTab28 ++ witTab29 ++ witTab30 ++ witTab31


set_option maxHeartbeats 800000 in
def witL (n : ℕ) : ℕ × List ℕ :=
  match witTab.find? (fun t => t.1 == n) with
  | some (_, z, R) => (z, let H := R.flatMap (fun p => List.replicate (p / 10) (p % 10)); H ++ H.reverse.drop ((n - z) % 2))
  | none => (0, [])


set_option maxHeartbeats 800000 in
def tz (x : ℕ) : ℕ := ((Nat.digits 10 x).takeWhile (· = 0)).length


set_option maxHeartbeats 800000 in
abbrev witSpec (n z : ℕ) (L : List ℕ) : Prop :=
  (∀ x ∈ L, x < 10) ∧ L ≠ [] ∧ L.getLast? ≠ some 0
    ∧ L.Palindrome ∧ L.length + z = n
    ∧ z = tz n ∧ n ∣ Nat.ofDigits 10 L * 10 ^ z ∧ n ∣ L.sum


set_option maxHeartbeats 800000 in
theorem wit_sound {n : ℕ}
    (h : decide (witSpec n (witL n).1 (witL n).2) = true) :
    ∃ P z : ℕ, P ≠ 0
      ∧ z = tz n
      ∧ (Nat.digits 10 P).Palindrome
      ∧ (Nat.digits 10 P).length + z = n
      ∧ n ∣ P * 10 ^ z
      ∧ n ∣ (Nat.digits 10 P).sum := by
  obtain ⟨h10, hne, hgl, hpal, hlen, hz10, hdvd, hσ⟩ :=
    of_decide_eq_true h
  have hlast : ∀ h' : (witL n).2 ≠ [], ((witL n).2).getLast h' ≠ 0 := by
    intro h' hh
    apply hgl
    rw [List.getLast?_eq_getLast_of_ne_nil h']
    rw [hh]
  have hdig : Nat.digits 10 (Nat.ofDigits 10 (witL n).2) = (witL n).2 :=
    Nat.digits_ofDigits 10 (by norm_num) _ h10 hlast
  refine ⟨Nat.ofDigits 10 (witL n).2, (witL n).1, ?_, hz10, ?_, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, Nat.digits_zero] at hdig
    exact hne hdig.symm
  · rw [hdig]; exact hpal
  · rw [hdig]; exact hlen
  · exact hdvd
  · rw [hdig]; exact hσ


set_option maxHeartbeats 800000 in
def residualFin (a b v m : ℕ) : Prop :=
  (a = 0 ∧ 2 ≤ v ∧ v ≤ 4
      ∧ ¬ (8 * b + 44 ≤ 5 ^ b * m * 3 ^ (v - 2)) ∧ (b ≠ 0 ∨ m ≠ 1))
  ∨ (1 ≤ a ∧ 1 ≤ b ∧ 2 ≤ v ∧ v ≤ 4
      ∧ ¬ (36 * 2 ^ (a - 2) ≤ 2 * (2 ^ a * 5 ^ b * 3 ^ (v - 2) * m)))
  ∨ (1 ≤ a ∧ b = 0 ∧ 2 ≤ v ∧ v ≤ 4
      ∧ ¬ (4 * a + 6 ≤ 2 ^ a * 3 ^ (v - 2) * m))
  ∨ (1 ≤ a ∧ 1 ≤ b ∧ v = 1
      ∧ ¬ (4 * m + 39 + 36 * 2 ^ (a - 2) + (a + b)
          ≤ 2 * (2 ^ a * 5 ^ b * m)))
  ∨ (a = 0 ∧ 1 ≤ b ∧ v = 1 ∧ ¬ (4 * m + 8 * b + 41 ≤ 5 ^ b * m))
  ∨ (a = 0 ∧ b = 0 ∧ v = 1 ∧ ¬ (8 * ((m - 1) / 9 + 1) + 41 ≤ m))
  ∨ (2 ≤ a ∧ b = 0 ∧ v = 1
      ∧ ¬ (4 * m + 2 ^ a + 8 * a + 8 + 2 ^ a * m ≤ 3 * (2 ^ a * m)))
  ∨ (a = 1 ∧ b = 0 ∧ v = 1 ∧ ¬ (8 * ((m - 1) / 9 + 1) + 18 ≤ 2 * m))


set_option maxHeartbeats 800000 in
abbrev finGoal (n : ℕ) : Prop :=
  ∃ P z : ℕ, P ≠ 0
    ∧ z = tz n
    ∧ (Nat.digits 10 P).Palindrome
    ∧ (Nat.digits 10 P).length + z = n
    ∧ n ∣ P * 10 ^ z
    ∧ n ∣ (Nat.digits 10 P).sum


set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R3_v2 {n : ℕ} (b m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ b * 3 ^ 2 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m) (hb3 : b ≤ 3) (hmB : m ≤ 70)
    (hbnd : ¬ (8 * b + 44 ≤ 5 ^ b * m * 3 ^ (2 - 2)))
    (hne : b ≠ 0 ∨ m ≠ 1) :
    finGoal n := by
  have e3 : (3 : ℕ) ^ (2 - 2) = 1 := by norm_num
  rw [e3] at hbnd
  interval_cases b
  · have h := lt_of_not_ge hbnd
    norm_num at h
    have hmB2 : m ≤ 43 := by omega
    interval_cases m <;>
      first
        | exact absurd hm30 (by decide)
        | exact absurd hbnd (by decide)
        | exact absurd hne (by decide)
        | (subst hn; exact wit_sound rfl)
  · have h := lt_of_not_ge hbnd
    norm_num at h
    have hmB2 : m ≤ 10 := by omega
    interval_cases m <;>
      first
        | exact absurd hm30 (by decide)
        | exact absurd hbnd (by decide)
        | exact absurd hne (by decide)
        | (subst hn; exact wit_sound rfl)
  · have h := lt_of_not_ge hbnd
    norm_num at h
    have hmB2 : m ≤ 2 := by omega
    interval_cases m <;>
      first
        | exact absurd hm30 (by decide)
        | exact absurd hbnd (by decide)
        | exact absurd hne (by decide)
        | (subst hn; exact wit_sound rfl)
  · have h := lt_of_not_ge hbnd
    norm_num at h
    omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R3_v3 {n : ℕ} (b m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ b * 3 ^ 3 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m) (hb3 : b ≤ 3) (hmB : m ≤ 70)
    (hbnd : ¬ (8 * b + 44 ≤ 5 ^ b * m * 3 ^ (3 - 2)))
    (hne : b ≠ 0 ∨ m ≠ 1) :
    finGoal n := by
  have e3 : (3 : ℕ) ^ (3 - 2) = 3 := by norm_num
  rw [e3] at hbnd
  interval_cases b
  · have h := lt_of_not_ge hbnd
    norm_num at h
    have hmB2 : m ≤ 14 := by omega
    interval_cases m <;>
      first
        | exact absurd hm30 (by decide)
        | exact absurd hbnd (by decide)
        | exact absurd hne (by decide)
        | (subst hn; exact wit_sound rfl)
  · have h := lt_of_not_ge hbnd
    norm_num at h
    have hmB2 : m ≤ 3 := by omega
    interval_cases m <;>
      first
        | exact absurd hm30 (by decide)
        | exact absurd hbnd (by decide)
        | exact absurd hne (by decide)
        | (subst hn; exact wit_sound rfl)
  · have h := lt_of_not_ge hbnd
    norm_num at h
    omega
  · have h := lt_of_not_ge hbnd
    norm_num at h
    omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R3_v4 {n : ℕ} (b m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ b * 3 ^ 4 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m) (hb3 : b ≤ 3) (hmB : m ≤ 70)
    (hbnd : ¬ (8 * b + 44 ≤ 5 ^ b * m * 3 ^ (4 - 2)))
    (hne : b ≠ 0 ∨ m ≠ 1) :
    finGoal n := by
  have e3 : (3 : ℕ) ^ (4 - 2) = 9 := by norm_num
  rw [e3] at hbnd
  interval_cases b
  · have h := lt_of_not_ge hbnd
    norm_num at h
    have hmB2 : m ≤ 4 := by omega
    interval_cases m <;>
      first
        | exact absurd hm30 (by decide)
        | exact absurd hbnd (by decide)
        | exact absurd hne (by decide)
        | (subst hn; exact wit_sound rfl)
  · have h := lt_of_not_ge hbnd
    norm_num at h
    have hmB2 : m ≤ 1 := by omega
    interval_cases m <;>
      first
        | exact absurd hm30 (by decide)
        | exact absurd hbnd (by decide)
        | exact absurd hne (by decide)
        | (subst hn; exact wit_sound rfl)
  · have h := lt_of_not_ge hbnd
    norm_num at h
    omega
  · have h := lt_of_not_ge hbnd
    norm_num at h
    omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R4 {n : ℕ} (b v m : ℕ)
    (hn : n = 2 ^ 1 * 5 ^ b * 3 ^ v * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m) (hb : 1 ≤ b) (hb1 : b ≤ 1)
    (hv2 : 2 ≤ v) (hv4 : v ≤ 4) (hmB : m ≤ 9)
    (hbnd : ¬ (36 * 2 ^ (1 - 2) ≤ 2 * (2 ^ 1 * 5 ^ b * 3 ^ (v - 2) * m))) :
    finGoal n := by
  interval_cases v <;> interval_cases b <;> interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R5_a1 {n : ℕ} (v m : ℕ)
    (hn : n = 2 ^ 1 * 5 ^ 0 * 3 ^ v * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (hv2 : 2 ≤ v) (hv4 : v ≤ 4) (hmB : m ≤ 26)
    (hbnd : ¬ (4 * 1 + 6 ≤ 2 ^ 1 * 3 ^ (v - 2) * m)) :
    finGoal n := by
  interval_cases v <;> interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R5_a2 {n : ℕ} (v m : ℕ)
    (hn : n = 2 ^ 2 * 5 ^ 0 * 3 ^ v * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (hv2 : 2 ≤ v) (hv4 : v ≤ 4) (hmB : m ≤ 26)
    (hbnd : ¬ (4 * 2 + 6 ≤ 2 ^ 2 * 3 ^ (v - 2) * m)) :
    finGoal n := by
  interval_cases v <;> interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R5_a3 {n : ℕ} (v m : ℕ)
    (hn : n = 2 ^ 3 * 5 ^ 0 * 3 ^ v * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (hv2 : 2 ≤ v) (hv4 : v ≤ 4) (hmB : m ≤ 26)
    (hbnd : ¬ (4 * 3 + 6 ≤ 2 ^ 3 * 3 ^ (v - 2) * m)) :
    finGoal n := by
  interval_cases v <;> interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R5_a4 {n : ℕ} (v m : ℕ)
    (hn : n = 2 ^ 4 * 5 ^ 0 * 3 ^ v * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (hv2 : 2 ≤ v) (hv4 : v ≤ 4) (hmB : m ≤ 26)
    (hbnd : ¬ (4 * 4 + 6 ≤ 2 ^ 4 * 3 ^ (v - 2) * m)) :
    finGoal n := by
  interval_cases v <;> interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R5_a5 {n : ℕ} (v m : ℕ)
    (hn : n = 2 ^ 5 * 5 ^ 0 * 3 ^ v * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (hv2 : 2 ≤ v) (hv4 : v ≤ 4) (hmB : m ≤ 26)
    (hbnd : ¬ (4 * 5 + 6 ≤ 2 ^ 5 * 3 ^ (v - 2) * m)) :
    finGoal n := by
  interval_cases v <;> interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R6 {n : ℕ} (a m : ℕ)
    (hn : n = 2 ^ a * 5 ^ 1 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (ha : 1 ≤ a) (ha5 : a ≤ 5)
    (hlt' : m * (10 * 2 ^ a - 4) < 36 * 2 ^ (a - 2) + a + 40)
    (hbnd : ¬ (4 * m + 39 + 36 * 2 ^ (a - 2) + (a + 1)
        ≤ 2 * (2 ^ a * 5 ^ 1 * m))) :
    finGoal n := by
  interval_cases a <;>
    (norm_num at hlt'
     have hmB : m ≤ 6 := by omega
     interval_cases m <;>
       first
         | exact absurd hm30 (by decide)
         | exact absurd hbnd (by decide)
         | (subst hn; exact wit_sound rfl))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R7 {n : ℕ} (b m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ b * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (hb : 1 ≤ b) (hb2 : b ≤ 2)
    (hlt : 5 ^ b * m < 4 * m + 8 * b + 41)
    (hbnd : ¬ (4 * m + 8 * b + 41 ≤ 5 ^ b * m)) :
    finGoal n := by
  interval_cases b <;>
    (norm_num at hlt
     have hmB : m ≤ 48 := by omega
     interval_cases m <;>
       first
         | exact absurd hm30 (by decide)
         | exact absurd hbnd (by decide)
         | (subst hn; exact wit_sound rfl))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R8_a {n : ℕ} (m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ 0 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m) (hhi : m < 91)
    (hbnd : ¬ (8 * ((m - 1) / 9 + 1) + 41 ≤ m)) :
    finGoal n := by
  interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R8_b {n : ℕ} (m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ 0 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hlo : 91 ≤ m) (hhi : m < 181)
    (hbnd : ¬ (8 * ((m - 1) / 9 + 1) + 41 ≤ m)) :
    finGoal n := by
  interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R8_c {n : ℕ} (m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ 0 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hlo : 181 ≤ m) (hhi : m < 271)
    (hbnd : ¬ (8 * ((m - 1) / 9 + 1) + 41 ≤ m)) :
    finGoal n := by
  interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R8_d {n : ℕ} (m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ 0 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hlo : 271 ≤ m) (hhi : m < 361)
    (hbnd : ¬ (8 * ((m - 1) / 9 + 1) + 41 ≤ m)) :
    finGoal n := by
  interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R8_e {n : ℕ} (m : ℕ)
    (hn : n = 2 ^ 0 * 5 ^ 0 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hlo : 361 ≤ m) (hhi : m ≤ 450)
    (hbnd : ¬ (8 * ((m - 1) / 9 + 1) + 41 ≤ m)) :
    finGoal n := by
  interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R9 {n : ℕ} (a m : ℕ)
    (hn : n = 2 ^ a * 5 ^ 0 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m)
    (ha : 2 ≤ a) (ha5 : a ≤ 5)
    (hlt : 3 * (2 ^ a * m) < 4 * m + 2 ^ a + 8 * a + 8 + 2 ^ a * m)
    (hbnd : ¬ (4 * m + 2 ^ a + 8 * a + 8 + 2 ^ a * m ≤ 3 * (2 ^ a * m))) :
    finGoal n := by
  interval_cases a <;>
    (norm_num at hlt
     have hmB : m ≤ 6 := by omega
     interval_cases m <;>
       first
         | exact absurd hm30 (by decide)
         | exact absurd hbnd (by decide)
         | (subst hn; exact wit_sound rfl))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin_R10 {n : ℕ} (m : ℕ)
    (hn : n = 2 ^ 1 * 5 ^ 0 * 3 ^ 1 * m)
    (hm30 : m.Coprime 30) (hm0 : 1 ≤ m) (hmB : m ≤ 27)
    (hbnd : ¬ (8 * ((m - 1) / 9 + 1) + 18 ≤ 2 * m)) :
    finGoal n := by
  interval_cases m <;>
    first
      | exact absurd hm30 (by decide)
      | exact absurd hbnd (by decide)
      | (subst hn; exact wit_sound rfl)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in

set_option maxHeartbeats 800000 in
theorem hres_fin {n : ℕ} (a b v m : ℕ)
    (hn : n = 2 ^ a * 5 ^ b * 3 ^ v * m)
    (hm30 : m.Coprime 30) (hres : residualFin a b v m) :
    finGoal n := by
  have hm0 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm30
      exact absurd hm30 (by decide)
    · exact h0
  rcases hres with h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · 
    obtain ⟨ha0, hv2, hv4, hbnd, hne⟩ := h3
    subst ha0
    have hle : 5 ^ b * m * 3 ^ (v - 2) ≤ 8 * b + 43 := by omega
    have hb3 : b ≤ 3 := by
      by_contra hb4
      push_neg at hb4
      have hge : 8 * b + 44 ≤ 5 ^ b := pow5_ge_8b44 (by omega)
      have hle2 : 5 ^ b ≤ 5 ^ b * m * 3 ^ (v - 2) := by
        have h2 : 1 ≤ m * 3 ^ (v - 2) :=
          Nat.mul_pos hm0 (pow_pos (by norm_num) _)
        calc 5 ^ b = 5 ^ b * 1 := by ring
          _ ≤ 5 ^ b * (m * 3 ^ (v - 2)) := Nat.mul_le_mul_left _ h2
          _ = 5 ^ b * m * 3 ^ (v - 2) := by ring
      omega
    have hmB : m ≤ 70 := by
      have h2 : m ≤ 5 ^ b * m * 3 ^ (v - 2) := by
        have hp : 1 ≤ 5 ^ b * 3 ^ (v - 2) :=
          Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
        calc m = 1 * m * 1 := by ring
          _ ≤ 5 ^ b * m * 3 ^ (v - 2) := by
            apply Nat.mul_le_mul
            · exact Nat.mul_le_mul
                (Nat.one_le_pow _ _ (by norm_num)) (le_refl m)
            · exact Nat.one_le_pow _ _ (by norm_num)
      omega
    interval_cases v
    · exact hres_fin_R3_v2 b m hn hm30 hm0 hb3 hmB hbnd hne
    · exact hres_fin_R3_v3 b m hn hm30 hm0 hb3 hmB hbnd hne
    · exact hres_fin_R3_v4 b m hn hm30 hm0 hb3 hmB hbnd hne
  · 
    obtain ⟨ha, hb, hv2, hv4, hbnd⟩ := h4
    have hlt : 2 * (2 ^ a * 5 ^ b * 3 ^ (v - 2) * m) < 36 * 2 ^ (a - 2) := by
      omega
    have ha1 : a = 1 := by
      rcases Nat.lt_or_ge a 2 with h' | h'
      · omega
      · exfalso
        have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
          conv_lhs => rw [show a = a - 2 + 2 by omega]
          rw [pow_add]
          ring
        have h5' : (5:ℕ) ≤ 5 ^ b := by
          calc (5:ℕ) = 5 ^ 1 := by norm_num
            _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) hb
        have hle' : 40 * 2 ^ (a - 2)
            ≤ 2 * (2 ^ a * 5 ^ b * 3 ^ (v - 2) * m) := by
          rw [hpow]
          have e : 2 * (4 * 2 ^ (a - 2) * 5 ^ b * 3 ^ (v - 2) * m)
              = 8 * 2 ^ (a - 2) * (5 ^ b * 3 ^ (v - 2) * m) := by ring
          rw [e]
          have h2 : 5 ≤ 5 ^ b * 3 ^ (v - 2) * m := by
            have hp : 1 ≤ 3 ^ (v - 2) * m :=
              Nat.mul_pos (pow_pos (by norm_num) _) hm0
            calc (5:ℕ) = 5 * 1 := by ring
              _ ≤ 5 ^ b * (3 ^ (v - 2) * m) :=
                Nat.mul_le_mul h5' hp
              _ = 5 ^ b * 3 ^ (v - 2) * m := by ring
          calc 40 * 2 ^ (a - 2) = 8 * 2 ^ (a - 2) * 5 := by ring
            _ ≤ 8 * 2 ^ (a - 2) * (5 ^ b * 3 ^ (v - 2) * m) :=
              Nat.mul_le_mul_left _ h2
        omega
    subst ha1
    have hb1 : b ≤ 1 := by
      by_contra hb2
      push_neg at hb2
      have h5b : (25:ℕ) ≤ 5 ^ b := by
        calc (25:ℕ) = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hle2 : 5 ^ b ≤ 5 ^ b * 3 ^ (v - 2) * m := by
        have h2 : 1 ≤ 3 ^ (v - 2) * m :=
          Nat.mul_pos (pow_pos (by norm_num) _) hm0
        calc 5 ^ b = 5 ^ b * 1 := by ring
          _ ≤ 5 ^ b * (3 ^ (v - 2) * m) := Nat.mul_le_mul_left _ h2
          _ = 5 ^ b * 3 ^ (v - 2) * m := by ring
      have h9 : 5 ^ b * 3 ^ (v - 2) * m < 9 := by
        have e : 36 * 2 ^ ((1:ℕ) - 2) = 36 := by norm_num
        rw [e] at hlt
        have e2 : 2 * (2 ^ 1 * 5 ^ b * 3 ^ (v - 2) * m)
            = 4 * (5 ^ b * 3 ^ (v - 2) * m) := by ring
        rw [e2] at hlt
        omega
      omega
    have h9 : 5 ^ b * 3 ^ (v - 2) * m < 9 := by
      have e : 36 * 2 ^ ((1:ℕ) - 2) = 36 := by norm_num
      rw [e] at hlt
      have e2 : 2 * (2 ^ 1 * 5 ^ b * 3 ^ (v - 2) * m)
          = 4 * (5 ^ b * 3 ^ (v - 2) * m) := by ring
      rw [e2] at hlt
      omega
    have hmB : m ≤ 9 := by
      have h2 : m ≤ 5 ^ b * 3 ^ (v - 2) * m := by
        have hp : 1 ≤ 5 ^ b * 3 ^ (v - 2) :=
          Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
        calc m = 1 * m := by ring
          _ ≤ (5 ^ b * 3 ^ (v - 2)) * m := mul_le_mul_left hp m
          _ = 5 ^ b * 3 ^ (v - 2) * m := by ring
      omega
    exact hres_fin_R4 b v m hn hm30 hm0 hb hb1 hv2 hv4 hmB hbnd
  · 
    obtain ⟨ha, hb0, hv2, hv4, hbnd⟩ := h5
    subst hb0
    have hle : 2 ^ a * 3 ^ (v - 2) * m < 4 * a + 6 := by omega
    have ha5 : a ≤ 5 := by
      by_contra ha6
      push_neg at ha6
      have hge : 4 * a + 6 ≤ 2 ^ a := pow2_ge_4a6 (by omega)
      have hle2 : 2 ^ a ≤ 2 ^ a * 3 ^ (v - 2) * m := by
        have h2 : 1 ≤ 3 ^ (v - 2) * m :=
          Nat.mul_pos (pow_pos (by norm_num) _) hm0
        calc 2 ^ a = 2 ^ a * 1 := by ring
          _ ≤ 2 ^ a * (3 ^ (v - 2) * m) := Nat.mul_le_mul_left _ h2
          _ = 2 ^ a * 3 ^ (v - 2) * m := by ring
      omega
    have hmB : m ≤ 26 := by
      have h2 : m ≤ 2 ^ a * 3 ^ (v - 2) * m := by
        have hp : 1 ≤ 2 ^ a * 3 ^ (v - 2) :=
          Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)
        calc m = 1 * m := by ring
          _ ≤ (2 ^ a * 3 ^ (v - 2)) * m := mul_le_mul_left hp m
          _ = 2 ^ a * 3 ^ (v - 2) * m := by ring
      omega
    interval_cases a
    · exact hres_fin_R5_a1 v m hn hm30 hm0 hv2 hv4 hmB hbnd
    · exact hres_fin_R5_a2 v m hn hm30 hm0 hv2 hv4 hmB hbnd
    · exact hres_fin_R5_a3 v m hn hm30 hm0 hv2 hv4 hmB hbnd
    · exact hres_fin_R5_a4 v m hn hm30 hm0 hv2 hv4 hmB hbnd
    · exact hres_fin_R5_a5 v m hn hm30 hm0 hv2 hv4 hmB hbnd
  · 
    obtain ⟨ha, hb, hv1, hbnd⟩ := h6
    subst hv1
    have hlt : 2 * (2 ^ a * 5 ^ b * m)
        < 4 * m + 39 + 36 * 2 ^ (a - 2) + (a + b) := by
      omega
    have hb1 : b = 1 := by
      rcases Nat.lt_or_ge b 2 with hbb | hbb
      · omega
      · exfalso
        have hfac : m * (2 * (2 ^ a * 5 ^ b) - 4)
            = 2 * (2 ^ a * 5 ^ b * m) - 4 * m := by
          rw [Nat.mul_sub]; congr 1 <;> ring
        have h4B : 4 * m ≤ 2 * (2 ^ a * 5 ^ b * m) := by
          have h2 : (4:ℕ) ≤ 2 * (2 ^ a * 5 ^ b) := by
            have ha2 : (2:ℕ) ≤ 2 ^ a := by
              calc (2:ℕ) = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
            have hb1' : (1:ℕ) ≤ 5 ^ b := Nat.one_le_pow _ _ (by norm_num)
            calc (4:ℕ) = 2 * (2 * 1) := by norm_num
              _ ≤ 2 * (2 ^ a * 5 ^ b) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul ha2 hb1')
          calc 4 * m ≤ (2 * (2 ^ a * 5 ^ b)) * m :=
              mul_le_mul_left h2 m
            _ = 2 * (2 ^ a * 5 ^ b * m) := by ring
        have hkey : m * (2 * (2 ^ a * 5 ^ b) - 4)
            < 36 * 2 ^ (a - 2) + a + b + 39 := by
          omega
        have hge : 2 * (2 ^ a * 5 ^ b) - 4
            ≤ m * (2 * (2 ^ a * 5 ^ b) - 4) := by
          calc 2 * (2 ^ a * 5 ^ b) - 4
              = 1 * (2 * (2 ^ a * 5 ^ b) - 4) := (Nat.one_mul _).symm
            _ ≤ m * (2 * (2 ^ a * 5 ^ b) - 4) :=
              Nat.mul_le_mul hm0 (le_refl _)
        have hkey2 : 2 * (2 ^ a * 5 ^ b) - 4
            < 36 * 2 ^ (a - 2) + a + b + 39 := by
          omega
        have hle36 : 36 * 2 ^ (a - 2) ≤ 36 * 2 ^ a :=
          Nat.mul_le_mul_left _
            (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le a 2))
        have hkey3 : 2 * (2 ^ a * 5 ^ b) < 36 * 2 ^ a + a + b + 43 := by
          omega
        have hb2 : b ≤ 2 := by
          by_contra hb3
          push_neg at hb3
          have h5b : (125:ℕ) ≤ 5 ^ b := by
            calc (125:ℕ) = 5 ^ 3 := by norm_num
              _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hab : a + b + 43 ≤ 2 ^ a * 5 ^ b := by
            have ha_le : a ≤ 2 ^ a := le_two_pow a
            have hb_le : b ≤ 5 ^ b := le_five_pow b
            have h44 : (44:ℕ) ≤ (2 ^ a - 1) * (5 ^ b - 1) := by
              have h2a : (2:ℕ) ≤ 2 ^ a := by
                calc (2:ℕ) = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
              have h1 : (1:ℕ) ≤ 2 ^ a - 1 := by omega
              have h2 : (124:ℕ) ≤ 5 ^ b - 1 := by omega
              calc (44:ℕ) ≤ 1 * 124 := by norm_num
                _ ≤ (2 ^ a - 1) * (5 ^ b - 1) := Nat.mul_le_mul h1 h2
            have hprod : 2 ^ a + 5 ^ b + 43 ≤ 2 ^ a * 5 ^ b := by
              have e1 : 2 ^ a * 5 ^ b = 2 ^ a * (5 ^ b - 1) + 2 ^ a := by
                have h : 5 ^ b = 5 ^ b - 1 + 1 := by omega
                conv_lhs => rw [h]
                rw [Nat.mul_add, Nat.mul_one]
              have e2 : 2 ^ a * (5 ^ b - 1)
                  = (2 ^ a - 1) * (5 ^ b - 1) + (5 ^ b - 1) := by
                have h : 2 ^ a = 2 ^ a - 1 + 1 := by omega
                conv_lhs => rw [h]
                rw [Nat.add_mul, Nat.one_mul]
              omega
            omega
          have hmid : 2 ^ a * 5 ^ b < 36 * 2 ^ a := by omega
          have h125 : 125 * 2 ^ a ≤ 2 ^ a * 5 ^ b := by
            calc 125 * 2 ^ a ≤ 5 ^ b * 2 ^ a :=
                Nat.mul_le_mul h5b (le_refl _)
              _ = 2 ^ a * 5 ^ b := by ring
          have h1a : (1:ℕ) ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
          omega
        have hb2' : b = 2 → False := by
          intro hb2'
          subst hb2'
          have ha1 : a = 1 := by
            have e5 : (5:ℕ) ^ 2 = 25 := by norm_num
            rw [e5] at hkey3
            have e : 2 * (2 ^ a * 25) = 50 * 2 ^ a := by ring
            rw [e] at hkey3
            have h14 : 14 * 2 ^ a < a + 45 := by omega
            rcases Nat.lt_or_ge a 2 with h' | h'
            · omega
            · exfalso
              have hle : a ≤ 2 ^ a := le_two_pow a
              have h4 : (4:ℕ) ≤ 2 ^ a := by
                calc (4:ℕ) = 2 ^ 2 := by norm_num
                  _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h'
              omega
          subst ha1
          have e : (2:ℕ) ^ ((1:ℕ) - 2) = 1 := by norm_num
          rw [e] at hkey
          norm_num at hkey
          omega
        exact hb2' (by omega)
      
    subst hb1
    have e5 : (5:ℕ) ^ 1 = 5 := by norm_num
    rw [e5] at hlt
    have e10 : 2 * (2 ^ a * 5 * m) = 10 * (2 ^ a * m) := by ring
    rw [e10] at hlt
    
    have h4B : 4 * m ≤ 10 * (2 ^ a * m) := by
      have h2 : (4:ℕ) ≤ 10 * 2 ^ a := by
        have : (1:ℕ) ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
        omega
      calc 4 * m ≤ (10 * 2 ^ a) * m := mul_le_mul_left h2 m
        _ = 10 * (2 ^ a * m) := by ring
    have ha5 : a ≤ 5 := by
      rcases Nat.lt_or_ge a 2 with h' | h'
      · omega
      · by_contra ha6
        push_neg at ha6
        have hge : a + 44 ≤ 2 ^ a := pow2_ge_a44 (by omega)
        have hle36' : 36 * 2 ^ (a - 2) ≤ 9 * 2 ^ a := by
          have e : 2 ^ a = 4 * 2 ^ (a - 2) := by
            conv_lhs => rw [show a = a - 2 + 2 by omega]
            rw [pow_add]
            ring
          calc 36 * 2 ^ (a - 2) = 9 * (4 * 2 ^ (a - 2)) := by ring
            _ ≤ 9 * 2 ^ a := le_of_eq (by rw [e])
        have hfac : m * (10 * 2 ^ a - 4)
            = 10 * (2 ^ a * m) - 4 * m := by
          rw [Nat.mul_sub]; congr 1 <;> ring
        have hkey : m * (10 * 2 ^ a - 4) < 9 * 2 ^ a + a + 40 := by
          omega
        have hge2 : 10 * 2 ^ a - 4 ≤ m * (10 * 2 ^ a - 4) := by
          calc 10 * 2 ^ a - 4 = 1 * (10 * 2 ^ a - 4) :=
              (Nat.one_mul _).symm
            _ ≤ m * (10 * 2 ^ a - 4) := Nat.mul_le_mul hm0 (le_refl _)
        omega
    
    have hlt' : m * (10 * 2 ^ a - 4) < 36 * 2 ^ (a - 2) + a + 40 := by
      have hfac : m * (10 * 2 ^ a - 4) = 10 * (2 ^ a * m) - 4 * m := by
        rw [Nat.mul_sub]; congr 1 <;> ring
      omega
    exact hres_fin_R6 a m hn hm30 hm0 ha ha5 hlt' hbnd
  · 
    obtain ⟨ha0, hb, hv1, hbnd⟩ := h7
    subst ha0
    subst hv1
    have hlt : 5 ^ b * m < 4 * m + 8 * b + 41 := by omega
    have hb2 : b ≤ 2 := by
      by_contra hb3
      push_neg at hb3
      have hge : 8 * b + 45 ≤ 5 ^ b := pow5_ge_8b45 (by omega)
      have h125 : (125:ℕ) ≤ 5 ^ b := by
        calc (125:ℕ) = 5 ^ 3 := by norm_num
          _ ≤ 5 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h125m : 125 * m ≤ 5 ^ b * m := mul_le_mul_left h125 m
      have hle2 : 5 ^ b ≤ 5 ^ b * m := by
        calc 5 ^ b = 5 ^ b * 1 := by ring
          _ ≤ 5 ^ b * m := Nat.mul_le_mul_left _ hm0
      have hm2 : 2 ≤ m := by omega
      have h2A : 2 * (5:ℕ) ^ b ≤ (5:ℕ) ^ b * m := by
        calc 2 * (5:ℕ) ^ b = (5:ℕ) ^ b * 2 := by ring
          _ ≤ (5:ℕ) ^ b * m := Nat.mul_le_mul_left _ hm2
      omega
    exact hres_fin_R7 b m hn hm30 hm0 hb hb2 hlt hbnd
  · 
    obtain ⟨ha0, hb0, hv1, hbnd⟩ := h8
    subst ha0
    subst hb0
    subst hv1
    have hmB : m ≤ 450 := by omega
    rcases Nat.lt_or_ge m 91 with h91 | h91
    · exact hres_fin_R8_a m hn hm30 hm0 h91 hbnd
    · rcases Nat.lt_or_ge m 181 with h181 | h181
      · exact hres_fin_R8_b m hn hm30 h91 h181 hbnd
      · rcases Nat.lt_or_ge m 271 with h271 | h271
        · exact hres_fin_R8_c m hn hm30 h181 h271 hbnd
        · rcases Nat.lt_or_ge m 361 with h361 | h361
          · exact hres_fin_R8_d m hn hm30 h271 h361 hbnd
          · exact hres_fin_R8_e m hn hm30 h361 hmB hbnd
  · 
    obtain ⟨ha, hb0, hv1, hbnd⟩ := h9
    subst hb0
    subst hv1
    have hlt : 3 * (2 ^ a * m) < 4 * m + 2 ^ a + 8 * a + 8 + 2 ^ a * m := by
      omega
    have ha5 : a ≤ 5 := by
      by_contra ha6
      push_neg at ha6
      have hge : 8 * a + 12 ≤ 2 ^ a := pow2_ge_8a12 (by omega)
      have hX : 2 * (2 ^ a * m) - 4 * m < 2 ^ a + 8 * a + 8 := by
        have h4 : 4 * m ≤ 3 * (2 ^ a * m) := by
          have hge' : (4:ℕ) ≤ 3 * 2 ^ a := by
            have h2a : (4:ℕ) ≤ 2 ^ a := by
              calc (4:ℕ) = 2 ^ 2 := by norm_num
                _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
            omega
          calc 4 * m ≤ (3 * 2 ^ a) * m := mul_le_mul_left hge' m
            _ = 3 * (2 ^ a * m) := by ring
        omega
      have hfac : m * (2 * 2 ^ a - 4) = 2 * (2 ^ a * m) - 4 * m := by
        rw [Nat.mul_sub]; congr 1 <;> ring
      have hge2 : 2 * 2 ^ a - 4 ≤ m * (2 * 2 ^ a - 4) := by
        calc 2 * 2 ^ a - 4 = 1 * (2 * 2 ^ a - 4) := (Nat.one_mul _).symm
          _ ≤ m * (2 * 2 ^ a - 4) := Nat.mul_le_mul hm0 (le_refl _)
      omega
    exact hres_fin_R9 a m hn hm30 hm0 ha ha5 hlt hbnd
  · 
    obtain ⟨ha1, hb0, hv1, hbnd⟩ := h10
    subst ha1
    subst hb0
    subst hv1
    have hmB : m ≤ 27 := by omega
    exact hres_fin_R10 m hn hm30 hm0 hmB hbnd


variable {m : ℕ} [NeZero m]
variable {M : ℕ} [NeZero M]






end A084017


end A084017src

section A084017R2src





namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise
variable {M : ℕ} [NeZero M]


end A084017


namespace A084017
open Finset List Nat BigOperators Pointwise


end A084017

end A084017R2src

section SpecA084017src




end SpecA084017src

section PinnedTensrc





namespace PinnedTen
open Finset List Nat BigOperators Pointwise
open A084017






end PinnedTen

end PinnedTensrc


end OMA.A084017Port

theorem OMA.solution : OMA.R_oeis_a084017_R1_H1_R1.H3 := by
  intro n a b v m hnd hm30 hf
  exact OMA.A084017Port.A084017.hres_fin a b v m hnd hm30 hf
