import OMAStatements.S_mo_384382
import Mathlib

/-!
Disproof of question (2) of MathOverflow 384382: the simple group SL(2,8) = PSL(2,8) of order
504 = 12 * 42 has no proper subgroup of order divisible by 12 or by 42 (equivalently, of index
dividing 42 or 12), so it is not in the class C.

Plan.
* The field with 8 elements is built by hand (`F8`, codes 0..7, ring laws by finite check), the
  group `G` is the set of 2 x 2 matrices of determinant 1 over it (group laws by `ring`).
* Matrices are coded by numbers below 4096, and `mulF` multiplies codes with primitive operations
  on natural numbers; `mulF m n` is by definition (`rfl`) the code of the product. All finite
  checks are kernel computations (`decide +kernel`) over the 4096 codes or over explicit lists of
  the elements of order 2, 3, 7.
* Simplicity: a nontrivial normal subgroup contains an involution (S1), all involutions are
  conjugate (S2) and every element is a product of two involutions (S3).
* Two different commuting involutions and an element of order 3 generate elements of order 7 and
  9 (C12); an element of order 7 and one of order 3 generate an element of order 9 (C42). So a
  subgroup of order divisible by 12 or 42 (Sylow, Cauchy) has order divisible by 126, hence index
  at most 4, and then the simple group of order 504 embeds in a symmetric group of degree at
  most 4 unless the subgroup is everything.

The finite checks are declared with `def` and not `theorem` on purpose: Lean then elaborates
them one after another, which keeps the memory use bounded (theorem bodies are elaborated
concurrently).
-/

namespace OMA.P384382

/-- Multiplication in the field with 8 elements F_2[x]/(x^3+x+1); elements are coded by 0..7
(bit i is the coefficient of x^i), and the product is read off a table packed in one number. -/
def fmul (a b : Fin 8) : Fin 8 :=
  ⟨(2821848294356612419217921029917578219971947684264937521152 >>> (3 * (8 * a.val + b.val))) % 8,
    Nat.mod_lt _ (by norm_num)⟩

/-- Addition in the field with 8 elements: bitwise exclusive or. -/
def fadd (a b : Fin 8) : Fin 8 := ⟨(a.val ^^^ b.val) % 8, Nat.mod_lt _ (by norm_num)⟩

structure F8 where
  v : Fin 8
deriving DecidableEq

instance : Add F8 := ⟨fun a b => ⟨fadd a.v b.v⟩⟩
instance : Mul F8 := ⟨fun a b => ⟨fmul a.v b.v⟩⟩
instance : Zero F8 := ⟨⟨0⟩⟩
instance : One F8 := ⟨⟨1⟩⟩
instance : Neg F8 := ⟨fun a => a⟩

instance : Sub F8 := ⟨fun a b => ⟨fadd a.v b.v⟩⟩

instance : CommRing F8 where
  nsmul := nsmulRec
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := zsmulRec
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  sub_eq_add_neg := fun _ _ => rfl
  add_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg F8.mk (by revert a b c; decide)
  zero_add := by rintro ⟨a⟩; exact congrArg F8.mk (by revert a; decide)
  add_zero := by rintro ⟨a⟩; exact congrArg F8.mk (by revert a; decide)
  neg_add_cancel := by rintro ⟨a⟩; exact congrArg F8.mk (by revert a; decide)
  add_comm := by rintro ⟨a⟩ ⟨b⟩; exact congrArg F8.mk (by revert a b; decide)
  left_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg F8.mk (by revert a b c; decide)
  right_distrib := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg F8.mk (by revert a b c; decide)
  zero_mul := by rintro ⟨a⟩; exact congrArg F8.mk (by revert a; decide)
  mul_zero := by rintro ⟨a⟩; exact congrArg F8.mk (by revert a; decide)
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; exact congrArg F8.mk (by revert a b c; decide)
  one_mul := by rintro ⟨a⟩; exact congrArg F8.mk (by revert a; decide)
  mul_one := by rintro ⟨a⟩; exact congrArg F8.mk (by revert a; decide)
  mul_comm := by rintro ⟨a⟩ ⟨b⟩; exact congrArg F8.mk (by revert a b; decide)

/-- 2 x 2 matrices over the field with 8 elements. -/
structure M where
  a : F8
  b : F8
  c : F8
  d : F8
deriving DecidableEq

theorem M_ext {x y : M} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp_all

instance : Mul M := ⟨fun x y => ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
  x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩⟩
instance : One M := ⟨⟨1, 0, 0, 1⟩⟩

theorem mul_def (x y : M) : x * y = ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
  x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩ := rfl
theorem one_def : (1 : M) = ⟨1, 0, 0, 1⟩ := rfl

instance : Monoid M where
  mul_assoc x y z := by
    simp only [mul_def, M.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  one_mul x := by
    simp only [mul_def, one_def]
    apply M_ext <;> simp
  mul_one x := by
    simp only [mul_def, one_def]
    apply M_ext <;> simp

def det (x : M) : F8 := x.a * x.d - x.b * x.c

theorem det_mul (x y : M) : det (x * y) = det x * det y := by
  simp only [det, mul_def]; ring

/-- The group SL(2, 8) = PSL(2, 8), of order 504. -/
def G : Type := {x : M // det x = 1}

instance : Group G where
  mul x y := ⟨x.1 * y.1, by rw [det_mul, x.2, y.2, mul_one]⟩
  one := ⟨1, by simp only [det, one_def]; ring⟩
  inv x := ⟨⟨x.1.d, -x.1.b, -x.1.c, x.1.a⟩, by have := x.2; unfold det at *; linear_combination this⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := by
    apply Subtype.ext
    have h := x.2
    unfold det at h
    show (M.mk x.1.d (-x.1.b) (-x.1.c) x.1.a) * x.1 = 1
    simp only [mul_def, one_def, M.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination h
    · ring
    · ring
    · linear_combination h

theorem coe_mul (x y : G) : (x * y).1 = x.1 * y.1 := rfl
theorem coe_one : (1 : G).1 = 1 := rfl
theorem coe_pow (x : G) (n : ℕ) : (x ^ n).1 = x.1 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, coe_mul, ih]

/-- The matrix with the four coded entries. -/
abbrev mk (a b c d : Fin 8) : M := ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩

/-- The matrix coded by a number below 4096. -/
def dec (n : ℕ) : M :=
  mk ⟨n / 512 % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨n / 64 % 8, Nat.mod_lt _ (by norm_num)⟩
    ⟨n / 8 % 8, Nat.mod_lt _ (by norm_num)⟩ ⟨n % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The adjugate; it is the inverse on matrices of determinant 1. -/
def adj (x : M) : M := ⟨x.d, -x.b, -x.c, x.a⟩

theorem coe_inv (x : G) : (x⁻¹).1 = adj x.1 := rfl

/-- Part 0 of the list E2. -/
def E2_0 : List ℕ :=
  [72, 168, 240, 312, 336, 408]

/-- Part 1 of the list E2. -/
def E2_1 : List ℕ :=
  [480, 521, 529, 537, 545, 553]

/-- Part 2 of the list E2. -/
def E2_2 : List ℕ :=
  [561, 569, 577, 641, 705, 769]

/-- Part 3 of the list E2. -/
def E2_3 : List ℕ :=
  [833, 897, 961, 1130, 1210, 1242]

/-- Part 4 of the list E2. -/
def E2_4 : List ℕ :=
  [1330, 1354, 1442, 1490, 1635, 1683]

/-- Part 5 of the list E2. -/
def E2_5 : List ℕ :=
  [1771, 1803, 1883, 1979, 2035, 2172]

/-- Part 6 of the list E2. -/
def E2_6 : List ℕ :=
  [2228, 2276, 2332, 2412, 2452, 2508]

/-- Part 7 of the list E2. -/
def E2_7 : List ℕ :=
  [2677, 2717, 2773, 2853, 2941, 2957]

/-- Part 8 of the list E2. -/
def E2_8 : List ℕ :=
  [3053, 3166, 3238, 3278, 3350, 3446]

/-- Part 9 of the list E2. -/
def E2_9 : List ℕ :=
  [3502, 3582, 3671, 3727, 3839, 3887]

/-- Part 10 of the list E2. -/
def E2_10 : List ℕ :=
  [3943, 4023, 4063]

/-- Codes of the 63 involutions. -/
def E2 : List ℕ := E2_0 ++ E2_1 ++ E2_2 ++ E2_3 ++ E2_4 ++ E2_5 ++ E2_6 ++ E2_7 ++ E2_8 ++ E2_9 ++ E2_10

/-- Codes of the 56 elements of order 3. -/
def E3 : List ℕ := 
  [73, 169, 241, 313, 337, 409, 481, 584, 680, 752, 824, 848, 920, 992, 1147, 1203, 1251, 1307, 
   1387, 1427, 1483, 1658, 1714, 1762, 1818, 1898, 1938, 1994, 2141, 2213, 2253, 2325, 2421, 
   2477, 2557, 2652, 2724, 2764, 2836, 2932, 2988, 3068, 3183, 3263, 3295, 3383, 3407, 3495, 
   3543, 3694, 3774, 3806, 3894, 3918, 4006, 4054]

/-- Part 0 of the list E7. -/
def E7_0 : List ℕ :=
  [75, 77, 79, 171, 173, 175, 243, 245, 247, 315, 317, 319, 339, 341, 343, 411, 413, 415, 483, 
   485, 487, 602, 620, 638, 674, 694, 700]

/-- Part 1 of the list E7. -/
def E7_1 : List ℕ :=
  [714, 732, 742, 786, 798, 820, 844, 878, 882, 918, 932, 938, 974, 980, 1018, 1029, 1037, 1045, 
   1053, 1061, 1069, 1077, 1085, 1093, 1113, 1127, 1157]

/-- Part 2 of the list E7. -/
def E7_2 : List ℕ :=
  [1175, 1185, 1221, 1225, 1263, 1285, 1295, 1297, 1349, 1375, 1393, 1413, 1449, 1471, 1477, 
   1527, 1529, 1542, 1550, 1558, 1566, 1574, 1582, 1590, 1598, 1606, 1608]

/-- Part 3 of the list E7. -/
def E7_3 : List ℕ :=
  [1652, 1670, 1692, 1704, 1734, 1748, 1776, 1798, 1828, 1848, 1862, 1872, 1916, 1926, 1932, 
   1944, 1990, 2016, 2028, 2055, 2063, 2071, 2079, 2087, 2095, 2103, 2111]

/-- Part 4 of the list E7. -/
def E7_4 : List ℕ :=
  [2119, 2153, 2163, 2183, 2203, 2233, 2247, 2259, 2265, 2311, 2339, 2353, 2375, 2377, 2427, 
   2439, 2443, 2465, 2503, 2513, 2539, 2562, 2570, 2578, 2586, 2594, 2602]

/-- Part 5 of the list E7. -/
def E7_5 : List ℕ :=
  [2610, 2618, 2626, 2632, 2646, 2690, 2702, 2728, 2754, 2800, 2814, 2818, 2862, 2872, 2882, 
   2896, 2918, 2946, 2968, 2998, 3010, 3038, 3040, 3075, 3083, 3091, 3099]

/-- Part 6 of the list E7. -/
def E7_6 : List ℕ :=
  [3107, 3115, 3123, 3131, 3139, 3157, 3193, 3203, 3213, 3249, 3267, 3297, 3325, 3331, 3353, 
   3373, 3395, 3429, 3433, 3459, 3473, 3509, 3523, 3529, 3549, 3588, 3596]

/-- Part 7 of the list E7. -/
def E7_7 : List ℕ :=
  [3604, 3612, 3620, 3628, 3636, 3644, 3652, 3656, 3682, 3716, 3730, 3752, 3780, 3818, 3824, 
   3844, 3850, 3896, 3908, 3920, 3930, 3972, 3992, 4026, 4036, 4064, 4082]

/-- Codes of the 216 elements of order 7. -/
def E7 : List ℕ := E7_0 ++ E7_1 ++ E7_2 ++ E7_3 ++ E7_4 ++ E7_5 ++ E7_6 ++ E7_7

/-- Codes of all 504 elements. -/
def EG : List ℕ := 
  [72, 73, 74, 75, 76, 77, 78, 79, 168, 169, 170, 171, 172, 173, 174, 175, 240, 241, 242, 243, 
   244, 245, 246, 247, 312, 313, 314, 315, 316, 317, 318, 319, 336, 337, 338, 339, 340, 341, 342, 
   343, 408, 409, 410, 411, 412, 413, 414, 415, 480, 481, 482, 483, 484, 485, 486, 487, 513, 521, 
   529, 537, 545, 553, 561, 569, 577, 584, 595, 602, 613, 620, 631, 638, 641, 651, 661, 671, 674, 
   680, 694, 700, 705, 714, 727, 732, 742, 749, 752, 763, 769, 781, 786, 798, 807, 811, 820, 824, 
   833, 844, 848, 861, 867, 878, 882, 895, 897, 911, 918, 920, 932, 938, 947, 957, 961, 974, 980, 
   987, 992, 1007, 1013, 1018, 1029, 1037, 1045, 1053, 1061, 1069, 1077, 1085, 1093, 1096, 1108, 
   1113, 1127, 1130, 1142, 1147, 1157, 1164, 1175, 1182, 1185, 1192, 1203, 1210, 1221, 1225, 
   1238, 1242, 1251, 1263, 1264, 1276, 1285, 1295, 1297, 1307, 1318, 1324, 1330, 1336, 1349, 
   1354, 1360, 1375, 1380, 1387, 1393, 1406, 1413, 1422, 1427, 1432, 1442, 1449, 1460, 1471, 
   1477, 1483, 1490, 1500, 1504, 1518, 1527, 1529, 1542, 1550, 1558, 1566, 1574, 1582, 1590, 
   1598, 1606, 1608, 1617, 1631, 1635, 1645, 1652, 1658, 1670, 1673, 1683, 1692, 1703, 1704, 
   1714, 1725, 1734, 1743, 1748, 1757, 1762, 1771, 1776, 1785, 1798, 1803, 1815, 1818, 1828, 
   1833, 1845, 1848, 1862, 1869, 1872, 1883, 1889, 1898, 1911, 1916, 1926, 1932, 1938, 1944, 
   1957, 1967, 1969, 1979, 1990, 1994, 2005, 2009, 2016, 2028, 2035, 2047, 2055, 2063, 2071, 
   2079, 2087, 2095, 2103, 2111, 2119, 2120, 2130, 2141, 2150, 2153, 2163, 2172, 2183, 2186, 
   2198, 2203, 2213, 2216, 2228, 2233, 2247, 2253, 2259, 2265, 2276, 2286, 2288, 2298, 2311, 
   2318, 2325, 2332, 2339, 2346, 2353, 2360, 2375, 2377, 2384, 2398, 2402, 2412, 2421, 2427, 
   2439, 2443, 2452, 2456, 2465, 2477, 2482, 2494, 2503, 2508, 2513, 2522, 2528, 2539, 2550, 
   2557, 2562, 2570, 2578, 2586, 2594, 2602, 2610, 2618, 2626, 2632, 2646, 2652, 2657, 2667, 
   2677, 2687, 2690, 2702, 2705, 2717, 2724, 2728, 2743, 2747, 2754, 2764, 2773, 2779, 2791, 
   2793, 2800, 2814, 2818, 2825, 2836, 2847, 2853, 2862, 2867, 2872, 2882, 2891, 2896, 2905, 
   2918, 2927, 2932, 2941, 2946, 2957, 2967, 2968, 2979, 2988, 2998, 3001, 3010, 3023, 3027, 
   3038, 3040, 3053, 3057, 3068, 3075, 3083, 3091, 3099, 3107, 3115, 3123, 3131, 3139, 3144, 
   3157, 3166, 3172, 3183, 3186, 3193, 3203, 3213, 3220, 3226, 3238, 3240, 3249, 3263, 3267, 
   3278, 3282, 3295, 3297, 3308, 3312, 3325, 3331, 3340, 3350, 3353, 3362, 3373, 3383, 3384, 
   3395, 3407, 3408, 3420, 3429, 3433, 3446, 3450, 3459, 3466, 3473, 3480, 3495, 3502, 3509, 
   3516, 3523, 3529, 3543, 3549, 3552, 3562, 3572, 3582, 3588, 3596, 3604, 3612, 3620, 3628, 
   3636, 3644, 3652, 3656, 3671, 3675, 3682, 3694, 3697, 3709, 3716, 3727, 3730, 3737, 3747, 
   3752, 3765, 3774, 3780, 3787, 3793, 3806, 3813, 3818, 3824, 3839, 3844, 3850, 3859, 3869, 
   3873, 3887, 3894, 3896, 3908, 3918, 3920, 3930, 3943, 3949, 3955, 3961, 3972, 3977, 3989, 
   3992, 4006, 4011, 4023, 4026, 4036, 4045, 4054, 4063, 4064, 4073, 4082, 4091]

/-- Codes of a few elements used to produce involutions as commutators. -/
def ES : List ℕ :=  [1085, 2286, 714, 1608, 1113, 1550, 243]

/-- The code of a matrix. -/
def enc (x : M) : ℕ := x.a.v.val * 512 + x.b.v.val * 64 + x.c.v.val * 8 + x.d.v.val

def dec_enc : ∀ a b c d : Fin 8, dec (enc (mk a b c d)) = mk a b c d := by
  decide +kernel

theorem dec_enc' (z : M) : dec (enc z) = z := by
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ := z
  exact dec_enc a b c d

/-! ### Fast arithmetic on codes

The product of two matrices is computed directly on their codes with primitive operations on
natural numbers, which the kernel evaluates on numerals. `mulF m n` is by definition the code of
the product of the matrices coded by `m` and `n`. -/

/-- Field multiplication on codes. -/
def fm (a b : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight 2821848294356612419217921029917578219971947684264937521152
    (Nat.mul 3 (Nat.add (Nat.mul 8 a) b))) 8

/-- The four entries of the matrix coded by `m`. -/
def dg0 (m : ℕ) : ℕ := Nat.mod (Nat.div m 512) 8
/-- Second entry. -/
def dg1 (m : ℕ) : ℕ := Nat.mod (Nat.div m 64) 8
/-- Third entry. -/
def dg2 (m : ℕ) : ℕ := Nat.mod (Nat.div m 8) 8
/-- Fourth entry. -/
def dg3 (m : ℕ) : ℕ := Nat.mod m 8

/-- Matrix multiplication on codes. -/
def mulF (m n : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mod (Nat.xor (fm (dg0 m) (dg0 n)) (fm (dg1 m) (dg2 n))) 8) 512)
    (Nat.mul (Nat.mod (Nat.xor (fm (dg0 m) (dg1 n)) (fm (dg1 m) (dg3 n))) 8) 64))
    (Nat.mul (Nat.mod (Nat.xor (fm (dg2 m) (dg0 n)) (fm (dg3 m) (dg2 n))) 8) 8))
    (Nat.mod (Nat.xor (fm (dg2 m) (dg1 n)) (fm (dg3 m) (dg3 n))) 8)

theorem mulF_eq (m n : ℕ) : mulF m n = enc (dec m * dec n) := rfl

theorem L1 (m n : ℕ) : dec (mulF m n) = dec m * dec n := by rw [mulF_eq, dec_enc']

theorem dec_one : dec 513 = 1 := by decide +kernel

theorem enc_eq_one (z : M) : enc z = 513 ↔ z = 1 :=
  ⟨fun h => by rw [← dec_enc' z, h, dec_one], fun h => by rw [h]; rfl⟩

theorem L2 (m n : ℕ) : mulF m n = 513 ↔ dec m * dec n = 1 := by rw [mulF_eq, enc_eq_one]

/-- The adjugate on codes. -/
def adjF (n : ℕ) : ℕ := enc (adj (dec n))

theorem L3 (n : ℕ) : dec (adjF n) = adj (dec n) := dec_enc' _

/-- Third power on codes. -/
def cubeF (c : ℕ) : ℕ := mulF (mulF c c) c

/-- Seventh power on codes. -/
def sevF (c : ℕ) : ℕ := mulF (mulF (cubeF c) (cubeF c)) c

/-- The matrix coded by c has order 7. -/
def P7F (c : ℕ) : Prop := c ≠ 513 ∧ sevF c = 513

/-- The matrix coded by c has order 9. -/
def P9F (c : ℕ) : Prop := cubeF c ≠ 513 ∧ cubeF (cubeF c) = 513

instance : DecidablePred P7F := fun c => inferInstanceAs (Decidable (c ≠ 513 ∧ sevF c = 513))

instance : DecidablePred P9F := fun c =>
  inferInstanceAs (Decidable (cubeF c ≠ 513 ∧ cubeF (cubeF c) = 513))

theorem P7F_iff (p q : ℕ) :
    P7F (mulF p q) ↔ dec p * dec q ≠ 1 ∧ (dec p * dec q) ^ 7 = 1 := by
  simp only [P7F, sevF, cubeF, L2, L1, ne_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;>
    simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h2

theorem P9F_iff (p q : ℕ) :
    P9F (mulF p q) ↔ (dec p * dec q) ^ 3 ≠ 1 ∧ (dec p * dec q) ^ 9 = 1 := by
  simp only [P9F, cubeF, L2, L1, ne_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;>
    first
      | simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h1
      | simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using h2

/-- Bit c is set exactly when c codes an element of order 7. -/
def mask7 : ℕ :=
  63744681728550875167814521450249127043706158889306547158964449013278265375757476356855907984725821470950631950912911284082953621643273894663797889062155064693518452976661688201707065506119837753296372937523665667132822009720897428237870714002745744948336909344140971752870641155807661742114549061848727263660143264099988924934129114324889561910656652266820006771603013584759402002834568289443480076013628820863804567420213492159626281429138775576988119739664723309872219735614449579859964812504758907951840374638942644430318630864687483233326677737300737593427925483303462666137402610567316828303181593183695255761666720371070376837288744640057419367040471174132176726082259374641607067424857384251752069387989940713282306344366650216003126165894038817635546574727291717027345091698060113908107401537523270484267140654727147553966504363576808494165771272480177852581478890843902575825208873655213737121231017861209630831453006013483159436806409592950078414736543663437545987812586987834478885025912131158806018709411109551019912432852881605570836533199862928887473511364907959260001287682393518391794989247048074955810727562313982963779786840590301932403186746742190408176874666211021322089051055931380249151777125492467177619456

/-- Bit c is set exactly when c codes an element of order 9. -/
def mask9 : ℕ :=
  32637277045018047632989584293851393664951807135053909058160704172279200133966295314796817894093482851882480227053970219898367674539889223625577937475321234432007627464693677242422593277955705678648915211049007949064772585934295095315328348185525739833170121007592529551107299076509969749382309148411557627885031378340467089995258695496656184280074101345548007645013316452700810778312557704882286129652778355994384377073189647859836005590861581777174003214583242686511639558956132282902490210862959402154055229827489057316637385782085280364505997642065800648038128018948177101265321324407996230090559576835569117360465896023112255790004801518514479308825646185271531331119202383292655802558717671376148351994844419181883252917178826682885773488746668435025196085010282411005099061812285304728491269604592736708611158590465507050401925244333930880510707565838671874577755638420845858946743871066490647237492304670287626149139075008835663854671544653444527135271979031293725595243158358382952983886355997636349740400831120969130382316907683874390096563223131858783987725833508081142053971945328421808016845002843316988399281375787602620317159915766246489987783437786050237056462205629210112320112324450378104407008150709917606435880960

/-- The bit of mask7 at position c is set. -/
def is7 (c : ℕ) : Prop := Nat.mod (Nat.shiftRight mask7 c) 2 = 1

/-- The bit of mask9 at position c is set. -/
def is9 (c : ℕ) : Prop := Nat.mod (Nat.shiftRight mask9 c) 2 = 1

instance : DecidablePred is7 := fun c =>
  inferInstanceAs (Decidable (Nat.mod (Nat.shiftRight mask7 c) 2 = 1))

instance : DecidablePred is9 := fun c =>
  inferInstanceAs (Decidable (Nat.mod (Nat.shiftRight mask9 c) 2 = 1))

def mask7_ok : ∀ a b c d : Fin 8, is7 (enc (mk a b c d)) → P7F (enc (mk a b c d)) := by
  decide +kernel

def mask9_ok : ∀ a b c d : Fin 8, is9 (enc (mk a b c d)) → P9F (enc (mk a b c d)) := by
  decide +kernel

theorem is7_imp (p q : ℕ) : is7 (mulF p q) → P7F (mulF p q) := by
  rw [mulF_eq]
  generalize dec p * dec q = z
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ := z
  exact mask7_ok a b c d

theorem is9_imp (p q : ℕ) : is9 (mulF p q) → P9F (mulF p q) := by
  rw [mulF_eq]
  generalize dec p * dec q = z
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ := z
  exact mask9_ok a b c d

/-! ### Finite checks (kernel computations over the 4096 matrices or over the lists) -/

theorem sqF_enc (z : M) : mulF (enc z) (enc z) = 513 ↔ z ^ 2 = 1 := by
  rw [L2, dec_enc', pow_two]

theorem cubeF_enc (z : M) : cubeF (enc z) = 513 ↔ z ^ 3 = 1 := by
  simp only [cubeF, L2, L1, dec_enc', pow_succ, pow_zero, one_mul, mul_assoc]

theorem fourF_enc (z : M) :
    mulF (mulF (enc z) (enc z)) (mulF (enc z) (enc z)) = 513 ↔ z ^ 4 = 1 := by
  simp only [L2, L1, dec_enc', pow_succ, pow_zero, one_mul, mul_assoc]

theorem sevF_enc (z : M) : sevF (enc z) = 513 ↔ z ^ 7 = 1 := by
  simp only [sevF, cubeF, L2, L1, dec_enc', pow_succ, pow_zero, one_mul, mul_assoc]

/-- Bit c is set exactly when c codes an involution. -/
def mask2 : ℕ :=
  121582867742295187530804952603179743298680681503627747627698784475802117385045883249153328226455153941943631415439569737950685709584715823213277474788321032468393867806829887624336419457793902031902783465732900260463110599924339432646438547953378820954201410488371059232753978784697888383401271469878784731575978415985897576747786312935284527529149123503123073408700786429920548989643351725583395852072465531229108672083672530371385915647530937036984579860926401537315659066345654442204226336988838778678911549575075775196398649523256249500985965114451965929297275143569434633916490730567104693654705318232237858539030492055844416876543302852099870612741360509404631216664382138493672794128429387792903565264049030348248730686518369149927900681513109070063140286319672464503834693889049131692203812366882290868464672547093772539763009123483138989262377446554826927996455968825595768896382134243266973894722707668592732024404554635094049684304371576826627450304331575641688746871640052318048026093838676785976099165889535885883455277172778733493991796630138346539509209040452593893270366902025845925444406339026851196913240205569127368876992541954723929764825468484397039695597857168747742862540523462571761094967749848858624

/-- The bit of mask2 at position c is set. -/
def is2 (c : ℕ) : Prop := Nat.mod (Nat.shiftRight mask2 c) 2 = 1

instance : DecidablePred is2 := fun c =>
  inferInstanceAs (Decidable (Nat.mod (Nat.shiftRight mask2 c) 2 = 1))

def mask2_ok : ∀ a b c d : Fin 8, is2 (enc (mk a b c d)) →
    (enc (mk a b c d)) ≠ 513 ∧ mulF (enc (mk a b c d)) (enc (mk a b c d)) = 513 := by
  decide +kernel

theorem is2_imp (p q : ℕ) :
    is2 (mulF p q) → dec p * dec q ≠ 1 ∧ dec p * dec q * (dec p * dec q) = 1 := by
  rw [mulF_eq]
  generalize dec p * dec q = z
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩ := z
  intro h
  obtain ⟨h1, h2⟩ := mask2_ok a b c d h
  rw [L2, dec_enc'] at h2
  exact ⟨fun e => h1 ((enc_eq_one _).mpr e), h2⟩

def F4 : ∀ a b c d : Fin 8, det (mk a b c d) = 1 →
    mulF (mulF (enc (mk a b c d)) (enc (mk a b c d))) (mulF (enc (mk a b c d)) (enc (mk a b c d))) = 513 →
    mulF (enc (mk a b c d)) (enc (mk a b c d)) = 513 := by
  decide +kernel

def K2 : ∀ a b c d : Fin 8, det (mk a b c d) = 1 → (enc (mk a b c d)) ≠ 513 →
    mulF (enc (mk a b c d)) (enc (mk a b c d)) = 513 → (enc (mk a b c d)) ∈ E2 := by
  decide +kernel

def K3 : ∀ a b c d : Fin 8, det (mk a b c d) = 1 → (enc (mk a b c d)) ≠ 513 →
    cubeF (enc (mk a b c d)) = 513 → (enc (mk a b c d)) ∈ E3 := by
  decide +kernel

def K7 : ∀ a b c d : Fin 8, det (mk a b c d) = 1 → (enc (mk a b c d)) ≠ 513 →
    sevF (enc (mk a b c d)) = 513 → (enc (mk a b c d)) ∈ E7 := by
  decide +kernel

def E2ok : ∀ n ∈ E2, det (dec n) = 1 ∧ dec n ≠ 1 ∧ (dec n) ^ 2 = 1 := by
  decide +kernel

/-- Part 0 of the check C12, with strict products. -/
def C12_0 : ∀ i ∈ E2_0, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 1 of the check C12, with strict products. -/
def C12_1 : ∀ i ∈ E2_1, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 2 of the check C12, with strict products. -/
def C12_2 : ∀ i ∈ E2_2, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 3 of the check C12, with strict products. -/
def C12_3 : ∀ i ∈ E2_3, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 4 of the check C12, with strict products. -/
def C12_4 : ∀ i ∈ E2_4, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 5 of the check C12, with strict products. -/
def C12_5 : ∀ i ∈ E2_5, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 6 of the check C12, with strict products. -/
def C12_6 : ∀ i ∈ E2_6, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 7 of the check C12, with strict products. -/
def C12_7 : ∀ i ∈ E2_7, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 8 of the check C12, with strict products. -/
def C12_8 : ∀ i ∈ E2_8, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 9 of the check C12, with strict products. -/
def C12_9 : ∀ i ∈ E2_9, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Part 10 of the check C12, with strict products. -/
def C12_10 : ∀ i ∈ E2_10, ∀ j ∈ E2, ∀ k ∈ E3, i < j → mulF (mulF i j) (mulF i j) = 513 →
    (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
  decide +kernel

/-- Two different commuting involutions u, v and an element y of order 3: some word has order 7
and some word has order 9. -/
theorem C12 : ∀ i ∈ E2, ∀ j ∈ E2, ∀ k ∈ E3, i < j → (dec i * dec j) ^ 2 = 1 →
    ((dec i * dec k ≠ 1 ∧ (dec i * dec k) ^ 7 = 1) ∨
      (dec j * dec k ≠ 1 ∧ (dec j * dec k) ^ 7 = 1) ∨
      (dec i * dec j * dec k ≠ 1 ∧ (dec i * dec j * dec k) ^ 7 = 1)) ∧
    (((dec i * dec k) ^ 3 ≠ 1 ∧ (dec i * dec k) ^ 9 = 1) ∨
      ((dec j * dec k) ^ 3 ≠ 1 ∧ (dec j * dec k) ^ 9 = 1) ∨
      ((dec i * dec j * dec k) ^ 3 ≠ 1 ∧ (dec i * dec j * dec k) ^ 9 = 1) ∨
      ((dec i * dec k * dec j * dec k) ^ 3 ≠ 1 ∧ (dec i * dec k * dec j * dec k) ^ 9 = 1)) := by
  intro i hi j hj k hk hne hc
  have hc' : mulF (mulF i j) (mulF i j) = 513 := by
    rw [L2, L1, ← pow_two]; exact hc
  have key : (is7 (mulF (i) k) ∨
      is7 (mulF (j) k) ∨
      is7 (mulF (mulF (i) j) k)) ∧
    (is9 (mulF (i) k) ∨
      is9 (mulF (j) k) ∨
      is9 (mulF (mulF (i) j) k) ∨
      is9 (mulF (mulF (mulF (i) k) j) k)) := by
    simp only [E2, List.mem_append, or_assoc] at hi
    rcases hi with h | h | h | h | h | h | h | h | h | h | h
    · exact C12_0 i h j hj k hk hne hc'
    · exact C12_1 i h j hj k hk hne hc'
    · exact C12_2 i h j hj k hk hne hc'
    · exact C12_3 i h j hj k hk hne hc'
    · exact C12_4 i h j hj k hk hne hc'
    · exact C12_5 i h j hj k hk hne hc'
    · exact C12_6 i h j hj k hk hne hc'
    · exact C12_7 i h j hj k hk hne hc'
    · exact C12_8 i h j hj k hk hne hc'
    · exact C12_9 i h j hj k hk hne hc'
    · exact C12_10 i h j hj k hk hne hc'
  have key2 : (P7F (mulF (i) k) ∨
      P7F (mulF (j) k) ∨
      P7F (mulF (mulF (i) j) k)) ∧
    (P9F (mulF (i) k) ∨
      P9F (mulF (j) k) ∨
      P9F (mulF (mulF (i) j) k) ∨
      P9F (mulF (mulF (mulF (i) k) j) k)) :=
    ⟨(Or.imp (is7_imp _ _) (Or.imp (is7_imp _ _) (is7_imp _ _))) key.1,
      (Or.imp (is9_imp _ _) (Or.imp (is9_imp _ _) (Or.imp (is9_imp _ _) (is9_imp _ _)))) key.2⟩
  simpa only [P7F_iff, P9F_iff, L1] using key2

/-- Part 0 of the check C42, with strict products. -/
def C42_0 : ∀ i ∈ E7_0, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- Part 1 of the check C42, with strict products. -/
def C42_1 : ∀ i ∈ E7_1, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- Part 2 of the check C42, with strict products. -/
def C42_2 : ∀ i ∈ E7_2, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- Part 3 of the check C42, with strict products. -/
def C42_3 : ∀ i ∈ E7_3, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- Part 4 of the check C42, with strict products. -/
def C42_4 : ∀ i ∈ E7_4, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- Part 5 of the check C42, with strict products. -/
def C42_5 : ∀ i ∈ E7_5, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- Part 6 of the check C42, with strict products. -/
def C42_6 : ∀ i ∈ E7_6, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- Part 7 of the check C42, with strict products. -/
def C42_7 : ∀ i ∈ E7_7, ∀ k ∈ E3,
    is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
  decide +kernel

/-- An element x of order 7 and an element y of order 3: some word has order 9. -/
theorem C42 : ∀ i ∈ E7, ∀ k ∈ E3,
    ((dec i * dec i * dec k * dec i * dec k) ^ 3 ≠ 1 ∧ (dec i * dec i * dec k * dec i * dec k) ^ 9 = 1) ∨
      ((dec i * dec k * dec k) ^ 3 ≠ 1 ∧ (dec i * dec k * dec k) ^ 9 = 1) ∨
      ((dec i * dec k) ^ 3 ≠ 1 ∧ (dec i * dec k) ^ 9 = 1) ∨
      ((dec i * dec i * dec k * dec k) ^ 3 ≠ 1 ∧ (dec i * dec i * dec k * dec k) ^ 9 = 1) := by
  intro i hi k hk
  have key : is9 (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      is9 (mulF (mulF (i) k) k) ∨
      is9 (mulF (i) k) ∨
      is9 (mulF (mulF (mulF (i) i) k) k) := by
    simp only [E7, List.mem_append, or_assoc] at hi
    rcases hi with h | h | h | h | h | h | h | h
    · exact C42_0 i h k hk
    · exact C42_1 i h k hk
    · exact C42_2 i h k hk
    · exact C42_3 i h k hk
    · exact C42_4 i h k hk
    · exact C42_5 i h k hk
    · exact C42_6 i h k hk
    · exact C42_7 i h k hk
  have key2 : P9F (mulF (mulF (mulF (mulF (i) i) k) i) k) ∨
      P9F (mulF (mulF (i) k) k) ∨
      P9F (mulF (i) k) ∨
      P9F (mulF (mulF (mulF (i) i) k) k) :=
    (Or.imp (is9_imp _ _) (Or.imp (is9_imp _ _) (Or.imp (is9_imp _ _) (is9_imp _ _)))) key
  simpa only [P9F_iff, L1] using key2

/-- Part 0 of the check S1, with strict products. -/
def S1_0 : ∀ b c d : Fin 8, det (mk 0 b c d) = 1 → mk 0 b c d ≠ 1 →
    mulF (enc (mk 0 b c d)) (enc (mk 0 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 0 b c d)) (mulF (mulF n (enc (mk 0 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 0 b c d)) (mulF (mulF n (enc (mk 0 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 0 b c d)) (mulF (mulF n (enc (mk 0 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 0 b c d)) (mulF (mulF n (enc (mk 0 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 0 b c d)) (mulF (mulF n (enc (mk 0 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 0 b c d)) (mulF (mulF n (enc (mk 0 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Part 1 of the check S1, with strict products. -/
def S1_1 : ∀ b c d : Fin 8, det (mk 1 b c d) = 1 → mk 1 b c d ≠ 1 →
    mulF (enc (mk 1 b c d)) (enc (mk 1 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 1 b c d)) (mulF (mulF n (enc (mk 1 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 1 b c d)) (mulF (mulF n (enc (mk 1 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 1 b c d)) (mulF (mulF n (enc (mk 1 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 1 b c d)) (mulF (mulF n (enc (mk 1 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 1 b c d)) (mulF (mulF n (enc (mk 1 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 1 b c d)) (mulF (mulF n (enc (mk 1 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Part 2 of the check S1, with strict products. -/
def S1_2 : ∀ b c d : Fin 8, det (mk 2 b c d) = 1 → mk 2 b c d ≠ 1 →
    mulF (enc (mk 2 b c d)) (enc (mk 2 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 2 b c d)) (mulF (mulF n (enc (mk 2 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 2 b c d)) (mulF (mulF n (enc (mk 2 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 2 b c d)) (mulF (mulF n (enc (mk 2 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 2 b c d)) (mulF (mulF n (enc (mk 2 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 2 b c d)) (mulF (mulF n (enc (mk 2 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 2 b c d)) (mulF (mulF n (enc (mk 2 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Part 3 of the check S1, with strict products. -/
def S1_3 : ∀ b c d : Fin 8, det (mk 3 b c d) = 1 → mk 3 b c d ≠ 1 →
    mulF (enc (mk 3 b c d)) (enc (mk 3 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 3 b c d)) (mulF (mulF n (enc (mk 3 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 3 b c d)) (mulF (mulF n (enc (mk 3 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 3 b c d)) (mulF (mulF n (enc (mk 3 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 3 b c d)) (mulF (mulF n (enc (mk 3 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 3 b c d)) (mulF (mulF n (enc (mk 3 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 3 b c d)) (mulF (mulF n (enc (mk 3 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Part 4 of the check S1, with strict products. -/
def S1_4 : ∀ b c d : Fin 8, det (mk 4 b c d) = 1 → mk 4 b c d ≠ 1 →
    mulF (enc (mk 4 b c d)) (enc (mk 4 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 4 b c d)) (mulF (mulF n (enc (mk 4 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 4 b c d)) (mulF (mulF n (enc (mk 4 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 4 b c d)) (mulF (mulF n (enc (mk 4 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 4 b c d)) (mulF (mulF n (enc (mk 4 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 4 b c d)) (mulF (mulF n (enc (mk 4 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 4 b c d)) (mulF (mulF n (enc (mk 4 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Part 5 of the check S1, with strict products. -/
def S1_5 : ∀ b c d : Fin 8, det (mk 5 b c d) = 1 → mk 5 b c d ≠ 1 →
    mulF (enc (mk 5 b c d)) (enc (mk 5 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 5 b c d)) (mulF (mulF n (enc (mk 5 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 5 b c d)) (mulF (mulF n (enc (mk 5 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 5 b c d)) (mulF (mulF n (enc (mk 5 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 5 b c d)) (mulF (mulF n (enc (mk 5 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 5 b c d)) (mulF (mulF n (enc (mk 5 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 5 b c d)) (mulF (mulF n (enc (mk 5 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Part 6 of the check S1, with strict products. -/
def S1_6 : ∀ b c d : Fin 8, det (mk 6 b c d) = 1 → mk 6 b c d ≠ 1 →
    mulF (enc (mk 6 b c d)) (enc (mk 6 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 6 b c d)) (mulF (mulF n (enc (mk 6 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 6 b c d)) (mulF (mulF n (enc (mk 6 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 6 b c d)) (mulF (mulF n (enc (mk 6 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 6 b c d)) (mulF (mulF n (enc (mk 6 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 6 b c d)) (mulF (mulF n (enc (mk 6 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 6 b c d)) (mulF (mulF n (enc (mk 6 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Part 7 of the check S1, with strict products. -/
def S1_7 : ∀ b c d : Fin 8, det (mk 7 b c d) = 1 → mk 7 b c d ≠ 1 →
    mulF (enc (mk 7 b c d)) (enc (mk 7 b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk 7 b c d)) (mulF (mulF n (enc (mk 7 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 7 b c d)) (mulF (mulF n (enc (mk 7 b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk 7 b c d)) (mulF (mulF n (enc (mk 7 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 7 b c d)) (mulF (mulF n (enc (mk 7 b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk 7 b c d)) (mulF (mulF n (enc (mk 7 b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk 7 b c d)) (mulF (mulF n (enc (mk 7 b c d))) (adjF n)))) (adjF m))) = 513 := by
  decide +kernel

/-- Every nontrivial element x is an involution, or a product of four conjugates of x is one:
with t = x * (h x h⁻¹), the element t * (k t k⁻¹) is an involution for some h, k in a short list. -/
theorem S1 : ∀ a b c d : Fin 8, det (mk a b c d) = 1 → mk a b c d ≠ 1 →
    mk a b c d * mk a b c d = 1 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mk a b c d * (dec n * mk a b c d * adj (dec n))) *
        (dec m * (mk a b c d * (dec n * mk a b c d * adj (dec n))) * adj (dec m)) ≠ 1 ∧
      ((mk a b c d * (dec n * mk a b c d * adj (dec n))) *
        (dec m * (mk a b c d * (dec n * mk a b c d * adj (dec n))) * adj (dec m))) * ((mk a b c d * (dec n * mk a b c d * adj (dec n))) *
        (dec m * (mk a b c d * (dec n * mk a b c d * adj (dec n))) * adj (dec m))) = 1 := by
  intro a b c d
  have key : det (mk a b c d) = 1 → mk a b c d ≠ 1 →
    mulF (enc (mk a b c d)) (enc (mk a b c d)) = 513 ∨ ∃ n ∈ ES, ∃ m ∈ ES, det (dec n) = 1 ∧ det (dec m) = 1 ∧
      (mulF (mulF (enc (mk a b c d)) (mulF (mulF n (enc (mk a b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk a b c d)) (mulF (mulF n (enc (mk a b c d))) (adjF n)))) (adjF m))) ≠ 513 ∧
      mulF (mulF (mulF (enc (mk a b c d)) (mulF (mulF n (enc (mk a b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk a b c d)) (mulF (mulF n (enc (mk a b c d))) (adjF n)))) (adjF m)))
        (mulF (mulF (enc (mk a b c d)) (mulF (mulF n (enc (mk a b c d))) (adjF n)))
        (mulF (mulF m (mulF (enc (mk a b c d)) (mulF (mulF n (enc (mk a b c d))) (adjF n)))) (adjF m))) = 513 := by
    obtain ⟨a, ha⟩ := a
    interval_cases a
    · exact S1_0 b c d
    · exact S1_1 b c d
    · exact S1_2 b c d
    · exact S1_3 b c d
    · exact S1_4 b c d
    · exact S1_5 b c d
    · exact S1_6 b c d
    · exact S1_7 b c d
  simpa only [L2, L1, L3, dec_enc', ne_eq] using key

/-- All involutions are conjugate to the first one. -/
def S2 : ∀ n ∈ E2, ∃ m ∈ EG, det (dec m) = 1 ∧ mulF (mulF m 72) (adjF m) = n := by
  decide +kernel

/-- Every nontrivial element is a product of two involutions. -/
def S3 : ∀ a b c d : Fin 8, det (mk a b c d) = 1 → (enc (mk a b c d)) ≠ 513 →
    ∃ n ∈ E2, is2 (mulF n (enc (mk a b c d))) := by
  decide +kernel

/-! ### The group -/

theorem ext_one {g : G} (h : g.1 = 1) : g = 1 := Subtype.ext h

theorem ne_one {g : G} (h : g ≠ 1) : g.1 ≠ 1 := fun e => h (Subtype.ext e)

theorem pow_coe {g : G} {n : ℕ} (h : g ^ n = 1) : g.1 ^ n = 1 := by
  rw [← coe_pow, h]; rfl

theorem ord_prime (p : ℕ) [Fact p.Prime] (g : G) (h1 : g.1 ≠ 1) (h : g.1 ^ p = 1) :
    orderOf g = p :=
  orderOf_eq_prime (Subtype.ext (by rw [coe_pow]; exact h)) (fun e => h1 (by rw [e]; rfl))

theorem ord9 (g : G) (h : g.1 ^ 3 ≠ 1 ∧ g.1 ^ 9 = 1) : orderOf g = 9 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have := orderOf_eq_prime_pow (p := 3) (n := 1) (x := g)
    (fun e => h.1 (by rw [pow_one] at e; exact pow_coe e))
    (Subtype.ext (by rw [coe_pow]; exact h.2))
  simpa using this

theorem ord7 (g : G) (h : g.1 ≠ 1 ∧ g.1 ^ 7 = 1) : orderOf g = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ord_prime 7 g h.1 h.2

theorem dvd_of_mem (H : Subgroup G) {w : G} (hw : w ∈ H) {n : ℕ} (h : orderOf w = n) :
    n ∣ Nat.card H := h ▸ H.orderOf_dvd_natCard hw

theorem G_F4 (g : G) (h : g ^ 4 = 1) : g ^ 2 = 1 := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hg⟩ := g
  have h4 : (mk a b c d) ^ 4 = 1 := pow_coe h
  have h2 := (sqF_enc _).mp (F4 a b c d hg ((fourF_enc _).mpr h4))
  exact Subtype.ext ((coe_pow _ 2).trans h2)

theorem G_K2 (g : G) (h1 : g ≠ 1) (h : g ^ 2 = 1) : ∃ n ∈ E2, g.1 = dec n := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hg⟩ := g
  have hx1 : mk a b c d ≠ 1 := ne_one h1
  have hx : (mk a b c d) ^ 2 = 1 := pow_coe h
  exact ⟨enc (mk a b c d), K2 a b c d hg (fun e => hx1 ((enc_eq_one _).mp e))
    ((sqF_enc _).mpr hx), (dec_enc' _).symm⟩

theorem G_K3 (g : G) (h1 : g ≠ 1) (h : g ^ 3 = 1) : ∃ n ∈ E3, g.1 = dec n := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hg⟩ := g
  have hx1 : mk a b c d ≠ 1 := ne_one h1
  have hx : (mk a b c d) ^ 3 = 1 := pow_coe h
  exact ⟨enc (mk a b c d), K3 a b c d hg (fun e => hx1 ((enc_eq_one _).mp e))
    ((cubeF_enc _).mpr hx), (dec_enc' _).symm⟩

theorem G_K7 (g : G) (h1 : g ≠ 1) (h : g ^ 7 = 1) : ∃ n ∈ E7, g.1 = dec n := by
  obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hg⟩ := g
  have hx1 : mk a b c d ≠ 1 := ne_one h1
  have hx : (mk a b c d) ^ 7 = 1 := pow_coe h
  exact ⟨enc (mk a b c d), K7 a b c d hg (fun e => hx1 ((enc_eq_one _).mp e))
    ((sevF_enc _).mpr hx), (dec_enc' _).symm⟩

instance : Fintype F8 := Fintype.ofEquiv (Fin 8) ⟨F8.mk, F8.v, fun _ => rfl, fun _ => rfl⟩

instance : Fintype M := Fintype.ofEquiv (F8 × F8 × F8 × F8)
  ⟨fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩, fun x => (x.a, x.b, x.c, x.d), fun _ => rfl,
    fun _ => rfl⟩

instance : Finite G := Subtype.finite

/-- An element of order 7 and an element of order 3 in a subgroup force 9 to divide its order. -/
theorem case42 (H : Subgroup G) (x y : G) (hx : x ∈ H) (hy : y ∈ H) (hx1 : x ≠ 1)
    (hx7 : x ^ 7 = 1) (hy1 : y ≠ 1) (hy3 : y ^ 3 = 1) : 9 ∣ Nat.card H := by
  obtain ⟨i, hi, ei⟩ := G_K7 x hx1 hx7
  obtain ⟨k, hk, ek⟩ := G_K3 y hy1 hy3
  have h := C42 i hi k hk
  rw [← ei, ← ek] at h
  rcases h with h | h | h | h
  · exact dvd_of_mem H (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem hx hx) hy) hx) hy) (ord9 (x * x * y * x * y) h)
  · exact dvd_of_mem H (H.mul_mem (H.mul_mem hx hy) hy) (ord9 (x * y * y) h)
  · exact dvd_of_mem H (H.mul_mem hx hy) (ord9 (x * y) h)
  · exact dvd_of_mem H (H.mul_mem (H.mul_mem (H.mul_mem hx hx) hy) hy) (ord9 (x * x * y * y) h)

/-- Two different commuting involutions and an element of order 3 in a subgroup force 7 and 9
to divide its order; here the codes of the involutions are given and are in increasing order. -/
theorem case12_aux (H : Subgroup G) (u v y : G) (hu : u ∈ H) (hv : v ∈ H) (hy : y ∈ H)
    (i j k : ℕ) (hi : i ∈ E2) (hj : j ∈ E2) (hk : k ∈ E3) (ei : u.1 = dec i) (ej : v.1 = dec j)
    (ek : y.1 = dec k) (hlt : i < j) (hc : (u * v) ^ 2 = 1) :
    7 ∣ Nat.card H ∧ 9 ∣ Nat.card H := by
  have h := C12 i hi j hj k hk hlt (by rw [← ei, ← ej]; exact pow_coe hc)
  rw [← ei, ← ej, ← ek] at h
  obtain ⟨h7, h9⟩ := h
  constructor
  · rcases h7 with h | h | h
    · exact dvd_of_mem H (H.mul_mem hu hy) (ord7 (u * y) h)
    · exact dvd_of_mem H (H.mul_mem hv hy) (ord7 (v * y) h)
    · exact dvd_of_mem H (H.mul_mem (H.mul_mem hu hv) hy) (ord7 (u * v * y) h)
  · rcases h9 with h | h | h | h
    · exact dvd_of_mem H (H.mul_mem hu hy) (ord9 (u * y) h)
    · exact dvd_of_mem H (H.mul_mem hv hy) (ord9 (v * y) h)
    · exact dvd_of_mem H (H.mul_mem (H.mul_mem hu hv) hy) (ord9 (u * v * y) h)
    · exact dvd_of_mem H (H.mul_mem (H.mul_mem (H.mul_mem hu hy) hv) hy) (ord9 (u * y * v * y) h)

/-- Two different commuting involutions and an element of order 3 in a subgroup force 7 and 9
to divide its order. -/
theorem case12 (H : Subgroup G) (u v y : G) (hu : u ∈ H) (hv : v ∈ H) (hy : y ∈ H)
    (hu1 : u ≠ 1) (hu2 : u ^ 2 = 1) (hv1 : v ≠ 1) (hv2 : v ^ 2 = 1) (huv : u ≠ v)
    (hc : (u * v) ^ 2 = 1) (hy1 : y ≠ 1) (hy3 : y ^ 3 = 1) :
    7 ∣ Nat.card H ∧ 9 ∣ Nat.card H := by
  obtain ⟨i, hi, ei⟩ := G_K2 u hu1 hu2
  obtain ⟨j, hj, ej⟩ := G_K2 v hv1 hv2
  obtain ⟨k, hk, ek⟩ := G_K3 y hy1 hy3
  have hne : i ≠ j := fun e => huv (Subtype.ext (by rw [ei, ej, e]))
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact case12_aux H u v y hu hv hy i j k hi hj hk ei ej ek hlt hc
  · have hvu : v * u = (u * v)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]
      have e1 : v * u * (u * v) = v * (u ^ 2) * v := by rw [pow_two]; simp only [mul_assoc]
      rw [e1, hu2, mul_one, ← pow_two, hv2]
    have hc' : (v * u) ^ 2 = 1 := by rw [hvu, inv_pow, hc, inv_one]
    exact case12_aux H v u y hv hu hy j i k hj hi hk ej ei ek hlt hc'

instance : Fintype G := Subtype.fintype _

theorem card_G : Nat.card G = 504 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-! ### Simplicity -/

def u0 : G := ⟨dec 72, by decide +kernel⟩

theorem conj_u0 (w : G) (h1 : w ≠ 1) (h2 : w ^ 2 = 1) : ∃ s : G, s * u0 * s⁻¹ = w := by
  obtain ⟨n, hn, en⟩ := G_K2 w h1 h2
  obtain ⟨m, -, hm, e⟩ := S2 n hn
  have e' : dec m * dec 72 * adj (dec m) = dec n := by rw [← e, L1, L1, L3]
  exact ⟨⟨dec m, hm⟩, Subtype.ext (e'.trans en.symm)⟩

theorem normal_top (N : Subgroup G) [hN : N.Normal] (g : G) (hg : g ∈ N) (hg1 : g ≠ 1) :
    N = ⊤ := by
  -- an involution in N
  have ht : ∃ t ∈ N, t ≠ 1 ∧ t ^ 2 = 1 := by
    obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hdet⟩ := g
    rcases S1 a b c d hdet (ne_one hg1) with h | ⟨n, -, m, -, hn, hm, h1, h2⟩
    · exact ⟨_, hg, hg1, Subtype.ext ((coe_pow _ 2).trans ((pow_two _).trans h))⟩
    · let g : G := ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hdet⟩
      let s : G := ⟨dec n, hn⟩
      let r : G := ⟨dec m, hm⟩
      have ht1 : g * (s * g * s⁻¹) ∈ N := N.mul_mem hg (hN.conj_mem _ hg s)
      refine ⟨g * (s * g * s⁻¹) * (r * (g * (s * g * s⁻¹)) * r⁻¹),
        N.mul_mem ht1 (hN.conj_mem _ ht1 r), ?_, ?_⟩
      · exact fun e => h1 (congrArg Subtype.val e)
      · exact Subtype.ext ((coe_pow _ 2).trans ((pow_two _).trans h2))
  obtain ⟨t, ht, ht1, ht2⟩ := ht
  have hu0 : u0 ∈ N := by
    obtain ⟨s, hs⟩ := conj_u0 t ht1 ht2
    have := hN.conj_mem t ht s⁻¹
    rw [← hs] at this
    simpa [mul_assoc] using this
  have hinv : ∀ w : G, w ≠ 1 → w ^ 2 = 1 → w ∈ N := by
    intro w h1 h2
    obtain ⟨s, hs⟩ := conj_u0 w h1 h2
    rw [← hs]
    exact hN.conj_mem u0 hu0 s
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 1
  · rw [hx]; exact N.one_mem
  obtain ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hdet⟩ := x
  have hx1 : mk a b c d ≠ 1 := ne_one hx
  obtain ⟨n, hn, h12⟩ := S3 a b c d hdet (fun e => hx1 ((enc_eq_one _).mp e))
  obtain ⟨h1, h2⟩ := is2_imp _ _ h12
  rw [dec_enc'] at h1 h2
  obtain ⟨hd, hn1, hn2⟩ := E2ok n hn
  let x : G := ⟨⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩⟩, hdet⟩
  let s : G := ⟨dec n, hd⟩
  have hs : s ∈ N := hinv s (fun e => hn1 (congrArg Subtype.val e))
    (Subtype.ext ((coe_pow _ 2).trans hn2))
  have hsx : s * x ∈ N := hinv (s * x) (fun e => h1 (congrArg Subtype.val e))
    (Subtype.ext ((coe_pow _ 2).trans ((pow_two _).trans h2)))
  have : x = s⁻¹ * (s * x) := by group
  show x ∈ N
  rw [this]
  exact N.mul_mem (N.inv_mem hs) hsx

instance : IsSimpleGroup G where
  exists_pair_ne := ⟨u0, 1, fun e => by
    have := congrArg Subtype.val e
    revert this
    decide +kernel⟩
  eq_bot_or_eq_top_of_normal N hN := by
    by_cases h : N = ⊥
    · exact Or.inl h
    · obtain ⟨⟨g, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp h
      exact Or.inr (normal_top N g hg (fun e => hg1 (Subtype.ext e)))

/-- A subgroup whose order is divisible by 126 is the whole group. -/
theorem top_of_126 (H : Subgroup G) (h : 126 ∣ Nat.card H) : H = ⊤ := by
  by_contra hne
  have hidx : H.index ∣ 4 := by
    obtain ⟨k, hk⟩ := h
    have := H.index_mul_card
    rw [card_G, hk] at this
    have h2 : 126 * (H.index * k) = 504 := by rw [← this]; ring
    exact ⟨k, by omega⟩
  have hle : H.index ≤ 4 := Nat.le_of_dvd (by norm_num) hidx
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore inferInstance with hb | ht
  · have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
      rw [← MonoidHom.ker_eq_bot_iff, ← Subgroup.normalCore_eq_ker, hb]
    have hdvd := Subgroup.card_dvd_of_injective _ hinj
    rw [card_G, Nat.card_perm] at hdvd
    have h24 : (Nat.card (G ⧸ H)).factorial ∣ Nat.factorial 4 :=
      Nat.factorial_dvd_factorial hle
    have := dvd_trans hdvd h24
    norm_num [Nat.factorial] at this
  · exact hne (top_le_iff.mp (ht ▸ H.normalCore_le))

theorem no_12 (H : Subgroup G) (h : 12 ∣ Nat.card H) : H = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) 2 (n := 2)
    (dvd_trans (by norm_num) h)
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp
    (by rw [← Nat.card_eq_fintype_card, hK]; norm_num : 2 < Fintype.card K)
  have hexp : ∀ k : K, ((k : H) : G) ^ 2 = 1 := by
    intro k
    apply G_F4
    have : k ^ 4 = 1 := by
      have := pow_card_eq_one' (x := k)
      rwa [hK] at this
    have := congrArg (fun z : K => ((z : H) : G)) this
    simpa using this
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (dvd_trans (by norm_num) h)
  have hy3 : (y : G) ^ 3 = 1 := by
    have := pow_orderOf_eq_one y
    rw [hy] at this
    have := congrArg (fun z : H => (z : G)) this
    simpa using this
  have hy1 : (y : G) ≠ 1 := by
    intro e
    have : y = 1 := Subtype.ext e
    rw [this, orderOf_one] at hy
    norm_num at hy
  have key := case12 H (((a⁻¹ * b : K) : H) : G) (((a⁻¹ * c : K) : H) : G) (y : G)
    (SetLike.coe_mem _) (SetLike.coe_mem _) y.2
    (fun e => hab (by
      have e1 : (a⁻¹ * b : K) = 1 := Subtype.ext (Subtype.ext e)
      exact (inv_mul_eq_one.mp e1)))
    (hexp _)
    (fun e => hac (by
      have e1 : (a⁻¹ * c : K) = 1 := Subtype.ext (Subtype.ext e)
      exact (inv_mul_eq_one.mp e1)))
    (hexp _)
    (fun e => hbc (by
      have e1 : (a⁻¹ * b : K) = a⁻¹ * c := Subtype.ext (Subtype.ext e)
      exact mul_left_cancel e1))
    (by
      have := hexp (a⁻¹ * b * (a⁻¹ * c))
      simpa using this)
    hy1 hy3
  apply top_of_126
  have h2 : 2 ∣ Nat.card H := dvd_trans (by norm_num) h
  have h63 : 63 ∣ Nat.card H := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) key.1 key.2
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h2 h63

theorem no_42 (H : Subgroup G) (h : 42 ∣ Nat.card H) : H = ⊤ := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 7 (dvd_trans (by norm_num) h)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := H) 3 (dvd_trans (by norm_num) h)
  have hx7 : (x : G) ^ 7 = 1 := by
    have := pow_orderOf_eq_one x
    rw [hx] at this
    have := congrArg (fun z : H => (z : G)) this
    simpa using this
  have hx1 : (x : G) ≠ 1 := by
    intro e
    have : x = 1 := Subtype.ext e
    rw [this, orderOf_one] at hx
    norm_num at hx
  have hy3 : (y : G) ^ 3 = 1 := by
    have := pow_orderOf_eq_one y
    rw [hy] at this
    have := congrArg (fun z : H => (z : G)) this
    simpa using this
  have hy1 : (y : G) ≠ 1 := by
    intro e
    have : y = 1 := Subtype.ext e
    rw [this, orderOf_one] at hy
    norm_num at hy
  have h9 := case42 H x y x.2 y.2 hx1 hx7 hy1 hy3
  apply top_of_126
  have h14 : 14 ∣ Nat.card H := dvd_trans (by norm_num) h
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h14 h9

end OMA.P384382

open OMA.P384382 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384382.main) := by
  intro hmain
  obtain ⟨H, hH, hd⟩ := hmain G 12 42 (by rw [card_G])
  have hic := H.index_mul_card
  rw [card_G] at hic
  rcases hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact hH (no_42 H ⟨k, by
      have h0 : H.index ≠ 0 := by rintro e; rw [e] at hic; omega
      have : H.index * Nat.card H = H.index * (42 * k) := by
        rw [hic, show H.index * (42 * k) = 42 * (H.index * k) by ring, ← hk]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) this⟩)
  · exact hH (no_12 H ⟨k, by
      have h0 : H.index ≠ 0 := by rintro e; rw [e] at hic; omega
      have : H.index * Nat.card H = H.index * (12 * k) := by
        rw [hic, show H.index * (12 * k) = 12 * (H.index * k) by ring, ← hk]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) this⟩)
