import OMAReductions.R_oeis_a003185_R1

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups
open OnePoint

namespace Gamma0Cusps96

/-!
Left cosets are distinguished by the projective direction of the first
column modulo 96. The representatives are ordered by the 48 directions modulo
32 and the 4 directions modulo 3. Each listed matrix has determinant one.
-/

private structure Entries where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

private def representatives : Array Entries :=
  #[⟨1, 0, 0, 1⟩, ⟨1, 0, -32, 1⟩, ⟨1, 0, 32, 1⟩,
    ⟨33, -1, -32, 1⟩, ⟨1, 0, 33, 1⟩, ⟨1, -1, 1, 0⟩,
    ⟨1, 0, -31, 1⟩, ⟨33, -1, 1, 0⟩, ⟨1, 0, -30, 1⟩,
    ⟨1, 0, 34, 1⟩, ⟨1, 0, 2, 1⟩, ⟨33, -1, 34, -1⟩,
    ⟨1, 0, 3, 1⟩, ⟨1, 0, -29, 1⟩, ⟨1, 0, 35, 1⟩,
    ⟨33, 8, -29, -7⟩, ⟨1, 0, 36, 1⟩, ⟨1, 0, 4, 1⟩,
    ⟨1, 0, -28, 1⟩, ⟨33, 8, 4, 1⟩, ⟨1, 0, -27, 1⟩,
    ⟨1, 0, 37, 1⟩, ⟨1, 0, 5, 1⟩, ⟨33, 8, 37, 9⟩,
    ⟨1, 0, 6, 1⟩, ⟨1, 0, -26, 1⟩, ⟨1, 0, 38, 1⟩,
    ⟨33, 14, -26, -11⟩, ⟨1, 0, 39, 1⟩, ⟨1, 0, 7, 1⟩,
    ⟨1, 0, -25, 1⟩, ⟨33, 14, 7, 3⟩, ⟨1, 0, -24, 1⟩,
    ⟨1, 0, 40, 1⟩, ⟨1, 0, 8, 1⟩, ⟨33, 14, 40, 17⟩,
    ⟨1, 0, 9, 1⟩, ⟨1, 0, -23, 1⟩, ⟨1, 0, 41, 1⟩,
    ⟨33, -10, -23, 7⟩, ⟨1, 0, 42, 1⟩, ⟨1, 0, 10, 1⟩,
    ⟨1, 0, -22, 1⟩, ⟨33, -10, 10, -3⟩, ⟨1, 0, -21, 1⟩,
    ⟨1, 0, 43, 1⟩, ⟨1, 0, 11, 1⟩, ⟨33, -10, 43, -13⟩,
    ⟨1, 0, 12, 1⟩, ⟨1, 0, -20, 1⟩, ⟨1, 0, 44, 1⟩,
    ⟨33, 5, -20, -3⟩, ⟨1, 0, 45, 1⟩, ⟨1, 0, 13, 1⟩,
    ⟨1, 0, -19, 1⟩, ⟨33, 5, 13, 2⟩, ⟨1, 0, -18, 1⟩,
    ⟨1, 0, 46, 1⟩, ⟨1, 0, 14, 1⟩, ⟨33, 5, 46, 7⟩,
    ⟨1, 0, 15, 1⟩, ⟨1, 0, -17, 1⟩, ⟨1, 0, 47, 1⟩,
    ⟨33, 2, -17, -1⟩, ⟨1, 0, -48, 1⟩, ⟨1, 0, 16, 1⟩,
    ⟨1, 0, -16, 1⟩, ⟨33, 2, 16, 1⟩, ⟨1, 0, -15, 1⟩,
    ⟨1, 0, -47, 1⟩, ⟨1, 0, 17, 1⟩, ⟨33, -7, -47, 10⟩,
    ⟨1, 0, 18, 1⟩, ⟨1, 0, -14, 1⟩, ⟨1, 0, -46, 1⟩,
    ⟨33, -7, -14, 3⟩, ⟨1, 0, -45, 1⟩, ⟨1, 0, 19, 1⟩,
    ⟨1, 0, -13, 1⟩, ⟨33, -7, 19, -4⟩, ⟨1, 0, -12, 1⟩,
    ⟨1, 0, -44, 1⟩, ⟨1, 0, 20, 1⟩, ⟨33, -7, 52, -11⟩,
    ⟨1, 0, 21, 1⟩, ⟨1, 0, -11, 1⟩, ⟨1, 0, -43, 1⟩,
    ⟨-63, 23, -11, 4⟩, ⟨1, 0, -42, 1⟩, ⟨1, 0, 22, 1⟩,
    ⟨1, 0, -10, 1⟩, ⟨-63, 20, 22, -7⟩, ⟨1, 0, -9, 1⟩,
    ⟨1, 0, -41, 1⟩, ⟨1, 0, 23, 1⟩, ⟨33, -4, -41, 5⟩,
    ⟨1, 0, 24, 1⟩, ⟨1, 0, -8, 1⟩, ⟨1, 0, -40, 1⟩,
    ⟨33, -4, -8, 1⟩, ⟨1, 0, -39, 1⟩, ⟨1, 0, 25, 1⟩,
    ⟨1, 0, -7, 1⟩, ⟨33, -4, 25, -3⟩, ⟨1, 0, -6, 1⟩,
    ⟨1, 0, -38, 1⟩, ⟨1, 0, 26, 1⟩, ⟨33, -13, -38, 15⟩,
    ⟨1, 0, 27, 1⟩, ⟨1, 0, -5, 1⟩, ⟨1, 0, -37, 1⟩,
    ⟨33, -13, -5, 2⟩, ⟨1, 0, -36, 1⟩, ⟨1, 0, 28, 1⟩,
    ⟨1, 0, -4, 1⟩, ⟨33, -13, 28, -11⟩, ⟨1, 0, -3, 1⟩,
    ⟨1, 0, -35, 1⟩, ⟨1, 0, 29, 1⟩, ⟨33, -16, -35, 17⟩,
    ⟨1, 0, 30, 1⟩, ⟨1, 1, -2, -1⟩, ⟨1, 0, -34, 1⟩,
    ⟨33, 17, -2, -1⟩, ⟨1, 0, -33, 1⟩, ⟨1, 0, 31, 1⟩,
    ⟨1, 1, -1, 0⟩, ⟨33, -16, 31, -15⟩, ⟨-32, -1, 33, 1⟩,
    ⟨-32, -1, 1, 0⟩, ⟨-32, -1, -31, -1⟩, ⟨0, -1, 1, 0⟩,
    ⟨34, 1, 33, 1⟩, ⟨34, -1, 1, 0⟩, ⟨34, 11, -31, -10⟩,
    ⟨-30, -1, 1, 0⟩, ⟨4, -1, 33, -8⟩, ⟨4, -1, 1, 0⟩,
    ⟨4, -1, -31, 8⟩, ⟨36, -1, 1, 0⟩, ⟨-26, 11, 33, -14⟩,
    ⟨-26, -1, 1, 0⟩, ⟨-26, -5, -31, -6⟩, ⟨6, -1, 1, 0⟩,
    ⟨40, -17, 33, -14⟩, ⟨40, -1, 1, 0⟩, ⟨40, -9, -31, 7⟩,
    ⟨-24, -1, 1, 0⟩, ⟨10, 3, 33, 10⟩, ⟨10, -1, 1, 0⟩,
    ⟨10, 1, -31, -3⟩, ⟨42, -1, 1, 0⟩, ⟨-20, 3, 33, -5⟩,
    ⟨-20, -1, 1, 0⟩, ⟨-20, -9, -31, -14⟩, ⟨12, -1, 1, 0⟩,
    ⟨46, -7, 33, -5⟩, ⟨46, -1, 1, 0⟩, ⟨46, 3, -31, -2⟩,
    ⟨-18, -1, 1, 0⟩, ⟨16, -1, 33, -2⟩, ⟨16, -1, 1, 0⟩,
    ⟨16, -1, -31, 2⟩, ⟨-48, -1, 1, 0⟩, ⟨-14, -3, 33, 7⟩,
    ⟨-14, -1, 1, 0⟩, ⟨-14, 5, -31, 11⟩, ⟨18, -1, 1, 0⟩,
    ⟨52, 11, 33, 7⟩, ⟨-44, -1, 1, 0⟩, ⟨-44, -17, -31, -12⟩,
    ⟨-12, -1, 1, 0⟩, ⟨22, 7, -63, -20⟩, ⟨22, -1, 1, 0⟩,
    ⟨22, 5, -31, -7⟩, ⟨-42, -1, 1, 0⟩, ⟨-8, -1, 33, 4⟩,
    ⟨-8, -1, 1, 0⟩, ⟨-8, -1, -31, -4⟩, ⟨24, -1, 1, 0⟩,
    ⟨-38, -15, 33, 13⟩, ⟨-38, -1, 1, 0⟩, ⟨-38, -11, -31, -9⟩,
    ⟨-6, -1, 1, 0⟩, ⟨28, 11, 33, 13⟩, ⟨28, -1, 1, 0⟩,
    ⟨28, -9, -31, 10⟩, ⟨-36, -1, 1, 0⟩, ⟨-2, -1, 33, 16⟩,
    ⟨-2, -1, 1, 0⟩, ⟨-2, 1, -31, 15⟩, ⟨30, -1, 1, 0⟩]

private def entries (i : Fin 192) : Entries := representatives.getD i.val ⟨1, 0, 0, 1⟩

private def cross (a c : ℤ) (i : Fin 192) : ZMod 96 :=
  (a : ZMod 96) * ((entries i).c : ZMod 96) - (c : ZMod 96) * ((entries i).a : ZMod 96)

private theorem entries_det : ∀ i : Fin 192, (entries i).a * (entries i).d -
    (entries i).b * (entries i).c = 1 := by
  decide +kernel

private def representative (i : Fin 192) : SL(2, ℤ) :=
  ⟨!![(entries i).a, (entries i).b; (entries i).c, (entries i).d], by
    simpa [Matrix.det_fin_two] using entries_det i⟩

private def chart (m p j : ℕ) : ℕ × ℕ :=
  if j < m then (1, j) else (p * (j - m), 1)

private def localIndex (m p : ℕ) (hm : 0 < m) (a c : Fin m) : Fin (m + m / p) :=
  let j := ((List.range (m + m / p)).find? fun j =>
    let (u, v) := chart m p j
    (a.val * v) % m == (c.val * u) % m).getD 0
  ⟨j % (m + m / p), Nat.mod_lt _ (hm.trans_le (Nat.le_add_right m (m / p)))⟩

private def smallCross (m p : ℕ) (a c : ℤ) (j : ℕ) : ℤ :=
  a * (chart m p j).2 - c * (chart m p j).1

private def part32 (i : Fin 192) : Fin 48 := ⟨i.val / 4, by omega⟩
private def part3 (i : Fin 192) : Fin 4 := ⟨i.val % 4, by omega⟩
private def combine (i : Fin 48) (j : Fin 4) : Fin 192 := ⟨4 * i.val + j.val, by omega⟩

private theorem part32_combine (i : Fin 48) (j : Fin 4) : part32 (combine i j) = i := by
  apply Fin.ext
  change (4 * i.val + j.val) / 4 = i.val
  omega

private theorem part3_combine (i : Fin 48) (j : Fin 4) : part3 (combine i j) = j := by
  apply Fin.ext
  change (4 * i.val + j.val) % 4 = j.val
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem coordinates : ∀ i : Fin 192,
    let r := chart 32 2 (part32 i).val
    let s := chart 3 3 (part3 i).val
    (entries i).a ≡ (r.1 : ℤ) [ZMOD 32] ∧ (entries i).c ≡ (r.2 : ℤ) [ZMOD 32] ∧
    (entries i).a ≡ (s.1 : ℤ) [ZMOD 3] ∧ (entries i).c ≡ (s.2 : ℤ) [ZMOD 3] := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem covers32 : ∀ a c : Fin 32,
    (32 : ℤ) ∣ smallCross 32 2 a.val c.val (localIndex 32 2 (by decide) a c).val := by
  decide +kernel

private theorem covers3 : ∀ a c : Fin 3,
    (3 : ℤ) ∣ smallCross 3 3 a.val c.val (localIndex 3 3 (by decide) a c).val := by
  decide +kernel

private theorem cross_zero_iff (a c : ℤ) (i : Fin 192) :
    cross a c i = 0 ↔ (96 : ℤ) ∣ a * (entries i).c - c * (entries i).a := by
  have hlevel : ((96 : ℕ) : ℤ) = (96 : ℤ) := by norm_num
  simpa only [cross, Int.cast_sub, Int.cast_mul, hlevel] using
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a * (entries i).c - c * (entries i).a) 96)

private def reduce (m : ℕ) (hm : 0 < m) (a : ℕ) : Fin m :=
  ⟨a % m, Nat.mod_lt _ hm⟩

private theorem reduce_congr (m : ℕ) (hm : 0 < m) (a : ℕ) :
    (a : ℤ) ≡ ((reduce m hm a).val : ℤ) [ZMOD m] := by
  rw [Int.natCast_modEq_iff]
  change a % m = (a % m) % m
  rw [Nat.mod_mod]

set_option maxRecDepth 32768 in
private theorem covers (a c : Fin 96) : ∃ i : Fin 192, cross a.val c.val i = 0 := by
  let a32 := reduce 32 (by decide) a.val
  let c32 := reduce 32 (by decide) c.val
  let a3 := reduce 3 (by decide) a.val
  let c3 := reduce 3 (by decide) c.val
  let r := localIndex 32 2 (by decide) a32 c32
  let s := localIndex 3 3 (by decide) a3 c3
  let i := combine r s
  refine ⟨i, (cross_zero_iff _ _ _).mpr ?_⟩
  have hi := coordinates i
  dsimp only at hi
  rw [show part32 i = r from part32_combine r s,
      show part3 i = s from part3_combine r s] at hi
  have h32 : (32 : ℤ) ∣ (a.val : ℤ) * (entries i).c - (c.val : ℤ) * (entries i).a := by
    have h := ((reduce_congr 32 (by decide) a.val).mul hi.2.1).sub
      ((reduce_congr 32 (by decide) c.val).mul hi.1)
    exact h.dvd_iff.mpr (covers32 a32 c32)
  have h3 : (3 : ℤ) ∣ (a.val : ℤ) * (entries i).c - (c.val : ℤ) * (entries i).a := by
    have h := ((reduce_congr 3 (by decide) a.val).mul hi.2.2.2).sub
      ((reduce_congr 3 (by decide) c.val).mul hi.2.2.1)
    exact h.dvd_iff.mpr (covers3 a3 c3)
  omega

private lemma coset_eq (g h : SL(2, ℤ)) :
    (QuotientGroup.mk g : SL(2, ℤ) ⧸ Gamma0 96) = QuotientGroup.mk h ↔
      (g 0 0 : ZMod 96) * (h 1 0 : ZMod 96) - (g 1 0 : ZMod 96) * (h 0 0 : ZMod 96) = 0 := by
  rw [QuotientGroup.eq, Gamma0_mem]
  change ((((g⁻¹).1 * h.1) 1 0 : ℤ) : ZMod 96) = 0 ↔ _
  rw [(Matrix.two_mul_expl (g⁻¹).1 h.1).2.2.1, SL2_inv_expl]
  change (((-(g 1 0) * h 0 0 + g 0 0 * h 1 0 : ℤ) : ZMod 96) = 0) ↔ _
  simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, neg_mul, sub_eq_add_neg, add_comm]

private def residue (x : ℤ) : Fin 96 := ⟨(x : ZMod 96).val, ZMod.val_lt _⟩

private theorem cast_residue (x : ℤ) : ((residue x).val : ZMod 96) = (x : ZMod 96) := by
  exact ZMod.natCast_zmod_val (x : ZMod 96)

private def cuspIndices : Array ℕ := #[0, 1, 4, 5, 8, 9, 16, 17, 32, 33, 48, 49, 64, 65, 96, 97]

private def moves : Array (ℕ × ℕ) :=
  #[(0, 0), (1, 0), (1, 2), (1, 1), (2, 0), (3, 0), (3, 32), (3, 64),
    (4, 0), (5, 0), (5, 8), (5, 16), (2, 22), (3, 54), (3, 86), (3, 22),
    (6, 0), (7, 0), (7, 2), (7, 4), (2, 20), (3, 84), (3, 20), (3, 52),
    (4, 3), (5, 3), (5, 11), (5, 19), (2, 10), (3, 42), (3, 74), (3, 10),
    (8, 0), (9, 0), (9, 2), (9, 1), (2, 8), (3, 72), (3, 8), (3, 40),
    (4, 2), (5, 18), (5, 2), (5, 10), (2, 30), (3, 30), (3, 62), (3, 94),
    (10, 0), (11, 0), (11, 2), (11, 4), (2, 28), (3, 60), (3, 92), (3, 28),
    (4, 5), (5, 21), (5, 5), (5, 13), (2, 18), (3, 18), (3, 50), (3, 82),
    (12, 0), (13, 0), (13, 2), (13, 1), (2, 16), (3, 48), (3, 80), (3, 16),
    (4, 4), (5, 12), (5, 20), (5, 4), (2, 6), (3, 6), (3, 38), (3, 70),
    (6, 1), (7, 3), (7, 5), (7, 1), (2, 4), (3, 36), (3, 68), (3, 4),
    (4, 7), (5, 15), (5, 23), (5, 7), (2, 26), (3, 90), (3, 26), (3, 58),
    (14, 0), (15, 0), (15, 2), (15, 1), (2, 24), (3, 24), (3, 56), (3, 88),
    (4, 6), (5, 6), (5, 14), (5, 22), (2, 14), (3, 78), (3, 14), (3, 46),
    (10, 1), (11, 3), (11, 5), (11, 1), (2, 12), (3, 12), (3, 44), (3, 76),
    (4, 1), (5, 9), (5, 17), (5, 1), (2, 2), (3, 66), (3, 2), (3, 34),
    (2, 1), (3, 33), (3, 65), (3, 1), (2, 31), (3, 63), (3, 95), (3, 31),
    (2, 29), (3, 93), (3, 29), (3, 61), (2, 27), (3, 27), (3, 59), (3, 91),
    (2, 25), (3, 57), (3, 89), (3, 25), (2, 23), (3, 87), (3, 23), (3, 55),
    (2, 21), (3, 21), (3, 53), (3, 85), (2, 19), (3, 51), (3, 83), (3, 19),
    (2, 17), (3, 81), (3, 17), (3, 49), (2, 15), (3, 15), (3, 47), (3, 79),
    (2, 13), (3, 45), (3, 77), (3, 13), (2, 11), (3, 75), (3, 11), (3, 43),
    (2, 9), (3, 9), (3, 41), (3, 73), (2, 7), (3, 39), (3, 71), (3, 7),
    (2, 5), (3, 69), (3, 5), (3, 37), (2, 3), (3, 3), (3, 35), (3, 67)]

private def cuspIndex (i : Fin 16) : Fin 192 :=
  ⟨cuspIndices.getD i.val 0 % 192, by omega⟩

private def moveLabel (i : Fin 192) : Fin 16 :=
  ⟨(moves.getD i.val (0, 0)).1 % 16, by omega⟩

private def moveExponent (i : Fin 192) : ℤ := (moves.getD i.val (0, 0)).2

private def shiftCross (g h : SL(2, ℤ)) (z : ℤ) : ℤ :=
  (g 0 0 + z * g 1 0) * h 1 0 - g 1 0 * h 0 0

-- The conjugate of the cusp-point action is the elementary shear on columns.
private theorem mul00 (g h : SL(2, ℤ)) :
    (g * h) 0 0 = g 0 0 * h 0 0 + g 0 1 * h 1 0 :=
  (Matrix.two_mul_expl g.1 h.1).1

private theorem mul10 (g h : SL(2, ℤ)) :
    (g * h) 1 0 = g 1 0 * h 0 0 + g 1 1 * h 1 0 :=
  (Matrix.two_mul_expl g.1 h.1).2.2.1

private theorem T00 (z : ℤ) (g : SL(2, ℤ)) :
    (ModularGroup.T ^ z * g) 0 0 = g 0 0 + z * g 1 0 := by
  rw [mul00]
  rw [ModularGroup.coe_T_zpow]
  simp

private theorem T10 (z : ℤ) (g : SL(2, ℤ)) :
    (ModularGroup.T ^ z * g) 1 0 = g 1 0 := by
  rw [mul10]
  rw [ModularGroup.coe_T_zpow]
  simp

private theorem gamma_criterion (g h : SL(2, ℤ)) :
    g⁻¹ * h ∈ Gamma0 96 ↔ (96 : ℤ) ∣ g 0 0 * h 1 0 - g 1 0 * h 0 0 := by
  rw [← QuotientGroup.eq, coset_eq]
  have hlevel : ((96 : ℕ) : ℤ) = (96 : ℤ) := by norm_num
  simpa only [Int.cast_sub, Int.cast_mul, hlevel] using
    ZMod.intCast_zmod_eq_zero_iff_dvd (g 0 0 * h 1 0 - g 1 0 * h 0 0) 96

private abbrev cuspGroup : Subgroup (GL (Fin 2) ℝ) := Gamma0 96

private noncomputable def point (g : SL(2, ℤ)) : cuspsSubMulAction cuspGroup :=
  ⟨mapGL ℝ g⁻¹ • ∞, (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z cuspGroup).mpr
    (isCusp_SL2Z_iff'.mpr ⟨g⁻¹, rfl⟩)⟩

private noncomputable def cusp (g : SL(2, ℤ)) : CuspOrbits cuspGroup :=
  Quotient.mk'' (point g)

private theorem cusp_eq_of_gamma {g h : SL(2, ℤ)} (H : g⁻¹ * h ∈ Gamma0 96) :
    cusp g = cusp h := by
  apply Quotient.sound'
  let γ : cuspGroup := ⟨mapGL ℝ (g⁻¹ * h), Subgroup.mem_map.mpr ⟨g⁻¹ * h, H, rfl⟩⟩
  change ∃ x : cuspGroup, x • point h = point g
  refine ⟨γ, Subtype.ext ?_⟩
  change mapGL ℝ (g⁻¹ * h) • (mapGL ℝ h⁻¹ • (∞ : OnePoint ℝ)) = mapGL ℝ g⁻¹ • ∞
  rw [← mul_smul, ← map_mul]
  simp

private theorem fixed_at_infty (g : SL(2, ℤ)) :
    mapGL ℝ g • (∞ : OnePoint ℝ) = ∞ ↔ g 1 0 = 0 := by
  rw [smul_infty_eq_self_iff]
  change (mapGL ℝ g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 ↔ _
  rw [mapGL_coe_matrix]
  change ((g 1 0 : ℤ) : ℝ) = 0 ↔ _
  exact Int.cast_eq_zero

private theorem cusp_T (z : ℤ) (g : SL(2, ℤ)) :
    cusp (ModularGroup.T ^ z * g) = cusp g := by
  have ht : mapGL ℝ ((ModularGroup.T ^ z)⁻¹) • (∞ : OnePoint ℝ) = ∞ := by
    apply (fixed_at_infty _).mpr
    rw [← _root_.zpow_neg]
    change (ModularGroup.T ^ (-z)).1 1 0 = 0
    rw [ModularGroup.coe_T_zpow]
    rfl
  have hp : point (ModularGroup.T ^ z * g) = point g := by
    apply Subtype.ext
    change mapGL ℝ (ModularGroup.T ^ z * g)⁻¹ • (∞ : OnePoint ℝ) =
      mapGL ℝ g⁻¹ • ∞
    rw [_root_.mul_inv_rev, map_mul, mul_smul, ht]
  exact congrArg (fun x : cuspsSubMulAction cuspGroup =>
    (Quotient.mk'' x : CuspOrbits cuspGroup)) hp

private theorem cusp_eq_of_shift {g h : SL(2, ℤ)} {z : ℤ}
    (H : (96 : ℤ) ∣ shiftCross g h z) : cusp g = cusp h := by
  rw [← cusp_T z g]
  apply cusp_eq_of_gamma
  apply (gamma_criterion _ _).mpr
  simpa only [T00, T10, shiftCross] using H

private theorem shift_of_cusp_eq {g h : SL(2, ℤ)} (H : cusp g = cusp h) :
    ∃ z : ℤ, (96 : ℤ) ∣ shiftCross g h z := by
  have horbit : ∃ x : cuspGroup, x • point h = point g := Quotient.exact' H
  obtain ⟨x, hx⟩ := horbit
  have hxmem : x.val ∈ (Gamma0 96).map (mapGL ℝ) := x.property
  obtain ⟨γ, hγ, hxγ⟩ := Subgroup.mem_map.mp hxmem
  have haction : mapGL ℝ γ • (mapGL ℝ h⁻¹ • (∞ : OnePoint ℝ)) = mapGL ℝ g⁻¹ • ∞ := by
    rw [hxγ]
    exact congrArg Subtype.val hx
  let u := g * γ * h⁻¹
  have hfix : mapGL ℝ u • (∞ : OnePoint ℝ) = ∞ := by
    change mapGL ℝ (g * γ * h⁻¹) • (∞ : OnePoint ℝ) = ∞
    simp only [map_mul, mul_smul, mul_assoc] at *
    rw [haction, ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  have hu := (fixed_at_infty u).mp hfix
  have hdiag : u 0 0 * u 1 1 = 1 := by
    have hdet : Matrix.det u.1 = 1 := u.property
    rw [Matrix.det_fin_two] at hdet
    simpa only [hu, mul_zero, sub_zero] using hdet
  have hsub : g⁻¹ * (u * h) ∈ Gamma0 96 := by
    simpa [u, mul_assoc] using hγ
  have hd := (gamma_criterion g (u * h)).mp hsub
  rw [mul10, mul00, hu, zero_mul, zero_add] at hd
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdiag with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · refine ⟨-u 0 1, ?_⟩
    rw [h00, h11, one_mul, one_mul] at hd
    have heq : shiftCross g h (-u 0 1) =
        g 0 0 * h 1 0 - g 1 0 * (h 0 0 + u 0 1 * h 1 0) := by
      unfold shiftCross
      ring
    rw [heq]
    exact hd
  · refine ⟨u 0 1, ?_⟩
    rw [h00, h11, neg_one_mul, neg_one_mul] at hd
    have heq : shiftCross g h (u 0 1) =
        -(g 0 0 * (-h 1 0) - g 1 0 * (-h 0 0 + u 0 1 * h 1 0)) := by
      unfold shiftCross
      ring
    rw [heq]
    exact dvd_neg.mpr hd

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem moves_certified : ∀ i : Fin 192,
    (96 : ℤ) ∣ shiftCross (representative i) (representative (cuspIndex (moveLabel i)))
      (moveExponent i) := by
  decide +kernel

private def cuspMatrix (i : Fin 16) : SL(2, ℤ) := representative (cuspIndex i)

private def common (g h : SL(2, ℤ)) : ℤ := Int.gcd (g 1 0 * h 1 0) 96

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem cuspDistinct : ∀ i j : Fin 16,
    common (cuspMatrix i) (cuspMatrix j) ∣ shiftCross (cuspMatrix i) (cuspMatrix j) 0 →
    i = j := by
  decide +kernel

private theorem common_dvd_of_shift {g h : SL(2, ℤ)} {z : ℤ}
    (H : (96 : ℤ) ∣ shiftCross g h z) : common g h ∣ shiftCross g h 0 := by
  have hmul : common g h ∣ z * (g 1 0 * h 1 0) :=
    dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) z
  have hsub := dvd_sub ((Int.gcd_dvd_right (g 1 0 * h 1 0) 96).trans H) hmul
  have heq : shiftCross g h 0 = shiftCross g h z - z * (g 1 0 * h 1 0) := by
    unfold shiftCross
    ring
  rw [heq]
  exact hsub

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem count : Nat.card (CuspOrbits cuspGroup) = 16 := by
  let toCusp (i : Fin 16) := cusp (cuspMatrix i)
  have hinj : Function.Injective toCusp := by
    intro i j hij
    obtain ⟨z, hz⟩ := shift_of_cusp_eq hij
    exact cuspDistinct i j (common_dvd_of_shift hz)
  have hsurj : Function.Surjective toCusp := by
    intro q
    obtain ⟨p, rfl⟩ := Quotient.mk''_surjective q
    have hp : IsCusp p.val cuspGroup := p.property
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hp
    obtain ⟨g, hg⟩ := hp
    have heq : point g⁻¹ = p := Subtype.ext (by simpa [point] using hg.symm)
    let g0 := g⁻¹
    let a := residue (g0 0 0)
    let c := residue (g0 1 0)
    obtain ⟨i, hi⟩ := covers a c
    have hc : (QuotientGroup.mk g0 : SL(2, ℤ) ⧸ Gamma0 96) =
        QuotientGroup.mk (representative i) := by
      apply (coset_eq g0 (representative i)).mpr
      simpa [cross, a, c, cast_residue, representative] using hi
    refine ⟨moveLabel i, ?_⟩
    change cusp (cuspMatrix (moveLabel i)) = Quotient.mk'' p
    rw [← heq]
    exact (cusp_eq_of_shift (moves_certified i)).symm.trans
      (cusp_eq_of_gamma (QuotientGroup.eq.mp hc)).symm
  rw [← Nat.card_congr (Equiv.ofBijective toCusp ⟨hinj, hsurj⟩)]
  simp

end Gamma0Cusps96

theorem OMA.solution : OMA.R_oeis_a003185_R1.H3 := Gamma0Cusps96.count
