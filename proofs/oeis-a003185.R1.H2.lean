import OMAReductions.R_oeis_a003185_R1

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace Gamma0Index96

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

private def chartCross (m p i j : ℕ) : ℤ :=
  smallCross m p (chart m p i).1 (chart m p i).2 j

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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem distinct32 : ∀ i j : Fin 48, (32 : ℤ) ∣ chartCross 32 2 i.val j.val → i = j := by
  decide +kernel

private theorem distinct3 : ∀ i j : Fin 4, (3 : ℤ) ∣ chartCross 3 3 i.val j.val → i = j := by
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

set_option maxRecDepth 32768 in
private theorem distinct (i j : Fin 192) (h : cross (entries i).a (entries i).c j = 0) : i = j := by
  have h96 := (cross_zero_iff _ _ _).mp h
  have hi := coordinates i
  have hj := coordinates j
  dsimp only at hi hj
  have h32 := (hi.1.mul hj.2.1).sub (hi.2.1.mul hj.1)
  have h3 := (hi.2.2.1.mul hj.2.2.2).sub (hi.2.2.2.mul hj.2.2.1)
  have e32 := distinct32 (part32 i) (part32 j)
    (h32.dvd_iff.mp (dvd_trans (by decide : (32 : ℤ) ∣ 96) h96))
  have e3 := distinct3 (part3 i) (part3 j)
    (h3.dvd_iff.mp (dvd_trans (by decide : (3 : ℤ) ∣ 96) h96))
  have hdiv := congrArg Fin.val e32
  have hmod := congrArg Fin.val e3
  change i.val / 4 = j.val / 4 at hdiv
  change i.val % 4 = j.val % 4 at hmod
  exact Fin.ext (by omega)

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

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem index : (Gamma0 96).index = 192 := by
  let toCoset (i : Fin 192) : SL(2, ℤ) ⧸ Gamma0 96 := QuotientGroup.mk (representative i)
  have hinj : Function.Injective toCoset := by
    intro i j hij
    apply distinct i j
    exact (coset_eq (representative i) (representative j)).mp hij
  have hsurj : Function.Surjective toCoset := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    let a := residue (g 0 0)
    let c := residue (g 1 0)
    obtain ⟨i, hi⟩ := covers a c
    refine ⟨i, ?_⟩
    symm
    apply (coset_eq g (representative i)).mpr
    simpa [cross, a, c, cast_residue, representative] using hi
  rw [Subgroup.index_eq_card, ← Nat.card_congr (Equiv.ofBijective toCoset ⟨hinj, hsurj⟩)]
  simp

end Gamma0Index96

theorem OMA.solution : OMA.R_oeis_a003185_R1.H2 := Gamma0Index96.index
