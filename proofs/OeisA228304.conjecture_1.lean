import FormalConjectures.OEIS.«228304»
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Matrix.Block

/-! Lucas cancellation makes the Hankel matrix triangular after reversing
its columns. The antidiagonal entries are all one modulo the prime. -/

open OeisA228304

namespace OMA

private theorem lc {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    (n.choose k : ZMod p) = ((n % p).choose (k % p) : ZMod p) *
        ((n / p).choose (k / p) : ZMod p) := by
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k))

private theorem alz {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (r : ℕ) (hr : r < p) : (a (p + r) : ZMod p) = 0 := by
  let t (k : ℕ) : ZMod p := (-1) ^ k * ((p + r).choose k : ZMod p) ^ 4
  have h1 (k : ℕ) (hk : k < p) : ((p + r).choose k : ZMod p) = r.choose k ∧
      ((p + r).choose (p + k) : ZMod p) = r.choose k := by
    constructor <;> rw [lc] <;>
    simp [Nat.add_div_left _ (Fact.out : p.Prime).pos, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hk]
  have h3 (k : ℕ) (hk : k ∈ Finset.range (r + 1)) : t (p + k) = -t k := by
    have := Finset.mem_range.mp hk
    simp [t, h1 k (by omega), pow_add, hpodd.neg_one_pow]
  have h4 : ∑ k ∈ Finset.range p, t k = ∑ k ∈ Finset.range (r + 1), t k :=
    (Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hn => by
      have := Finset.mem_range.mp hk
      simp [t, (h1 k this).1, Nat.choose_eq_zero_of_lt (by simpa using hn : r < k)]).symm
  unfold a
  push_cast
  change ∑ k ∈ Finset.range (p + r + 1), t k = 0
  rw [show p + r + 1 = p + (r + 1) by omega, Finset.sum_range_add, h4,
    Finset.sum_congr rfl h3, Finset.sum_neg_distrib, add_neg_cancel]

private theorem cpc {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    ((p - 1).choose k : ZMod p) = (-1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrec := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.choose_succ_right_eq (p - 1) k)
    push_cast at hrec
    have hsub : ((p - 1 - k : ℕ) : ZMod p) = -(k + 1 : ℕ) := by
      rw [show p - 1 - k = p - (k + 1) by omega, Nat.cast_sub (by omega),
        ZMod.natCast_self, zero_sub]
    have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := fun hz => by
      have hz' := (ZMod.natCast_eq_natCast_iff' (k + 1) 0 p).mp (by simpa using hz)
      simp [Nat.mod_eq_of_lt hk] at hz'
    apply mul_right_cancel₀ hne
    rw [hsub, ih (by omega)] at hrec
    rw [Nat.cast_add, Nat.cast_one, hrec, pow_succ, Nat.cast_add, Nat.cast_one]
    ring

private theorem api {p : ℕ} [Fact p.Prime] (hpodd : Odd p) :
    (a (p - 1) : ZMod p) = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold a
  push_cast
  rw [show p - 1 + 1 = p by omega, Finset.sum_congr rfl fun k hk => (by
      rw [cpc k (Finset.mem_range.mp hk), ← pow_mul, mul_comm k 4, pow_mul]
      norm_num : (-1 : ZMod p) ^ k * ((p - 1).choose k : ZMod p) ^ 4 = (-1) ^ k),
    ← Fin.sum_univ_eq_sum_range, Fin.sum_neg_one_pow]
  simp [Nat.not_even_iff_odd.mpr hpodd]

private theorem rev_sign (p : ℕ) (hp : Odd p) :
    Equiv.Perm.sign (Fin.revPerm (n := p)) = (-1) ^ ((p - 1) / 2) := by
  have hpow : (Fin.revPerm (n := p)) ^ 2 = 1 := by
    ext i
    simp [pow_two, Equiv.Perm.mul_apply]
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hp
  have heq : Function.fixedPoints (Fin.revPerm (n := p)) = {(⟨p / 2, by omega⟩ : Fin p)} := by
    ext i
    change Fin.rev i = i ↔ i = _
    simp only [Fin.ext_iff, Fin.val_rev]
    omega
  rw [Equiv.Perm.sign_of_pow_two_eq_one hpow, Fintype.card_fin, ← Nat.card_eq_fintype_card, heq]
  simp

end OMA

theorem OMA.solution : type_of% @OeisA228304.conjecture_1 := by
  intro p hp hodd
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  let A : Matrix (Fin p) (Fin p) ℤ := fun i j => a (i.val + j.val)
  let B : Matrix (Fin p) (Fin p) (ZMod p) := A.map (Int.castRingHom (ZMod p))
  let C := B.submatrix id Fin.revPerm
  have htri : C.IsUpperTriangular := fun i j hij => by
    change (a (i.val + (Fin.rev j).val) : ZMod p) = 0
    have := i.isLt
    have := j.isLt
    have : j.val < i.val := hij
    rw [Fin.val_rev, show i.val + (p - (j.val + 1)) = p + (i.val + (p - (j.val + 1)) - p) by omega]
    exact alz hpodd _ (by omega)
  have hdiag (i : Fin p) : C i i = 1 := by
    change (a (i.val + (Fin.rev i).val) : ZMod p) = 1
    rw [Fin.val_rev, show i.val + (p - (i.val + 1)) = p - 1 by have := i.isLt; omega]
    exact api hpodd
  have hdet : C.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular htri]
    simp [hdiag]
  change A.det ≡ (-1 : ℤ) ^ ((p - 1) / 2) [ZMOD p]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  change B.det = _
  rw [Matrix.det_permute', show (↑(Equiv.Perm.sign (Fin.revPerm (n := p))) : ZMod p) =
    (-1) ^ ((p - 1) / 2) by rw [rev_sign p hpodd]; simp] at hdet
  calc
    B.det = (-1 : ZMod p) ^ ((p - 1) / 2) * ((-1 : ZMod p) ^ ((p - 1) / 2) * B.det) := by
      rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
      norm_num
    _ = _ := by rw [hdet, mul_one]
