import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1
import Mathlib

/-!
Multiplicative inversion cancels each odd residue row with even inverse against its negative
inverse, and identifies the two rows of every surviving pair. The row at one contributes p-1;
the pair containing three contributes a further 2(p-1)/3 precisely when p is one modulo three.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2

open Finset

def H1 : Prop := ∀ (p : ℕ) [Fact p.Prime], 100000 ≤ p → p % 3 = 1 →
  let sign (x : ZMod p) : ℤ := if x = 0 then 0 else (-1)^x.val
  let representatives := (univ : Finset (ZMod p)).filter fun a =>
    Odd a.val ∧ Odd (a⁻¹).val ∧ 3 < a.val ∧ a.val < (a⁻¹).val
  (p : ℤ) + 5 < 6 * ∑ a ∈ representatives, ∑ x : ZMod p, sign x * sign (a*x)

def H2 : Prop := ∀ (p : ℕ) [Fact p.Prime], 100000 ≤ p → p % 3 = 2 →
  let sign (x : ZMod p) : ℤ := if x = 0 then 0 else (-1)^x.val
  let representatives := (univ : Finset (ZMod p)).filter fun a =>
    Odd a.val ∧ Odd (a⁻¹).val ∧ 3 < a.val ∧ a.val < (a⁻¹).val
  (p : ℤ) + 1 < 2 * ∑ a ∈ representatives, ∑ x : ZMod p, sign x * sign (a*x)

section Assembly

variable {p : ℕ} [Fact p.Prime]

private theorem nonzero_cast {a : ℕ} (ha : a ∈ Ico 1 p) : (a : ZMod p) ≠ 0 := by
  intro equal
  obtain ⟨pos, lt⟩ := mem_Ico.mp ha
  have value := congrArg ZMod.val equal
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_zero] at value
  omega

private theorem interval_sum (f : ZMod p → ℤ) (zero : f 0 = 0) :
    ∑ a ∈ Ico 1 p, f (a : ZMod p) = ∑ x : ZMod p, f x := by
  have covered : (Ico 1 p).image (fun a : ℕ => (a : ZMod p)) = univ.erase 0 := by
    ext x
    simp only [mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact nonzero_cast ha
    · intro hx; exact ⟨x.val, mem_Ico.mpr ⟨ZMod.val_pos.mpr hx, x.val_lt⟩, ZMod.natCast_zmod_val x⟩
  have injective : ∀ ⦃a : ℕ⦄, a ∈ Ico 1 p → ∀ ⦃b : ℕ⦄, b ∈ Ico 1 p →
      (a : ZMod p) = (b : ZMod p) → a = b := by
    intro a ha b hb equal
    simpa only [ZMod.val_natCast_of_lt (mem_Ico.mp ha).2, ZMod.val_natCast_of_lt (mem_Ico.mp hb).2] using congrArg ZMod.val equal
  rw [← sum_erase_add univ f (mem_univ 0), zero, add_zero, ← covered, sum_image injective]

private theorem odd_neg (odd : Odd p) {x : ZMod p} (hx : x ≠ 0) : Odd (-x).val ↔ ¬ Odd x.val := by
  have : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero]
  have bound := x.val_lt
  simp only [Nat.odd_iff] at odd ⊢
  omega

private theorem weight_neg (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val) (x : ZMod p) : w (-x) = - w x := by
  by_cases hx : x = 0
  · simp [hx, coeff]
  have : NeZero x := ⟨hx⟩
  rw [coeff, coeff, if_neg (neg_ne_zero.mpr hx), if_neg hx, ZMod.val_neg_of_ne_zero]
  have powers : (-1 : ℤ)^(p-x.val) * (-1)^x.val = -1 := by
    rw [← pow_add, Nat.sub_add_cancel x.val_lt.le, odd.neg_one_pow]
  rcases neg_one_pow_eq_or ℤ x.val with h | h <;> rw [h] at powers ⊢ <;> linarith

private theorem floor_sign {modulus : ℕ} (odd : Odd modulus) (a j : ℕ) :
    (-1 : ℤ)^(a*j/modulus) = (-1)^(a*j) * (-1)^(a*j%modulus) := by
  have product : (-1 : ℤ)^(a*j%modulus) * (-1)^(a*j/modulus) = (-1)^(a*j) := calc
    _ = (-1 : ℤ)^(a*j%modulus) * ((-1 : ℤ)^modulus)^(a*j/modulus) := by rw [odd.neg_one_pow]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [← product]
  rcases neg_one_pow_eq_or ℤ (a*j%modulus) with h | h <;> rw [h] <;> ring

private theorem summand (odd : Odd p) (w : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    {a j : ℕ} (ha : a ∈ Ico 1 p) (hj : j ∈ Ico 1 p) :
    (-1 : ℤ)^(j+1+⌊(a*j : ℚ)/p⌋₊) =
      if Odd a then -w ((a : ZMod p)*j) else -(w j * w ((a : ZMod p)*j)) := by
  have nz := mul_ne_zero (nonzero_cast ha) (nonzero_cast hj)
  have floorEq : ⌊(a*j : ℚ)/p⌋₊ = a*j/p := by rw [← Nat.cast_mul, Nat.floor_div_eq_div]
  rw [floorEq, pow_add, pow_succ, floor_sign odd, pow_mul, coeff, coeff,
    if_neg nz, if_neg (nonzero_cast hj), ZMod.val_natCast_of_lt (mem_Ico.mp hj).2, ← Nat.cast_mul, ZMod.val_natCast]
  by_cases parity : Odd a
  · rw [if_pos parity, parity.neg_one_pow]
    rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] <;> ring
  · rw [if_neg parity, (Nat.not_odd_iff_even.mp parity).neg_one_pow, one_pow]; ring

private theorem corr_neg (w row : ZMod p → ℤ) (neg : ∀ x, w (-x) = -w x)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row (-a) = -row a := by
  rw [corr, corr]
  simp_rw [neg_mul, neg, mul_neg, sum_neg_distrib]

private theorem corr_inv (w row : ZMod p → ℤ)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) (a : ZMod p) : row a⁻¹ = row a := by
  by_cases ha : a = 0
  · simp [ha]
  rw [corr, corr]
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
  intro x
  change w x * w (a*x) = w (a*x) * w (a⁻¹*(a*x))
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul, mul_comm]

private theorem theta_bridge (odd : Odd p) (w row : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) :
    Arxiv.«2501.03234».S p = ∑ a : ZMod p, if Odd a.val then row a else 0 := by
  classical
  have zero : w 0 = 0 := by simp [coeff]
  have neg := weight_neg odd w coeff
  have total : ∑ x : ZMod p, w x = 0 := by
    have reindex := (neg_involutive : Function.Involutive (fun x : ZMod p => -x)).bijective.sum_comp w
    simp_rw [neg, sum_neg_distrib] at reindex
    omega
  let contribution (a : ZMod p) : ℤ := if Odd a.val ∨ a = 0 then 0 else -row a
  unfold Arxiv.«2501.03234».S
  calc
    _ = ∑ a ∈ Ico 1 p, contribution (a : ZMod p) := by
      apply sum_congr rfl
      intro a ha
      have nza := nonzero_cast ha
      have av := ZMod.val_natCast_of_lt (mem_Ico.mp ha).2
      unfold Arxiv.«2501.03234».S'
      by_cases parity : Odd a
      · calc
          _ = ∑ j ∈ Ico 1 p, -w ((a : ZMod p)*j) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_pos parity]
          _ = ∑ x : ZMod p, -w ((a : ZMod p)*x) := interval_sum (fun x => -w ((a : ZMod p)*x)) (by simp [zero])
          _ = contribution a := by
            have perm := Equiv.sum_comp (Equiv.mulLeft₀ (a : ZMod p) nza) w
            change ∑ x : ZMod p, w ((a : ZMod p)*x) = ∑ x : ZMod p, w x at perm
            simp [contribution, av, parity, sum_neg_distrib, perm, total]
      · calc
          _ = ∑ j ∈ Ico 1 p, -(w j * w ((a : ZMod p)*j)) := sum_congr rfl fun j hj => by rw [summand odd w coeff ha hj, if_neg parity]
          _ = ∑ x : ZMod p, -(w x * w ((a : ZMod p)*x)) := interval_sum (fun x => -(w x * w ((a : ZMod p)*x))) (by simp [zero])
          _ = contribution a := by simp [contribution, av, parity, nza, corr, sum_neg_distrib]
    _ = ∑ a : ZMod p, contribution a := interval_sum _ (by simp [contribution])
    _ = _ := by
      apply Fintype.sum_equiv (Equiv.neg (ZMod p))
      intro a
      change contribution a = if Odd (-a).val then row (-a) else 0
      by_cases ha : a = 0
      · simp [ha, contribution]
      simp only [odd_neg odd ha, corr_neg w row neg corr]
      by_cases parity : Odd a.val <;> simp [contribution, parity, ha]

private theorem corr_one (w row : ZMod p → ℤ)
    (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) : row 1 = (p : ℤ)-1 := by
  rw [corr, ← interval_sum (fun x : ZMod p => w x * w (1*x)) (by simp [coeff])]
  calc
    _ = ∑ _a ∈ Ico 1 p, (1 : ℤ) := by
      apply sum_congr rfl
      intro a ha
      simp only [one_mul, coeff, if_neg (nonzero_cast ha)]
      rcases neg_one_pow_eq_or ℤ (a : ZMod p).val with h | h <;> rw [h] <;> norm_num
    _ = _ := by simp [Nat.cast_sub (show 1 ≤ p from (NeZero.pos p))]

private theorem orbit_identity (odd : Odd p) (row : ZMod p → ℤ)
    (neg : ∀ a, row (-a) = -row a) (inv : ∀ a, row a⁻¹ = row a) :
    (∑ a : ZMod p, if Odd a.val then row a else 0) = row 1 +
    2 * ∑ a : ZMod p, if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0 := by
  classical
  let bad (a : ZMod p) := if Odd a.val ∧ ¬Odd (a⁻¹).val then row a else 0
  let rep (a : ZMod p) := if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0
  have oneVal : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  have badneg (a : ZMod p) : bad (-a⁻¹) = -bad a := by
    by_cases ha : a = 0
    · simp [ha, bad]
    simp only [bad, inv_neg, inv_inv, odd_neg odd (inv_ne_zero ha), odd_neg odd ha, not_not, neg, inv]
    by_cases oa : Odd a.val <;> by_cases oi : Odd (a⁻¹).val <;> simp [oa, oi]
  have badzero : ∑ a : ZMod p, bad a = 0 := by
    have bij : Function.Involutive (fun a : ZMod p => -a⁻¹) := by intro a; simp
    have replace := bij.bijective.sum_comp bad
    simp_rw [badneg, sum_neg_distrib] at replace
    omega
  have same : ∑ a : ZMod p, rep a⁻¹ = ∑ a : ZMod p, rep a :=
    (inv_involutive : Function.Involutive (fun a : ZMod p => a⁻¹)).bijective.sum_comp _
  have separate (a : ZMod p) : (if Odd a.val then row a else 0) =
      bad a + rep a + rep a⁻¹ + (if a = 1 then row 1 else 0) := by
    by_cases first : a = 1
    · simp [first, oneVal, bad, rep]
    by_cases oa : Odd a.val
    · by_cases oi : Odd (a⁻¹).val
      · have different : a.val ≠ (a⁻¹).val := by
          intro equal
          have hz : a ≠ 0 := fun h => by simp [h] at oa
          have eq := ZMod.val_injective p equal
          have square : a*a = 1 := by nth_rw 2 [eq]; exact mul_inv_cancel₀ hz
          rcases mul_self_eq_one_iff.mp square with h | h
          · exact first h
          · have contrary := (odd_neg odd (one_ne_zero : (1 : ZMod p) ≠ 0)).mp (h ▸ oa)
            exact contrary (by simp [oneVal])
        rcases lt_or_gt_of_ne different with lt | gt
        · simp [first, oa, oi, lt, not_lt_of_ge lt.le, bad, rep]
        · simp [first, oa, oi, gt, not_lt_of_ge gt.le, bad, rep, inv]
      · simp [first, oa, oi, bad, rep]
    · simp [first, oa, bad, rep]
  calc
    _ = ∑ a : ZMod p, (bad a + rep a + rep a⁻¹ + (if a = 1 then row 1 else 0)) := sum_congr rfl fun a _ => separate a
    _ = row 1 + 2 * ∑ a : ZMod p, rep a := by
      simp only [sum_add_distrib, badzero, same, sum_ite_eq', mem_univ, if_true]; ring

private theorem mod_three_ne_zero (large : 7 ≤ p) : p % 3 ≠ 0 := by
  intro h
  rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega

private theorem three_inverse (large : 7 ≤ p) (odd : Odd p) :
    (Odd ((3 : ZMod p)⁻¹).val ∧ 3 < ((3 : ZMod p)⁻¹).val) ↔ p % 3 = 1 := by
  have nz : (3 : ZMod p) ≠ 0 := nonzero_cast (a := 3) (mem_Ico.mpr ⟨by decide, by omega⟩)
  let q := p/3
  have split : p = 3*q + p%3 := by dsimp [q]; omega
  have value (b c : ℕ) (hb : b < p) (eq : 3*b = c*p+1) : ((3 : ZMod p)⁻¹).val = b := by
    have prod : (3 : ZMod p)*b = 1 := by simpa using congrArg (Nat.cast : ℕ → ZMod p) eq
    have equal : (3 : ZMod p)⁻¹ = (b : ZMod p) := (mul_eq_one_iff_inv_eq₀ nz).mp prod
    rw [equal, ZMod.val_natCast_of_lt hb]
  by_cases residue : p % 3 = 1
  · rw [value (2*q+1) 2 (by omega) (by omega)]
    simp only [Nat.odd_iff] at odd ⊢
    omega
  · have other := mod_three_ne_zero large
    have r : p%3 = 2 := by omega
    rw [value (q+1) 1 (by omega) (by omega)]
    simp only [Nat.odd_iff] at odd ⊢
    omega

private theorem third_row (large : 7 ≤ p) (odd : Odd p) (residue : p % 3 = 1)
    (w row : ZMod p → ℤ) (coeff : ∀ x, w x = if x = 0 then 0 else (-1)^x.val)
    (corr : ∀ a, row a = ∑ x : ZMod p, w x * w (a*x)) : 3 * row 3 = (p : ℤ)-1 := by
  let q := p/3
  have eqp : p = 3*q+1 := by dsimp [q]; omega
  have threeMem : 3 ∈ Ico 1 p := mem_Ico.mpr ⟨by decide, by omega⟩
  have threeVal : (3 : ZMod p).val = 3 := ZMod.val_natCast_of_lt (mem_Ico.mp threeMem).2
  let term (j : ℕ) : ℤ := (-1)^(3*j/p)
  have bridge : row 3 = ∑ j ∈ Ico 1 p, term j := by
    rw [corr, ← interval_sum (fun x : ZMod p => w x * w (3*x)) (by simp [coeff])]
    apply sum_congr rfl
    intro j hj
    have nz : (3 : ZMod p) * (j : ZMod p) ≠ 0 := mul_ne_zero (nonzero_cast threeMem) (nonzero_cast hj)
    have value := (mem_Ico.mp hj).2
    simp only [coeff, if_neg (nonzero_cast hj), if_neg nz, ZMod.val_mul, threeVal, ZMod.val_natCast_of_lt value]
    have signThree : (-1 : ℤ)^3 = -1 := by decide
    simp only [term, floor_sign odd 3 j, pow_mul, signThree]
  have block (left right power : ℕ) (constant : ∀ j ∈ Ico left right, 3*j/p = power) :
      ∑ j ∈ Ico left right, term j = ((right-left : ℕ) : ℤ)*(-1)^power := calc
    _ = ∑ _j ∈ Ico left right, (-1 : ℤ)^power := sum_congr rfl fun j hj => by simp only [term, constant j hj]
    _ = _ := by simp
  have first := block 1 (q+1) 0 (fun j hj => by obtain ⟨lo,hi⟩ := mem_Ico.mp hj; exact Nat.div_eq_of_lt_le (by omega) (by omega))
  have middle := block (q+1) (2*q+1) 1 (fun j hj => by obtain ⟨lo,hi⟩ := mem_Ico.mp hj; exact Nat.div_eq_of_lt_le (by omega) (by omega))
  have last := block (2*q+1) p 2 (fun j hj => by obtain ⟨lo,hi⟩ := mem_Ico.mp hj; exact Nat.div_eq_of_lt_le (by omega) (by omega))
  have pieces : ∑ j ∈ Ico 1 p, term j = (q : ℤ) := calc
    _ = ((∑ j ∈ Ico 1 (q+1), term j) + ∑ j ∈ Ico (q+1) (2*q+1), term j) + ∑ j ∈ Ico (2*q+1) p, term j := by
      rw [sum_Ico_consecutive term (by omega : 1 ≤ q+1) (by omega : q+1 ≤ 2*q+1),
        sum_Ico_consecutive term (by omega : 1 ≤ 2*q+1) (by omega : 2*q+1 ≤ p)]
    _ = _ := by
      rw [first, middle, last, show 2*q+1-(q+1) = q by omega, show p-(2*q+1) = q by omega]
      simp
  rw [bridge, pieces]
  omega

private theorem remove_three (large : 7 ≤ p) (odd : Odd p) (row : ZMod p → ℤ) :
    (∑ a : ZMod p, if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0) =
    (∑ a ∈ (univ : Finset (ZMod p)).filter (fun a => Odd a.val ∧ Odd (a⁻¹).val ∧ 3 < a.val ∧ a.val < (a⁻¹).val), row a) +
    (if p%3 = 1 then row 3 else 0) := by
  classical
  have threeVal : (3 : ZMod p).val = 3 := ZMod.val_natCast_of_lt (by omega : 3 < p)
  have oneVal : (1 : ZMod p).val = 1 := ZMod.val_one'' (Fact.out : p.Prime).ne_one
  let tail (a : ZMod p) := Odd a.val ∧ Odd (a⁻¹).val ∧ 3 < a.val ∧ a.val < (a⁻¹).val
  have split (a : ZMod p) : (if Odd a.val ∧ Odd (a⁻¹).val ∧ a.val < (a⁻¹).val then row a else 0) =
      (if tail a then row a else 0) + (if a = 3 then (if p%3 = 1 then row 3 else 0) else 0) := by
    by_cases three : a = 3
    · subst a
      simp [tail, threeVal, show Odd (3 : ℕ) by decide, three_inverse large odd]
    by_cases long : 3 < a.val
    · simp [tail, long, three]
    by_cases parity : Odd a.val
    · have alternatives : a.val = 1 ∨ a.val = 3 := by rw [Nat.odd_iff] at parity; omega
      rcases alternatives with one | three'
      · have ident : a = 1 := ZMod.val_injective p (one.trans oneVal.symm)
        simp only [if_neg three, add_zero]
        simp [tail, ident, oneVal]
      · exact (three (ZMod.val_injective p (three'.trans threeVal.symm))).elim
    · simp [tail, parity, three]
  calc
    _ = ∑ a : ZMod p, ((if tail a then row a else 0) + (if a = 3 then (if p%3 = 1 then row 3 else 0) else 0)) := sum_congr rfl fun a _ => split a
    _ = _ := by simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, sum_filter, tail]

theorem inverse_decomposition (odd : Odd p) (large : 7 ≤ p) :
    let sign (x : ZMod p) : ℤ := if x = 0 then 0 else (-1)^x.val
    let representatives := (univ : Finset (ZMod p)).filter fun a =>
      Odd a.val ∧ Odd (a⁻¹).val ∧ 3 < a.val ∧ a.val < (a⁻¹).val
    3 * Arxiv.«2501.03234».S p = 3 * ((p : ℤ)-1) +
      6 * (∑ a ∈ representatives, ∑ x : ZMod p, sign x * sign (a*x)) +
      (if p%3 = 1 then 2*((p : ℤ)-1) else 0) := by
  classical
  let w (x : ZMod p) : ℤ := if x = 0 then 0 else (-1)^x.val
  let row (a : ZMod p) := ∑ x : ZMod p, w x * w (a*x)
  have coeff (x : ZMod p) : w x = if x = 0 then 0 else (-1)^x.val := rfl
  have corr (a : ZMod p) : row a = ∑ x : ZMod p, w x * w (a*x) := rfl
  have bridge := theta_bridge odd w row coeff corr
  have orbit := orbit_identity odd row (corr_neg w row (weight_neg odd w coeff) corr) (corr_inv w row corr)
  have identity := bridge.trans orbit
  rw [remove_three large odd row, corr_one w row coeff corr] at identity
  change 3 * Arxiv.«2501.03234».S p = 3 * ((p : ℤ)-1) + 6 * (∑ a ∈ univ.filter (fun a : ZMod p => Odd a.val ∧ Odd (a⁻¹).val ∧ 3 < a.val ∧ a.val < (a⁻¹).val), row a) + _
  by_cases residue : p%3 = 1
  · have three := third_row large odd residue w row coeff corr
    simp only [if_pos residue] at identity ⊢
    linarith only [identity, three]
  · simp only [if_neg residue] at identity ⊢
    linarith only [identity]

theorem main : H1 → H2 → OMA.R_Arxiv_2501_03234_conjecture_4_2_R1.H2 := by
  intro first second p prime large _
  have : Fact p.Prime := ⟨prime⟩
  have odd := prime.odd_of_ne_two (by omega)
  have identity := inverse_decomposition (p := p) odd (by omega : 7 ≤ p)
  by_cases residue : p % 3 = 1
  · have estimate := first p large residue
    simp only [if_pos residue] at identity
    linarith only [identity, estimate]
  · have nz := mod_three_ne_zero (p := p) (by omega : 7 ≤ p)
    have other : p % 3 = 2 := by omega
    have estimate := second p large other
    simp only [if_neg residue] at identity
    linarith only [identity, estimate]

end Assembly

end OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2
