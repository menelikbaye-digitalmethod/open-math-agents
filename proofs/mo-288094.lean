import OMAStatements.S_mo_288094
import Mathlib

open Finset
open OMA.S_mo_288094

/-!
Work in ZMod 2 so paired terms cancel. Splitting a cyclic shift at its wrap point
gives two consecutive blocks. For odd lengths, pairing even and odd labels leaves
the boundary sum, whose recurrence gives the closed form in parity_odd.
For even lengths, parity_even telescopes, and when the half-length is odd
the shift by three has the opposite parity from the self-overlap.
The even-length witness shifts also appear in Janbaz's MathOverflow answer
https://mathoverflow.net/a/516203.
-/

namespace BinaryOverlap

private abbrev F := ZMod 2

private def weight (a : ℕ) : F := ((Nat.digits 2 a).sum : ℕ)
private def shared (a b : ℕ) : F := weight (a &&& b)

@[local simp] private theorem charTwo (x : F) : x + x = 0 := by
  rw [← two_mul]
  have h : (2 : F) = 0 := by decide
  rw [h, zero_mul]

@[local simp] private theorem two_zero : (2 : F) = 0 := by decide

@[local simp] private theorem castDouble (x : ℕ) : ((2*x : ℕ) : F) = 0 := by
  simp [two_mul]

@[local simp] private theorem weight_zero : weight 0 = 0 := rfl
@[local simp] private theorem weight_one : weight 1 = 1 := rfl

private theorem weight_step (a : ℕ) : weight a = weight (a / 2) + (a : F) := by
  by_cases ha : a = 0
  · subst a
    simp
  · unfold weight
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) ha]
    simp [add_comm]

private theorem and_parity (a b : ℕ) : (a &&& b) % 2 = (a % 2) * (b % 2) := by
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · simp only [ha, hb, zero_mul]
    exact (Nat.mod_two_eq_zero_or_one (a &&& b)).resolve_right
      (fun h => by have := Nat.and_mod_two_eq_one.mp h; omega)
  · simp only [ha, hb, zero_mul]
    exact (Nat.mod_two_eq_zero_or_one (a &&& b)).resolve_right
      (fun h => by have := Nat.and_mod_two_eq_one.mp h; omega)
  · simp only [ha, hb, mul_zero]
    exact (Nat.mod_two_eq_zero_or_one (a &&& b)).resolve_right
      (fun h => by have := Nat.and_mod_two_eq_one.mp h; omega)
  · simpa only [ha, hb, one_mul] using (Nat.and_mod_two_eq_one.mpr ⟨ha,hb⟩)

private theorem shared_step (a b : ℕ) :
    shared a b = shared (a / 2) (b / 2) + (a : F) * (b : F) := by
  unfold shared
  rw [weight_step (a &&& b), Nat.and_div_two]
  congr 1
  rw [← ZMod.natCast_mod (a &&& b), and_parity]
  simp

@[local simp] private theorem shared_left_zero (a : ℕ) : shared 0 a = 0 := by simp [shared]
@[local simp] private theorem shared_right_zero (a : ℕ) : shared a 0 = 0 := by simp [shared]
@[local simp] private theorem shared_self (a : ℕ) : shared a a = weight a := by simp [shared]

private theorem shared_comm (a b : ℕ) : shared a b = shared b a := by
  simp only [shared, Nat.and_comm]

@[local simp] private theorem shared_ee (a b : ℕ) :
    shared (2*a) (2*b) = shared a b := by
  rw [shared_step]
  simp [show 2*a/2=a by omega, show 2*b/2=b by omega]

@[local simp] private theorem shared_eo (a b : ℕ) :
    shared (2*a) (2*b+1) = shared a b := by
  rw [shared_step]
  simp [show 2*a/2=a by omega, show (2*b+1)/2=b by omega]

@[local simp] private theorem shared_oe (a b : ℕ) :
    shared (2*a+1) (2*b) = shared a b := by
  rw [shared_comm, shared_eo, shared_comm b a]

@[local simp] private theorem shared_oo (a b : ℕ) :
    shared (2*a+1) (2*b+1) = shared a b + 1 := by
  rw [shared_step]
  simp [show (2*a+1)/2=a by omega, show (2*b+1)/2=b by omega]

@[local simp] private theorem weight_even (a : ℕ) : weight (2*a) = weight a := by
  rw [← shared_self, shared_ee, shared_self]

@[local simp] private theorem weight_odd (a : ℕ) : weight (2*a+1) = weight a + 1 := by
  rw [← shared_self, shared_oo, shared_self]

private theorem pairs (f : ℕ → F) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ac_rfl

private theorem telescopes (f : ℕ → F) (m : ℕ) :
    ∑ j ∈ range m, (f j + f (j+1)) = f 0 + f m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    calc
      f 0 + f m + (f m + f (m+1)) = f 0 + f (m+1) + (f m + f m) := by abel
      _ = _ := by simp

private def boundary (a t : ℕ) : F :=
  ∑ j ∈ range t, (shared (a+j) j + shared (a+j) (j+1))

private theorem boundary_single (a j : ℕ) :
    shared (a+2*j) (2*j) + shared (a+2*j) (2*j+1) = (a : F) := by
  rw [shared_step (a+2*j) (2*j), shared_step (a+2*j) (2*j+1)]
  simp only [show 2*j/2 = j by omega, show (2*j+1)/2 = j by omega,
    Nat.cast_add, castDouble, add_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
  rw [← add_assoc, charTwo, zero_add]

private theorem boundary_even (a t : ℕ) :
    boundary a (2*t) = (t : F) + boundary ((a+1)/2) t := by
  unfold boundary
  rw [pairs]
  trans ∑ j ∈ range t,
      (1 + (shared ((a+1)/2+j) j + shared ((a+1)/2+j) (j+1)))
  · apply sum_congr rfl
    intro j _
    rw [boundary_single]
    rw [shared_step (a+(2*j+1)) (2*j+1), shared_step (a+(2*j+1)) (2*j+1+1)]
    have h : (a+(2*j+1))/2 = (a+1)/2+j := by omega
    simp only [h, show (2*j+1)/2=j by omega, show (2*j+1+1)/2=j+1 by omega,
      Nat.cast_add, castDouble, zero_add, Nat.cast_one, charTwo, mul_zero, add_zero, mul_one]
    calc
      _ = ((a : F) + a) + 1 + (shared ((a+1)/2+j) j + shared ((a+1)/2+j) (j+1)) := by abel
      _ = _ := by simp
  · simp [sum_add_distrib]

private theorem boundary_odd (a t : ℕ) :
    boundary a (2*t+1) = boundary a (2*t) + (a : F) := by
  unfold boundary
  rw [sum_range_succ, boundary_single]

/-- Pairing consecutive indices halves the boundary problem. -/
private theorem boundary_formula (a t : ℕ) :
    boundary a t = (t : F) + (if a = 0 then weight t else shared t (a-1)) := by
  induction t using Nat.strong_induction_on generalizing a with
  | h t ih =>
    by_cases ht : t = 0
    · subst t
      simp [boundary]
    let u := t / 2
    have hu : u < t := by dsimp [u]; omega
    have hz : ((a+1)/2 = 0) ↔ a = 0 := by omega
    have hsub : (a+1)/2-1=(a-1)/2 := by omega
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have ht' : t = 2*u := by dsimp [u]; omega
      rw [ht', boundary_even, ih u hu, if_congr hz rfl (by rw [hsub])]
      rw [← add_assoc, charTwo, zero_add]
      by_cases ha : a = 0
      · simp [ha]
      · simp only [ha, if_false, castDouble, zero_add]
        rw [shared_step (2*u) (a-1)]
        simp [show 2*u/2=u by omega]
    · have ht' : t = 2*u+1 := by dsimp [u]; omega
      rw [ht', boundary_odd, boundary_even, ih u hu, if_congr hz rfl (by rw [hsub])]
      rw [← add_assoc, charTwo, zero_add]
      by_cases ha : a = 0
      · simp [ha]
        rw [← add_assoc, add_comm (1 : F) (weight u), add_assoc, charTwo, add_zero]
      · have ha' : ((a-1 : ℕ) : F) + 1 = (a : F) := by
          calc
            _ = ((a-1+1 : ℕ) : F) := by rw [Nat.cast_add, Nat.cast_one]
            _ = _ := by rw [show a-1+1=a by omega]
        simp only [ha, if_false, Nat.cast_add, castDouble, zero_add, Nat.cast_one]
        rw [shared_step (2*u+1) (a-1)]
        simp only [show (2*u+1)/2=u by omega, Nat.cast_add, castDouble, zero_add,
          Nat.cast_one, one_mul, ← ha']
        abel

private def parity (n d : ℕ) : F := (common n d : F)

private theorem parity_split (n d : ℕ) (hd : d ≤ n) :
    parity n d =
      (∑ j ∈ range (n-d), shared (j+1) (j+d+1)) +
      ∑ j ∈ range d, shared (n-d+j+1) (j+1) := by
  simp only [parity, common, Nat.cast_sum]
  change (∑ j ∈ range n, shared (j+1) ((j+d)%n+1)) = _
  have hn : n-d+d=n := by omega
  calc
    _ = ∑ j ∈ range (n-d+d), shared (j+1) ((j+d)%n+1) := by rw [hn]
    _ = _ := by
      rw [sum_range_add]
      congr 1
      · apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        rw [Nat.mod_eq_of_lt (by omega : j+d<n)]
      · apply sum_congr rfl
        intro j hj
        rw [mem_range] at hj
        rw [show n-d+j+d=j+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j<n)]

private theorem parity_symm (n d : ℕ) (hd : d ≤ n) : parity n d = parity n (n-d) := by
  rw [parity_split n d hd, parity_split n (n-d) (by omega), show n-(n-d)=d by omega]
  rw [add_comm]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [shared_comm]
    congr 1
    omega
  · apply sum_congr rfl
    intro j _
    rw [shared_comm]
    congr 1
    omega

/-- The parity at an even shift of an odd-length word is one bitwise intersection
plus the parity of the half-length parameter. -/
private theorem parity_odd (q t : ℕ) (ht : t < q) :
    parity (2*q-1) (2*t) = (q : F) + shared t (q-1-t) := by
  let a := q-t
  have ha : 0 < a := by dsimp [a]; omega
  have hterms : 2*q-1-2*t+1 = 2*a := by dsimp [a]; omega
  rw [parity_split _ _ (by omega)]
  have hfirst : (∑ j ∈ range (2*q-1-2*t), shared (j+1) (j+2*t+1)) = (a : F) := by
    have hshift := sum_range_succ' (fun j => shared j (j+2*t)) (2*q-1-2*t)
    simp only [shared_left_zero, add_zero,
      show ∀ j : ℕ, j+1+2*t=j+2*t+1 by intro; omega] at hshift
    rw [← hshift, hterms, pairs]
    trans ∑ _ ∈ range a, (1 : F)
    · apply sum_congr rfl
      intro j _
      rw [show 2*j+2*t=2*(j+t) by omega,
        show 2*j+1+2*t=2*(j+t)+1 by omega]
      simp [← add_assoc]
    · simp
  have hlast : (∑ j ∈ range (2*t), shared (2*q-1-2*t+j+1) (j+1)) = boundary a t := by
    unfold boundary
    rw [pairs]
    apply sum_congr rfl
    intro j _
    rw [show 2*q-1-2*t+2*j+1=2*(a+j) by dsimp [a]; omega,
      show 2*q-1-2*t+(2*j+1)+1=2*(a+j)+1 by dsimp [a]; omega,
      show 2*j+1+1=2*(j+1) by omega]
    simp
  rw [hfirst, hlast, boundary_formula, if_neg (by omega), ← add_assoc, ← Nat.cast_add]
  rw [show a+t=q by dsimp [a]; omega, show a-1=q-1-t by dsimp [a]; omega]

private theorem consecutive_blocks (a b m : ℕ) :
    (∑ j ∈ range (2*m), shared (2*a+j+1) (2*b+j+1)) =
      (m : F) + (shared a b + shared (a+m) (b+m)) := by
  rw [pairs]
  trans ∑ j ∈ range m, (1 + (shared (a+j) (b+j) + shared (a+(j+1)) (b+(j+1))))
  · apply sum_congr rfl
    intro j _
    rw [show 2*a+2*j+1=2*(a+j)+1 by omega,
      show 2*b+2*j+1=2*(b+j)+1 by omega,
      show 2*a+(2*j+1)+1=2*(a+(j+1)) by omega,
      show 2*b+(2*j+1)+1=2*(b+(j+1)) by omega]
    simp only [shared_oo, shared_ee]
    abel
  · rw [sum_add_distrib, telescopes (fun j => shared (a+j) (b+j))]
    simp

private theorem parity_even (q t : ℕ) (ht : t ≤ q) :
    parity (2*q) (2*t) = (q : F) + shared q t + shared q (q-t) := by
  rw [parity_split _ _ (by omega)]
  have hfirst : (∑ j ∈ range (2*q-2*t), shared (j+1) (j+2*t+1)) =
      ((q-t : ℕ) : F) + shared (q-t) q := by
    simpa [show 2*(q-t)=2*q-2*t by omega, show t+(q-t)=q by omega, Nat.add_comm (2*t)]
      using consecutive_blocks 0 t (q-t)
  have hlast : (∑ j ∈ range (2*t), shared (2*q-2*t+j+1) (j+1)) =
      (t : F) + shared q t := by
    simpa [show 2*(q-t)=2*q-2*t by omega, show q-t+t=q by omega]
      using consecutive_blocks (q-t) 0 t
  rw [hfirst, hlast, shared_comm (q-t) q]
  calc
    _ = (((q-t : ℕ) : F) + t) + shared q t + shared q (q-t) := by abel
    _ = _ := by rw [← Nat.cast_add, show q-t+t=q by omega]

private theorem shared_one (a : ℕ) : shared a 1 = (a : F) := by
  rw [shared_step]; simp

private theorem parity_three (h : ℕ) (hh : 0 < h) :
    parity (2*(2*h+1)) 3 = weight (2*h+1) := by
  rw [parity_split _ _ (by omega)]
  let q := 2*h+1
  change (∑ j ∈ range (2*q-3), shared (j+1) (j+3+1)) +
    (∑ j ∈ range 3, shared (2*q-3+j+1) (j+1)) = _
  have hfirst : (∑ j ∈ range (2*q-3), shared (j+1) (j+3+1)) =
      (h : F) + boundary 0 h := by
    have hshift := sum_range_succ' (fun j => shared j (j+3)) (2*q-3)
    simp only [shared_left_zero, add_zero,
      show ∀ j : ℕ, j+1+3=j+3+1 by intro; omega] at hshift
    rw [← hshift, show 2*q-3+1=2*(2*h) by dsimp [q]; omega, pairs]
    have hsplit : (∑ j ∈ range (2*h),
        (shared (2*j) (2*j+3) + shared (2*j+1) (2*j+1+3))) =
        ∑ j ∈ range (2*h), (shared j (j+1) + shared j (j+2)) := by
      apply sum_congr rfl
      intro j _
      rw [show 2*j+3=2*(j+1)+1 by omega, show 2*j+1+3=2*(j+2) by omega]
      simp
    rw [hsplit, pairs]
    trans ∑ j ∈ range h, (1 + (shared j j + shared j (j+1)))
    · apply sum_congr rfl
      intro j _
      rw [show 2*j+2=2*(j+1) by omega, show 2*j+1+2=2*(j+1)+1 by omega]
      simp only [shared_eo, shared_ee, shared_oe, shared_oo]
      have cancel : shared j (j+1) + (shared j (j+1) + 1) = 1 := by
        rw [← add_assoc, charTwo, zero_add]
      rw [cancel, add_comm]
    · simp [boundary, sum_add_distrib]

  have hlast : (∑ j ∈ range 3, shared (2*q-3+j+1) (j+1)) = 1 := by
    rw [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_one]
    dsimp [q]
    have ha : 2*(2*h+1)-3+0+1=2*(2*h) := by omega
    have hb : 2*(2*h+1)-3+1+1=2*(2*h)+1 := by omega
    rw [ha, hb, show 2*(2*h)+1+1=2*(2*h+1) by omega]
    change (shared (2*(2*h)) 1 + shared (2*(2*h)+1) (2*1)) +
      shared (2*(2*h+1)) (2*1+1) = 1
    rw [shared_oe (2*h) 1, shared_eo (2*h+1) 1]
    simp [shared_one]
  rw [hfirst, hlast, boundary_formula]
  simp [← add_assoc]

private theorem weight_scaled (k m : ℕ) : weight (2^k*m) = weight m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, weight_even, ih]

private theorem low_pair (k m : ℕ) :
    shared (2^(k+1)*(2*m+1)) (2^k) = 0 ∧
      shared (2^(k+1)*(2*m+1)) (2^(k+1)*(2*m+1) - 2^k) = weight m := by
  induction k with
  | zero =>
    rw [pow_zero, pow_one]
    constructor
    · simp [shared_one]
    · rw [show 2*(2*m+1)-1=2*(2*m)+1 by omega, shared_eo, shared_oe, shared_self]
  | succ k ih =>
    rw [show 2^(k+1+1)*(2*m+1)=2*(2^(k+1)*(2*m+1)) by rw [pow_succ',mul_assoc],
      pow_succ' 2 k, ← Nat.mul_sub_left_distrib, shared_ee, shared_ee]
    simpa only [pow_succ' 2 k] using ih

private theorem singleBit (k u : ℕ) (h : u.testBit k = true) :
    shared (2^k) u = 1 := by
  have hmask : 2^k &&& u = 2^k := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i = k
    · subst i
      simp [h]
    · simp [Ne.symm hi]
  rw [shared, hmask, ← Nat.mul_one (2^k), weight_scaled, weight_one]

private theorem complementZero (k t : ℕ) (ht : t < 2^k) :
    shared t (2^k-1-t) = 0 := by
  have hmask : t &&& (2^k-1-t) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, show 2^k-1-t=2^k-(t+1) by omega,
      Nat.testBit_two_pow_sub_succ ht]
    cases t.testBit i <;> simp
  simp [shared, hmask]

private theorem only_power (q : ℕ) (hq : 0 < q)
    (h : ∀ t < q, parity (2*q-1) (2*t) = 0) : ∃ k, q = 2^k := by
  have hq0 : (q : F) = 0 := by
    have hzero := h 0 hq
    rw [parity_odd q 0 hq, shared_left_zero, add_zero] at hzero
    exact hzero
  obtain ⟨k, p, hp, hqp⟩ := Nat.exists_eq_two_pow_mul_odd hq.ne'
  obtain ⟨m, hm⟩ := hp
  rw [show p=2*m+1 by omega] at hqp
  by_cases hm0 : m = 0
  · exact ⟨k, by simpa [hm0] using hqp⟩
  let t := 2^k
  have htp : 0 < t := by dsimp [t]; positivity
  have htq : t < q := by
    rw [hqp]
    change t < t*(2*m+1)
    nlinarith [Nat.mul_pos htp (show 0 < m by omega)]
  have hcalc : q-1-t = t*(2*m-1)+(t-1) := by
    have hform : q = t*(2*m-1)+t+t := by
      rw [hqp]
      change t*(2*m+1)=_
      rw [show 2*m+1=(2*m-1)+1+1 by omega, Nat.mul_add, Nat.mul_add]
      simp
    omega
  have hb : (q-1-t).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hcalc, add_comm,
      Nat.add_mul_div_left _ _ htp, Nat.div_eq_of_lt (by omega : t-1<t)]
    exact decide_eq_true (by omega)
  have hh := h t htq
  rw [parity_odd q t htq, hq0, zero_add, singleBit k _ hb] at hh
  exact (one_ne_zero hh).elim

private theorem not_even_length (q : ℕ) (hq : 2 ≤ q)
    (h : ∀ d < 2*q, parity (2*q) d = 0) : False := by
  have hself := h 0 (by omega)
  rw [show (0 : ℕ)=2*0 by rfl, parity_even q 0 (by omega)] at hself
  simp only [shared_right_zero, add_zero, Nat.sub_zero, shared_self] at hself
  rcases Nat.mod_two_eq_zero_or_one q with he | ho
  · obtain ⟨k, p, hp, hqp⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : q ≠ 0)
    obtain ⟨m, hm⟩ := hp
    rw [show p=2*m+1 by omega] at hqp
    cases k with
    | zero => simp at hqp; omega
    | succ k =>
      let t := 2^k
      have htp : 0 < t := by dsimp [t]; positivity
      have htq : t < q := by
        rw [hqp, pow_succ']
        change t < (2*t)*(2*m+1)
        nlinarith
      have hb := h (2*t) (by omega)
      rw [parity_even q t htq.le] at hb
      have hl := low_pair k m
      change shared (2^(k+1)*(2*m+1)) t = 0 ∧
        shared (2^(k+1)*(2*m+1)) (2^(k+1)*(2*m+1)-t) = weight m at hl
      have hz : (q : F) = 0 := by rwa [ZMod.natCast_eq_zero_iff_even, Nat.even_iff]
      rw [hz, zero_add, hqp, hl.1, hl.2, zero_add] at hb
      rw [hz, zero_add, hqp, weight_scaled, weight_odd, hb, zero_add] at hself
      exact one_ne_zero hself
  · obtain ⟨r, hr⟩ : ∃ r, q=2*r+1 := ⟨q/2, by omega⟩
    have hrp : 0 < r := by omega
    have h3 := h 3 (by omega)
    rw [hr, parity_three r hrp] at h3
    have hw : weight q = 0 := hr.symm ▸ h3
    rw [hw, add_zero] at hself
    have hq1 : (q : F) = 1 := by rwa [ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]
    exact one_ne_zero (hq1.symm.trans hself)

private theorem main_proof (n : ℕ) (hn : 3 ≤ n) :
    (∀ d < n, Even (common n d)) ↔ ∃ s : ℕ, n = 2^s-1 := by
  simp only [← ZMod.natCast_eq_zero_iff_even]
  change (∀ d < n, parity n d = 0) ↔ _
  constructor
  · intro h
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · obtain ⟨q, rfl⟩ : ∃ q, n=2*q := ⟨n/2, by omega⟩
      exact (not_even_length q (by omega) h).elim
    · obtain ⟨q, rfl⟩ : ∃ q, n=2*q-1 := ⟨(n+1)/2, by omega⟩
      obtain ⟨k, hk⟩ := only_power q (by omega) (fun t ht => h (2*t) (by omega))
      exact ⟨k+1, by rw [pow_succ', ← hk]⟩
  · rintro ⟨s,rfl⟩ d hd
    cases s with
    | zero => norm_num at hn
    | succ k =>
      let q := 2^k
      change parity (2^(k+1)-1) d = 0
      rw [pow_succ']
      change parity (2*q-1) d = 0
      have hd' : d < 2*q-1 := by simpa [pow_succ', q] using hd
      have hq2 : 2 ≤ q := by simpa [pow_succ', q] using (show 2 ≤ 2^k from by rw [pow_succ'] at hn; omega)
      have hq0 : (q : F) = 0 := by
        cases k with
        | zero => simp [q] at hq2
        | succ k => simp [q, pow_succ']
      have he : ∀ t < q, parity (2*q-1) (2*t) = 0 := by
        intro t ht
        rw [parity_odd q t ht, hq0, zero_add]
        exact complementZero k t ht
      rcases Nat.mod_two_eq_zero_or_one d with hde | hdo
      · obtain ⟨t, rfl⟩ : ∃ t, d=2*t := ⟨d/2, by omega⟩
        exact he t (by omega)
      · rw [parity_symm (2*q-1) d (by omega)]
        obtain ⟨t, ht⟩ : ∃ t, 2*q-1-d=2*t := ⟨(2*q-1-d)/2, by omega⟩
        rw [ht]
        exact he t (by omega)

end BinaryOverlap

theorem OMA.solution : type_of% @OMA.S_mo_288094.main := BinaryOverlap.main_proof
