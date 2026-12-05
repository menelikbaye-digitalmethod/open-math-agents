import OMAStatements.S_oeis_a248593
import Mathlib

/-!
For any positive modulus the Fibonacci state returns to `(0, 1)`, since its
transition is a permutation of a finite set. Choose a prime `p` congruent to
one modulo five times such a period for `n`. Both `n` and `p` then divide
`F_{(p-1)n}`, and `(p-1)n + n = pn`.
Source for the problem: https://oeis.org/A248593
-/

namespace OMA.R_oeis_a248593_R1

private theorem exists_fib_multiple (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, 0 < r ∧ n ∣ Nat.fib r := by
  let : NeZero n := ⟨hn.ne'⟩
  let e : Equiv.Perm (ZMod n × ZMod n) :=
    { toFun := fun v => (v.2, v.1 + v.2)
      invFun := fun v => (v.2 - v.1, v.1)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have step (i : ℕ) : (e ^ i) (0, 1) = ((Nat.fib i : ZMod n), (Nat.fib (i + 1) : ZMod n)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.fib_add_two, Nat.cast_add]
      rfl
  refine ⟨orderOf e, orderOf_pos e, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  have h := step (orderOf e)
  rw [pow_orderOf_eq_one] at h
  exact (congrArg Prod.fst h).symm

private theorem prime_dvd_fib_sub_one {p : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hmod : p % 5 = 1) : p ∣ Nat.fib (p - 1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt hp5) (Nat.le_of_dvd (by decide : 0 < 5) ((ZMod.natCast_eq_zero_iff 5 p).mp h))
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt (by omega : 2 < p))
      (Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hpcast : (p : ZMod 5) = 1 := by
    rw [← ZMod.natCast_mod p 5, hmod, Nat.cast_one]
  have hs : IsSquare (5 : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p)
      (by decide) (by omega)).mp (by rw [hpcast]; exact ⟨1, by simp⟩)
  obtain ⟨s, hs⟩ := hs
  have hs2 : s ^ 2 = (5 : ZMod p) := by simpa [pow_two] using hs.symm
  have hs0 : s ≠ 0 := by
    intro h
    exact h5 (by simpa [h] using hs2.symm)
  let α : ZMod p := (1 + s) / 2
  let β : ZMod p := (1 - s) / 2
  have ha : α ^ 2 = α + 1 := by
    dsimp [α]
    field_simp [h2]
    linear_combination hs2
  have hb : β ^ 2 = β + 1 := by
    dsimp [β]
    field_simp [h2]
    linear_combination hs2
  have hdiff : α - β = s := by
    dsimp [α, β]
    field_simp [h2]
    ring
  have ha0 : α ≠ 0 := by
    intro h
    simp [h] at ha
  have hb0 : β ≠ 0 := by
    intro h
    simp [h] at hb
  have formula (i : ℕ) : s * (Nat.fib i : ZMod p) = α ^ i - β ^ i := by
    induction i using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using hdiff.symm
    | more i hi hsucc =>
      rw [Nat.fib_add_two, Nat.cast_add, mul_add, hi, hsucc,
        pow_succ α, pow_succ β, pow_add α i 2, pow_add β i 2, ha, hb]
      ring
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  apply (mul_eq_zero.mp ?_).resolve_left hs0
  rw [formula, ZMod.pow_card_sub_one_eq_one ha0, ZMod.pow_card_sub_one_eq_one hb0, sub_self]

/-- For every positive input there are arbitrarily large valid indices. -/
theorem exists_witness_above (n B : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, B < m ∧ m + n ∣ Nat.fib m := by
  obtain ⟨r, hr, hrf⟩ := exists_fib_multiple n hn
  obtain ⟨p, hp, hpgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max (max n 5) (B + 1))
    (show 5 * r ≠ 0 by positivity)
  have hpn : n < p := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hpgt)
  have hp5 : 5 < p := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hpgt)
  have hpB : B < p - 1 := by
    have h := (le_max_right (max n 5) (B + 1)).trans_lt hpgt
    omega
  have hrem : p % (5 * r) = 1 := calc
    _ = 1 % (5 * r) := hmod
    _ = 1 := Nat.mod_eq_of_lt (by omega)
  have hmul : p - 1 = 5 * r * (p / (5 * r)) := by
    have h := Nat.mod_add_div p (5 * r)
    rw [hrem] at h
    omega
  have hrp : r ∣ p - 1 := by
    refine ⟨5 * (p / (5 * r)), ?_⟩
    rw [hmul]
    ring
  have hpmod : p % 5 = 1 := by
    have h : p = 1 + 5 * (r * (p / (5 * r))) := by
      rw [← mul_assoc, ← hmul]
      omega
    rw [h, Nat.add_mod]
    simp
  let m := (p - 1) * n
  refine ⟨m, hpB.trans_le (Nat.le_mul_of_pos_right _ hn), ?_⟩
  have hm : m + n = p * n := by
    calc
      m + n = (p - 1 + 1) * n := by simp [m, Nat.add_mul]
      _ = p * n := by rw [Nat.sub_add_cancel hp.one_lt.le]
  rw [hm]
  have hpd : p ∣ Nat.fib m := (prime_dvd_fib_sub_one hp hp5 hpmod).trans
    (Nat.fib_dvd _ _ (dvd_mul_right _ _))
  have hnd : n ∣ Nat.fib m := hrf.trans (Nat.fib_dvd _ _ (hrp.trans (dvd_mul_right _ _)))
  exact (hp.coprime_iff_not_dvd.mpr fun h => (not_le_of_gt hpn) (Nat.le_of_dvd hn h))
    |>.mul_dvd_of_dvd_of_dvd hpd hnd

/-- Existence of an index at every positive input. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m + n ∣ Nat.fib m

/-- A witness in the conjectured quadratic range outside the four exceptions. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ∉ ({1, 2, 3, 9} : Finset ℕ) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n * (n - 1) ∧ m + n ∣ Nat.fib m

theorem existence : H1 := fun n hn => exists_witness_above n 0 hn

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248593.main := by
  intro h₁ h₂ n hn
  refine ⟨h₁ n hn, ?_⟩
  intro hne
  obtain ⟨m, hm, hbound, hdvd⟩ := h₂ n hn hne
  exact (Nat.sInf_le (s := {m : ℕ | 0 < m ∧ m + n ∣ Nat.fib m}) ⟨hm, hdvd⟩).trans hbound

end OMA.R_oeis_a248593_R1
