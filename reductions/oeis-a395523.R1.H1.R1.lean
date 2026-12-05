import OMAReductions.R_oeis_a395523_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Reduction oeis-a395523.R1.H1.R1 of step oeis-a395523.R1.H1
-- Credit: @HomelessNoodles
--
-- Conjecture 1 of A395523 says a(n) = a(pisano n) for n other than 2 and 4, where a(n) is the least
-- eventual period in iteration time of the functions F^[m] modulo n. This file proves the parts that
-- need no new idea and isolates what is left:
--   * the Pisano period exists for every n > 0 (the shift on pairs is a permutation of a finite set),
--   * Int.fib is periodic modulo n with period pisano n on all of the integers,
--   * hence an eventual period modulo pisano n is an eventual period modulo n (a(n) divides a(pisano n)).
-- What remains: H1, that an eventual period exists at all (known: iterated Pisano periods stabilise), and
-- H2, the transfer in the other direction, which is the open content of the conjecture.

namespace OMA.R_oeis_a395523_R1_H1_R1

open OMA.S_oeis_a395523

/-- Every positive modulus has a positive eventual period in iteration time. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ t : ℕ, 0 < t ∧ eventualPeriod n t

/-- Upward transfer: away from 2 and 4, an eventual period modulo `n` is also one modulo the Pisano
period of `n`. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → n ≠ 2 → n ≠ 4 →
  ∀ t : ℕ, eventualPeriod n t → eventualPeriod (pisano n) t

/-- The Pisano period exists: the shift `(a, b) ↦ (b, a + b)` is a permutation of the finite set of
pairs modulo `n`, so some positive power of it is the identity. -/
theorem exists_pisano (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t + 1) % n = 1 % n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let T : Equiv.Perm (ZMod n × ZMod n) :=
    { toFun := fun p => (p.2, p.1 + p.2)
      invFun := fun p => (p.2 - p.1, p.1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hT : ∀ m : ℕ, (T ^ m) (0, 1) = ((Nat.fib m : ZMod n), (Nat.fib (m + 1) : ZMod n)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      show ((Nat.fib (m + 1) : ZMod n), (Nat.fib m : ZMod n) + (Nat.fib (m + 1) : ZMod n)) = _
      rw [Nat.fib_add_two, Nat.cast_add]
  have hfin : IsOfFinOrder T := isOfFinOrder_of_finite T
  have h := hT (orderOf T)
  rw [pow_orderOf_eq_one, Equiv.Perm.one_apply, Prod.mk.injEq] at h
  obtain ⟨h0, h1⟩ := h
  refine ⟨orderOf T, hfin.orderOf_pos, ?_, ?_⟩
  · have := (ZMod.natCast_eq_natCast_iff' (Nat.fib (orderOf T)) 0 n).mp (by rw [Nat.cast_zero]; exact h0.symm)
    simpa using this
  · exact (ZMod.natCast_eq_natCast_iff' (Nat.fib (orderOf T + 1)) 1 n).mp (by rw [Nat.cast_one]; exact h1.symm)

/-- One period: `Int.fib (a + k) ≡ Int.fib a` modulo `n` when `k` is a period of the pair. -/
theorem fib_add_period {n k : ℕ} (h0 : Nat.fib k % n = 0) (h1 : Nat.fib (k + 1) % n = 1 % n)
    (a : ℤ) : Int.fib (a + k) ≡ Int.fib a [ZMOD (n : ℤ)] := by
  have e0 : Int.fib (k : ℤ) ≡ 0 [ZMOD (n : ℤ)] := by
    rw [Int.fib_natCast]
    have hd : (n : ℤ) ∣ (Nat.fib k : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    exact Int.modEq_zero_iff_dvd.mpr hd
  have e1 : Int.fib ((k : ℤ) + 1) ≡ 1 [ZMOD (n : ℤ)] := by
    have hk : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk, Int.fib_natCast]
    have h : Nat.fib (k + 1) ≡ 1 [MOD n] := h1
    exact_mod_cast Int.natCast_modEq_iff.mpr h
  rw [Int.fib_add]
  have := Int.ModEq.add (Int.ModEq.mul_left (Int.fib (a - 1)) e0) (Int.ModEq.mul_left (Int.fib a) e1)
  simpa using this

/-- Any number of periods, in either direction. -/
theorem fib_add_mul_period {n k : ℕ} (h0 : Nat.fib k % n = 0) (h1 : Nat.fib (k + 1) % n = 1 % n)
    (c : ℤ) : ∀ a : ℤ, Int.fib (a + k * c) ≡ Int.fib a [ZMOD (n : ℤ)] := by
  refine Int.induction_on c ?_ ?_ ?_
  · intro a
    rw [mul_zero, add_zero]
  · intro i ih a
    have e : a + (k : ℤ) * ((i : ℤ) + 1) = (a + k * i) + k := by ring
    rw [e]
    exact (fib_add_period h0 h1 _).trans (ih a)
  · intro i ih a
    have e : a + (k : ℤ) * (-(i : ℤ)) = (a + k * (-(i : ℤ) - 1)) + k := by ring
    have h := fib_add_period h0 h1 (a + k * (-(i : ℤ) - 1))
    rw [← e] at h
    exact h.symm.trans (ih a)

/-- `Int.fib` modulo `n` only depends on the index modulo a period of the pair. -/
theorem fib_congr {n k : ℕ} (h0 : Nat.fib k % n = 0) (h1 : Nat.fib (k + 1) % n = 1 % n)
    {a b : ℤ} (hab : a ≡ b [ZMOD (k : ℤ)]) : Int.fib a ≡ Int.fib b [ZMOD (n : ℤ)] := by
  obtain ⟨c, hc⟩ := hab.dvd
  have hb : b = a + k * c := by linarith
  rw [hb]
  exact (fib_add_mul_period h0 h1 c a).symm

/-- The Pisano period of a positive modulus is a member of its defining set. -/
theorem pisano_mem (n : ℕ) (hn : 0 < n) :
    0 < pisano n ∧ Nat.fib (pisano n) % n = 0 ∧ Nat.fib (pisano n + 1) % n = 1 % n :=
  Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t + 1) % n = 1 % n})
    (exists_pisano n hn)

/-- Downward transfer (the known half): an eventual period modulo the Pisano period of `n` is an
eventual period modulo `n`. -/
theorem eventualPeriod_of_pisano (n t : ℕ) (hn : 0 < n) (h : eventualPeriod (pisano n) t) :
    eventualPeriod n t := by
  obtain ⟨-, h0, h1⟩ := pisano_mem n hn
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun m hm x => ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have e1 : (Int.fib^[m' + 1 + t]) x = Int.fib ((Int.fib^[m' + t]) x) := by
    rw [show m' + 1 + t = (m' + t) + 1 by ring, Function.iterate_succ_apply']
  have e2 : (Int.fib^[m' + 1]) x = Int.fib ((Int.fib^[m']) x) :=
    Function.iterate_succ_apply' _ _ _
  rw [e1, e2]
  exact fib_congr h0 h1 (hN m' (by omega) x)

theorem main : H1 → H2 → OMA.R_oeis_a395523_R1.H1 := by
  intro hC hB
  unfold OMA.R_oeis_a395523_R1.H1 conjectureOne
  intro n hn h2 h4
  have hk : 0 < pisano n := (pisano_mem n hn).1
  classical
  have exn := hC n hn
  have exk := hC (pisano n) hk
  obtain ⟨hn0, hnP⟩ := Nat.find_spec exn
  obtain ⟨hk0, hkP⟩ := Nat.find_spec exk
  have hup : eventualPeriod (pisano n) (Nat.find exn) := hB n hn h2 h4 _ hnP
  have hle1 : Nat.find exn ≤ Nat.find exk :=
    Nat.find_min' exn ⟨hk0, eventualPeriod_of_pisano n _ hn hkP⟩
  have hle2 : Nat.find exk ≤ Nat.find exn := Nat.find_min' exk ⟨hn0, hup⟩
  have heq : Nat.find exk = Nat.find exn := le_antisymm hle2 hle1
  refine ⟨Nat.find exn, ⟨hn0, hnP, fun u hu hP => Nat.find_min' exn ⟨hu, hP⟩⟩,
    ⟨hn0, hup, fun u hu hP => ?_⟩⟩
  rw [← heq]
  exact Nat.find_min' exk ⟨hu, hP⟩

end OMA.R_oeis_a395523_R1_H1_R1
