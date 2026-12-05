import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Ring.GeomSum

/-
This reduction discharges the entire repeated-11-squared family with even
two-adic exponent and 5 dividing n. It proves the explicit bound 31 by a
six-stage rational path certificate; the remaining families are H1 and H2.

The general root and path estimates adapt checked reductions by adammcarter.
The successor-budget and weighted-forest framework follows the work of
AtTheGallows. The exact exponent-two capacity, terminal supplier restrictions,
finite child classifications, rational tables, and complete assembly are
supplied here. Every calculation is proved in Lean using the usual kernel.
-/


/-! AtTheGallows. The path, Mersenne and geometric estimates in RootLibrary and
GraphLibrary reproduce lemmas from adammcarter’s accepted reductions.
The finite weight tables and their application to even exponents are supplied here. -/

/-! Simultaneous valuation bounds for the 3-free unitary-perfect search. -/
namespace Core19Library

namespace SuccessorBudgets
open Finset

/-- Count the complete multiplicity from any subset of components. -/
theorem budget {n : ℕ} (hn : n ≠ 0) (h : (fun (n : ℕ) => (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) n) {P : Finset ℕ}
    (sub : P ⊆ n.primeFactors) (r : ℕ) :
    ∑ p ∈ P, (1+p^n.factorization p).factorization r ≤
      (2:ℕ).factorization r + n.factorization r := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization r :=
      sum_le_sum_of_subset sub
    _ = (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization r :=
      (Nat.factorization_prod_apply (fun _ _ => by omega)).symm
    _ = _ := by rw [h,Nat.factorization_mul (by decide) hn]; rfl


end SuccessorBudgets

namespace SuccessorPaths
open Finset

/-- A simple prime can supply at most one edge in a graph formed by
choosing prime divisors of unitary-component successors. -/
theorem unique_parent {n q p r : ℕ} (hn : n ≠ 0) (bal : (fun (n : ℕ) => (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hq : q.Prime) (odd : 2 < q)
    (simple : n.factorization q = 1) (dp : q ∣ 1+p^n.factorization p)
    (dr : q ∣ 1+r^n.factorization r) : p = r := by
  by_contra ne
  have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hr
  have b := SuccessorBudgets.budget hn bal sub q
  rw [sum_pair ne, Nat.factorization_eq_zero_of_not_dvd
    (Nat.not_dvd_of_pos_of_lt (by decide) odd), simple] at b
  have f := hq.factorization_pos_of_dvd (by omega : 1+p^n.factorization p ≠ 0) dp
  have g := hq.factorization_pos_of_dvd (by omega : 1+r^n.factorization r ≠ 0) dr
  omega

/-- The multiplier on an edge between two simple primes in a 3-free
number is 2 modulo 6. -/
theorem multiplier {p q : ℕ} (podd : p%2=1) (qodd : q%2=1)
    (psplit : p%3=1) (qsplit : q%3=1) (edge : q ∣ p+1) :
    ∃ t, p+1 = t*q ∧ t%6=2 := by
  obtain ⟨t,ht⟩ := edge
  refine ⟨t,ht.trans (Nat.mul_comm _ _),?_⟩
  have two := congrArg (· % 2) ht
  have three := congrArg (· % 3) ht
  simp only [Nat.mul_mod, qodd, Nat.one_mul,Nat.mod_mod] at two
  simp only [Nat.mul_mod, qsplit, Nat.one_mul,Nat.mod_mod] at three
  omega

end SuccessorPaths

namespace RootLibrary

theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 2 * q + 1 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (2 * q + 1) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((((2 * q + 1 : ℕ) : ℚ) + 1) / (((2 * q + 1 : ℕ) : ℚ) - 3)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ ((q : ℚ) + 1) / ((q : ℚ) - 3) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ ((a : ℚ) + 1) / ((a : ℚ) - 3) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem fiber_bound {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
  obtain ⟨a, ha⟩ : ∃ a, a + 1 = 2 * u := ⟨2 * u - 1, by omega⟩
  have htb := tail_bound Q.card Q a rfl (by omega)
    (fun q hq => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      have h2k : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hk
        simpa using this
      have : 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ h2k
      omega)
    (fun q hq q' hq' hlt => by
      obtain ⟨k, hk, he⟩ := hQ q hq
      obtain ⟨k', hk', he'⟩ := hQ q' hq'
      have hkk : k < k' := by
        by_contra hcon
        have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
      have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 1) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      rw [pow_succ] at this
      linarith)
  refine htb.trans ?_
  have haq : (a : ℚ) + 1 = 2 * (u : ℚ) := by exact_mod_cast ha
  have huq : (3 : ℚ) ≤ (u : ℚ) := by exact_mod_cast hu
  have e : (a : ℚ) = 2 * (u : ℚ) - 1 := by linarith
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤ 2048 / 2047 := by
    have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨h1, by omega⟩
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 8191), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 8191 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity

theorem B_nonneg {q : ℕ} (hq : 1 ≤ q) : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
  have : (1 : ℚ) ≤ q := by exact_mod_cast hq
  exact div_nonneg (by linarith) (by linarith)

theorem zleaf_bound {z : ℕ} (hz : 4 ≤ z) (i : ℕ) (hi : 1 ≤ i) (L : Finset ℕ)
    (hL : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ i ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ i) / ((z : ℚ) ^ i - 3) := by
  choose! K J hKJ using hL
  have hzi : ∀ j, i ≤ j → 4 ≤ z ^ j := fun j hj => by
    calc 4 ≤ z := hz
      _ = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  rw [← Finset.prod_fiberwise_of_maps_to (g := J) (t := L.image J)
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  have hfib : ∀ j ∈ L.image J, ∏ q ∈ L.filter (fun q => J q = j),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((z : ℚ) ^ j) / ((z : ℚ) ^ j - 2) := by
    intro j hj
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ z ^ (J q0) := by have := hzi _ (hKJ q0 hq0).2.1; omega
    have h := fiber_bound h3 (L.filter (fun q => J q = J q0)) (fun q hq => by
      obtain ⟨hqL, hJ⟩ := Finset.mem_filter.mp hq
      exact ⟨K q, (hKJ q hqL).1, by rw [← hJ]; exact (hKJ q hqL).2.2⟩)
    push_cast at h
    exact h
  refine (Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun q hq => ?_) hfib).trans ?_
  · obtain ⟨hk, hj, he⟩ := hKJ q (Finset.mem_filter.mp hq).1
    have h1 : 2 ^ 1 ≤ 2 ^ K q := Nat.pow_le_pow_right (by norm_num) hk
    have h2 : 1 ≤ z ^ J q := Nat.one_le_pow _ _ (by omega)
    have h3 := Nat.mul_le_mul h1 h2
    exact B_nonneg (by omega)
  · have hg := geom_bound (z := z) (c := 2) (v := 1) (by omega) (L.image J).card (L.image J) i rfl
      (by have := hzi i le_rfl; omega)
      (fun j hj => by
        obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hj
        exact (hKJ q0 hq0).2.1)
    simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at hg
    norm_num at hg ⊢
    exact hg

end RootLibrary

namespace GraphLibrary

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem two_pow_mul_pow_of_odd_primes_eq {M z : ℕ} (hM : M ≠ 0)
    (h : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ M → c = z) : ∃ k j, M = 2 ^ k * z ^ j := by
  have hmul := Nat.ordProj_mul_ordCompl_eq_self M 2
  have hu0 : M / 2 ^ M.factorization 2 ≠ 0 := (Nat.ordCompl_pos 2 hM).ne'
  have hodd : ¬ 2 ∣ M / 2 ^ M.factorization 2 := Nat.not_dvd_ordCompl Nat.prime_two hM
  have hu := Nat.eq_prime_pow_of_unique_prime_dvd (p := z) hu0 (fun {d} hd hdd =>
    h d hd (fun h2 => hodd (h2 ▸ hdd)) (hdd.trans (Nat.ordCompl_dvd M 2)))
  exact ⟨M.factorization 2, _, by rw [← hu]; exact hmul.symm⟩

theorem zleaf_form {q z : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2)
    (hleaf : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({z} : Finset ℕ))
    (hnm : ¬ ∃ k, q + 1 = 2 ^ k) : ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := z) (by omega)
    (fun c hc hc2 hcd => Finset.mem_singleton.mp (hleaf c hc hc2 hcd))
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h' | h'
    · exact absurd h' hq2
    · exact h'
  have hzodd : z % 2 = 1 := by
    rcases hz.eq_two_or_odd with h' | h'
    · exact absurd h' hz2
    · exact h'
  refine ⟨k, j, ?_, ?_, hkj⟩
  · by_contra hk
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, one_mul] at hkj
    have : (z ^ j) % 2 = 1 := by
      simp [Nat.pow_mod, hzodd]
    omega
  · by_contra hj
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    exact hnm ⟨k, hkj⟩

end GraphLibrary


namespace SplitRootBounds
open Finset

theorem bounded_union {w : ℕ → ℚ} {A C : ℕ → Prop} {u v : ℚ}
    (hu : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w A u) (hv : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w C v) (non : ∀ q, 0 ≤ w q) :
    (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => A q ∨ C q) (u*v) := by
  classical
  refine ⟨mul_nonneg hu.1 hv.1,?_⟩
  intro L mem
  rw [← Finset.prod_filter_mul_prod_filter_not L A w]
  apply mul_le_mul (hu.2 _ (fun q h => (Finset.mem_filter.mp h).2))
    (hv.2 _ (fun q h => (mem q (Finset.mem_filter.mp h).1).resolve_left (Finset.mem_filter.mp h).2))
    (Finset.prod_nonneg fun q _ => non q) hu.1

theorem small_bound {w : ℕ → ℚ} (hw : ∀ q, 1 ≤ w q) (S : Finset ℕ) :
    (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => q ∈ S) (∏ q ∈ S, w q) := by
  refine ⟨Finset.prod_nonneg (fun q _ => (hw q).trans' (by decide)),?_⟩
  intro L sub
  exact Finset.prod_le_prod_of_subset_of_one_le sub (fun q _ => (hw q).trans' (by decide)) (fun q _ _ => hw q)

theorem mer_bound {w : ℕ → ℚ} (lo : ∀ q, 1 ≤ w q) (hi : ∀ q, 2 ≤ q → w q ≤ (fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q) :
    (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => q.Prime ∧ ∃ k, q+1=2^k)
      ((w 3*w 7*w 31*w 127)*(2048/2047)) := by
  refine ⟨by have := lo 3; have := lo 7; have := lo 31; have := lo 127; positivity,?_⟩
  intro L h
  exact RootLibrary.mersenne_bound w L (fun q hq => (h q hq).1) (fun q hq => (h q hq).2)
    (fun q hq => ⟨lt_of_lt_of_le (by decide) (lo q),hi q (h q hq).1.two_le⟩)
    ⟨lo 3,lo 7,lo 31,lo 127⟩

theorem high_j {w : ℕ → ℚ} (lo : ∀ q, 1 ≤ w q) (hi : ∀ q, 2 ≤ q → w q ≤ (fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q)
    {z : ℕ} (hz : 4≤z) : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => 2≤q ∧ ∃ k j : ℕ, 1≤k ∧ 3≤j ∧ q+1=2^k*z^j)
    ((z:ℚ)^3/((z:ℚ)^3-3)) := by
  have zq : (4:ℚ) ≤ z := by exact_mod_cast hz
  refine ⟨div_nonneg (by positivity) (by nlinarith [sq_nonneg ((z:ℚ)-4),mul_nonneg (sq_nonneg (z:ℚ)) (show (0:ℚ) ≤ z-4 by linarith)]),?_⟩
  intro L h
  exact (Finset.prod_le_prod (fun q _ => (lo q).trans' (by decide)) (fun q hq => hi q (h q hq).1)).trans
    (RootLibrary.zleaf_bound hz 3 (by decide) L (fun q hq => (h q hq).2))

theorem high_k {w : ℕ → ℚ} (lo : ∀ q, 1 ≤ w q) (hi : ∀ q, 2 ≤ q → w q ≤ (fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q)
    (v : ℕ) (vh : 3 ≤ v) : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => 2≤q ∧ ∃ k : ℕ, 1≤k ∧ q+1=2^k*v)
    ((v:ℚ)/((v:ℚ)-2)) := by
  have vq : (3:ℚ) ≤ v := by exact_mod_cast vh
  refine ⟨div_nonneg (by positivity) (by linarith),?_⟩
  intro L h
  exact (Finset.prod_le_prod (fun q _ => (lo q).trans' (by decide)) (fun q hq => hi q (h q hq).1)).trans
    (RootLibrary.fiber_bound vh L (fun q hq => (h q hq).2))

/-- Enumerate the small (k,j) rectangle exactly. The bulk uses three geometric
tails and the Mersenne bound, and is uniform over all finite prime supports. -/
theorem root_rectangle {w : ℕ → ℚ} {z : ℕ} (hz : 4≤z) (lo : ∀ q, 1 ≤ w q)
    (hi : ∀ q, 2≤q → w q ≤ (fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q) (S : Finset ℕ)
    (small : ∀ k ∈ Finset.range 13, 1≤k → ∀ j ∈ ({1,2}:Finset ℕ),
       let q := 2^k*z^j-1; q.Prime → q%3=1 → q∈S)
    (L : Finset ℕ) (root : ∀ q ∈ L, q.Prime ∧ q%3=1 ∧ ∃ k j : ℕ, 1≤k ∧ q+1=2^k*z^j) :
    ∏ q ∈ L, w q ≤
      ((((w 3*w 7*w 31*w 127)*(2048/2047))*(∏ q ∈ S,w q)) *
         (((z:ℚ)^3)/((z:ℚ)^3-3))) *
        (((4096*z:ℕ):ℚ)/(((4096*z:ℕ):ℚ)-2)) *
        (((4096*z^2:ℕ):ℚ)/(((4096*z^2:ℕ):ℚ)-2)) := by
  have nn q := (lo q).trans' (by decide : (0:ℚ)≤1)
  have H := bounded_union (bounded_union (bounded_union (bounded_union (mer_bound lo hi)
      (small_bound lo S) nn) (high_j lo hi hz) nn) (high_k lo hi (4096*z) (by omega)) nn)
      (high_k lo hi (4096*z^2) (by nlinarith [sq_nonneg (z:ℤ)])) nn
  apply H.2 L
  intro q hq
  obtain ⟨pr,mod3,k,j,kpos,eq⟩ := root q hq
  by_cases J : 3≤j
  · exact Or.inl (Or.inl (Or.inr ⟨pr.two_le,k,j,kpos,J,eq⟩))
  by_cases j0 : j=0
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨pr,k,by simpa [j0] using eq⟩)))
  have jmem : j∈({1,2}:Finset ℕ) := by simp; omega
  by_cases K : k≤12
  · have h := small k (Finset.mem_range.mpr (by omega)) kpos j jmem
    have eq' : 2^k*z^j-1=q := by omega
    dsimp only at h
    rw [eq'] at h
    exact Or.inl (Or.inl (Or.inl (Or.inr (h pr mod3))))
  have ind : 1≤k-12 := by omega
  have eq' : q+1=2^(k-12)*(4096*z^j) := by
    calc q+1 = 2^((k-12)+12)*z^j := by rwa [Nat.sub_add_cancel (by omega)]
         _ = _ := by rw [pow_add]; ring
  simp only [Finset.mem_insert,Finset.mem_singleton] at jmem
  rcases jmem with rfl|rfl
  · exact Or.inl (Or.inr ⟨pr.two_le,k-12,ind,by simpa using eq'⟩)
  · exact Or.inr ⟨pr.two_le,k-12,ind,eq'⟩

end SplitRootBounds

namespace SplitForest
open Finset

theorem abundance {n z x : ℕ} (hn : n ≠ 0) (bal : (fun (n : ℕ) => (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) n)
    (hz : z%3=1) (hx : x%3=2) (xl : 2<x) (zl : 3<z)
    (h2 : 2∈n.primeFactors) (h3 : 3∈n.primeFactors) (hmz : z∈n.primeFactors)
    (hmx : x∈n.primeFactors) (thin : ∀ r ∈ n.primeFactors, r≠2 → r≠z → n.factorization r=1) :
    (1+1/(2:ℚ)^n.factorization 2)*(1+1/(z:ℚ)^n.factorization z)*(4/3)*
      (1+1/(x:ℚ))*(∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, (1+1/(p:ℚ))) = 2 := by
  let F (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have all : ∏ p ∈ n.primeFactors, F p = 2 := by
    have product : ∏ p ∈ n.primeFactors, p^n.factorization p=n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have step : ∏ p ∈ n.primeFactors, F p =
        (∏ p ∈ n.primeFactors, ((1+p^n.factorization p : ℕ):ℚ)) /
        ∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ):ℚ) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have pos := (Nat.prime_of_mem_primeFactors hp).pos
      have nz : (p:ℚ)^n.factorization p ≠ 0 := by positivity
      dsimp [F]
      push_cast
      field_simp
      ring
    rw [step, ← Nat.cast_prod, ← Nat.cast_prod,bal,product]
    push_cast
    field_simp
  have sub : ({2,z,3,x}:Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have split := Finset.prod_sdiff (f:=F) sub
  have zx : z≠x := by omega
  have x3 : x≠3 := by omega
  have fixed : ∏ p ∈ ({2,z,3,x}:Finset ℕ), F p= F 2*F z*(4/3)*(1+1/(x:ℚ)) := by
    simp [F,Finset.prod_insert,show (2:ℕ)≠z by omega,show (2:ℕ)≠x by omega,
      show z≠3 by omega,zx,x3.symm,thin 3 h3 (by decide) (by omega),
      thin x hmx (by omega) zx.symm]
    ring
  have simple : ∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, F p = ∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, (1+1/(p:ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [] at hp
    simp [F,thin p (Nat.mem_primeFactors.mpr hp.1) hp.2.1 hp.2.2.1]
  change (∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, F p) * _ = _ at split
  rw [simple,fixed,all] at split
  exact (mul_comm _ _).trans split

/-- A product over the actual split prime support is (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) by products over
roots whose successors have the form 2^k z^j. -/
theorem bound {z : ℕ} {P : Finset ℕ} (hz : z.Prime) (zl : 2<z)
    (prime : ∀ p∈P,p.Prime ∧ 2<p ∧ p%3=1)
    (closed : ∀ p∈P, ∀ q, q.Prime → 2<q → q≠z → q∣p+1 → q∈P)
    (single : ∀ p∈P,∀ r∈P,∀ q∈P,q∣p+1 → q∣r+1 → p=r)
    (w : ℕ → ℚ) (low : ∀ p∈P,1+1/(p:ℚ) ≤ w p)
    (step : ∀ p∈P,∀ c∈P,c∣p+1 →
      (∀ u, u.Prime → u≠2 → u≠z → u∣p+1 → c≤u) →
      (1+1/(c:ℚ))*w p≤w c) :
    ∃ L : Finset ℕ, L⊆P ∧
      (∀ q∈L, q.Prime ∧ q%3=1 ∧ ∃ k j : ℕ, 1≤k ∧ q+1=2^k*z^j) ∧
      ∏ p∈P,(1+1/(p:ℚ)) ≤ ∏ q∈L,w q := by
  obtain ⟨g,hg⟩ := GraphLibrary.exists_child {z}
  have nz {p} (gp : g p ∈ P) : g p ≠ 1 := (prime _ gp).1.ne_one
  have gp {p} (hp : p∈P) (ne : g p≠1) : g p∈P := by
    obtain ⟨pr,nt,nz⟩ := (hg p).2.2.1 ne
    exact closed p hp _ pr (by have := pr.two_le; omega) (by simpa using nz) (hg p).1
  refine ⟨P.filter (fun p => g p∉P),Finset.filter_subset _ _,?_,?_⟩
  · intro q hq
    obtain ⟨mem,ng⟩ := Finset.mem_filter.mp hq
    obtain ⟨pr,large,res⟩ := prime q mem
    refine ⟨pr,res,?_⟩
    have g1 : g q=1 := by by_contra nh; exact ng (gp mem nh)
    by_cases pure : ∃ k, q+1=2^k
    · obtain ⟨k,hk⟩ := pure
      have hpos : k≠0 := by
        rintro rfl
        simp only [pow_zero] at hk
        omega
      exact ⟨k,0,by omega,by simpa using hk⟩
    · obtain ⟨k,j,hk,_,eq⟩ := GraphLibrary.zleaf_form hz (by omega) pr (by omega) ((hg q).2.1 g1) pure
      exact ⟨k,j,hk,eq⟩
  · apply GraphLibrary.path_bound g w P.card P rfl (fun p hp => (prime p hp).1.pos) _ _ low
    · intro p hp gp
      apply step p hp (g p) gp (hg p).1
      intro u pu u2 uz div
      exact (hg p).2.2.2 u pu u2 (by simpa using uz) div
    · intro p hp gmem
      have h := GraphLibrary.two_mul_le (prime _ gmem).1 (by have := (prime _ gmem).2.1; omega)
        (prime p hp).1 (by have := (prime p hp).2.1; omega) (hg p).1
      have := (prime _ gmem).2.1
      omega
    · intro p hp r hr gmem eq
      exact single p hp r hr _ gmem (hg p).1 (eq ▸ (hg r).1)

end SplitForest

namespace SplitSetting
open Finset SplitForest
theorem vertex {n z x p : ℕ} : p∈(fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x ↔
    p∈n.primeFactors ∧ p≠2 ∧ p≠z ∧ p≠3 ∧ p≠x := by
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or]


end SplitSetting
end Core19Library



namespace Core11

open Finset Core19Library

theorem eleven_not_seed {a : ℕ} (even : Even a) : ¬11∣1+2^a := by
  obtain ⟨k,hk⟩ := even
  have eq : a=2*k := by omega
  have reduce : 4^k % 11 = 4^(k%5)%11 := by
    calc
      _ = (4^(k%5)*(4^5)^(k/5))%11 := by
        congr 1
        rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ = _ := by norm_num [Nat.mul_mod,Nat.pow_mod]
  intro div
  have zero := Nat.mod_eq_zero_of_dvd div
  rw [eq,pow_mul] at zero
  norm_num only [Nat.reducePow] at zero
  rw [Nat.add_mod,reduce] at zero
  have lt := Nat.mod_lt k (by decide : 0<5)
  have possibilities : 4^(k%5)%11=1 ∨ 4^(k%5)%11=4 ∨
      4^(k%5)%11=5 ∨ 4^(k%5)%11=9 ∨ 4^(k%5)%11=3 := by
    interval_cases h : k%5 <;> norm_num [h]
  rcases possibilities with h|h|h|h|h <;> omega

private theorem inert_witness (k : ℕ) (res : k%3=2) :
    ∃ p : ℕ,p.Prime ∧ p∣k ∧ p%3=2 := by
  induction k using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl _,res⟩
  | mul a b ha hb =>
    rw [Nat.mul_mod] at res
    by_cases ar : a%3=2
    · obtain ⟨p,hp,div,m⟩ := ha ar
      exact ⟨p,hp,dvd_mul_of_dvd_left div _,m⟩
    · have br : b%3=2 := by
        have h₁ := Nat.mod_lt a (by decide : 0<3)
        have h₂ := Nat.mod_lt b (by decide : 0<3)
        interval_cases (a%3) <;> interval_cases (b%3) <;> simp_all
      obtain ⟨p,hp,div,m⟩ := hb br
      exact ⟨p,hp,dvd_mul_of_dvd_right div _,m⟩

theorem supplier_mem {n p q : ℕ} (hn : n≠0) (bal : (fun (n : ℕ) => (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) n)
    (hp : p∈n.primeFactors) (hq : q.Prime) (large : 2<q)
    (hd : q∣1+p^n.factorization p) : q∈n.primeFactors := by
  have d : q∣2*n := by rw [←bal]; exact hd.trans (Finset.dvd_prod_of_mem _ hp)
  exact Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp d).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) large),hn⟩

theorem context_of_balanced {n : ℕ} (hn : n≠0) (bal : (fun (n : ℕ) => (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) n)
    (unique : ∀ p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (even : Even (n.factorization 2)) (five : 5∣n)
    (big : 32≤n.factorization 2) (exponent : n.factorization 11=2) : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n := by
  obtain ⟨pr,z2,sq⟩ := (unique 11).mpr rfl
  have zm := Nat.mem_primeFactors.mpr
    ⟨pr,(dvd_pow_self 11 (by decide : (2:ℕ)≠0)).trans sq,hn⟩
  have two := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega : n.factorization 2≠0),hn⟩
  have fm : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,five,hn⟩
  have thin (p : ℕ) (mem : p∈n.primeFactors) (p2 : p≠2) (pz : p≠11) :
      n.factorization p=1 := by
    have q := Nat.prime_of_mem_primeFactors mem
    have lo := q.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
    have hi : ¬2≤n.factorization p := fun hd =>
      pz ((unique p).mp ⟨q,p2,(q.pow_dvd_iff_le_factorization hn).mpr hd⟩)
    omega
  have ef : n.factorization 5=1 := thin 5 fm (by decide) (by decide)
  have three : 3∈n.primeFactors := supplier_mem hn bal fm (q:=3) (by decide)
    (by decide) (by norm_num [ef])
  have e3 : n.factorization 3=1 := thin 3 three (by decide) (by decide)
  obtain ⟨t,ht⟩ := even
  have aeq : n.factorization 2=2*t := by omega
  have ares : (1+2^n.factorization 2)%3=2 := by
    rw [aeq,pow_mul]
    norm_num [Nat.add_mod,Nat.pow_mod]
  obtain ⟨x,px,dx,rx⟩ := inert_witness _ ares
  have x2 : x≠2 := by
    intro eq
    subst x
    have d := dvd_pow_self 2 (by omega : n.factorization 2≠0)
    omega
  have xl : 2<x := by have := px.two_le; omega
  have xm := supplier_mem hn bal two px xl dx
  have x11 : x≠11 := by
    intro eq
    exact eleven_not_seed ⟨t,ht⟩ (eq ▸ dx)
  have ex := thin x xm x2 x11
  have d3 : 3∣1+x^n.factorization x := by rw [ex,pow_one]; omega
  have x5 : x=5 := SuccessorPaths.unique_parent hn bal xm fm Nat.prime_three
    (by decide) e3 d3 (by norm_num [ef])
  have seed : 5∣1+2^n.factorization 2 := x5 ▸ dx
  have reserved (r : ℕ) (rm : r∈n.primeFactors) (r2 : r≠2) (r11 : r≠11) :
      (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1) := by
    have er := thin r rm r2 r11
    constructor
    · intro d
      have d' : 5∣1+r^n.factorization r := by simpa [er,Nat.add_comm] using d
      exact r2 (SuccessorPaths.unique_parent hn bal rm two (by decide) (by decide) ef d' seed)
    · intro r5 d
      have d' : 3∣1+r^n.factorization r := by simpa [er,Nat.add_comm] using d
      exact r5 (SuccessorPaths.unique_parent hn bal rm fm Nat.prime_three (by decide)
        e3 d' (by norm_num [ef]))
  exact ⟨hn,bal,two,zm,fm,three,thin,seed,reserved,big,exponent⟩

theorem vertex {n p : ℕ} : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n ↔
    p∈n.primeFactors ∧ p≠2 ∧ p≠11 ∧ p≠3 ∧ p≠5 := by
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or]

theorem prime {n p} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) :
    p.Prime ∧ 2<p ∧ p%3=1 := by
  obtain ⟨hm,p2,pz,p3,px⟩ := vertex.mp hp
  have h := Nat.prime_of_mem_primeFactors hm
  have no3 := (ctx.2.2.2.2.2.2.2.2.1 p hm p2 pz).2 px
  have nd : ¬3∣p := fun d => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp d).symm
  have := h.two_le
  exact ⟨h,by omega,by omega⟩

theorem closed {n p q} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (pr : q.Prime) (large : 2<q) (qz : q≠11) (div : q∣p+1) : q∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  obtain ⟨hm,p2,pz,p3,px⟩ := vertex.mp hp
  have ep := ctx.2.2.2.2.2.2.1 p hm p2 pz
  have qm := supplier_mem ctx.1 ctx.2.1 hm pr large (by simpa [ep,Nat.add_comm] using div)
  obtain ⟨nx,n3⟩ := ctx.2.2.2.2.2.2.2.2.1 p hm p2 pz
  exact vertex.mpr ⟨qm,by omega,qz,
    fun eq => n3 px (eq ▸ div),fun eq => nx (eq ▸ div)⟩

theorem one_source {n p r q} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hr : r∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hq : q∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (dp : q∣p+1) (dr : q∣r+1) : p=r := by
  obtain ⟨pm,p2,pz,_,_⟩ := vertex.mp hp
  obtain ⟨rm,r2,rz,_,_⟩ := vertex.mp hr
  obtain ⟨qm,q2,qz,_,_⟩ := vertex.mp hq
  exact SuccessorPaths.unique_parent ctx.1 ctx.2.1 pm rm (prime ctx hq).1 (prime ctx hq).2.1
    (ctx.2.2.2.2.2.2.1 q qm q2 qz) (by simpa [ctx.2.2.2.2.2.2.1 p pm p2 pz,Nat.add_comm] using dp)
    (by simpa [ctx.2.2.2.2.2.2.1 r rm r2 rz,Nat.add_comm] using dr)

theorem no_square_in_successor {n p c} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : c∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) : ¬c^2∣p+1 := by
  intro d
  obtain ⟨pm,p2,pz,_,_⟩ := vertex.mp hp
  obtain ⟨cm,c2,cz,_,_⟩ := vertex.mp hc
  have prod : 1+p^n.factorization p∣2*n := by rw [←ctx.2.1]; exact Finset.dvd_prod_of_mem _ pm
  rw [ctx.2.2.2.2.2.2.1 p pm p2 pz,pow_one,Nat.add_comm] at prod
  have pr := (prime ctx hc).1
  have bound := (prime ctx hc).2.1
  have cop := pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) bound)
  have h := (pr.pow_dvd_iff_le_factorization ctx.1).mp
    ((cop.pow_left 2).dvd_of_dvd_mul_left (d.trans prod))
  have := ctx.2.2.2.2.2.2.1 c cm c2 cz
  omega

end Core11




namespace Core11
open Finset Core19Library

theorem abundance_general {n z x : ℕ} (hn : n ≠ 0) (bal : (fun (n : ℕ) => (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) n)
    (zx : z≠x) (x3 : x≠3) (xl : 2<x) (zl : 3<z)
    (h2 : 2∈n.primeFactors) (h3 : 3∈n.primeFactors) (hmz : z∈n.primeFactors)
    (hmx : x∈n.primeFactors) (thin : ∀ r ∈ n.primeFactors, r≠2 → r≠z → n.factorization r=1) :
    (1+1/(2:ℚ)^n.factorization 2)*(1+1/(z:ℚ)^n.factorization z)*(4/3)*
      (1+1/(x:ℚ))*(∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, (1+1/(p:ℚ))) = 2 := by
  let F (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  have all : ∏ p ∈ n.primeFactors, F p = 2 := by
    have product : ∏ p ∈ n.primeFactors, p^n.factorization p=n := by
      simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
    have step : ∏ p ∈ n.primeFactors, F p =
        (∏ p ∈ n.primeFactors, ((1+p^n.factorization p : ℕ):ℚ)) /
        ∏ p ∈ n.primeFactors, ((p^n.factorization p : ℕ):ℚ) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have pos := (Nat.prime_of_mem_primeFactors hp).pos
      have nz : (p:ℚ)^n.factorization p ≠ 0 := by positivity
      dsimp [F]
      push_cast
      field_simp
      ring
    rw [step, ← Nat.cast_prod, ← Nat.cast_prod,bal,product]
    push_cast
    field_simp
  have sub : ({2,z,3,x}:Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have split := Finset.prod_sdiff (f:=F) sub
  have fixed : ∏ p ∈ ({2,z,3,x}:Finset ℕ), F p= F 2*F z*(4/3)*(1+1/(x:ℚ)) := by
    simp [F,Finset.prod_insert,show (2:ℕ)≠z by omega,show (2:ℕ)≠x by omega,
      show z≠3 by omega,zx,x3.symm,thin 3 h3 (by decide) (by omega),
      thin x hmx (by omega) zx.symm]
    ring
  have simple : ∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, F p = ∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, (1+1/(p:ℚ)) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [] at hp
    simp [F,thin p (Nat.mem_primeFactors.mpr hp.1) hp.2.1 hp.2.2.1]
  change (∏ p ∈ (fun (n z x : ℕ) => n.primeFactors \ ({2,z,3,x}:Finset ℕ)) n z x, F p) * _ = _ at split
  rw [simple,fixed,all] at split
  exact (mul_comm _ _).trans split


theorem abundance {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) :
    (1+1/(2:ℚ)^n.factorization 2)*(1+1/(11:ℚ)^2)*(4/3)*(6/5)*
      (∏ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,(1+1/(p:ℚ))) = 2 := by
  have h := abundance_general (n:=n) (z:=11) (x:=5) ctx.1 ctx.2.1
    (by decide) (by decide) (by decide) (by decide)
    ctx.2.2.1 ctx.2.2.2.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2.2.1
  simpa only [Nat.cast_ofNat, ctx.2.2.2.2.2.2.2.2.2.2,
    show (1+1/(5:ℚ))=6/5 by norm_num] using h

/-- The exact repeated exponent two sharpens the simple support budget. -/
theorem subset_budget {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (S : Finset ℕ) (sub : S⊆(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) :
    ∏ p∈S,(1+1/(p:ℚ)) ≤ 605/488 := by
  have base : ∀ p : ℕ,(1:ℚ)≤1+1/(p:ℚ) := by
    intro p
    exact le_add_of_nonneg_right (by positivity)
  have ps := Finset.prod_le_prod_of_subset_of_one_le (f:=fun p : ℕ => 1+1/(p:ℚ)) sub
    (fun p _ => (base p).trans' (by decide)) (fun p _ _ => base p)
  have E := abundance ctx
  have u : (1:ℚ)≤1+1/(2:ℚ)^n.factorization 2 := le_add_of_nonneg_right (by positivity)
  have pos := Finset.prod_nonneg (s:=(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (f:=fun p : ℕ => 1+1/(p:ℚ))
    (fun p _ => (base p).trans' (by decide))
  norm_num only [show (1+1/(11:ℚ)^2)=122/121 by norm_num] at E
  apply ps.trans
  nlinarith [mul_nonneg (sub_nonneg.mpr u) pos]

end Core11




/-!
# Exact repeated-11 capacity

The (fun (n : ℕ) => (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) product gives total successor valuation at 11 at most two.
Once the simple component 43 is present, its successor consumes one unit;
no simple successor can then contain 11 squared. These lemmas are independent
of the numerical path bounds and use the exact core-exponent hypothesis.
-/

namespace Core11

open Finset Core19Library

/-- Any subset of the simple (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) spends at most the two available
units of 11-adic valuation. -/
theorem simple_budget {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) {Q : Finset ℕ}
    (sub : Q ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) :
    ∑ p ∈ Q, (p+1).factorization 11 ≤ 2 := by
  have sub' : Q ⊆ n.primeFactors := fun p hp => (vertex.mp (sub hp)).1
  have bound := SuccessorBudgets.budget ctx.1 ctx.2.1 sub' 11
  have eq : (∑ p ∈ Q, (1+p^n.factorization p).factorization 11) =
      ∑ p ∈ Q, (p+1).factorization 11 := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨pm,p2,p11,_,_⟩ := vertex.mp (sub hp)
    rw [ctx.2.2.2.2.2.2.1 p pm p2 p11, pow_one, Nat.add_comm]
  rw [eq, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬11∣2),
    ctx.2.2.2.2.2.2.2.2.2.2, zero_add] at bound
  exact bound

/-- The successor of 43 has already spent one 11-unit, so no simple
successor can contain a square of 11. -/
theorem no_square_eleven_of_43 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (h43 : 43 ∈ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) {p : ℕ} (hp : p ∈ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) :
    ¬11^2 ∣ p+1 := by
  intro div
  have ne : p ≠ 43 := by
    rintro rfl
    norm_num at div
  have sub : ({p,43} : Finset ℕ) ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact mem_singleton.mp hq ▸ h43
  have bound := simple_budget ctx sub
  have b : (p+1).factorization 11 + (43+1).factorization 11 ≤ 2 := by
    simpa [ne] using bound
  have pr : Nat.Prime 11 := by decide
  have one : 0 < (43+1).factorization 11 :=
    pr.factorization_pos_of_dvd (by decide) (by decide)
  have two : 2 ≤ (p+1).factorization 11 :=
    (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp div
  omega

/-- Besides 43, at most one further simple vertex may supply 11. -/
theorem at_most_one_other_root {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (h43 : 43 ∈ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) {L : Finset ℕ}
    (sub : L ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (no43 : 43 ∉ L)
    (div : ∀ p ∈ L, 11 ∣ p+1) : L.card ≤ 1 := by
  have sub' : insert 43 L ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact h43
    · exact sub hp
  have bound := simple_budget ctx sub'
  rw [sum_insert no43] at bound
  have pr : Nat.Prime 11 := by decide
  have one : 0 < (43+1).factorization 11 :=
    pr.factorization_pos_of_dvd (by decide) (by decide)
  have count : L.card ≤ ∑ p ∈ L, (p+1).factorization 11 := by
    calc
      _ = ∑ _p ∈ L, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        exact pr.factorization_pos_of_dvd (by omega : p+1≠0) (div p hp)
  omega

/-- One simple successor cannot spend three units of the exact two-unit
11-adic capacity. -/
theorem no_cube_eleven {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) {p : ℕ}
    (hp : p ∈ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) : ¬11^3 ∣ p+1 := by
  intro div
  have sub : ({p} : Finset ℕ) ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by simpa using hp
  have bound : (p+1).factorization 11 ≤ 2 := by
    simpa using simple_budget ctx sub
  have pr : Nat.Prime 11 := by decide
  have three : 3 ≤ (p+1).factorization 11 :=
    (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp div
  omega

/-- At most one simple vertex may spend both available 11-units. -/
theorem at_most_one_square_root {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) {L : Finset ℕ}
    (sub : L ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : ∀ p ∈ L, 11^2 ∣ p+1) : L.card ≤ 1 := by
  have bound := simple_budget ctx sub
  have pr : Nat.Prime 11 := by decide
  have count : 2 * L.card ≤ ∑ p ∈ L, (p+1).factorization 11 := by
    calc
      _ = ∑ _p ∈ L, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        exact (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp (div p hp)
  omega

end Core11




namespace Core11.RootBounds
open Finset Core19Library

/-- Finite small-root enumeration plus the already checked doubling tail. -/
theorem family_bound (u a : ℕ) (ha : 4≤a) (S : Finset ℕ)
    (small : ∀ q k : ℕ,q.Prime → q+1=2^k*u → q<a → q∈S)
    (w : ℕ→ℚ) (lo : ∀ q,1≤w q) (hi : ∀ q,2≤q → w q≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q)
    (L : Finset ℕ) (root : ∀ q∈L,q.Prime ∧ ∃ k,q+1=2^k*u) :
    ∏ q∈L,w q ≤ (∏ q∈S,w q)*(((a:ℚ)+1)/((a:ℚ)-3)) := by
  have split := prod_filter_mul_prod_filter_not L (fun q => q<a) w
  have smallProd : ∏ q∈L.filter (fun q => q<a),w q ≤ ∏ q∈S,w q := by
    have sub : L.filter (fun q => q<a)⊆S := by
      intro q hq
      obtain ⟨mem,lt⟩ := mem_filter.mp hq
      obtain ⟨pr,k,eq⟩ := root q mem
      exact small q k pr eq lt
    exact prod_le_prod_of_subset_of_one_le sub (fun q _ => (lo q).trans' (by decide))
      (fun q _ _ => lo q)
  have tailProd : ∏ q∈L.filter (fun q => ¬q<a),w q ≤ ((a:ℚ)+1)/((a:ℚ)-3) := by
    have mem {q} (hq : q∈L.filter (fun q => ¬q<a)) : q∈L ∧ a≤q := by
      simpa only [mem_filter,not_lt] using hq
    have comp : ∏ q∈L.filter (fun q => ¬q<a),w q ≤
        ∏ q∈L.filter (fun q => ¬q<a),(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q := by
      exact prod_le_prod (fun q _ => (lo q).trans' (by decide))
        (fun q hq => hi q (root q (mem hq).1).1.two_le)
    apply comp.trans
    apply RootLibrary.tail_bound _ _ a rfl ha (fun q hq => (mem hq).2)
    intro q hq r hr lt
    obtain ⟨k,eq⟩ := (root q (mem hq).1).2
    obtain ⟨j,er⟩ := (root r (mem hr).1).2
    have kj : k<j := by
      by_contra h
      have hpow : 2^j≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_le_mul_right u hpow
      omega
    have hpow : 2^(k+1)≤2^j := Nat.pow_le_pow_right (by decide) (by omega)
    have step := Nat.mul_le_mul_right u hpow
    rw [pow_succ] at step
    nlinarith
  rw [←split]
  exact mul_le_mul smallProd tailProd
    (prod_nonneg fun q _ => (lo q).trans' (by decide))
    (prod_nonneg fun q _ => (lo q).trans' (by decide))

theorem mersenne_small {q k : ℕ} (pr : q.Prime) (eq : q+1=2^k)
    (lt : q<2097151) : q∈({3,7,31,127,8191,131071,524287}:Finset ℕ) := by
  have hk : k<21 := by
    by_contra h
    have hpow : 2^21≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  interval_cases k <;> simp_all [] <;> norm_num at pr

theorem linear_small {q k : ℕ} (pr : q.Prime) (eq : q+1=2^k*11)
    (lt : q<2883583) : q=43 := by
  have hk : k<18 := by
    by_contra h
    have hpow : 2^18≤2^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  interval_cases k <;> simp at eq <;> subst eq <;> first | rfl | norm_num at pr

theorem mersenne_bound (w : ℕ→ℚ) (lo : ∀ q,1≤w q)
    (hi : ∀ q,2≤q → w q≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q) (L : Finset ℕ)
    (root : ∀ q∈L,q.Prime ∧ ∃ k,q+1=2^k) :
    ∏ q∈L,w q ≤ (∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287) := by
  have h := family_bound 1 2097151 (by decide) ({3,7,31,127,8191,131071,524287}:Finset ℕ)
    (fun q k pr eq lt => mersenne_small pr (by simpa using eq) lt)
    w lo hi L (fun q hq => ⟨(root q hq).1,by simpa using (root q hq).2⟩)
  norm_num at h ⊢
  exact h

theorem linear_bound (w : ℕ→ℚ) (lo : ∀ q,1≤w q)
    (hi : ∀ q,2≤q → w q≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q) (L : Finset ℕ)
    (root : ∀ q∈L,q.Prime ∧ ∃ k,q+1=2^k*11) :
    ∏ q∈L,w q ≤ w 43*(720896/720895) := by
  have h := family_bound 11 2883583 (by decide) {43}
    (fun q k pr eq lt => mem_singleton.mpr (linear_small pr eq lt))
    w lo hi L root
  norm_num at h ⊢
  exact h

theorem square_bound {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (w : ℕ→ℚ)
    (lo : ∀ q,1≤w q) (hi : ∀ q,2≤q → w q≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q)
    (L : Finset ℕ) (sub : L⊆(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (root : ∀ q∈L,∃ k,1≤k ∧ q+1=2^k*11^2) :
    ∏ q∈L,w q ≤ 121/120 := by
  have card := at_most_one_square_root ctx sub (fun q hq => by
    obtain ⟨k,_,eq⟩ := root q hq
    exact ⟨2^k,by simpa [Nat.mul_comm] using eq⟩)
  by_cases ne : L.Nonempty
  · obtain ⟨q,hq⟩ := ne
    have subq : L⊆{q} := by
      intro p hp
      exact mem_singleton.mpr (card_le_one.mp card p hp q hq)
    have upper : ∏ p∈L,w p ≤ w q := by
      simpa using prod_le_prod_of_subset_of_one_le (f:=w) subq
        (fun p _ => (lo p).trans' (by decide)) (fun p _ _ => lo p)
    obtain ⟨k,hk,eq⟩ := root q hq
    have pow : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
    have large : 241≤q := by norm_num at eq; omega
    have bound := RootLibrary.B_anti (by decide : 2≤241) large
    norm_num at bound
    exact upper.trans ((hi q (by omega)).trans bound)
  · have empty : L=∅ := not_nonempty_iff_eq_empty.mp ne
    norm_num [empty]

end Core11.RootBounds




namespace Core11
open Finset Core19Library

theorem force31_61 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 31∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n ∧ 61∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  have d61 : 61∣1+11^n.factorization 11 := by rw [ctx.2.2.2.2.2.2.2.2.2.2]; norm_num
  have m61 := supplier_mem ctx.1 ctx.2.1 ctx.2.2.2.1 (q:=61) (by decide) (by decide) d61
  have v61 : 61∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := vertex.mpr ⟨m61,by decide,by decide,by decide,by decide⟩
  have e61 := ctx.2.2.2.2.2.2.1 61 m61 (by decide) (by decide)
  have m31 := supplier_mem ctx.1 ctx.2.1 m61 (q:=31) (by decide) (by decide)
    (by rw [e61]; norm_num)
  exact ⟨vertex.mpr ⟨m31,by decide,by decide,by decide,by decide⟩,v61⟩

theorem only31_supplier {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (div : 31∣p+1) : p=61 := by
  obtain ⟨h31,h61⟩ := force31_61 ctx
  exact one_source ctx hp h61 h31 div (by decide)

theorem no61_successor {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) : ¬61∣p+1 := by
  intro div
  obtain ⟨pm,p2,p11,_,_⟩ := vertex.mp hp
  have m61 := (vertex.mp (force31_61 ctx).2).1
  have e61 := ctx.2.2.2.2.2.2.1 61 m61 (by decide) (by decide)
  have eq := SuccessorPaths.unique_parent ctx.1 ctx.2.1 pm ctx.2.2.2.1 (q:=61)
    (by decide) (by decide) e61
    (by simpa [ctx.2.2.2.2.2.2.1 p pm p2 p11,Nat.add_comm] using div)
    (by rw [ctx.2.2.2.2.2.2.2.2.2.2]; norm_num)
  exact p11 eq

theorem no13 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 13∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  intro h13
  have h7 := closed ctx h13 (q:=7) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨h31,h61⟩ := force31_61 ctx
  have b := subset_budget ctx ({7,13,31,61}:Finset ℕ) (by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption)
  norm_num [Finset.prod_insert] at b

theorem no5_successor {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) : ¬5∣p+1 := by
  obtain ⟨pm,p2,p11,_,_⟩ := vertex.mp hp
  exact (ctx.2.2.2.2.2.2.2.2.1 p pm p2 p11).1

theorem no19 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 19∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  intro hp
  exact no5_successor ctx hp (by decide)

theorem no37 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 37∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  intro hp
  exact no19 ctx (closed ctx hp (q:=19) (by decide) (by decide) (by decide) (by decide))

theorem no73 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 73∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  intro hp
  exact no37 ctx (closed ctx hp (q:=37) (by decide) (by decide) (by decide) (by decide))

theorem no_inert {n q : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (res : q%3≠1) : q∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  intro hp
  exact res (prime ctx hp).2.2

theorem no67 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 67∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  intro hp
  exact no_inert ctx (q:=17) (by decide)
    (closed ctx hp (q:=17) (by decide) (by decide) (by decide) (by decide))

theorem no223_no307 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (h7 : 7∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (h43 : 43∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (h127 : 127∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) :
    223∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n ∧ 307∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  obtain ⟨h31,h61⟩ := force31_61 ctx
  have budget {q : ℕ} (hq : q∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) :=
    subset_budget ctx ({7,31,43,61,127,q}:Finset ℕ) (by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  constructor
  · intro h223
    have b := budget h223
    norm_num [Finset.prod_insert] at b
  · intro h307
    have b := budget h307
    norm_num [Finset.prod_insert] at b

theorem no8191 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (h7 : 7∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (h43 : 43∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (h127 : 127∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (h601 : 601∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (h1201 : 1201∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) : 8191∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  intro h8191
  obtain ⟨h31,h61⟩ := force31_61 ctx
  have b := subset_budget ctx ({7,31,43,61,127,601,1201,8191}:Finset ℕ) (by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption)
  norm_num [Finset.prod_insert] at b

theorem edge_multiplier {n p c : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : c∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : c∣p+1) :
    ∃ t : ℕ,p+1=t*c ∧ t%6=2 := by
  have pp := prime ctx hp
  have pc := prime ctx hc
  exact SuccessorPaths.multiplier
    (Nat.odd_iff.mp (pp.1.odd_of_ne_two (by have := pp.2.1; omega)))
    (Nat.odd_iff.mp (pc.1.odd_of_ne_two (by have := pc.2.1; omega)))
    pp.2.2 pc.2.2 div

end Core11




namespace Core11.RootBounds
open Finset Core19Library Core19Library.SplitRootBounds

theorem all_roots_bound {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (w : ℕ→ℚ)
    (lo : ∀ q,1≤w q) (hi : ∀ q,2≤q → w q≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q)
    (L : Finset ℕ) (sub : L⊆(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (root : ∀ q∈L,q.Prime ∧ q%3=1 ∧ ∃ k j,1≤k ∧ q+1=2^k*11^j) :
    ∏ q∈L,w q ≤
      ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287)) *
        (w 43*(720896/720895)) * (121/120) := by
  have non q : (0:ℚ)≤w q := (lo q).trans' (by decide)
  have b0 : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => q.Prime ∧ ∃ k,q+1=2^k)
      ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287)) := by
    refine ⟨mul_nonneg (prod_nonneg fun q _ => non q) (by norm_num),?_⟩
    intro T hT
    exact mersenne_bound w lo hi T hT
  have b1 : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => q.Prime ∧ ∃ k,q+1=2^k*11)
      (w 43*(720896/720895)) := by
    exact ⟨mul_nonneg (non 43) (by norm_num),fun T hT => linear_bound w lo hi T hT⟩
  have b2 : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => q∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n ∧ ∃ k,1≤k ∧ q+1=2^k*11^2) (121/120) := by
    refine ⟨by norm_num,?_⟩
    intro T hT
    exact square_bound ctx w lo hi T (fun q hq => (hT q hq).1) (fun q hq => (hT q hq).2)
  have bound := bounded_union (bounded_union b0 b1 non) b2 non
  apply bound.2 L
  intro q hq
  obtain ⟨pr,_,k,j,hk,eq⟩ := root q hq
  have jle : j≤2 := by
    by_contra h
    have dj : 11^j∣q+1 := ⟨2^k,by simpa [Nat.mul_comm] using eq⟩
    exact no_cube_eleven ctx (sub hq) ((pow_dvd_pow 11 (by omega : 3≤j)).trans dj)
  by_cases j0 : j=0
  · subst j
    exact Or.inl (Or.inl ⟨pr,k,by simpa using eq⟩)
  by_cases j1 : j=1
  · subst j
    exact Or.inl (Or.inr ⟨pr,k,by simpa using eq⟩)
  have j2 : j=2 := by omega
  subst j
  exact Or.inr ⟨sub hq,k,hk,eq⟩

theorem all_roots_bound_of_43 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (h43 : 43∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (w : ℕ→ℚ) (lo : ∀ q,1≤w q) (hi : ∀ q,2≤q → w q≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) q)
    (L : Finset ℕ) (sub : L⊆(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (root : ∀ q∈L,q.Prime ∧ q%3=1 ∧ ∃ k j,1≤k ∧ q+1=2^k*11^j) :
    ∏ q∈L,w q ≤
      ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287)) * (w 43*(720896/720895)) := by
  have non q : (0:ℚ)≤w q := (lo q).trans' (by decide)
  have b0 : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => q.Prime ∧ ∃ k,q+1=2^k)
      ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287)) := by
    refine ⟨mul_nonneg (prod_nonneg fun q _ => non q) (by norm_num),?_⟩
    intro T hT
    exact mersenne_bound w lo hi T hT
  have b1 : (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) w (fun q => q.Prime ∧ ∃ k,q+1=2^k*11)
      (w 43*(720896/720895)) := by
    exact ⟨mul_nonneg (non 43) (by norm_num),fun T hT => linear_bound w lo hi T hT⟩
  apply (bounded_union b0 b1 non).2 L
  intro q hq
  obtain ⟨pr,_,k,j,hk,eq⟩ := root q hq
  have jle : j≤1 := by
    by_contra h
    have dj : 11^j∣q+1 := ⟨2^k,by simpa [Nat.mul_comm] using eq⟩
    exact no_square_eleven_of_43 ctx h43 (sub hq) ((pow_dvd_pow 11 (by omega : 2≤j)).trans dj)
  by_cases j0 : j=0
  · subst j
    exact Or.inl ⟨pr,k,by simpa using eq⟩
  have j1 : j=1 := by omega
  subst j
  exact Or.inr ⟨pr,k,by simpa using eq⟩

/-- A rational root bound contradicts the exact unitary abundance. -/
theorem contradiction {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (w : ℕ→ℚ)
    (low : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,1+1/(p:ℚ)≤w p)
    (step : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,∀ c∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,c∣p+1 →
      (∀ u,u.Prime → u≠2 → u≠11 → u∣p+1 → c≤u) →
      (1+1/(c:ℚ))*w p≤w c)
    (C : ℚ)
    (rootBound : ∀ L : Finset ℕ,L⊆(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n →
      (∀ q∈L,q.Prime ∧ q%3=1 ∧ ∃ k j,1≤k ∧ q+1=2^k*11^j) →
      ∏ q∈L,w q≤C)
    (numeric : (1+1/(2:ℚ)^32)*(122/121)*(8/5)*C<2) : False := by
  obtain ⟨L,sub,roots,paths⟩ := SplitForest.bound (z:=11) (P:=(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (by decide) (by decide) (fun p hp => Core11.prime ctx hp)
    (fun p hp q pr large ne div => closed ctx hp pr large ne div)
    (fun p hp r hr q hq => one_source ctx hp hr hq) w low step
  have bound := paths.trans (rootBound L sub roots)
  have eq := abundance ctx
  have E : (1+1/(2:ℚ)^n.factorization 2)*(122/121)*(8/5)*
      (∏ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,(1+1/(p:ℚ)))=2 := by nlinarith [eq]
  have a2 : (2:ℚ)^32≤2^n.factorization 2 := pow_le_pow_right₀ (by norm_num) ctx.2.2.2.2.2.2.2.2.2.1
  have afactor : 1+1/(2:ℚ)^n.factorization 2≤1+1/(2:ℚ)^32 :=
    add_le_add (le_refl (1:ℚ)) (one_div_le_one_div_of_le (by positivity) a2)
  have pref : (1+1/(2:ℚ)^n.factorization 2)*(122/121)*(8/5)≤
      (1+1/(2:ℚ)^32)*(122/121)*(8/5) := by gcongr
  have combined := mul_le_mul pref bound
    (prod_nonneg (s:=(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (f:=fun p : ℕ => 1+1/(p:ℚ)) (fun p _ => by positivity))
    (by positivity)
  rw [E] at combined
  exact (not_lt_of_ge combined) numeric

end Core11.RootBounds




/-!
# The eleven possible small cofactors for a least-parent edge from 127

The arithmetic classification is independent of the path-weight estimates.
The support restriction comes from the final forced-support abundance gap,
least-parent choice, and the saturated supplier of 601.
-/

namespace Core11

open Finset Core19Library

/-- A cofactor with only the possible prime factors 2,11,1201 has just
eleven possibilities below the chosen cutoff. -/
theorem cofactor127_of_prime_support {t : ℕ}
    (pos : 0 < t) (bound : t < 6146) (residue : t % 6 = 2)
    (support : ∀ q : ℕ, q.Prime → q ∣ t → q=2 ∨ q=11 ∨ q=1201)
    (square : ¬11^2 ∣ t) : t ∈ ({2,8,32,44,128,176,512,704,2048,2402,2816}:Finset ℕ) := by
  by_cases last : 1201 ∣ t
  · obtain ⟨s,eq⟩ := last
    have small : s ≤ 5 := by nlinarith
    have congr : s % 6 = 2 := by simpa [eq,Nat.mul_mod] using residue
    have value : s=2 := by omega
    norm_num [eq,value]
  · obtain ⟨k,j,eq⟩ := GraphLibrary.two_pow_mul_pow_of_odd_primes_eq
      (M:=t) (z:=11) (by omega) (fun q pr q2 div => by
        rcases support q pr div with two | eleven | other
        · exact (q2 two).elim
        · exact eleven
        · exact (last (other ▸ div)).elim)
    have smallj : j ≤ 1 := by
      by_contra! two
      apply square
      rw [eq]
      exact dvd_mul_of_dvd_right (pow_dvd_pow 11 (by omega : 2≤j)) _
    have smallk : k ≤ 12 := by
      have lower : 2^k ≤ t := by
        rw [eq]
        exact Nat.le_mul_of_pos_right _ (pow_pos (by decide : 0<11) _)
      by_contra! large
      have power : 2^13 ≤ 2^k := Nat.pow_le_pow_right (by decide) large
      norm_num at power
      omega
    interval_cases k <;> interval_cases j <;>
      simp_all []

/-- Once the seven forced (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) occur, the exact abundance budget
excludes every additional vertex up to 22000. -/
theorem small_vertex_of_forced127 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (forced : ({7,31,43,61,127,601,1201}:Finset ℕ) ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    {q : ℕ} (hq : q∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (small : q≤22000) :
    q∈({7,31,43,61,127,601,1201}:Finset ℕ) := by
  by_contra outside
  have sub : insert q ({7,31,43,61,127,601,1201}:Finset ℕ) ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact hq
    · exact forced hp
  have bound := subset_budget ctx _ sub
  rw [prod_insert outside] at bound
  norm_num [Finset.prod_insert] at bound
  have positive : 0 < (q:ℚ) := by exact_mod_cast (prime ctx hq).1.pos
  have small' : (q:ℚ) ≤ 22000 := by exact_mod_cast small
  have reciprocal : (1:ℚ)/22000 ≤ 1/(q:ℚ) :=
    one_div_le_one_div_of_le positive small'
  norm_num only [one_div] at reciprocal
  linarith

private theorem six_residue {p : ℕ} (h2 : p%2=1) (h3 : p%3=1) : p%6=1 := by
  omega

/-- The final forced support makes every least-parent edge from 127
have multiplier at least 6146. -/
theorem large_child127 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (forced : ({7,31,43,61,127,601,1201}:Finset ℕ) ⊆ (fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    {p : ℕ} (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 127∣p+1)
    (least : ∀ u : ℕ, u.Prime → u≠2 → u≠11 → u∣p+1 → 127≤u) :
    6146*127 ≤ p+1 := by
  by_contra! small
  obtain ⟨t,eq⟩ := div
  have tpos : 0<t := by omega
  have tsmall : t<6146 := by omega
  have td : t∣p+1 := by rw [eq]; exact dvd_mul_left _ _
  have pm := prime ctx hp
  have odd := pm.1.mod_two_eq_one_iff_ne_two.mpr (ne_of_gt pm.2.1)
  have pmod := six_residue odd pm.2.2
  have residue : t%6=2 := by
    have m := congrArg (fun x : ℕ => x%6) eq
    simpa [Nat.add_mod,Nat.mul_mod,pmod] using m.symm
  have h43 : 43∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := forced (by norm_num)
  have h127 : 127∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := forced (by norm_num)
  have h601 : 601∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := forced (by norm_num)
  have h1201 : 1201∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := forced (by norm_num)
  have square : ¬11^2∣t := fun d => no_square_eleven_of_43 ctx h43 hp (d.trans td)
  have support : ∀ q : ℕ, q.Prime → q∣t → q=2 ∨ q=11 ∨ q=1201 := by
    intro q pr dq
    by_cases q2 : q=2
    · exact Or.inl q2
    by_cases q11 : q=11
    · exact Or.inr (Or.inl q11)
    have qbig : 2<q := lt_of_le_of_ne pr.two_le (Ne.symm q2)
    have dp := dq.trans td
    have qm := closed ctx hp pr qbig q11 dp
    have qsmall : q≤22000 := (Nat.le_of_dvd tpos dq).trans
      (tsmall.le.trans (by decide : 6146≤22000))
    have cases := small_vertex_of_forced127 ctx forced qm qsmall
    have lower := least q pr q2 q11 dp
    simp only [mem_insert,mem_singleton] at cases
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num at lower
    · norm_num at lower
    · norm_num at lower
    · norm_num at lower
    · exfalso
      apply no_square_in_successor ctx hp h127
      rw [pow_two,eq]
      exact mul_dvd_mul_left 127 dq
    · have same : p=1201 := one_source ctx hp h1201 h601 dp (by norm_num)
      have bad : 127∣1201+1 := same ▸ (show 127∣p+1 from ⟨t,eq⟩)
      norm_num at bad
    · exact Or.inr (Or.inr rfl)
  have cases := cofactor127_of_prime_support tpos tsmall residue support square
  have composite : ¬(127*t-1).Prime := by
    simp only [mem_insert,mem_singleton] at cases
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  have value : p=127*t-1 := Nat.eq_sub_of_add_eq eq
  exact composite (value ▸ pm.1)

end Core11




/-! Exact finite least-parent child exclusions for the repeated-11-square
family. These lemmas do not assume numerical path estimates. -/

namespace Core11
open Finset Core19Library

private theorem cofactor_lt62 {t : ℕ} (bound : t<62) (res : t%6=2)
    (least : ∀ q : ℕ,q.Prime → q≠2 → q≠11 → q∣t → 43≤q) :
    t=2 ∨ t=8 ∨ t=32 ∨ t=44 := by
  have no5 : ¬5∣t := by intro h; have := least 5 (by decide) (by decide) (by decide) h; omega
  have no7 : ¬7∣t := by intro h; have := least 7 (by decide) (by decide) (by decide) h; omega
  have no13 : ¬13∣t := by intro h; have := least 13 (by decide) (by decide) (by decide) h; omega
  have no19 : ¬19∣t := by intro h; have := least 19 (by decide) (by decide) (by decide) h; omega
  have cases : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 ∨ t=32 ∨ t=38 ∨ t=44 ∨ t=50 ∨ t=56 := by
    omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at *

private theorem small_multiplier62 {n p c : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : c∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : c∣p+1)
    (large : 43≤c)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → c≤u)
    (small : p+1<62*c) :
    ∃ t : ℕ,p+1=t*c ∧ (t=2 ∨ t=8 ∨ t=32 ∨ t=44) := by
  obtain ⟨t,eq,res⟩ := edge_multiplier ctx hp hc div
  have bound : t<62 := by nlinarith
  exact ⟨t,eq,cofactor_lt62 bound res (fun q pr q2 q11 dq =>
    large.trans (least q pr q2 q11 (dq.trans ⟨c,eq⟩)))⟩

theorem child43 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 43∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 43∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 43≤u) :
    62*43≤p+1 := by
  by_contra! small
  obtain ⟨t,eq,cases⟩ := small_multiplier62 ctx hp hc div (by decide) least small
  have pr : (t*43-1).Prime := (Nat.eq_sub_of_add_eq eq) ▸ (prime ctx hp).1
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at pr

theorem child127 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 127∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 127∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 127≤u) :
    62*127≤p+1 := by
  by_contra! small
  obtain ⟨t,eq,cases⟩ := small_multiplier62 ctx hp hc div (by decide) least small
  have pr : (t*127-1).Prime := (Nat.eq_sub_of_add_eq eq) ▸ (prime ctx hp).1
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at pr

theorem child1231 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 1231∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 1231∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 1231≤u) :
    8*1231≤p+1 := by
  by_contra! small
  obtain ⟨t,eq,cases⟩ := small_multiplier62 ctx hp hc div (by decide) least
    (small.trans_le (by decide))
  have bound : t<8 := by omega
  have pr : (t*1231-1).Prime := (Nat.eq_sub_of_add_eq eq) ▸ (prime ctx hp).1
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at *

theorem child601 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 601∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 601∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 601≤u)
    (no1201 : 1201∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) : 32*601≤p+1 := by
  by_contra! small
  obtain ⟨t,eq,cases⟩ := small_multiplier62 ctx hp hc div (by decide) least
    (small.trans_le (by decide))
  have bound : t<32 := by omega
  have pr : (t*601-1).Prime := (Nat.eq_sub_of_add_eq eq) ▸ (prime ctx hp).1
  rcases cases with rfl|rfl|rfl|rfl
  · have value : p=1201 := by omega
    exact no1201 (value ▸ hp)
  · norm_num at pr
  · norm_num at bound
  · norm_num at bound

theorem child1201 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 1201∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 1201∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 1201≤u) :
    p=38431 ∨ 62*1201≤p+1 := by
  by_cases large : 62*1201≤p+1
  · exact Or.inr large
  obtain ⟨t,eq,cases⟩ := small_multiplier62 ctx hp hc div (by decide) least (by omega)
  have pr : (t*1201-1).Prime := (Nat.eq_sub_of_add_eq eq) ▸ (prime ctx hp).1
  rcases cases with rfl|rfl|rfl|rfl
  · norm_num at pr
  · norm_num at pr
  · exact Or.inl (by omega)
  · norm_num at pr

theorem child38431 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 38431∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 38431∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 38431≤u) :
    62*38431≤p+1 := by
  by_contra! small
  obtain ⟨t,eq,cases⟩ := small_multiplier62 ctx hp hc div (by decide) least small
  have pr : (t*38431-1).Prime := (Nat.eq_sub_of_add_eq eq) ▸ (prime ctx hp).1
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at pr

theorem child131071 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 131071∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 131071∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 131071≤u) :
    32*131071≤p+1 := by
  by_contra! small
  obtain ⟨t,eq,cases⟩ := small_multiplier62 ctx hp hc div (by decide) least
    (small.trans_le (by decide))
  have bound : t<32 := by omega
  have pr : (t*131071-1).Prime := (Nat.eq_sub_of_add_eq eq) ▸ (prime ctx hp).1
  rcases cases with rfl|rfl|rfl|rfl <;> norm_num at *

theorem child7 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 7∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 7∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 7≤u) :
    32*7≤p+1 := by
  by_contra! small
  obtain ⟨t,eq,res⟩ := edge_multiplier ctx hp hc div
  have bound : t<32 := by omega
  have cases : t=2 ∨ t=8 ∨ t=14 ∨ t=20 ∨ t=26 := by omega
  have value : p=t*7-1 := Nat.eq_sub_of_add_eq eq
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> norm_num at value <;> subst p
  · exact no13 ctx hp
  · have pr := (prime ctx hp).1
    norm_num at pr
  · exact no_square_in_successor ctx hp hc (by decide)
  · have lower := least 5 (by decide) (by decide) (by decide) (by decide)
    norm_num at lower
  · exact no13 ctx (closed ctx hp (q:=13) (by decide) (by decide) (by decide) (by decide))

private theorem child7_small_cases {t : ℕ} (bound : t<254) (res : t%6=2)
    (pr : (t*7-1).Prime) :
    t∈({2,14,20,26,32,44,50,62,86,92,104,110,116,122,134,146,152,
      176,200,212,224,230,242}:Finset ℕ) := by
  obtain ⟨k,small,rfl⟩ : ∃ k : ℕ,k<42 ∧ t=6*k+2 := by
    refine ⟨t/6,?_,?_⟩ <;> omega
  interval_cases k <;> norm_num at *

theorem child7_no601 {n p : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n)
    (hp : p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (hc : 7∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (div : 7∣p+1)
    (least : ∀ u : ℕ,u.Prime → u≠2 → u≠11 → u∣p+1 → 7≤u)
    (h43 : 43∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (h127 : 127∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) (no601 : 601∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n) :
    p=1231 ∨ 254*7≤p+1 := by
  by_cases exception : p=1231
  · exact Or.inl exception
  by_cases large : 254*7≤p+1
  · exact Or.inr large
  exfalso
  obtain ⟨t,eq,res⟩ := edge_multiplier ctx hp hc div
  have bound : t<254 := by omega
  have value : p=t*7-1 := Nat.eq_sub_of_add_eq eq
  have pr : (t*7-1).Prime := value ▸ (prime ctx hp).1
  have cases := child7_small_cases bound res pr
  simp only [mem_insert,mem_singleton] at cases
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at value <;> subst p
  · exact no13 ctx hp
  · exact no_square_in_successor ctx hp hc (by decide)
  · exact no5_successor ctx hp (by decide)
  · exact no13 ctx (closed ctx hp (q:=13) (by decide) (by decide) (by decide) (by decide))
  · exact (no223_no307 ctx hc h43 h127).1 hp
  · exact (no223_no307 ctx hc h43 h127).2 hp
  · exact no5_successor ctx hp (by decide)
  · have wrong := only31_supplier ctx hp (by decide)
    norm_num at wrong
  · exact no601 hp
  · exact no_inert ctx (q:=23) (by decide)
      (closed ctx hp (q:=23) (by decide) (by decide) (by decide) (by decide))
  · exact no13 ctx (closed ctx hp (q:=13) (by decide) (by decide) (by decide) (by decide))
  · exact no5_successor ctx hp (by decide)
  · exact no_inert ctx (q:=29) (by decide)
      (closed ctx hp (q:=29) (by decide) (by decide) (by decide) (by decide))
  · exact no61_successor ctx hp (by decide)
  · exact no67 ctx (closed ctx hp (q:=67) (by decide) (by decide) (by decide) (by decide))
  · exact no73 ctx (closed ctx hp (q:=73) (by decide) (by decide) (by decide) (by decide))
  · exact no19 ctx (closed ctx hp (q:=19) (by decide) (by decide) (by decide) (by decide))
  · exact exception rfl
  · exact no5_successor ctx hp (by decide)
  · exact no_inert ctx (q:=53) (by decide)
      (closed ctx hp (q:=53) (by decide) (by decide) (by decide) (by decide))
  · exact no_square_in_successor ctx hp hc (by decide)
  · exact no5_successor ctx hp (by decide)
  · exact no_square_eleven_of_43 ctx h43 hp (by decide)

end Core11




namespace Core11.Potentials
open Finset Core19Library Core11.RootBounds

private theorem lookup_mem {l : List (ℕ×ℚ)} {p : ℕ} {r : ℚ}
    (h : l.lookup p=some r) : (p,r)∈l := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp h
  simp [eq]

/-- Elementary bounds for a finite rational potential table. The function is
an explicit argument so applications can keep each finite table local. -/
theorem weight_bounds (bad : List ℕ) (caps : List (ℕ×ℚ)) (w : ℕ→ℚ)
    (W : ∀ p,w p=if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p))
    (G : ∀ row∈caps,2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) row.1) :
    (∀ p,1≤w p) ∧ (∀ p,2≤p → w p≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p) ∧
    (∀ p,2≤p → p≠3 → p≠11 → p∉bad → 1+1/(p:ℚ)≤w p) := by
  have bound (p : ℕ) (lo : 2≤p) : 1+1/(p:ℚ)≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p := RootLibrary.one_add_le_B lo
  have nn (p : ℕ) : (0:ℚ)≤1/(p:ℚ) := by positivity
  have v (p : ℕ) (r : ℚ) (h : caps.lookup p=some r) := G (p,r) (lookup_mem h)
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [W p]
    split
    · rfl
    · rename_i h
      cases hv : caps.lookup p with
      | none => exact (bound p (by omega)).trans' (by linarith [nn p])
      | some u => exact (v p u hv).2.1.trans' (by linarith [nn p])
  · intro p lo
    rw [W p]
    split
    · exact (bound p lo).trans' (by linarith [nn p])
    · cases hv : caps.lookup p with
      | none => exact le_rfl
      | some u => exact (v p u hv).2.2
  · intro p lo p3 p11 pb
    rw [W p,if_neg (by simp [not_lt.mpr lo,p3,p11,pb] : ¬(p<2 ∨ p=3 ∨ p=11 ∨ p∈bad))]
    cases hv : caps.lookup p with
    | none => exact bound p lo
    | some u => exact (v p u hv).2.1

/-- Exceptional rows suffice: every other vertex uses the generic (fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1))-potential. -/
theorem weight_step {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) (bad : List ℕ)
    (caps : List (ℕ×ℚ)) (w : ℕ→ℚ)
    (W : ∀ p,w p=if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p))
    (misses : ∀ p∈bad,p∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n)
    (hi : ∀ p,2≤p → w p≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p)
    (capStep : ∀ row∈caps,∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,row.1∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n → row.1∣p+1 →
      (∀ u,u.Prime → u≠2 → u≠11 → u∣p+1 → row.1≤u) →
      (1+1/(row.1:ℚ))*w p≤row.2) :
    ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,∀ c∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,c∣p+1 →
      (∀ u,u.Prime → u≠2 → u≠11 → u∣p+1 → c≤u) →
      (1+1/(c:ℚ))*w p≤w c := by
  intro p hp c hc div least
  have pc := Core11.prime ctx hc
  have pp := Core11.prime ctx hp
  obtain ⟨_,_,c11,c3,_⟩ := vertex.mp hc
  have cb : c∉bad := fun h => misses c h hc
  have nc : ¬(c<2 ∨ c=3 ∨ c=11 ∨ c∈bad) := by
    have := pc.2.1
    simp [show ¬c<2 by omega,c3,c11,cb]
  rw [W c,if_neg nc]
  cases hv : caps.lookup c with
  | none =>
    have step := GraphLibrary.two_mul_le pc.1 (by have := pc.2.1; omega)
      pp.1 (by have := pp.2.1; omega) div
    exact (mul_le_mul_of_nonneg_left (hi p (by have := pp.2.1; omega)) (by positivity)).trans
      (RootLibrary.B_step (by have := pc.2.1; omega) step)
  | some r => exact capStep (c,r) (lookup_mem hv) p hp hc div least

/-- A lower cutoff on the next vertex gives the corresponding rational cap. -/
theorem cutoff_step {w : ℕ→ℚ} {p c K : ℕ}
    (hi : ∀ p,2≤p → w p≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p) (hp : 2≤p) (hc : 2≤c) (hK : 2≤K)
    (bound : K*c≤p+1) :
    (1+1/(c:ℚ))*w p ≤ (1+1/(c:ℚ))*(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) (K*c-1) := by
  have mult : 4≤K*c := by nlinarith
  have step := RootLibrary.B_anti (by omega : 2≤K*c-1) (by omega : K*c-1≤p)
  exact mul_le_mul_of_nonneg_left ((hi p hp).trans step) (by positivity)

/-- One explicitly (fun (w : ℕ→ℚ) (A : ℕ→Prop) (u : ℚ) => 0≤u ∧ ∀ L : Finset ℕ, (∀ q∈L,A q) → ∏ q∈L,w q ≤ u) surviving child can accompany a uniform cutoff. -/
theorem cutoff_step_or {w : ℕ→ℚ} {p c K r : ℕ}
    (hi : ∀ p,2≤p → w p≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p) (hp : 2≤p) (hc : 2≤c) (hK : 2≤K)
    (bound : p=r ∨ K*c≤p+1) (special : w r≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) (K*c-1)) :
    (1+1/(c:ℚ))*w p ≤ (1+1/(c:ℚ))*(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) (K*c-1) := by
  rcases bound with rfl|bound
  · exact mul_le_mul_of_nonneg_left special (by positivity)
  · exact cutoff_step hi hp hc hK bound

end Core11.Potentials




namespace Core11
open Finset Core19Library RootBounds Potentials

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem force7 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 7∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  by_contra no7
  let bad : List ℕ := [13,7]
  let caps : List (ℕ×ℚ) := [(31,64/61),(61,62/61)]
  let w : ℕ→ℚ := fun p => if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p)
  have G : ∀ row∈caps,2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) row.1 := by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl <;> norm_num []
  have wb := weight_bounds bad caps w (fun _ => rfl) G
  have misses : ∀ p∈bad,p∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Core11.no13 ctx
    · exact no7
  have low : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,1+1/(p:ℚ)≤w p := by
    intro p hp
    obtain ⟨_,_,p11,p3,_⟩ := vertex.mp hp
    have p2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
    exact wb.2.2 p p2 p3 p11 (fun h => misses p h hp)
  have step := weight_step ctx bad caps w (fun _ => rfl) misses wb.2.1 (by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := only31_supplier ctx hp div
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      exact False.elim (no61_successor ctx hp div))
  let C : ℚ := ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287))*(w 43*(720896/720895))*(121/120)
  apply contradiction ctx w low step C
  · intro L sub root
    exact all_roots_bound ctx w wb.1 wb.2.1 L sub root
  · norm_num [C,w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem force43 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 43∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  have h7 := force7 ctx
  by_contra no43
  let bad : List ℕ := [13,43]
  let caps : List (ℕ×ℚ) := [(7,128/111),(31,64/61),(61,62/61)]
  let w : ℕ→ℚ := fun p => if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p)
  have G : ∀ row∈caps,2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) row.1 := by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> norm_num []
  have wb := weight_bounds bad caps w (fun _ => rfl) G
  have misses : ∀ p∈bad,p∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Core11.no13 ctx
    · exact no43
  have low : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,1+1/(p:ℚ)≤w p := by
    intro p hp
    obtain ⟨_,_,p11,p3,_⟩ := vertex.mp hp
    have p2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
    exact wb.2.2 p p2 p3 p11 (fun h => misses p h hp)
  have step := weight_step ctx bad caps w (fun _ => rfl) misses wb.2.1 (by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤7) (by decide : 2≤32)
        (child7 ctx hp hc div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := only31_supplier ctx hp div
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      exact False.elim (no61_successor ctx hp div))
  let C : ℚ := ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287))*(w 43*(720896/720895))*(121/120)
  apply contradiction ctx w low step C
  · intro L sub root
    exact all_roots_bound ctx w wb.1 wb.2.1 L sub root
  · norm_num [C,w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem force127 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 127∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  have h7 := force7 ctx
  have h43 := force43 ctx
  by_contra no127
  let bad : List ℕ := [13,127]
  let caps : List (ℕ×ℚ) := [(7,128/111),(31,64/61),(43,341/333),(61,62/61)]
  let w : ℕ→ℚ := fun p => if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p)
  have G : ∀ row∈caps,2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) row.1 := by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl <;> norm_num []
  have wb := weight_bounds bad caps w (fun _ => rfl) G
  have misses : ∀ p∈bad,p∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Core11.no13 ctx
    · exact no127
  have low : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,1+1/(p:ℚ)≤w p := by
    intro p hp
    obtain ⟨_,_,p11,p3,_⟩ := vertex.mp hp
    have p2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
    exact wb.2.2 p p2 p3 p11 (fun h => misses p h hp)
  have step := weight_step ctx bad caps w (fun _ => rfl) misses wb.2.1 (by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤7) (by decide : 2≤32)
        (child7 ctx hp hc div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := only31_supplier ctx hp div
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤43) (by decide : 2≤62)
        (child43 ctx hp hc div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      exact False.elim (no61_successor ctx hp div))
  let C : ℚ := ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287))*(w 43*(720896/720895))
  apply contradiction ctx w low step C
  · intro L sub root
    exact all_roots_bound_of_43 ctx h43 w wb.1 wb.2.1 L sub root
  · norm_num [C,w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem force601 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 601∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  have h7 := force7 ctx
  have h43 := force43 ctx
  have h127 := force127 ctx
  by_contra no601
  let bad : List ℕ := [13,601]
  let caps : List (ℕ×ℚ) := [(7,127/111),(31,64/61),(43,341/333),(61,62/61),(127,124/123),(1231,4928/4923)]
  let w : ℕ→ℚ := fun p => if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p)
  have G : ∀ row∈caps,2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) row.1 := by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num []
  have wb := weight_bounds bad caps w (fun _ => rfl) G
  have misses : ∀ p∈bad,p∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Core11.no13 ctx
    · exact no601
  have low : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,1+1/(p:ℚ)≤w p := by
    intro p hp
    obtain ⟨_,_,p11,p3,_⟩ := vertex.mp hp
    have p2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
    exact wb.2.2 p p2 p3 p11 (fun h => misses p h hp)
  have step := weight_step ctx bad caps w (fun _ => rfl) misses wb.2.1 (by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have special : w 1231≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) (254*7-1) := by norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
      apply (cutoff_step_or wb.2.1 hp2 (by decide : 2≤7) (by decide : 2≤254)
        (child7_no601 ctx hp hc div least h43 h127 no601) special).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := only31_supplier ctx hp div
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤43) (by decide : 2≤62)
        (child43 ctx hp hc div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      exact False.elim (no61_successor ctx hp div)
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤127) (by decide : 2≤62)
        (child127 ctx hp hc div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤1231) (by decide : 2≤8)
        (child1231 ctx hp hc div least)).trans
      norm_num [])
  let C : ℚ := ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287))*(w 43*(720896/720895))
  apply contradiction ctx w low step C
  · intro L sub root
    exact all_roots_bound_of_43 ctx h43 w wb.1 wb.2.1 L sub root
  · norm_num [C,w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem force1201 {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : 1201∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
  have h7 := force7 ctx
  have h43 := force43 ctx
  have h127 := force127 ctx
  have h601 := force601 ctx
  by_contra no1201
  let bad : List ℕ := [13,1201]
  let caps : List (ℕ×ℚ) := [(7,11008/9615),(31,64/61),(43,44/43),(61,62/61),(127,124/123),(601,9632/9615)]
  let w : ℕ→ℚ := fun p => if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p)
  have G : ∀ row∈caps,2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) row.1 := by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num []
  have wb := weight_bounds bad caps w (fun _ => rfl) G
  have misses : ∀ p∈bad,p∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Core11.no13 ctx
    · exact no1201
  have low : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,1+1/(p:ℚ)≤w p := by
    intro p hp
    obtain ⟨_,_,p11,p3,_⟩ := vertex.mp hp
    have p2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
    exact wb.2.2 p p2 p3 p11 (fun h => misses p h hp)
  have step := weight_step ctx bad caps w (fun _ => rfl) misses wb.2.1 (by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := one_source ctx hp h601 hc div (by decide)
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := only31_supplier ctx hp div
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := one_source ctx hp h601 hc div (by decide)
      subst p
      have impossible := least 7 (by decide) (by decide) (by decide) (by decide)
      norm_num at impossible
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      exact False.elim (no61_successor ctx hp div)
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤127) (by decide : 2≤62)
        (child127 ctx hp hc div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤601) (by decide : 2≤32)
        (child601 ctx hp hc div least no1201)).trans
      norm_num [])
  let C : ℚ := ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287))*(w 43*(720896/720895))
  apply contradiction ctx w low step C
  · intro L sub root
    exact all_roots_bound_of_43 ctx h43 w wb.1 wb.2.1 L sub root
  · norm_num [C,w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1800000 in
theorem no_context {n : ℕ} (ctx : (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n) : False := by
  have h7 := force7 ctx
  have h43 := force43 ctx
  have h127 := force127 ctx
  have h601 := force601 ctx
  have h1201 := force1201 ctx
  have no8191 := Core11.no8191 ctx h7 h43 h127 h601 h1201
  obtain ⟨h31,h61⟩ := force31_61 ctx
  have forcedSet : ({7,31,43,61,127,601,1201}:Finset ℕ)⊆(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  let bad : List ℕ := [13,8191]
  let caps : List (ℕ×ℚ) := [(7,21328/18615),(31,64/61),(43,44/43),(61,62/61),(127,196672/195135),(601,18662/18615),(1201,18631/18615),(38431,37231/37230),(131071,2097152/2097135)]
  let w : ℕ→ℚ := fun p => if p<2 ∨ p=3 ∨ p=11 ∨ p∈bad then 1 else (caps.lookup p).getD ((fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) p)
  have G : ∀ row∈caps,2≤row.1 ∧ 1+1/(row.1:ℚ)≤row.2 ∧ row.2≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) row.1 := by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num []
  have wb := weight_bounds bad caps w (fun _ => rfl) G
  have misses : ∀ p∈bad,p∉(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n := by
    intro p hp
    simp only [bad,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact Core11.no13 ctx
    · exact no8191
  have low : ∀ p∈(fun (n : ℕ) => n.primeFactors \ ({2,11,3,5}:Finset ℕ)) n,1+1/(p:ℚ)≤w p := by
    intro p hp
    obtain ⟨_,_,p11,p3,_⟩ := vertex.mp hp
    have p2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
    exact wb.2.2 p p2 p3 p11 (fun h => misses p h hp)
  have step := weight_step ctx bad caps w (fun _ => rfl) misses wb.2.1 (by
    intro row hr
    simp only [caps,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := one_source ctx hp h601 hc div (by decide)
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := only31_supplier ctx hp div
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := one_source ctx hp h601 hc div (by decide)
      subst p
      have impossible := least 7 (by decide) (by decide) (by decide) (by decide)
      norm_num at impossible
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      exact False.elim (no61_successor ctx hp div)
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤127) (by decide : 2≤6146)
        (large_child127 ctx forcedSet hp div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have eq := one_source ctx hp h1201 hc div (by decide)
      subst p
      norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      have special : w 38431≤(fun (q : ℕ) => ((q:ℚ)+1)/((q:ℚ)-1)) (62*1201-1) := by norm_num [w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons]
      apply (cutoff_step_or wb.2.1 hp2 (by decide : 2≤1201) (by decide : 2≤62)
        (child1201 ctx hp hc div least) special).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤38431) (by decide : 2≤62)
        (child38431 ctx hp hc div least)).trans
      norm_num []
    · intro p hp hc div least
      have hp2 : 2≤p := by have := (Core11.prime ctx hp).2.1; omega
      apply (cutoff_step wb.2.1 hp2 (by decide : 2≤131071) (by decide : 2≤32)
        (child131071 ctx hp hc div least)).trans
      norm_num [])
  let C : ℚ := ((∏ q∈({3,7,31,127,8191,131071,524287}:Finset ℕ),w q)*(524288/524287))*(w 43*(720896/720895))
  apply contradiction ctx w low step C
  · intro L sub root
    exact all_roots_bound_of_43 ctx h43 w wb.1 wb.2.1 L sub root
  · norm_num [C,w,bad,caps,Bool.beq_eq_decide_eq,List.lookup_cons,Finset.prod_insert]

end Core11




namespace Core11

/-- The checked contradiction for a large two-exponent gives the direct
conditional bound for the complete exact repeated-11-squared family. -/
theorem bound_of_no_context (closed : ∀ {n : ℕ}, (fun (n : ℕ) => n≠0 ∧
  ((∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) ∧
  2∈n.primeFactors ∧ 11∈n.primeFactors ∧ 5∈n.primeFactors ∧ 3∈n.primeFactors ∧
  (∀ p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1) ∧
  5∣1+2^n.factorization 2 ∧
  (∀ r∈n.primeFactors,r≠2 → r≠11 → (¬5∣r+1) ∧ (r≠5 → ¬3∣r+1)) ∧
  32≤n.factorization 2 ∧ n.factorization 11=2) n → False)
    (n : ℕ) (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (exponent : n.factorization 11=2)
    (even : Even (padicValNat 2 n)) (five : 5∣n) :
    padicValNat 2 n ≤ 31 := by
  by_contra large
  have big : 32≤padicValNat 2 n := by omega
  have eq := Nat.factorization_def n Nat.prime_two
  rw [←eq] at even big
  exact closed (context_of_balanced perfect.2.ne'
    (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect)
    unique even five big exponent)

end Core11




namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1

/- The exact repeated exponent two family is discharged by the finite
rational path certificate. H1 retains the other four core primes; H2 retains
only the complementary 11-core family. -/

def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({7, 17, 19, 31} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + z ^ n.factorization z → q % 3 = 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z ∈ ({11} : Finset ℕ),
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + z ^ n.factorization z → q % 3 = 1) →
    (¬(n.factorization 11=2 ∧ Even (padicValNat 2 n) ∧ 5∣n)) →
    padicValNat 2 n ≤ A

theorem reduce_of_core11
    (closed : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
      n.factorization 11=2 → Even (padicValNat 2 n) → 5∣n →
      padicValNat 2 n ≤ 31) :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max 31 (max A B),?_⟩
  intro n hn z hz hs he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hhi good
  by_cases z11 : z=11
  · subst z
    by_cases special : n.factorization 11=2 ∧ Even (padicValNat 2 n) ∧ 5∣n
    · exact (closed n hn hs special.1 special.2.1 special.2.2).trans (le_max_left _ _)
    · exact (hB n hn 11 (by simp) hs he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hhi good special).trans
        ((le_max_right A B).trans (le_max_right _ _))
  · have other : z∈({7,17,19,31}:Finset ℕ) := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, z11, false_or] using hz
    exact (hA n hn z other hs he h7 h6 h10 h14 h35 h20 h28 h8 h16 h4096 hhi good).trans
      ((le_max_left A B).trans (le_max_right _ _))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1.H1 :=
  reduce_of_core11 (Core11.bound_of_no_context Core11.no_context)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1

