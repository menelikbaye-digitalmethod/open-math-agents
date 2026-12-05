import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1
import Mathlib

/-!
A base-p digit at least p/2 produces a carry independently of all lower
digits. Count the bad multiples of a prime by a weighted digit sum, then
sum over exponential prime ranges using a bound on the number of prime
divisors of a single integer in each range. This gives an effective
version of the small-prime estimate for exponent one in Ford and Konyagin,
Divisibility of the central binomial coefficient, Proposition 1.

The sum over digit blocks and the high-digit Kummer injection follow the
fixed-prime work in Erdos396.R1.H2.R1.H3.R3.H2.R1.H1 and the cofactor
digit arguments of Erdos396.R1.H2.R1.H3.R2.H1.R1.H2.R2.H1. The square
divisor telescope and window union bound below are from the first
reduction of this exact step by @proxical (PR 70319).
-/
-- Credit: @romius
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R2
open Finset
open scoped Classical

private lemma blocks (f : ℕ → ℕ) (m n : ℕ) :
    ∑ x ∈ range (m * n), f x = ∑ i ∈ range m, ∑ j ∈ range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Two digit moments. A zero units digit increases both the number of
initial zeros and the number of low digits, contributing a factor of 64
to the second moment. Every nonzero units digit resets the initial zeros. -/
theorem digit_moments {p : ℕ} (hp : 19 ≤ p) (low zeros : ℕ → ℕ → ℕ)
    (low0 : ∀ u, low 0 u = 0) (zero0 : ∀ u, zeros 0 u = 0)
    (lowStep : ∀ t y r, r < p → low (t + 1) (y * p + r) =
      low t y + (if 2 * r < p then 1 else 0))
    (zeroStep : ∀ t y r, r < p → zeros (t + 1) (y * p + r) =
      if r = 0 then zeros t y + 1 else 0) (t : ℕ) :
    (∑ x ∈ range (p ^ t), 8 ^ (low t x)) = (p + 7 * ((p + 1) / 2)) ^ t ∧
    (∑ x ∈ range (p ^ t), 8 ^ (zeros t x + low t x)) ≤ 4 * (p + 7 * ((p + 1) / 2)) ^ t := by
  let A := p + 7 * ((p + 1) / 2)
  let w := fun r : ℕ => if 2 * r < p then 8 else 1
  have weight (r : ℕ) : 8 ^ (if 2 * r < p then 1 else 0) = w r := by
    dsimp [w]; split <;> simp
  have lowRange : (range p).filter (fun r => 2 * r < p) = range ((p + 1) / 2) := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  have digitSum : (∑ r ∈ range p, w r) = A := by
    have term (r : ℕ) : w r = 1 + 7 * (if 2 * r < p then 1 else 0) := by
      unfold w; split <;> decide
    simp only [term, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, ← mul_sum]
    rw [← card_filter, lowRange, card_range]
  change (∑ x ∈ range (p ^ t), 8 ^ (low t x)) = A ^ t ∧
    (∑ x ∈ range (p ^ t), 8 ^ (zeros t x + low t x)) ≤ 4 * A ^ t
  induction t with
  | zero => simp [low0, zero0]
  | succ t ih =>
    have simple (y : ℕ) : (∑ r ∈ range p, 8 ^ (low (t + 1) (y * p + r))) = 8 ^ (low t y) * A := by
      rw [←digitSum, mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [lowStep t y r (mem_range.mp hr), pow_add, weight]
    have combined (y : ℕ) : (∑ r ∈ range p, 8 ^ (zeros (t + 1) (y * p + r) + low (t + 1) (y * p + r))) ≤
        64 * 8 ^ (zeros t y + low t y) + 8 ^ (low t y) * A := by
      calc _ ≤ ∑ r ∈ range p, ((if r = 0 then 64 * 8 ^ (zeros t y + low t y) else 0) +
              8 ^ (low t y) * w r) := by
               apply sum_le_sum
               intro r hr
               rw [zeroStep t y r (mem_range.mp hr), lowStep t y r (mem_range.mp hr)]
               by_cases h : r = 0
               · subst r
                 simp only [if_pos (show 0 < p by omega), if_true]
                 rw [show zeros t y + 1 + (low t y + 1) = (zeros t y + low t y) + 2 by omega, pow_add]
                 norm_num
                 omega
               · simp only [if_neg h, zero_add, pow_add, weight, le_refl]
           _ = _ := by simp [sum_add_distrib, ←mul_sum, digitSum, show 0 < p by omega]
    constructor
    · rw [pow_succ, blocks]
      simp only [simple, ←sum_mul, ih.1, pow_succ]
    · rw [pow_succ, blocks]
      calc _ ≤ _ := sum_le_sum (fun y _ => combined y)
           _ = 64 * (∑ y ∈ range (p ^ t), 8 ^ (zeros t y + low t y)) +
                 (∑ y ∈ range (p ^ t), 8 ^ (low t y)) * A := by rw [sum_add_distrib, mul_sum, sum_mul]
           _ ≤ 64 * (4 * A ^ t) + A ^ t * A := by rw [ih.1]; gcongr; exact ih.2
           _ ≤ 4 * A ^ (t + 1) := by
              have a : 256 + A ≤ 4 * A := by dsimp [A]; omega
              calc 64 * (4 * A ^ t) + A ^ t * A = A ^ t * (256 + A) := by ring
                   _ ≤ A ^ t * (4 * A) := Nat.mul_le_mul_left _ a
                   _ = 4 * A ^ (t + 1) := by ring

/-- Uniform Chernoff bound including all possible initial strings of zero
digits. It applies to intervals translated by whole powers of p. -/
theorem residue_bound {p : ℕ} (hp : 19 ≤ p) (t : ℕ) :
    5 ^ t * ((range (p ^ t)).filter (fun u => t ≤ ((range t).filter (fun j => p ^ (j + 1) ∣ u)).card + ((range t).filter (fun j => 2 * (u / p ^ j % p) < p)).card)).card ≤ 4 * (3 * p) ^ t := by
  let low := fun t u : ℕ => ((range t).filter (fun j => 2 * (u / p ^ j % p) < p)).card
  let zeros := fun t u : ℕ => ((range t).filter (fun j => p ^ (j + 1) ∣ u)).card
  have pp : 0 < p := by omega
  have step (t u : ℕ) : low (t + 1) u =
      low t (u / p) + (if 2 * (u % p) < p then 1 else 0) := by
    dsimp only [low]
    rw [card_filter, card_filter, sum_range_succ']
    congr 1
    · apply sum_congr rfl
      intro j _
      rw [pow_succ', Nat.div_div_eq_div_mul]
    · simp
  have lowStep (t y r : ℕ) (hr : r < p) : low (t + 1) (y * p + r) =
      low t y + (if 2 * r < p then 1 else 0) := by
    have quot : (y * p + r) / p = y := by
      rw [Nat.mul_comm y p, Nat.mul_add_div pp, Nat.div_eq_of_lt hr, add_zero]
    rw [step, quot, Nat.mul_add_mod_of_lt hr]
  have zeroStep (t y r : ℕ) (hr : r < p) : zeros (t + 1) (y * p + r) =
      if r = 0 then zeros t y + 1 else 0 := by
    by_cases rz : r = 0
    · subst r
      simp only [if_true, add_zero, zeros, card_filter, sum_range_succ']
      congr 1
      · apply sum_congr rfl
        intro j _
        simp only [pow_succ p (j + 1), Nat.mul_dvd_mul_iff_right pp]
      · simp
    · have nd (j : ℕ) : ¬ p ^ (j + 1) ∣ y * p + r := by
        intro h
        have h' := (dvd_pow_self p (Nat.succ_ne_zero j)).trans h
        have prv : p ∣ r := (Nat.dvd_add_right (dvd_mul_left p y)).mp h'
        exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero rz) hr prv
      simp [zeros, rz, nd]
  let A := p + 7 * ((p + 1) / 2)
  have bound := (digit_moments hp low zeros (fun u => by simp [low])
    (fun u => by simp [zeros]) lowStep zeroStep t).2
  let E := (range (p ^ t)).filter (fun u => t ≤ zeros t u + low t u)
  have ht : 8 ^ t * E.card ≤ 4 * A ^ t := calc
    _ = ∑ _u ∈ E, 8 ^ t := by simp [mul_comm]
    _ ≤ ∑ u ∈ E, 8 ^ (zeros t u + low t u) := sum_le_sum (fun u hu =>
      Nat.pow_le_pow_right (by decide) (mem_filter.mp hu).2)
    _ ≤ ∑ u ∈ range (p ^ t), 8 ^ (zeros t u + low t u) := sum_le_sum_of_subset (filter_subset _ _)
    _ ≤ _ := bound
  change 5 ^ t * E.card ≤ 4 * (3 * p) ^ t
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by decide : 0 < 8) t)
  calc 8 ^ t * (5 ^ t * E.card) = 5 ^ t * (8 ^ t * E.card) := by ring
       _ ≤ 5 ^ t * (4 * A ^ t) := Nat.mul_le_mul_left _ ht
       _ = 4 * (5 * A) ^ t := by rw [mul_pow]; ring
       _ ≤ 4 * (8 * (3 * p)) ^ t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
         (by dsimp [A]; omega) _)
       _ = 8 ^ t * (4 * (3 * p) ^ t) := by rw [mul_pow]; ring

private lemma residue_period (p t u : ℕ) :
    (t ≤ ((range t).filter (fun j => p ^ (j + 1) ∣ u)).card + ((range t).filter (fun j => 2 * (u / p ^ j % p) < p)).card) ↔ (t ≤ ((range t).filter (fun j => p ^ (j + 1) ∣ (u % p ^ t))).card + ((range t).filter (fun j => 2 * ((u % p ^ t) / p ^ j % p) < p)).card) := by
  have low : (range t).filter (fun j => 2 * (u / p ^ j % p) < p) =
      (range t).filter (fun j => 2 * (u % p ^ t / p ^ j % p) < p) := by
    apply filter_congr
    intro j hj
    have jt : j < t := mem_range.mp hj
    have hpow : p ^ t = p ^ j * p ^ (t - j) := by rw [←pow_add, Nat.add_sub_cancel' jt.le]
    rw [hpow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
  have zero : (range t).filter (fun j => p ^ (j + 1) ∣ u) =
      (range t).filter (fun j => p ^ (j + 1) ∣ u % p ^ t) := by
    apply filter_congr
    intro j hj
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p (mem_range.mp hj))).symm
  rw [←low, ←zero]

/-- If a prime power dividing p*u lacks enough carries, the number of high
digits of u is no larger than its initial run of zero digits, truncated
at any chosen precision. -/
theorem deficient_residue {p u : ℕ} (hp : p.Prime) (hu : 0 < u)
    (bad : (p * u).centralBinom.factorization p < (p * u).factorization p) (t : ℕ) :
    t ≤ ((range t).filter (fun j => p ^ (j + 1) ∣ u)).card + ((range t).filter (fun j => 2 * (u / p ^ j % p) < p)).card := by
  let H := (range t).filter (fun j => p ≤ 2 * (u / p ^ j % p))
  have hcarry : H.card ≤ (p * u).centralBinom.factorization p := by
    let m := p * u
    let bound := Nat.log p (m + m) + t + 2
    change H.card ≤ m.centralBinom.factorization p
    rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (m + m) < bound by dsimp [bound]; omega)]
    apply card_le_card_of_injOn (fun j : ℕ => j + 2)
    · intro j hj
      obtain ⟨jmem, dig⟩ := mem_filter.mp hj
      have jt : j < t := mem_range.mp jmem
      have qeq : m / p ^ (j + 1) = u / p ^ j := by
        rw [pow_succ', ←Nat.div_div_eq_div_mul, show m / p = u from Nat.mul_div_cancel_left u hp.pos]
      have dig' : p ≤ 2 * (m / p ^ (j + 1) % p) := qeq ▸ dig
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ j + 2; omega, by change j + 2 < bound; dsimp [bound]; omega⟩, ?_⟩
      rw [pow_succ p (j + 1), Nat.mod_mul]
      nlinarith only [Nat.mul_le_mul_left (p ^ (j + 1)) dig', Nat.zero_le (m % p ^ (j + 1))]
    · intro i _ j _ e; change i + 2 = j + 2 at e; omega
  have part : H.card + ((range t).filter (fun j => 2 * (u / p ^ j % p) < p)).card = t := by
    have e := card_filter_add_card_filter_not (s:=range t) (fun j => p ≤ 2 * (u / p ^ j % p))
    simpa only [H, not_le, card_range] using e
  have zer : (range t).filter (fun j => p ^ (j + 1) ∣ u) = range (min t (u.factorization p)) := by
    ext j
    simp only [mem_filter, mem_range, hp.pow_dvd_iff_le_factorization hu.ne', lt_min_iff]
    omega
  rw [Nat.factorization_mul hp.ne_zero hu.ne', Finsupp.add_apply, hp.factorization_self] at bad
  rw [zer, card_range]
  omega

private lemma periodic_blocks (P : ℕ → Prop) [DecidablePred P] (Q K : ℕ)
    (period : ∀ u, P u ↔ P (u % Q)) :
    ((range (K * Q)).filter P).card = K * ((range Q).filter P).card := by
  rw [card_filter, blocks]
  calc _ = ∑ _i ∈ range K, ((range Q).filter P).card := by
            apply sum_congr rfl
            intro i _
            rw [card_filter]
            apply sum_congr rfl
            intro r hr
            have eqv : P (i * Q + r) ↔ P r := by
              simpa only [Nat.mul_add_mod_of_lt (mem_range.mp hr)] using period (i * Q + r)
            simp only [eqv]
       _ = _ := by simp

/-- A finite estimate for the full valuation failure at p, including
repeated prime divisors, with no lower bound on X beyond the digit scale. -/
theorem bad_at_prime {p t X : ℕ} (hp : p.Prime) (large : 19 ≤ p) (scale : p ^ (t + 1) ≤ X) :
    5 ^ t * ((range X).filter (fun a =>
      (a + 1).centralBinom.factorization p < (a + 1).factorization p)).card ≤
      8 * 3 ^ t * (X / p) := by
  let Y := X / p
  let Q := p ^ t
  let K := Y / Q + 1
  let P := fun u : ℕ => t ≤ ((range t).filter (fun j => p ^ (j + 1) ∣ u)).card + ((range t).filter (fun j => 2 * (u / p ^ j % p) < p)).card
  let B := (range X).filter (fun a => (a + 1).centralBinom.factorization p < (a + 1).factorization p)
  have qpos : 0 < Q := pow_pos hp.pos _
  have qY : Q ≤ Y := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [Q, pow_succ] using scale)
  have limited : K * Q ≤ 2 * Y := by
    dsimp only [K]
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self Y Q
    omega
  have multiple (a : ℕ) (ha : a ∈ B) : p ∣ a + 1 :=
    (hp.dvd_iff_one_le_factorization (Nat.succ_ne_zero a)).mpr
      (Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (mem_filter.mp ha).2))
  have count : B.card ≤ ((range (K * Q)).filter P).card := by
    apply card_le_card_of_injOn (fun a : ℕ => (a + 1) / p)
    · intro a ha
      obtain ⟨ax, bad⟩ := mem_filter.mp ha
      have eq : p * ((a + 1) / p) = a + 1 := Nat.mul_div_cancel' (multiple a ha)
      have up : 0 < (a + 1) / p := by by_contra! z; rw [Nat.eq_zero_of_le_zero z, mul_zero] at eq; omega
      have bound : (a + 1) / p ≤ Y := Nat.div_le_div_right (mem_range.mp ax)
      have next : Y < K * Q := by simpa only [K, Nat.mul_comm Q] using Nat.lt_mul_div_succ Y qpos
      exact mem_filter.mpr ⟨mem_range.mpr (bound.trans_lt next),
        deficient_residue hp up (by simpa only [eq] using bad) t⟩
    · intro a ha b hb eq
      have m := congrArg (fun v : ℕ => p * v) eq
      dsimp only at m
      rw [Nat.mul_div_cancel' (multiple a ha), Nat.mul_div_cancel' (multiple b hb)] at m
      omega
  have full := periodic_blocks P Q K (residue_period p t)
  have tail : 5 ^ t * ((range Q).filter P).card ≤ 4 * (3 * p) ^ t := residue_bound large t
  change 5 ^ t * B.card ≤ 8 * 3 ^ t * Y
  calc _ ≤ 5 ^ t * ((range (K * Q)).filter P).card := Nat.mul_le_mul_left _ count
       _ = K * (5 ^ t * ((range Q).filter P).card) := by rw [full]; ring
       _ ≤ K * (4 * (3 * p) ^ t) := Nat.mul_le_mul_left _ tail
       _ = (4 * 3 ^ t) * (K * Q) := by dsimp [Q]; rw [mul_pow]; ring
       _ ≤ (4 * 3 ^ t) * (2 * Y) := Nat.mul_le_mul_left _ limited
       _ = 8 * 3 ^ t * Y := by ring

/-- Bound the total multiplicities in one prime interval by counting
divisors of each integer. The least prime in a nonempty fiber bounds its
whole squarefree product from below. -/
theorem shell_incidence (X t : ℕ) (P : Finset ℕ)
    (primes : ∀ p ∈ P, p.Prime ∧ X < p ^ (t + 2)) :
    (∑ p ∈ P, X / p) ≤ (t + 1) * X := by
  let edge := fun p a : ℕ => p ∣ a + 1
  have fiber (a : ℕ) (ha : a ∈ range X) : (P.bipartiteBelow edge a).card ≤ t + 1 := by
    let D := P.filter (fun p => p ∣ a + 1)
    change D.card ≤ t + 1
    rcases D.eq_empty_or_nonempty with e|hn
    · simp [e]
    let q := D.min' hn
    have qD : q ∈ D := min'_mem _ _
    have prop := primes q (mem_filter.mp qD).1
    have sub : D ⊆ (a + 1).primeFactors := by
      intro p hp
      obtain ⟨pP, pd⟩ := mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(primes p pP).1, pd, Nat.succ_ne_zero _⟩
    have divides : (∏ p ∈ D, p) ∣ a + 1 := (prod_dvd_prod_of_subset D (a + 1).primeFactors (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)
    have lower : q ^ D.card ≤ ∏ p ∈ D, p := by
      calc q ^ D.card = ∏ _p ∈ D, q := (prod_const q).symm
           _ ≤ _ := prod_le_prod' (fun p hp => D.min'_le p hp)
    by_contra! more
    have bound := (Nat.pow_le_pow_right prop.1.pos (show t + 2 ≤ D.card by omega)).trans lower
    have top := bound.trans (Nat.le_of_dvd (Nat.succ_pos _) divides)
    have small := mem_range.mp ha
    omega
  have double := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=P) (t:=range X) edge
  calc (∑ p ∈ P, X / p) = ∑ p ∈ P, ((range X).bipartiteAbove edge p).card := by
           apply sum_congr rfl
           intro p _
           exact (Nat.card_multiples X p).symm
       _ = _ := double
       _ ≤ ∑ _a ∈ range X, (t + 1) := sum_le_sum fiber
       _ = (t + 1) * X := by simp [mul_comm]

theorem shell_failures (X t : ℕ) (P : Finset ℕ)
    (spec : ∀ p ∈ P, p.Prime ∧ 19 ≤ p ∧ p ^ (t + 1) ≤ X ∧ X < p ^ (t + 2)) :
    5 ^ t * ((range X).filter (fun a => ∃ p ∈ P,
      (a + 1).centralBinom.factorization p < (a + 1).factorization p)).card ≤ 8 * 3 ^ t * ((t + 1) * X) := by
  classical
  let bad := fun p : ℕ => (range X).filter (fun a => (a + 1).centralBinom.factorization p < (a + 1).factorization p)
  have sub : (range X).filter (fun a => ∃ p ∈ P, (a + 1).centralBinom.factorization p <
      (a + 1).factorization p) ⊆ P.biUnion bad := by
    intro a ha
    obtain ⟨ax, p, pP, hp⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨p, pP, mem_filter.mpr ⟨ax, hp⟩⟩
  calc _ ≤ 5 ^ t * ∑ p ∈ P, (bad p).card :=
          Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
       _ = ∑ p ∈ P, 5 ^ t * (bad p).card := mul_sum ..
       _ ≤ ∑ p ∈ P, 8 * 3 ^ t * (X / p) := sum_le_sum (fun p hp =>
          bad_at_prime (spec p hp).1 (spec p hp).2.1 (spec p hp).2.2.1)
       _ = 8 * 3 ^ t * (∑ p ∈ P, X / p) := (mul_sum ..).symm
       _ ≤ _ := Nat.mul_le_mul_left _ (shell_incidence X t P (fun p hp =>
          ⟨(spec p hp).1, (spec p hp).2.2.2⟩))

private lemma finite_tail (T K : ℕ) :
    (∑ s ∈ range K, (8 * ((T + s : ℕ) + 1 : ℝ) * (3 / 5 : ℝ) ^ (T + s))) ≤
      (20 * (T : ℝ) + 50) * (3 / 5 : ℝ) ^ T := by
  let F := fun s : ℕ => (20 * (s : ℝ) + 50) * (3 / 5 : ℝ) ^ s
  have step (j : ℕ) : 8 * ((j : ℝ) + 1) * (3 / 5 : ℝ) ^ j = F j - F (j + 1) := by
    dsimp [F]; push_cast; rw [pow_succ]; ring
  have exactSum : (∑ s ∈ range K, (8 * ((T + s : ℕ) + 1 : ℝ) * (3 / 5 : ℝ) ^ (T + s))) = F T - F (T + K) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, step]
      rw [show T + (K + 1) = T + K + 1 by omega]
      ring
  rw [exactSum]
  exact sub_le_self _ (by dsimp [F]; positivity)

/-- All full-valuation failures at primes below a moving power cutoff.
The geometric estimate is effective already at height X. -/
theorem small_prime_tail (X T : ℕ) :
    (((range X).filter (fun a => ∃ p : ℕ, p.Prime ∧ 19 ≤ p ∧ p ^ (T + 1) ≤ X ∧
      (a + 1).centralBinom.factorization p < (a + 1).factorization p)).card : ℝ) ≤
      ((20 * (T : ℝ) + 50) * (3 / 5 : ℝ) ^ T) * X := by
  classical
  let P := fun s => (range (X + 1)).filter (fun p : ℕ => p.Prime ∧ 19 ≤ p ∧
      p ^ (T + s + 1) ≤ X ∧ X < p ^ (T + s + 2))
  let U := fun s => (range X).filter (fun a => ∃ p ∈ P s,
      (a + 1).centralBinom.factorization p < (a + 1).factorization p)
  let B := (range X).filter (fun a => ∃ p : ℕ, p.Prime ∧ 19 ≤ p ∧ p ^ (T + 1) ≤ X ∧
      (a + 1).centralBinom.factorization p < (a + 1).factorization p)
  have cover : B ⊆ (range (X + 1)).biUnion U := by
    intro a ha
    obtain ⟨ax, p, hp, p19, ps, bad⟩ := mem_filter.mp ha
    have L := Nat.le_log_of_pow_le hp.one_lt ps
    have Xpos : 0 < X := (pow_pos hp.pos (T + 1)).trans_le ps
    let s := Nat.log p X - (T + 1)
    have exp : T + s + 1 = Nat.log p X := by dsimp [s]; omega
    have sX : s < X + 1 := by have := Nat.log_le_self p X; dsimp [s]; omega
    have base : p ≤ p ^ (T + 1) := by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ T + 1 by omega)
    have pX : p ≤ X := base.trans ps
    have upper : X < p ^ (T + s + 2) := by
      rw [show T + s + 2 = (T + s + 1) + 1 by omega, exp]; exact Nat.lt_pow_succ_log_self hp.one_lt X
    refine mem_biUnion.mpr ⟨s, mem_range.mpr sX, mem_filter.mpr ⟨ax, p, ?_, bad⟩⟩
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, p19,
      exp ▸ Nat.pow_log_le_self p Xpos.ne', upper⟩
  have one (s : ℕ) : ((U s).card : ℝ) ≤ 8 * (((T + s : ℕ) : ℝ) + 1) * (3 / 5 : ℝ) ^ (T + s) * X := by
    let t := T + s
    have n := shell_failures X t (P s) (fun p hp => (mem_filter.mp hp).2)
    have castBound : (5 : ℝ) ^ t * ((U s).card : ℝ) ≤
        8 * (3 : ℝ) ^ t * (((t : ℝ) + 1) * X) := by exact_mod_cast n
    have pos : (0 : ℝ) < 5 ^ t := by positivity
    calc ((U s).card : ℝ) ≤ (8 * (3 : ℝ) ^ t * (((t : ℝ) + 1) * X)) / 5 ^ t :=
            (le_div_iff₀ pos).mpr (by simpa only [mul_comm ((U s).card : ℝ)] using castBound)
         _ = _ := by change _ = 8 * ((t : ℝ) + 1) * (3 / 5 : ℝ) ^ t * X; rw [div_pow]; ring
  have count : B.card ≤ ∑ s ∈ range (X + 1), (U s).card :=
    (card_le_card cover).trans card_biUnion_le
  change (B.card : ℝ) ≤ _
  calc (B.card : ℝ) ≤ ∑ s ∈ range (X + 1), ((U s).card : ℝ) := by exact_mod_cast count
       _ ≤ _ := sum_le_sum (fun s _ => one s)
       _ = (∑ s ∈ range (X + 1), (8 * (((T + s : ℕ) : ℝ) + 1) * (3 / 5 : ℝ) ^ (T + s))) * X := (sum_mul ..).symm
       _ ≤ _ := mul_le_mul_of_nonneg_right (finite_tail T (X + 1)) (Nat.cast_nonneg X)

theorem squareTail (B X : ℕ) (hB : 0 < B) :
    B * ((range X).filter fun a => ∃ p > B, p ^ 2 ∣ a + 1).card ≤ X := by
  let S := (range X).filter fun a => ∃ p > B, p ^ 2 ∣ a + 1
  have hsub : S ⊆ (Ioc B (max B X)).biUnion
      (fun p => (range X).filter fun a => p ^ 2 ∣ a + 1) := by
    intro a ha
    simp only [S, mem_filter, mem_range] at ha
    obtain ⟨ha, p, hpB, hpd⟩ := ha
    have hpX : p ≤ X := calc
      p ≤ p ^ 2 := by nlinarith
      _ ≤ a + 1 := Nat.le_of_dvd (by omega) hpd
      _ ≤ X := by omega
    exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hpB, hpX.trans (le_max_right _ _)⟩,
      mem_filter.mpr ⟨mem_range.mpr ha, hpd⟩⟩
  have hcount : S.card ≤ ∑ p ∈ Ioc B (max B X), X / p ^ 2 := by
    simpa only [Nat.card_multiples] using (card_le_card hsub).trans card_biUnion_le
  have hcast : (S.card : ℝ) ≤ ∑ p ∈ Ioc B (max B X), ((X / p ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hsum : (S.card : ℝ) ≤ (X : ℝ) * (B : ℝ)⁻¹ := calc
    (S.card : ℝ) ≤ ∑ p ∈ Ioc B (max B X), ((X / p ^ 2 : ℕ) : ℝ) := hcast
    _ ≤ ∑ p ∈ Ioc B (max B X), (X : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < p := hB.trans (mem_Ioc.mp hp).1
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self X (p ^ 2)
    _ = (X : ℝ) * ∑ p ∈ Ioc B (max B X), ((p : ℝ) ^ 2)⁻¹ := by
      rw [mul_sum]
    _ ≤ (X : ℝ) * (B : ℝ)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_Ioc_inv_sq_le_sub hB.ne' (le_max_left B X)).trans
        (sub_le_self _ (by positivity))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hsum
  exact_mod_cast (show (B : ℝ) * S.card ≤ X by simpa [mul_comm] using hsum)

theorem windowCount (P : ℕ → Prop) (L N : ℕ) :
    ((range N).filter fun a => ∃ i ∈ range L, P (a + i)).card ≤
      L * ((range (N + L)).filter P).card := by
  let A := (range (N + L)).filter P
  let E := fun i => (range N).filter fun a => P (a + i)
  have hsub : ((range N).filter fun a => ∃ i ∈ range L, P (a + i)) ⊆
      (range L).biUnion E := by
    intro a ha
    obtain ⟨ha, i, hi, hP⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨ha, hP⟩⟩
  have hcard (i : ℕ) (hi : i ∈ range L) : (E i).card ≤ A.card := by
    refine card_le_card_of_injOn (· + i) ?_ ?_
    · intro a ha
      change a ∈ E i at ha
      obtain ⟨ha, hP⟩ := mem_filter.mp ha
      have hsum : a + i < N + L := by
        have := mem_range.mp ha
        have := mem_range.mp hi
        omega
      exact mem_filter.mpr ⟨mem_range.mpr hsum, hP⟩
    · intro a _ b _ h
      exact Nat.add_right_cancel h
  calc
    _ ≤ ∑ i ∈ range L, (E i).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _i ∈ range L, A.card := sum_le_sum hcard
    _ = _ := by simp [A]

private lemma one_carry {p m j : ℕ} (hp : p.Prime) (positive : 1 ≤ j)
    (carry : p ^ j ≤ 2 * (m % p ^ j)) : 1 ≤ m.centralBinom.factorization p := by
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp
    (show Nat.log p (m + m) < Nat.log p (m + m) + j + 1 by omega)]
  exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨positive, by omega⟩, by simpa [two_mul] using carry⟩⟩

private lemma high_cofactor_carry {p m : ℕ} (hp : p.Prime) (j : ℕ)
    (high : p ≤ 2 * (m / p / p ^ j % p)) : 1 ≤ m.centralBinom.factorization p := by
  have dig : p ≤ 2 * (m / p ^ (j + 1) % p) := by simpa only [pow_succ', Nat.div_div_eq_div_mul] using high
  apply one_carry (j:=j + 2) hp (by omega)
  rw [pow_succ p (j + 1), Nat.mod_mul]
  nlinarith only [Nat.mul_le_mul_left (p ^ (j + 1)) dig, Nat.zero_le (m % p ^ (j + 1))]

/-- For m < p² the square-root threshold itself provides the required
carry. In the interior a single high cofactor digit suffices when p has
multiplicity one. -/
theorem certify_large {p m T : ℕ} (hp : p.Prime) (hm : 0 < m) (sq : ¬ p ^ 2 ∣ m)
    (smooth : p ^ 2 ≤ 2 * m)
    (interior : p ^ 2 ≤ m → ∃ j < T, p ≤ 2 * (m / p / p ^ j % p)) :
    m.factorization p ≤ m.centralBinom.factorization p := by
  have bound : m.factorization p ≤ 1 := by
    by_contra! bad; exact sq ((hp.pow_dvd_iff_le_factorization hm.ne').mpr bad)
  apply bound.trans
  by_cases h : p ^ 2 ≤ m
  · obtain ⟨j, _, high⟩ := interior h
    exact high_cofactor_carry hp j high
  · exact one_carry (j:=2) hp (by decide) (by simpa only [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)] using smooth)

/-- A large prime factor above the square-root threshold obstructs a
single site already. -/
theorem necessary_smooth {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (pd : p ∣ m)
    (ok : m.factorization p ≤ m.centralBinom.factorization p) : p ^ 2 ≤ 2 * m := by
  by_contra! big
  have bound : Nat.log p (m + m) < 2 := Nat.log_lt_of_lt_pow (by omega) (by omega)
  have noCarry : m.centralBinom.factorization p = 0 := by
    rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp bound, card_eq_zero, filter_eq_empty_iff]
    intro j hj
    have jj : j = 1 := by obtain ⟨jl, jh⟩ := mem_Ico.mp hj; omega
    subst j
    simp [Nat.dvd_iff_mod_eq_zero.mp pd, hp.ne_zero]
  have pos := (hp.dvd_iff_one_le_factorization hm.ne').mp pd
  omega

/-- The union over all shifts costs one factor of the run length. -/
theorem small_window_loss (L N T D : ℕ) (LN : L ≤ N)
    (margin : 8 * D * L * (20 * T + 50) * 3 ^ T ≤ 5 ^ T) :
    4 * D * ((range N).filter (fun a => ∃ i ∈ range L, ∃ p : ℕ, p.Prime ∧ 19 ≤ p ∧ p ^ (T + 1) ≤ N + L ∧
      (a + i + 1).centralBinom.factorization p < (a + i + 1).factorization p)).card ≤ N := by
  classical
  let P := fun a : ℕ => ∃ p : ℕ, p.Prime ∧ 19 ≤ p ∧ p ^ (T + 1) ≤ N + L ∧
      (a + 1).centralBinom.factorization p < (a + 1).factorization p
  let S := ((range (N + L)).filter P).card
  let W := ((range N).filter (fun a => ∃ i ∈ range L, P (a + i))).card
  have sites : (S : ℝ) ≤ ((20 * (T : ℝ) + 50) * (3 / 5 : ℝ) ^ T) * (N + L : ℕ) := small_prime_tail (N + L) T
  have windows : W ≤ L * S := windowCount P L N
  have castWindows : (W : ℝ) ≤ (L : ℝ) * S := by exact_mod_cast windows
  have castMargin : 8 * (D : ℝ) * L * (20 * (T : ℝ) + 50) * (3 : ℝ) ^ T ≤ (5 : ℝ) ^ T := by exact_mod_cast margin
  have loss : 8 * (D : ℝ) * L * (20 * (T : ℝ) + 50) * (3 / 5 : ℝ) ^ T ≤ 1 := by
    rw [div_pow, ←mul_div_assoc, div_le_one (by positivity)]
    exact castMargin
  have length : ((N + L : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (by omega : N + L ≤ 2 * N)
  have small : 4 * (D : ℝ) * W ≤ N := calc
    4 * (D : ℝ) * W ≤ 4 * D * (L * S : ℝ) := mul_le_mul_of_nonneg_left castWindows (by positivity)
    _ ≤ 4 * D * (L * (((20 * (T : ℝ) + 50) * (3 / 5 : ℝ) ^ T) * (N + L : ℕ))) := by gcongr
    _ ≤ 4 * D * (L * (((20 * (T : ℝ) + 50) * (3 / 5 : ℝ) ^ T) * (2 * N))) := by gcongr
    _ = (8 * D * L * (20 * (T : ℝ) + 50) * (3 / 5 : ℝ) ^ T) * N := by ring
    _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right loss (Nat.cast_nonneg N)
    _ = _ := one_mul _
  exact_mod_cast small

theorem square_window_loss (L N D : ℕ) (Lpos : 0 < L) (Dpos : 0 < D) (LN : L ≤ N) :
    let B := 8 * D * L
    4 * D * ((range N).filter (fun a => ∃ i ∈ range L, ∃ p > B, p ^ 2 ∣ a + i + 1)).card ≤ N := by
  classical
  let B := 8 * D * L
  let P := fun a : ℕ => ∃ p > B, p ^ 2 ∣ a + 1
  let S := ((range (N + L)).filter P).card
  let W := ((range N).filter (fun a => ∃ i ∈ range L, P (a + i))).card
  have sites : B * S ≤ N + L := squareTail B (N + L) (by dsimp [B]; positivity)
  have windows : W ≤ L * S := windowCount P L N
  have joined := Nat.mul_le_mul_left (4 * D) windows
  dsimp only [B] at sites
  change 4 * D * W ≤ N
  nlinarith only [joined, sites, LN]

private lemma low_digits_zero {p m t : ℕ} (hp : p.Prime) (hm : 0 < m) (size : m < p ^ t)
    (low : ∀ j < t, 2 * (m / p ^ j % p) < p) : m.centralBinom.factorization p = 0 := by
  have prefixBound (k : ℕ) (kt : k ≤ t) : 2 * (m % p ^ k) < p ^ k := by
    induction k with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      have bottom := ih (by omega)
      have top := Nat.mul_le_mul_left (p ^ j) (show 2 * (m / p ^ j % p) + 1 ≤ p from low j (by omega))
      rw [pow_succ, Nat.mod_mul]
      nlinarith only [bottom, top]
  have all := prefixBound t le_rfl
  rw [Nat.mod_eq_of_lt size] at all
  have bound : Nat.log p (m + m) < t := Nat.log_lt_of_lt_pow (by omega) (by omega)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp bound, card_eq_zero, filter_eq_empty_iff]
  intro j hj impossible
  have no := prefixBound j (mem_Ico.mp hj).2.le
  omega

theorem necessary_digit {p m T : ℕ} (hp : p.Prime) (hm : 0 < m) (pd : p ∣ m)
    (size : m < p ^ (T + 1)) (ok : m.factorization p ≤ m.centralBinom.factorization p) :
    ∃ j < T, p ≤ 2 * (m / p / p ^ j % p) := by
  by_contra! bad
  have low (j : ℕ) (hj : j < T + 1) : 2 * (m / p ^ j % p) < p := by
    cases j with
    | zero => simp [Nat.dvd_iff_mod_eq_zero.mp pd, hp.pos]
    | succ i => simpa only [pow_succ', Nat.div_div_eq_div_mul] using bad i (by omega)
  have zero := low_digits_zero hp hm size low
  have minval := (hp.dvd_iff_one_le_factorization hm.ne').mp pd
  omega

private lemma exists_margin (D L : ℕ) :
    ∃ T : ℕ, 1 ≤ T ∧ 8 * D * L * (20 * T + 50) * 3 ^ T ≤ 5 ^ T := by
  let r := 1000 * (D * L) + 1
  refine ⟨4 * r, by dsimp [r]; omega, ?_⟩
  have lin : 8 * D * L * (20 * (4 * r) + 50) ≤ (r + 1) ^ 2 := by
    dsimp [r]; ring_nf; omega
  have pow : r + 1 ≤ 2 ^ r := Nat.lt_pow_self (by decide : 1 < 2)
  have quad : (r + 1) ^ 2 ≤ 2 ^ (2 * r) := calc
    _ ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left pow 2
    _ = _ := by rw [←pow_mul, Nat.mul_comm r 2]
  have grow := Nat.pow_le_pow_left (by decide : 2 * 3 ^ 2 ≤ 5 ^ 2) (2 * r)
  rw [mul_pow, ←pow_mul, ←pow_mul, show 2 * (2 * r) = 4 * r by ring] at grow
  exact (Nat.mul_le_mul_right _ (lin.trans quad)).trans grow

/-- Positive upper density of square-root-smooth windows at a seeded width. -/
def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    let L := k + 2
    ∃ d : ℕ, 0 < d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d*
      ((range N).filter (fun a => ∀ i ∈ range L, ∀ p : ℕ, p.Prime → L < p → p ∣ a + i + 1 → p ^ 2 ≤ 2 * (a + i + 1))).card

/-- At a later height after each smooth-rich sample, a positive fraction
also has a high digit at each interior large prime. The cutoff and the
fraction must meet the explicit finite tail budget. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    let L := k + 2
    ∀ d : ℕ, 0 < d → ∃ e : ℕ, 0 < e ∧ ∃ T : ℕ, 1 ≤ T ∧
    8 * (d * e) * L * (20 * T + 50) * 3 ^ T ≤ 5 ^ T ∧
    ∀ M : ℕ, 0 < M → M ≤ d * ((range M).filter (fun a => ∀ i ∈ range L, ∀ p : ℕ, p.Prime → L < p → p ∣ a + i + 1 → p ^ 2 ≤ 2 * (a + i + 1))).card →
      ∃ N ≥ M, N ≤ d * e * ((range N).filter (fun a => (∀ i ∈ range L, ∀ p : ℕ, p.Prime → L < p → p ∣ a + i + 1 → p ^ 2 ≤ 2 * (a + i + 1)) ∧
        (∀ i ∈ range L, ∀ p : ℕ, p.Prime → L < p → p ∣ a + i + 1 → p ^ 2 ≤ a + i + 1 →
      N + L < p ^ (T + 1) → ∃ j < T, p ≤ 2 * ((a + i + 1) / p / p ^ j % p)))).card

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H1 := by
  classical
  intro smoothRuns interiors k hk seed
  let L := k + 2
  have Lpos : 0 < L := by dsimp [L]; omega
  obtain ⟨d, hd, dense⟩ := smoothRuns k hk seed
  obtain ⟨e, he, T, _, margin, compare⟩ := interiors k hk seed d hd
  let D := d * e
  let B := 8 * D * L
  have Dpos : 0 < D := Nat.mul_pos hd he
  refine ⟨2 * D, by omega, fun M => ?_⟩
  obtain ⟨K, largeK, rich⟩ := dense (max M (max L (B ^ (T + 1))))
  have LK := (le_max_left L _).trans ((le_max_right M _).trans largeK)
  obtain ⟨N, largeN, many⟩ := compare K (Lpos.trans_le LK) rich
  have LN := LK.trans largeN
  have BN : B ^ (T + 1) ≤ N := (le_max_right L _).trans ((le_max_right M _).trans (largeK.trans largeN))
  refine ⟨N, (le_max_left M _).trans (largeK.trans largeN), ?_⟩
  let F := (range N).filter (fun a => (∀ i ∈ range L, ∀ p : ℕ, p.Prime → L < p → p ∣ a + i + 1 → p ^ 2 ≤ 2 * (a + i + 1)) ∧ (∀ i ∈ range L, ∀ p : ℕ, p.Prime → L < p → p ∣ a + i + 1 → p ^ 2 ≤ a + i + 1 →
      N + L < p ^ (T + 1) → ∃ j < T, p ≤ 2 * ((a + i + 1) / p / p ^ j % p)))
  let G := (range N).filter (fun a => ∀ i ∈ range L, ∀ p : ℕ, L < p →
      (a + i + 1).factorization p ≤ (a + i + 1).centralBinom.factorization p)
  let E := (range N).filter (fun a => ∃ i ∈ range L, ∃ p : ℕ, p.Prime ∧ 19 ≤ p ∧ p ^ (T + 1) ≤ N + L ∧
      (a + i + 1).centralBinom.factorization p < (a + i + 1).factorization p)
  let Q := (range N).filter (fun a => ∃ i ∈ range L, ∃ p > B, p ^ 2 ∣ a + i + 1)
  have first : 4 * D * E.card ≤ N := small_window_loss L N T D LN margin
  have second : 4 * D * Q.card ≤ N := square_window_loss L N D Lpos Dpos LN
  have split : F ⊆ G ∪ (E ∪ Q) := by
    intro a ha
    obtain ⟨ax, smooth, carry⟩ := mem_filter.mp ha
    by_cases ea : a ∈ E
    · exact mem_union_right _ (mem_union_left _ ea)
    by_cases qa : a ∈ Q
    · exact mem_union_right _ (mem_union_right _ qa)
    apply mem_union_left
    refine mem_filter.mpr ⟨ax, ?_⟩
    intro i hi p pL
    by_contra! bad
    let m := a + i + 1
    have prime : p.Prime := by
      by_contra np
      rw [Nat.factorization_eq_zero_of_not_prime (a + i + 1) np] at bad
      exact Nat.not_lt_zero _ bad
    have pd : p ∣ m := (prime.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr
      ((Nat.zero_le _).trans_lt bad)
    by_cases below : p ^ (T + 1) ≤ N + L
    · have p19 : 19 ≤ p := by dsimp [L] at pL; omega
      exact ea (mem_filter.mpr ⟨ax, i, hi, p, prime, p19, below, bad⟩)
    have above : B < p := by
      by_contra! wrong
      exact below ((Nat.pow_le_pow_left wrong (T + 1)).trans (BN.trans (Nat.le_add_right _ _)))
    have sq : ¬ p ^ 2 ∣ m := fun hit => qa (mem_filter.mpr ⟨ax, i, hi, p, above, hit⟩)
    have test := certify_large (T:=T) prime (Nat.succ_pos _) sq (smooth i hi p prime pL pd)
      (fun inside => carry i hi p prime pL pd inside (Nat.lt_of_not_ge below))
    exact (Nat.not_lt_of_ge test) bad
  have parts := (card_le_card split).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le E Q) G.card))
  have scaled := Nat.mul_le_mul_left D parts
  have posF : N ≤ D * F.card := many
  have survivor : N ≤ 2 * D * G.card := by nlinarith only [posF, scaled, first, second]
  apply survivor.trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro a ha
  simp only [G, mem_filter] at ha ⊢
  exact ha

/-- Neither residual condition costs an unproved extra assumption: any
positive density of genuinely good windows supplies both of them. -/
theorem characterization : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H1 ↔ H1 ∧ H2 := by
  classical
  constructor
  · intro original
    constructor
    · intro k hk seed
      obtain ⟨d, hd, frequent⟩ := original k hk seed
      refine ⟨d, hd, fun M => ?_⟩
      obtain ⟨N, hN, many⟩ := frequent M
      refine ⟨N, hN, many.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
      intro a ha
      simp only [mem_filter] at ha ⊢
      obtain ⟨ax, ok⟩ := ha
      exact ⟨ax, fun i hi p hp large pd => necessary_smooth hp (Nat.succ_pos _) pd (ok i hi p large)⟩
    · intro k hk seed L d hd
      obtain ⟨e, he, frequent⟩ := original k hk seed
      obtain ⟨T, ht, margin⟩ := exists_margin (d * e) L
      refine ⟨e, he, T, ht, margin, fun M _ _ => ?_⟩
      obtain ⟨N, hN, many⟩ := frequent M
      refine ⟨N, hN, many.trans (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ hd) (card_le_card ?_))⟩
      intro a ha
      simp only [mem_filter] at ha ⊢
      obtain ⟨ax, ok⟩ := ha
      refine ⟨ax, (fun i hi p hp large pd => necessary_smooth hp (Nat.succ_pos _) pd (ok i hi p large)), ?_⟩
      intro i hi p hp large pd _ threshold
      have an := mem_range.mp ax
      have ik := mem_range.mp hi
      exact necessary_digit hp (Nat.succ_pos _) pd (by omega) (ok i hi p large)
  · rintro ⟨smooth, interiors⟩
    exact main smooth interiors

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R2
