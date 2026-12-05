import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1
import Mathlib

/-!
# A totient correlation for runs of central-binomial divisibility

Write C(a) for the central binomial coefficient and x_i for a+i+1. Give a start
the weight obtained by multiplying gcd(x_i^2,C(a))/x_i^2 over the window.
The mean absolute difference between this weight and the indicator that every
row passes the self-divisibility tests at primes above the width tends to zero.
The estimate also bounds the discrepancy on every subset of a given prefix.

At a prime greater than twice the width, a failed row forces its denominator
after cancellation to be at least that prime. The digit estimate in PR 97734
bounds the remaining failed rows. In the reverse direction, outside a set of
density zero every bounded prime supplies the full square at the starting
point. The proof uses maximal base-p blocks and the square sieve of PR 73497.
The block factorization appeared in the root problem's notes 373218 and 373241.
The finite-prime comparison is related to PR 60489 and the whole-product
density comparison for Problems 396 and 727 by Plasma AI, L23.

H1 proves the mean absolute error bound. H2 expands each gcd by Euler's
totient sum and asks for a positive upper mean of the resulting product.
The final equivalence keeps the seed assumption of the assigned step.
-/

-- Credit: @csjune
-- uses note #392168
-- uses note #394551


namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R3

open Finset
open scoped Classical

-- The digit-moment and periodic-block proofs of bad_at_prime are from PR 97734.
-- Its window count also appears in PR 70319.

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

theorem shift_product (m w : ℕ) :
    ((range w).prod fun j => m+j+1) * (m+w).centralBinom =
      (2^w * (range w).prod fun j => 2*(m+j)+1) * m.centralBinom := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [prod_range_succ, prod_range_succ, pow_succ, ← Nat.add_assoc m w 1,
      Nat.mul_assoc, Nat.succ_mul_centralBinom_succ]
    calc
      _ = (2*(2*(m+w)+1)) * (((range w).prod fun j => m+j+1) * (m+w).centralBinom) := by ring
      _ = _ := by rw [ih]; ring

theorem row_prime_transfer {m i p : ℕ} (hp : p.Prime) (large : 2*(i+1)<p) :
    ((m+i+1)^2).factorization p ≤ m.centralBinom.factorization p ↔
    (m+i+1).factorization p ≤ (m+i+1).centralBinom.factorization p := by
  by_cases hit : p ∣ m+i+1
  · have earlier : ¬p ∣ (range i).prod (fun j => m+j+1) := by
      intro bad
      obtain ⟨j,hj,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp bad
      have lt := mem_range.mp hj
      have delta := Nat.dvd_sub hit hdiv
      rw [show m+i+1-(m+j+1)=i-j by omega] at delta
      have := Nat.le_of_dvd (show 0 < (i - j) by omega) delta
      omega
    have oddpart : ¬p ∣ (range (i+1)).prod (fun j => 2*(m+j)+1) := by
      intro bad
      obtain ⟨j,hj,hdiv⟩ := (hp.prime.dvd_finsetProd_iff _).mp bad
      have lt := mem_range.mp hj
      have delta := Nat.dvd_sub (dvd_mul_of_dvd_right hit 2) hdiv
      rw [show 2*(m+i+1)-(2*(m+j)+1)=2*(i-j)+1 by omega] at delta
      have := Nat.le_of_dvd (show 0<2*(i-j)+1 by omega) delta
      omega
    have notTwo : ¬p ∣ (2:ℕ)^(i+1) := fun d => by
      have le := Nat.le_of_dvd (by decide : 0<(2:ℕ)) (hp.dvd_of_dvd_pow d)
      omega
    have pre : (range i).prod (fun j => m+j+1) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
    have odd0 : (range (i+1)).prod (fun j => 2*(m+j)+1) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
    have two0 : (2:ℕ)^(i+1) ≠ 0 := pow_ne_zero _ (by decide)
    have cross := congrArg (fun x : ℕ => x.factorization p) (shift_product m (i+1))
    rw [prod_range_succ (fun j => m+j+1) i, ← Nat.add_assoc m i 1] at cross
    change (_ * (m+i+1).centralBinom).factorization p = (_ * m.centralBinom).factorization p at cross
    simp only [Nat.factorization_mul (mul_ne_zero pre (Nat.succ_ne_zero _)) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul pre (Nat.succ_ne_zero _), Nat.factorization_mul (mul_ne_zero two0 odd0)
        (Nat.centralBinom_ne_zero m), Nat.factorization_mul two0 odd0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd earlier, Nat.factorization_eq_zero_of_not_dvd notTwo,
      Nat.factorization_eq_zero_of_not_dvd oddpart, zero_add] at cross
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    change (m+i+1).factorization p + (m+i+1).centralBinom.factorization p = m.centralBinom.factorization p at cross
    change 2*(m+i+1).factorization p ≤ m.centralBinom.factorization p ↔ _
    omega
  · simp [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hit]

theorem bounded_deficit {A x C p : ℕ} (hx : x ≠ 0) (hC : C ≠ 0)
    (bounded : x / x.gcd C ≤ A) (big : A < p) :
    x.factorization p ≤ C.factorization p := by
  have divides := Nat.gcd_dvd_left x C
  have pos := Nat.div_gcd_pos_of_pos_left C (Nat.pos_of_ne_zero hx)
  have eq := Nat.div_mul_cancel divides
  have nope : ¬p ∣ x / x.gcd C := fun dv => (not_le_of_gt big) ((Nat.le_of_dvd pos dv).trans bounded)
  have val := congrArg (fun n : ℕ => n.factorization p) eq
  change ((x / x.gcd C) * x.gcd C).factorization p = x.factorization p at val
  rw [Nat.factorization_mul pos.ne' (Nat.gcd_ne_zero_left hx), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd nope, zero_add] at val
  rw [←val]
  exact (Nat.factorization_le_iff_dvd (Nat.gcd_ne_zero_left hx) hC).mpr (Nat.gcd_dvd_right ..) p

theorem weight_eq {ι : Type*} (s : Finset ι) (f : ι → ℕ) (C : ℕ) :
    (∏ i ∈ s, (((f i).gcd C : ℕ) : ℚ) / (f i : ℚ)) =
      (↑(s.prod fun i => f i / (f i).gcd C) : ℚ)⁻¹ := by
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
  apply prod_congr rfl
  intro i hi
  rw [Nat.cast_div_charZero (Nat.gcd_dvd_left ..), inv_div]

theorem weight_unit {ι : Type*} (s : Finset ι) (f : ι → ℕ) (C : ℕ)
    (hf : ∀ i ∈ s, 0<f i) :
    (∏ i ∈ s, (((f i).gcd C : ℕ) : ℚ) / (f i : ℚ)) ≤ 1 := by
  rw [weight_eq]
  have pos := prod_pos (s := s) (fun i hi => Nat.div_gcd_pos_of_pos_left C (hf i hi))
  have one : (1:ℚ) ≤ (s.prod fun i => f i / (f i).gcd C : ℕ) := by exact_mod_cast pos
  exact (inv_le_one₀ (zero_lt_one.trans_le one)).mpr one

theorem weight_totient {ι : Type*} (s : Finset ι) (f : ι → ℕ) (C : ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, (((f i).gcd C : ℕ) : ℚ) / (f i : ℚ)) =
      ∏ i ∈ s, (((((f i).divisors.filter fun d => d ∣ C).sum Nat.totient : ℕ) : ℚ) / (f i : ℚ)) := by
  apply prod_congr rfl
  intro i hi
  have support : ((f i).divisors.filter fun d => d ∣ C) = ((f i).gcd C).divisors := by
    ext d
    simp [Nat.mem_divisors, hf i hi, Nat.gcd_ne_zero_left (hf i hi), Nat.dvd_gcd_iff]
  rw [support, Nat.sum_totient]

theorem fixed_band_loss (w B t N : ℕ) (hw : 19 ≤ w) (scale : B^(t+1) ≤ N+w) :
    5^t * ((range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, p.Prime ∧ w<p ∧ p≤B ∧
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p).card ≤
      8*3^t*w*(B+1)*(N+w) := by
  let X := N+w
  let primes := (range (B+1)).filter fun p : ℕ => p.Prime ∧ w<p
  let bad := fun p : ℕ => (range X).filter fun a =>
    (a+1).centralBinom.factorization p < (a+1).factorization p
  let P := fun a : ℕ => ∃ p : ℕ, p.Prime ∧ w<p ∧ p≤B ∧
    (a+1).centralBinom.factorization p < (a+1).factorization p
  have sub : (range X).filter P ⊆ primes.biUnion bad := by
    intro a ha
    obtain ⟨ha, p, hp, hwp, hB, loss⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hwp⟩,
      mem_filter.mpr ⟨ha, loss⟩⟩
  have single p (h : p ∈ primes) : 5^t*(bad p).card ≤ 8*3^t*X := by
    obtain ⟨hB,hp,hw'⟩ := mem_filter.mp h
    have l := mem_range.mp hB
    exact (bad_at_prime hp (by omega) ((Nat.pow_le_pow_left (by omega : p≤B) _).trans scale)).trans
      (Nat.mul_le_mul_left _ (Nat.div_le_self X p))
  have many : 5^t*((range X).filter P).card ≤ (B+1)*(8*3^t*X) := calc
    _ ≤ 5^t*(∑ p ∈ primes, (bad p).card) :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ p ∈ primes, 5^t*(bad p).card := mul_sum ..
    _ ≤ ∑ _p ∈ primes, 8*3^t*X := sum_le_sum single
    _ = primes.card * (8*3^t*X) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_filter_le ..).trans (card_range (B+1)).le)
  change 5^t*((range N).filter fun a => ∃ i ∈ range w, P (a+i)).card ≤ _
  calc
    _ ≤ 5^t * (w*((range X).filter P).card) := Nat.mul_le_mul_left _ (windowCount P w N)
    _ = w*(5^t*((range X).filter P).card) := by ring
    _ ≤ w*((B+1)*(8*3^t*X)) := Nat.mul_le_mul_left _ many
    _ = _ := by dsimp [X]; ring

theorem exists_gain (K : ℕ) : ∃ t : ℕ, K*3^t ≤ 5^t := by
  refine ⟨2*K, ?_⟩
  calc
    _ ≤ 2^K*3^(2*K) := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le)
    _ = (2*3^2)^K := by rw [mul_pow, pow_mul]
    _ ≤ (5^2)^K := Nat.pow_le_pow_left (by decide) K
    _ = _ := (pow_mul ..).symm

theorem fixed_band_sparse (w B D : ℕ) (hw : 19 ≤ w) :
    ∃ M : ℕ, ∀ N ≥ M, D * ((range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ,
      p.Prime ∧ w<p ∧ p≤B ∧ (a+i+1).centralBinom.factorization p <
        (a+i+1).factorization p).card ≤ N := by
  obtain ⟨t, gain⟩ := exists_gain (D*8*w*(B+1)*2)
  refine ⟨max w (B^(t+1)), fun N hN => ?_⟩
  have wN : w≤N := (le_max_left ..).trans hN
  have sc : B^(t+1)≤N := (le_max_right ..).trans hN
  have hb := fixed_band_loss w B t N hw (sc.trans (Nat.le_add_right ..))
  let C := ((range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, p.Prime ∧ w<p ∧ p≤B ∧
    (a+i+1).centralBinom.factorization p < (a+i+1).factorization p).card
  change 5^t*C ≤ _ at hb
  change D*C ≤ N
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 5^t by positivity)
  calc
    5^t*(D*C) = D*(5^t*C) := by ring
    _ ≤ D*(8*3^t*w*(B+1)*(N+w)) := Nat.mul_le_mul_left _ hb
    _ ≤ D*(8*3^t*w*(B+1)*(2*N)) := by gcongr; omega
    _ = (D*8*w*(B+1)*2*3^t)*N := by ring
    _ ≤ 5^t*N := Nat.mul_le_mul_right _ gain

theorem large_prime_weight (a w B : ℕ) (hB : 0 < B) (cut : 2*w ≤ B)
    {i p : ℕ} (hi : i < w) (hp : p.Prime) (big : B < p)
    (failure : (a+i+1).centralBinom.factorization p < (a+i+1).factorization p) :
    (∏ j ∈ range w, (((((a+j+1)^2).gcd a.centralBinom : ℕ) : ℚ) / (((a+j+1)^2 : ℕ) : ℚ))) ≤ (B : ℚ)⁻¹ := by
  let f := fun j : ℕ => (a+j+1)^2
  let d := fun j : ℕ => f j / (f j).gcd a.centralBinom
  have positive j : 0 < f j := pow_pos (Nat.succ_pos _) 2
  have pos j : 0 < d j := Nat.div_gcd_pos_of_pos_left _ (positive j)
  have uncapped : B < d i := by
    by_contra! low
    have val := bounded_deficit (positive i).ne' (Nat.centralBinom_ne_zero a) low big
    exact failure.not_ge ((row_prime_transfer hp (by omega)).mp val)
  have lower : B ≤ (range w).prod d := uncapped.le.trans (Nat.le_of_dvd
    (prod_pos (fun j _ => pos j)) (dvd_prod_of_mem d (mem_range.mpr hi)))
  change (∏ j ∈ range w, (((f j).gcd a.centralBinom : ℕ) : ℚ) / (f j : ℚ)) ≤ _
  rw [weight_eq]
  exact inv_anti₀ (by exact_mod_cast hB) (by exact_mod_cast lower)

theorem mass_bound (F E : Finset ℕ) (R : ℕ → ℚ) (N : ℕ) (c : ℚ)
    (hc : 0≤c) (size : F.card ≤ N) (unit : ∀ a ∈ F, R a ≤ 1)
    (outside : ∀ a ∈ F, a ∉ E → R a ≤ c) :
    F.sum R ≤ (E.card : ℚ) + N*c := by
  let I := F.filter fun a => a ∈ E
  let J := F.filter fun a => a ∉ E
  have ic : I.card ≤ E.card := card_le_card fun a ha => (mem_filter.mp ha).2
  have jc : J.card ≤ N := (card_filter_le ..).trans size
  rw [← sum_filter_add_sum_filter_not F (fun a => a ∈ E) R]
  apply add_le_add
  · calc
      I.sum R ≤ ∑ _a ∈ I, (1:ℚ) := sum_le_sum fun a ha => unit a (mem_filter.mp ha).1
      _ = (I.card : ℚ) := by simp
      _ ≤ (E.card : ℚ) := by exact_mod_cast ic
  · calc
      J.sum R ≤ ∑ _a ∈ J, c := sum_le_sum fun a ha => outside a (mem_filter.mp ha).1 (mem_filter.mp ha).2
      _ = (J.card : ℚ)*c := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast jc) hc

theorem vanishing_bad_mass (w D : ℕ) (hw : 19 ≤ w) :
    let R (a : ℕ) : ℚ := ∏ i ∈ range w, (((((a+i+1)^2).gcd a.centralBinom : ℕ) : ℚ) /
      (((a+i+1)^2 : ℕ) : ℚ))
    ∃ M : ℕ, ∀ N ≥ M, (D:ℚ) * (((range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, w < p ∧
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p).sum R) ≤ N := by
  let R (a : ℕ) : ℚ := ∏ i ∈ range w, (((((a+i+1)^2).gcd a.centralBinom : ℕ) : ℚ) /
      (((a+i+1)^2 : ℕ) : ℚ))
  let B := 2*w + 2*(D+1)
  have cut : 2*w≤B := by dsimp [B]; omega
  have pos : 0 < B := by dsimp [B]; omega
  have bd : 2*D≤B := by dsimp [B]; omega
  obtain ⟨M, scarce⟩ := fixed_band_sparse w B (2*D) hw
  refine ⟨M, fun N hN => ?_⟩
  let E := (range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, p.Prime ∧ w<p ∧ p≤B ∧
    (a+i+1).centralBinom.factorization p < (a+i+1).factorization p
  let F := (range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, w<p ∧
    (a+i+1).centralBinom.factorization p < (a+i+1).factorization p
  have count : (2*D)*E.card ≤ N := scarce N hN
  have bound : F.sum R ≤ (E.card:ℚ) + N*(B:ℚ)⁻¹ := by
    apply mass_bound F E R N _ (by positivity) ((card_filter_le ..).trans (card_range N).le)
    · exact fun a _ => weight_unit _ _ _ (fun i _ => pow_pos (Nat.succ_pos (a+i)) 2)
    · intro a ha notE
      obtain ⟨ha, i, hi, p, hpw, fail⟩ := mem_filter.mp ha
      have hp : p.Prime := by
        by_contra np
        simp [Nat.factorization_eq_zero_of_not_prime _ np] at fail
      have big : B<p := by
        by_contra! small
        exact notE (mem_filter.mpr ⟨ha, i, hi, p, hp, hpw, small, fail⟩)
      exact large_prime_weight a w B pos cut (mem_range.mp hi) hp big fail
  change (D:ℚ) * F.sum R ≤ N
  have smallE : (2:ℚ)*D*E.card ≤ N := by exact_mod_cast count
  have center : (2:ℚ)*D*(B:ℚ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by exact_mod_cast pos)]
    exact_mod_cast bd
  have smallO := mul_le_mul_of_nonneg_left center (Nat.cast_nonneg (α := ℚ) N)
  have total := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℚ) D)
  linarith only [smallE, smallO, total]

-- Exact factorization across a base-p block, followed by the maximal-digit
-- and square-sieve counts from PR 73497.

theorem valuation_of_agreement {p h a r : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hr : 0 < r) (hsmall : r < p^h)
    (agree : ∀ j ≤ h, p^j ∣ a ↔ p^j ∣ r) : a.factorization p = r.factorization p := by
  have H : r.factorization p < h := by
    by_contra! hh
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd hr ((hp.pow_dvd_iff_le_factorization hr.ne').mpr hh))
  have hlow := (hp.pow_dvd_iff_le_factorization ha).mp
    ((agree _ H.le).mpr ((hp.pow_dvd_iff_le_factorization hr.ne').mpr le_rfl))
  have hhigh : ¬ r.factorization p + 1 ≤ a.factorization p := fun hh =>
    Nat.pow_succ_factorization_not_dvd hr.ne' hp
      ((agree _ H).mp ((hp.pow_dvd_iff_le_factorization ha).mpr hh))
  omega

theorem val_right {p h r : ℕ} (hp : p.Prime) (q : ℕ) (hr : 0 < r) (hsmall : r < p^h) :
    (p^h*q+r).factorization p = r.factorization p := by
  apply valuation_of_agreement hp (by omega) hr hsmall
  intro j hj
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left (pow_dvd_pow p hj) q)).symm

theorem fac_succ (p a : ℕ) :
    (a+1).factorial.factorization p = (a+1).factorization p + a.factorial.factorization p := by
  simp [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]

theorem fac_scale {p : ℕ} (hp : p.Prime) (h q : ℕ) :
    (p^h*q).factorial.factorization p =
      q.factorial.factorization p + q*(p^h).factorial.factorization p := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', Nat.mul_assoc, Nat.factorization_factorial_mul hp, ih,
      Nat.factorization_factorial_mul hp]
    ring

theorem fac_block {p h : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p^h) :
    (p^h*q+r).factorial.factorization p =
      q.factorial.factorization p + q*(p^h).factorial.factorization p + r.factorial.factorization p := by
  induction r with
  | zero => simpa using fac_scale hp h q
  | succ r ih =>
    rw [← Nat.add_assoc, fac_succ, fac_succ p r, ih (by omega),
      Nat.add_assoc (p^h*q) r 1, val_right hp q (by omega) hr]
    omega

theorem fac_central (p n : ℕ) :
    n.centralBinom.factorization p + 2*n.factorial.factorization p =
      (2*n).factorial.factorization p := by
  have h := Nat.add_choose_mul_factorial_mul_factorial n n
  rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hv := congrArg (fun x : ℕ => x.factorization p) h
  simp only [Nat.factorization_mul (mul_ne_zero (Nat.centralBinom_ne_zero n) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero _), Nat.factorization_mul (Nat.centralBinom_ne_zero n)
    (Nat.factorial_ne_zero _), Finsupp.coe_add, Pi.add_apply] at hv
  omega

theorem central_block {p h : ℕ} (hp : p.Prime) (q r : ℕ) (hr : r < p^h) :
    (p^h*q+r).centralBinom.factorization p =
      q.centralBinom.factorization p + r.centralBinom.factorization p +
      (if p^h ≤ 2*r then (2*q+1).factorization p else 0) := by
  have Hn := fac_central p (p^h*q+r)
  have Hq := fac_central p q
  have Hr := fac_central p r
  have Fn := fac_block hp q r hr
  split
  · rename_i hc
    let s := 2*r-p^h
    have hsr : p^h + s = 2*r := by dsimp [s]; omega
    have hs : s < p^h := by dsimp [s]; omega
    have H2 := fac_block hp (2*q+1) s hs
    have he : p^h*(2*q+1)+s = 2*(p^h*q+r) := by
      calc
        _ = 2*(p^h*q)+(p^h+s) := by ring
        _ = _ := by rw [hsr]; ring
    rw [he,fac_succ] at H2
    have Hlo := fac_block hp 1 s hs
    simp only [Nat.factorial_one, Nat.factorization_one, Finsupp.zero_apply, one_mul,
      zero_add, mul_one, hsr] at Hlo
    rw [Nat.add_mul,one_mul,show 2*q*(p^h).factorial.factorization p =
      2*(q*(p^h).factorial.factorization p) by ring] at H2
    omega
  · rename_i hc
    have H2 := fac_block hp (2*q) (2*r) (by omega : 2*r<p^h)
    rw [show p^h*(2*q)+2*r = 2*(p^h*q+r) by ring,
      show 2*q*(p^h).factorial.factorization p = 2*(q*(p^h).factorial.factorization p) by ring] at H2
    omega


theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

/-- Counting integers whose first k digits all avoid the largest digit.
The induction removes the units digit. -/
theorem omitted_digit_count {q : ℕ} (hq : 2 ≤ q) (k d : ℕ) :
    ((range (d*q^k)).filter (fun n => ∀ i < k, n / q^i % q ≠ q-1)).card ≤ d*(q-1)^k := by
  let Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1
  change ((range (d*q^k)).filter (Omits q k)).card ≤ d*(q-1)^k
  induction k with
  | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
  | succ j ih =>
    let prev := (range (d*q^j)).filter (Omits q j)
    have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
        (prev ×ˢ range (q-1)).card := by
      apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
      · intro n hn
        obtain ⟨hr, missing⟩ := mem_filter.mp hn
        have nlt := mem_range.mp hr
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
          simpa only [pow_succ, Nat.mul_assoc] using nlt
        · intro i hi
          simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
            (missing (i+1) (by omega))
        · have h := missing 0 (by omega)
          simp only [pow_zero, Nat.div_one] at h
          have := Nat.mod_lt n (show 0 < q by omega)
          change n%q < q-1
          omega
      · intro a _ b _ eq
        have e₁ : a/q=b/q := congrArg Prod.fst eq
        have e₂ : a%q=b%q := congrArg Prod.snd eq
        rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
    rw [card_product, card_range] at bound
    exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

/-- The omission estimate on complete digit blocks implies density zero on
arbitrary initial intervals. Round the interval up to a full block. -/
theorem maximal_digit_in_one_base {q : ℕ} (hq : 2 ≤ q) (C : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M, ∃ E : Finset ℕ, C*E.card ≤ N ∧
      ∀ n < N, n ∉ E → ∃ i : ℕ, n / q^i % q = q-1 := by
  let j := 2*C*(q-1)+1
  have ratio : 2*C*(q-1)^j ≤ q^j := by
    have h := power_gain (q-1) (2*C*(q-1))
    rw [show q-1+1=q by omega] at h
    change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
    rw [pow_succ]
    have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) =
        (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
    rw [hh]
    dsimp [j]
    rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
    omega
  refine ⟨q^j, ?_⟩
  intro N hN
  let d := N/q^j + 1
  have pos : 0 < q^j := Nat.pow_pos (by omega)
  have lim : N < d*q^j := by
    have h := Nat.mod_lt N pos
    have e := Nat.mod_add_div N (q^j)
    dsimp [d]
    rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
    omega
  let E := (range (d*q^j)).filter (fun n => ∀ i < j, n / q^i % q ≠ q-1)
  refine ⟨E, ?_, ?_⟩
  · have twice := Nat.mul_le_mul_left (2*C) (omitted_digit_count hq j d)
    have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
      simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
    have dd : d*q^j ≤ N+q^j := by
      dsimp [d]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
    have tot := twice.trans (scale.trans dd)
    rw [Nat.mul_assoc] at tot
    exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

  · intro n hn outside
    by_contra! absent
    exact outside (mem_filter.mpr ⟨mem_range.mpr (hn.trans lim), fun i _ => absent i⟩)

/-- A finite union of the single-base omission sets still has density zero. -/
theorem maximal_digits_in_finite_bases : ∀ Q D : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∃ E : Finset ℕ,
    D * E.card ≤ N ∧ ∀ m < N, m ∉ E → ∀ q : ℕ, 2 ≤ q → q ≤ Q →
      ∃ j : ℕ, m / q^j % q = q-1 := by
  intro Q
  induction Q with
  | zero =>
    intro D
    exact ⟨0, fun N _ => ⟨∅, by simp, by intros; omega⟩⟩
  | succ Q ih =>
    intro D
    by_cases hq : 2 ≤ Q+1
    · obtain ⟨M, old⟩ := ih (2*D)
      obtain ⟨K, last⟩ := maximal_digit_in_one_base hq (2*D)
      refine ⟨max M K, fun N hN => ?_⟩
      obtain ⟨E, countE, goodE⟩ := old N ((le_max_left ..).trans hN)
      obtain ⟨F, countF, goodF⟩ := last N ((le_max_right ..).trans hN)
      refine ⟨E ∪ F, ?_, ?_⟩
      · have count := Nat.mul_le_mul_left D (card_union_le E F)
        rw [Nat.mul_add] at count
        rw [Nat.mul_assoc] at countE countF
        omega
      · intro n hn clear q hq' hle
        by_cases eq : q = Q+1
        · subst q
          exact goodF n hn (fun h => clear (mem_union_right _ h))
        · exact goodE n hn (fun h => clear (mem_union_left _ h)) q hq' (by omega)
    · exact ⟨0, fun N _ => ⟨∅, by simp, by intros; omega⟩⟩

/-- The interval (N/(j+1), N/j] has enough space for all multiples of (j+1)^2. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1) + N/(j+1)^2 ≤ N/j := by
  apply (Nat.le_div_iff_mul_le hj).mpr
  have h:=Nat.div_mul_le_self (N/(j+1)) (j+1)
  rw [Nat.div_div_eq_div_mul, ←pow_two] at h
  have h' := Nat.div_mul_le_self N (j+1)
  nlinarith only [h,h',Nat.zero_le (N/(j+1)^2)]

theorem square_telescope (N T l : ℕ) (hT : 0 < T) :
    (∑ j ∈ range l, N/(T+j+1)^2) + N/(T+l) ≤ N/T := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ]
    have step:=square_step N (T+l) (by omega)
    rw [show T+(l+1)=T+l+1 by omega]
    omega

/-- Every width-k window containing a square with base above T belongs to
an explicit exceptional set of size at most k floor(N/T). -/
theorem square_cover (N T k : ℕ) (hT : 0 < T) :
    ∃ E : Finset ℕ, E.card ≤ k*(N/T) ∧ ∀ n < N, k ≤ n →
      ∀ i < k, ∀ p : ℕ, T < p → p^2 ∣ n-i → n ∈ E := by
  let run:=fun i j : ℕ => (Icc 1 (N/(T+j+1)^2)).image (fun q => i+(T+j+1)^2*q)
  let line:=fun i : ℕ => (range N).biUnion (run i)
  refine ⟨(range k).biUnion line,?_,?_⟩
  · calc
      _ ≤ ∑ i ∈ range k, (line i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ range k, N/T := sum_le_sum (fun i _ => by
        calc
          (line i).card ≤ ∑ j ∈ range N, (run i j).card := card_biUnion_le
          _ ≤ ∑ j ∈ range N, N/(T+j+1)^2 := sum_le_sum (fun j _ => by
            simpa [run,Nat.card_Icc] using (card_image_le (s:=Icc 1 (N/(T+j+1)^2))
              (f:=fun q => i+(T+j+1)^2*q)))
          _ ≤ N/T := (Nat.le_add_right _ _).trans (square_telescope N T N hT))
      _ = k*(N/T) := by simp
  · intro n hn hkn i hi p hp hd
    obtain ⟨q,hq⟩:=hd
    have pi : 0 < n-i := by omega
    have hprod : 0 < p^2*q := hq ▸ pi
    have hqpos : 0 < q := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hprod
    have pp:=Nat.le_of_dvd pi (show p ∣ n-i from dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ⟨q,hq⟩)
    let j:=p-(T+1)
    have ej : T+j+1=p := by dsimp [j];omega
    have jn : j<N := by dsimp [j];omega
    refine mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_biUnion.mpr ⟨j,mem_range.mpr jn,?_⟩⟩
    apply mem_image.mpr
    refine ⟨q,mem_Icc.mpr ⟨hqpos,?_⟩,?_⟩
    · rw [ej]
      apply (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < p) 2)).mpr
      rw [Nat.mul_comm,←hq]
      omega
    · rw [ej,←hq]
      omega

-- A maximal digit in base p^L supplies L carries, even when it lies far
-- above the units place.

theorem maxblock_central {p n L j : ℕ} (hp : p.Prime)
    (maximal : n / (p^L)^j % p^L = p^L-1) : L ≤ n.centralBinom.factorization p := by
  let h := L*j
  let q := n/p^h
  have hm : q % p^L = p^L-1 := by simpa [q,h,pow_mul] using maximal
  have pos : 0<p^L := pow_pos hp.pos _
  have divides : p^L ∣ q+1 := by
    refine ⟨q/(p^L)+1, ?_⟩
    have eq := Nat.mod_add_div q (p^L)
    rw [hm] at eq
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have v : L ≤ q.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _)).mp (divides.trans (Nat.succ_dvd_centralBinom q))
  have eq := central_block (h := h) hp q (n%p^h) (Nat.mod_lt _ (pow_pos hp.pos _))
  have split : p^h*q+n%p^h = n := by rw [Nat.add_comm, Nat.mod_add_div]
  rw [split] at eq
  omega

theorem finite_square_deficits (w B D : ℕ) :
    ∃ M : ℕ, ∀ N ≥ M, D * ((range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ,
      p.Prime ∧ p≤B ∧ a.centralBinom.factorization p < 2*(a+i+1).factorization p).card ≤ N := by
  let T := 4*D*w + 1
  let L := 4*T
  have hT : 0<T := Nat.succ_pos _
  have hL : 0<L := Nat.mul_pos (by decide) hT
  obtain ⟨M, high⟩ := maximal_digits_in_finite_bases (B^L) (2*D)
  refine ⟨max M w, fun N hN => ?_⟩
  have wN : w≤N := (le_max_right ..).trans hN
  obtain ⟨A, hA, digits⟩ := high N ((le_max_left ..).trans hN)
  obtain ⟨S, hS, sq⟩ := square_cover (N+w) T w hT
  let E := (range N).filter fun a => a+w ∈ S
  have ES : E.card ≤ S.card := card_le_card_of_injOn (fun a => a+w)
    (fun a ha => (mem_filter.mp ha).2) (fun _ _ _ _ eq => Nat.add_right_cancel eq)
  have scale : 4*D*w ≤ T := by dsimp [T]; omega
  have scaledE : (4*D)*E.card ≤ 2*N := calc
    _ ≤ (4*D)*(w*((N+w)/T)) := Nat.mul_le_mul_left _ (ES.trans hS)
    _ = (4*D*w)*((N+w)/T) := (Nat.mul_assoc ..).symm
    _ ≤ T*((N+w)/T) := Nat.mul_le_mul_right _ scale
    _ ≤ N+w := Nat.mul_div_le ..
    _ ≤ _ := by omega
  have hE : 2*D*E.card ≤ N := by linarith only [scaledE]
  let F := (range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, p.Prime ∧ p≤B ∧
    a.centralBinom.factorization p < 2*(a+i+1).factorization p
  have sub : F ⊆ A ∪ E := by
    intro a ha
    obtain ⟨ha₀,i, hi, p, hp, pB, fail⟩ := mem_filter.mp ha
    by_cases aA : a∈A
    · exact mem_union_left _ aA
    apply mem_union_right
    by_contra aE
    have lt := mem_range.mp ha₀
    have iW := mem_range.mp hi
    have first : p^1 ≤ p^L := Nat.pow_le_pow_right hp.pos hL
    have qp : 2 ≤ p^L := hp.two_le.trans (by simpa using first)
    obtain ⟨j, hmax⟩ := digits a lt aA (p^L) qp (Nat.pow_le_pow_left pB L)
    have highVal := maxblock_central hp hmax
    have rowLim : (a+i+1).factorization p ≤ 2*T := by
      by_contra! exceeds
      have qlarge : T < p^T := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le T)
      have rowDiv : (p^T)^2 ∣ a+i+1 := by
        rw [←pow_mul, Nat.mul_comm T 2]
        exact (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr exceeds.le
      have entry := sq (a+w) (by omega) (by omega) (w-(i+1)) (by omega) (p^T) qlarge
      rw [show a+w-(w-(i+1))=a+i+1 by omega] at entry
      exact aE (mem_filter.mpr ⟨ha₀, entry rowDiv⟩)
    dsimp [L] at highVal
    omega
  have total := Nat.mul_le_mul_left D ((card_le_card sub).trans (card_union_le A E))
  rw [Nat.mul_add] at total
  change D*F.card ≤ N
  linarith only [total, hA, hE]

theorem mean_absolute_error (w D : ℕ) (hw : 19≤w) :
    let R (a : ℕ) : ℚ := ∏ i ∈ range w, (((((a+i+1)^2).gcd a.centralBinom : ℕ) : ℚ) / (((a+i+1)^2 : ℕ) : ℚ))
    let G (a : ℕ) := ∀ i ∈ range w, ∀ p : ℕ, w<p →
      (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p
    ∃ M : ℕ, ∀ N ≥ M, (D:ℚ)*∑ a ∈ range N, |R a - (if G a then 1 else 0)| ≤ N := by
  let R (a : ℕ) : ℚ := ∏ i ∈ range w, (((((a+i+1)^2).gcd a.centralBinom : ℕ) : ℚ) / (((a+i+1)^2 : ℕ) : ℚ))
  let G (a : ℕ) := ∀ i ∈ range w, ∀ p : ℕ, w<p →
    (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p
  obtain ⟨M, bad⟩ := vanishing_bad_mass w (2*D) hw
  obtain ⟨K, regular⟩ := finite_square_deficits w (2*w) (2*D)
  refine ⟨max M K, fun N hN => ?_⟩
  let E := (range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, p.Prime ∧ p≤2*w ∧
    a.centralBinom.factorization p < 2*(a+i+1).factorization p
  let J := (range N).filter G
  let F := (range N).filter fun a => ¬G a
  have nonneg (a) : 0 ≤ R a := prod_nonneg fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have unit (a) : R a ≤ 1 := weight_unit _ _ _ (fun i _ => pow_pos (Nat.succ_pos (a+i)) 2)
  have certain (a) (hJ : a ∈ J) (clear : a ∉ E) : R a = 1 := by
    obtain ⟨ha,good⟩ := mem_filter.mp hJ
    apply prod_eq_one
    intro i hi
    have wI := mem_range.mp hi
    have positive : 0 < (a+i+1)^2 := pow_pos (Nat.succ_pos _) 2
    have divides : (a+i+1)^2 ∣ a.centralBinom := by
      apply (Nat.factorization_prime_le_iff_dvd positive.ne' (Nat.centralBinom_ne_zero _)).mp
      intro p hp
      by_cases large : 2*w < p
      · exact (row_prime_transfer hp (by omega)).mpr (good i hi p (by omega))
      · rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
        change 2*(a+i+1).factorization p ≤ a.centralBinom.factorization p
        by_contra! fail
        exact clear (mem_filter.mpr ⟨ha,i,hi,p,hp,by omega,fail⟩)
    rw [Nat.gcd_eq_left divides, div_self (by exact_mod_cast positive.ne')]
  have goodLoss : (∑ a ∈ J, |R a-1|) ≤ (E.card : ℚ) := by
    have est := mass_bound J E (fun a => |R a-1|) N 0 (le_refl _) ((card_filter_le ..).trans (card_range N).le)
      (fun a _ => by rw [abs_of_nonpos (sub_nonpos.mpr (unit a))]; linarith only [nonneg a])
      (fun a hJ clear => by simp [certain a hJ clear])
    simpa using est
  have cf : F = (range N).filter fun a => ∃ i ∈ range w, ∃ p : ℕ, w < p ∧
      (a+i+1).centralBinom.factorization p < (a+i+1).factorization p := by
    ext a; simp [F,G,not_forall]
  have fb : ((2*D : ℕ):ℚ) * F.sum R ≤ N := by
    rw [cf]; exact bad N ((le_max_left ..).trans hN)
  have ec : ((2*D : ℕ):ℚ)*E.card ≤ N := by exact_mod_cast regular N ((le_max_right ..).trans hN)
  let H := fun a => |R a - (if G a then 1 else 0)|
  have dec : (range N).sum H = (∑ a ∈ J, |R a-1|) + F.sum R := by
    rw [← sum_filter_add_sum_filter_not (range N) G H]
    apply congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro a h; simp only [H, if_pos (mem_filter.mp h).2]
    · intro a h; simp only [H, if_neg (mem_filter.mp h).2, sub_zero, abs_of_nonneg (nonneg a)]
  change (D:ℚ) * (range N).sum H ≤ N
  rw [dec]
  push_cast at fb ec
  have hscaled := mul_le_mul_of_nonneg_left goodLoss (Nat.cast_nonneg (α := ℚ) D)
  linarith only [hscaled, fb, ec]

/-- The weight of a starting point approximates its run indicator in mean absolute error. -/
def H1 : Prop := ∀ w D : ℕ, 19≤w →
  let R (a : ℕ) : ℚ := ∏ i ∈ range w, (((((a+i+1)^2).gcd a.centralBinom : ℕ) : ℚ) /
    (((a+i+1)^2 : ℕ) : ℚ))
  let G (a : ℕ) := ∀ i ∈ range w, ∀ p : ℕ, w<p →
    (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p
  ∃ M : ℕ, ∀ N ≥ M, (D:ℚ)*∑ a ∈ range N, |R a - (if G a then 1 else 0)| ≤ N

/-- Positive upper mean of the product of normalized totient divisor sums at the common starting point. -/
def H2 : Prop := ∀ k : ℕ, 17≤k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
  ∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ N ≥ M, (N:ℚ) ≤ d*∑ a ∈ range N, ∏ i ∈ range (k+2),
    (((( ((a+i+1)^2).divisors.filter fun e => e ∣ a.centralBinom).sum Nat.totient : ℕ) : ℚ) /
       (((a+i+1)^2 : ℕ) : ℚ))

theorem established_error : H1 := mean_absolute_error

theorem sampled_error (N : ℕ) (U : Finset ℕ) (hU : U ⊆ range N)
    (R : ℕ → ℚ) (G : ℕ → Prop) [DecidablePred G] :
    |U.sum R - ((U.filter G).card : ℚ)| ≤
      ∑ a ∈ range N, |R a - (if G a then 1 else 0)| := by
  have indicators : (∑ a ∈ U, (if G a then (1:ℚ) else 0)) = ((U.filter G).card : ℚ) := by simp
  rw [←indicators, ←sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => abs_nonneg _))

theorem interchangeable (A B : ℕ → ℚ) (close : ∀ D : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    (D:ℚ)*|A N-B N| ≤ N) :
    (∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ N ≥ M, (N:ℚ) ≤ d*A N) ↔
    (∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ N ≥ M, (N:ℚ) ≤ d*B N) := by
  have one (F G : ℕ → ℚ) (h : ∀ D : ℕ, ∃ M : ℕ, ∀ N ≥ M, (D:ℚ)*|F N-G N| ≤ N)
      (H : ∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ N ≥ M, (N:ℚ) ≤ d*F N) :
      ∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ N ≥ M, (N:ℚ) ≤ d*G N := by
    obtain ⟨d, hd, hF⟩ := H
    obtain ⟨K, regular⟩ := h (2*d)
    refine ⟨2*d, by omega, fun M => ?_⟩
    obtain ⟨N, hn, good⟩ := hF (max K M)
    refine ⟨N, (le_max_right ..).trans hn, ?_⟩
    have err := regular N ((le_max_left ..).trans hn)
    have lo := mul_le_mul_of_nonneg_left (le_abs_self (F N-G N)) (Nat.cast_nonneg (α:=ℚ) (2*d))
    push_cast at lo err ⊢
    linarith only [err,lo,good]
  exact ⟨one A B close, one B A (by simpa only [abs_sub_comm (B _) (A _)] using close)⟩

theorem window_means (w : ℕ) (hw : 19 ≤ w) (h : H1) :
    let T (a : ℕ) : ℚ := ∏ i ∈ range w,
      ((((((a+i+1)^2).divisors.filter fun e => e ∣ a.centralBinom).sum Nat.totient : ℕ) : ℚ) /
        (((a+i+1)^2 : ℕ) : ℚ))
    let G (a : ℕ) := ∀ i ∈ range w, ∀ p : ℕ, w < p →
      (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p
    (∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ N ≥ M, (N:ℚ) ≤ d*(range N).sum T) ↔
    (∃ d : ℕ, 0<d ∧ ∀ M : ℕ, ∃ N ≥ M, N ≤ d*((range N).filter G).card) := by
  dsimp only
  let T (a : ℕ) : ℚ := ∏ i ∈ range w,
    ((((((a+i+1)^2).divisors.filter fun e => e ∣ a.centralBinom).sum Nat.totient : ℕ) : ℚ) /
      (((a+i+1)^2 : ℕ) : ℚ))
  let R (a : ℕ) : ℚ := ∏ i ∈ range w, (((((a+i+1)^2).gcd a.centralBinom : ℕ) : ℚ) /
    (((a+i+1)^2 : ℕ) : ℚ))
  let G (a : ℕ) := ∀ i ∈ range w, ∀ p : ℕ, w < p →
    (a+i+1).factorization p ≤ (a+i+1).centralBinom.factorization p
  have equal : T=R := funext fun a => (weight_totient (range w) (fun i => (a+i+1)^2)
    a.centralBinom (fun i _ => pow_ne_zero _ (Nat.succ_ne_zero _))).symm
  have closeness (D : ℕ) : ∃ M : ℕ, ∀ N ≥ M, (D:ℚ)*|(range N).sum T - (((range N).filter G).card : ℚ)| ≤ N := by
    obtain ⟨M, error⟩ := h w D hw
    refine ⟨M, fun N hN => ?_⟩
    rw [equal]
    exact (mul_le_mul_of_nonneg_left (sampled_error N (range N) (fun _ v => v) R G)
      (Nat.cast_nonneg (α:=ℚ) D)).trans (error N hN)
  have swap := interchangeable (fun N => (range N).sum T) (fun N => (((range N).filter G).card : ℚ)) closeness
  exact swap.trans (by
    constructor
    · rintro ⟨d, hd, all⟩
      refine ⟨d, hd, fun M => ?_⟩
      obtain ⟨N, hN, hn⟩ := all M
      exact ⟨N, hN, by exact_mod_cast hn⟩
    · rintro ⟨d, hd, all⟩
      refine ⟨d, hd, fun M => ?_⟩
      obtain ⟨N, hN, hn⟩ := all M
      exact ⟨N, hN, by exact_mod_cast hn⟩)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H1 := by
  intro h weighted k hk seed
  obtain ⟨d, hd, dates⟩ := (window_means (k+2) (by omega) h).mp (weighted k hk seed)
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hN, count⟩ := dates M
  refine ⟨N, hN, le_trans count (le_of_eq ?_)⟩
  congr 2
  ext a
  simp only [mem_filter]

theorem correlation_iff : H2 ↔ OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1.H1 := by
  refine ⟨main established_error, fun runs k hk seed => ?_⟩
  apply (window_means (k+2) (by omega) established_error).mpr
  obtain ⟨d, hd, dates⟩ := runs k hk seed
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨N, hN, count⟩ := dates M
  refine ⟨N, hN, le_trans count (le_of_eq ?_)⟩
  congr 2
  ext a
  simp only [mem_filter]

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H1_R2_H3_R1_H1_R3
