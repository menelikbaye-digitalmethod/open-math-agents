import OMAReductions.R_oeis_a395522_R1
import Mathlib

/-! The Fulton-Morris iteration theorem: iterating the Pisano period from any k > 1 reaches 24 * 5^a.

The period modulo n is the multiplicative order of w in Z/n[w], w^2 = w + 1. Then: periods of divisors divide,
the period of an lcm divides the lcm of the periods, the period modulo p^e divides p^(e-1) times the period
modulo p (lifting the exponent in Z[w]), and for a prime p > 5 Frobenius gives a divisor of p-1 or 2(p+1).
Strong induction then shows that some iterate divides 24 * 5^a, and a finite table finishes.
The lemmas on the 5-adic valuation of Fibonacci numbers also appear in my proof of step R1.H3. -/

namespace FibPisano

open QuadraticAlgebra

def F (n : ℕ) : ℤ := (Nat.fib n : ℤ)

lemma F0 : F 0 = 0 := by simp [F]
lemma F1 : F 1 = 1 := by simp [F]

lemma rec2 (n : ℕ) : F (n + 2) = F n + F (n + 1) := by
  unfold F
  exact_mod_cast Nat.fib_add_two (n := n)

lemma add_formula (m n : ℕ) : F (m + n) = F m * (F (n + 1) - F n) + F (m + 1) * F n := by
  have key : ∀ n, F (m + n) = F m * (F (n + 1) - F n) + F (m + 1) * F n ∧
      F (m + (n + 1)) = F m * (F (n + 2) - F (n + 1)) + F (m + 1) * F (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h2 : F 2 = 1 := by rw [rec2 0, F0, F1]; ring
      constructor
      · simp [F0, F1]
      · simp [F1, h2]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e : m + (n + 1 + 1) = (m + n) + 2 := by omega
      have e' : m + n + 1 = m + (n + 1) := by omega
      rw [e, rec2 (m + n), e', ih.1, ih.2, show n + 1 + 2 = (n + 1) + 2 from rfl, rec2 (n + 1),
        show n + 1 + 1 = n + 2 from rfl, rec2 n]
      ring
  exact (key n).1

lemma add_succ (m n : ℕ) : F (m + n + 1) = F m * F n + F (m + 1) * F (n + 1) := by
  have h := add_formula m (n + 1)
  rw [show m + (n + 1) = m + n + 1 by omega, show n + 1 + 1 = n + 2 from rfl, rec2 n] at h
  rw [h]
  ring

lemma cassini (n : ℕ) : F (n + 1) ^ 2 - F (n + 1) * F n - F n ^ 2 = (-1) ^ n := by
  induction n with
  | zero => simp [F0, F1]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, rec2 n, pow_succ]
    linear_combination (-1 : ℤ) * ih

lemma five_mul (n : ℕ) : F (5 * n) =
    F n * (5 * (5 * F n ^ 4 + 5 * (F (n + 1) ^ 2 - F (n + 1) * F n - F n ^ 2) * F n ^ 2
      + (F (n + 1) ^ 2 - F (n + 1) * F n - F n ^ 2) ^ 2)) := by
  have h2 := add_formula n n
  have h2' := add_succ n n
  have h3 := add_formula (n + n) n
  have h3' := add_succ (n + n) n
  have h5 := add_formula (n + n + n) (n + n)
  rw [show 5 * n = n + n + n + (n + n) by omega, h5, h3, h3', h2', h2]
  ring

lemma dvd5 (n : ℕ) : (5 : ℤ) ∣ F n ↔ 5 ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 5
    · interval_cases n <;> norm_num [F, Nat.fib_add_two]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
      have h := add_formula m 5
      have v5 : F 5 = 5 := by norm_num [F, Nat.fib_add_two]
      have v6 : F (5 + 1) = 8 := by norm_num [F, Nat.fib_add_two]
      rw [v5, v6] at h
      have h1 : (5 : ℤ) ∣ F (m + 5) ↔ (5 : ℤ) ∣ F m := by
        rw [h]
        omega
      rw [h1, ih m (by omega)]
      omega

lemma val5 (a n : ℕ) : (5 : ℤ) ^ a ∣ F n ↔ 5 ^ a ∣ n := by
  induction a generalizing n with
  | zero => simp
  | succ a ih =>
    have key : ∀ m, (5 : ℤ) ^ (a + 1) ∣ F (5 * m) ↔ (5 : ℤ) ^ a ∣ F m := by
      intro m
      have he : (F (m + 1) ^ 2 - F (m + 1) * F m - F m ^ 2) ^ 2 = 1 := by
        rw [cassini, ← pow_mul, mul_comm, pow_mul]
        simp
      rw [five_mul, he]
      set u := 5 * F m ^ 4 + 5 * (F (m + 1) ^ 2 - F (m + 1) * F m - F m ^ 2) * F m ^ 2 + 1 with hu
      have cop : IsCoprime ((5 : ℤ) ^ a) u := by
        apply IsCoprime.pow_left
        refine ⟨-(F m ^ 4 + (F (m + 1) ^ 2 - F (m + 1) * F m - F m ^ 2) * F m ^ 2), 1, ?_⟩
        rw [hu]
        ring
      rw [show F m * (5 * u) = F m * u * 5 by ring, pow_succ,
        Int.mul_dvd_mul_iff_right (by norm_num : (5 : ℤ) ≠ 0)]
      exact ⟨fun h => cop.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h u⟩
    constructor
    · intro h
      have h5 : (5 : ℤ) ∣ F n := dvd_trans (dvd_pow_self 5 (by omega)) h
      obtain ⟨m, rfl⟩ := (dvd5 n).1 h5
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left 5 ((ih m).1 ((key m).1 h))
    · intro h
      have h5 : 5 ∣ n := dvd_trans (dvd_pow_self 5 (by omega)) h
      obtain ⟨m, rfl⟩ := h5
      rw [pow_succ'] at h
      exact (key m).2 ((ih m).2 (Nat.dvd_of_mul_dvd_mul_left (by omega) h))


abbrev Q (n : ℕ) := QuadraticAlgebra (ZMod n) 1 1

def w {R : Type} [CommRing R] : QuadraticAlgebra R 1 1 := ⟨0, 1⟩

lemma w_pow {R : Type} [CommRing R] (x : ℕ) :
    (w : QuadraticAlgebra R 1 1) ^ x = ⟨(Nat.fib (x + 1) : R) - (Nat.fib x : R), (Nat.fib x : R)⟩ := by
  induction x with
  | zero => ext <;> simp [Nat.fib_one]
  | succ x ih =>
    rw [pow_succ, ih]
    have h : (Nat.fib (x + 1 + 1) : R) = Nat.fib x + Nat.fib (x + 1) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : R)) (Nat.fib_add_two (n := x))
    ext
    · simp [w, h]
    · simp [w]

noncomputable def per (n : ℕ) : ℕ := orderOf (w : Q n)

def P (n t : ℕ) : Prop := (Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t + 1) : ZMod n) = 1

instance (n t : ℕ) : Decidable (P n t) := inferInstanceAs (Decidable (_ ∧ _))

lemma pow_one_iff (n t : ℕ) : (w : Q n) ^ t = 1 ↔ P n t := by
  rw [w_pow]
  unfold P
  constructor
  · intro h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp only [re_one, im_one] at h1 h2
    exact ⟨h2, by rwa [h2, sub_zero] at h1⟩
  · rintro ⟨h1, h2⟩
    ext <;> simp [h1, h2]

lemma per_dvd_iff (n t : ℕ) : per n ∣ t ↔ P n t := by
  rw [per, orderOf_dvd_iff_pow_eq_one, pow_one_iff]

lemma P_per (n : ℕ) : P n (per n) := (per_dvd_iff n _).1 dvd_rfl

lemma w_mul_inv {R : Type} [CommRing R] : (w : QuadraticAlgebra R 1 1) * (w - 1) = 1 := by
  ext <;> simp [w]

lemma per_pos (n : ℕ) (hn : 0 < n) : 0 < per n := by
  have : NeZero n := ⟨by omega⟩
  have : Finite (Q n) := Finite.of_equiv _ (equivProd (1 : ZMod n) 1).symm
  let u : (Q n)ˣ := ⟨w, w - 1, w_mul_inv, by rw [mul_comm]; exact w_mul_inv⟩
  have h : orderOf (u : Q n) = orderOf u := orderOf_units
  change 0 < orderOf (u : Q n)
  rw [h]
  exact orderOf_pos u

lemma P_iff_nat (n t : ℕ) : P n t ↔ n ∣ Nat.fib t ∧ n ∣ Nat.fib (t + 1) - 1 := by
  have pos : 1 ≤ Nat.fib (t + 1) := Nat.fib_pos.2 (by omega)
  unfold P
  rw [ZMod.natCast_eq_zero_iff, ← Nat.modEq_iff_dvd' pos, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  exact and_congr_right' eq_comm

lemma per_mono {n m : ℕ} (h : n ∣ m) : per n ∣ per m := by
  rw [per_dvd_iff, P_iff_nat]
  have q := (P_iff_nat m _).1 (P_per m)
  exact ⟨h.trans q.1, h.trans q.2⟩

lemma per_lcm (a b : ℕ) : per (Nat.lcm a b) ∣ Nat.lcm (per a) (per b) := by
  rw [per_dvd_iff, P_iff_nat]
  have qa := (P_iff_nat a _).1 ((per_dvd_iff a _).1 (Nat.dvd_lcm_left (per a) (per b)))
  have qb := (P_iff_nat b _).1 ((per_dvd_iff b _).1 (Nat.dvd_lcm_right (per a) (per b)))
  exact ⟨Nat.lcm_dvd qa.1 qb.1, Nat.lcm_dvd qa.2 qb.2⟩

lemma per_coprime {a b : ℕ} (h : Nat.Coprime a b) : per (a * b) = Nat.lcm (per a) (per b) := by
  apply Nat.dvd_antisymm
  · have q := per_lcm a b
    rwa [h.lcm_eq_mul] at q
  · exact Nat.lcm_dvd (per_mono (dvd_mul_right a b)) (per_mono (dvd_mul_left b a))

lemma per_lift (p e : ℕ) (he : 1 ≤ e) : per (p ^ e) ∣ per p * p ^ (e - 1) := by
  set t := per p with ht
  have base : ((p : ℕ) : QuadraticAlgebra ℤ 1 1) ∣ (w : QuadraticAlgebra ℤ 1 1) ^ t - 1 := by
    obtain ⟨h1, h2⟩ := P_per p
    rw [← ht] at h1 h2
    have d1 : (p : ℤ) ∣ (Nat.fib t : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h1
    have d2 : (p : ℤ) ∣ (Nat.fib (t + 1) : ℤ) - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [h2, sub_self]
    obtain ⟨x, hx⟩ := d1
    obtain ⟨y, hy⟩ := d2
    refine ⟨⟨y - x, x⟩, ?_⟩
    rw [w_pow]
    ext
    · simp
      linear_combination hy - hx
    · simp [hx]
  have lift := dvd_sub_pow_of_dvd_sub base (e - 1)
  rw [one_pow, ← pow_mul, show e - 1 + 1 = e by omega] at lift
  obtain ⟨q, hq⟩ := lift
  rw [per_dvd_iff]
  set T := t * p ^ (e - 1) with hT
  rw [w_pow, ← Nat.cast_pow] at hq
  have hM : ((p ^ e : ℕ) : ZMod (p ^ e)) = 0 := ZMod.natCast_self _
  generalize p ^ e = M at hq hM ⊢
  have h1 := congrArg QuadraticAlgebra.re hq
  have h2 := congrArg QuadraticAlgebra.im hq
  simp at h1 h2
  have f0 : (Nat.fib T : ZMod M) = 0 := by
    have c := congrArg (fun v : ℤ => (v : ZMod M)) h2
    push_cast at c
    rw [c, hM, zero_mul]
  refine ⟨f0, ?_⟩
  have c := congrArg (fun v : ℤ => (v : ZMod M)) h1
  push_cast at c
  rw [f0, sub_zero, hM, zero_mul] at c
  exact sub_eq_zero.1 c

lemma per_prime (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : per p ∣ p - 1 ∨ per p ∣ 2 * (p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Q p) p := charP_of_injective_algebraMap (R := ZMod p) (A := Q p)
    (algebraMap (ZMod p) (Q p)).injective p
  have odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have nz : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k k0 kp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd k0 h) (by omega)
  have two : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
  have five : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by omega) (by omega)
  set s : Q p := 2 * w - 1 with hs
  have ssq : s ^ 2 = 5 := by
    have ww : (w : Q p) ^ 2 = w + 1 := by
      rw [pow_two]
      ext <;> simp [w]
    rw [hs]
    linear_combination (4 : Q p) * ww
  set e : ZMod p := (5 : ZMod p) ^ ((p - 1) / 2) with he
  have e2 : e ^ 2 = 1 := by
    rw [he, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one five
  have sp : s ^ p = algebraMap (ZMod p) (Q p) e * s := by
    have k : s ^ p = s ^ (2 * ((p - 1) / 2) + 1) := congrArg (fun m => s ^ m) (by omega)
    rw [k, pow_succ, pow_mul, ssq, he, map_pow, map_ofNat]
  have frob : s ^ p = 2 * w ^ p - 1 := by
    rw [hs, sub_pow_char, one_pow, mul_pow]
    have t : (2 : Q p) ^ p = 2 := by
      have c := congrArg (algebraMap (ZMod p) (Q p)) (ZMod.pow_card (2 : ZMod p))
      rwa [map_pow, map_ofNat] at c
    rw [t]
  have cancel : ∀ a b : Q p, 2 * a = 2 * b → a = b := by
    intro a b h
    have i : algebraMap (ZMod p) (Q p) 2⁻¹ * 2 = 1 := by
      have c := congrArg (algebraMap (ZMod p) (Q p)) (inv_mul_cancel₀ two)
      rwa [map_mul, map_ofNat, map_one] at c
    have c := congrArg (fun t => algebraMap (ZMod p) (Q p) 2⁻¹ * t) h
    simpa only [← mul_assoc, i, one_mul] using c
  rcases sq_eq_one_iff.1 e2 with h | h
  · left
    rw [h, map_one, one_mul, frob, hs] at sp
    have wp : (w : Q p) ^ p = w := cancel _ _ (by linear_combination sp)
    apply orderOf_dvd_of_pow_eq_one
    have c : (w : Q p) ^ (p - 1) * w = w := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, wp]
    have d := congrArg (fun t => t * ((w : Q p) - 1)) c
    simpa only [mul_assoc, w_mul_inv, mul_one] using d
  · right
    rw [h, map_neg, map_one, neg_one_mul, frob, hs] at sp
    have wp : (w : Q p) ^ p = 1 - w := cancel _ _ (by linear_combination sp)
    apply orderOf_dvd_of_pow_eq_one
    have m : (w : Q p) ^ (p + 1) = -1 := by
      rw [pow_succ, wp]
      linear_combination (-1 : Q p) * (w_mul_inv (R := ZMod p))
    rw [mul_comm, pow_mul, m, neg_one_sq]

lemma per_eq (n v : ℕ) (v0 : 0 < v) (h1 : P n v) (h2 : ∀ m < v, 0 < m → ¬ P n m) : per n = v := by
  unfold per
  rw [orderOf_eq_iff v0]
  exact ⟨(pow_one_iff n v).2 h1, fun m hm m0 h => h2 m hm m0 ((pow_one_iff n m).1 h)⟩

lemma t1 : per 1 = 1 := per_eq 1 1 (by omega) (by decide) (by decide)
lemma t2 : per 2 = 3 := per_eq 2 3 (by omega) (by decide) (by decide)
lemma t3 : per 3 = 8 := per_eq 3 8 (by omega) (by decide) (by decide)
lemma t4 : per 4 = 6 := per_eq 4 6 (by omega) (by decide) (by decide)
lemma t5 : per 5 = 20 := per_eq 5 20 (by omega) (by decide) (by decide)
lemma t8 : per 8 = 12 := per_eq 8 12 (by omega) (by decide) (by decide)
lemma t6 : per 6 = 24 := by
  rw [show 6 = 2 * 3 from rfl, per_coprime (by norm_num), t2, t3]
  rfl
lemma t12 : per 12 = 24 := by
  rw [show 12 = 4 * 3 from rfl, per_coprime (by norm_num), t4, t3]
  rfl
lemma t24 : per 24 = 24 := by
  rw [show 24 = 8 * 3 from rfl, per_coprime (by norm_num), t8, t3]
  rfl

lemma per_five (c : ℕ) (hc : 1 ≤ c) : per (5 ^ c) = 4 * 5 ^ c := by
  have cop : Nat.Coprime 4 (5 ^ c) := Nat.Coprime.pow_right c (by norm_num)
  apply Nat.dvd_antisymm
  · have h := per_lift 5 c hc
    rw [t5] at h
    have e : 20 * 5 ^ (c - 1) = 4 * 5 ^ c := by
      conv_rhs => rw [show c = (c - 1) + 1 by omega, pow_succ]
      ring
    rwa [e] at h
  · apply cop.mul_dvd_of_dvd_of_dvd
    · have h : per 5 ∣ per (5 ^ c) := per_mono (dvd_pow_self 5 (by omega))
      rw [t5] at h
      exact dvd_trans (by norm_num) h
    · have h := ((P_iff_nat _ _).1 (P_per (5 ^ c))).1
      apply (val5 c _).1
      unfold F
      exact_mod_cast h

lemma cop5 {y : ℕ} (hy : y ∣ 24) (c : ℕ) : Nat.Coprime y (5 ^ c) :=
  Nat.Coprime.pow_right c (Nat.Coprime.coprime_dvd_left hy (by norm_num))

lemma fixed (a : ℕ) : per (24 * 5 ^ a) = 24 * 5 ^ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using t24
  rw [per_coprime (cop5 dvd_rfl a), t24, per_five a ha]
  have c : Nat.Coprime 6 (5 ^ a) := Nat.Coprime.pow_right a (by norm_num)
  have l : Nat.lcm 24 (4 * 5 ^ a) = 4 * Nat.lcm 6 (5 ^ a) := Nat.lcm_mul_left 4 6 (5 ^ a)
  rw [l, c.lcm_eq_mul]
  ring

def Good (n : ℕ) : Prop := ∃ s a, per^[s] n ∣ 24 * 5 ^ a

lemma iter_mono (s : ℕ) {d n : ℕ} (h : d ∣ n) : per^[s] d ∣ per^[s] n := by
  induction s generalizing d n with
  | zero => exact h
  | succ s ih => exact ih (per_mono h)

lemma stays {n a s : ℕ} (h : per^[s] n ∣ 24 * 5 ^ a) (k : ℕ) : per^[s + k] n ∣ 24 * 5 ^ a := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    have q := per_mono ih
    rwa [fixed] at q

lemma good_dvd {d n : ℕ} (h : d ∣ n) (g : Good n) : Good d := by
  obtain ⟨s, a, q⟩ := g
  exact ⟨s, a, (iter_mono s h).trans q⟩

lemma good_back {n : ℕ} (g : Good (per n)) : Good n := by
  obtain ⟨s, a, q⟩ := g
  exact ⟨s + 1, a, q⟩

lemma good_fwd {n : ℕ} (g : Good n) : Good (per n) := by
  obtain ⟨s, a, q⟩ := g
  refine ⟨s, a, ?_⟩
  rw [← Function.iterate_succ_apply]
  exact stays q 1

lemma iter_lcm (s a b : ℕ) : per^[s] (Nat.lcm a b) ∣ Nat.lcm (per^[s] a) (per^[s] b) := by
  induction s generalizing a b with
  | zero => exact dvd_rfl
  | succ s ih =>
    simp only [Function.iterate_succ_apply]
    exact (iter_mono s (per_lcm a b)).trans (ih _ _)

lemma good_mul {a b : ℕ} (c : Nat.Coprime a b) (ga : Good a) (gb : Good b) : Good (a * b) := by
  obtain ⟨s, x, p⟩ := ga
  obtain ⟨t, y, q⟩ := gb
  have p' := stays p t
  have q' := stays q s
  rw [Nat.add_comm t s] at q'
  refine ⟨s + t, max x y, ?_⟩
  rw [← c.lcm_eq_mul]
  exact (iter_lcm _ a b).trans (Nat.lcm_dvd
    (p'.trans (Nat.mul_dvd_mul_left 24 (pow_dvd_pow 5 (le_max_left x y))))
    (q'.trans (Nat.mul_dvd_mul_left 24 (pow_dvd_pow 5 (le_max_right x y)))))

lemma good24 {n : ℕ} (h : n ∣ 24) : Good n := ⟨0, 0, by simpa using h⟩

lemma good_two (j : ℕ) : Good (2 ^ j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases small : j ≤ 3
    · exact good24 (dvd_trans (pow_dvd_pow 2 small) (by norm_num))
    apply good_back
    have h := per_lift 2 j (by omega)
    rw [t2] at h
    exact good_dvd h (good_mul (Nat.Coprime.pow_right _ (by norm_num : Nat.Coprime 3 2))
      (good24 (by norm_num)) (ih _ (by omega)))

lemma good_all (n : ℕ) (hn : 0 < n) : Good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · exact good24 (by rw [one]; exact one_dvd _)
    set p := n.minFac with hp
    have pp : p.Prime := Nat.minFac_prime one
    set e := n.factorization p with he
    have e1 : 1 ≤ e := pp.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd n)
    have split : p ^ e * (n / p ^ e) = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have copr : Nat.Coprime (p ^ e) (n / p ^ e) :=
      Nat.Coprime.pow_left e (Nat.coprime_ordCompl pp (by omega))
    have qpos : 0 < n / p ^ e := Nat.ordCompl_pos p (by omega)
    have pge : 2 ≤ p := pp.two_le
    have big : 1 < p ^ e := Nat.one_lt_pow (by omega) (by omega)
    by_cases q1 : n / p ^ e = 1
    swap
    · have l1 : p ^ e < n := by
        conv_rhs => rw [← split]
        exact lt_mul_of_one_lt_right (by omega) (by omega)
      have l2 : n / p ^ e < n := by
        conv_rhs => rw [← split]
        exact lt_mul_of_one_lt_left qpos big
      have g := good_mul copr (ih _ l1 (by omega)) (ih _ l2 qpos)
      rwa [split] at g
    rw [q1, mul_one] at split
    rw [← split]
    by_cases p5 : p = 5
    · exact ⟨0, e, by rw [p5]; exact dvd_mul_left _ _⟩
    have copp : Nat.Coprime (per p) p := by
      by_cases p2 : p = 2
      · rw [p2, t2]
        norm_num
      by_cases p3 : p = 3
      · rw [p3, t3]
        norm_num
      have p4 : p ≠ 4 := fun h => by
        rw [h] at pp
        exact absurd pp (by norm_num)
      have p6 : 5 < p := by omega
      rw [Nat.coprime_comm, pp.coprime_iff_not_dvd]
      intro d
      rcases per_prime p pp p6 with h | h
      · have c := Nat.le_of_dvd (by omega) (d.trans h)
        omega
      · have c := d.trans h
        rcases (Nat.Prime.dvd_mul pp).1 c with c | c
        · have := Nat.le_of_dvd (by omega) c
          omega
        · have c' : p ∣ 1 := (Nat.dvd_add_right dvd_rfl).1 c
          exact pp.not_dvd_one c'
    by_cases e2 : 2 ≤ e
    · have lt : p < n := by
        rw [← split]
        calc p = p ^ 1 := (pow_one p).symm
          _ < p ^ e := Nat.pow_lt_pow_right (by omega) (by omega)
      have lt' : p ^ (e - 1) < n := by
        rw [← split]
        exact Nat.pow_lt_pow_right (by omega) (by omega)
      apply good_back
      exact good_dvd (per_lift p e e1) (good_mul (Nat.Coprime.pow_right _ copp)
        (good_fwd (ih p lt (by omega))) (ih _ lt' (Nat.pow_pos (by omega))))
    have e' : e = 1 := by omega
    have np : p = n := by rw [← split, e', pow_one]
    rw [e', pow_one]
    by_cases p2 : p = 2
    · exact good24 (by rw [p2]; norm_num)
    by_cases p3 : p = 3
    · exact good24 (by rw [p3]; norm_num)
    have p4 : p ≠ 4 := fun h => by
      rw [h] at pp
      exact absurd pp (by norm_num)
    have p6 : 5 < p := by omega
    apply good_back
    rcases per_prime p pp p6 with h | h
    · exact good_dvd h (ih _ (by omega) (by omega))
    · refine good_dvd h ?_
      set M := 2 * (p + 1) with hM
      have Mpos : M ≠ 0 := by omega
      have sp := Nat.ordProj_mul_ordCompl_eq_self M 2
      have cp : Nat.Coprime 2 (M / 2 ^ M.factorization 2) := Nat.coprime_ordCompl Nat.prime_two Mpos
      set j := M.factorization 2 with hj
      set m := M / 2 ^ j with hm
      have mpos : 0 < m := Nat.ordCompl_pos 2 Mpos
      have modd : m % 2 = 1 := by
        have c := (Nat.prime_two.coprime_iff_not_dvd).1 cp
        omega
      have mdvd : m ∣ p + 1 := by
        have c : m ∣ M := Nat.ordCompl_dvd M 2
        rw [hM] at c
        exact (Nat.Coprime.symm cp).dvd_of_dvd_mul_left c
      have mlt : m < n := by
        obtain ⟨k, hk⟩ := mdvd
        have odd : p % 2 = 1 := Nat.odd_iff.1 (pp.odd_of_ne_two p2)
        have k2 : 2 ≤ k := by
          rcases Nat.lt_or_ge k 2 with c | c
          · interval_cases k <;> omega
          · exact c
        have : m * 2 ≤ m * k := Nat.mul_le_mul_left m k2
        omega
      have g := good_mul (Nat.Coprime.pow_left j cp) (good_two j) (ih m mlt mpos)
      rwa [sp] at g

lemma per_gt_one {n : ℕ} (hn : 1 < n) : 1 < per n := by
  have pos := per_pos n (by omega)
  rcases Nat.lt_or_ge 1 (per n) with h | h
  · exact h
  have one : per n = 1 := by omega
  have q := ((P_iff_nat _ _).1 (P_per n)).1
  rw [one, Nat.fib_one] at q
  have := Nat.le_of_dvd one_pos q
  omega

lemma iter_gt_one (s : ℕ) {n : ℕ} (hn : 1 < n) : 1 < per^[s] n := by
  induction s with
  | zero => exact hn
  | succ s ih =>
    rw [Function.iterate_succ_apply']
    exact per_gt_one ih

lemma step_five {y v f c : ℕ} (hy : y ∣ 24) (hc : 1 ≤ c) (hv : per y = v) (hf : Nat.lcm v 4 = f)
    (hv5 : v ∣ 24) : per (y * 5 ^ c) = f * 5 ^ c := by
  rw [per_coprime (cop5 hy c), hv, per_five c hc, ← hf]
  have c1 : Nat.Coprime v (5 ^ c) := cop5 hv5 c
  have c2 : Nat.Coprime 4 (5 ^ c) := cop5 (by norm_num) c
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd ((Nat.dvd_lcm_left v 4).trans (dvd_mul_right _ _))
      (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right v 4) _)
  · have hv' : v ∣ Nat.lcm v (4 * 5 ^ c) := Nat.dvd_lcm_left _ _
    have h4 : 4 * 5 ^ c ∣ Nat.lcm v (4 * 5 ^ c) := Nat.dvd_lcm_right _ _
    have l : Nat.lcm v 4 ∣ Nat.lcm v (4 * 5 ^ c) := Nat.lcm_dvd hv' ((dvd_mul_right 4 _).trans h4)
    have cl : Nat.Coprime (Nat.lcm v 4) (5 ^ c) :=
      Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul v 4) (Nat.Coprime.mul_left c1 c2)
    exact cl.mul_dvd_of_dvd_of_dvd l ((dvd_mul_left _ 4).trans h4)

lemma finish (y c : ℕ) (hy : y ∣ 24) (h : 1 < y * 5 ^ c) : per^[6] (y * 5 ^ c) = 24 * 5 ^ c := by
  have yle : y ≤ 24 := Nat.le_of_dvd (by omega) hy
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [pow_zero, mul_one] at h ⊢
    rw [mul_one]
    interval_cases y <;> first
      | omega
      | simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, t2, t3, t4, t6, t8, t12, t24]
  have a1 : per (1 * 5 ^ c) = 4 * 5 ^ c := step_five (by norm_num) hc t1 rfl (by norm_num)
  have a2 : per (2 * 5 ^ c) = 12 * 5 ^ c := step_five (by norm_num) hc t2 rfl (by norm_num)
  have a3 : per (3 * 5 ^ c) = 8 * 5 ^ c := step_five (by norm_num) hc t3 rfl (by norm_num)
  have a4 : per (4 * 5 ^ c) = 12 * 5 ^ c := step_five (by norm_num) hc t4 rfl (by norm_num)
  have a6 : per (6 * 5 ^ c) = 24 * 5 ^ c := step_five (by norm_num) hc t6 rfl (by norm_num)
  have a8 : per (8 * 5 ^ c) = 12 * 5 ^ c := step_five (by norm_num) hc t8 rfl (by norm_num)
  have a12 : per (12 * 5 ^ c) = 24 * 5 ^ c := step_five (by norm_num) hc t12 rfl (by norm_num)
  have a24 : per (24 * 5 ^ c) = 24 * 5 ^ c := fixed c
  interval_cases y <;> first
    | omega
    | simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, a1, a2, a3, a4, a6, a8, a12, a24]

lemma least (n m : ℕ) (hm : 0 < m) :
    0 < per m ∧ (∀ x y : ℕ, x % per m = y % per m → Nat.fib x % m = Nat.fib y % m) ∧
      ∀ t : ℕ, 0 < t → (∀ x y : ℕ, x % t = y % t → Nat.fib x % m = Nat.fib y % m) → per m ≤ t := by
  have pos := per_pos m hm
  refine ⟨pos, ?_, ?_⟩
  · intro x y h
    have e : (w : Q m) ^ x = w ^ y := by
      unfold per at h
      rw [← pow_mod_orderOf, h, pow_mod_orderOf]
    rw [w_pow, w_pow] at e
    have c := congrArg QuadraticAlgebra.im e
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 c
  · intro t t0 h
    apply Nat.le_of_dvd t0
    rw [per_dvd_iff]
    have h0 := h t 0 (by simp)
    have h1 := h (t + 1) 1 (by rw [Nat.add_comm, Nat.add_mod_right])
    have c0 := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h0
    have c1 := (ZMod.natCast_eq_natCast_iff' _ _ _).2 h1
    rw [Nat.fib_zero, Nat.cast_zero] at c0
    rw [Nat.fib_one, Nat.cast_one] at c1
    exact ⟨c0, c1⟩

end FibPisano

open FibPisano in
theorem OMA.solution : OMA.R_oeis_a395522_R1.H1 := by
  intro k hk
  obtain ⟨s, a, hs⟩ := good_all k (by omega)
  have dpos := iter_gt_one s hk
  obtain ⟨y, z, hy, hz, hyz⟩ := Nat.dvd_mul.1 hs
  obtain ⟨c, _, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 5)).1 hz
  have last : per^[s + 6] k = 24 * 5 ^ c := by
    have e : per^[s + 6] k = per^[6] (per^[s] k) := by
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [e, ← hyz]
    exact finish y c hy (by omega)
  refine ⟨s + 6, c, fun i => per^[i] k, rfl, last, ?_, ?_⟩
  · change per^[(s + 6) + 1] k = 24 * 5 ^ c
    rw [Function.iterate_succ_apply', last, fixed]
  · intro i _
    have m : 0 < per^[i] k := by
      have := iter_gt_one i hk
      omega
    have q := least k (per^[i] k) m
    simp only [Function.iterate_succ_apply']
    exact q
