import OMAStatements.S_oeis_a214785

/-!
# Every term of OEIS A214785 is prime

Write F_j for the jth Fibonacci number, with F_0 = 0. If the least
nonnegative j with n dividing F_j + 3 equals n + 5, then n is prime.
The catalog uses k = j + 1.

A period yields a hit four indices before the return, and odd-index
reflection gives a second bound for even moduli. At an odd prime power
other than a power of 7, the norm identity gives two possible return
times. Repeated factors reduce to the fixed cofactors 9, 27, and 49.
The two Frobenius values restrict each fixed cofactor to a finite list
of partner primes, checked with binary Fibonacci residues.

Source: https://oeis.org/A214785 . Conjecture by Art DuPre.
Adapted period and splitting lemmas from @thehalvo's proof of A214797,
https://github.com/lefttosolve2/open-math-agents/pull/142925 , which
credits the period construction in A395522.R1.H1. Compare
@alireza-karimi's companion minus-branch proof in PR #109350.
The constants, exceptional prime powers, Frobenius cofactor criterion,
and certificates here address the plus branch of the Fibonacci + 3 problem.
-/

namespace A214785
open QuadraticAlgebra OMA.S_oeis_a214785

lemma period_fib {m t : ℕ} (h0 : Nat.fib t ≡ 0 [MOD m])
    (h1 : Nat.fib (t + 1) ≡ 1 [MOD m]) :
    Function.Periodic (fun j => Nat.fib j % m) t := by
  have steps (j : ℕ) : Nat.fib (t + j) ≡ Nat.fib j [MOD m] ∧
      Nat.fib (t + j + 1) ≡ Nat.fib (j + 1) [MOD m] := by
    induction j with
    | zero => simpa using And.intro h0 h1
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change Nat.fib (t + j + 2) ≡ Nat.fib (j + 2) [MOD m]
      simpa only [Nat.fib_add_two] using ih.1.add ih.2
  intro j
  exact (add_comm t j ▸ (steps j).1 : Nat.fib (j + t) ≡ Nat.fib j [MOD m])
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

lemma w_mul_inv {R : Type} [CommRing R] : (w : QuadraticAlgebra R 1 1) * (w - 1) = 1 := by
  ext <;> simp [w]

lemma frobenius (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (w : Q p) ^ p = w ∨ (w : Q p) ^ p = 1 - w := by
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
    exact cancel _ _ (by linear_combination sp)
  · right
    rw [h, map_neg, map_one, neg_one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)

lemma frobenius_iterate {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (e : ℕ) :
    (w : Q p) ^ (p ^ e) = w ∨ (w : Q p) ^ (p ^ e) = 1 - w := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Q p) p := charP_of_injective_algebraMap (R := ZMod p) (A := Q p)
    (algebraMap (ZMod p) (Q p)).injective p
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h
    · rw [h]
      exact frobenius p hp h5
    · rw [h, sub_pow_char, one_pow]
      rcases frobenius p hp h5 with hpw | hpw <;> simp [hpw]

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

lemma prime_period_bound (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : per p ∣ p - 1 ∨ per p ∣ 2 * (p + 1) := by
  rcases frobenius p hp h5 with wp | wp
  · left
    apply orderOf_dvd_of_pow_eq_one
    have c : (w : Q p) ^ (p - 1) * w = w := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, wp]
    have d := congrArg (fun t => t * ((w : Q p) - 1)) c
    simpa only [mul_assoc, w_mul_inv, mul_one] using d
  · right
    apply orderOf_dvd_of_pow_eq_one
    have m : (w : Q p) ^ (p + 1) = -1 := by
      rw [pow_succ, wp]
      linear_combination (-1 : Q p) * (w_mul_inv (R := ZMod p))
    rw [mul_comm, pow_mul, m, neg_one_sq]

lemma prime_power_quarter {p e : ℕ} (pp : p.Prime) (hp : 7 ≤ p) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ per (p ^ e) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ e := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have odd := Nat.odd_iff.1 (pp.odd_of_ne_two (by omega))
  have lift := per_lift p (s+1) (by omega)
  simp only [Nat.add_sub_cancel] at lift
  have aux (d : ℕ) (hd : 0 < d) (hle : 2 * d ≤ p + 1) (hdiv : per p ∣ 4 * d) :
      ∃ u : ℕ, 0 < u ∧ per (p ^ (s + 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ (s+1) := by
    refine ⟨d * p ^ s, by positivity, ?_, ?_⟩
    · simpa only [mul_assoc] using lift.trans (Nat.mul_dvd_mul hdiv (dvd_refl (p ^ s)))
    · have rel : 7 * d ≤ 4 * p := by omega
      calc
        7 * (d * p ^ s) = (7 * d) * p ^ s := by ring
        _ ≤ (4 * p) * p ^ s := Nat.mul_le_mul_right _ rel
        _ = 4 * p ^ (s + 1) := by ring
  rcases prime_period_bound p pp (by omega) with h | h
  · have eqn : 4 * ((p - 1) / 2) = (p - 1) * 2 := by omega
    apply aux ((p - 1) / 2) (by omega) (by omega)
    rw [eqn]
    exact h.trans (dvd_mul_right _ _)
  · have eqn : 4 * ((p + 1) / 2) = 2 * (p + 1) := by omega
    exact aux ((p + 1) / 2) (by omega) (by omega) (eqn ▸ h)

lemma large_prime_factor_bound (m : ℕ) (hm : 1 < m)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → 7 ≤ p) :
    ∃ u : ℕ, 0 < u ∧ per m ∣ 4 * u ∧ 7 * u ≤ 4 * m ∧
      ((¬ ∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p ^ e) → 3 * u ≤ m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp he =>
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp (good p pp (dvd_pow_self p he.ne')) he
    exact ⟨u, hu, hd, hb, fun h => (h ⟨p, e, pp, he, rfl⟩).elim⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u, hu, du, bu, _⟩ := ia ha (fun p pp pd => good p pp (pd.trans (dvd_mul_right _ _)))
    obtain ⟨v, hv, dv, bv, _⟩ := ib hb (fun p pp pd => good p pp (pd.trans (dvd_mul_left _ _)))
    have product_bound := Nat.mul_le_mul bu bv
    have strong : 3 * (u * v) ≤ a * b := by nlinarith only [product_bound]
    refine ⟨u * v, by positivity, ?_, by omega, fun _ => strong⟩
    rw [per_coprime cop]
    apply Nat.lcm_dvd
    · exact du.trans ⟨v, by ring⟩
    · exact dv.trans ⟨u, by ring⟩

lemma broad_quarter {p e : ℕ} (pp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ per (p ^ e) ∣ 4*u ∧ 3*u ≤ 2*p^e := by
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have d3 : per 3 ∣ 8 := (per_dvd_iff _ _).2 (by decide)
    have lift := per_lift 3 (s+1) (by omega)
    simp only [Nat.add_sub_cancel] at lift
    refine ⟨2*3^s, by positivity, ?_, ?_⟩
    · rw [show 4 * (2 * 3 ^ s) = 8 * 3 ^ s by ring]
      exact lift.trans (Nat.mul_dvd_mul d3 (dvd_refl (3 ^ s)))
    · rw [pow_succ]
      omega
  · have large : 7 ≤ p := by
      by_contra! small
      have := pp.two_le
      interval_cases p <;> contradiction
    obtain ⟨u, hu, hd, hb⟩ := prime_power_quarter pp large he
    exact ⟨u, hu, hd, by omega⟩

lemma compound_return {a b u v : ℕ} (cop : a.Coprime b)
    (da : per a ∣ 4*u) (db : per b ∣ 4*v) : per (a*b) ∣ 4*(u*v) := by
  rw [per_coprime cop]
  exact Nat.lcm_dvd (da.trans ⟨v, by ring⟩) (db.trans ⟨u, by ring⟩)

lemma prime_types {p : ℕ} (pp : p.Prime) (p2 : p ≠ 2) (p5 : p ≠ 5) :
    (w : Q p)^p=w ∨ (w : Q p)^(p+1) = -1 := by
  by_cases small : p ≤ 5
  · have hp : p=3 := by
      have := pp.two_le
      interval_cases p <;> first | omega | (revert pp; decide)
    subst p
    right
    rw [w_pow]
    ext <;> decide
  · rcases frobenius p pp (by omega) with f | f
    · exact Or.inl f
    · right
      rw [pow_succ, f]
      linear_combination -w_mul_inv (R := ZMod p)

lemma split_div {p : ℕ} (hp : 0 < p) (hs : (w : Q p)^p=w) : per p ∣ p-1 := by
  apply orderOf_dvd_of_pow_eq_one
  have hu : IsUnit (w : Q p) := isUnit_iff_exists_inv.mpr ⟨w-1, w_mul_inv⟩
  apply hu.mul_right_cancel
  rw [← pow_succ, show p-1+1=p by omega, hs, one_mul]

lemma inert_size {q : ℕ} (qq : q.Prime) (q3 : 3 ≤ q) (hi : (w : Q q)^(q+1) = -1) :
    per q = 2*(q+1) ∨ ∃ u : ℕ, 0 < u ∧ per q ∣ 4*u ∧ 6*u ≤ q+1 := by
  have hd : per q ∣ 2*(q+1) := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, hi, neg_one_sq]
  obtain ⟨s, hs⟩ := hd
  have hpos : 0 < per q := by
    by_contra! hz
    have eq : per q = 0 := by omega
    rw [eq, zero_mul] at hs
    omega
  have spos : 0 < s := by
    by_contra! hz
    have eq : s = 0 := by omega
    rw [eq, mul_zero] at hs
    omega
  by_cases s1 : s=1
  · left
    simpa [s1] using hs.symm
  have so : ¬ 2 ∣ s := by
    rintro ⟨k,hk⟩
    have d : per q ∣ q+1 := ⟨k, by rw [hk] at hs; nlinarith only [hs]⟩
    have id := orderOf_dvd_iff_pow_eq_one.1 (show orderOf (w : Q q) ∣ q+1 from d)
    rw [hi] at id
    have c := congrArg QuadraticAlgebra.re id
    simp only [re_neg, re_one] at c
    have z : (2 : ZMod q) = 0 := by linear_combination -c
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 q).1 z)
    omega
  have cop : Nat.Coprime 4 s := (Nat.prime_two.coprime_iff_not_dvd.2 so).pow_left 2
  have odd := Nat.odd_iff.1 (qq.odd_of_ne_two (by omega))
  have d4 : 4 ∣ per q := cop.dvd_of_dvd_mul_right (hs ▸ (by omega : 4 ∣ 2*(q+1)))
  obtain ⟨u, hu⟩ := d4
  have s3 : 3 ≤ s := by omega
  right
  refine ⟨u, by omega, hu ▸ dvd_refl _, ?_⟩
  rw [hu] at hs
  nlinarith only [hs, Nat.mul_le_mul_left (4*u) s3]

end A214785

namespace A214785
open QuadraticAlgebra OMA.S_oeis_a214785

lemma endpoint {n : ℕ} (h : IsLeast (S n) (n + 6)) : n ∣ Nat.fib (n + 5) + 3 :=
  h.1.2

lemma period_bound {n P : ℕ} (h : IsLeast (S n) (n + 6)) (hP : 4 < P)
    (h0 : Nat.fib P ≡ 0 [MOD n]) (h1 : Nat.fib (P + 1) ≡ 1 [MOD n]) :
    n + 9 ≤ P := by
  obtain ⟨j, hd⟩ : ∃ j : ℕ, P = j + 4 := ⟨P - 4, by omega⟩
  subst P
  have fib_four : Nat.fib (j + 4) = Nat.fib j * 2 + Nat.fib (j + 1) * 3 := Nat.fib_add j 3
  have fib_five : Nat.fib (j + 4 + 1) = Nat.fib j * 3 + Nat.fib (j + 1) * 5 := Nat.fib_add j 4
  have identity : Nat.fib j + 3 * Nat.fib (j + 4 + 1) = 5 * Nat.fib (j + 4) := by
    rw [fib_five, fib_four]
    ring
  have ha : Nat.fib j + 3 ≡ Nat.fib j + 3 * Nat.fib (j + 4 + 1) [MOD n] := by
    simpa using (h1.symm.mul_left 3).add_left (Nat.fib j)
  have hb : Nat.fib j + 3 ≡ 0 [MOD n] := by
    rw [identity] at ha
    exact ha.trans (by simpa using h0.mul_left 5)
  have hk : j + 1 ∈ S n := ⟨by omega, by simpa using Nat.modEq_zero_iff_dvd.mp hb⟩
  have := h.2 hk
  omega

lemma even_period_bound {n P : ℕ} (h : IsLeast (S n) (n + 6)) (hn : Even n)
    (hP : 4 < P) (h0 : Nat.fib P ≡ 0 [MOD n]) (h1 : Nat.fib (P + 1) ≡ 1 [MOD n]) :
    2 * (n + 5) ≤ P := by
  have lower := period_bound h hP h0 h1
  have hf0 := (ZMod.natCast_eq_natCast_iff _ _ n).2 h0
  have hf1 := (ZMod.natCast_eq_natCast_iff _ _ n).2 h1
  simp only [Nat.cast_zero, Nat.cast_one] at hf0 hf1
  have iz : (Int.fib (P : ℤ) : ZMod n) = 0 := by simpa using hf0
  have io : (Int.fib ((P : ℤ) + 1) : ZMod n) = 1 := by
    rw [show (P : ℤ) + 1 = ((P + 1 : ℕ) : ℤ) by simp, Int.fib_natCast, Int.cast_natCast]
    exact hf1
  have periodic (a : ℤ) : (Int.fib (a + P) : ZMod n) = (Int.fib a : ZMod n) := by
    rw [Int.fib_add]
    simp only [Int.cast_add, Int.cast_mul, iz, io, mul_zero, mul_one, zero_add]
  obtain ⟨j, hj⟩ : ∃ j : ℕ, P = j + (n + 5) := ⟨P - (n + 5), by omega⟩
  have shift := periodic (-((n + 5 : ℕ) : ℤ))
  have ind_eq : -((n + 5 : ℕ) : ℤ) + P = (j : ℤ) := by omega
  have even_exp : Even (n + 5 + 1) := by
    obtain ⟨b, hb⟩ := hn
    exact ⟨b + 3, by omega⟩
  have fib_reflect : (Nat.fib j : ZMod n) = (Nat.fib (n + 5) : ZMod n) := by
    rw [ind_eq, Int.fib_neg_natCast, even_exp.neg_one_pow, one_mul] at shift
    simpa using shift
  have dj : n ∣ Nat.fib j + 3 := by
    have de := (ZMod.natCast_eq_zero_iff _ _).2 (endpoint h)
    apply (ZMod.natCast_eq_zero_iff _ n).1
    push_cast at de ⊢
    rwa [fib_reflect]
  have hk : j + 1 ∈ S n := ⟨by omega, by simpa using dj⟩
  have := h.2 hk
  omega



lemma short_return {n N : ℕ} (h : IsLeast (S n) (n + 6)) (hN : 0 < N) (d : per n ∣ N)
    (small : N ≤ n+4) : False := by
  let P := (4 / N + 1) * N
  have step : P = N * (4 / N) + N := by dsimp [P]; ring
  have hm := Nat.mod_add_div 4 N
  have hr := Nat.mod_lt 4 hN
  have hP : 4 < P := by omega
  have dp : per n ∣ P := d.trans (dvd_mul_left _ _)
  obtain ⟨f0,f1⟩ := (per_dvd_iff _ _).1 dp
  have h0 : Nat.fib P ≡ 0 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f0)
  have h1 : Nat.fib (P + 1) ≡ 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f1)
  have := period_bound h hP h0 h1
  omega



end A214785

namespace A214785
open QuadraticAlgebra OMA.S_oeis_a214785

lemma root_separation {p e : ℕ} (pp : p.Prime) (he : 0 < e) (hne : p ≠ 7)
    (x : ZMod (p ^ e)) (hx : (x - 5) * (x + 2) = 0) : x = 5 ∨ x = -2 := by
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have nz (z : ZMod (p ^ e)) (hz : f z ≠ 0) : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow pp he).2
    intro d
    apply hz
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
    exact d
  by_cases h1 : f (x - 5) = 0
  · have h2 : f (x + 2) ≠ 0 := by
      intro h2
      rw [map_sub, map_ofNat] at h1
      rw [map_add, map_ofNat] at h2
      have c : (7 : ZMod p) = 0 := by linear_combination h2 - h1
      have d : p ∣ 7 := (ZMod.natCast_eq_zero_iff 7 p).mp c
      exact hne (((Nat.dvd_prime (by decide : Nat.Prime 7)).1 d).resolve_left pp.ne_one)
    left
    exact sub_eq_zero.mp ((nz _ h2).mul_right_cancel (by simpa using hx))
  · right
    have c : x + 2 = 0 := (nz _ h1).mul_left_cancel (by simpa using hx)
    linear_combination c

lemma local_branches {n p e : ℕ} (h : IsLeast (S n) (n + 6)) (od : Odd n)
    (pp : p.Prime) (he : 0 < e) (hne : p ≠ 7) (divs : p ^ e ∣ n) :
    per (p ^ e) ∣ n + 9 ∨ per (p ^ e) ∣ 2 * (n + 1) := by
  let M := p ^ e
  let x := (w : Q M) ^ (n+5)
  have fiz : x.im = -3 := by
    have d := (ZMod.natCast_eq_zero_iff _ _).2 (divs.trans (endpoint h))
    push_cast at d
    simp only [x, w_pow]
    linear_combination d
  have nw : (w : Q M).norm = -1 := by norm_num [norm_def, w]
  have ev : Even (n + 5) := by
    obtain ⟨k, hk⟩ := od
    exact ⟨k + 3, by omega⟩
  have nn : x.norm = 1 := by change ((w : Q M) ^ (n + 5)).norm = 1; rw [map_pow, nw, ev.neg_one_pow]
  rw [norm_def, fiz] at nn
  have prod : (x.re - 5) * (x.re + 2) = 0 := by linear_combination nn
  rcases root_separation pp he hne x.re prod with v | v
  · left
    have xv : x = ⟨5, -3⟩ := by ext <;> assumption
    apply orderOf_dvd_of_pow_eq_one
    change (w : Q M) ^ (n + 5 + 4) = 1
    rw [pow_add]
    change x * w ^ 4 = 1
    rw [xv, w_pow]
    ext <;> norm_num [re_mul, im_mul]
  · right
    have xv : x = -(w : Q M) ^ 4 := by
      rw [w_pow]
      ext <;> norm_num [v, fiz]
    have unit : IsUnit (w : Q M) := isUnit_iff_exists_inv.mpr ⟨w - 1, w_mul_inv⟩
    have ew : (w : Q M) ^ (n + 1) = -1 := (unit.pow 4).mul_right_cancel (by
      rw [← pow_add, neg_one_mul]
      exact xv)
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, ew, neg_one_sq]

lemma no_lift {n p e : ℕ} (h : IsLeast (S n) (n + 6)) (od : Odd n)
    (pp : p.Prime) (he : 0 < e) (h2 : p ≠ 2) (not_three : p ≠ 3) (not_seven : p ≠ 7)
    (divs : p ^ e ∣ n) : per (p ^ e) ∣ per p := by
  have pn := (dvd_pow_self p he.ne').trans divs
  have cop : Nat.Coprime p (per (p ^ e)) := by
    apply pp.coprime_iff_not_dvd.2
    intro bad
    rcases local_branches h od pp he not_seven divs with d | d
    · have x : p ∣ 3 := pp.dvd_of_dvd_pow (show p ∣ 3^2 from (Nat.dvd_add_right pn).1 (bad.trans d))
      exact not_three (((Nat.dvd_prime (by decide : Nat.Prime 3)).1 x).resolve_left pp.ne_one)
    · rcases pp.dvd_mul.1 (bad.trans d) with x | x
      · exact h2 (((Nat.dvd_prime (by decide : Nat.Prime 2)).1 x).resolve_left pp.ne_one)
      · exact pp.not_dvd_one ((Nat.dvd_add_right pn).1 x)
  exact (cop.symm.pow_right (e-1)).dvd_of_dvd_mul_right (per_lift p e he)

end A214785

namespace A214785
open QuadraticAlgebra OMA.S_oeis_a214785

lemma conjugate_pow {R : Type} [CommRing R] (j : ℕ) :
    (1-(w : QuadraticAlgebra R 1 1))^j =
      ⟨(Nat.fib (j+1) : R),-(Nat.fib j : R)⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ,ih]
    ext <;> simp [w,re_mul,im_mul,Nat.fib_add_two] <;> ring

/-- A fixed cofactor bounds the possible underlying primes, uniformly
in their exponent. The two integer expressions are the two Frobenius
images of the terminal Fibonacci state. -/
lemma cofactor_test {p e c : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (c*p^e)) (c*p^e+6)) :
    p ∣ Nat.fib (c+5)+3 ∨ 5*Nat.fib (c+1)+3 ≡ 8*Nat.fib c [MOD p] := by
  have dz := (ZMod.natCast_eq_zero_iff _ p).2
    (((dvd_pow_self p ep.ne').trans (dvd_mul_left (p^e) c)).trans (endpoint h))
  push_cast at dz
  have endval : (((w : Q p)^(c*p^e+5)).im)+3=0 := by simpa only [w_pow] using dz
  rw [pow_add,Nat.mul_comm c (p^e),pow_mul] at endval
  rcases frobenius_iterate pp big e with same|conj
  · left
    rw [same,←pow_add,w_pow] at endval
    apply (ZMod.natCast_eq_zero_iff _ p).1
    push_cast
    exact endval
  · right
    rw [conj,conjugate_pow,w_pow] at endval
    apply (ZMod.natCast_eq_natCast_iff _ _ p).1
    push_cast
    norm_num [im_mul] at endval
    linear_combination endval

end A214785

namespace A214785
open OMA.S_oeis_a214785

lemma period_obstruction {n m T a : ℕ} (h : IsLeast (S n) (n + 6)) (hm : m ∣ n)
    (per : Function.Periodic (fun j => Nat.fib j % m) T) (ha : (n + 5) % T = a)
    (bad : (Nat.fib a % m + 3 % m) % m ≠ 0) : False := by
  have d := Nat.dvd_iff_mod_eq_zero.mp (hm.trans (endpoint h))
  rw [Nat.add_mod, ← per.map_mod_nat (n + 5), ha] at d
  exact bad d


lemma five_excluded {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 5 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=5) (t:=20) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (5*j+5)%20 = (5*(j%4)+5)%20 := by omega
  apply period_obstruction h (dvd_mul_right 5 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((5*q.val+5)%20)%5+3%5)%5≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma six_excluded {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 6 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=6) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (6*j+5)%24 = (6*(j%4)+5)%24 := by omega
  apply period_obstruction h (dvd_mul_right 6 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((6*q.val+5)%24)%6+3%6)%6≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma eight_excluded {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 8 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=8) (t:=12) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (8*j+5)%12 = (8*(j%3)+5)%12 := by omega
  have notSix := six_excluded h
  have good : j%3≠0 := by intro z; apply notSix; omega
  apply period_obstruction h (dvd_mul_right 8 j) cyc eq
  generalize v : j%3=b at *
  have bound : b<3 := v ▸ Nat.mod_lt j (by decide)
  interval_cases b <;> first | contradiction | decide

lemma exclude_81 {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 81 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=81) (t:=216) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (81*j+5)%216 = (81*(j%8)+5)%216 := by omega
  apply period_obstruction h (dvd_mul_right 81 j) cyc eq
  have tab : ∀ q : Fin 8, (Nat.fib ((81*q.val+5)%216)%81+3%81)%81≠0 := by decide +kernel
  exact tab ⟨j%8,Nat.mod_lt _ (by decide)⟩

lemma exclude_343 {n : ℕ} (h : IsLeast (S n) (n+6)) : ¬ 343 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=343) (t:=784) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (343*j+5)%784 = (343*(j%16)+5)%784 := by omega
  apply period_obstruction h (dvd_mul_right 343 j) cyc eq
  have tab : ∀ q : Fin 16, (Nat.fib ((343*q.val+5)%784)%343+3%343)%343≠0 := by decide +kernel
  exact tab ⟨j%16,Nat.mod_lt _ (by decide)⟩

end A214785

namespace A214785
open OMA.S_oeis_a214785

set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 2, for every positive exponent. -/
lemma fixed_2 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (2*p^e)) (2*p^e+6)) : False := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 2 * 2 * 2 * 2 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 2 ≤ 5*Nat.fib (2+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 5 at d
    simp only [Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 5)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 4, for every positive exponent. -/
lemma fixed_4 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (4*p^e)) (4*p^e+6)) : p=37 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 37 at d
    simp only [Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 37)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 4 ≤ 5*Nat.fib (4+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 2 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 9, for every positive exponent. -/
lemma fixed_9 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (9*p^e)) (9*p^e+6)) : p=19 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 2 * 2 * 5 * 19 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 5),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 19)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 9 ≤ 5*Nat.fib (9+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 3 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 27, for every positive exponent. -/
lemma fixed_27 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (27*p^e)) (27*p^e+6)) : p=17 ∨ p=19 ∨ p=281 ∨ p=521 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 2 * 2 * 2 * 3 * 17 * 19 * 281 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 17),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 19),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 281)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 27 ≤ 5*Nat.fib (27+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 17 * 521 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 17),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 521)] at d
    omega
set_option maxRecDepth 8192 in
/-- Possible prime bases with cofactor 49, for every positive exponent. -/
lemma fixed_49 {p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (h : IsLeast (S (49*p^e)) (49*p^e+6)) : p=7 ∨ p=23 ∨ p=59 ∨ p=2161 ∨ p=3001 ∨ p=19489 := by
  rcases cofactor_test pp big ep h with l|r
  · have d := l
    norm_num at d
    change p ∣ 5 * 5 * 59 * 3001 * 19489 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 5),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 59),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3001),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 19489)] at d
    omega
  · have d := (Nat.modEq_iff_dvd' (by norm_num : 8*Nat.fib 49 ≤ 5*Nat.fib (49+1)+3)).mp r.symm
    norm_num at d
    change p ∣ 2 * 2 * 2 * 2 * 2 * 3 * 3 * 7 * 7 * 23 * 2161 at d
    simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 3),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 7),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 23),Nat.prime_dvd_prime_iff_eq pp (by norm_num : Nat.Prime 2161)] at d
    omega

end A214785

namespace A214785
open OMA.S_oeis_a214785

lemma even_factor {c m : ℕ} (base : c=2 ∨ c=4) (odd : ¬ 2 ∣ m)
    (h : IsLeast (S (c*m)) (c*m+6)) : False := by
  have ce : Even c := by rcases base with rfl|rfl <;> decide
  have ev : Even (c*m) := ce.mul_right m
  have hm : 1 < m := by
    by_contra! small
    interval_cases m <;> rcases base with rfl|rfl
    all_goals first
      | exact five_excluded h (by decide)
      | have z := h.2 (show 2 ∈ S _ from ⟨by decide, by decide⟩); omega
  have good (p : ℕ) (pp : p.Prime) (d : p ∣ m) : 7≤p := by
    have h3 : ¬3 ∣ m := by
      intro hd
      apply six_excluded h
      rcases base with rfl|rfl <;> omega
    have h5 : ¬5 ∣ m := fun hd => five_excluded h (hd.trans (dvd_mul_left _ c))
    have lb := pp.two_le
    by_contra! small
    interval_cases p <;> contradiction
  have npow : ¬ ∃ p e : ℕ, p.Prime ∧ 0<e ∧ m=p^e := by
    rintro ⟨p,e,pp,ep,rfl⟩
    have lb := good p pp (dvd_pow_self _ ep.ne')
    rcases base with rfl|rfl
    · exact fixed_2 pp (by omega) ep h
    · have eq := fixed_4 pp (by omega) ep h
      subst p
      have rr : 37^e % 6=1 := by simpa [Nat.ModEq] using (show 37 ≡ 1 [MOD 6] by decide).pow e
      apply period_obstruction h (dvd_mul_right 4 _) (period_fib (m:=4) (t:=6) (by decide) (by decide))
        (show (4*37^e+5)%6=3 by omega) (by decide)
  obtain ⟨u,hu,du,_,strong⟩ := large_prime_factor_bound m hm good
  have ub := strong npow
  have c2 := Nat.prime_two.coprime_iff_not_dvd.mpr odd
  have cop : c.Coprime m := by rcases base with rfl|rfl; exact c2; exact c2.pow_left 2
  have dc : per c ∣ 12 := by
    rcases base with rfl|rfl <;> exact (per_dvd_iff _ _).2 (by decide)
  have full : per (c*m) ∣ 12*u := by
    rw [per_coprime cop]
    exact Nat.lcm_dvd (dc.trans (dvd_mul_right _ _)) (du.trans ⟨3,by ring⟩)
  obtain ⟨f0,f1⟩ := (per_dvd_iff _ _).1 full
  have h0 : Nat.fib (12*u) ≡ 0 [MOD c*m] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f0)
  have h1 : Nat.fib (12*u+1) ≡ 1 [MOD c*m] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa using f1)
  have lower := even_period_bound h ev (by omega) h0 h1
  rcases base with rfl|rfl <;> omega

lemma all_odd {n : ℕ} (h : IsLeast (S n) (n+6)) : Odd n := by
  rcases Nat.even_or_odd n with ev|od
  · exfalso
    have eight := eight_excluded h
    by_cases four : 4 ∣ n
    · obtain ⟨m,rfl⟩ := four
      exact even_factor (Or.inr rfl) (by omega) h
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp ev
      exact even_factor (Or.inl rfl) (by omega) h
  · exact od

end A214785

namespace A214785
open QuadraticAlgebra OMA.S_oeis_a214785

def bitIndex : List Bool → ℕ
  | [] => 0
  | b::bs => 2*bitIndex bs + if b then 1 else 0

def bitState (n : ℕ) : List Bool → Q n
  | [] => 1
  | b::bs =>
    let t := bitState n bs
    if b then t*t*w else t*t

lemma bitState_eq (n : ℕ) (bits : List Bool) : bitState n bits=(w : Q n)^bitIndex bits := by
  induction bits with
  | nil => simp [bitIndex,bitState]
  | cons b bs ih =>
    cases b <;> simp [bitState,bitIndex,ih,pow_add,pow_succ,show 2*bitIndex bs=bitIndex bs+bitIndex bs by omega]

lemma bit_hit (n : ℕ) (bs : List Bool) :
    n ∣ Nat.fib (bitIndex bs)+3 ↔ (bitState n bs).im+3=0 := by
  simp only [bitState_eq,w_pow,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_ofNat]

lemma negative_certificate {n : ℕ} (b earlier : List Bool) (idx : bitIndex b=n+5)
    (ok : (bitState n b).im+3≠0 ∨ (bitIndex earlier<n+5 ∧ (bitState n earlier).im+3=0)) :
    ¬ IsLeast (S n) (n+6) := by
  intro h
  rcases ok with bad|⟨lt,hit⟩
  · exact bad ((bit_hit n b).1 (idx ▸ endpoint h))
  · have v := h.2 (show bitIndex earlier+1 ∈ S n from ⟨by omega,by simpa using (bit_hit n earlier).2 hit⟩)
    omega

end A214785

namespace A214785
open OMA.S_oeis_a214785

lemma excluded_9 : ¬ IsLeast (S 9) (9+6) :=
  negative_certificate [false,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_21 : ¬ IsLeast (S 21) (21+6) :=
  negative_certificate [false,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_27 : ¬ IsLeast (S 27) (27+6) :=
  negative_certificate [false,false,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_45 : ¬ IsLeast (S 45) (45+6) :=
  negative_certificate [false,true,false,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_49 : ¬ IsLeast (S 49) (49+6) :=
  negative_certificate [false,true,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_63 : ¬ IsLeast (S 63) (63+6) :=
  negative_certificate [false,false,true,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_81 : ¬ IsLeast (S 81) (81+6) :=
  negative_certificate [false,true,true,false,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_135 : ¬ IsLeast (S 135) (135+6) :=
  negative_certificate [false,false,true,true,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_147 : ¬ IsLeast (S 147) (147+6) :=
  negative_certificate [false,false,false,true,true,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_171 : ¬ IsLeast (S 171) (171+6) :=
  negative_certificate [false,false,false,false,true,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_189 : ¬ IsLeast (S 189) (189+6) :=
  negative_certificate [false,true,false,false,false,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_243 : ¬ IsLeast (S 243) (243+6) :=
  negative_certificate [false,false,false,true,true,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_245 : ¬ IsLeast (S 245) (245+6) :=
  negative_certificate [false,true,false,true,true,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_343 : ¬ IsLeast (S 343) (343+6) :=
  negative_certificate [false,false,true,true,true,false,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_441 : ¬ IsLeast (S 441) (441+6) :=
  negative_certificate [false,true,true,true,true,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_459 : ¬ IsLeast (S 459) (459+6) :=
  negative_certificate [false,false,false,false,true,false,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_513 : ¬ IsLeast (S 513) (513+6) :=
  negative_certificate [false,true,true,false,false,false,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_729 : ¬ IsLeast (S 729) (729+6) :=
  negative_certificate [false,true,true,true,true,false,true,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_1127 : ¬ IsLeast (S 1127) (1127+6) :=
  negative_certificate [false,false,true,true,false,true,true,false,false,false,true] [false,false,true,true,true] (by decide) (by decide +kernel)

lemma excluded_1323 : ¬ IsLeast (S 1323) (1323+6) :=
  negative_certificate [false,false,false,false,true,true,false,false,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_2401 : ¬ IsLeast (S 2401) (2401+6) :=
  negative_certificate [false,true,true,false,false,true,true,false,true,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_2891 : ¬ IsLeast (S 2891) (2891+6) :=
  negative_certificate [false,false,false,false,true,false,true,false,true,true,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_7587 : ¬ IsLeast (S 7587) (7587+6) :=
  negative_certificate [false,false,false,true,false,true,false,true,true,false,true,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_14067 : ¬ IsLeast (S 14067) (14067+6) :=
  negative_certificate [false,false,false,true,true,true,true,true,false,true,true,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_105889 : ¬ IsLeast (S 105889) (105889+6) :=
  negative_certificate [false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,true] [false] (by decide) (by decide +kernel)

lemma excluded_147049 : ¬ IsLeast (S 147049) (147049+6) :=
  negative_certificate [false,true,true,true,false,true,true,false,false,true,true,true,true,true,false,false,false,true] [false] (by decide) (by decide +kernel)

lemma excluded_954961 : ¬ IsLeast (S 954961) (954961+6) :=
  negative_certificate [false,true,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,true,true] [false] (by decide) (by decide +kernel)

lemma finite_exclusions {n : ℕ} (mem : n ∈ ([9,21,27,45,49,63,81,135,147,171,189,243,245,343,441,459,513,729,1127,1323,2401,2891,7587,14067,105889,147049,954961] : List ℕ)) : ¬ IsLeast (S n) (n+6) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excluded_9
  · exact excluded_21
  · exact excluded_27
  · exact excluded_45
  · exact excluded_49
  · exact excluded_63
  · exact excluded_81
  · exact excluded_135
  · exact excluded_147
  · exact excluded_171
  · exact excluded_189
  · exact excluded_243
  · exact excluded_245
  · exact excluded_343
  · exact excluded_441
  · exact excluded_459
  · exact excluded_513
  · exact excluded_729
  · exact excluded_1127
  · exact excluded_1323
  · exact excluded_2401
  · exact excluded_2891
  · exact excluded_7587
  · exact excluded_14067
  · exact excluded_105889
  · exact excluded_147049
  · exact excluded_954961

end A214785

namespace A214785
open OMA.S_oeis_a214785

lemma power_cases {n p e : ℕ} (h : IsLeast (S n) (n+6)) (pp : p.Prime)
    (lb : 3≤p) (p5 : p≠5) (ep : 0<e) (d : p^e ∣ n) :
    e=1 ∨ (p^e=9 ∨ p^e=27 ∨ p^e=49) ∨
      ∃ u : ℕ, 0<u ∧ per (p^e) ∣ 4*u ∧ 4*u≤p^e := by
  by_cases single : e=1
  · exact Or.inl single
  right
  by_cases p3 : p=3
  · subst p
    left
    have bound : e≤3 := by
      by_contra! big
      exact exclude_81 h ((show 3^4 ∣ 3^e from pow_dvd_pow _ big).trans d)
    interval_cases e <;> simp_all
  by_cases p7 : p=7
  · subst p
    left
    have bound : e≤2 := by
      by_contra! big
      exact exclude_343 h ((show 7^3 ∣ 7^e from pow_dvd_pow _ big).trans d)
    interval_cases e <;> simp_all
  right
  obtain ⟨u,hu,du,bu⟩ := broad_quarter pp (by omega) p5 (e:=1) (by decide)
  simp only [pow_one] at du bu
  have L := no_lift h (all_odd h) pp ep (by omega) p3 p7 d
  have power := Nat.pow_le_pow_right pp.pos (by omega : 2≤e)
  have triple : 3*p ≤ p^2 := by nlinarith only [Nat.mul_le_mul_right p lb]
  exact ⟨u,hu,L.trans du,by omega⟩

lemma prime_power_case {p e : ℕ} (pp : p.Prime) (ep : 0<e)
    (h : IsLeast (S (p^e)) (p^e+6)) : (p^e).Prime := by
  have d := dvd_pow_self p ep.ne'
  have p2 : p≠2 := by
    intro eq
    subst p
    have od := Nat.odd_iff.1 (all_odd h)
    omega
  have p5 : p≠5 := fun eq => five_excluded h (eq ▸ d)
  have lb := pp.two_le
  rcases power_cases h pp (by omega) p5 ep (dvd_refl _) with one|special|⟨u,hu,du,bu⟩
  · simpa [one] using pp
  · rcases special with eq|eq|eq <;> rw [eq] at h
    · exact (excluded_9 h).elim
    · exact (excluded_27 h).elim
    · exact (excluded_49 h).elim
  · exact (short_return h (by omega) du (by omega)).elim

end A214785

namespace A214785
open QuadraticAlgebra OMA.S_oeis_a214785

lemma shape {n : ℕ} (h : IsLeast (S n) (n+6)) (nc : ¬ n.Prime) :
    ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ p ∧ 7 ≤ q ∧ p ≠ 5 ∧
      0 < e ∧ 0 < f ∧ n = p^e*q^f := by
  have hn : 1 < n := by
    by_contra! small
    interval_cases n
    · exact five_excluded h (by decide)
    · have := h.2 (show 2 ∈ S 1 from ⟨by decide, by decide⟩)
      omega
  let p := n.minFac
  let e := n.factorization p
  let b := n / p^e
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pn : p ∣ n := Nat.minFac_dvd n
  have he : 0 < e := pp.factorization_pos_of_dvd (by omega) pn
  have split : p^e*b=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have cop0 : Nat.Coprime p b := Nat.coprime_ordCompl pp (by omega)
  have cop := cop0.pow_left e
  have p2 : p ≠ 2 := by
    intro hp
    have od := Nat.odd_iff.1 (all_odd h)
    rw [hp] at pn
    omega
  have p5 : p ≠ 5 := by rintro eq; exact five_excluded h (eq ▸ pn)
  have hp3 : 3 ≤ p := by have := pp.two_le; omega
  have bp : 0 < b := Nat.ordCompl_pos p (by omega)
  have b1 : 1 < b := by
    by_contra! small
    have eb : b=1 := by omega
    rw [eb, mul_one] at split
    exact nc (split ▸ prime_power_case pp he (split.symm ▸ h))
  have qbig (q : ℕ) (qq : q.Prime) (qb : q ∣ b) : p < q ∧ 7 ≤ q := by
    have bn : b ∣ n := split ▸ dvd_mul_left _ _
    have qn := qb.trans bn
    have pq : p ≤ q := Nat.minFac_le_of_dvd qq.one_lt qn
    have neq : p ≠ q := by rintro rfl; exact pp.coprime_iff_not_dvd.1 cop0 qb
    have ne5 : q ≠ 5 := by rintro rfl; exact five_excluded h qn
    have q7 : 7 ≤ q := by
      by_contra! small
      interval_cases q <;> first | omega | (revert qq; decide)
    exact ⟨by omega, q7⟩
  by_cases pow : ∃ q f : ℕ, q.Prime ∧ 0 < f ∧ b = q^f
  · obtain ⟨q, f, qq, hf, eq⟩ := pow
    have qb : q ∣ b := eq ▸ dvd_pow_self q hf.ne'
    obtain ⟨pq, q7⟩ := qbig q qq qb
    exact ⟨p, q, e, f, pp, qq, pq, hp3, q7, p5, he, hf, by rw [← eq, split]⟩
  · obtain ⟨v, hv, dv, _, bv⟩ := large_prime_factor_bound b b1 (fun q pp pd => (qbig q pp pd).2)
    obtain ⟨u, hu, du, bu⟩ := broad_quarter pp p2 p5 he
    have hb := bv pow
    have hh := Nat.mul_le_mul bu hb
    have bound : 4*(u*v) ≤ n+4 := by rw [← split]; nlinarith only [hh]
    exact (short_return h (by positivity) (split ▸ compound_return cop du dv) bound).elim


lemma mixed_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b) (cop : a.Coprime b)
    (hs : (w : Q a)^a = w) (hi : (w : Q b)^(b+1) = -1)
    (h : IsLeast (S (a*b)) (a*b+6)) : False := by
  have z : a ∣ Nat.fib (a*b+5)+3 := (dvd_mul_right a b).trans (endpoint h)
  have f : (w : Q a)^(a*b+5) = w^(b+5) := by rw [pow_add, pow_mul, hs, pow_add]
  have c := congrArg QuadraticAlgebra.im f
  simp only [w_pow] at c
  have da : a ∣ Nat.fib (b+5)+3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    have hz := (ZMod.natCast_eq_zero_iff _ _).2 z
    push_cast at hz ⊢
    rwa [← c]
  have f' : (w : Q b)^(b+5) = -w^4 := by
    change (w : Q b)^(b+1+4) = -w^4
    rw [pow_add, hi, neg_one_mul]
  have c' := congrArg QuadraticAlgebra.im f'
  simp only [w_pow, im_neg] at c'
  have db : b ∣ Nat.fib (b+5)+3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    norm_num at c'
    rw [c']
    ring
  have hh := h.2 (show b+6 ∈ S (a*b) from ⟨by omega, cop.mul_dvd_of_dvd_of_dvd da db⟩)
  have := lt_mul_of_one_lt_left (by omega : 0 < b) ha
  omega

lemma small_partner {a q v u : ℕ} (h : IsLeast (S (a*q)) (a*q+6)) (cop : a.Coprime q)
    (hq : 1 ≤ q) (hv : 0<v) (dv : per a ∣ 4*v) (bv : 3*v ≤ 2*a)
    (hu : 0<u) (du : per q ∣ 4*u) (bu : 6*u ≤ q+1) : False := by
  have hh := Nat.mul_le_mul bv bu
  have ha := Nat.mul_le_mul_left a hq
  apply short_return h (by positivity) (compound_return cop dv du)
  nlinarith only [hh, ha]

lemma cofactor_mod {a q c : ℕ} (d : q+1 ∣ a*q+c) : a ≡ c [MOD q+1] := by
  have da : q+1 ∣ a*q+a := ⟨a, by ring⟩
  exact Nat.ModEq.add_left_cancel' (a*q) ((Nat.modEq_zero_iff_dvd.2 da).trans (Nat.modEq_zero_iff_dvd.2 d).symm)

lemma full_restriction {a q : ℕ} (h : IsLeast (S (a*q)) (a*q+6))
    (qq : q.Prime) (q_ne_seven : q ≠ 7) (full : per q=2*(q+1)) :
    a ≡ 9 [MOD q+1] ∨ a ≡ 1 [MOD q+1] := by
  have d : q^1 ∣ a*q := by simp
  have cases := local_branches h (all_odd h) qq (e:=1) (by decide) q_ne_seven d
  rw [pow_one,full] at cases
  rcases cases with d | d
  · exact Or.inl (cofactor_mod ((dvd_mul_left _ _).trans d))
  · exact Or.inr (cofactor_mod (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d))

lemma partner_power {a q f : ℕ} (h : IsLeast (S (a*q^f)) (a*q^f+6)) (cop : a.Coprime (q^f))
    (qq : q.Prime) (q3 : 3 ≤ q) (q5 : q ≠ 5) (hf : 0 < f)
    (compact : ∃ u : ℕ, 0<u ∧ per a ∣ 4*u ∧ 4*u ≤ a) : False := by
  obtain ⟨u,hu,du,bu⟩ := compact
  obtain ⟨v,hv,dv,bv⟩ := broad_quarter qq (by omega) q5 hf
  have hvq : v ≤ q^f := by omega
  have bound := Nat.mul_le_mul bu hvq
  apply short_return h (by positivity) (compound_return cop du dv)
  nlinarith only [bound]


end A214785

namespace A214785
open QuadraticAlgebra OMA.S_oeis_a214785

lemma pair_of_primes {p q : ℕ} (pp : p.Prime) (qq : q.Prime) (hp : 3≤p)
    (pq : p<q) (p5 : p≠5) (q7 : 7≤q) (h : IsLeast (S (p*q)) (p*q+6)) : False := by
  have cop : p.Coprime q := (Nat.coprime_primes pp qq).2 (by omega)
  by_cases small : q≤9
  · have eq : q=7 := by interval_cases q <;> first | rfl | exact (by decide : ¬Nat.Prime _) qq | contradiction
    subst q
    have eq : p=3 := by interval_cases p <;> first | rfl | contradiction
    subst p
    exact excluded_21 h
  rcases prime_types pp (by omega) p5 with ps|pi <;> rcases prime_types qq (by omega) (by omega) with qs|qi
  · have dt : per (p*q) ∣ (p-1)*(q-1) := by
      rw [per_coprime cop]
      exact Nat.lcm_dvd ((split_div pp.pos ps).trans (dvd_mul_right _ _))
        ((split_div qq.pos qs).trans (dvd_mul_left _ _))
    exact short_return h (Nat.mul_pos (by omega) (by omega)) dt
      (by have := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le q 1); omega)
  · exact mixed_pair pp.one_lt qq.one_lt cop ps qi h
  · exact mixed_pair qq.one_lt pp.one_lt cop.symm qs pi (by simpa [Nat.mul_comm] using h)
  · rcases inert_size qq (by omega) qi with full|⟨u,hu,du,bu⟩
    · rcases full_restriction h qq (by omega) full with nine|one
      · change p%(q+1)=9%(q+1) at nine
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nine
        exact (by decide : ¬ Nat.Prime 9) (nine ▸ pp)
      · change p%(q+1)=1%(q+1) at one
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at one
        omega
    · obtain ⟨v,hv,dv,bv⟩ := broad_quarter pp (by omega) p5 (e:=1) (by decide)
      simp only [pow_one] at dv bv
      exact small_partner h cop (by omega) hv dv bv hu du bu

lemma fixed_partner {c q : ℕ} (sp : c=9 ∨ c=27 ∨ c=49) (qq : q.Prime) (q3 : 3≤q)
    (q5 : q≠5) (h : IsLeast (S (c*q)) (c*q+6)) : False := by
  by_cases low : q≤5
  · have eq : q=3 := by interval_cases q <;> first | rfl | contradiction
    subst q
    rcases sp with rfl|rfl|rfl <;> exact finite_exclusions (by decide) h
  rcases sp with rfl|rfl|rfl
  · have eq := fixed_9 qq (by omega) (e:=1) (by decide) (by simpa using h)
    subst q
    exact finite_exclusions (by decide) h
  · have eq := fixed_27 qq (by omega) (e:=1) (by decide) (by simpa using h)
    rcases eq with rfl|rfl|rfl|rfl <;> exact finite_exclusions (by decide) h
  · have eq := fixed_49 qq (by omega) (e:=1) (by decide) (by simpa using h)
    rcases eq with rfl|rfl|rfl|rfl|rfl|rfl <;> exact finite_exclusions (by decide) h

theorem every_term_prime {n : ℕ} (h : IsLeast (S n) (n+6)) : n.Prime := by
  by_contra composite
  obtain ⟨p,q,e,f,pp,qq,pq,lb,q7,p5,ep,fp,rfl⟩ := shape h composite
  have cop : (p^e).Coprime (q^f) := (((Nat.coprime_primes pp qq).2 (by omega)).pow_left e).pow_right f
  have qa := power_cases h qq (by omega) (by omega) fp (dvd_mul_left (q^f) (p^e))
  have pa := power_cases h pp lb p5 ep (dvd_mul_right (p^e) (q^f))
  rcases pa with e1|specialP|compactP
  · subst e
    simp only [pow_one] at h cop
    rcases qa with f1|specialQ|compactQ
    · subst f
      exact pair_of_primes pp qq lb pq p5 q7 (by simpa using h)
    · exact fixed_partner specialQ pp lb p5 (by simpa [Nat.mul_comm] using h)
    · exact partner_power (a:=q^f) (q:=p) (f:=1) (by simpa [Nat.mul_comm] using h)
        (by simpa using cop.symm) pp lb p5 (by decide) compactQ
  · rcases qa with f1|specialQ|compactQ
    · subst f
      exact fixed_partner specialP qq (by omega) (by omega) (by simpa using h)
    · rcases specialP with hp|hp|hp <;> rcases specialQ with hq|hq|hq <;>
        rw [hp,hq] at h <;> exact finite_exclusions (by decide) h
    · exact partner_power (a:=q^f) (q:=p) (f:=e) (by simpa [Nat.mul_comm] using h)
        cop.symm pp lb p5 ep compactQ
  · exact partner_power h cop qq (by omega) (by omega) fp compactP

end A214785

theorem OMA.solution : type_of% @OMA.S_oeis_a214785.main := by
  intro n h
  exact A214785.every_term_prime h.2
