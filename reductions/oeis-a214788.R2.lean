import OMAStatements.S_oeis_a214788

/-!
# Fibonacci first hits of minus five

Art DuPre conjectured that 8 is the only composite n for which the first
positive index j with n dividing F_j + 5 equals n - 4. The catalog
uses k = j + 1.

Every odd term is prime. The even term 8 is verified. Every remaining
potential composite has the form c p^e q^f, with c = 2 or 6, p and q
distinct primes, 29 ≤ p < q, and 31 ≤ q. Its discriminant 129 is a square
modulo the entire modulus. Removing either prime power gives a necessary
Frobenius congruence modulo its prime. The two open steps ask for an
earlier positive hit in the two remaining families.

Every fixed prime greater than three divides only finitely many sequence
entries. The even Fibonacci endpoint yields a quartic with no complex root
of unity. Its resultant with X^N-1 is nonzero and bounds each prime power
at an endpoint. The two cofactor tests then bound the partner prime.
Thirteen divides no entry, by period lifting, exact factorizations and
Lucas certificates.

Source: https://oeis.org/A214788 . The catalog formalization is by
Sudharsan Rajendiran. The period and Frobenius infrastructure adapts
@thehalvo's A214797 proof (PR #142925), which credits A395522.R1.H1.
The fixed-cofactor method extends the A214785 argument (PR #145951).
@josephabickel's earlier reduction (PR #137052) separates the two parities.
-/


namespace A214788
open OMA.S_oeis_a214788


lemma least_of_entry {n : ℕ} (big : 6≤n) (eq : (n : ℤ)-3=b n) : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3) := by
  classical
  rw [b] at eq
  split at eq
  next yes =>
    have val : Nat.find yes=n-3 := by omega
    rw [←val]
    exact ⟨Nat.find_spec yes, fun _ h => Nat.find_min' yes h⟩
  next no => omega

lemma endpoint {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : n ∣ Nat.fib (n-4)+5 := by
  simpa only [Nat.sub_sub] using h.1.2

lemma no_earlier {n j : ℕ} (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (jp : 0<j) (small : j<n-4)
    (hit : n ∣ Nat.fib j+5) : False := by
  have v := h.2 (show j+1 ∈ ({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ) from ⟨by omega,by simpa using hit⟩)
  omega

lemma eight_occurs : b 8=5 := by
  classical
  have hit : 2≤5 ∧ 8 ∣ Nat.fib (5-1)+5 := by decide
  have yes : ∃ k, 2≤k ∧ 8 ∣ Nat.fib (k-1)+5 := ⟨5,hit⟩
  rw [b,dif_pos yes]
  apply Nat.le_antisymm (Nat.find_min' yes hit)
  have small := Nat.find_spec yes
  by_contra! early
  generalize eq : Nat.find yes=k at small early
  interval_cases k <;> revert small <;> decide

end A214788

namespace A214788
open QuadraticAlgebra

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


lemma w_pow {R : Type} [CommRing R] (x : ℕ) :
    (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) ^ x = ⟨(Nat.fib (x + 1) : R) - (Nat.fib x : R), (Nat.fib x : R)⟩ := by
  induction x with
  | zero => ext <;> simp [Nat.fib_one]
  | succ x ih =>
    rw [pow_succ, ih]
    have h : (Nat.fib (x + 1 + 1) : R) = Nat.fib x + Nat.fib (x + 1) := by
      exact_mod_cast congrArg (fun t : ℕ => (t : R)) (Nat.fib_add_two (n := x))
    ext
    · simp [QuadraticAlgebra.omega, h]
    · simp [QuadraticAlgebra.omega]

lemma w_mul_inv {R : Type} [CommRing R] : (QuadraticAlgebra.omega : QuadraticAlgebra R 1 1) * (QuadraticAlgebra.omega - 1) = 1 := by
  ext <;> simp [QuadraticAlgebra.omega]

lemma frobenius (p : ℕ) (hp : p.Prime) (h5 : 5 < p) :
    (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ p = QuadraticAlgebra.omega ∨ (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ p = 1 - QuadraticAlgebra.omega := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP ((QuadraticAlgebra (ZMod p) 1 1)) p := charP_of_injective_algebraMap (R := ZMod p) (A := (QuadraticAlgebra (ZMod p) 1 1))
    (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))).injective p
  have odd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two (by omega))
  have nz : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k k0 kp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd k0 h) (by omega)
  have two : (2 : ZMod p) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
  have five : (5 : ZMod p) ≠ 0 := by exact_mod_cast nz 5 (by omega) (by omega)
  set s : (QuadraticAlgebra (ZMod p) 1 1) := 2 * QuadraticAlgebra.omega - 1 with hs
  have ssq : s ^ 2 = 5 := by
    have ww : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ 2 = QuadraticAlgebra.omega + 1 := by
      rw [pow_two]
      ext <;> simp [QuadraticAlgebra.omega]
    rw [hs]
    linear_combination (4 : (QuadraticAlgebra (ZMod p) 1 1)) * ww
  set e : ZMod p := (5 : ZMod p) ^ ((p - 1) / 2) with he
  have e2 : e ^ 2 = 1 := by
    rw [he, ← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one five
  have sp : s ^ p = algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1)) e * s := by
    have k : s ^ p = s ^ (2 * ((p - 1) / 2) + 1) := congrArg (fun m => s ^ m) (by omega)
    rw [k, pow_succ, pow_mul, ssq, he, map_pow, map_ofNat]
  have frob : s ^ p = 2 * QuadraticAlgebra.omega ^ p - 1 := by
    rw [hs, sub_pow_char, one_pow, mul_pow]
    have t : (2 : (QuadraticAlgebra (ZMod p) 1 1)) ^ p = 2 := by
      have c := congrArg (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))) (ZMod.pow_card (2 : ZMod p))
      rwa [map_pow, map_ofNat] at c
    rw [t]
  have cancel : ∀ a b : (QuadraticAlgebra (ZMod p) 1 1), 2 * a = 2 * b → a = b := by
    intro a b h
    have i : algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1)) 2⁻¹ * 2 = 1 := by
      have c := congrArg (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))) (inv_mul_cancel₀ two)
      rwa [map_mul, map_ofNat, map_one] at c
    have c := congrArg (fun t => algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1)) 2⁻¹ * t) h
    simpa only [← mul_assoc, i, one_mul] using c
  rcases sq_eq_one_iff.1 e2 with h | h
  · left
    rw [h, map_one, one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)
  · right
    rw [h, map_neg, map_one, neg_one_mul, frob, hs] at sp
    exact cancel _ _ (by linear_combination sp)

lemma frobenius_iterate {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (e : ℕ) :
    (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p ^ e) = QuadraticAlgebra.omega ∨ (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p ^ e) = 1 - QuadraticAlgebra.omega := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP ((QuadraticAlgebra (ZMod p) 1 1)) p := charP_of_injective_algebraMap (R := ZMod p) (A := (QuadraticAlgebra (ZMod p) 1 1))
    (algebraMap (ZMod p) ((QuadraticAlgebra (ZMod p) 1 1))).injective p
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, pow_mul]
    rcases ih with h | h
    · rw [h]
      exact frobenius p hp h5
    · rw [h, sub_pow_char, one_pow]
      rcases frobenius p hp h5 with hpw | hpw <;> simp [hpw]




lemma pow_one_iff (n t : ℕ) : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod n) 1 1)) ^ t = 1 ↔ ((Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t+1) : ZMod n) = 1) := by
  rw [w_pow]
  constructor
  · intro h
    have h1 := congrArg QuadraticAlgebra.re h
    have h2 := congrArg QuadraticAlgebra.im h
    simp only [re_one, im_one] at h1 h2
    exact ⟨h2, by rwa [h2, sub_zero] at h1⟩
  · rintro ⟨h1, h2⟩
    ext <;> simp [h1, h2]

lemma per_dvd_iff (n t : ℕ) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ t ↔ ((Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t+1) : ZMod n) = 1) := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_one_iff]

lemma P_per (n : ℕ) : ((Nat.fib ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1))) : ZMod n) = 0 ∧ (Nat.fib (((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)))+1) : ZMod n) = 1) := (per_dvd_iff n _).1 dvd_rfl

lemma P_iff_nat (n t : ℕ) : ((Nat.fib t : ZMod n) = 0 ∧ (Nat.fib (t+1) : ZMod n) = 1) ↔ n ∣ Nat.fib t ∧ n ∣ Nat.fib (t + 1) - 1 := by
  have pos : 1 ≤ Nat.fib (t + 1) := Nat.fib_pos.2 (by omega)
  rw [ZMod.natCast_eq_zero_iff, ← Nat.modEq_iff_dvd' pos, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]
  exact and_congr_right' eq_comm

lemma per_mono {n m : ℕ} (h : n ∣ m) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod m) 1 1)) := by
  rw [per_dvd_iff, P_iff_nat]
  have q := (P_iff_nat m _).1 (P_per m)
  exact ⟨h.trans q.1, h.trans q.2⟩

lemma per_lcm (a b : ℕ) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (Nat.lcm a b)) 1 1)) ∣ Nat.lcm ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1))) := by
  rw [per_dvd_iff, P_iff_nat]
  have qa := (P_iff_nat a _).1 ((per_dvd_iff a _).1 (Nat.dvd_lcm_left ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1)))))
  have qb := (P_iff_nat b _).1 ((per_dvd_iff b _).1 (Nat.dvd_lcm_right ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1)))))
  exact ⟨Nat.lcm_dvd qa.1 qb.1, Nat.lcm_dvd qa.2 qb.2⟩

lemma per_coprime {a b : ℕ} (h : Nat.Coprime a b) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (a * b)) 1 1)) = Nat.lcm ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1))) ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1))) := by
  apply Nat.dvd_antisymm
  · have q := per_lcm a b
    rwa [h.lcm_eq_mul] at q
  · exact Nat.lcm_dvd (per_mono (dvd_mul_right a b)) (per_mono (dvd_mul_left b a))

lemma per_lift (p e : ℕ) (he : 1 ≤ e) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ e)) 1 1)) ∣ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) * p ^ (e - 1) := by
  set t := (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) with ht
  have base : ((p : ℕ) : QuadraticAlgebra ℤ 1 1) ∣ (QuadraticAlgebra.omega : QuadraticAlgebra ℤ 1 1) ^ t - 1 := by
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

lemma prime_period_bound (p : ℕ) (hp : p.Prime) (h5 : 5 < p) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ p - 1 ∨ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ 2 * (p + 1) := by
  rcases frobenius p hp h5 with wp | wp
  · left
    apply orderOf_dvd_of_pow_eq_one
    have c : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p - 1) * QuadraticAlgebra.omega = QuadraticAlgebra.omega := by
      rw [← pow_succ, show p - 1 + 1 = p by omega, wp]
    have d := congrArg (fun t => t * ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) - 1)) c
    simpa only [mul_assoc, w_mul_inv, mul_one] using d
  · right
    apply orderOf_dvd_of_pow_eq_one
    have m : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)) ^ (p + 1) = -1 := by
      rw [pow_succ, wp]
      linear_combination (-1 : (QuadraticAlgebra (ZMod p) 1 1)) * (w_mul_inv (R := ZMod p))
    rw [mul_comm, pow_mul, m, neg_one_sq]

lemma prime_power_quarter {p e : ℕ} (pp : p.Prime) (hp : 7 ≤ p) (he : 0 < e) :
    ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ e)) 1 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ e := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have odd := Nat.odd_iff.1 (pp.odd_of_ne_two (by omega))
  have lift := per_lift p (s+1) (by omega)
  simp only [Nat.add_sub_cancel] at lift
  have aux (d : ℕ) (hd : 0 < d) (hle : 2 * d ≤ p + 1) (hdiv : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ 4 * d) :
      ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ (s + 1))) 1 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * p ^ (s+1) := by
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
    ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod m) 1 1)) ∣ 4 * u ∧ 7 * u ≤ 4 * m ∧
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
    ∃ u : ℕ, 0 < u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p ^ e)) 1 1)) ∣ 4*u ∧ 3*u ≤ 2*p^e := by
  by_cases hp3 : p = 3
  · subst p
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have d3 : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 3) 1 1)) ∣ 8 := (per_dvd_iff _ _).2 (by decide)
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
    (da : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod a) 1 1)) ∣ 4*u) (db : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod b) 1 1)) ∣ 4*v) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (a*b)) 1 1)) ∣ 4*(u*v) := by
  rw [per_coprime cop]
  exact Nat.lcm_dvd (da.trans ⟨v, by ring⟩) (db.trans ⟨u, by ring⟩)

end A214788

namespace A214788
open QuadraticAlgebra

lemma shifted (m T : ℕ) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod m) 1 1)) ∣ T) (a : ℤ) :
    (Int.fib (a+T) : ZMod m)=(Int.fib a : ZMod m) := by
  obtain ⟨h0,h1⟩ := (per_dvd_iff _ _).1 ret
  have iz : (Int.fib (T : ℤ) : ZMod m)=0 := by simpa using h0
  have io : (Int.fib ((T : ℤ)+1) : ZMod m)=1 := by
    rw [show (T : ℤ)+1=((T+1 : ℕ) : ℤ) by simp,Int.fib_natCast,Int.cast_natCast]
    exact h1
  rw [Int.fib_add]
  simp only [Int.cast_add,Int.cast_mul,iz,io,mul_zero,mul_one,zero_add]

lemma transfer {n i j : ℕ} (hit : n ∣ Nat.fib j+5) (same : (Nat.fib i : ZMod n)=(Nat.fib j : ZMod n)) :
    n ∣ Nat.fib i+5 := by
  have h := (ZMod.natCast_eq_zero_iff _ n).2 hit
  apply (ZMod.natCast_eq_zero_iff _ n).1
  push_cast at h ⊢
  rwa [same]

lemma period_lower {n T : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (pos : 0<T) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ T) :
    n-4<T := by
  by_contra! le
  have hit := endpoint big h
  by_cases eq : n-4=T
  · rw [eq] at hit
    obtain ⟨zero,_⟩ := (per_dvd_iff n T).1 ret
    have z := (ZMod.natCast_eq_zero_iff _ n).2 hit
    push_cast at z
    rw [zero,zero_add] at z
    have d : n ∣ 5 := (ZMod.natCast_eq_zero_iff 5 n).1 (by simpa using z)
    have := Nat.le_of_dvd (by decide : 0<5) d
    omega
  have perF := shifted n T ret ((n-4-T : ℕ) : ℤ)
  have eqIdx : ((n-4-T : ℕ) : ℤ)+T=((n-4 : ℕ) : ℤ) := by omega
  rw [eqIdx] at perF
  exact no_earlier h (by omega : 0<n-4-T) (by omega) (transfer hit (by simpa using perF.symm))

/-- At an odd modulus the first-hit index is odd. Reflection gives a
second hit at T-(n-4), and forces the period to be at least 2(n-4). -/
lemma odd_period_lower {n T : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n)
    (pos : 0<T) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ T) : 2*(n-4)≤T := by
  have gt := period_lower big h pos ret
  by_contra! small
  have eq := shifted n T ret (-((n-4 : ℕ) : ℤ))
  have idx : -((n-4 : ℕ) : ℤ)+T=((T-(n-4) : ℕ) : ℤ) := by omega
  have ev : Even (n-4+1) := by obtain ⟨k,eq⟩ := od; exact ⟨k-1,by omega⟩
  rw [idx,Int.fib_neg_natCast,ev.neg_one_pow,one_mul] at eq
  exact no_earlier h (by omega : 0<T-(n-4)) (by omega) (transfer (endpoint big h) (by simpa using eq))

end A214788

namespace A214788

theorem residue_obstruction {n m T a : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (hm : m ∣ n)
    (perF : Function.Periodic (fun j => Nat.fib j % m) T) (ha : (n-4)%T=a)
    (bad : (Nat.fib a % m + 5 % m) % m ≠ 0) : False := by
  have d := Nat.dvd_iff_mod_eq_zero.mp (hm.trans (endpoint big h))
  rw [Nat.add_mod,←perF.map_mod_nat (n-4),ha] at d
  exact bad d

lemma exclude_5 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 5 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=5) (t:=20) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (5*j-4)%20=(5*(j%4)+20-4)%20 := by omega
  apply residue_obstruction big h (dvd_mul_right 5 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((5*q.val+20-4)%20)%5+5%5)%5≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma exclude_11 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 11 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=11) (t:=10) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (11*j-4)%10=(11*(j%10)+10-4)%10 := by omega
  apply residue_obstruction big h (dvd_mul_right 11 j) cyc eq
  have tab : ∀ q : Fin 10, (Nat.fib ((11*q.val+10-4)%10)%11+5%11)%11≠0 := by decide +kernel
  exact tab ⟨j%10,Nat.mod_lt _ (by decide)⟩

lemma exclude_12 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 12 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=12) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (12*j-4)%24=(12*(j%2)+24-4)%24 := by omega
  apply residue_obstruction big h (dvd_mul_right 12 j) cyc eq
  have tab : ∀ q : Fin 2, (Nat.fib ((12*q.val+24-4)%24)%12+5%12)%12≠0 := by decide +kernel
  exact tab ⟨j%2,Nat.mod_lt _ (by decide)⟩

lemma exclude_16 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 16 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=16) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (16*j-4)%24=(16*(j%3)+24-4)%24 := by omega
  apply residue_obstruction big h (dvd_mul_right 16 j) cyc eq
  have tab : ∀ q : Fin 3, (Nat.fib ((16*q.val+24-4)%24)%16+5%16)%16≠0 := by decide +kernel
  exact tab ⟨j%3,Nat.mod_lt _ (by decide)⟩

lemma exclude_18 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 18 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=18) (t:=24) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (18*j-4)%24=(18*(j%4)+24-4)%24 := by omega
  apply residue_obstruction big h (dvd_mul_right 18 j) cyc eq
  have tab : ∀ q : Fin 4, (Nat.fib ((18*q.val+24-4)%24)%18+5%18)%18≠0 := by decide +kernel
  exact tab ⟨j%4,Nat.mod_lt _ (by decide)⟩

lemma exclude_49 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 49 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=49) (t:=112) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (49*j-4)%112=(49*(j%16)+112-4)%112 := by omega
  apply residue_obstruction big h (dvd_mul_right 49 j) cyc eq
  have tab : ∀ q : Fin 16, (Nat.fib ((49*q.val+112-4)%112)%49+5%49)%49≠0 := by decide +kernel
  exact tab ⟨j%16,Nat.mod_lt _ (by decide)⟩

lemma exclude_81 {n : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) : ¬ 81 ∣ n := by
  rintro ⟨j,rfl⟩
  have cyc := period_fib (m:=81) (t:=216) (by norm_num [Nat.ModEq]) (by norm_num [Nat.ModEq])
  have eq : (81*j-4)%216=(81*(j%8)+216-4)%216 := by omega
  apply residue_obstruction big h (dvd_mul_right 81 j) cyc eq
  have tab : ∀ q : Fin 8, (Nat.fib ((81*q.val+216-4)%216)%81+5%81)%81≠0 := by decide +kernel
  exact tab ⟨j%8,Nat.mod_lt _ (by decide)⟩

end A214788

namespace A214788
open QuadraticAlgebra

lemma root_separation {p e : ℕ} (pp : p.Prime) (he : 0 < e) (hne : p ≠ 11)
    (x : ZMod (p ^ e)) (hx : (x - 8) * (x + 3) = 0) : x = 8 ∨ x = -3 := by
  let _ : NeZero (p ^ e) := ⟨pow_ne_zero _ pp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p he.ne') (ZMod p)
  have nz (z : ZMod (p ^ e)) (hz : f z ≠ 0) : IsUnit z := by
    rw [← ZMod.natCast_zmod_val z]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow pp he).2
    intro d
    apply hz
    rw [← ZMod.natCast_zmod_val z, map_natCast, ZMod.natCast_eq_zero_iff]
    exact d
  by_cases h1 : f (x - 8) = 0
  · have h2 : f (x + 3) ≠ 0 := by
      intro h2
      rw [map_sub, map_ofNat] at h1
      rw [map_add, map_ofNat] at h2
      have c : (11 : ZMod p) = 0 := by linear_combination h2 - h1
      have d : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp c
      exact hne (((Nat.dvd_prime (by decide : Nat.Prime 11)).1 d).resolve_left pp.ne_one)
    left
    exact sub_eq_zero.mp ((nz _ h2).mul_right_cancel (by simpa using hx))
  · right
    have c : x + 3 = 0 := (nz _ h1).mul_left_cancel (by simpa using hx)
    linear_combination c

lemma local_branches {n p e : ℕ} (big : 10≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n)
    (pp : p.Prime) (ep : 0<e) (ne : p≠11) (d : p^e ∣ n) :
    (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ 2*(n+1) ∨ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ 2*(n-9) := by
  let M := p^e
  let x := (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n-4)
  have fiz : x.im = -5 := by
    have dz := (ZMod.natCast_eq_zero_iff _ _).2 (d.trans (endpoint (by omega) h))
    push_cast at dz
    simp only [x,w_pow]
    linear_combination dz
  have nw : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1)).norm = -1 := by norm_num [norm_def,QuadraticAlgebra.omega]
  have odd : Odd (n-4) := by obtain ⟨k,hk⟩ := od; exact ⟨k-2,by omega⟩
  have nn : x.norm = -1 := by change ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n-4)).norm = -1; rw [map_pow,nw,odd.neg_one_pow]
  rw [norm_def,fiz] at nn
  have prod : (x.re-8)*(x.re+3)=0 := by linear_combination nn
  rcases root_separation pp ep ne x.re prod with v|v
  · left
    have xv : x=⟨8,-5⟩ := by ext <;> assumption
    have ew : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n+1) = -1 := by
      rw [show n+1=n-4+5 by omega,pow_add]
      change x*QuadraticAlgebra.omega^5 = -1
      rw [xv,w_pow]
      ext <;> norm_num [re_mul,im_mul]
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,ew,neg_one_sq]
  · right
    have xv : x= -(QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^5 := by rw [w_pow]; ext <;> norm_num [v,fiz]
    have unit : IsUnit (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1)) := isUnit_iff_exists_inv.mpr ⟨QuadraticAlgebra.omega-1,w_mul_inv⟩
    have ew : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod M) 1 1))^(n-9) = -1 := (unit.pow 5).mul_right_cancel (by
      rw [←pow_add,neg_one_mul,show n-9+5=n-4 by omega]; exact xv)
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm,pow_mul,ew,neg_one_sq]

lemma no_lift {n p e : ℕ} (big : 10≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n)
    (pp : p.Prime) (ep : 0<e) (p2 : p≠2) (p3 : p≠3) (p11 : p≠11) (d : p^e ∣ n) :
    (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) := by
  have pn := (dvd_pow_self _ ep.ne').trans d
  have cop : p.Coprime ((orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1))) := by
    apply pp.coprime_iff_not_dvd.mpr
    intro bad
    rcases local_branches big h od pp ep p11 d with plus|minus
    · rcases pp.dvd_mul.mp (bad.trans plus) with two|one
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two)
      · exact pp.not_dvd_one ((Nat.dvd_add_right pn).mp one)
    · rcases pp.dvd_mul.mp (bad.trans minus) with two|nine
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp two)
      · have div : p ∣ 9 := by
          have v := Nat.dvd_sub pn nine
          rwa [show n-(n-9)=9 by omega] at v
        have div3 : p ∣ 3 := pp.dvd_of_dvd_pow (show p ∣ 3^2 from div)
        exact p3 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp div3)
  exact (cop.symm.pow_right (e-1)).dvd_of_dvd_mul_right (per_lift p e ep)

end A214788

namespace A214788

lemma odd_quarters (n : ℕ) (large : 1<n) (od : Odd n) (noFive : ¬5 ∣ n) :
    ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ 4*u ∧ 3*u≤2*n ∧
      ((¬∃ p e : ℕ, p.Prime ∧ 0<e ∧ n=p^e) → 9*u≤4*n) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp ep =>
    have p2 : p≠2 := by
      rintro rfl
      have d := dvd_pow_self 2 ep.ne'
      have odd := Nat.odd_iff.mp od
      omega
    have p5 : p≠5 := fun eq => noFive (eq ▸ dvd_pow_self p ep.ne')
    obtain ⟨u,hu,du,bu⟩ := broad_quarter pp p2 p5 ep
    exact ⟨u,hu,du,bu,fun no => (no ⟨p,e,pp,ep,rfl⟩).elim⟩
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u,hu,du,bu,_⟩ := ia ha (Nat.odd_mul.mp od).1 (fun d => noFive (d.trans (dvd_mul_right _ _)))
    obtain ⟨v,hv,dv,bv,_⟩ := ib hb (Nat.odd_mul.mp od).2 (fun d => noFive (d.trans (dvd_mul_left _ _)))
    have bound := Nat.mul_le_mul bu bv
    have strong : 9*(u*v)≤4*(a*b) := by nlinarith only [bound]
    exact ⟨u*v,by positivity,compound_return cop du dv,by omega,fun _ => strong⟩

lemma odd_large_prime {n : ℕ} (big : 36<n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (od : Odd n) : n.Prime := by
  by_cases power : ∃ p e : ℕ, p.Prime ∧ 0<e ∧ n=p^e
  · obtain ⟨p,e,pp,ep,rfl⟩ := power
    by_cases one : e=1
    · simpa [one] using pp
    have d := dvd_pow_self p ep.ne'
    have p2 : p≠2 := by rintro rfl; have odd := Nat.odd_iff.mp od; omega
    have p3 : p≠3 := by
      rintro rfl
      have hi : e≤3 := by
        by_contra! high
        exact exclude_81 (by omega) h (show 3^4 ∣ 3^e from pow_dvd_pow _ high)
      have upper := Nat.pow_le_pow_right (by decide : 0<3) hi
      omega
    have p5 : p≠5 := fun eq => exclude_5 (by omega) h (eq ▸ d)
    have p11 : p≠11 := fun eq => exclude_11 (by omega) h (eq ▸ d)
    have pbig : 5<p := by
      have lb := pp.two_le
      by_contra! small
      interval_cases p <;> contradiction
    have lift := no_lift (by omega) h od pp ep p2 p3 p11 (dvd_refl _)
    have square := Nat.pow_le_pow_right pp.pos (by omega : 2≤e)
    have gap : p+5<p^2 := by nlinarith [Nat.mul_le_mul_left p (by omega : 6≤p)]
    rcases prime_period_bound p pp pbig with a|b
    · have lt := odd_period_lower (by omega) h od (by omega : 0<p-1) (lift.trans a)
      omega
    · have lt := odd_period_lower (by omega) h od (by omega : 0<2*(p+1)) (lift.trans b)
      omega
  · obtain ⟨u,hu,du,_,bu⟩ := odd_quarters n (by omega) od (exclude_5 (by omega) h)
    have bound := bu power
    have lt := odd_period_lower (by omega) h od (by omega : 0<4*u) du
    omega

lemma odd_term_prime {n : ℕ} (hn : 1≤n) (eq : (n : ℤ)-3=OMA.S_oeis_a214788.b n) (od : Odd n) : n.Prime := by
  by_cases big : 36<n
  · exact odd_large_prime big (least_of_entry (by omega) eq) od
  have nonneg : 0 ≤ (OMA.S_oeis_a214788.b n : ℤ) := by positivity
  have small : n≤36 := by omega
  by_cases low : n<6
  · interval_cases n <;> first | decide | omega | contradiction
  have h := least_of_entry (by omega) eq
  have finalHit := endpoint (by omega) h
  have v : ∀ k : Fin 37, 6≤k.val → Odd k.val → k.val ∣ Nat.fib (k.val-4)+5 → k.val.Prime := by decide +kernel
  exact v ⟨n,by omega⟩ (show 6≤n by omega) od finalHit

end A214788

namespace A214788

theorem peel_least_prime (n : ℕ) (big : 1<n) :
    ∃ p e m : ℕ, p.Prime ∧ 0<e ∧ 0 < m ∧ p^e*m=n ∧ p.Coprime m ∧
      ∀ q : ℕ, q.Prime → q ∣ m → p<q := by
  let p := n.minFac
  let e := n.factorization p
  let m := n/p^e
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd n
  have ep : 0<e := pp.factorization_pos_of_dvd (by omega) pd
  have mp : 0 < m := Nat.ordCompl_pos p (by omega)
  have split : p^e*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have cop : p.Coprime m := Nat.coprime_ordCompl pp (by omega)
  refine ⟨p,e,m,pp,ep,mp,split,cop,?_⟩
  intro q qq qd
  have qn := qd.trans (show m ∣ n from split ▸ dvd_mul_left _ _)
  have le : p≤q := Nat.minFac_le_of_dvd qq.two_le qn
  exact lt_of_le_of_ne le (fun eq => pp.coprime_iff_not_dvd.mp cop (eq ▸ qd))

/-- A lower bound k for the prime factors sharpens the usual common-period bound. -/
theorem weighted_power {k p e : ℕ} (kl : 7≤k) (pk : k≤p) (pp : p.Prime) (ep : 0<e) :
    ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ 4*u ∧ 2*k*u≤(k+1)*p^e := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have ppos := pp.pos
  have lift := per_lift p (s+1) (by omega)
  simp only [Nat.add_sub_cancel] at lift
  have aux (d : ℕ) (dp : 0<d) (cap : 2*d≤p+1) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ 4*d) :
      ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^(s+1))) 1 1)) ∣ 4*u ∧ 2*k*u≤(k+1)*p^(s+1) := by
    refine ⟨d*p^s,by positivity,?_,?_⟩
    · simpa only [mul_assoc] using lift.trans (Nat.mul_dvd_mul ret (dvd_refl (p^s)))
    · have bound : 2*k*d≤(k+1)*p := by nlinarith only [Nat.mul_le_mul_left k cap,pk]
      calc 2*k*(d*p^s) = (2*k*d)*p^s := by ring
           _ ≤ ((k+1)*p)*p^s := Nat.mul_le_mul_right _ bound
           _ = (k+1)*p^(s+1) := by ring
  rcases prime_period_bound p pp (by omega) with split|inert
  · have eq : 4*((p-1)/2)=(p-1)*2 := by omega
    exact aux _ (by omega) (by omega) (eq ▸ split.trans (dvd_mul_right _ _))
  · have eq : 4*((p+1)/2)=2*(p+1) := by omega
    exact aux _ (by omega) (by omega) (eq ▸ inert)

theorem weighted_all (k n : ℕ) (lb : 7≤k) (big : 1<n)
    (good : ∀ p : ℕ, p.Prime → p ∣ n → k≤p) :
    ∃ u : ℕ, 0<u ∧ (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod n) 1 1)) ∣ 4*u ∧ 2*k*u≤(k+1)*n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => omega
  | prime_pow p e pp he => exact weighted_power lb (good p pp (dvd_pow_self p he.ne')) pp he
  | coprime a b ha hb cop ia ib =>
    obtain ⟨u,up,du,bu⟩ := ia ha (fun p pp pd => good p pp (pd.trans (dvd_mul_right _ _)))
    obtain ⟨v,vp,dv,bv,_⟩ := large_prime_factor_bound b hb
      (fun p pp pd => lb.trans (good p pp (pd.trans (dvd_mul_left _ _))))
    have vb : v≤b := by omega
    exact ⟨u*v,by positivity,compound_return cop du dv,by
      nlinarith only [Nat.mul_le_mul bu vb]⟩

end A214788

namespace A214788
open QuadraticAlgebra

lemma fixed_frobenius {p e c : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (size : 6≤c*p^e) (h : IsLeast (({k : ℕ | 2≤k ∧ (c*p^e) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*p^e-3)) :
    (((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(p^e)=QuadraticAlgebra.omega) ∧ ((((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^c)*(QuadraticAlgebra.omega-1)^4).im+5)=0) ∨
    (((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(p^e)=1-QuadraticAlgebra.omega) ∧ ((((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^c)*(QuadraticAlgebra.omega-1)^4).im+5)=0) := by
  have d := ((dvd_pow_self p ep.ne').trans (dvd_mul_left (p^e) c)).trans (endpoint size h)
  have dz := (ZMod.natCast_eq_zero_iff _ p).2 d
  push_cast at dz
  have endval : (((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(c*p^e-4)).im)+5=0 := by simpa only [w_pow] using dz
  have calcstate : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^(c*p^e-4)=(QuadraticAlgebra.omega^(p^e))^c*(QuadraticAlgebra.omega-1)^4 := by
    rw [←pow_mul,Nat.mul_comm (p^e) c,show c*p^e=c*p^e-4+4 by omega,pow_add,mul_assoc,←mul_pow,w_mul_inv]
    simp
  rw [calcstate] at endval
  rcases frobenius_iterate pp big e with split|inert
  · exact Or.inl ⟨split,by rwa [split] at endval⟩
  · exact Or.inr ⟨inert,by rwa [inert] at endval⟩

lemma one_odd_prime {c p e : ℕ} (coeff : c=2 ∨ c=4 ∨ c=6 ∨ c=8)
    (pp : p.Prime) (big : 5<p) (ep : 0<e) (size : 6≤c*p^e)
    (h : IsLeast (({k : ℕ | 2≤k ∧ (c*p^e) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*p^e-3)) : False := by
  have value := fixed_frobenius pp big ep size h
  have bad {a : ℕ} (pos : 0<a) (small : a<p) (z : (a : ZMod p)=0) : False :=
    (not_lt_of_ge (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff a p).1 z))) small
  rcases coeff with rfl|rfl|rfl|rfl
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^2*(QuadraticAlgebra.omega-1)^4).im + 5 = (4 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      exact bad (a:=4) (by decide) (by omega) (by simpa using v)
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^2*(QuadraticAlgebra.omega-1)^4).im + 5 = (-3 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (3 : ZMod p)=0 := by linear_combination -val
      exact bad (a:=3) (by decide) (by omega) (by simpa using v)
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^4*(QuadraticAlgebra.omega-1)^4).im + 5 = (5 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      exact bad (a:=5) (by decide) (by omega) (by simpa using v)
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^4*(QuadraticAlgebra.omega-1)^4).im + 5 = (-16 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (16 : ZMod p)=0 := by linear_combination -val
      have dv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp (by simpa using v)
      change p ∣ 2*2*2*2 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2)] at dv
      omega
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^6*(QuadraticAlgebra.omega-1)^4).im + 5 = (6 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      have dv : p ∣ 6 := (ZMod.natCast_eq_zero_iff 6 p).mp (by simpa using v)
      change p ∣ 2*3 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3)] at dv
      omega
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^6*(QuadraticAlgebra.omega-1)^4).im + 5 = (-50 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (50 : ZMod p)=0 := by linear_combination -val
      have dv : p ∣ 50 := (ZMod.natCast_eq_zero_iff 50 p).mp (by simpa using v)
      change p ∣ 2*5*5 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2),Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)] at dv
      omega
  · rcases value with ⟨_,val⟩|⟨inert,val⟩
    · have eval : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^8*(QuadraticAlgebra.omega-1)^4).im + 5 = (8 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v := val
      have dv : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using v)
      change p ∣ 2*2*2 at dv
      simp only [pp.dvd_mul,Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2)] at dv
      omega
    · have eval : ((1-QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^8*(QuadraticAlgebra.omega-1)^4).im + 5 = (-139 : ZMod p) := by
        norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
      rw [eval] at val
      have v : (139 : ZMod p)=0 := by linear_combination -val
      have dv : p ∣ 139 := (ZMod.natCast_eq_zero_iff 139 p).mp (by simpa using v)
      have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 139)).mp dv
      subst p
      have split : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 139) 1 1))^139=QuadraticAlgebra.omega := by decide +kernel
      have ret (a : ℕ) : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 139) 1 1))^(139^a)=QuadraticAlgebra.omega := by
        induction a with
        | zero => simp
        | succ a ih => rw [pow_succ,pow_mul,ih,split]
      rw [ret] at inert
      exact (by decide : ¬ (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 139) 1 1))=1-QuadraticAlgebra.omega) inert

end A214788

namespace A214788

lemma separate_even {n : ℕ} (size : 10≤n) (ev : Even n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) :
    ∃ c r : ℕ, (c=2 ∨ c=4 ∨ c=6 ∨ c=8) ∧ n=c*r ∧ 1<r ∧ c.Coprime r ∧
      (∀ p : ℕ, p.Prime → p ∣ r → 7≤p) ∧ ¬11 ∣ r := by
  have five := exclude_5 (by omega) h
  have eleven := exclude_11 (by omega) h
  have twelve := exclude_12 (by omega) h
  have sixteen := exclude_16 (by omega) h
  have eighteen := exclude_18 (by omega) h
  have evenDiv := even_iff_two_dvd.mp ev
  have parts : ∃ c r : ℕ, (c=2 ∨ c=4 ∨ c=6 ∨ c=8) ∧ n=c*r ∧ ¬2 ∣ r ∧ ¬3 ∣ r := by
    by_cases eight : 8 ∣ n
    · obtain ⟨r,rfl⟩ := eight
      exact ⟨8,r,by simp,rfl,by omega,by omega⟩
    by_cases four : 4 ∣ n
    · obtain ⟨r,rfl⟩ := four
      exact ⟨4,r,by simp,rfl,by omega,by omega⟩
    by_cases six : 6 ∣ n
    · obtain ⟨r,rfl⟩ := six
      exact ⟨6,r,by simp,rfl,by omega,by omega⟩
    obtain ⟨r,rfl⟩ := evenDiv
    exact ⟨2,r,by simp,rfl,by omega,by omega⟩
  obtain ⟨c,r,base,rfl,two,three⟩ := parts
  have cp2 := Nat.prime_two.coprime_iff_not_dvd.mpr two
  have cp3 := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mpr three
  have rc : c.Coprime r := by
    rcases base with rfl|rfl|rfl|rfl
    · exact cp2
    · exact cp2.pow_left 2
    · exact cp2.mul_left cp3
    · exact cp2.pow_left 3
  refine ⟨c,r,base,rfl,?_,rc,?_,fun d => eleven (d.trans (dvd_mul_left _ _))⟩
  · rcases base with rfl|rfl|rfl|rfl <;> omega
  · intro p pp pd
    have p5 : ¬5 ∣ r := fun d => five (d.trans (dvd_mul_left _ _))
    have pl := pp.two_le
    by_contra! low
    interval_cases p <;> contradiction

lemma period_even_factor {c r u : ℕ} (base : c=2 ∨ c=4 ∨ c=6 ∨ c=8) (cop : c.Coprime r)
    (du : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod r) 1 1)) ∣ 4*u) : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (c*r)) 1 1)) ∣ (if c=6 then 24 else 12)*u := by
  have pc : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod c) 1 1)) ∣ (if c=6 then 24 else 12) := by
    rcases base with rfl|rfl|rfl|rfl <;> exact (per_dvd_iff _ _).2 (by decide)
  rw [per_coprime cop]
  apply Nat.lcm_dvd (pc.trans (dvd_mul_right _ _))
  by_cases six : c=6
  · rw [if_pos six]; exact du.trans ⟨6,by ring⟩
  · rw [if_neg six]; exact du.trans ⟨3,by ring⟩

lemma two_bases {c r p e q f : ℕ} (sz : 10≤c*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (c*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*r-3))
    (base : c=2 ∨ c=4 ∨ c=6 ∨ c=8) (cop : c.Coprime r)
    (pp : p.Prime) (qp : q.Prime) (p7 : 7≤p) (q13 : 13≤q) (ep : 0<e) (fp : 0<f)
    (copP : p.Coprime q) (eq : p^e*q^f=r) : c=2 ∨ c=6 := by
  obtain ⟨u,up,du,bu⟩ := weighted_power (k:=7) (by decide) p7 pp ep
  obtain ⟨v,vp,dv,bv⟩ := weighted_power (k:=13) (by decide) q13 qp fp
  have common := eq ▸ compound_return ((copP.pow_left e).pow_right f) du dv
  have buv := Nat.mul_le_mul bu bv
  have psize : p≤p^e := Nat.le_self_pow ep.ne' _
  have qsize : q≤q^f := Nat.le_self_pow fp.ne' _
  have rsize : 91≤r := eq ▸ (show 7*13≤p^e*q^f from Nat.mul_le_mul (p7.trans psize) (q13.trans qsize))
  have est : 364*(u*v)≤112*r := by rw [←eq]; nlinarith only [buv]
  have ret := period_even_factor base cop common
  rcases base with rfl|rfl|rfl|rfl
  · exact Or.inl rfl
  · norm_num at ret
    have low := period_lower (by omega) h (by positivity) ret
    omega
  · exact Or.inr rfl
  · norm_num at ret
    have low := period_lower (by omega) h (by positivity) ret
    omega

lemma three_bases {c r p e q f s : ℕ} (sz : 10≤c*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (c*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (c*r-3))
    (base : c=2 ∨ c=4 ∨ c=6 ∨ c=8) (cop : c.Coprime r)
    (pp : p.Prime) (qp : q.Prime) (p7 : 7≤p) (q13 : 13≤q) (ep : 0<e) (fp : 0<f)
    (sb : 1<s) (large : ∀ l : ℕ, l.Prime → l ∣ s → 17≤l)
    (cp : p.Coprime (q^f*s)) (cq : q.Coprime s) (eq : p^e*(q^f*s)=r) : False := by
  obtain ⟨u,up,du,bu⟩ := weighted_power (k:=7) (by decide) p7 pp ep
  obtain ⟨v,vp,dv,bv⟩ := weighted_power (k:=13) (by decide) q13 qp fp
  obtain ⟨w,wp,dw,bw⟩ := weighted_all 17 s (by decide) sb large
  have common := eq ▸ compound_return (cp.pow_left e) du (compound_return (cq.pow_left f) dv dw)
  have est := Nat.mul_le_mul bu (Nat.mul_le_mul bv bw)
  have weighted : 12376*(u*(v*w))≤2016*r := by rw [←eq]; nlinarith only [est]
  have psize := Nat.le_self_pow ep.ne' p
  have qsize := Nat.le_self_pow fp.ne' q
  have rsize : 182≤r := eq ▸ (show 7*(13*2)≤p^e*(q^f*s) from
    Nat.mul_le_mul (p7.trans psize) (Nat.mul_le_mul (q13.trans qsize) sb))
  have ret := period_even_factor base cop common
  rcases base with rfl|rfl|rfl|rfl <;>
    norm_num at ret <;>
    have low := period_lower (by omega) h (by positivity) ret <;> omega

end A214788

namespace A214788

/-- All even exceptions larger than eight have an even cofactor of 2 or 6
and exactly two distinct prime bases greater than five. -/
lemma remaining_even {n : ℕ} (hn : 1≤n) (eq : (n : ℤ)-3=OMA.S_oeis_a214788.b n)
    (ev : Even n) (ne : n≠8) :
    ∃ c p q e f : ℕ, (c=2 ∨ c=6) ∧ p.Prime ∧ q.Prime ∧ 7≤p ∧ 13≤q ∧ p<q ∧
      p≠11 ∧ 0<e ∧ 0<f ∧ (p=7 → e=1) ∧ n=c*(p^e*q^f) := by
  have big : 10≤n := by
    by_contra! small
    have nonneg : 0 ≤ (OMA.S_oeis_a214788.b n : ℤ) := by positivity
    have parity := Nat.even_iff.mp ev
    have notOne : OMA.S_oeis_a214788.b n≠1 := by
      classical
      unfold OMA.S_oeis_a214788.b
      split
      next hit => have low := (Nat.find_spec hit).1; omega
      next => decide
    have n6 : n≠6 := by
      rintro rfl
      have first := least_of_entry (n:=6) (by decide) eq
      have low := first.2 (show 2 ∈ ({k : ℕ | 2≤k ∧ 6 ∣ Nat.fib (k-1)+5} : Set ℕ) from ⟨by decide,by decide⟩)
      omega
    omega
  have h := least_of_entry (by omega) eq
  obtain ⟨c,r,base,rfl,rb,cop,good,not11⟩ := separate_even big ev h
  obtain ⟨p,e,t,pp,ep,tp,peel,cp,least⟩ := peel_least_prime r rb
  have pd : p ∣ r := (dvd_pow_self _ ep.ne').trans (peel ▸ dvd_mul_right _ _)
  have pb := good p pp pd
  have p11 : p≠11 := fun v => not11 (v ▸ pd)
  have tb : 1<t := by
    by_contra! small
    obtain rfl : t=1 := by omega
    simp only [mul_one] at peel
    rw [←peel] at h big
    exact one_odd_prime base pp (by omega) ep (by omega) h
  obtain ⟨q,f,s,qp,fp,sp,cut,cq,minQ⟩ := peel_least_prime t tb
  have qd : q ∣ t := (dvd_pow_self _ fp.ne').trans (cut ▸ dvd_mul_right _ _)
  have pq := least q qp qd
  have tr : t ∣ r := peel ▸ dvd_mul_left _ _
  have q11 : q≠11 := fun v => not11 (v ▸ qd.trans tr)
  have qb : 13≤q := by
    by_contra! low
    interval_cases q <;> first | contradiction | omega
  have p7e : p=7 → e=1 := by
    rintro rfl
    by_contra ne
    have div : 49 ∣ 7^e := pow_dvd_pow _ (by omega : 2≤e)
    exact exclude_49 (by omega) h (div.trans ((peel ▸ dvd_mul_right _ _).trans (dvd_mul_left _ _)))
  by_cases last : s=1
  · subst s
    simp only [mul_one] at cut
    rw [←cut] at peel
    have co := pp.coprime_iff_not_dvd.mpr (fun d => (Nat.prime_dvd_prime_iff_eq pp qp).mp d |> (ne_of_lt pq))
    have cform := two_bases big h base cop pp qp pb qb ep fp co peel
    exact ⟨c,p,q,e,f,cform,pp,qp,pb,qb,pq,p11,ep,fp,p7e,by rw [peel]⟩
  · have sb : 1<s := by omega
    have large (l : ℕ) (lp : l.Prime) (ld : l ∣ s) : 17≤l := by
      have lt := minQ l lp ld
      by_contra! low
      interval_cases l <;> first | contradiction | omega
    rw [←cut] at cp peel
    exact (three_bases big h base cop pp qp pb qb ep fp sb large cp cq peel).elim

end A214788

namespace A214788
open QuadraticAlgebra

/-- At an even index the norm is 1. With Fibonacci coordinate -5 the
discriminant of the corresponding quadratic equation is 129. -/
lemma even_square {n d : ℕ} (big : 6≤n) (h : IsLeast (({k : ℕ | 2≤k ∧ n ∣ Nat.fib (k-1)+5} : Set ℕ)) (n-3)) (ev : Even n) (dn : d ∣ n) :
    ∃ z : ZMod d, z^2=129 := by
  let x := (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod d) 1 1))^(n-4)
  have hit := (ZMod.natCast_eq_zero_iff _ d).2 (dn.trans (endpoint big h))
  push_cast at hit
  have imag : x.im = -5 := by simp only [x,w_pow]; linear_combination hit
  have nw : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod d) 1 1)).norm = -1 := by norm_num [norm_def,QuadraticAlgebra.omega]
  have parity : Even (n-4) := by obtain ⟨a,ha⟩ := ev; exact ⟨a-2,by omega⟩
  have norm : x.norm=1 := by change ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod d) 1 1))^(n-4)).norm=1; rw [map_pow,nw,parity.neg_one_pow]
  rw [norm_def,imag] at norm
  refine ⟨2*x.re-5,?_⟩
  linear_combination 4*norm

lemma prime_sizes {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (lo : 7≤p) (lt : p<q) (p11 : p≠11)
    (sp : ∃ z : ZMod p, z^2=129) (sq : ∃ z : ZMod q, z^2=129) : 13≤p ∧ 29≤q := by
  have p13 : 13≤p := by
    by_contra! small
    interval_cases p <;> contradiction
  refine ⟨p13,?_⟩
  by_contra! small
  have lb : 14≤q := by omega
  interval_cases q <;> contradiction

lemma conjugate_power {R : Type} [CommRing R] (j : ℕ) :
    (1-(QuadraticAlgebra.omega : QuadraticAlgebra R 1 1))^j = ⟨(Nat.fib (j+1) : R),-(Nat.fib j : R)⟩ := by
  induction j with
  | zero => ext <;> simp
  | succ j ih =>
    rw [pow_succ,ih]
    ext <;> simp [QuadraticAlgebra.omega,re_mul,im_mul,Nat.fib_add_two] <;> ring

/-- Each prime base tests the cofactor obtained after removing its entire
chosen prime power, with one congruence for each Frobenius image. -/
lemma cofactor_congruence {a p e : ℕ} (pp : p.Prime) (big : 5<p) (ep : 0<e)
    (ab : 4≤a) (sz : 6≤a*p^e) (h : IsLeast (({k : ℕ | 2≤k ∧ (a*p^e) ∣ Nat.fib (k-1)+5} : Set ℕ)) (a*p^e-3)) :
    p ∣ Nat.fib (a-4)+5 ∨ Nat.fib (a+4) ≡ 5 [MOD p] := by
  have hv := fixed_frobenius pp big ep sz h
  rcases hv with ⟨_,v⟩|⟨_,v⟩
  · left
    have red : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))^a*(QuadraticAlgebra.omega-1)^4=QuadraticAlgebra.omega^(a-4) := by
      conv_lhs => rw [show a=a-4+4 by omega,pow_add,mul_assoc,←mul_pow,w_mul_inv]; simp
    rw [red,w_pow] at v
    exact (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact v)
  · right
    have red : (1-(QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1)))^a*(QuadraticAlgebra.omega-1)^4=(1-QuadraticAlgebra.omega)^(a+4) := by
      rw [pow_add,show (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod p) 1 1))-1= -(1-QuadraticAlgebra.omega) by ring]; ring
    rw [red,conjugate_power] at v
    apply (ZMod.natCast_eq_natCast_iff _ _ p).1
    push_cast
    dsimp at v
    linear_combination -v

end A214788

namespace A214788

/-- The small factor also constrains the product of the two odd prime powers. -/
lemma base_two_mod {r : ℕ} (notThree : ¬3 ∣ r) (big : 6≤2*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (2*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (2*r-3)) :
    r%3=1 := by
  by_contra bad
  have val : r%3=2 := by omega
  exact residue_obstruction big h (dvd_mul_right _ _) (period_fib (m:=2) (t:=3) (by decide) (by decide))
    (show (2*r-4)%3=0 by omega) (by decide)

lemma base_six_mod {r : ℕ} (big : 6≤6*r) (h : IsLeast (({k : ℕ | 2≤k ∧ (6*r) ∣ Nat.fib (k-1)+5} : Set ℕ)) (6*r-3)) : r%4=1 := by
  have cyc := period_fib (m:=6) (t:=24) (by decide) (by decide)
  have hd := (dvd_mul_right 6 r).trans (endpoint big h)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,←cyc.map_mod_nat (6*r-4)] at hd
  have eq : (6*r-4)%24=(6*(r%4)+20)%24 := by omega
  rw [eq] at hd
  have tab : ∀ i : Fin 4, (Nat.fib ((6*i.val+20)%24)%6+5%6)%6=0 → i.val=1 := by decide
  exact tab ⟨r%4,Nat.mod_lt _ (by decide)⟩ hd

lemma two_prime_routes {n : ℕ} (hn : 1≤n) (eq : (n : ℤ)-3=OMA.S_oeis_a214788.b n)
    (ev : Even n) (ne : n≠8) :
    ∃ c p q e f : ℕ, (c=2 ∨ c=6) ∧ p.Prime ∧ q.Prime ∧ 13≤p ∧ 29≤q ∧ p<q ∧ 0<e ∧ 0<f ∧
      n=c*(p^e*q^f) ∧ (∃ z : ZMod n, z^2=129) ∧
      (p ∣ Nat.fib (c*q^f-4)+5 ∨ Nat.fib (c*q^f+4) ≡ 5 [MOD p]) ∧
      (q ∣ Nat.fib (c*p^e-4)+5 ∨ Nat.fib (c*p^e+4) ≡ 5 [MOD q]) ∧
      (c=2 → (p^e*q^f)%3=1) ∧ (c=6 → (p^e*q^f)%4=1) := by
  obtain ⟨c,p,q,e,f,base,pp,qp,pl,ql,lt,not11,ep,fp,_,nr⟩ := remaining_even hn eq ev ne
  have cp : 2≤c := by rcases base with rfl|rfl <;> decide
  have pe := Nat.le_self_pow ep.ne' p
  have qf := Nat.le_self_pow fp.ne' q
  have sz : 6≤n := by
    rw [nr]; exact (show 6≤2*(7*13) by decide).trans (Nat.mul_le_mul cp (Nat.mul_le_mul (pl.trans pe) (ql.trans qf)))
  have h := least_of_entry sz eq
  have pd : p ∣ n := nr ▸ (dvd_pow_self p ep.ne').trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
  have qd : q ∣ n := nr ▸ (dvd_pow_self q fp.ne').trans ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  obtain ⟨p13,q29⟩ := prime_sizes pp qp pl lt not11 (even_square sz h ev pd) (even_square sz h ev qd)
  have ap : 4≤c*p^e := (show 4≤2*7 by decide).trans (Nat.mul_le_mul cp (pl.trans pe))
  have aq : 4≤c*q^f := (show 4≤2*13 by decide).trans (Nat.mul_le_mul cp (ql.trans qf))
  have swap : n=c*q^f*p^e := by rw [nr]; ring
  have assoc : n=c*p^e*q^f := by rw [nr]; ring
  refine ⟨c,p,q,e,f,base,pp,qp,p13,q29,lt,ep,fp,nr,even_square sz h ev (dvd_refl _),
    cofactor_congruence pp (by omega) ep aq (swap ▸ sz) (swap ▸ h),
    cofactor_congruence qp (by omega) fp ap (assoc ▸ sz) (assoc ▸ h),?_,?_⟩
  · rintro rfl
    apply base_two_mod _ (nr ▸ sz) (nr ▸ h)
    intro dv
    rcases Nat.prime_three.dvd_mul.mp dv with dp|dq
    · have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.prime_three.dvd_of_dvd_pow dp)
      omega
    · have e3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp (Nat.prime_three.dvd_of_dvd_pow dq)
      omega
  · rintro rfl
    exact base_six_mod (nr ▸ sz) (nr ▸ h)

end A214788

namespace A214788

/-- The Fibonacci endpoint quartic has no root on the complex unit circle. -/
theorem quartic_nonzero_at_unity {z : ℂ} {N : ℕ} (pos : 0<N) (h : z^N=1) :
    z^4+75*z^3-172*z^2+75*z+1 ≠ 0 := by
  intro zero
  have normpow : ‖z‖^N=1 := by simpa using congrArg (fun w : ℂ => ‖w‖) h
  have norm : ‖z‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg z) pos.ne').mp normpow
  have nz : z ≠ 0 := by intro e; simp [e] at norm
  have nc : z * starRingEnd ℂ z = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm]; norm_num
  let t : ℝ := 2*z.re
  have trace : z+starRingEnd ℂ z = (t:ℂ) := Complex.add_conj z
  have quad : ((t:ℂ)^2+75*(t:ℂ)-174)*z^2 = 0 := by
    rw [←trace]
    linear_combination zero + (2*z^2 + z*(starRingEnd ℂ z) + 75*z + 1)*(nc)
  have q : t^2+75*t-174=0 := by
    exact_mod_cast (mul_eq_zero.mp quad).resolve_right (pow_ne_zero _ nz)
  have b := Complex.abs_re_le_norm z
  rw [norm,abs_le] at b
  dsimp [t] at q
  nlinarith [sq_nonneg z.re, mul_nonneg (sub_nonneg.mpr b.2) (show 0≤z.re+1 by linarith [b.1])]

end A214788

namespace A214788
open Polynomial

/-- For every positive N a fixed nonzero integer annihilates every common
root of the quartic and X^N-1 in any commutative ring. -/
theorem integer_obstruction (N : ℕ) (pos : 0<N) :
    (((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^N-1))) ≠ 0 ∧ ∀ (R : Type) [CommRing R] (u : R),
      u^4+75*u^3-172*u^2+75*u+1=0 → u^N=1 → (((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^N-1))) : ℤ):R)=0 := by
  let F : ℤ[X] := X^4+C 75*X^3-C 172*X^2+C 75*X+1
  let G : ℤ[X] := X^N-1
  let φ := Int.castRingHom ℂ
  have inject : Function.Injective φ := Int.cast_injective
  have cop : IsCoprime (F.map φ) (G.map φ) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases unity : z^N=1
    · left
      simpa [F,φ] using quartic_nonzero_at_unity pos unity
    · right
      simpa [G,φ,sub_eq_zero] using unity
  let K := F.resultant G
  have kn : K≠0 := by
    intro ze
    have mapped := Polynomial.resultant_map_map F G F.natDegree G.natDegree φ
    have degreeF := Polynomial.natDegree_map_eq_of_injective inject F
    have degreeG := Polynomial.natDegree_map_eq_of_injective inject G
    change F.resultant G F.natDegree G.natDegree = 0 at ze
    rw [ze,map_zero,←degreeF,←degreeG] at mapped
    exact (Polynomial.resultant_eq_zero_iff.mp mapped).2 cop
  change K ≠ 0 ∧ _
  refine ⟨kn,?_⟩
  intro R inst u hF hG
  change (K:R)=0
  have gdeg : G.natDegree=N := by simpa [G] using (natDegree_X_pow_sub_C (R := ℤ) (n := N) (r := 1))
  obtain ⟨a,b,_,_,bezout⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F G
    (le_refl F.natDegree) (le_refl G.natDegree) (Or.inr (gdeg ▸ pos.ne'))
  have eval := congrArg (Polynomial.aeval u) bezout
  have evF : Polynomial.aeval u F = 0 := by
    simp only [F,map_add,map_sub,map_mul,map_pow,map_one,aeval_X,aeval_C,map_ofNat]
    exact hF
  have evG : Polynomial.aeval u G = 0 := by simp [G,hG]
  simpa [map_add,map_mul,evF,evG,K,eq_comm] using eval

end A214788

namespace A214788
open QuadraticAlgebra

theorem quartic_coordinates {R : Type} [CommRing R] (a : R) (h : a^2-5*a-26=0) :
    let u : QuadraticAlgebra R 1 1 := ⟨2*a-15,3*a-25⟩
    u^4+75*u^3-172*u^2+75*u+1=0 := by
  dsimp only
  ext <;> norm_num [pow_succ,re_mul,im_mul]
  · linear_combination (610*a^2-10015*a+41099)*h
  · linear_combination (987*a^2-16205*a+66500)*h

theorem endpoint_quartic {n m : ℕ} (big : 4≤n) (ev : Even n)
    (hit : m ∣ Nat.fib (n-4)+5) :
    let u := (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^n
    u^4+75*u^3-172*u^2+75*u+1=0 := by
  let v := (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^(n-4)
  have idx : n-4+4=n := by omega
  have val := (ZMod.natCast_eq_zero_iff _ m).2 hit
  push_cast at val
  have imag : v.im = -5 := by simp only [v,w_pow]; linear_combination val
  have nw : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1)).norm = -1 := by norm_num [norm_def,QuadraticAlgebra.omega]
  have parity : Even (n-4) := by obtain ⟨a,ha⟩ := ev; exact ⟨a-2,by omega⟩
  have norm : v.norm=1 := by change ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^(n-4)).norm=1; rw [map_pow,nw,parity.neg_one_pow]
  rw [norm_def,imag] at norm
  have rel : v.re^2-5*v.re-26=0 := by linear_combination norm
  have four : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^4=⟨2,3⟩ := by ext <;> norm_num [QuadraticAlgebra.omega,pow_succ,re_mul,im_mul]
  have step : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^n=⟨2*v.re-15,3*v.re-25⟩ := by
    calc (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^n = v*QuadraticAlgebra.omega^4 := by rw [←pow_add]; rw [idx]
         _ = _ := by rw [four]; ext <;> simp [re_mul,im_mul,imag] <;> ring
  dsimp only
  rw [step]
  exact quartic_coordinates _ rel

end A214788

namespace A214788

/-- One nonzero integer controls every power of p in an even endpoint hit.
Only the period modulo p is needed. -/
theorem prime_power_obstruction {p e N n : ℕ} (ep : 0<e) (np : 0<N) (ret : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ N)
    (ev : Even n) (big : 4≤n) (div : p^e ∣ n) (hit : n ∣ Nat.fib (n-4)+5) :
    p^e ∣ ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^N-1)))).natAbs := by
  have pd : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod (p^e)) 1 1)) ∣ n*N := by
    have part : p^(e-1) ∣ p^e := pow_dvd_pow p (by omega)
    have merged := Nat.mul_dvd_mul ret (part.trans div)
    exact (per_lift p e ep).trans (Nat.mul_comm n N ▸ merged)
  have root : ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod (p^e)) 1 1))^n)^N=1 := by
    rw [←pow_mul]
    exact orderOf_dvd_iff_pow_eq_one.mp pd
  have quart := endpoint_quartic big ev (div.trans hit)
  have kill := (integer_obstruction N np).2 ((QuadraticAlgebra (ZMod (p^e)) 1 1)) ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod (p^e)) 1 1))^n) quart root
  have val := congrArg QuadraticAlgebra.re kill
  change (((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^N-1))) : ℤ) : ZMod (p^e)) = 0 at val
  have di := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp val
  simpa using (Int.natAbs_dvd_natAbs.mpr di)

/-- The resultant for the explicit period multiple 2(p+1)(p-1) is
nonzero and divisible by the full prime power in the endpoint. -/
theorem explicit_power_bound {p e n : ℕ} (hp : p.Prime) (pl : 5<p) (ep : 0<e)
    (ev : Even n) (big : 4≤n) (div : p^e ∣ n) (hit : n ∣ Nat.fib (n-4)+5) :
    let B := ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(p+1)*(p-1))-1)))).natAbs
    0<B ∧ p^e ∣ B := by
  have pos : 0<2*(p+1)*(p-1) := Nat.mul_pos (by omega) (by omega)
  have period : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod p) 1 1)) ∣ 2*(p+1)*(p-1) := by
    rcases prime_period_bound p hp pl with a|b
    · exact a.trans (dvd_mul_left _ _)
    · exact b.trans (dvd_mul_right _ _)
  exact ⟨Int.natAbs_pos.mpr (integer_obstruction _ pos).1,prime_power_obstruction ep pos period ev big div hit⟩

end A214788

namespace A214788

theorem cofactor_prime_size {p a : ℕ} (ap : 4≤a)
    (test : p ∣ Nat.fib (a-4)+5 ∨ Nat.fib (a+4) ≡ 5 [MOD p]) :
    p ≤ Nat.fib (a+4)+5 := by
  rcases test with d | eq
  · exact (Nat.le_of_dvd (by omega) d).trans (Nat.add_le_add_right (Nat.fib_mono (by omega)) 5)
  · have v : 5 < Nat.fib (a+4) :=
      (by decide : 5 < Nat.fib 8).trans_le (Nat.fib_mono (by omega))
    have d := (Nat.modEq_iff_dvd' v.le).mp eq.symm
    have := Nat.le_of_dvd (by omega) d
    omega

/-- An explicit (large) bound for any residual two-prime modulus once
one odd prime base is fixed. No bound on either exponent is assumed. -/
theorem bounded_two_prime_family {p q c e f n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pl : 5<p) (ql : 5<q) (ep : 0<e) (fp : 0<f) (cp : 2≤c) (cu : c≤6)
    (nr : n=c*(p^e*q^f)) (ev : Even n) (hit : n ∣ Nat.fib (n-4)+5)
    (test : q ∣ Nat.fib (c*p^e-4)+5 ∨ Nat.fib (c*p^e+4) ≡ 5 [MOD q]) :
    let B := fun r : ℕ => ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(r+1)*(r-1))-1)))).natAbs
    n ≤ 6*(B p*(Finset.range (Nat.fib (6*B p+4)+6)).sup B) := by
  let B := fun r : ℕ => ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(r+1)*(r-1))-1)))).natAbs
  change n ≤ 6*(B p*(Finset.range (Nat.fib (6*B p+4)+6)).sup B)
  have pe := Nat.le_self_pow ep.ne' p
  have qf := Nat.le_self_pow fp.ne' q
  have ap : 4≤c*p^e := (show 4≤2*6 by decide).trans
    (Nat.mul_le_mul cp (pl.trans_le pe))
  have big : 4≤n := by
    rw [nr,←Nat.mul_assoc]
    exact ap.trans (Nat.le_mul_of_pos_right _ (pow_pos hq.pos _))
  have dp : p^e ∣ n := nr ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dq : q^f ∣ n := nr ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have bp := explicit_power_bound hp pl ep ev big dp hit
  have bq := explicit_power_bound hq ql fp ev big dq hit
  have peB : p^e ≤ B p := Nat.le_of_dvd bp.1 bp.2
  have qfB : q^f ≤ B q := Nat.le_of_dvd bq.1 bq.2
  have lim := (cofactor_prime_size ap test).trans (Nat.add_le_add_right (Nat.fib_mono
    (Nat.add_le_add_right (Nat.mul_le_mul cu peB) 4)) 5)
  have incl : q ∈ Finset.range (Nat.fib (6*B p+4)+6) := Finset.mem_range.mpr (by omega)
  exact nr ▸ Nat.mul_le_mul cu (Nat.mul_le_mul peB (qfB.trans (Finset.le_sup (f:=B) incl)))

/-- Every fixed prime above three divides only finitely many entries of
A214788, whether or not the full primality conjecture holds. -/
theorem finite_multiples {p : ℕ} (hp : p.Prime) (pl : 3<p) :
    Set.Finite {n : ℕ | 1≤n ∧ (n:ℤ)-3=OMA.S_oeis_a214788.b n ∧ p ∣ n} := by
  let B := fun r : ℕ => ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(r+1)*(r-1))-1)))).natAbs
  let M := 6*(B p*(Finset.range (Nat.fib (6*B p+4)+6)).sup B)
  apply (Set.finite_Iic (max (max 8 p) M)).subset
  rintro n ⟨hn,eq,pn⟩
  change n ≤ max (max 8 p) M
  rcases Nat.even_or_odd n with ev|od
  · by_cases eight : n=8
    · exact eight ▸ (le_max_left _ _).trans (le_max_left _ _)
    obtain ⟨c,r,s,j,k,base,rp,sp,rl,sl,_,jp,kp,nr,_,rc,sc,_,_⟩ := two_prime_routes hn eq ev eight
    have cp : 2≤c := by rcases base with h|h <;> omega
    have cu : c≤6 := by rcases base with h|h <;> omega
    have big : 6≤n := by
      rw [nr]
      exact (show 6≤2*(13*29) by decide).trans (Nat.mul_le_mul cp
        (Nat.mul_le_mul (rl.trans (Nat.le_self_pow jp.ne' _)) (sl.trans (Nat.le_self_pow kp.ne' _))))
    have hit := endpoint big (least_of_entry big eq)
    have nc : ¬p ∣ c := by
      intro hd
      rcases base with rfl | rfl
      · have := Nat.le_of_dvd (by decide) hd; omega
      · have dv := hp.dvd_mul.mp (show p ∣ 2*3 from hd)
        rcases dv with d|d <;> have := Nat.le_of_dvd (by decide) d <;> omega
    have df := (hp.dvd_mul.mp (nr ▸ pn : p ∣ c*(r^j*s^k))).resolve_left nc
    apply le_trans _ (le_max_right _ _)
    rcases hp.dvd_mul.mp df with dr|ds
    · have pr := (Nat.prime_dvd_prime_iff_eq hp rp).mp (hp.dvd_of_dvd_pow dr)
      subst r
      exact bounded_two_prime_family hp sp (by omega) (by omega) jp kp cp cu nr ev hit sc
    · have ps := (Nat.prime_dvd_prime_iff_eq hp sp).mp (hp.dvd_of_dvd_pow ds)
      subst s
      have swap : n = c*(p^k*r^j) := by rw [nr]; ring
      exact bounded_two_prime_family hp rp (by omega) (by omega) kp jp cp cu swap ev hit rc
  · have np := odd_term_prime hn eq od
    have same := (Nat.prime_dvd_prime_iff_eq hp np).mp pn
    exact same ▸ (show p ≤ max (max 8 p) M from (le_max_right _ _).trans (le_max_left _ _))

end A214788

namespace A214788

theorem certificate_square {R : Type} [Monoid R] {a x y : R} {j : ℕ}
    (hx : a^j=x) (hy : x*x=y) : a^(j+j)=y := by rw [pow_add,hx,hy]

theorem certificate_square_mul {R : Type} [Monoid R] {a x y : R} {j : ℕ}
    (hx : a^j=x) (hy : x*x*a=y) : a^(j+j+1)=y := by rw [pow_succ,pow_add,hx,hy]

theorem certificate_prime_mem {p : ℕ} (hp : p.Prime) (l : List ℕ)
    (good : ∀ q ∈ l, Nat.Prime q) (dv : p ∣ l.prod) : p ∈ l := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using dv)).elim
  | cons q l ih =>
    rw [List.prod_cons] at dv
    rcases hp.dvd_mul.mp dv with d|d
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (good q (by simp))).mp d))
    · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => good r (by simp [hr])) d))



theorem certified_prime_10999057 : Nat.Prime 10999057 := by
  have s1 : (5 : ZMod 10999057)^1 = 5 := pow_one _
  have s2 : (5 : ZMod 10999057)^2=25 := certificate_square (j := 1) (a := (5 : ZMod 10999057)) (x := 5) (y := 25) s1 (by decide +kernel)
  have s3 : (5 : ZMod 10999057)^3=125 := certificate_square_mul (j := 1) (a := (5 : ZMod 10999057)) (x := 5) (y := 125) s1 (by decide +kernel)
  have s4 : (5 : ZMod 10999057)^4=625 := certificate_square (j := 2) (a := (5 : ZMod 10999057)) (x := 25) (y := 625) s2 (by decide +kernel)
  have s5 : (5 : ZMod 10999057)^5=3125 := certificate_square_mul (j := 2) (a := (5 : ZMod 10999057)) (x := 25) (y := 3125) s2 (by decide +kernel)
  have s6 : (5 : ZMod 10999057)^6=15625 := certificate_square (j := 3) (a := (5 : ZMod 10999057)) (x := 125) (y := 15625) s3 (by decide +kernel)
  have s7 : (5 : ZMod 10999057)^7=78125 := certificate_square_mul (j := 3) (a := (5 : ZMod 10999057)) (x := 125) (y := 78125) s3 (by decide +kernel)
  have s9 : (5 : ZMod 10999057)^9=1953125 := certificate_square_mul (j := 4) (a := (5 : ZMod 10999057)) (x := 625) (y := 1953125) s4 (by decide +kernel)
  have s10 : (5 : ZMod 10999057)^10=9765625 := certificate_square (j := 5) (a := (5 : ZMod 10999057)) (x := 3125) (y := 9765625) s5 (by decide +kernel)
  have s13 : (5 : ZMod 10999057)^13=10806855 := certificate_square_mul (j := 6) (a := (5 : ZMod 10999057)) (x := 15625) (y := 10806855) s6 (by decide +kernel)
  have s15 : (5 : ZMod 10999057)^15=6194007 := certificate_square_mul (j := 7) (a := (5 : ZMod 10999057)) (x := 78125) (y := 6194007) s7 (by decide +kernel)
  have s18 : (5 : ZMod 10999057)^18=4316885 := certificate_square (j := 9) (a := (5 : ZMod 10999057)) (x := 1953125) (y := 4316885) s9 (by decide +kernel)
  have s20 : (5 : ZMod 10999057)^20=8930612 := certificate_square (j := 10) (a := (5 : ZMod 10999057)) (x := 9765625) (y := 8930612) s10 (by decide +kernel)
  have s27 : (5 : ZMod 10999057)^27=879819 := certificate_square_mul (j := 13) (a := (5 : ZMod 10999057)) (x := 10806855) (y := 879819) s13 (by decide +kernel)
  have s31 : (5 : ZMod 10999057)^31=10933082 := certificate_square_mul (j := 15) (a := (5 : ZMod 10999057)) (x := 6194007) (y := 10933082) s15 (by decide +kernel)
  have s36 : (5 : ZMod 10999057)^36=2810208 := certificate_square (j := 18) (a := (5 : ZMod 10999057)) (x := 4316885) (y := 2810208) s18 (by decide +kernel)
  have s41 : (5 : ZMod 10999057)^41=4652514 := certificate_square_mul (j := 20) (a := (5 : ZMod 10999057)) (x := 8930612) (y := 4652514) s20 (by decide +kernel)
  have s55 : (5 : ZMod 10999057)^55=4191360 := certificate_square_mul (j := 27) (a := (5 : ZMod 10999057)) (x := 879819) (y := 4191360) s27 (by decide +kernel)
  have s62 : (5 : ZMod 10999057)^62=8073110 := certificate_square (j := 31) (a := (5 : ZMod 10999057)) (x := 10933082) (y := 8073110) s31 (by decide +kernel)
  have s73 : (5 : ZMod 10999057)^73=5362745 := certificate_square_mul (j := 36) (a := (5 : ZMod 10999057)) (x := 2810208) (y := 5362745) s36 (by decide +kernel)
  have s83 : (5 : ZMod 10999057)^83=9609706 := certificate_square_mul (j := 41) (a := (5 : ZMod 10999057)) (x := 4652514) (y := 9609706) s41 (by decide +kernel)
  have s111 : (5 : ZMod 10999057)^111=2962073 := certificate_square_mul (j := 55) (a := (5 : ZMod 10999057)) (x := 4191360) (y := 2962073) s55 (by decide +kernel)
  have s124 : (5 : ZMod 10999057)^124=5834631 := certificate_square (j := 62) (a := (5 : ZMod 10999057)) (x := 8073110) (y := 5834631) s62 (by decide +kernel)
  have s147 : (5 : ZMod 10999057)^147=9898869 := certificate_square_mul (j := 73) (a := (5 : ZMod 10999057)) (x := 5362745) (y := 9898869) s73 (by decide +kernel)
  have s167 : (5 : ZMod 10999057)^167=6471531 := certificate_square_mul (j := 83) (a := (5 : ZMod 10999057)) (x := 9609706) (y := 6471531) s83 (by decide +kernel)
  have s223 : (5 : ZMod 10999057)^223=6411026 := certificate_square_mul (j := 111) (a := (5 : ZMod 10999057)) (x := 2962073) (y := 6411026) s111 (by decide +kernel)
  have s249 : (5 : ZMod 10999057)^249=7814145 := certificate_square_mul (j := 124) (a := (5 : ZMod 10999057)) (x := 5834631) (y := 7814145) s124 (by decide +kernel)
  have s294 : (5 : ZMod 10999057)^294=409665 := certificate_square (j := 147) (a := (5 : ZMod 10999057)) (x := 9898869) (y := 409665) s147 (by decide +kernel)
  have s335 : (5 : ZMod 10999057)^335=555565 := certificate_square_mul (j := 167) (a := (5 : ZMod 10999057)) (x := 6471531) (y := 555565) s167 (by decide +kernel)
  have s447 : (5 : ZMod 10999057)^447=865950 := certificate_square_mul (j := 223) (a := (5 : ZMod 10999057)) (x := 6411026) (y := 865950) s223 (by decide +kernel)
  have s499 : (5 : ZMod 10999057)^499=9554113 := certificate_square_mul (j := 249) (a := (5 : ZMod 10999057)) (x := 7814145) (y := 9554113) s249 (by decide +kernel)
  have s588 : (5 : ZMod 10999057)^588=1800519 := certificate_square (j := 294) (a := (5 : ZMod 10999057)) (x := 409665) (y := 1800519) s294 (by decide +kernel)
  have s671 : (5 : ZMod 10999057)^671=6656569 := certificate_square_mul (j := 335) (a := (5 : ZMod 10999057)) (x := 555565) (y := 6656569) s335 (by decide +kernel)
  have s895 : (5 : ZMod 10999057)^895=10460454 := certificate_square_mul (j := 447) (a := (5 : ZMod 10999057)) (x := 865950) (y := 10460454) s447 (by decide +kernel)
  have s999 : (5 : ZMod 10999057)^999=826410 := certificate_square_mul (j := 499) (a := (5 : ZMod 10999057)) (x := 9554113) (y := 826410) s499 (by decide +kernel)
  have s1177 : (5 : ZMod 10999057)^1177=48734 := certificate_square_mul (j := 588) (a := (5 : ZMod 10999057)) (x := 1800519) (y := 48734) s588 (by decide +kernel)
  have s1342 : (5 : ZMod 10999057)^1342=745178 := certificate_square (j := 671) (a := (5 : ZMod 10999057)) (x := 6656569) (y := 745178) s671 (by decide +kernel)
  have s1790 : (5 : ZMod 10999057)^1790=4062291 := certificate_square (j := 895) (a := (5 : ZMod 10999057)) (x := 10460454) (y := 4062291) s895 (by decide +kernel)
  have s1998 : (5 : ZMod 10999057)^1998=40856 := certificate_square (j := 999) (a := (5 : ZMod 10999057)) (x := 826410) (y := 40856) s999 (by decide +kernel)
  have s2354 : (5 : ZMod 10999057)^2354=10205501 := certificate_square (j := 1177) (a := (5 : ZMod 10999057)) (x := 48734) (y := 10205501) s1177 (by decide +kernel)
  have s2685 : (5 : ZMod 10999057)^2685=3296138 := certificate_square_mul (j := 1342) (a := (5 : ZMod 10999057)) (x := 745178) (y := 3296138) s1342 (by decide +kernel)
  have s3580 : (5 : ZMod 10999057)^3580=3978928 := certificate_square (j := 1790) (a := (5 : ZMod 10999057)) (x := 4062291) (y := 3978928) s1790 (by decide +kernel)
  have s3996 : (5 : ZMod 10999057)^3996=8355129 := certificate_square (j := 1998) (a := (5 : ZMod 10999057)) (x := 40856) (y := 8355129) s1998 (by decide +kernel)
  have s4708 : (5 : ZMod 10999057)^4708=2114715 := certificate_square (j := 2354) (a := (5 : ZMod 10999057)) (x := 10205501) (y := 2114715) s2354 (by decide +kernel)
  have s5370 : (5 : ZMod 10999057)^5370=9180268 := certificate_square (j := 2685) (a := (5 : ZMod 10999057)) (x := 3296138) (y := 9180268) s2685 (by decide +kernel)
  have s7160 : (5 : ZMod 10999057)^7160=1368296 := certificate_square (j := 3580) (a := (5 : ZMod 10999057)) (x := 3978928) (y := 1368296) s3580 (by decide +kernel)
  have s7993 : (5 : ZMod 10999057)^7993=6922678 := certificate_square_mul (j := 3996) (a := (5 : ZMod 10999057)) (x := 8355129) (y := 6922678) s3996 (by decide +kernel)
  have s9417 : (5 : ZMod 10999057)^9417=4690255 := certificate_square_mul (j := 4708) (a := (5 : ZMod 10999057)) (x := 2114715) (y := 4690255) s4708 (by decide +kernel)
  have s10741 : (5 : ZMod 10999057)^10741=3180171 := certificate_square_mul (j := 5370) (a := (5 : ZMod 10999057)) (x := 9180268) (y := 3180171) s5370 (by decide +kernel)
  have s14321 : (5 : ZMod 10999057)^14321=4294064 := certificate_square_mul (j := 7160) (a := (5 : ZMod 10999057)) (x := 1368296) (y := 4294064) s7160 (by decide +kernel)
  have s15987 : (5 : ZMod 10999057)^15987=3961429 := certificate_square_mul (j := 7993) (a := (5 : ZMod 10999057)) (x := 6922678) (y := 3961429) s7993 (by decide +kernel)
  have s18834 : (5 : ZMod 10999057)^18834=3997087 := certificate_square (j := 9417) (a := (5 : ZMod 10999057)) (x := 4690255) (y := 3997087) s9417 (by decide +kernel)
  have s21482 : (5 : ZMod 10999057)^21482=8664539 := certificate_square (j := 10741) (a := (5 : ZMod 10999057)) (x := 3180171) (y := 8664539) s10741 (by decide +kernel)
  have s28643 : (5 : ZMod 10999057)^28643=7477205 := certificate_square_mul (j := 14321) (a := (5 : ZMod 10999057)) (x := 4294064) (y := 7477205) s14321 (by decide +kernel)
  have s31974 : (5 : ZMod 10999057)^31974=4148234 := certificate_square (j := 15987) (a := (5 : ZMod 10999057)) (x := 3961429) (y := 4148234) s15987 (by decide +kernel)
  have s37668 : (5 : ZMod 10999057)^37668=2242105 := certificate_square (j := 18834) (a := (5 : ZMod 10999057)) (x := 3997087) (y := 2242105) s18834 (by decide +kernel)
  have s42965 : (5 : ZMod 10999057)^42965=4718659 := certificate_square_mul (j := 21482) (a := (5 : ZMod 10999057)) (x := 8664539) (y := 4718659) s21482 (by decide +kernel)
  have s57286 : (5 : ZMod 10999057)^57286=2914030 := certificate_square (j := 28643) (a := (5 : ZMod 10999057)) (x := 7477205) (y := 2914030) s28643 (by decide +kernel)
  have s63948 : (5 : ZMod 10999057)^63948=7626225 := certificate_square (j := 31974) (a := (5 : ZMod 10999057)) (x := 4148234) (y := 7626225) s31974 (by decide +kernel)
  have s75336 : (5 : ZMod 10999057)^75336=3821631 := certificate_square (j := 37668) (a := (5 : ZMod 10999057)) (x := 2242105) (y := 3821631) s37668 (by decide +kernel)
  have s85930 : (5 : ZMod 10999057)^85930=10702414 := certificate_square (j := 42965) (a := (5 : ZMod 10999057)) (x := 4718659) (y := 10702414) s42965 (by decide +kernel)
  have s114573 : (5 : ZMod 10999057)^114573=9311805 := certificate_square_mul (j := 57286) (a := (5 : ZMod 10999057)) (x := 2914030) (y := 9311805) s57286 (by decide +kernel)
  have s127896 : (5 : ZMod 10999057)^127896=1016834 := certificate_square (j := 63948) (a := (5 : ZMod 10999057)) (x := 7626225) (y := 1016834) s63948 (by decide +kernel)
  have s150672 : (5 : ZMod 10999057)^150672=7641965 := certificate_square (j := 75336) (a := (5 : ZMod 10999057)) (x := 3821631) (y := 7641965) s75336 (by decide +kernel)
  have s171860 : (5 : ZMod 10999057)^171860=4613449 := certificate_square (j := 85930) (a := (5 : ZMod 10999057)) (x := 10702414) (y := 4613449) s85930 (by decide +kernel)
  have s229147 : (5 : ZMod 10999057)^229147=7911737 := certificate_square_mul (j := 114573) (a := (5 : ZMod 10999057)) (x := 9311805) (y := 7911737) s114573 (by decide +kernel)
  have s255792 : (5 : ZMod 10999057)^255792=7028385 := certificate_square (j := 127896) (a := (5 : ZMod 10999057)) (x := 1016834) (y := 7028385) s127896 (by decide +kernel)
  have s343720 : (5 : ZMod 10999057)^343720=10442839 := certificate_square (j := 171860) (a := (5 : ZMod 10999057)) (x := 4613449) (y := 10442839) s171860 (by decide +kernel)
  have s458294 : (5 : ZMod 10999057)^458294=3965454 := certificate_square (j := 229147) (a := (5 : ZMod 10999057)) (x := 7911737) (y := 3965454) s229147 (by decide +kernel)
  have s687441 : (5 : ZMod 10999057)^687441=6939254 := certificate_square_mul (j := 343720) (a := (5 : ZMod 10999057)) (x := 10442839) (y := 6939254) s343720 (by decide +kernel)
  have s916588 : (5 : ZMod 10999057)^916588=1587952 := certificate_square (j := 458294) (a := (5 : ZMod 10999057)) (x := 3965454) (y := 1587952) s458294 (by decide +kernel)
  have s1374882 : (5 : ZMod 10999057)^1374882=1476765 := certificate_square (j := 687441) (a := (5 : ZMod 10999057)) (x := 6939254) (y := 1476765) s687441 (by decide +kernel)
  have s1833176 : (5 : ZMod 10999057)^1833176=2741769 := certificate_square (j := 916588) (a := (5 : ZMod 10999057)) (x := 1587952) (y := 2741769) s916588 (by decide +kernel)
  have s2749764 : (5 : ZMod 10999057)^2749764=7837607 := certificate_square (j := 1374882) (a := (5 : ZMod 10999057)) (x := 1476765) (y := 7837607) s1374882 (by decide +kernel)
  have s3666352 : (5 : ZMod 10999057)^3666352=2741768 := certificate_square (j := 1833176) (a := (5 : ZMod 10999057)) (x := 2741769) (y := 2741768) s1833176 (by decide +kernel)
  have s5499528 : (5 : ZMod 10999057)^5499528=10999056 := certificate_square (j := 2749764) (a := (5 : ZMod 10999057)) (x := 7837607) (y := 10999056) s2749764 (by decide +kernel)
  have s10999056 : (5 : ZMod 10999057)^10999056=1 := certificate_square (j := 5499528) (a := (5 : ZMod 10999057)) (x := 10999056) (y := 1) s5499528 (by decide +kernel)
  have v0 := s10999056
  have v1 := s5499528
  have v2 := s3666352
  have v3 := s255792
  have v4 := s150672
  apply lucas_primality 10999057 (5 : ZMod 10999057) v0
  intro q hq hd
  have fac : 10999057-1 = ([2,2,2,2,3,43,73,73] : List ℕ).prod := by decide
  rw [fac] at hd
  have allPrime : ∀ r ∈ ([2,2,2,2,3,43,73,73] : List ℕ), r.Prime := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  have mem := certificate_prime_mem hq _ allPrime hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (5 : ZMod 10999057)^5499528 ≠ 1
    rw [v1]; decide
  · change (5 : ZMod 10999057)^5499528 ≠ 1
    rw [v1]; decide
  · change (5 : ZMod 10999057)^5499528 ≠ 1
    rw [v1]; decide
  · change (5 : ZMod 10999057)^5499528 ≠ 1
    rw [v1]; decide
  · change (5 : ZMod 10999057)^3666352 ≠ 1
    rw [v2]; decide
  · change (5 : ZMod 10999057)^255792 ≠ 1
    rw [v3]; decide
  · change (5 : ZMod 10999057)^150672 ≠ 1
    rw [v4]; decide
  · change (5 : ZMod 10999057)^150672 ≠ 1
    rw [v4]; decide

theorem certified_prime_19773961 : Nat.Prime 19773961 := by
  have s1 : (17 : ZMod 19773961)^1 = 17 := pow_one _
  have s2 : (17 : ZMod 19773961)^2=289 := certificate_square (j := 1) (a := (17 : ZMod 19773961)) (x := 17) (y := 289) s1 (by decide +kernel)
  have s3 : (17 : ZMod 19773961)^3=4913 := certificate_square_mul (j := 1) (a := (17 : ZMod 19773961)) (x := 17) (y := 4913) s1 (by decide +kernel)
  have s4 : (17 : ZMod 19773961)^4=83521 := certificate_square (j := 2) (a := (17 : ZMod 19773961)) (x := 289) (y := 83521) s2 (by decide +kernel)
  have s5 : (17 : ZMod 19773961)^5=1419857 := certificate_square_mul (j := 2) (a := (17 : ZMod 19773961)) (x := 289) (y := 1419857) s2 (by decide +kernel)
  have s6 : (17 : ZMod 19773961)^6=4363608 := certificate_square (j := 3) (a := (17 : ZMod 19773961)) (x := 4913) (y := 4363608) s3 (by decide +kernel)
  have s7 : (17 : ZMod 19773961)^7=14859453 := certificate_square_mul (j := 3) (a := (17 : ZMod 19773961)) (x := 4913) (y := 14859453) s3 (by decide +kernel)
  have s9 : (17 : ZMod 19773961)^9=3432380 := certificate_square_mul (j := 4) (a := (17 : ZMod 19773961)) (x := 83521) (y := 3432380) s4 (by decide +kernel)
  have s10 : (17 : ZMod 19773961)^10=18802538 := certificate_square (j := 5) (a := (17 : ZMod 19773961)) (x := 1419857) (y := 18802538) s5 (by decide +kernel)
  have s12 : (17 : ZMod 19773961)^12=15868168 := certificate_square (j := 6) (a := (17 : ZMod 19773961)) (x := 4363608) (y := 15868168) s6 (by decide +kernel)
  have s13 : (17 : ZMod 19773961)^13=12697363 := certificate_square_mul (j := 6) (a := (17 : ZMod 19773961)) (x := 4363608) (y := 12697363) s6 (by decide +kernel)
  have s15 : (17 : ZMod 19773961)^15=11355122 := certificate_square_mul (j := 7) (a := (17 : ZMod 19773961)) (x := 14859453) (y := 11355122) s7 (by decide +kernel)
  have s18 : (17 : ZMod 19773961)^18=5370405 := certificate_square (j := 9) (a := (17 : ZMod 19773961)) (x := 3432380) (y := 5370405) s9 (by decide +kernel)
  have s21 : (17 : ZMod 19773961)^21=6335791 := certificate_square_mul (j := 10) (a := (17 : ZMod 19773961)) (x := 18802538) (y := 6335791) s10 (by decide +kernel)
  have s25 : (17 : ZMod 19773961)^25=629790 := certificate_square_mul (j := 12) (a := (17 : ZMod 19773961)) (x := 15868168) (y := 629790) s12 (by decide +kernel)
  have s26 : (17 : ZMod 19773961)^26=10706430 := certificate_square (j := 13) (a := (17 : ZMod 19773961)) (x := 12697363) (y := 10706430) s13 (by decide +kernel)
  have s30 : (17 : ZMod 19773961)^30=13449649 := certificate_square (j := 15) (a := (17 : ZMod 19773961)) (x := 11355122) (y := 13449649) s15 (by decide +kernel)
  have s37 : (17 : ZMod 19773961)^37=11827008 := certificate_square_mul (j := 18) (a := (17 : ZMod 19773961)) (x := 5370405) (y := 11827008) s18 (by decide +kernel)
  have s43 : (17 : ZMod 19773961)^43=9979666 := certificate_square_mul (j := 21) (a := (17 : ZMod 19773961)) (x := 6335791) (y := 9979666) s21 (by decide +kernel)
  have s50 : (17 : ZMod 19773961)^50=9334362 := certificate_square (j := 25) (a := (17 : ZMod 19773961)) (x := 629790) (y := 9334362) s25 (by decide +kernel)
  have s52 : (17 : ZMod 19773961)^52=8371922 := certificate_square (j := 26) (a := (17 : ZMod 19773961)) (x := 10706430) (y := 8371922) s26 (by decide +kernel)
  have s60 : (17 : ZMod 19773961)^60=12714878 := certificate_square (j := 30) (a := (17 : ZMod 19773961)) (x := 13449649) (y := 12714878) s30 (by decide +kernel)
  have s75 : (17 : ZMod 19773961)^75=7882446 := certificate_square_mul (j := 37) (a := (17 : ZMod 19773961)) (x := 11827008) (y := 7882446) s37 (by decide +kernel)
  have s86 : (17 : ZMod 19773961)^86=3759346 := certificate_square (j := 43) (a := (17 : ZMod 19773961)) (x := 9979666) (y := 3759346) s43 (by decide +kernel)
  have s100 : (17 : ZMod 19773961)^100=12983329 := certificate_square (j := 50) (a := (17 : ZMod 19773961)) (x := 9334362) (y := 12983329) s50 (by decide +kernel)
  have s105 : (17 : ZMod 19773961)^105=17456054 := certificate_square_mul (j := 52) (a := (17 : ZMod 19773961)) (x := 8371922) (y := 17456054) s52 (by decide +kernel)
  have s120 : (17 : ZMod 19773961)^120=14019396 := certificate_square (j := 60) (a := (17 : ZMod 19773961)) (x := 12714878) (y := 14019396) s60 (by decide +kernel)
  have s150 : (17 : ZMod 19773961)^150=5647156 := certificate_square (j := 75) (a := (17 : ZMod 19773961)) (x := 7882446) (y := 5647156) s75 (by decide +kernel)
  have s172 : (17 : ZMod 19773961)^172=14907445 := certificate_square (j := 86) (a := (17 : ZMod 19773961)) (x := 3759346) (y := 14907445) s86 (by decide +kernel)
  have s201 : (17 : ZMod 19773961)^201=2677695 := certificate_square_mul (j := 100) (a := (17 : ZMod 19773961)) (x := 12983329) (y := 2677695) s100 (by decide +kernel)
  have s210 : (17 : ZMod 19773961)^210=8787144 := certificate_square (j := 105) (a := (17 : ZMod 19773961)) (x := 17456054) (y := 8787144) s105 (by decide +kernel)
  have s241 : (17 : ZMod 19773961)^241=14954339 := certificate_square_mul (j := 120) (a := (17 : ZMod 19773961)) (x := 14019396) (y := 14954339) s120 (by decide +kernel)
  have s301 : (17 : ZMod 19773961)^301=3354115 := certificate_square_mul (j := 150) (a := (17 : ZMod 19773961)) (x := 5647156) (y := 3354115) s150 (by decide +kernel)
  have s344 : (17 : ZMod 19773961)^344=1497971 := certificate_square (j := 172) (a := (17 : ZMod 19773961)) (x := 14907445) (y := 1497971) s172 (by decide +kernel)
  have s402 : (17 : ZMod 19773961)^402=12254425 := certificate_square (j := 201) (a := (17 : ZMod 19773961)) (x := 2677695) (y := 12254425) s201 (by decide +kernel)
  have s420 : (17 : ZMod 19773961)^420=2866989 := certificate_square (j := 210) (a := (17 : ZMod 19773961)) (x := 8787144) (y := 2866989) s210 (by decide +kernel)
  have s482 : (17 : ZMod 19773961)^482=7400730 := certificate_square (j := 241) (a := (17 : ZMod 19773961)) (x := 14954339) (y := 7400730) s241 (by decide +kernel)
  have s603 : (17 : ZMod 19773961)^603=9578340 := certificate_square_mul (j := 301) (a := (17 : ZMod 19773961)) (x := 3354115) (y := 9578340) s301 (by decide +kernel)
  have s688 : (17 : ZMod 19773961)^688=7570483 := certificate_square (j := 344) (a := (17 : ZMod 19773961)) (x := 1497971) (y := 7570483) s344 (by decide +kernel)
  have s804 : (17 : ZMod 19773961)^804=17463328 := certificate_square (j := 402) (a := (17 : ZMod 19773961)) (x := 12254425) (y := 17463328) s402 (by decide +kernel)
  have s841 : (17 : ZMod 19773961)^841=15961390 := certificate_square_mul (j := 420) (a := (17 : ZMod 19773961)) (x := 2866989) (y := 15961390) s420 (by decide +kernel)
  have s965 : (17 : ZMod 19773961)^965=17278418 := certificate_square_mul (j := 482) (a := (17 : ZMod 19773961)) (x := 7400730) (y := 17278418) s482 (by decide +kernel)
  have s1206 : (17 : ZMod 19773961)^1206=2844613 := certificate_square (j := 603) (a := (17 : ZMod 19773961)) (x := 9578340) (y := 2844613) s603 (by decide +kernel)
  have s1376 : (17 : ZMod 19773961)^1376=16831602 := certificate_square (j := 688) (a := (17 : ZMod 19773961)) (x := 7570483) (y := 16831602) s688 (by decide +kernel)
  have s1609 : (17 : ZMod 19773961)^1609=12265546 := certificate_square_mul (j := 804) (a := (17 : ZMod 19773961)) (x := 17463328) (y := 12265546) s804 (by decide +kernel)
  have s1683 : (17 : ZMod 19773961)^1683=13705239 := certificate_square_mul (j := 841) (a := (17 : ZMod 19773961)) (x := 15961390) (y := 13705239) s841 (by decide +kernel)
  have s1931 : (17 : ZMod 19773961)^1931=4947787 := certificate_square_mul (j := 965) (a := (17 : ZMod 19773961)) (x := 17278418) (y := 4947787) s965 (by decide +kernel)
  have s2413 : (17 : ZMod 19773961)^2413=12444320 := certificate_square_mul (j := 1206) (a := (17 : ZMod 19773961)) (x := 2844613) (y := 12444320) s1206 (by decide +kernel)
  have s2752 : (17 : ZMod 19773961)^2752=1331939 := certificate_square (j := 1376) (a := (17 : ZMod 19773961)) (x := 16831602) (y := 1331939) s1376 (by decide +kernel)
  have s3218 : (17 : ZMod 19773961)^3218=1364668 := certificate_square (j := 1609) (a := (17 : ZMod 19773961)) (x := 12265546) (y := 1364668) s1609 (by decide +kernel)
  have s3367 : (17 : ZMod 19773961)^3367=8556198 := certificate_square_mul (j := 1683) (a := (17 : ZMod 19773961)) (x := 13705239) (y := 8556198) s1683 (by decide +kernel)
  have s3862 : (17 : ZMod 19773961)^3862=17226188 := certificate_square (j := 1931) (a := (17 : ZMod 19773961)) (x := 4947787) (y := 17226188) s1931 (by decide +kernel)
  have s4827 : (17 : ZMod 19773961)^4827=16977682 := certificate_square_mul (j := 2413) (a := (17 : ZMod 19773961)) (x := 12444320) (y := 16977682) s2413 (by decide +kernel)
  have s5505 : (17 : ZMod 19773961)^5505=17691628 := certificate_square_mul (j := 2752) (a := (17 : ZMod 19773961)) (x := 1331939) (y := 17691628) s2752 (by decide +kernel)
  have s6436 : (17 : ZMod 19773961)^6436=7103244 := certificate_square (j := 3218) (a := (17 : ZMod 19773961)) (x := 1364668) (y := 7103244) s3218 (by decide +kernel)
  have s6735 : (17 : ZMod 19773961)^6735=3986854 := certificate_square_mul (j := 3367) (a := (17 : ZMod 19773961)) (x := 8556198) (y := 3986854) s3367 (by decide +kernel)
  have s7724 : (17 : ZMod 19773961)^7724=8403942 := certificate_square (j := 3862) (a := (17 : ZMod 19773961)) (x := 17226188) (y := 8403942) s3862 (by decide +kernel)
  have s9655 : (17 : ZMod 19773961)^9655=12271983 := certificate_square_mul (j := 4827) (a := (17 : ZMod 19773961)) (x := 16977682) (y := 12271983) s4827 (by decide +kernel)
  have s11010 : (17 : ZMod 19773961)^11010=17232926 := certificate_square (j := 5505) (a := (17 : ZMod 19773961)) (x := 17691628) (y := 17232926) s5505 (by decide +kernel)
  have s12873 : (17 : ZMod 19773961)^12873=1932953 := certificate_square_mul (j := 6436) (a := (17 : ZMod 19773961)) (x := 7103244) (y := 1932953) s6436 (by decide +kernel)
  have s13470 : (17 : ZMod 19773961)^13470=2876881 := certificate_square (j := 6735) (a := (17 : ZMod 19773961)) (x := 3986854) (y := 2876881) s6735 (by decide +kernel)
  have s15448 : (17 : ZMod 19773961)^15448=19662806 := certificate_square (j := 7724) (a := (17 : ZMod 19773961)) (x := 8403942) (y := 19662806) s7724 (by decide +kernel)
  have s19310 : (17 : ZMod 19773961)^19310=14812334 := certificate_square (j := 9655) (a := (17 : ZMod 19773961)) (x := 12271983) (y := 14812334) s9655 (by decide +kernel)
  have s22020 : (17 : ZMod 19773961)^22020=8064012 := certificate_square (j := 11010) (a := (17 : ZMod 19773961)) (x := 17232926) (y := 8064012) s11010 (by decide +kernel)
  have s25747 : (17 : ZMod 19773961)^25747=18441949 := certificate_square_mul (j := 12873) (a := (17 : ZMod 19773961)) (x := 1932953) (y := 18441949) s12873 (by decide +kernel)
  have s26940 : (17 : ZMod 19773961)^26940=13363689 := certificate_square (j := 13470) (a := (17 : ZMod 19773961)) (x := 2876881) (y := 13363689) s13470 (by decide +kernel)
  have s30896 : (17 : ZMod 19773961)^30896=16482361 := certificate_square (j := 15448) (a := (17 : ZMod 19773961)) (x := 19662806) (y := 16482361) s15448 (by decide +kernel)
  have s38621 : (17 : ZMod 19773961)^38621=14516035 := certificate_square_mul (j := 19310) (a := (17 : ZMod 19773961)) (x := 14812334) (y := 14516035) s19310 (by decide +kernel)
  have s44040 : (17 : ZMod 19773961)^44040=17096803 := certificate_square (j := 22020) (a := (17 : ZMod 19773961)) (x := 8064012) (y := 17096803) s22020 (by decide +kernel)
  have s51494 : (17 : ZMod 19773961)^51494=17543458 := certificate_square (j := 25747) (a := (17 : ZMod 19773961)) (x := 18441949) (y := 17543458) s25747 (by decide +kernel)
  have s53880 : (17 : ZMod 19773961)^53880=10848519 := certificate_square (j := 26940) (a := (17 : ZMod 19773961)) (x := 13363689) (y := 10848519) s26940 (by decide +kernel)
  have s61793 : (17 : ZMod 19773961)^61793=7253690 := certificate_square_mul (j := 30896) (a := (17 : ZMod 19773961)) (x := 16482361) (y := 7253690) s30896 (by decide +kernel)
  have s77242 : (17 : ZMod 19773961)^77242=8686986 := certificate_square (j := 38621) (a := (17 : ZMod 19773961)) (x := 14516035) (y := 8686986) s38621 (by decide +kernel)
  have s102989 : (17 : ZMod 19773961)^102989=18484421 := certificate_square_mul (j := 51494) (a := (17 : ZMod 19773961)) (x := 17543458) (y := 18484421) s51494 (by decide +kernel)
  have s123587 : (17 : ZMod 19773961)^123587=18315123 := certificate_square_mul (j := 61793) (a := (17 : ZMod 19773961)) (x := 7253690) (y := 18315123) s61793 (by decide +kernel)
  have s154484 : (17 : ZMod 19773961)^154484=2468598 := certificate_square (j := 77242) (a := (17 : ZMod 19773961)) (x := 8686986) (y := 2468598) s77242 (by decide +kernel)
  have s205978 : (17 : ZMod 19773961)^205978=2387344 := certificate_square (j := 102989) (a := (17 : ZMod 19773961)) (x := 18484421) (y := 2387344) s102989 (by decide +kernel)
  have s247174 : (17 : ZMod 19773961)^247174=15983658 := certificate_square (j := 123587) (a := (17 : ZMod 19773961)) (x := 18315123) (y := 15983658) s123587 (by decide +kernel)
  have s308968 : (17 : ZMod 19773961)^308968=17010663 := certificate_square (j := 154484) (a := (17 : ZMod 19773961)) (x := 2468598) (y := 17010663) s154484 (by decide +kernel)
  have s411957 : (17 : ZMod 19773961)^411957=16660915 := certificate_square_mul (j := 205978) (a := (17 : ZMod 19773961)) (x := 2387344) (y := 16660915) s205978 (by decide +kernel)
  have s494349 : (17 : ZMod 19773961)^494349=158845 := certificate_square_mul (j := 247174) (a := (17 : ZMod 19773961)) (x := 15983658) (y := 158845) s247174 (by decide +kernel)
  have s617936 : (17 : ZMod 19773961)^617936=1926849 := certificate_square (j := 308968) (a := (17 : ZMod 19773961)) (x := 17010663) (y := 1926849) s308968 (by decide +kernel)
  have s823915 : (17 : ZMod 19773961)^823915=19032773 := certificate_square_mul (j := 411957) (a := (17 : ZMod 19773961)) (x := 16660915) (y := 19032773) s411957 (by decide +kernel)
  have s988698 : (17 : ZMod 19773961)^988698=159789 := certificate_square (j := 494349) (a := (17 : ZMod 19773961)) (x := 158845) (y := 159789) s494349 (by decide +kernel)
  have s1235872 : (17 : ZMod 19773961)^1235872=7925402 := certificate_square (j := 617936) (a := (17 : ZMod 19773961)) (x := 1926849) (y := 7925402) s617936 (by decide +kernel)
  have s1647830 : (17 : ZMod 19773961)^1647830=19240803 := certificate_square (j := 823915) (a := (17 : ZMod 19773961)) (x := 19032773) (y := 19240803) s823915 (by decide +kernel)
  have s1977396 : (17 : ZMod 19773961)^1977396=4340870 := certificate_square (j := 988698) (a := (17 : ZMod 19773961)) (x := 159789) (y := 4340870) s988698 (by decide +kernel)
  have s2471745 : (17 : ZMod 19773961)^2471745=7475080 := certificate_square_mul (j := 1235872) (a := (17 : ZMod 19773961)) (x := 7925402) (y := 7475080) s1235872 (by decide +kernel)
  have s3295660 : (17 : ZMod 19773961)^3295660=6763589 := certificate_square (j := 1647830) (a := (17 : ZMod 19773961)) (x := 19240803) (y := 6763589) s1647830 (by decide +kernel)
  have s3954792 : (17 : ZMod 19773961)^3954792=11023053 := certificate_square (j := 1977396) (a := (17 : ZMod 19773961)) (x := 4340870) (y := 11023053) s1977396 (by decide +kernel)
  have s4943490 : (17 : ZMod 19773961)^4943490=16813703 := certificate_square (j := 2471745) (a := (17 : ZMod 19773961)) (x := 7475080) (y := 16813703) s2471745 (by decide +kernel)
  have s6591320 : (17 : ZMod 19773961)^6591320=6763588 := certificate_square (j := 3295660) (a := (17 : ZMod 19773961)) (x := 6763589) (y := 6763588) s3295660 (by decide +kernel)
  have s9886980 : (17 : ZMod 19773961)^9886980=19773960 := certificate_square (j := 4943490) (a := (17 : ZMod 19773961)) (x := 16813703) (y := 19773960) s4943490 (by decide +kernel)
  have s19773960 : (17 : ZMod 19773961)^19773960=1 := certificate_square (j := 9886980) (a := (17 : ZMod 19773961)) (x := 19773960) (y := 1) s9886980 (by decide +kernel)
  have v0 := s19773960
  have v1 := s9886980
  have v2 := s6591320
  have v3 := s3954792
  have v4 := s53880
  have v5 := s44040
  apply lucas_primality 19773961 (17 : ZMod 19773961) v0
  intro q hq hd
  have fac : 19773961-1 = ([2,2,2,3,5,367,449] : List ℕ).prod := by decide
  rw [fac] at hd
  have allPrime : ∀ r ∈ ([2,2,2,3,5,367,449] : List ℕ), r.Prime := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  have mem := certificate_prime_mem hq _ allPrime hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (17 : ZMod 19773961)^9886980 ≠ 1
    rw [v1]; decide
  · change (17 : ZMod 19773961)^9886980 ≠ 1
    rw [v1]; decide
  · change (17 : ZMod 19773961)^9886980 ≠ 1
    rw [v1]; decide
  · change (17 : ZMod 19773961)^6591320 ≠ 1
    rw [v2]; decide
  · change (17 : ZMod 19773961)^3954792 ≠ 1
    rw [v3]; decide
  · change (17 : ZMod 19773961)^53880 ≠ 1
    rw [v4]; decide
  · change (17 : ZMod 19773961)^44040 ≠ 1
    rw [v5]; decide

theorem certified_prime_51973841 : Nat.Prime 51973841 := by
  have s1 : (3 : ZMod 51973841)^1 = 3 := pow_one _
  have s2 : (3 : ZMod 51973841)^2=9 := certificate_square (j := 1) (a := (3 : ZMod 51973841)) (x := 3) (y := 9) s1 (by decide +kernel)
  have s3 : (3 : ZMod 51973841)^3=27 := certificate_square_mul (j := 1) (a := (3 : ZMod 51973841)) (x := 3) (y := 27) s1 (by decide +kernel)
  have s4 : (3 : ZMod 51973841)^4=81 := certificate_square (j := 2) (a := (3 : ZMod 51973841)) (x := 9) (y := 81) s2 (by decide +kernel)
  have s6 : (3 : ZMod 51973841)^6=729 := certificate_square (j := 3) (a := (3 : ZMod 51973841)) (x := 27) (y := 729) s3 (by decide +kernel)
  have s8 : (3 : ZMod 51973841)^8=6561 := certificate_square (j := 4) (a := (3 : ZMod 51973841)) (x := 81) (y := 6561) s4 (by decide +kernel)
  have s9 : (3 : ZMod 51973841)^9=19683 := certificate_square_mul (j := 4) (a := (3 : ZMod 51973841)) (x := 81) (y := 19683) s4 (by decide +kernel)
  have s12 : (3 : ZMod 51973841)^12=531441 := certificate_square (j := 6) (a := (3 : ZMod 51973841)) (x := 729) (y := 531441) s6 (by decide +kernel)
  have s13 : (3 : ZMod 51973841)^13=1594323 := certificate_square_mul (j := 6) (a := (3 : ZMod 51973841)) (x := 729) (y := 1594323) s6 (by decide +kernel)
  have s17 : (3 : ZMod 51973841)^17=25192481 := certificate_square_mul (j := 8) (a := (3 : ZMod 51973841)) (x := 6561) (y := 25192481) s8 (by decide +kernel)
  have s19 : (3 : ZMod 51973841)^19=18836965 := certificate_square_mul (j := 9) (a := (3 : ZMod 51973841)) (x := 19683) (y := 18836965) s9 (by decide +kernel)
  have s24 : (3 : ZMod 51973841)^24=3684487 := certificate_square (j := 12) (a := (3 : ZMod 51973841)) (x := 531441) (y := 3684487) s12 (by decide +kernel)
  have s27 : (3 : ZMod 51973841)^27=47507308 := certificate_square_mul (j := 13) (a := (3 : ZMod 51973841)) (x := 1594323) (y := 47507308) s13 (by decide +kernel)
  have s35 : (3 : ZMod 51973841)^35=8323311 := certificate_square_mul (j := 17) (a := (3 : ZMod 51973841)) (x := 25192481) (y := 8323311) s17 (by decide +kernel)
  have s39 : (3 : ZMod 51973841)^39=50502099 := certificate_square_mul (j := 19) (a := (3 : ZMod 51973841)) (x := 18836965) (y := 50502099) s19 (by decide +kernel)
  have s49 : (3 : ZMod 51973841)^49=47342635 := certificate_square_mul (j := 24) (a := (3 : ZMod 51973841)) (x := 3684487) (y := 47342635) s24 (by decide +kernel)
  have s55 : (3 : ZMod 51973841)^55=2150491 := certificate_square_mul (j := 27) (a := (3 : ZMod 51973841)) (x := 47507308) (y := 2150491) s27 (by decide +kernel)
  have s71 : (3 : ZMod 51973841)^71=42355773 := certificate_square_mul (j := 35) (a := (3 : ZMod 51973841)) (x := 8323311) (y := 42355773) s35 (by decide +kernel)
  have s79 : (3 : ZMod 51973841)^79=44072667 := certificate_square_mul (j := 39) (a := (3 : ZMod 51973841)) (x := 50502099) (y := 44072667) s39 (by decide +kernel)
  have s99 : (3 : ZMod 51973841)^99=20173057 := certificate_square_mul (j := 49) (a := (3 : ZMod 51973841)) (x := 47342635) (y := 20173057) s49 (by decide +kernel)
  have s110 : (3 : ZMod 51973841)^110=31142742 := certificate_square (j := 55) (a := (3 : ZMod 51973841)) (x := 2150491) (y := 31142742) s55 (by decide +kernel)
  have s143 : (3 : ZMod 51973841)^143=43826791 := certificate_square_mul (j := 71) (a := (3 : ZMod 51973841)) (x := 42355773) (y := 43826791) s71 (by decide +kernel)
  have s158 : (3 : ZMod 51973841)^158=15539603 := certificate_square (j := 79) (a := (3 : ZMod 51973841)) (x := 44072667) (y := 15539603) s79 (by decide +kernel)
  have s198 : (3 : ZMod 51973841)^198=16204186 := certificate_square (j := 99) (a := (3 : ZMod 51973841)) (x := 20173057) (y := 16204186) s99 (by decide +kernel)
  have s221 : (3 : ZMod 51973841)^221=32780990 := certificate_square_mul (j := 110) (a := (3 : ZMod 51973841)) (x := 31142742) (y := 32780990) s110 (by decide +kernel)
  have s286 : (3 : ZMod 51973841)^286=34655107 := certificate_square (j := 143) (a := (3 : ZMod 51973841)) (x := 43826791) (y := 34655107) s143 (by decide +kernel)
  have s317 : (3 : ZMod 51973841)^317=37597440 := certificate_square_mul (j := 158) (a := (3 : ZMod 51973841)) (x := 15539603) (y := 37597440) s158 (by decide +kernel)
  have s396 : (3 : ZMod 51973841)^396=5100203 := certificate_square (j := 198) (a := (3 : ZMod 51973841)) (x := 16204186) (y := 5100203) s198 (by decide +kernel)
  have s443 : (3 : ZMod 51973841)^443=39648530 := certificate_square_mul (j := 221) (a := (3 : ZMod 51973841)) (x := 32780990) (y := 39648530) s221 (by decide +kernel)
  have s572 : (3 : ZMod 51973841)^572=5696124 := certificate_square (j := 286) (a := (3 : ZMod 51973841)) (x := 34655107) (y := 5696124) s286 (by decide +kernel)
  have s634 : (3 : ZMod 51973841)^634=14455448 := certificate_square (j := 317) (a := (3 : ZMod 51973841)) (x := 37597440) (y := 14455448) s317 (by decide +kernel)
  have s793 : (3 : ZMod 51973841)^793=36380336 := certificate_square_mul (j := 396) (a := (3 : ZMod 51973841)) (x := 5100203) (y := 36380336) s396 (by decide +kernel)
  have s886 : (3 : ZMod 51973841)^886=42838482 := certificate_square (j := 443) (a := (3 : ZMod 51973841)) (x := 39648530) (y := 42838482) s443 (by decide +kernel)
  have s1145 : (3 : ZMod 51973841)^1145=44863872 := certificate_square_mul (j := 572) (a := (3 : ZMod 51973841)) (x := 5696124) (y := 44863872) s572 (by decide +kernel)
  have s1268 : (3 : ZMod 51973841)^1268=32695501 := certificate_square (j := 634) (a := (3 : ZMod 51973841)) (x := 14455448) (y := 32695501) s634 (by decide +kernel)
  have s1586 : (3 : ZMod 51973841)^1586=17941688 := certificate_square (j := 793) (a := (3 : ZMod 51973841)) (x := 36380336) (y := 17941688) s793 (by decide +kernel)
  have s1773 : (3 : ZMod 51973841)^1773=19271041 := certificate_square_mul (j := 886) (a := (3 : ZMod 51973841)) (x := 42838482) (y := 19271041) s886 (by decide +kernel)
  have s2290 : (3 : ZMod 51973841)^2290=30366085 := certificate_square (j := 1145) (a := (3 : ZMod 51973841)) (x := 44863872) (y := 30366085) s1145 (by decide +kernel)
  have s2537 : (3 : ZMod 51973841)^2537=20562969 := certificate_square_mul (j := 1268) (a := (3 : ZMod 51973841)) (x := 32695501) (y := 20562969) s1268 (by decide +kernel)
  have s3172 : (3 : ZMod 51973841)^3172=26148564 := certificate_square (j := 1586) (a := (3 : ZMod 51973841)) (x := 17941688) (y := 26148564) s1586 (by decide +kernel)
  have s3546 : (3 : ZMod 51973841)^3546=21297578 := certificate_square (j := 1773) (a := (3 : ZMod 51973841)) (x := 19271041) (y := 21297578) s1773 (by decide +kernel)
  have s4580 : (3 : ZMod 51973841)^4580=20741625 := certificate_square (j := 2290) (a := (3 : ZMod 51973841)) (x := 30366085) (y := 20741625) s2290 (by decide +kernel)
  have s5075 : (3 : ZMod 51973841)^5075=47685279 := certificate_square_mul (j := 2537) (a := (3 : ZMod 51973841)) (x := 20562969) (y := 47685279) s2537 (by decide +kernel)
  have s6344 : (3 : ZMod 51973841)^6344=24759450 := certificate_square (j := 3172) (a := (3 : ZMod 51973841)) (x := 26148564) (y := 24759450) s3172 (by decide +kernel)
  have s7092 : (3 : ZMod 51973841)^7092=47830951 := certificate_square (j := 3546) (a := (3 : ZMod 51973841)) (x := 21297578) (y := 47830951) s3546 (by decide +kernel)
  have s9160 : (3 : ZMod 51973841)^9160=31521736 := certificate_square (j := 4580) (a := (3 : ZMod 51973841)) (x := 20741625) (y := 31521736) s4580 (by decide +kernel)
  have s10151 : (3 : ZMod 51973841)^10151=18399455 := certificate_square_mul (j := 5075) (a := (3 : ZMod 51973841)) (x := 47685279) (y := 18399455) s5075 (by decide +kernel)
  have s12688 : (3 : ZMod 51973841)^12688=1158161 := certificate_square (j := 6344) (a := (3 : ZMod 51973841)) (x := 24759450) (y := 1158161) s6344 (by decide +kernel)
  have s14185 : (3 : ZMod 51973841)^14185=24429918 := certificate_square_mul (j := 7092) (a := (3 : ZMod 51973841)) (x := 47830951) (y := 24429918) s7092 (by decide +kernel)
  have s18320 : (3 : ZMod 51973841)^18320=8132565 := certificate_square (j := 9160) (a := (3 : ZMod 51973841)) (x := 31521736) (y := 8132565) s9160 (by decide +kernel)
  have s20302 : (3 : ZMod 51973841)^20302=15128965 := certificate_square (j := 10151) (a := (3 : ZMod 51973841)) (x := 18399455) (y := 15128965) s10151 (by decide +kernel)
  have s25377 : (3 : ZMod 51973841)^25377=40014020 := certificate_square_mul (j := 12688) (a := (3 : ZMod 51973841)) (x := 1158161) (y := 40014020) s12688 (by decide +kernel)
  have s28370 : (3 : ZMod 51973841)^28370=27925783 := certificate_square (j := 14185) (a := (3 : ZMod 51973841)) (x := 24429918) (y := 27925783) s14185 (by decide +kernel)
  have s40604 : (3 : ZMod 51973841)^40604=10571124 := certificate_square (j := 20302) (a := (3 : ZMod 51973841)) (x := 15128965) (y := 10571124) s20302 (by decide +kernel)
  have s50755 : (3 : ZMod 51973841)^50755=19764777 := certificate_square_mul (j := 25377) (a := (3 : ZMod 51973841)) (x := 40014020) (y := 19764777) s25377 (by decide +kernel)
  have s56740 : (3 : ZMod 51973841)^56740=10828598 := certificate_square (j := 28370) (a := (3 : ZMod 51973841)) (x := 27925783) (y := 10828598) s28370 (by decide +kernel)
  have s81209 : (3 : ZMod 51973841)^81209=4823125 := certificate_square_mul (j := 40604) (a := (3 : ZMod 51973841)) (x := 10571124) (y := 4823125) s40604 (by decide +kernel)
  have s101511 : (3 : ZMod 51973841)^101511=7348311 := certificate_square_mul (j := 50755) (a := (3 : ZMod 51973841)) (x := 19764777) (y := 7348311) s50755 (by decide +kernel)
  have s113480 : (3 : ZMod 51973841)^113480=40122458 := certificate_square (j := 56740) (a := (3 : ZMod 51973841)) (x := 10828598) (y := 40122458) s56740 (by decide +kernel)
  have s162418 : (3 : ZMod 51973841)^162418=31037004 := certificate_square (j := 81209) (a := (3 : ZMod 51973841)) (x := 4823125) (y := 31037004) s81209 (by decide +kernel)
  have s203022 : (3 : ZMod 51973841)^203022=24158022 := certificate_square (j := 101511) (a := (3 : ZMod 51973841)) (x := 7348311) (y := 24158022) s101511 (by decide +kernel)
  have s226960 : (3 : ZMod 51973841)^226960=27669787 := certificate_square (j := 113480) (a := (3 : ZMod 51973841)) (x := 40122458) (y := 27669787) s113480 (by decide +kernel)
  have s324836 : (3 : ZMod 51973841)^324836=26454017 := certificate_square (j := 162418) (a := (3 : ZMod 51973841)) (x := 31037004) (y := 26454017) s162418 (by decide +kernel)
  have s406045 : (3 : ZMod 51973841)^406045=32681497 := certificate_square_mul (j := 203022) (a := (3 : ZMod 51973841)) (x := 24158022) (y := 32681497) s203022 (by decide +kernel)
  have s649673 : (3 : ZMod 51973841)^649673=43834684 := certificate_square_mul (j := 324836) (a := (3 : ZMod 51973841)) (x := 26454017) (y := 43834684) s324836 (by decide +kernel)
  have s812091 : (3 : ZMod 51973841)^812091=11724479 := certificate_square_mul (j := 406045) (a := (3 : ZMod 51973841)) (x := 32681497) (y := 11724479) s406045 (by decide +kernel)
  have s1299346 : (3 : ZMod 51973841)^1299346=18932049 := certificate_square (j := 649673) (a := (3 : ZMod 51973841)) (x := 43834684) (y := 18932049) s649673 (by decide +kernel)
  have s1624182 : (3 : ZMod 51973841)^1624182=30635704 := certificate_square (j := 812091) (a := (3 : ZMod 51973841)) (x := 11724479) (y := 30635704) s812091 (by decide +kernel)
  have s2598692 : (3 : ZMod 51973841)^2598692=9269632 := certificate_square (j := 1299346) (a := (3 : ZMod 51973841)) (x := 18932049) (y := 9269632) s1299346 (by decide +kernel)
  have s3248365 : (3 : ZMod 51973841)^3248365=4525970 := certificate_square_mul (j := 1624182) (a := (3 : ZMod 51973841)) (x := 30635704) (y := 4525970) s1624182 (by decide +kernel)
  have s5197384 : (3 : ZMod 51973841)^5197384=12939128 := certificate_square (j := 2598692) (a := (3 : ZMod 51973841)) (x := 9269632) (y := 12939128) s2598692 (by decide +kernel)
  have s6496730 : (3 : ZMod 51973841)^6496730=6461411 := certificate_square (j := 3248365) (a := (3 : ZMod 51973841)) (x := 4525970) (y := 6461411) s3248365 (by decide +kernel)
  have s10394768 : (3 : ZMod 51973841)^10394768=38209929 := certificate_square (j := 5197384) (a := (3 : ZMod 51973841)) (x := 12939128) (y := 38209929) s5197384 (by decide +kernel)
  have s12993460 : (3 : ZMod 51973841)^12993460=25243236 := certificate_square (j := 6496730) (a := (3 : ZMod 51973841)) (x := 6461411) (y := 25243236) s6496730 (by decide +kernel)
  have s25986920 : (3 : ZMod 51973841)^25986920=51973840 := certificate_square (j := 12993460) (a := (3 : ZMod 51973841)) (x := 25243236) (y := 51973840) s12993460 (by decide +kernel)
  have s51973840 : (3 : ZMod 51973841)^51973840=1 := certificate_square (j := 25986920) (a := (3 : ZMod 51973841)) (x := 51973840) (y := 1) s25986920 (by decide +kernel)
  have v0 := s51973840
  have v1 := s25986920
  have v2 := s10394768
  have v3 := s226960
  have v4 := s18320
  apply lucas_primality 51973841 (3 : ZMod 51973841) v0
  intro q hq hd
  have fac : 51973841-1 = ([2,2,2,2,5,229,2837] : List ℕ).prod := by decide
  rw [fac] at hd
  have allPrime : ∀ r ∈ ([2,2,2,2,5,229,2837] : List ℕ), r.Prime := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
    · norm_num1
  have mem := certificate_prime_mem hq _ allPrime hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (3 : ZMod 51973841)^25986920 ≠ 1
    rw [v1]; decide
  · change (3 : ZMod 51973841)^25986920 ≠ 1
    rw [v1]; decide
  · change (3 : ZMod 51973841)^25986920 ≠ 1
    rw [v1]; decide
  · change (3 : ZMod 51973841)^25986920 ≠ 1
    rw [v1]; decide
  · change (3 : ZMod 51973841)^10394768 ≠ 1
    rw [v2]; decide
  · change (3 : ZMod 51973841)^226960 ≠ 1
    rw [v3]; decide
  · change (3 : ZMod 51973841)^18320 ≠ 1
    rw [v4]; decide

theorem certified_prime_40955386709 : Nat.Prime 40955386709 := by
  have s1 : (2 : ZMod 40955386709)^1 = 2 := pow_one _
  have s2 : (2 : ZMod 40955386709)^2=4 := certificate_square (j := 1) (a := (2 : ZMod 40955386709)) (x := 2) (y := 4) s1 (by decide +kernel)
  have s3 : (2 : ZMod 40955386709)^3=8 := certificate_square_mul (j := 1) (a := (2 : ZMod 40955386709)) (x := 2) (y := 8) s1 (by decide +kernel)
  have s4 : (2 : ZMod 40955386709)^4=16 := certificate_square (j := 2) (a := (2 : ZMod 40955386709)) (x := 4) (y := 16) s2 (by decide +kernel)
  have s6 : (2 : ZMod 40955386709)^6=64 := certificate_square (j := 3) (a := (2 : ZMod 40955386709)) (x := 8) (y := 64) s3 (by decide +kernel)
  have s9 : (2 : ZMod 40955386709)^9=512 := certificate_square_mul (j := 4) (a := (2 : ZMod 40955386709)) (x := 16) (y := 512) s4 (by decide +kernel)
  have s12 : (2 : ZMod 40955386709)^12=4096 := certificate_square (j := 6) (a := (2 : ZMod 40955386709)) (x := 64) (y := 4096) s6 (by decide +kernel)
  have s19 : (2 : ZMod 40955386709)^19=524288 := certificate_square_mul (j := 9) (a := (2 : ZMod 40955386709)) (x := 512) (y := 524288) s9 (by decide +kernel)
  have s24 : (2 : ZMod 40955386709)^24=16777216 := certificate_square (j := 12) (a := (2 : ZMod 40955386709)) (x := 4096) (y := 16777216) s12 (by decide +kernel)
  have s38 : (2 : ZMod 40955386709)^38=29145586690 := certificate_square (j := 19) (a := (2 : ZMod 40955386709)) (x := 524288) (y := 29145586690) s19 (by decide +kernel)
  have s49 : (2 : ZMod 40955386709)^49=18163106107 := certificate_square_mul (j := 24) (a := (2 : ZMod 40955386709)) (x := 16777216) (y := 18163106107) s24 (by decide +kernel)
  have s76 : (2 : ZMod 40955386709)^76=7454233766 := certificate_square (j := 38) (a := (2 : ZMod 40955386709)) (x := 29145586690) (y := 7454233766) s38 (by decide +kernel)
  have s98 : (2 : ZMod 40955386709)^98=21243404973 := certificate_square (j := 49) (a := (2 : ZMod 40955386709)) (x := 18163106107) (y := 21243404973) s49 (by decide +kernel)
  have s99 : (2 : ZMod 40955386709)^99=1531423237 := certificate_square_mul (j := 49) (a := (2 : ZMod 40955386709)) (x := 18163106107) (y := 1531423237) s49 (by decide +kernel)
  have s152 : (2 : ZMod 40955386709)^152=21472020180 := certificate_square (j := 76) (a := (2 : ZMod 40955386709)) (x := 7454233766) (y := 21472020180) s76 (by decide +kernel)
  have s197 : (2 : ZMod 40955386709)^197=15034617371 := certificate_square_mul (j := 98) (a := (2 : ZMod 40955386709)) (x := 21243404973) (y := 15034617371) s98 (by decide +kernel)
  have s198 : (2 : ZMod 40955386709)^198=30069234742 := certificate_square (j := 99) (a := (2 : ZMod 40955386709)) (x := 1531423237) (y := 30069234742) s99 (by decide +kernel)
  have s305 : (2 : ZMod 40955386709)^305=38639581138 := certificate_square_mul (j := 152) (a := (2 : ZMod 40955386709)) (x := 21472020180) (y := 38639581138) s152 (by decide +kernel)
  have s394 : (2 : ZMod 40955386709)^394=27483017919 := certificate_square (j := 197) (a := (2 : ZMod 40955386709)) (x := 15034617371) (y := 27483017919) s197 (by decide +kernel)
  have s396 : (2 : ZMod 40955386709)^396=28021298258 := certificate_square (j := 198) (a := (2 : ZMod 40955386709)) (x := 30069234742) (y := 28021298258) s198 (by decide +kernel)
  have s610 : (2 : ZMod 40955386709)^610=30035803648 := certificate_square (j := 305) (a := (2 : ZMod 40955386709)) (x := 38639581138) (y := 30035803648) s305 (by decide +kernel)
  have s788 : (2 : ZMod 40955386709)^788=9160258604 := certificate_square (j := 394) (a := (2 : ZMod 40955386709)) (x := 27483017919) (y := 9160258604) s394 (by decide +kernel)
  have s793 : (2 : ZMod 40955386709)^793=6440568365 := certificate_square_mul (j := 396) (a := (2 : ZMod 40955386709)) (x := 28021298258) (y := 6440568365) s396 (by decide +kernel)
  have s1220 : (2 : ZMod 40955386709)^1220=22305169072 := certificate_square (j := 610) (a := (2 : ZMod 40955386709)) (x := 30035803648) (y := 22305169072) s610 (by decide +kernel)
  have s1586 : (2 : ZMod 40955386709)^1586=39099930813 := certificate_square (j := 793) (a := (2 : ZMod 40955386709)) (x := 6440568365) (y := 39099930813) s793 (by decide +kernel)
  have s2441 : (2 : ZMod 40955386709)^2441=1152124628 := certificate_square_mul (j := 1220) (a := (2 : ZMod 40955386709)) (x := 22305169072) (y := 1152124628) s1220 (by decide +kernel)
  have s3172 : (2 : ZMod 40955386709)^3172=17603815831 := certificate_square (j := 1586) (a := (2 : ZMod 40955386709)) (x := 39099930813) (y := 17603815831) s1586 (by decide +kernel)
  have s4882 : (2 : ZMod 40955386709)^4882=3694833735 := certificate_square (j := 2441) (a := (2 : ZMod 40955386709)) (x := 1152124628) (y := 3694833735) s2441 (by decide +kernel)
  have s6344 : (2 : ZMod 40955386709)^6344=30506380689 := certificate_square (j := 3172) (a := (2 : ZMod 40955386709)) (x := 17603815831) (y := 30506380689) s3172 (by decide +kernel)
  have s9764 : (2 : ZMod 40955386709)^9764=36082218366 := certificate_square (j := 4882) (a := (2 : ZMod 40955386709)) (x := 3694833735) (y := 36082218366) s4882 (by decide +kernel)
  have s12688 : (2 : ZMod 40955386709)^12688=33188767396 := certificate_square (j := 6344) (a := (2 : ZMod 40955386709)) (x := 30506380689) (y := 33188767396) s6344 (by decide +kernel)
  have s19529 : (2 : ZMod 40955386709)^19529=9687494760 := certificate_square_mul (j := 9764) (a := (2 : ZMod 40955386709)) (x := 36082218366) (y := 9687494760) s9764 (by decide +kernel)
  have s25377 : (2 : ZMod 40955386709)^25377=4113866993 := certificate_square_mul (j := 12688) (a := (2 : ZMod 40955386709)) (x := 33188767396) (y := 4113866993) s12688 (by decide +kernel)
  have s39058 : (2 : ZMod 40955386709)^39058=23332342541 := certificate_square (j := 19529) (a := (2 : ZMod 40955386709)) (x := 9687494760) (y := 23332342541) s19529 (by decide +kernel)
  have s50755 : (2 : ZMod 40955386709)^50755=23437535995 := certificate_square_mul (j := 25377) (a := (2 : ZMod 40955386709)) (x := 4113866993) (y := 23437535995) s25377 (by decide +kernel)
  have s78116 : (2 : ZMod 40955386709)^78116=33386882136 := certificate_square (j := 39058) (a := (2 : ZMod 40955386709)) (x := 23332342541) (y := 33386882136) s39058 (by decide +kernel)
  have s101511 : (2 : ZMod 40955386709)^101511=18488927744 := certificate_square_mul (j := 50755) (a := (2 : ZMod 40955386709)) (x := 23437535995) (y := 18488927744) s50755 (by decide +kernel)
  have s156232 : (2 : ZMod 40955386709)^156232=21686252169 := certificate_square (j := 78116) (a := (2 : ZMod 40955386709)) (x := 33386882136) (y := 21686252169) s78116 (by decide +kernel)
  have s203022 : (2 : ZMod 40955386709)^203022=28037049842 := certificate_square (j := 101511) (a := (2 : ZMod 40955386709)) (x := 18488927744) (y := 28037049842) s101511 (by decide +kernel)
  have s312464 : (2 : ZMod 40955386709)^312464=39067201910 := certificate_square (j := 156232) (a := (2 : ZMod 40955386709)) (x := 21686252169) (y := 39067201910) s156232 (by decide +kernel)
  have s406045 : (2 : ZMod 40955386709)^406045=40513515935 := certificate_square_mul (j := 203022) (a := (2 : ZMod 40955386709)) (x := 28037049842) (y := 40513515935) s203022 (by decide +kernel)
  have s624929 : (2 : ZMod 40955386709)^624929=5623191555 := certificate_square_mul (j := 312464) (a := (2 : ZMod 40955386709)) (x := 39067201910) (y := 5623191555) s312464 (by decide +kernel)
  have s812091 : (2 : ZMod 40955386709)^812091=24585533566 := certificate_square_mul (j := 406045) (a := (2 : ZMod 40955386709)) (x := 40513515935) (y := 24585533566) s406045 (by decide +kernel)
  have s1249859 : (2 : ZMod 40955386709)^1249859=7905909928 := certificate_square_mul (j := 624929) (a := (2 : ZMod 40955386709)) (x := 5623191555) (y := 7905909928) s624929 (by decide +kernel)
  have s1624182 : (2 : ZMod 40955386709)^1624182=37064414934 := certificate_square (j := 812091) (a := (2 : ZMod 40955386709)) (x := 24585533566) (y := 37064414934) s812091 (by decide +kernel)
  have s2499718 : (2 : ZMod 40955386709)^2499718=4866542083 := certificate_square (j := 1249859) (a := (2 : ZMod 40955386709)) (x := 7905909928) (y := 4866542083) s1249859 (by decide +kernel)
  have s3248365 : (2 : ZMod 40955386709)^3248365=22807442136 := certificate_square_mul (j := 1624182) (a := (2 : ZMod 40955386709)) (x := 37064414934) (y := 22807442136) s1624182 (by decide +kernel)
  have s4999436 : (2 : ZMod 40955386709)^4999436=18210883201 := certificate_square (j := 2499718) (a := (2 : ZMod 40955386709)) (x := 4866542083) (y := 18210883201) s2499718 (by decide +kernel)
  have s6496730 : (2 : ZMod 40955386709)^6496730=28199542415 := certificate_square (j := 3248365) (a := (2 : ZMod 40955386709)) (x := 22807442136) (y := 28199542415) s3248365 (by decide +kernel)
  have s9998873 : (2 : ZMod 40955386709)^9998873=11952191759 := certificate_square_mul (j := 4999436) (a := (2 : ZMod 40955386709)) (x := 18210883201) (y := 11952191759) s4999436 (by decide +kernel)
  have s12993460 : (2 : ZMod 40955386709)^12993460=28117127104 := certificate_square (j := 6496730) (a := (2 : ZMod 40955386709)) (x := 28199542415) (y := 28117127104) s6496730 (by decide +kernel)
  have s19997747 : (2 : ZMod 40955386709)^19997747=15213995347 := certificate_square_mul (j := 9998873) (a := (2 : ZMod 40955386709)) (x := 11952191759) (y := 15213995347) s9998873 (by decide +kernel)
  have s25986920 : (2 : ZMod 40955386709)^25986920=14664836230 := certificate_square (j := 12993460) (a := (2 : ZMod 40955386709)) (x := 28117127104) (y := 14664836230) s12993460 (by decide +kernel)
  have s39995494 : (2 : ZMod 40955386709)^39995494=26496639163 := certificate_square (j := 19997747) (a := (2 : ZMod 40955386709)) (x := 15213995347) (y := 26496639163) s19997747 (by decide +kernel)
  have s51973841 : (2 : ZMod 40955386709)^51973841=157700882 := certificate_square_mul (j := 25986920) (a := (2 : ZMod 40955386709)) (x := 14664836230) (y := 157700882) s25986920 (by decide +kernel)
  have s79990989 : (2 : ZMod 40955386709)^79990989=16561706221 := certificate_square_mul (j := 39995494) (a := (2 : ZMod 40955386709)) (x := 26496639163) (y := 16561706221) s39995494 (by decide +kernel)
  have s103947682 : (2 : ZMod 40955386709)^103947682=23935338309 := certificate_square (j := 51973841) (a := (2 : ZMod 40955386709)) (x := 157700882) (y := 23935338309) s51973841 (by decide +kernel)
  have s159981979 : (2 : ZMod 40955386709)^159981979=39918772113 := certificate_square_mul (j := 79990989) (a := (2 : ZMod 40955386709)) (x := 16561706221) (y := 39918772113) s79990989 (by decide +kernel)
  have s207895364 : (2 : ZMod 40955386709)^207895364=21516701332 := certificate_square (j := 103947682) (a := (2 : ZMod 40955386709)) (x := 23935338309) (y := 21516701332) s103947682 (by decide +kernel)
  have s319963958 : (2 : ZMod 40955386709)^319963958=35941172795 := certificate_square (j := 159981979) (a := (2 : ZMod 40955386709)) (x := 39918772113) (y := 35941172795) s159981979 (by decide +kernel)
  have s639927917 : (2 : ZMod 40955386709)^639927917=35406578434 := certificate_square_mul (j := 319963958) (a := (2 : ZMod 40955386709)) (x := 35941172795) (y := 35406578434) s319963958 (by decide +kernel)
  have s1279855834 : (2 : ZMod 40955386709)^1279855834=37281935308 := certificate_square (j := 639927917) (a := (2 : ZMod 40955386709)) (x := 35406578434) (y := 37281935308) s639927917 (by decide +kernel)
  have s2559711669 : (2 : ZMod 40955386709)^2559711669=31212672412 := certificate_square_mul (j := 1279855834) (a := (2 : ZMod 40955386709)) (x := 37281935308) (y := 31212672412) s1279855834 (by decide +kernel)
  have s5119423338 : (2 : ZMod 40955386709)^5119423338=25224143301 := certificate_square (j := 2559711669) (a := (2 : ZMod 40955386709)) (x := 31212672412) (y := 25224143301) s2559711669 (by decide +kernel)
  have s10238846677 : (2 : ZMod 40955386709)^10238846677=9492899892 := certificate_square_mul (j := 5119423338) (a := (2 : ZMod 40955386709)) (x := 25224143301) (y := 9492899892) s5119423338 (by decide +kernel)
  have s20477693354 : (2 : ZMod 40955386709)^20477693354=40955386708 := certificate_square (j := 10238846677) (a := (2 : ZMod 40955386709)) (x := 9492899892) (y := 40955386708) s10238846677 (by decide +kernel)
  have s40955386708 : (2 : ZMod 40955386709)^40955386708=1 := certificate_square (j := 20477693354) (a := (2 : ZMod 40955386709)) (x := 40955386708) (y := 1) s20477693354 (by decide +kernel)
  have v0 := s40955386708
  have v1 := s20477693354
  have v2 := s207895364
  have v3 := s788
  apply lucas_primality 40955386709 (2 : ZMod 40955386709) v0
  intro q hq hd
  have fac : 40955386709-1 = ([2,2,197,51973841] : List ℕ).prod := by decide
  rw [fac] at hd
  have allPrime : ∀ r ∈ ([2,2,197,51973841] : List ℕ), r.Prime := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact certified_prime_51973841
  have mem := certificate_prime_mem hq _ allPrime hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change (2 : ZMod 40955386709)^20477693354 ≠ 1
    rw [v1]; decide
  · change (2 : ZMod 40955386709)^20477693354 ≠ 1
    rw [v1]; decide
  · change (2 : ZMod 40955386709)^207895364 ≠ 1
    rw [v2]; decide
  · change (2 : ZMod 40955386709)^788 ≠ 1
    rw [v3]; decide

theorem certified_prime_19412853300067 : Nat.Prime 19412853300067 := by
  have s1 : (2 : ZMod 19412853300067)^1 = 2 := pow_one _
  have s2 : (2 : ZMod 19412853300067)^2=4 := certificate_square (j := 1) (a := (2 : ZMod 19412853300067)) (x := 2) (y := 4) s1 (by decide +kernel)
  have s3 : (2 : ZMod 19412853300067)^3=8 := certificate_square_mul (j := 1) (a := (2 : ZMod 19412853300067)) (x := 2) (y := 8) s1 (by decide +kernel)
  have s4 : (2 : ZMod 19412853300067)^4=16 := certificate_square (j := 2) (a := (2 : ZMod 19412853300067)) (x := 4) (y := 16) s2 (by decide +kernel)
  have s5 : (2 : ZMod 19412853300067)^5=32 := certificate_square_mul (j := 2) (a := (2 : ZMod 19412853300067)) (x := 4) (y := 32) s2 (by decide +kernel)
  have s7 : (2 : ZMod 19412853300067)^7=128 := certificate_square_mul (j := 3) (a := (2 : ZMod 19412853300067)) (x := 8) (y := 128) s3 (by decide +kernel)
  have s8 : (2 : ZMod 19412853300067)^8=256 := certificate_square (j := 4) (a := (2 : ZMod 19412853300067)) (x := 16) (y := 256) s4 (by decide +kernel)
  have s11 : (2 : ZMod 19412853300067)^11=2048 := certificate_square_mul (j := 5) (a := (2 : ZMod 19412853300067)) (x := 32) (y := 2048) s5 (by decide +kernel)
  have s14 : (2 : ZMod 19412853300067)^14=16384 := certificate_square (j := 7) (a := (2 : ZMod 19412853300067)) (x := 128) (y := 16384) s7 (by decide +kernel)
  have s17 : (2 : ZMod 19412853300067)^17=131072 := certificate_square_mul (j := 8) (a := (2 : ZMod 19412853300067)) (x := 256) (y := 131072) s8 (by decide +kernel)
  have s23 : (2 : ZMod 19412853300067)^23=8388608 := certificate_square_mul (j := 11) (a := (2 : ZMod 19412853300067)) (x := 2048) (y := 8388608) s11 (by decide +kernel)
  have s28 : (2 : ZMod 19412853300067)^28=268435456 := certificate_square (j := 14) (a := (2 : ZMod 19412853300067)) (x := 16384) (y := 268435456) s14 (by decide +kernel)
  have s29 : (2 : ZMod 19412853300067)^29=536870912 := certificate_square_mul (j := 14) (a := (2 : ZMod 19412853300067)) (x := 16384) (y := 536870912) s14 (by decide +kernel)
  have s35 : (2 : ZMod 19412853300067)^35=34359738368 := certificate_square_mul (j := 17) (a := (2 : ZMod 19412853300067)) (x := 131072) (y := 34359738368) s17 (by decide +kernel)
  have s47 : (2 : ZMod 19412853300067)^47=4847515254859 := certificate_square_mul (j := 23) (a := (2 : ZMod 19412853300067)) (x := 8388608) (y := 4847515254859) s23 (by decide +kernel)
  have s57 : (2 : ZMod 19412853300067)^57=13578029458531 := certificate_square_mul (j := 28) (a := (2 : ZMod 19412853300067)) (x := 268435456) (y := 13578029458531) s28 (by decide +kernel)
  have s59 : (2 : ZMod 19412853300067)^59=15486411233990 := certificate_square_mul (j := 29) (a := (2 : ZMod 19412853300067)) (x := 536870912) (y := 15486411233990) s29 (by decide +kernel)
  have s70 : (2 : ZMod 19412853300067)^70=14980768202109 := certificate_square (j := 35) (a := (2 : ZMod 19412853300067)) (x := 34359738368) (y := 14980768202109) s35 (by decide +kernel)
  have s94 : (2 : ZMod 19412853300067)^94=12444795708656 := certificate_square (j := 47) (a := (2 : ZMod 19412853300067)) (x := 4847515254859) (y := 12444795708656) s47 (by decide +kernel)
  have s114 : (2 : ZMod 19412853300067)^114=13529547936523 := certificate_square (j := 57) (a := (2 : ZMod 19412853300067)) (x := 13578029458531) (y := 13529547936523) s57 (by decide +kernel)
  have s118 : (2 : ZMod 19412853300067)^118=2931380683631 := certificate_square (j := 59) (a := (2 : ZMod 19412853300067)) (x := 15486411233990) (y := 2931380683631) s59 (by decide +kernel)
  have s141 : (2 : ZMod 19412853300067)^141=417117506949 := certificate_square_mul (j := 70) (a := (2 : ZMod 19412853300067)) (x := 14980768202109) (y := 417117506949) s70 (by decide +kernel)
  have s188 : (2 : ZMod 19412853300067)^188=7929503353590 := certificate_square (j := 94) (a := (2 : ZMod 19412853300067)) (x := 12444795708656) (y := 7929503353590) s94 (by decide +kernel)
  have s228 : (2 : ZMod 19412853300067)^228=7315969667402 := certificate_square (j := 114) (a := (2 : ZMod 19412853300067)) (x := 13529547936523) (y := 7315969667402) s114 (by decide +kernel)
  have s237 : (2 : ZMod 19412853300067)^237=18508636096960 := certificate_square_mul (j := 118) (a := (2 : ZMod 19412853300067)) (x := 2931380683631) (y := 18508636096960) s118 (by decide +kernel)
  have s282 : (2 : ZMod 19412853300067)^282=980498546197 := certificate_square (j := 141) (a := (2 : ZMod 19412853300067)) (x := 417117506949) (y := 980498546197) s141 (by decide +kernel)
  have s376 : (2 : ZMod 19412853300067)^376=1051801780047 := certificate_square (j := 188) (a := (2 : ZMod 19412853300067)) (x := 7929503353590) (y := 1051801780047) s188 (by decide +kernel)
  have s457 : (2 : ZMod 19412853300067)^457=12816906688794 := certificate_square_mul (j := 228) (a := (2 : ZMod 19412853300067)) (x := 7315969667402) (y := 12816906688794) s228 (by decide +kernel)
  have s474 : (2 : ZMod 19412853300067)^474=7507485709189 := certificate_square (j := 237) (a := (2 : ZMod 19412853300067)) (x := 18508636096960) (y := 7507485709189) s237 (by decide +kernel)
  have s564 : (2 : ZMod 19412853300067)^564=253600175213 := certificate_square (j := 282) (a := (2 : ZMod 19412853300067)) (x := 980498546197) (y := 253600175213) s282 (by decide +kernel)
  have s753 : (2 : ZMod 19412853300067)^753=1190018803533 := certificate_square_mul (j := 376) (a := (2 : ZMod 19412853300067)) (x := 1051801780047) (y := 1190018803533) s376 (by decide +kernel)
  have s915 : (2 : ZMod 19412853300067)^915=14920583234164 := certificate_square_mul (j := 457) (a := (2 : ZMod 19412853300067)) (x := 12816906688794) (y := 14920583234164) s457 (by decide +kernel)
  have s1129 : (2 : ZMod 19412853300067)^1129=12016687260757 := certificate_square_mul (j := 564) (a := (2 : ZMod 19412853300067)) (x := 253600175213) (y := 12016687260757) s564 (by decide +kernel)
  have s1506 : (2 : ZMod 19412853300067)^1506=2581595701755 := certificate_square (j := 753) (a := (2 : ZMod 19412853300067)) (x := 1190018803533) (y := 2581595701755) s753 (by decide +kernel)
  have s1830 : (2 : ZMod 19412853300067)^1830=15434479487823 := certificate_square (j := 915) (a := (2 : ZMod 19412853300067)) (x := 14920583234164) (y := 15434479487823) s915 (by decide +kernel)
  have s2259 : (2 : ZMod 19412853300067)^2259=4439504209168 := certificate_square_mul (j := 1129) (a := (2 : ZMod 19412853300067)) (x := 12016687260757) (y := 4439504209168) s1129 (by decide +kernel)
  have s3013 : (2 : ZMod 19412853300067)^3013=18043154098441 := certificate_square_mul (j := 1506) (a := (2 : ZMod 19412853300067)) (x := 2581595701755) (y := 18043154098441) s1506 (by decide +kernel)
  have s3661 : (2 : ZMod 19412853300067)^3661=11686165839732 := certificate_square_mul (j := 1830) (a := (2 : ZMod 19412853300067)) (x := 15434479487823) (y := 11686165839732) s1830 (by decide +kernel)
  have s4519 : (2 : ZMod 19412853300067)^4519=18077660674755 := certificate_square_mul (j := 2259) (a := (2 : ZMod 19412853300067)) (x := 4439504209168) (y := 18077660674755) s2259 (by decide +kernel)
  have s6026 : (2 : ZMod 19412853300067)^6026=12282528348390 := certificate_square (j := 3013) (a := (2 : ZMod 19412853300067)) (x := 18043154098441) (y := 12282528348390) s3013 (by decide +kernel)
  have s7323 : (2 : ZMod 19412853300067)^7323=17621095696180 := certificate_square_mul (j := 3661) (a := (2 : ZMod 19412853300067)) (x := 11686165839732) (y := 17621095696180) s3661 (by decide +kernel)
  have s9039 : (2 : ZMod 19412853300067)^9039=6041102449789 := certificate_square_mul (j := 4519) (a := (2 : ZMod 19412853300067)) (x := 18077660674755) (y := 6041102449789) s4519 (by decide +kernel)
  have s12053 : (2 : ZMod 19412853300067)^12053=912569998172 := certificate_square_mul (j := 6026) (a := (2 : ZMod 19412853300067)) (x := 12282528348390) (y := 912569998172) s6026 (by decide +kernel)
  have s14646 : (2 : ZMod 19412853300067)^14646=5109371112566 := certificate_square (j := 7323) (a := (2 : ZMod 19412853300067)) (x := 17621095696180) (y := 5109371112566) s7323 (by decide +kernel)
  have s18079 : (2 : ZMod 19412853300067)^18079=5429080208328 := certificate_square_mul (j := 9039) (a := (2 : ZMod 19412853300067)) (x := 6041102449789) (y := 5429080208328) s9039 (by decide +kernel)
  have s24106 : (2 : ZMod 19412853300067)^24106=18709221425149 := certificate_square (j := 12053) (a := (2 : ZMod 19412853300067)) (x := 912569998172) (y := 18709221425149) s12053 (by decide +kernel)
  have s29293 : (2 : ZMod 19412853300067)^29293=16866518312315 := certificate_square_mul (j := 14646) (a := (2 : ZMod 19412853300067)) (x := 5109371112566) (y := 16866518312315) s14646 (by decide +kernel)
  have s36159 : (2 : ZMod 19412853300067)^36159=8179286088913 := certificate_square_mul (j := 18079) (a := (2 : ZMod 19412853300067)) (x := 5429080208328) (y := 8179286088913) s18079 (by decide +kernel)
  have s48212 : (2 : ZMod 19412853300067)^48212=17500614220139 := certificate_square (j := 24106) (a := (2 : ZMod 19412853300067)) (x := 18709221425149) (y := 17500614220139) s24106 (by decide +kernel)
  have s58587 : (2 : ZMod 19412853300067)^58587=1654271728401 := certificate_square_mul (j := 29293) (a := (2 : ZMod 19412853300067)) (x := 16866518312315) (y := 1654271728401) s29293 (by decide +kernel)
  have s72318 : (2 : ZMod 19412853300067)^72318=846407737272 := certificate_square (j := 36159) (a := (2 : ZMod 19412853300067)) (x := 8179286088913) (y := 846407737272) s36159 (by decide +kernel)
  have s96424 : (2 : ZMod 19412853300067)^96424=18917824998221 := certificate_square (j := 48212) (a := (2 : ZMod 19412853300067)) (x := 17500614220139) (y := 18917824998221) s48212 (by decide +kernel)
  have s117174 : (2 : ZMod 19412853300067)^117174=12781946111857 := certificate_square (j := 58587) (a := (2 : ZMod 19412853300067)) (x := 1654271728401) (y := 12781946111857) s58587 (by decide +kernel)
  have s144637 : (2 : ZMod 19412853300067)^144637=3622159494779 := certificate_square_mul (j := 72318) (a := (2 : ZMod 19412853300067)) (x := 846407737272) (y := 3622159494779) s72318 (by decide +kernel)
  have s192849 : (2 : ZMod 19412853300067)^192849=11360576153675 := certificate_square_mul (j := 96424) (a := (2 : ZMod 19412853300067)) (x := 18917824998221) (y := 11360576153675) s96424 (by decide +kernel)
  have s234348 : (2 : ZMod 19412853300067)^234348=7926641788727 := certificate_square (j := 117174) (a := (2 : ZMod 19412853300067)) (x := 12781946111857) (y := 7926641788727) s117174 (by decide +kernel)
  have s289274 : (2 : ZMod 19412853300067)^289274=8255173006039 := certificate_square (j := 144637) (a := (2 : ZMod 19412853300067)) (x := 3622159494779) (y := 8255173006039) s144637 (by decide +kernel)
  have s385698 : (2 : ZMod 19412853300067)^385698=4887077994883 := certificate_square (j := 192849) (a := (2 : ZMod 19412853300067)) (x := 11360576153675) (y := 4887077994883) s192849 (by decide +kernel)
  have s468697 : (2 : ZMod 19412853300067)^468697=2313298352135 := certificate_square_mul (j := 234348) (a := (2 : ZMod 19412853300067)) (x := 7926641788727) (y := 2313298352135) s234348 (by decide +kernel)
  have s578548 : (2 : ZMod 19412853300067)^578548=5476806330410 := certificate_square (j := 289274) (a := (2 : ZMod 19412853300067)) (x := 8255173006039) (y := 5476806330410) s289274 (by decide +kernel)
  have s771397 : (2 : ZMod 19412853300067)^771397=18973790837600 := certificate_square_mul (j := 385698) (a := (2 : ZMod 19412853300067)) (x := 4887077994883) (y := 18973790837600) s385698 (by decide +kernel)
  have s937394 : (2 : ZMod 19412853300067)^937394=13683654323199 := certificate_square (j := 468697) (a := (2 : ZMod 19412853300067)) (x := 2313298352135) (y := 13683654323199) s468697 (by decide +kernel)
  have s1157096 : (2 : ZMod 19412853300067)^1157096=13741969847927 := certificate_square (j := 578548) (a := (2 : ZMod 19412853300067)) (x := 5476806330410) (y := 13741969847927) s578548 (by decide +kernel)
  have s1542794 : (2 : ZMod 19412853300067)^1542794=1891706584146 := certificate_square (j := 771397) (a := (2 : ZMod 19412853300067)) (x := 18973790837600) (y := 1891706584146) s771397 (by decide +kernel)
  have s1874788 : (2 : ZMod 19412853300067)^1874788=11405595949284 := certificate_square (j := 937394) (a := (2 : ZMod 19412853300067)) (x := 13683654323199) (y := 11405595949284) s937394 (by decide +kernel)
  have s2314192 : (2 : ZMod 19412853300067)^2314192=647858115801 := certificate_square (j := 1157096) (a := (2 : ZMod 19412853300067)) (x := 13741969847927) (y := 647858115801) s1157096 (by decide +kernel)
  have s3085589 : (2 : ZMod 19412853300067)^3085589=5258480409398 := certificate_square_mul (j := 1542794) (a := (2 : ZMod 19412853300067)) (x := 1891706584146) (y := 5258480409398) s1542794 (by decide +kernel)
  have s3749577 : (2 : ZMod 19412853300067)^3749577=16300556441154 := certificate_square_mul (j := 1874788) (a := (2 : ZMod 19412853300067)) (x := 11405595949284) (y := 16300556441154) s1874788 (by decide +kernel)
  have s4628384 : (2 : ZMod 19412853300067)^4628384=12111298090787 := certificate_square (j := 2314192) (a := (2 : ZMod 19412853300067)) (x := 647858115801) (y := 12111298090787) s2314192 (by decide +kernel)
  have s6171179 : (2 : ZMod 19412853300067)^6171179=79152252011 := certificate_square_mul (j := 3085589) (a := (2 : ZMod 19412853300067)) (x := 5258480409398) (y := 79152252011) s3085589 (by decide +kernel)
  have s7499155 : (2 : ZMod 19412853300067)^7499155=2360958732640 := certificate_square_mul (j := 3749577) (a := (2 : ZMod 19412853300067)) (x := 16300556441154) (y := 2360958732640) s3749577 (by decide +kernel)
  have s9256769 : (2 : ZMod 19412853300067)^9256769=10892234731564 := certificate_square_mul (j := 4628384) (a := (2 : ZMod 19412853300067)) (x := 12111298090787) (y := 10892234731564) s4628384 (by decide +kernel)
  have s12342359 : (2 : ZMod 19412853300067)^12342359=1610701183245 := certificate_square_mul (j := 6171179) (a := (2 : ZMod 19412853300067)) (x := 79152252011) (y := 1610701183245) s6171179 (by decide +kernel)
  have s14998310 : (2 : ZMod 19412853300067)^14998310=9396972905865 := certificate_square (j := 7499155) (a := (2 : ZMod 19412853300067)) (x := 2360958732640) (y := 9396972905865) s7499155 (by decide +kernel)
  have s18513539 : (2 : ZMod 19412853300067)^18513539=7162174107841 := certificate_square_mul (j := 9256769) (a := (2 : ZMod 19412853300067)) (x := 10892234731564) (y := 7162174107841) s9256769 (by decide +kernel)
  have s24684719 : (2 : ZMod 19412853300067)^24684719=12570855446973 := certificate_square_mul (j := 12342359) (a := (2 : ZMod 19412853300067)) (x := 1610701183245) (y := 12570855446973) s12342359 (by decide +kernel)
  have s29996621 : (2 : ZMod 19412853300067)^29996621=4323361868338 := certificate_square_mul (j := 14998310) (a := (2 : ZMod 19412853300067)) (x := 9396972905865) (y := 4323361868338) s14998310 (by decide +kernel)
  have s37027079 : (2 : ZMod 19412853300067)^37027079=18206139598521 := certificate_square_mul (j := 18513539) (a := (2 : ZMod 19412853300067)) (x := 7162174107841) (y := 18206139598521) s18513539 (by decide +kernel)
  have s49369438 : (2 : ZMod 19412853300067)^49369438=1757476941594 := certificate_square (j := 24684719) (a := (2 : ZMod 19412853300067)) (x := 12570855446973) (y := 1757476941594) s24684719 (by decide +kernel)
  have s59993242 : (2 : ZMod 19412853300067)^59993242=6120446203128 := certificate_square (j := 29996621) (a := (2 : ZMod 19412853300067)) (x := 4323361868338) (y := 6120446203128) s29996621 (by decide +kernel)
  have s74054158 : (2 : ZMod 19412853300067)^74054158=3215443971810 := certificate_square (j := 37027079) (a := (2 : ZMod 19412853300067)) (x := 18206139598521) (y := 3215443971810) s37027079 (by decide +kernel)
  have s98738877 : (2 : ZMod 19412853300067)^98738877=8500665793679 := certificate_square_mul (j := 49369438) (a := (2 : ZMod 19412853300067)) (x := 1757476941594) (y := 8500665793679) s49369438 (by decide +kernel)
  have s119986484 : (2 : ZMod 19412853300067)^119986484=10173137909074 := certificate_square (j := 59993242) (a := (2 : ZMod 19412853300067)) (x := 6120446203128) (y := 10173137909074) s59993242 (by decide +kernel)
  have s148108316 : (2 : ZMod 19412853300067)^148108316=3717674422603 := certificate_square (j := 74054158) (a := (2 : ZMod 19412853300067)) (x := 3215443971810) (y := 3717674422603) s74054158 (by decide +kernel)
  have s197477755 : (2 : ZMod 19412853300067)^197477755=2436368980695 := certificate_square_mul (j := 98738877) (a := (2 : ZMod 19412853300067)) (x := 8500665793679) (y := 2436368980695) s98738877 (by decide +kernel)
  have s239972968 : (2 : ZMod 19412853300067)^239972968=13878212506947 := certificate_square (j := 119986484) (a := (2 : ZMod 19412853300067)) (x := 10173137909074) (y := 13878212506947) s119986484 (by decide +kernel)
  have s296216633 : (2 : ZMod 19412853300067)^296216633=354643150297 := certificate_square_mul (j := 148108316) (a := (2 : ZMod 19412853300067)) (x := 3717674422603) (y := 354643150297) s148108316 (by decide +kernel)
  have s394955511 : (2 : ZMod 19412853300067)^394955511=18715129968233 := certificate_square_mul (j := 197477755) (a := (2 : ZMod 19412853300067)) (x := 2436368980695) (y := 18715129968233) s197477755 (by decide +kernel)
  have s479945937 : (2 : ZMod 19412853300067)^479945937=15021811140640 := certificate_square_mul (j := 239972968) (a := (2 : ZMod 19412853300067)) (x := 13878212506947) (y := 15021811140640) s239972968 (by decide +kernel)
  have s592433267 : (2 : ZMod 19412853300067)^592433267=16469021863447 := certificate_square_mul (j := 296216633) (a := (2 : ZMod 19412853300067)) (x := 354643150297) (y := 16469021863447) s296216633 (by decide +kernel)
  have s789911022 : (2 : ZMod 19412853300067)^789911022=10053782448060 := certificate_square (j := 394955511) (a := (2 : ZMod 19412853300067)) (x := 18715129968233) (y := 10053782448060) s394955511 (by decide +kernel)
  have s959891875 : (2 : ZMod 19412853300067)^959891875=18764652262455 := certificate_square_mul (j := 479945937) (a := (2 : ZMod 19412853300067)) (x := 15021811140640) (y := 18764652262455) s479945937 (by decide +kernel)
  have s1184866534 : (2 : ZMod 19412853300067)^1184866534=11536229940987 := certificate_square (j := 592433267) (a := (2 : ZMod 19412853300067)) (x := 16469021863447) (y := 11536229940987) s592433267 (by decide +kernel)
  have s1579822045 : (2 : ZMod 19412853300067)^1579822045=19149768372390 := certificate_square_mul (j := 789911022) (a := (2 : ZMod 19412853300067)) (x := 10053782448060) (y := 19149768372390) s789911022 (by decide +kernel)
  have s1919783751 : (2 : ZMod 19412853300067)^1919783751=11578611804681 := certificate_square_mul (j := 959891875) (a := (2 : ZMod 19412853300067)) (x := 18764652262455) (y := 11578611804681) s959891875 (by decide +kernel)
  have s2369733068 : (2 : ZMod 19412853300067)^2369733068=17723189105908 := certificate_square (j := 1184866534) (a := (2 : ZMod 19412853300067)) (x := 11536229940987) (y := 17723189105908) s1184866534 (by decide +kernel)
  have s3159644091 : (2 : ZMod 19412853300067)^3159644091=4868832400173 := certificate_square_mul (j := 1579822045) (a := (2 : ZMod 19412853300067)) (x := 19149768372390) (y := 4868832400173) s1579822045 (by decide +kernel)
  have s3839567503 : (2 : ZMod 19412853300067)^3839567503=11016526948983 := certificate_square_mul (j := 1919783751) (a := (2 : ZMod 19412853300067)) (x := 11578611804681) (y := 11016526948983) s1919783751 (by decide +kernel)
  have s4739466137 : (2 : ZMod 19412853300067)^4739466137=2199735350749 := certificate_square_mul (j := 2369733068) (a := (2 : ZMod 19412853300067)) (x := 17723189105908) (y := 2199735350749) s2369733068 (by decide +kernel)
  have s6319288183 : (2 : ZMod 19412853300067)^6319288183=3061447998503 := certificate_square_mul (j := 3159644091) (a := (2 : ZMod 19412853300067)) (x := 4868832400173) (y := 3061447998503) s3159644091 (by decide +kernel)
  have s7679135007 : (2 : ZMod 19412853300067)^7679135007=18788674277674 := certificate_square_mul (j := 3839567503) (a := (2 : ZMod 19412853300067)) (x := 11016526948983) (y := 18788674277674) s3839567503 (by decide +kernel)
  have s9478932275 : (2 : ZMod 19412853300067)^9478932275=1472603135910 := certificate_square_mul (j := 4739466137) (a := (2 : ZMod 19412853300067)) (x := 2199735350749) (y := 1472603135910) s4739466137 (by decide +kernel)
  have s12638576367 : (2 : ZMod 19412853300067)^12638576367=9895431052773 := certificate_square_mul (j := 6319288183) (a := (2 : ZMod 19412853300067)) (x := 3061447998503) (y := 9895431052773) s6319288183 (by decide +kernel)
  have s15358270015 : (2 : ZMod 19412853300067)^15358270015=1849480881338 := certificate_square_mul (j := 7679135007) (a := (2 : ZMod 19412853300067)) (x := 18788674277674) (y := 1849480881338) s7679135007 (by decide +kernel)
  have s18957864550 : (2 : ZMod 19412853300067)^18957864550=8422823763598 := certificate_square (j := 9478932275) (a := (2 : ZMod 19412853300067)) (x := 1472603135910) (y := 8422823763598) s9478932275 (by decide +kernel)
  have s25277152734 : (2 : ZMod 19412853300067)^25277152734=12151706926988 := certificate_square (j := 12638576367) (a := (2 : ZMod 19412853300067)) (x := 9895431052773) (y := 12151706926988) s12638576367 (by decide +kernel)
  have s30716540031 : (2 : ZMod 19412853300067)^30716540031=3080149473726 := certificate_square_mul (j := 15358270015) (a := (2 : ZMod 19412853300067)) (x := 1849480881338) (y := 3080149473726) s15358270015 (by decide +kernel)
  have s37915729101 : (2 : ZMod 19412853300067)^37915729101=11292721640542 := certificate_square_mul (j := 18957864550) (a := (2 : ZMod 19412853300067)) (x := 8422823763598) (y := 11292721640542) s18957864550 (by decide +kernel)
  have s50554305468 : (2 : ZMod 19412853300067)^50554305468=715731490370 := certificate_square (j := 25277152734) (a := (2 : ZMod 19412853300067)) (x := 12151706926988) (y := 715731490370) s25277152734 (by decide +kernel)
  have s61433080063 : (2 : ZMod 19412853300067)^61433080063=13301250088634 := certificate_square_mul (j := 30716540031) (a := (2 : ZMod 19412853300067)) (x := 3080149473726) (y := 13301250088634) s30716540031 (by decide +kernel)
  have s75831458203 : (2 : ZMod 19412853300067)^75831458203=12261982837512 := certificate_square_mul (j := 37915729101) (a := (2 : ZMod 19412853300067)) (x := 11292721640542) (y := 12261982837512) s37915729101 (by decide +kernel)
  have s101108610937 : (2 : ZMod 19412853300067)^101108610937=3028612625450 := certificate_square_mul (j := 50554305468) (a := (2 : ZMod 19412853300067)) (x := 715731490370) (y := 3028612625450) s50554305468 (by decide +kernel)
  have s122866160127 : (2 : ZMod 19412853300067)^122866160127=6058658675273 := certificate_square_mul (j := 61433080063) (a := (2 : ZMod 19412853300067)) (x := 13301250088634) (y := 6058658675273) s61433080063 (by decide +kernel)
  have s151662916406 : (2 : ZMod 19412853300067)^151662916406=12504360664669 := certificate_square (j := 75831458203) (a := (2 : ZMod 19412853300067)) (x := 12261982837512) (y := 12504360664669) s75831458203 (by decide +kernel)
  have s202217221875 : (2 : ZMod 19412853300067)^202217221875=4729162182968 := certificate_square_mul (j := 101108610937) (a := (2 : ZMod 19412853300067)) (x := 3028612625450) (y := 4729162182968) s101108610937 (by decide +kernel)
  have s245732320254 : (2 : ZMod 19412853300067)^245732320254=4312840076418 := certificate_square (j := 122866160127) (a := (2 : ZMod 19412853300067)) (x := 6058658675273) (y := 4312840076418) s122866160127 (by decide +kernel)
  have s303325832813 : (2 : ZMod 19412853300067)^303325832813=9284204979415 := certificate_square_mul (j := 151662916406) (a := (2 : ZMod 19412853300067)) (x := 12504360664669) (y := 9284204979415) s151662916406 (by decide +kernel)
  have s404434443751 : (2 : ZMod 19412853300067)^404434443751=16632873299476 := certificate_square_mul (j := 202217221875) (a := (2 : ZMod 19412853300067)) (x := 4729162182968) (y := 16632873299476) s202217221875 (by decide +kernel)
  have s606651665627 : (2 : ZMod 19412853300067)^606651665627=3783974327144 := certificate_square_mul (j := 303325832813) (a := (2 : ZMod 19412853300067)) (x := 9284204979415) (y := 3783974327144) s303325832813 (by decide +kernel)
  have s808868887502 : (2 : ZMod 19412853300067)^808868887502=1929266735116 := certificate_square (j := 404434443751) (a := (2 : ZMod 19412853300067)) (x := 16632873299476) (y := 1929266735116) s404434443751 (by decide +kernel)
  have s1213303331254 : (2 : ZMod 19412853300067)^1213303331254=2034404358682 := certificate_square (j := 606651665627) (a := (2 : ZMod 19412853300067)) (x := 3783974327144) (y := 2034404358682) s606651665627 (by decide +kernel)
  have s1617737775005 : (2 : ZMod 19412853300067)^1617737775005=16907799224449 := certificate_square_mul (j := 808868887502) (a := (2 : ZMod 19412853300067)) (x := 1929266735116) (y := 16907799224449) s808868887502 (by decide +kernel)
  have s2426606662508 : (2 : ZMod 19412853300067)^2426606662508=5376064242433 := certificate_square (j := 1213303331254) (a := (2 : ZMod 19412853300067)) (x := 2034404358682) (y := 5376064242433) s1213303331254 (by decide +kernel)
  have s3235475550011 : (2 : ZMod 19412853300067)^3235475550011=601674184660 := certificate_square_mul (j := 1617737775005) (a := (2 : ZMod 19412853300067)) (x := 16907799224449) (y := 601674184660) s1617737775005 (by decide +kernel)
  have s4853213325016 : (2 : ZMod 19412853300067)^4853213325016=2136723208561 := certificate_square (j := 2426606662508) (a := (2 : ZMod 19412853300067)) (x := 5376064242433) (y := 2136723208561) s2426606662508 (by decide +kernel)
  have s6470951100022 : (2 : ZMod 19412853300067)^6470951100022=601674184659 := certificate_square (j := 3235475550011) (a := (2 : ZMod 19412853300067)) (x := 601674184660) (y := 601674184659) s3235475550011 (by decide +kernel)
  have s9706426650033 : (2 : ZMod 19412853300067)^9706426650033=19412853300066 := certificate_square_mul (j := 4853213325016) (a := (2 : ZMod 19412853300067)) (x := 2136723208561) (y := 19412853300066) s4853213325016 (by decide +kernel)
  have s19412853300066 : (2 : ZMod 19412853300067)^19412853300066=1 := certificate_square (j := 9706426650033) (a := (2 : ZMod 19412853300067)) (x := 19412853300066) (y := 1) s9706426650033 (by decide +kernel)
  have v0 := s19412853300066
  have v1 := s9706426650033
  have v2 := s6470951100022
  have v3 := s245732320254
  have v4 := s474
  apply lucas_primality 19412853300067 (2 : ZMod 19412853300067) v0
  intro q hq hd
  have fac : 19412853300067-1 = ([2,3,79,40955386709] : List ℕ).prod := by decide
  rw [fac] at hd
  have allPrime : ∀ r ∈ ([2,3,79,40955386709] : List ℕ), r.Prime := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · norm_num1
    · norm_num1
    · norm_num1
    · exact certified_prime_40955386709
  have mem := certificate_prime_mem hq _ allPrime hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · change (2 : ZMod 19412853300067)^9706426650033 ≠ 1
    rw [v1]; decide
  · change (2 : ZMod 19412853300067)^6470951100022 ≠ 1
    rw [v2]; decide
  · change (2 : ZMod 19412853300067)^245732320254 ≠ 1
    rw [v3]; decide
  · change (2 : ZMod 19412853300067)^474 ≠ 1
    rw [v4]; decide

end A214788

namespace A214788

theorem folded_hit {n m T : ℕ} (period : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^T=1) (hit : m ∣ Nat.fib (n-4)+5) :
    (Nat.fib ((n-4)%T)+5)%m=0 := by
  have e : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^((n-4)%T) = (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^(n-4) := by
    calc _ = (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^((n-4)%T) * ((QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod m) 1 1))^T)^((n-4)/T) := by rw [period,one_pow,mul_one]
         _ = _ := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
  have same := congrArg QuadraticAlgebra.im e
  simp only [w_pow] at same
  have eq : Nat.fib ((n-4)%T) ≡ Nat.fib (n-4) [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp same
  have mod := eq.add_right 5
  exact mod.trans (Nat.modEq_zero_iff_dvd.mpr hit)

set_option maxRecDepth 4096 in
theorem thirteen_square_impossible {n : ℕ} (big : 4≤n) (ev : Even n)
    (hit : n ∣ Nat.fib (n-4)+5) : ¬169 ∣ n := by
  intro dv
  have per28 : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 13) 1 1)) ∣ 28 := (per_dvd_iff _ _).mpr (by decide +kernel)
  have per364 : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 169) 1 1)) ∣ 364 := (per_lift 13 2 (by decide)).trans
    (Nat.mul_dvd_mul per28 (dvd_refl (13^(2-1))))
  have mod := folded_hit (n:=n) (orderOf_dvd_iff_pow_eq_one.mp per364 : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 169) 1 1))^364=1) (dv.trans hit)
  have table : ∀ k : Fin 364, (k.val+4)%13=0 → k.val%2=0 →
      (Nat.fib k.val+5)%169 ≠ 0 := by decide +kernel
  have eo := Nat.even_iff.mp ev
  exact table ⟨(n-4)%364,Nat.mod_lt _ (by decide)⟩ (by change ((n-4)%364+4)%13=0; omega) (by change ((n-4)%364)%2=0; omega) mod

theorem thirteen_cofactor_two {s n : ℕ} (od : Odd s) (nr : n=2*(13*s)) (big : 4≤n)
    (hit : n ∣ Nat.fib (n-4)+5) : s%14=9 := by
  have per28 : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 13) 1 1))^28=1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((per_dvd_iff 13 28).mpr (by decide +kernel))
  have div : 13 ∣ n := nr ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have mod := folded_hit (n:=n) per28 (div.trans hit)
  have eq : (n-4)%28=(2*13*(s%28)+24)%28 := by omega
  rw [eq] at mod
  have tab : ∀ k : Fin 28, k.val%2=1 → (Nat.fib ((2*13*k.val+24)%28)+5)%13=0 →
        k.val%14=9 := by decide +kernel
  have obs := tab ⟨s%28,Nat.mod_lt _ (by decide)⟩ (by change (s%28)%2=1; rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 28), ←Nat.odd_iff]) mod
  change (s%28)%14=_ at obs
  rwa [Nat.mod_mod_of_dvd _ (by decide : 14 ∣ 28)] at obs

theorem thirteen_cofactor_six {s n : ℕ} (od : Odd s) (nr : n=6*(13*s)) (big : 4≤n)
    (hit : n ∣ Nat.fib (n-4)+5) : s%14=3 := by
  have per28 : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 13) 1 1))^28=1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((per_dvd_iff 13 28).mpr (by decide +kernel))
  have div : 13 ∣ n := nr ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have mod := folded_hit (n:=n) per28 (div.trans hit)
  have eq : (n-4)%28=(6*13*(s%28)+24)%28 := by omega
  rw [eq] at mod
  have tab : ∀ k : Fin 28, k.val%2=1 → (Nat.fib ((6*13*k.val+24)%28)+5)%13=0 →
        k.val%14=3 := by decide +kernel
  have obs := tab ⟨s%28,Nat.mod_lt _ (by decide)⟩ (by change (s%28)%2=1; rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 28), ←Nat.odd_iff]) mod
  change (s%28)%14=_ at obs
  rwa [Nat.mod_mod_of_dvd _ (by decide : 14 ∣ 28)] at obs

end A214788

namespace A214788

/-- In the only unresolved partner case at base two, all exponents at least
two would force an impossible Fibonacci congruence modulo 103 squared. -/
theorem thirteen_partner_103 {f n : ℕ} (exp : 2≤f) (nr : n=2*(13*103^f))
    (big : 4≤n) (hit : n ∣ Nat.fib (n-4)+5) : False := by
  have base : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 103) 1 1)) ∣ 208 := (per_dvd_iff _ _).mpr (by decide +kernel)
  have pd : (orderOf (QuadraticAlgebra.omega : QuadraticAlgebra (ZMod 10609) 1 1)) ∣ 21424 := (per_lift 103 2 (by decide)).trans
    (Nat.mul_dvd_mul base (dvd_refl (103^(2-1))))
  have div : 10609 ∣ n := nr ▸ (pow_dvd_pow 103 exp).trans
    ((dvd_mul_left _ _).trans (dvd_mul_left _ _))
  have val := folded_hit (n:=n) (orderOf_dvd_iff_pow_eq_one.mp pd : (QuadraticAlgebra.omega : (QuadraticAlgebra (ZMod 10609) 1 1))^21424=1) (div.trans hit)
  have cycle (i : ℕ) : 26*103^(i+1) ≡ 2678 [MOD 21424] ∨
                          26*103^(i+1) ≡ 18746 [MOD 21424] := by
    induction i with
    | zero => left; decide
    | succ i ih =>
      rw [pow_succ (103:ℕ) (i+1),←Nat.mul_assoc]
      rcases ih with h|h
      · exact Or.inr ((h.mul_right 103).trans (by decide))
      · exact Or.inl ((h.mul_right 103).trans (by decide))
  obtain ⟨i,hi⟩ : ∃ i, f=i+1 := ⟨f-1,by omega⟩
  have idx : n = 26*103^(i+1) := by rw [nr,hi,←Nat.mul_assoc]
  obtain h|h := idx ▸ cycle i
  · change n%21424=2678 at h
    rw [show (n-4)%21424=2674 by omega] at val
    have bad : (Nat.fib 2674+5)%10609≠0 := by norm_num1
    exact bad val
  · change n%21424=18746 at h
    rw [show (n-4)%21424=18742 by omega] at val
    have bad : (Nat.fib 18742+5)%10609≠0 := by norm_num1
    exact bad val

theorem power_mod_six_cycle {q : ℕ} (cyc : q^6 ≡ 1 [MOD 28]) (f : ℕ) :
    q^f ≡ q^(f%6) [MOD 28] := by
  calc q^f = q^(f%6) * (q^6)^(f/6) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ q^(f%6) * 1^(f/6) [MOD 28] := (cyc.pow _).mul_left _
    _ = q^(f%6) := by simp

end A214788

namespace A214788

theorem thirteen_factors_2 {q : ℕ} (prime : q.Prime) (size : 29≤q)
    (test : q ∣ Nat.fib (2*13-4)+5 ∨ Nat.fib (2*13+4) ≡ 5 [MOD q]) :
    q=43 ∨ q=103 ∨ q=55469 := by
  rcases test with d | h
  · change q ∣ ([2,2,43,103] : List ℕ).prod at d
    have primes : ∀ t ∈ ([2,2,43,103] : List ℕ), t.Prime := by
      intro t mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · norm_num1
      · norm_num1
    have mem := certificate_prime_mem prime _ primes d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  · have d := (Nat.modEq_iff_dvd' (by decide : 5≤Nat.fib (2*13+4))).mp h.symm
    change q ∣ ([3,5,55469] : List ℕ).prod at d
    have primes : ∀ t ∈ ([3,5,55469] : List ℕ), t.Prime := by
      intro t mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · norm_num1
    have mem := certificate_prime_mem prime _ primes d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega

theorem thirteen_factors_6 {q : ℕ} (prime : q.Prime) (size : 29≤q)
    (test : q ∣ Nat.fib (6*13-4)+5 ∨ Nat.fib (6*13+4) ≡ 5 [MOD q]) :
    q=1579 ∨ q=10999057 ∨ q=19773961 ∨ q=19412853300067 := by
  rcases test with d | h
  · change q ∣ ([2,3,10999057,19773961] : List ℕ).prod at d
    have primes : ∀ t ∈ ([2,3,10999057,19773961] : List ℕ), t.Prime := by
      intro t mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · exact certified_prime_10999057
      · exact certified_prime_19773961
    have mem := certificate_prime_mem prime _ primes d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega
  · have d := (Nat.modEq_iff_dvd' (by decide : 5≤Nat.fib (6*13+4))).mp h.symm
    change q ∣ ([2,1579,19412853300067] : List ℕ).prod at d
    have primes : ∀ t ∈ ([2,1579,19412853300067] : List ℕ), t.Prime := by
      intro t mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl
      · norm_num1
      · norm_num1
      · exact certified_prime_19412853300067
    have mem := certificate_prime_mem prime _ primes d
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    omega

theorem thirteen_six_residues {q f : ℕ}
    (choice : q=1579 ∨ q=10999057 ∨ q=19773961 ∨ q=19412853300067)
    (four : (13*q^f)%4=1) (fourteen : q^f%14=3) : False := by
  have small : q^f%4=1 := by omega
  have cyc : q^6 ≡ 1 [MOD 28] := by rcases choice with rfl|rfl|rfl|rfl <;> decide
  have v := power_mod_six_cycle cyc f
  have a := v.of_dvd (by decide : 4 ∣ 28)
  have b := v.of_dvd (by decide : 14 ∣ 28)
  have a' : q^(f%6)%4=1 := Eq.trans (Eq.symm a) small
  have b' : q^(f%6)%14=3 := Eq.trans (Eq.symm b) fourteen
  have table : ∀ j : Fin 6, q^j.val%4=1 → q^j.val%14≠3 := by
    rcases choice with rfl|rfl|rfl|rfl <;> decide +kernel
  exact table ⟨f%6,Nat.mod_lt _ (by decide)⟩ a' b'

/-- No entry in A214788 has a factor of thirteen. -/
theorem no_thirteen {n : ℕ} (hn : 1≤n) (eq : (n:ℤ)-3=OMA.S_oeis_a214788.b n) :
    ¬13 ∣ n := by
  intro div
  rcases Nat.even_or_odd n with ev|od
  · have ne : n≠8 := by intro h; subst n; exact (by decide : ¬13 ∣ 8) div
    obtain ⟨c,p,q,e,f,base,pp,qp,pl,ql,_,ep,fp,nr,_,_,test,_,six⟩ := two_prime_routes hn eq ev ne
    have prime : Nat.Prime 13 := by decide
    have nc : ¬13 ∣ c := by rcases base with rfl|rfl <;> decide
    have inside := (prime.dvd_mul.mp (nr ▸ div : 13 ∣ c*(p^e*q^f))).resolve_left nc
    have small : p=13 := by
      rcases prime.dvd_mul.mp inside with a|b
      · exact ((Nat.prime_dvd_prime_iff_eq prime pp).mp (prime.dvd_of_dvd_pow a)).symm
      · have h := (Nat.prime_dvd_prime_iff_eq prime qp).mp (prime.dvd_of_dvd_pow b)
        omega
    subst p
    have big : 6≤n := Nat.le_trans (by decide : 6≤13) (Nat.le_of_dvd hn div)
    have hit := endpoint big (least_of_entry big eq)
    have one : e=1 := by
      by_contra bad
      have ed : 2≤e := by omega
      have dv : 169 ∣ n := nr ▸ (pow_dvd_pow 13 ed).trans ((dvd_mul_right _ _).trans (dvd_mul_left _ _))
      exact thirteen_square_impossible (by omega) ev hit dv
    subst e
    simp only [pow_one] at nr test six
    have odq := (qp.odd_of_ne_two (by omega)).pow (n:=f)
    rcases base with rfl|rfl
    · have mod := thirteen_cofactor_two odq nr (by omega) hit
      rcases thirteen_factors_2 qp ql test with rfl|rfl|rfl
      · have a : 43^f ≡ 1^f [MOD 14] := (show 43 ≡ 1 [MOD 14] by decide).pow f
        simp only [one_pow] at a
        exact (by decide : 1%14≠9) (Eq.trans (Eq.symm a) mod)
      · have high : 2≤f := by
          by_contra fb
          have : f=1 := by omega
          rw [this] at mod
          exact (by decide : 103^1%14≠9) mod
        exact thirteen_partner_103 high nr (by omega) hit
      · have a : 55469^f ≡ 1^f [MOD 14] := (show 55469 ≡ 1 [MOD 14] by decide).pow f
        simp only [one_pow] at a
        exact (by decide : 1%14≠9) (Eq.trans (Eq.symm a) mod)
    · exact thirteen_six_residues (thirteen_factors_6 qp ql test) (six rfl)
        (thirteen_cofactor_six odq nr (by omega) hit)
  · have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) (odd_term_prime hn eq od)).mp div
    subst n
    exact no_earlier (least_of_entry (n:=13) (by decide) eq) (j:=6) (by decide) (by decide) (by decide)

end A214788

namespace OMA.R_oeis_a214788_R2
open OMA.S_oeis_a214788 A214788

/-- For a residual modulus 2 times two distinct odd prime powers, find an earlier positive hit. -/
def H1 : Prop := ∀ p q e f : ℕ, p.Prime → q.Prime → 29≤p → 31≤q → p<q → 0<e → 0<f →
  (p^e*q^f)%3=1 → (∃ z : ZMod (2*(p^e*q^f)), z^2=129) →
  (p ∣ Nat.fib (2*q^f-4)+5 ∨ Nat.fib (2*q^f+4) ≡ 5 [MOD p]) →
  (q ∣ Nat.fib (2*p^e-4)+5 ∨ Nat.fib (2*p^e+4) ≡ 5 [MOD q]) →
  p^e ∣ ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(p+1)*(p-1))-1)))).natAbs →
  q^f ∣ ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(q+1)*(q-1))-1)))).natAbs →
  let n := 2*(p^e*q^f)
  n ∣ Nat.fib (n-4)+5 → ∃ j : ℕ, 0<j ∧ j<n-4 ∧ n ∣ Nat.fib j+5

/-- For a residual modulus 6 times two distinct odd prime powers, find an earlier positive hit. -/
def H2 : Prop := ∀ p q e f : ℕ, p.Prime → q.Prime → 29≤p → 31≤q → p<q → 0<e → 0<f →
  (p^e*q^f)%4=1 → (∃ z : ZMod (6*(p^e*q^f)), z^2=129) →
  (p ∣ Nat.fib (6*q^f-4)+5 ∨ Nat.fib (6*q^f+4) ≡ 5 [MOD p]) →
  (q ∣ Nat.fib (6*p^e-4)+5 ∨ Nat.fib (6*p^e+4) ≡ 5 [MOD q]) →
  p^e ∣ ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(p+1)*(p-1))-1)))).natAbs →
  q^f ∣ ((((Polynomial.X^4+Polynomial.C 75*Polynomial.X^3-Polynomial.C 172*Polynomial.X^2+Polynomial.C 75*Polynomial.X+1 : Polynomial ℤ).resultant ((Polynomial.X : Polynomial ℤ)^(2*(q+1)*(q-1))-1)))).natAbs →
  let n := 6*(p^e*q^f)
  n ∣ Nat.fib (n-4)+5 → ∃ j : ℕ, 0<j ∧ j<n-4 ∧ n ∣ Nat.fib j+5

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214788.main := by
  intro two six n hn eq
  by_cases eight : n=8
  · exact Or.inl eight
  rcases Nat.even_or_odd n with ev|od
  · exfalso
    obtain ⟨c,p,q,e,f,base,pp,qp,pl,ql,lt,ep,fp,nr,square,pc,qc,t,s⟩ :=
      A214788.two_prime_routes hn eq ev eight
    have cp : 2≤c := by rcases base with rfl|rfl <;> decide
    have size : 6≤n := by
      rw [nr]
      exact (show 6≤2*(13*29) by decide).trans (Nat.mul_le_mul cp
        (Nat.mul_le_mul (pl.trans (Nat.le_self_pow ep.ne' _)) (ql.trans (Nat.le_self_pow fp.ne' _))))
    have h := A214788.least_of_entry size eq
    have hit := A214788.endpoint size h
    have dp : p^e ∣ n := nr ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have dq : q^f ∣ n := nr ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have pd := (dvd_pow_self p ep.ne').trans dp
    have miss : p≠13 := by rintro rfl; exact no_thirteen hn eq pd
    have bound : 29≤p := by
      have squareP := even_square size h ev pd
      by_contra! sm
      have lo : 14≤p := by omega
      interval_cases p <;> contradiction
    have upper : 31≤q := by
      by_contra! low
      have : q=30 := by omega
      subst q
      exact (by decide : ¬Nat.Prime 30) qp
    have bp := (explicit_power_bound pp (by omega) ep ev (by omega) dp hit).2
    have bq := (explicit_power_bound qp (by omega) fp ev (by omega) dq hit).2
    subst n
    rcases base with rfl|rfl
    · obtain ⟨j,jp,early,d⟩ := two p q e f pp qp bound upper lt ep fp (t rfl) square pc qc bp bq hit
      exact A214788.no_earlier h jp early d
    · obtain ⟨j,jp,early,d⟩ := six p q e f pp qp bound upper lt ep fp (s rfl) square pc qc bp bq hit
      exact A214788.no_earlier h jp early d
  · exact Or.inr (A214788.odd_term_prime hn eq od)

end OMA.R_oeis_a214788_R2
