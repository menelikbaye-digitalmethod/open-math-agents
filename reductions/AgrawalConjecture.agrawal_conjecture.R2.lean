import FormalConjectures.Wikipedia.Agrawal
import Mathlib.NumberTheory.Basic

/-! Local descent for Agrawal's congruence at divisors of the coefficient modulus. -/

open Polynomial

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R2

noncomputable section

private def cyclicIdeal (c r : ℕ) : Ideal (Polynomial (ZMod c)) :=
  Ideal.span {(X : Polynomial (ZMod c)) ^ r - 1}

private abbrev Cyclic (c r : ℕ) := Polynomial (ZMod c) ⧸ cyclicIdeal c r

private def generator (c r : ℕ) : Cyclic c r :=
  Ideal.Quotient.mk (cyclicIdeal c r) X

private theorem generator_pow (c r : ℕ) : generator c r ^ r = 1 := by
  apply sub_eq_zero.mp
  simpa only [generator, map_sub, map_pow, map_one] using
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)) :
      Ideal.Quotient.mk (cyclicIdeal c r) ((X : Polynomial (ZMod c)) ^ r - 1) = 0)

private def passesAt {R : Type*} [CommRing R] (x : R) (n : ℕ) : Prop :=
  (x - 1)^n = x^n - 1

private def passes (c r n : ℕ) : Prop := passesAt (generator c r) n

private theorem map_passesAt {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {x : R} {n : ℕ} (h : passesAt x n) : passesAt (f x) n := by
  unfold passesAt at *
  simpa only [map_sub, map_pow, map_one] using congrArg f h

private def cyclicEval {c r : ℕ} {S : Type*} [CommRing S] (f : ZMod c →+* S)
    (y : S) (hy : y^r = 1) : Cyclic c r →+* S :=
  Ideal.Quotient.lift (cyclicIdeal c r) (Polynomial.eval₂RingHom f y) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    simp [hy])

private theorem cyclicEval_generator {c r : ℕ} {S : Type*} [CommRing S]
    (f : ZMod c →+* S) (y : S) (hy : y^r = 1) :
    cyclicEval f y hy (generator c r) = y := by
  simp [cyclicEval, generator]

private def constants (c r : ℕ) : ZMod c →+* Cyclic c r :=
  (Ideal.Quotient.mk (cyclicIdeal c r)).comp C

private def substitution (c r t : ℕ) : Cyclic c r →+* Cyclic c r :=
  cyclicEval (constants c r) (generator c r ^ t) (by
    rw [← pow_mul, mul_comm t r, pow_mul, generator_pow, one_pow])

private theorem substitution_generator (c r t : ℕ) :
    substitution c r t (generator c r) = generator c r ^ t :=
  cyclicEval_generator _ _ _

private theorem substitute {c r t n : ℕ} (h : passes c r n) :
    passesAt (generator c r ^ t) n := by
  simpa only [substitution_generator] using map_passesAt (substitution c r t) h

private theorem cancel_substitution {c r t n : ℕ} (hc : t.Coprime r)
    (h : passesAt (generator c r ^ t) n) : passes c r n := by
  let b := (t⁻¹ : ZMod r).val
  have ht : b * t ≡ 1 [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa [b] using ZMod.val_inv_mul hc)
  have hb : generator c r ^ (b * t) = generator c r := by
    simpa only [pow_one] using pow_eq_pow_of_modEq ht (generator_pow c r)
  simpa only [passes, map_pow, substitution_generator, ← pow_mul, hb] using
    map_passesAt (substitution c r b) h

private theorem change_modulus {c r c' r' n : ℕ} (hc : c' ∣ c) (hr : r' ∣ r)
    (h : passes c r n) : passes c' r' n := by
  have hy : generator c' r' ^ r = 1 := by
    obtain ⟨k, rfl⟩ := hr
    rw [pow_mul, generator_pow, one_pow]
  let f := cyclicEval ((constants c' r').comp (ZMod.castHom hc (ZMod c'))) _ hy
  simpa only [passes, f, cyclicEval_generator] using map_passesAt f h

private theorem prime_agreement {R : Type*} [CommRing R] (x : R) {p : ℕ} (hp : p.Prime) :
    (p : R) ∣ (x - 1)^p - (x^p - 1) := by
  obtain ⟨z, hz⟩ := exists_add_pow_prime_eq hp (x - 1) (1 : R)
  rw [sub_add_cancel, one_pow, mul_one] at hz
  exact ⟨-(x - 1) * z, by linear_combination -hz⟩

private theorem prime_power_descent {c r p k n : ℕ} (hp : p.Prime) (hc : n.Coprime r)
    (hn : p^k ∣ n) (h : passes c r n) (hck : c ∣ p^(k+1)) :
    passes c r p := by
  let x := generator c r
  have hzero : (p : Cyclic c r)^(k+1) = 0 := by
    have hcast : (p : ZMod c)^(k+1) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact hck
    simpa only [map_pow, map_natCast, map_zero] using congrArg (constants c r) hcast
  have hpow : ((x-1)^p)^n = (x^p-1)^n := by
    obtain ⟨m, hm⟩ := hn
    have hagree := dvd_sub_pow_of_dvd_sub (prime_agreement x hp) k
    rw [hzero, zero_dvd_iff, sub_eq_zero] at hagree
    rw [hm, pow_mul, pow_mul, hagree]
  have hs := substitute (t := p) h
  change (x^p-1)^n = (x^p)^n-1 at hs
  change (x-1)^n = x^n-1 at h
  apply cancel_substitution hc
  change (x^n-1)^p = (x^n)^p-1
  rw [← h, ← pow_mul, mul_comm n p, pow_mul, hpow, hs, ← pow_mul, mul_comm p n, pow_mul]

private theorem cofactor_descent {n r p : ℕ} (hp : p.Prime) (hc : n.Coprime r)
    (hpn : p ∣ n) (h : passes n r n) : passes p r (n / p) := by
  have hlocal := change_modulus hpn dvd_rfl h
  have hprime : passes p r p :=
    prime_power_descent (k := 0) hp hc (by simp) hlocal (by simp)
  have hpr := Nat.Coprime.of_dvd_left hpn hc
  apply cancel_substitution hpr
  change (generator p r ^ p - 1)^(n / p) = (generator p r ^ p)^(n / p) - 1
  unfold passes passesAt at hprime hlocal
  rw [← hprime, ← pow_mul, ← pow_mul, Nat.mul_div_cancel' hpn, hlocal]

private theorem harmless_prime_power {n q k : ℕ} (hc : n.Coprime (q^k))
    (hk : 0 < k) (h : (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1)) :
    q^k ∣ n^2 - 1 := by
  rcases h with ⟨rfl, hk3⟩ | ⟨rfl, rfl⟩
  · have hd : (2 : ℕ) ∣ 2^k := dvd_pow_self _ hk.ne'
    have hc2 := Nat.Coprime.of_dvd_right hd hc
    have hn : n % 2 = 1 := by
      by_contra hn
      have htwo : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_gcd htwo (dvd_refl 2)
      rw [hc2] at this
      norm_num at this
    have hm : n^2 ≡ 1 [MOD 8] := by
      have ha : n ≡ n % 8 [MOD 8] := (Nat.mod_modEq _ _).symm
      have hb : (n % 8)^2 ≡ 1 [MOD 8] := by
        have hlt := Nat.mod_lt n (by decide : 0 < 8)
        have hodd : n % 8 % 2 = 1 := by omega
        interval_cases (n % 8) <;> first | decide | omega
      exact (ha.pow 2).trans hb
    exact (show 2^k ∣ 8 from pow_dvd_pow 2 hk3).trans hm.symm.dvd'
  · simp only [pow_one] at hc ⊢
    have hn : n % 3 ≠ 0 := by
      intro hn
      have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hn) (dvd_refl 3)
      rw [hc] at this
      norm_num at this
    have ha : n ≡ n % 3 [MOD 3] := (Nat.mod_modEq _ _).symm
    have hb : (n % 3)^2 ≡ 1 [MOD 3] := by
      have hlt := Nat.mod_lt n (by decide : 0 < 3)
      interval_cases (n % 3) <;> first | decide | omega
    exact ((ha.pow 2).trans hb).symm.dvd'

/-- For squarefree composites, use a separate congruence with the cofactor exponent
and a field of coefficients for each prime divisor. -/
def H1 : Prop :=
  ∀ n r : ℕ, 1 < n → ¬ n.Prime → Squarefree n → 0 < r → n.Coprime r →
    (∀ p : ℕ, p.Prime → p ∣ n → passes p r (n / p)) → (n^2 : ZMod r) = 1

/-- A repeated prime can pass the local prime-exponent test modulo its square
only at prime-power periods dividing 24. -/
def H2 : Prop :=
  ∀ p q k : ℕ, p.Prime → q.Prime → 0 < k → p.Coprime q →
    passes (p^2) (q^k) p → (q = 2 ∧ k ≤ 3) ∨ (q = 3 ∧ k = 1)

theorem main : H1 → H2 → type_of% @AgrawalConjecture.agrawal_conjecture := by
  intro hSquarefree hRepeated n r hn hr hc
  dsimp only
  intro h
  have passN : passes n r n := by
    change Ideal.Quotient.mk (cyclicIdeal n r) ((X - 1)^n) =
      Ideal.Quotient.mk (cyclicIdeal n r) (X^n - 1) at h
    simpa only [passes, passesAt, generator, map_pow, map_sub, map_one] using h
  by_cases hPrime : n.Prime
  · exact Or.inl hPrime
  right
  by_cases hFree : Squarefree n
  · exact hSquarefree n r hn hPrime hFree hr hc fun p hp hpn =>
      cofactor_descent hp hc hpn passN
  rw [Nat.squarefree_iff_prime_squarefree] at hFree
  push Not at hFree
  obtain ⟨p, hp, hp2⟩ := hFree
  have hp2' : p^2 ∣ n := by simpa [pow_two] using hp2
  have hdiv : r ∣ n^2 - 1 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
    intro q k hq hqk
    by_cases hk : k = 0
    · simp [hk]
    have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    have hqdiv : q ∣ r := (dvd_pow_self _ hk).trans hqk
    have hpd : p ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hp2'
    have hpq := Nat.Coprime.of_dvd_right hqdiv (Nat.Coprime.of_dvd_left hpd hc)
    have hlocal := change_modulus hp2' hqk passN
    have hpPass : passes (p^2) (q^k) p :=
      prime_power_descent (k := 2) hp (Nat.Coprime.of_dvd_right hqk hc) hp2' hlocal
        (pow_dvd_pow p (by decide))
    exact harmless_prime_power (Nat.Coprime.of_dvd_right hqk hc) hkpos
      (hRepeated p q k hp hq hkpos hpq hpPass)
  have hm := (Nat.modEq_iff_dvd' (show 1 ≤ n^2 by nlinarith)).2 hdiv
  simpa using (ZMod.natCast_eq_natCast_iff _ _ _).2 hm.symm

end

end OMA.R_AgrawalConjecture_agrawal_conjecture_R2
