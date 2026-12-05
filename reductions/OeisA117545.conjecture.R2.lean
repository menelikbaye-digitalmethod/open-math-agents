import FormalConjectures.OEIS.«117545»
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Cyclotomic prime values at bases that are free of perfect powers

Prime values at a power of a base transfer to the base with a multiplied index.
In the other direction, taking an index divisible by the square of the exponent
lets the cyclotomic expansion absorb that exponent without extra factors.
-/

-- Reduction OeisA117545.conjecture.R2
-- Credit: @Nutcasey

namespace OMA.R_OeisA117545_conjecture_R2

open Polynomial

-- The factor with expanded index is always greater than one for a base at least two.
lemma cyclotomic_prime_exponent_transfer {b k p : ℕ} (hb : 1 < b) (hk : 0 < k)
    (hp : p.Prime) (h : ((cyclotomic k ℤ).eval ((b : ℤ)^p)).natAbs.Prime) :
    ((cyclotomic (k*p) ℤ).eval (b : ℤ)).natAbs.Prime := by
  have hi : 1 < k*p := by
    have := Nat.mul_le_mul_right p hk
    have := hp.one_lt
    omega
  have hlarge := sub_one_lt_natAbs_cyclotomic_eval (q := b) hi (by omega)
  rw [← expand_eval] at h
  by_cases hd : p ∣ k
  · rwa [cyclotomic_expand_eq_cyclotomic hp hd] at h
  · rw [cyclotomic_expand_eq_cyclotomic_mul hp hd, eval_mul, Int.natAbs_mul,
      Nat.prime_mul_iff] at h
    exact (h.resolve_right (fun he => by omega)).1

lemma cyclotomic_power_transfer {b : ℕ} (hb : 1 < b) (m : ℕ) (hm : 0 < m)
    {k : ℕ} (hk : 0 < k)
    (h : ((cyclotomic k ℤ).eval ((b : ℤ)^m)).natAbs.Prime) :
    ((cyclotomic (k*m) ℤ).eval (b : ℤ)).natAbs.Prime := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      simpa using h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨u, hu⟩ := hpd
    have hu0 : 0 < u := by
      by_contra! hz
      interval_cases u
      simp [hu] at hm
    have hult : u < m := by
      rw [hu]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hu0
    have hpprime : ((cyclotomic k ℤ).eval (((b^u : ℕ) : ℤ)^p)).natAbs.Prime := by
      simpa only [Nat.cast_pow, ← pow_mul, mul_comm u p, ← hu] using h
    have hbase : 1 < b^u := one_lt_pow₀ hb hu0.ne'
    have step := cyclotomic_prime_exponent_transfer hbase hk hp hpprime
    have converted : ((cyclotomic (k*p) ℤ).eval ((b : ℤ)^u)).natAbs.Prime := by
      simpa only [Nat.cast_pow] using step
    simpa only [mul_assoc, ← hu] using ih u hult hu0 (Nat.mul_pos hk hp.pos) converted

-- When the exponent divides the index, every prime expansion is a single cyclotomic polynomial.
lemma cyclotomic_power_eval_of_dvd {b : ℤ} (m : ℕ) (hm : 0 < m)
    {k : ℕ} (hk : m ∣ k) :
    (cyclotomic k ℤ).eval (b^m) = (cyclotomic (k*m) ℤ).eval b := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      simp
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨u, hu⟩ := hpd
    have hu0 : 0 < u := by
      by_contra! hz
      interval_cases u
      simp [hu] at hm
    have hult : u < m := by
      rw [hu]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hu0
    have hpk : p ∣ k := (hu ▸ dvd_mul_right p u : p ∣ m).trans hk
    have huk : u ∣ k*p := (hu ▸ dvd_mul_left u p : u ∣ m).trans (hk.trans (dvd_mul_right k p))
    have hpstep : (cyclotomic k ℤ).eval ((b^u)^p) = (cyclotomic (k*p) ℤ).eval (b^u) := by
      rw [← expand_eval, cyclotomic_expand_eq_cyclotomic hp hpk]
    calc
      (cyclotomic k ℤ).eval (b^m) = (cyclotomic (k*p) ℤ).eval (b^u) := by
        simpa only [← pow_mul, mul_comm u p, ← hu] using hpstep
      _ = (cyclotomic (k*m) ℤ).eval b := by
        simpa only [mul_assoc, ← hu] using ih u hult hu0 huk

-- The binary base controls all powers of two, including the first missing OEIS entry.
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime

-- The remaining bases need be considered only if they are not perfect powers.
def H2 : Prop :=
  ∀ b : ℕ, 2 < b → (∀ a e : ℕ, 1 < a → 1 < e → b ≠ a^e) →
    ∀ m : ℕ, 0 < m →
      ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval (b : ℤ)).natAbs.Prime

lemma exists_base_free_of_perfect_powers (n : ℕ) (hn : 1 < n) :
    ∃ b e : ℕ, 1 < b ∧ 0 < e ∧ n = b^e ∧ (∀ a f : ℕ, 1 < a → 1 < f → b ≠ a^f) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases power : ∃ a f : ℕ, 1 < a ∧ 1 < f ∧ n = a^f
    · obtain ⟨a, f, ha, hf, he⟩ := power
      have han : a < n := by
        rw [he]
        simpa using pow_lt_pow_right₀ ha hf
      obtain ⟨b, e, hb, he0, hae, base⟩ := ih a han ha
      exact ⟨b, e*f, hb, Nat.mul_pos he0 (by omega), by rw [he, hae, pow_mul], base⟩
    · exact ⟨n, 1, hn, by decide, by simp, fun a f ha hf he => power ⟨a, f, ha, hf, he⟩⟩

theorem main : H1 → H2 → type_of% @OeisA117545.conjecture := by
  intro binary other n hn
  by_cases h1 : n = 1
  · subst n
    exact ⟨2, by decide, by norm_num [cyclotomic_two]⟩
  obtain ⟨b, e, hb, he, hnb, primitive⟩ := exists_base_free_of_perfect_powers n (by omega)
  have he2 := Nat.mul_pos he he
  obtain ⟨j, hj, hd, hprime⟩ :
      ∃ j : ℕ, 0 < j ∧ e*e ∣ j ∧ ((cyclotomic j ℤ).eval (b : ℤ)).natAbs.Prime := by
    by_cases h2 : b = 2
    · simpa only [h2, Nat.cast_ofNat] using binary (e*e) he2
    · exact other b (by omega) primitive (e*e) he2
  obtain ⟨s, hs⟩ := hd
  have hspos : 0 < s := by
    by_contra! hz
    interval_cases s
    simp [hs] at hj
  have heval := cyclotomic_power_eval_of_dvd (b := (b : ℤ)) e he (dvd_mul_right e s)
  have index : (e*s)*e = j := by rw [hs]; ac_rfl
  refine ⟨e*s, Nat.mul_pos he hspos, ?_⟩
  rwa [hnb, Nat.cast_pow, heval, index]

lemma divisible_prime_indices_of_original (solution : type_of% @OeisA117545.conjecture)
    (b m : ℕ) (hb : 1 < b) (hm : 0 < m) :
    ∃ j : ℕ, 0 < j ∧ m ∣ j ∧ ((cyclotomic j ℤ).eval (b : ℤ)).natAbs.Prime := by
  obtain ⟨k, hk, prime⟩ := solution (b^m) (pow_pos (by omega) _)
  rw [Nat.cast_pow] at prime
  exact ⟨k*m, Nat.mul_pos hk hm, dvd_mul_left m k, cyclotomic_power_transfer hb m hm hk prime⟩

theorem iff_base_cases : (type_of% @OeisA117545.conjecture) ↔ H1 ∧ H2 := by
  constructor
  · intro solution
    exact ⟨fun m hm => by simpa using divisible_prime_indices_of_original solution 2 m (by decide) hm,
      fun b hb _ m hm => divisible_prime_indices_of_original solution b m (by omega) hm⟩
  · exact fun h => main h.1 h.2

-- The missing base 2048 is exactly the case of binary indices divisible by 121.
lemma prime_at_2048_iff :
    (∃ k > 0, ((cyclotomic k ℤ).eval 2048).natAbs.Prime) ↔
      ∃ j : ℕ, 0 < j ∧ 121 ∣ j ∧ ((cyclotomic j ℤ).eval 2).natAbs.Prime := by
  constructor
  · rintro ⟨k, hk, prime⟩
    have hkone : 1 < k := by
      by_contra! h
      have eq : k = 1 := by omega
      rw [eq, cyclotomic_one, eval_sub, eval_X, eval_one] at prime
      rw [show ((2048 : ℤ) - 1).natAbs = 23 * 89 by norm_num] at prime
      exact Nat.not_prime_mul (by decide : 23 ≠ 1) (by decide : 89 ≠ 1) prime
    have hpower : (2048 : ℤ) = (2 : ℤ)^11 := by norm_num
    rw [hpower, ← expand_eval] at prime
    have hd : 11 ∣ k := by
      by_contra hn
      rw [cyclotomic_expand_eq_cyclotomic_mul (by decide : Nat.Prime 11) hn,
        eval_mul, Int.natAbs_mul] at prime
      have hprod : 1 < k * 11 := by omega
      have large := sub_one_lt_natAbs_cyclotomic_eval (q := 2) hprod (by decide)
      have large' := sub_one_lt_natAbs_cyclotomic_eval (q := 2) hkone (by decide)
      change 1 < ((cyclotomic (k * 11) ℤ).eval 2).natAbs at large
      change 1 < ((cyclotomic k ℤ).eval 2).natAbs at large'
      exact Nat.not_prime_mul large.ne' large'.ne' prime
    rw [cyclotomic_expand_eq_cyclotomic (by decide : Nat.Prime 11) hd] at prime
    refine ⟨k*11, by omega, ?_, prime⟩
    convert Nat.mul_dvd_mul_right hd 11 using 1
  · rintro ⟨j, hj, hd, prime⟩
    obtain ⟨s, hs⟩ := hd
    have hspos : 0 < s := by
      by_contra! h
      interval_cases s
      simp [hs] at hj
    have eq : (2048 : ℤ) = (2 : ℤ)^11 := by norm_num
    have heval := cyclotomic_power_eval_of_dvd (b := (2 : ℤ)) 11 (by decide) (dvd_mul_right 11 s)
    refine ⟨11*s, Nat.mul_pos (by decide) hspos, ?_⟩
    rwa [eq, heval, show 11*s*11 = j by rw [hs]; ring]

end OMA.R_OeisA117545_conjecture_R2
