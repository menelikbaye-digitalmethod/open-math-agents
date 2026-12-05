import OMAStatements.S_oeis_a340117
import Mathlib

/-!
OEIS A340117, assuming Dickson's conjecture as given.

A nonempty set of natural numbers contains its infimum, so `a n ≠ 0` as soon as some prime `p` has
`v_2(p + nextPrime p) = n`. For `n = 0` take `p = 2` (next prime `3`, sum `5`); for `n = 1` take
`p = 7` (next prime `11`, sum `18`). For `n ≥ 2` put `t = 2^(n-1)` and apply Dickson's conjecture
to the forms `2 t k + t - 1` and `2 t k + t + 1`: modulo `2` both are odd at `k = 0`, and for an
odd prime `ℓ = 2 k + 1` they are `t ℓ - 1` and `t ℓ + 1`. If both are prime, say `P` and `P + 2`,
then `P + 1` is even and larger than `2`, so `P + 2` is the next prime after `P`, and
`P + (P + 2) = 2^n (2 k + 1)` has 2-adic valuation `n`.
-/

namespace OMA.A340117

open OMA.S_oeis_a340117

lemma val_two (n k : ℕ) : padicValNat 2 (2 ^ n * (2 * k + 1)) = n := by
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

lemma nextPrime_eq (p q : ℕ) (hq : q.Prime) (hpq : p < q)
    (hgap : ∀ m, p < m → m < q → ¬ m.Prime) : nextPrime p = q := by
  unfold nextPrime
  apply le_antisymm
  · exact Nat.sInf_le ⟨hpq, hq⟩
  · refine le_csInf ⟨q, hpq, hq⟩ ?_
    rintro m ⟨hm1, hm2⟩
    by_contra hlt
    exact hgap m hm1 (Nat.lt_of_not_le hlt) hm2

lemma a_ne_zero (n p : ℕ) (hp : p.Prime) (hv : padicValNat 2 (p + nextPrime p) = n) :
    a n ≠ 0 := by
  have hne : {p : ℕ | p.Prime ∧ padicValNat 2 (p + nextPrime p) = n}.Nonempty := ⟨p, hp, hv⟩
  have hmem := Nat.sInf_mem hne
  unfold a
  exact hmem.1.ne_zero

end OMA.A340117

open OMA.S_oeis_a340117 OMA.A340117 in
theorem OMA.solution : type_of% @OMA.S_oeis_a340117.main := by
  intro hD n
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h1 : nextPrime 2 = 3 :=
        nextPrime_eq 2 3 (by norm_num) (by norm_num) (fun m h1 h2 => by omega)
      refine a_ne_zero 0 2 (by norm_num) ?_
      rw [h1]
      exact padicValNat.eq_zero_of_not_dvd (by norm_num)
    · have h1 : nextPrime 7 = 11 :=
        nextPrime_eq 7 11 (by norm_num) (by norm_num) (fun m h1 h2 => by
          interval_cases m <;> norm_num)
      refine a_ne_zero 1 7 (by norm_num) ?_
      rw [h1]
      exact val_two 1 4
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 2 ^ (n - 1) := ⟨_, rfl⟩
    have ht2 : 2 ∣ t := by
      rw [ht]
      exact dvd_pow_self 2 (by omega)
    have htpos : 2 ≤ t := Nat.le_of_dvd (by rw [ht]; positivity) ht2
    have hpow : 2 ^ n = 2 * t := by
      rw [ht, ← pow_succ']
      congr 1
      omega
    have hpos : ∀ i : Fin 2, 0 < ![2 * t, 2 * t] i := by
      intro i
      fin_cases i
      · show 0 < 2 * t
        omega
      · show 0 < 2 * t
        omega
    have hloc : ∀ ℓ : ℕ, ℓ.Prime → ∃ k : ℕ, ¬ ((ℓ : ℤ) ∣ ∏ i : Fin 2,
        (((![2 * t, 2 * t] i : ℕ) : ℤ) * k + ![(t : ℤ) - 1, (t : ℤ) + 1] i)) := by
      intro ℓ hℓ
      by_cases h2 : ℓ = 2
      · refine ⟨0, ?_⟩
        rw [Fin.prod_univ_two, h2]
        show ¬ ((2 : ℕ) : ℤ) ∣ (((2 * t : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + ((t : ℤ) - 1)) *
          (((2 * t : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + ((t : ℤ) + 1))
        obtain ⟨s, hs⟩ := ht2
        have e : (((2 * t : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + ((t : ℤ) - 1)) *
            (((2 * t : ℕ) : ℤ) * ((0 : ℕ) : ℤ) + ((t : ℤ) + 1)) = 4 * ((s : ℤ) * s) - 1 := by
          rw [hs]
          push_cast
          ring
        rw [e]
        intro hdvd
        obtain ⟨c, hc⟩ := hdvd
        push_cast at hc
        omega
      · obtain ⟨k, hk⟩ := hℓ.odd_of_ne_two h2
        refine ⟨k, ?_⟩
        rw [Fin.prod_univ_two]
        show ¬ (ℓ : ℤ) ∣ (((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) - 1)) *
          (((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) + 1))
        have e : (((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) - 1)) *
            (((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) + 1))
            = (ℓ : ℤ) * ((t : ℤ) * (t : ℤ) * (ℓ : ℤ)) - 1 := by
          rw [hk]
          push_cast
          ring
        rw [e]
        intro hdvd
        have h1 : (ℓ : ℤ) ∣ 1 := (dvd_sub_right (dvd_mul_right _ _)).1 hdvd
        have h3 : ℓ ∣ 1 := by exact_mod_cast h1
        have h4 := hℓ.two_le
        have h5 := Nat.le_of_dvd one_pos h3
        omega
    have hinf := hD 2 ![2 * t, 2 * t] ![(t : ℤ) - 1, (t : ℤ) + 1] hpos hloc
    obtain ⟨k, hk⟩ := hinf.nonempty
    have hk0 : 0 < ((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) - 1) ∧
        (((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) - 1)).natAbs.Prime := hk 0
    have hk1 : 0 < ((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) + 1) ∧
        (((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) + 1)).natAbs.Prime := hk 1
    obtain ⟨P, hP⟩ : ∃ P : ℕ, P = 2 * (t * k) + t - 1 := ⟨_, rfl⟩
    have e0 : ((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) - 1) = (P : ℤ) := by
      rw [hP, Nat.cast_sub (by omega : 1 ≤ 2 * (t * k) + t)]
      push_cast
      ring
    have e1 : ((2 * t : ℕ) : ℤ) * (k : ℤ) + ((t : ℤ) + 1) = ((P + 2 : ℕ) : ℤ) := by
      rw [hP, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * (t * k) + t)]
      push_cast
      ring
    rw [e0, Int.natAbs_natCast] at hk0
    rw [e1, Int.natAbs_natCast] at hk1
    have hPp : P.Prime := hk0.2
    have hQp : (P + 2).Prime := hk1.2
    have hnext : nextPrime P = P + 2 := by
      refine nextPrime_eq P (P + 2) hQp (by omega) (fun m h1 h2 hm => ?_)
      obtain ⟨s, hs⟩ := ht2
      have h3 : 2 ∣ m := ⟨t * k + s, by omega⟩
      have h4 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hm).1 h3
      have h5 := hPp.two_le
      omega
    refine a_ne_zero n P hPp ?_
    have e2 : 2 ^ n * (2 * k + 1) = 4 * (t * k) + 2 * t := by
      rw [hpow]
      ring
    rw [hnext, show P + (P + 2) = 2 ^ n * (2 * k + 1) by rw [e2]; omega]
    exact val_two n k
