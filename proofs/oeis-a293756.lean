import OMAStatements.S_oeis_a293756
import Mathlib

/-!
OEIS A293756, assuming the prime k-tuples statement as given.

`k = 1` works for `n = 0` and `k = 2` for `n = 1`. Given an even good `k₀ > 0`, apply the hypothesis
to the forms `x` and `(k₀ / d) x + d` for the divisors `d` of `k₀`. At `x = 1` their product is the
product of the primes `d + k₀ / d`, so a prime `p` not of this shape is harmless. A prime
`p = d₀ + k₀ / d₀` is odd and does not divide `k₀`; choose `x` with `k₀ x ≡ -u (mod p)` for a
non-square `u`: then `p ∤ x`, and `p ∣ (k₀ / d) x + d` would give `u ≡ d ^ 2`. So there is a prime
`q > k₀` with all `(k₀ / d) q + d` prime, and `k₀ q` is good (its divisors are the `d` and the
`d q`), even, and has one more prime factor.
-/

namespace OMA.A293756

open OMA.S_oeis_a293756

lemma step (hK : KTuple) (k₀ : ℕ) (hk0 : 0 < k₀) (heven : Even k₀) (hgood : Good k₀) :
    ∃ q : ℕ, q.Prime ∧ k₀ < q ∧ ∀ d ∈ k₀.divisors, (k₀ / d * q + d).Prime := by
  obtain ⟨l, hl⟩ : ∃ l : List ℕ, l = k₀.divisors.toList := ⟨_, rfl⟩
  have hl' : ∀ x, x ∈ l ↔ x ∈ k₀.divisors := by
    intro x
    rw [hl]
    exact Finset.mem_toList
  have hmem : ∀ j : Fin l.length, l.get j ∈ k₀.divisors :=
    fun j => (hl' _).1 (List.get_mem l j)
  obtain ⟨c, hc0, hcs⟩ : ∃ c : Fin (l.length + 1) → ℤ, c 0 = 1 ∧
      ∀ j : Fin l.length, c j.succ = ((k₀ / l.get j : ℕ) : ℤ) :=
    ⟨Fin.cons 1 (fun j => ((k₀ / l.get j : ℕ) : ℤ)), by simp, fun j => by simp⟩
  obtain ⟨b, hb0, hbs⟩ : ∃ b : Fin (l.length + 1) → ℤ, b 0 = 0 ∧
      ∀ j : Fin l.length, b j.succ = ((l.get j : ℕ) : ℤ) :=
    ⟨Fin.cons 0 (fun j => ((l.get j : ℕ) : ℤ)), by simp, fun j => by simp⟩
  have hc1 : ∀ i, 1 ≤ c i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [hc0]
    · rw [hcs]
      have hd := Nat.dvd_of_mem_divisors (hmem j)
      have hdpos : 0 < l.get j := Nat.pos_of_dvd_of_pos hd hk0
      have h1 : 1 ≤ k₀ / l.get j := Nat.div_pos (Nat.le_of_dvd hk0 hd) hdpos
      exact_mod_cast h1
  have hloc : ∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * m + b i) := by
    intro p hp
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    by_cases hform : ∃ d ∈ k₀.divisors, p = d + k₀ / d
    · obtain ⟨d₀, hd₀, hpd⟩ := hform
      obtain ⟨f, hf⟩ := Nat.dvd_of_mem_divisors hd₀
      have hd₀pos : 0 < d₀ := by
        rcases Nat.eq_zero_or_pos d₀ with h0 | h0
        · rw [h0, zero_mul] at hf
          omega
        · exact h0
      have hfpos : 0 < f := by
        rcases Nat.eq_zero_or_pos f with h0 | h0
        · rw [h0, mul_zero] at hf
          omega
        · exact h0
      have hdiv : k₀ / d₀ = f := by
        rw [hf]
        exact Nat.mul_div_cancel_left f hd₀pos
      rw [hdiv] at hpd
      have hp2 : p ≠ 2 := by
        intro h2
        have h11 : d₀ = 1 ∧ f = 1 := by omega
        rw [h11.1, h11.2] at hf
        rw [hf] at heven
        exact absurd heven (by decide)
      have hpk : ¬ p ∣ k₀ := by
        intro h
        rw [hf] at h
        rcases (Nat.Prime.dvd_mul hp).1 h with h1 | h1
        · have h2 := Nat.le_of_dvd hd₀pos h1
          omega
        · have h2 := Nat.le_of_dvd hfpos h1
          omega
      have hfact : Fact p.Prime := ⟨hp⟩
      obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p)
        (by rw [ZMod.ringChar_zmod_n]; exact hp2)
      have hk' : ((k₀ : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact hpk
      have hinv : ((k₀ : ℕ) : ZMod p) * ((k₀ : ℕ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hk'
      obtain ⟨m, hm⟩ := ZMod.intCast_surjective (-u * ((k₀ : ℕ) : ZMod p)⁻¹)
      refine ⟨m, ?_⟩
      intro hdvd
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpi _).1 hdvd
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        rw [hc0, hb0, one_mul, add_zero] at hi
        have h0 : ((m : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).2 hi
        apply hu
        have hu0 : u = 0 := by
          linear_combination ((k₀ : ℕ) : ZMod p) * hm - ((k₀ : ℕ) : ZMod p) * h0 - u * hinv
        rw [hu0]
        exact ⟨0, by simp⟩
      · intro hi
        rw [hcs, hbs] at hi
        have hd := Nat.dvd_of_mem_divisors (hmem j)
        have heq : (((k₀ / l.get j : ℕ) : ZMod p)) * ((m : ℤ) : ZMod p) +
            ((l.get j : ℕ) : ZMod p) = 0 := by
          have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hi
          rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at h1
          exact h1
        have hkd : ((k₀ / l.get j : ℕ) : ZMod p) * ((l.get j : ℕ) : ZMod p) =
            ((k₀ : ℕ) : ZMod p) := by
          rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
        apply hu
        refine ⟨((l.get j : ℕ) : ZMod p), ?_⟩
        linear_combination (-((l.get j : ℕ) : ZMod p)) * heq + ((m : ℤ) : ZMod p) * hkd +
          ((k₀ : ℕ) : ZMod p) * hm - u * hinv
    · refine ⟨1, ?_⟩
      intro hdvd
      obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hpi _).1 hdvd
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro hi
        rw [hc0, hb0, one_mul, add_zero] at hi
        exact hp.one_lt.ne' (Nat.dvd_one.1 (by exact_mod_cast hi))
      · intro hi
        rw [hcs, hbs, mul_one] at hi
        have h1 : p ∣ k₀ / l.get j + l.get j := by exact_mod_cast hi
        have hpr : (l.get j + k₀ / l.get j).Prime := hgood _ (hmem j)
        rw [add_comm] at hpr
        have h2 := (Nat.prime_dvd_prime_iff_eq hp hpr).1 h1
        exact hform ⟨l.get j, hmem j, by omega⟩
  have hinf := hK (l.length + 1) c b hc1 hloc
  obtain ⟨q, hq, hqk⟩ := hinf.exists_gt k₀
  have hqp : q.Prime := by
    have h0 := (hq 0).2
    rw [hc0, hb0, one_mul, add_zero, Int.natAbs_natCast] at h0
    exact h0
  refine ⟨q, hqp, hqk, ?_⟩
  intro d hd
  have hdl : d ∈ l := (hl' d).2 hd
  obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hdl
  have h1 := (hq j.succ).2
  have e : ((k₀ / l.get j : ℕ) : ℤ) * (q : ℤ) + ((l.get j : ℕ) : ℤ) =
      ((k₀ / l.get j * q + l.get j : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcs, hbs, e, Int.natAbs_natCast] at h1
  exact h1

lemma good_mul {k₀ q : ℕ} (hk0 : 0 < k₀) (hq : q.Prime)
    (hstep : ∀ d ∈ k₀.divisors, (k₀ / d * q + d).Prime) : Good (k₀ * q) := by
  intro e he
  have hek : e ∣ k₀ * q := Nat.dvd_of_mem_divisors he
  by_cases hqe : q ∣ e
  · obtain ⟨d', rfl⟩ := hqe
    have hd' : d' ∣ k₀ := by
      rw [mul_comm k₀ q] at hek
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos hek
    have e1 : k₀ * q / (q * d') = k₀ / d' := by
      rw [mul_comm q d']
      exact Nat.mul_div_mul_right k₀ d' hq.pos
    rw [e1]
    have h := hstep (k₀ / d') (Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hd', hk0.ne'⟩)
    rw [Nat.div_div_self hd' hk0.ne'] at h
    rw [mul_comm q d']
    exact h
  · have hcop : Nat.Coprime e q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hqe).symm
    have hek' : e ∣ k₀ := hcop.dvd_of_dvd_mul_right hek
    have e1 : k₀ * q / e = q * (k₀ / e) := by
      rw [mul_comm k₀ q]
      exact Nat.mul_div_assoc q hek'
    rw [e1]
    have h := hstep e (Nat.mem_divisors.2 ⟨hek', hk0.ne'⟩)
    rw [add_comm, mul_comm]
    exact h

lemma main_pos (hK : KTuple) (n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ Even k ∧ k.primeFactors.card = n + 1 ∧ Good k := by
  induction n with
  | zero =>
    refine ⟨2, by norm_num, by decide, by simp [Nat.prime_two.primeFactors], ?_⟩
    intro d hd
    have hd2 : d ∣ 2 := Nat.dvd_of_mem_divisors hd
    have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
    have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd2 (by norm_num)
    interval_cases d <;> norm_num
  | succ n ih =>
    obtain ⟨k₀, hk0, heven, hcard, hgood⟩ := ih
    obtain ⟨q, hq, hqk, hstep⟩ := step hK k₀ hk0 heven hgood
    refine ⟨k₀ * q, Nat.mul_pos hk0 hq.pos, heven.mul_right q, ?_, good_mul hk0 hq hstep⟩
    have hq_not : q ∉ k₀.primeFactors := by
      intro h
      have h1 := Nat.le_of_dvd hk0 (Nat.dvd_of_mem_primeFactors h)
      omega
    rw [Nat.primeFactors_mul hk0.ne' hq.ne_zero, hq.primeFactors,
      Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hq_not),
      Finset.card_singleton, hcard]

end OMA.A293756

open OMA.S_oeis_a293756 OMA.A293756 in
theorem OMA.solution : type_of% @OMA.S_oeis_a293756.main := by
  intro hK n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, by simp, ?_⟩
    intro d hd
    have hd1 : d = 1 := by simpa using hd
    subst hd1
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, -, -, hcard, hgood⟩ := main_pos hK m
    exact ⟨k, hcard, hgood⟩
