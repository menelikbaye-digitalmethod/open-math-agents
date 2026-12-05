import OMAStatements.S_oeis_a087564

-- Reduction oeis-a087564.R1 of A087564: a(n) = smallest prime of the form n*(n+1)*(n+2)*...*(n+k) + 1, or 0 if no such prime exists.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a087564_R1

-- After the short intervals are exhausted, find an endpoint missed by the
-- reflected factorial congruences for potential prime factors.
def H1 : Prop :=
  ∀ a : ℕ, 2 ≤ a →
    (∀ j : ℕ, a < j → j < 2 * a → ¬ (j.factorial / a.factorial + 1).Prime) →
    ∃ m : ℕ, 2 * a ≤ m ∧
      ∀ r : ℕ, (m + r + 1).Prime →
        (m + r + 1)^2 * a.factorial ≤ m.factorial + a.factorial →
        (a.factorial : ZMod (m + r + 1)) * (r.factorial : ZMod (m + r + 1)) ≠ (-1)^r

-- Wilson's theorem, as formalized by ZMod.wilsons_lemma in Mathlib.NumberTheory.Wilson.
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ((p - 1).factorial : ZMod p) = -1

section

private lemma endpoint_product (a m : ℕ) (ha : a ≤ m) :
    (a + 1).ascFactorial (m - a) = m.factorial / a.factorial := by
  rw [Nat.ascFactorial_eq_div, Nat.add_sub_of_le ha]

private lemma prime_dvd_interval_product (a m p : ℕ) (hm : 2 * a ≤ m)
    (hp : p.Prime) (hpm : p ≤ m) : p ∣ (a + 1).ascFactorial (m - a) := by
  by_cases hpa : p ≤ a
  · exact (Nat.dvd_factorial hp.pos (show p ≤ m - a by omega)).trans
      (Nat.factorial_dvd_ascFactorial _ _)
  · have hindex : p - (a + 1) ∈ Finset.range (m - a) := Finset.mem_range.mpr (by omega)
    have hfactor := Finset.dvd_prod_of_mem (fun i => a + 1 + i) hindex
    rw [show a + 1 + (p - (a + 1)) = p by omega] at hfactor
    rwa [Nat.ascFactorial_eq_prod_range]

-- Complete m! to (p - 1)! and reflect the final r factors modulo p.
private lemma reflected_congruence (wilson : H2) (a m r : ℕ)
    (hp : (m + r + 1).Prime) (hdvd : m + r + 1 ∣ m.factorial + a.factorial) :
    (a.factorial : ZMod (m + r + 1)) * (r.factorial : ZMod (m + r + 1)) = (-1)^r := by
  let p := m + r + 1
  change (a.factorial : ZMod p) * (r.factorial : ZMod p) = (-1)^r
  have hpSplit : p - 1 - r = m := by dsimp [p]; omega
  have hnegative : (m.factorial : ZMod p) = -(a.factorial : ZMod p) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact hdvd
  have hsplit : ((p - 1).factorial : ZMod p) =
      (m.factorial : ZMod p) * ((-1)^r * (r.factorial : ZMod p)) := by
    have h := Nat.factorial_mul_descFactorial (n := p - 1) (k := r) (by dsimp [p]; omega)
    rw [hpSplit] at h
    rw [← h, Nat.cast_mul, ZMod.cast_descFactorial (show r ≤ p by dsimp [p]; omega)]
  have hsign : ((-1 : ZMod p)^r) * (-1)^r = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hw := wilson p hp
  rw [hsplit, hnegative, neg_mul] at hw
  have heq : (a.factorial : ZMod p) * (r.factorial : ZMod p) * (-1)^r = 1 := by
    simpa only [mul_left_comm, mul_comm, mul_assoc] using neg_injective hw
  calc
    (a.factorial : ZMod p) * (r.factorial : ZMod p) =
        ((a.factorial : ZMod p) * (r.factorial : ZMod p) * (-1)^r) * (-1)^r := by
      rw [mul_assoc _ ((-1 : ZMod p)^r), hsign, mul_one]
    _ = (-1)^r := by rw [heq, one_mul]

private lemma endpoint_prime (wilson : H2) (a m : ℕ) (hm : 2 * a ≤ m)
    (havoid : ∀ r : ℕ, (m + r + 1).Prime →
      (m + r + 1)^2 * a.factorial ≤ m.factorial + a.factorial →
      (a.factorial : ZMod (m + r + 1)) * (r.factorial : ZMod (m + r + 1)) ≠ (-1)^r) :
    (m.factorial / a.factorial + 1).Prime := by
  let N := m.factorial / a.factorial + 1
  have hN : 1 < N := by
    dsimp [N]
    rw [← endpoint_product a m (by omega)]
    exact Nat.succ_lt_succ (Nat.ascFactorial_pos a (m - a))
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hdvd : p ∣ N := Nat.minFac_dvd N
  have hsquare : p^2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  -- Any prime at most m divides the interval product, hence cannot divide N.
  have hlarge : m < p := by
    by_contra! hpm
    have hproduct : p ∣ m.factorial / a.factorial := by
      rw [← endpoint_product a m (by omega)]
      exact prime_dvd_interval_product a m p hm hp hpm
    change p ∣ m.factorial / a.factorial + 1 at hdvd
    exact hp.not_dvd_one ((Nat.dvd_add_right hproduct).mp hdvd)
  have hmul : N * a.factorial = m.factorial + a.factorial := by
    dsimp [N]
    rw [Nat.add_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (show a ≤ m by omega)),
      Nat.one_mul]
  have hdvd' : p ∣ m.factorial + a.factorial :=
    hmul ▸ dvd_mul_of_dvd_left hdvd a.factorial
  have hbound : p^2 * a.factorial ≤ m.factorial + a.factorial :=
    hmul ▸ Nat.mul_le_mul_right a.factorial hsquare
  obtain ⟨r, hr⟩ : ∃ r : ℕ, p = m + r + 1 := ⟨p - m - 1, by omega⟩
  rw [hr] at hp hbound hdvd'
  exact havoid r hp hbound (reflected_congruence wilson a m r hp hdvd')

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087564.main := by
  intro h1 h2 n hn
  have endpoint (a m : ℕ) (hn' : n = a + 1) (hm : a < m)
      (hp : (m.factorial / a.factorial + 1).Prime) :
      ∃ k : ℕ, ((∏ i ∈ Finset.range (k + 1), (n + i)) + 1).Prime := by
    refine ⟨m - a - 1, ?_⟩
    rwa [hn', show m - a - 1 + 1 = m - a by omega, ← Nat.ascFactorial_eq_prod_range,
      endpoint_product a m hm.le]
  by_cases hsmall : n ≤ 2
  · refine ⟨0, ?_⟩
    simp only [Nat.zero_add, Finset.prod_range_one, Nat.add_zero]
    interval_cases n
    · exact Nat.prime_two
    · exact Nat.prime_three
  let a := n - 1
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hna : n = a + 1 := by dsimp [a]; omega
  by_cases hshort : ∃ j : ℕ, a < j ∧ j < 2 * a ∧ (j.factorial / a.factorial + 1).Prime
  · obtain ⟨j, hj, _, hp⟩ := hshort
    exact endpoint a j hna hj hp
  have hnone (j : ℕ) (haj : a < j) (hj : j < 2 * a) :
      ¬ (j.factorial / a.factorial + 1).Prime := fun hp => hshort ⟨j, haj, hj, hp⟩
  obtain ⟨m, hm, havoid⟩ := h1 a ha hnone
  exact endpoint a m hna (by omega) (endpoint_prime h2 a m hm havoid)

end OMA.R_oeis_a087564_R1
