import OMAStatements.S_oeis_a253628

-- Reduction oeis-a253628.R1 of OEIS A253628: psi(n) mod n, Dedekind psi function
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: primes give psi(p) mod p = 1; n = 1 fails; every non-squarefree n fails
-- (p^2 | n forces p | psi n); every n with prime factors p, q such that p | q + 1 fails
-- (then p | psi n), in particular every even composite n. Left: squarefree composite n
-- with no such pair, split by the number of prime factors (at most 5, or at least 6).

namespace OMA.R_oeis_a253628_R1

/-- Squarefree composite `n` with at most five prime factors and no pair `p ∣ q + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ p ∣ q + 1) →
    n.primeFactors.card ≤ 5 → OMA.S_oeis_a253628.psi n % n ≠ 1

/-- Squarefree composite `n` with at least six prime factors and no pair `p ∣ q + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ p ∣ q + 1) →
    6 ≤ n.primeFactors.card → OMA.S_oeis_a253628.psi n % n ≠ 1

lemma mod_ne_of_dvd {n d : ℕ} (hd : 1 < d) (hdn : d ∣ n)
    (hdp : d ∣ OMA.S_oeis_a253628.psi n) : OMA.S_oeis_a253628.psi n % n ≠ 1 := by
  intro h
  have h1 : OMA.S_oeis_a253628.psi n % n % d = OMA.S_oeis_a253628.psi n % d :=
    Nat.mod_mod_of_dvd _ hdn
  rw [h, Nat.mod_eq_of_lt hd, Nat.mod_eq_zero_of_dvd hdp] at h1
  exact one_ne_zero h1

lemma succ_dvd_psi {n q : ℕ} (hq : q ∈ n.primeFactors) :
    q + 1 ∣ OMA.S_oeis_a253628.psi n := by
  unfold OMA.S_oeis_a253628.psi
  exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem (fun p => p + 1) hq) _

lemma primeFactors_div_eq {n p : ℕ} (hp : p.Prime) (h : p * p ∣ n) (hn : n ≠ 0) :
    (n / p).primeFactors = n.primeFactors := by
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) h
  have hnp : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
  have hne : n / p ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnp
    exact hn hnp
  ext q
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hqd, _⟩
    exact ⟨hq, hqd.trans (Nat.div_dvd_of_dvd hpn), hn⟩
  · rintro ⟨hq, hqd, _⟩
    refine ⟨hq, ?_, hne⟩
    by_cases hqp : q = p
    · subst hqp
      obtain ⟨c, hc⟩ := h
      rw [hc, Nat.mul_assoc, Nat.mul_div_cancel_left _ hq.pos]
      exact dvd_mul_right _ _
    · rw [hnp] at hqd
      exact ((Nat.Prime.dvd_mul hq).1 hqd).resolve_left
        (fun h' => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h'))

lemma dvd_psi_of_sq {n p : ℕ} (hp : p.Prime) (h : p * p ∣ n) (hn : n ≠ 0) :
    p ∣ OMA.S_oeis_a253628.psi n := by
  have hpn : p ∣ n := dvd_trans (dvd_mul_right p p) h
  have hnp : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
  have hrad : (∏ q ∈ n.primeFactors, q) ∣ n / p := by
    have := Nat.prod_primeFactors_dvd (n / p)
    rwa [primeFactors_div_eq hp h hn] at this
  have hpos : 0 < ∏ q ∈ n.primeFactors, q :=
    Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  obtain ⟨c, hc⟩ := hrad
  have hdiv : n / (∏ q ∈ n.primeFactors, q) = p * c := by
    have e : n = (∏ q ∈ n.primeFactors, q) * (p * c) :=
      calc n = p * (n / p) := hnp
        _ = p * ((∏ q ∈ n.primeFactors, q) * c) := by rw [hc]
        _ = (∏ q ∈ n.primeFactors, q) * (p * c) := by ring
    exact Nat.div_eq_of_eq_mul_right hpos e
  unfold OMA.S_oeis_a253628.psi
  rw [hdiv, Nat.mul_assoc]
  exact dvd_mul_right _ _

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a253628.main := by
  intro h1 h2 n hn
  constructor
  · intro h
    by_contra hp
    have hn1 : 1 < n := by
      rcases Nat.lt_or_ge 1 n with h' | h'
      · exact h'
      · have : n = 1 := by omega
        rw [this, Nat.mod_one] at h
        exact absurd h zero_ne_one
    have hn0 : n ≠ 0 := by omega
    by_cases hsq : Squarefree n
    · by_cases hpq : ∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ∣ q + 1
      · obtain ⟨p, hpm, q, hqm, hd⟩ := hpq
        exact mod_ne_of_dvd (Nat.prime_of_mem_primeFactors hpm).one_lt
          (Nat.dvd_of_mem_primeFactors hpm) (hd.trans (succ_dvd_psi hqm)) h
      · push Not at hpq
        rcases Nat.lt_or_ge n.primeFactors.card 6 with hc | hc
        · exact h1 n hn1 hp hsq hpq (by omega) h
        · exact h2 n hn1 hp hsq hpq hc h
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hpp, hpd⟩ := hsq
      exact mod_ne_of_dvd hpp.one_lt (dvd_trans (dvd_mul_right p p) hpd)
        (dvd_psi_of_sq hpp hpd hn0) h
  · intro hp
    have hpsi : OMA.S_oeis_a253628.psi n = n + 1 := by
      unfold OMA.S_oeis_a253628.psi
      rw [Nat.Prime.primeFactors hp]
      simp [Nat.div_self hp.pos]
    rw [hpsi, Nat.add_mod_left, Nat.mod_eq_of_lt hp.one_lt]

end OMA.R_oeis_a253628_R1
