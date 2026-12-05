import OMAStatements.S_oeis_a073918

-- Reduction oeis-a073918.R1 of A073918: Smallest prime which is 1 more than a product of n distinct primes: a(n) is a prime and a(n) - 1 is a squarefree number with n pri
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea: write P_k for the product of the first k primes. A squarefree N with k prime factors
-- that misses a prime q satisfies q * N >= P_(k+1) = P_k * p_k (proved below). So once
-- a(k) - 1 <= C * k * P_k (H1, a weak form of the OEIS Conjecture 2: a(k) ~ A002110(k)) and
-- p_k > C * p_(m-1) * k (H2, p_n / n -> infinity, a consequence of the Chebyshev bound),
-- every prime q <= p_(m-1) divides a(k) - 1.
-- Numerics: (a(k) - 1) / P_k <= 1.71 for all k <= 39.

namespace OMA.R_oeis_a073918_R1

open Finset

/-- For all large `k` there is a prime `p` such that `p - 1` is squarefree with exactly `k`
prime factors and `p - 1 ≤ C k P_k`, where `P_k` is the product of the first `k` primes. -/
def H1 : Prop :=
  ∃ C K : ℕ, ∀ k > K, ∃ p : ℕ, p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = k ∧
    p - 1 ≤ C * k * ∏ i ∈ range k, Nat.nth Nat.Prime i

/-- The `n`-th prime grows faster than any linear function of `n`. -/
def H2 : Prop :=
  ∀ C : ℕ, ∃ K : ℕ, ∀ n > K, C * n < Nat.nth Nat.Prime n

/-- A set of `n` distinct primes has product at least the product of the first `n` primes. -/
lemma prod_primes_ge : ∀ (n : ℕ) (S : Finset ℕ), (∀ p ∈ S, p.Prime) → S.card = n →
    ∏ i ∈ range n, Nat.nth Nat.Prime i ≤ ∏ p ∈ S, p := by
  intro n
  induction n with
  | zero => intro S _ hS; simp [Finset.card_eq_zero.mp hS]
  | succ n ih =>
    intro S hP hS
    have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
    set M := S.max' hne with hM
    have hMS : M ∈ S := S.max'_mem hne
    have hT : (S.erase M).card = n := by rw [Finset.card_erase_of_mem hMS]; omega
    have ih' := ih (S.erase M) (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hT
    have hcard : n < Nat.count Nat.Prime (M + 1) := by
      rw [Nat.count_eq_card_filter_range]
      calc n < S.card := by omega
        _ ≤ _ := Finset.card_le_card (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (S.le_max' x hx), hP x hx⟩)
    have hnth : Nat.nth Nat.Prime n ≤ M := by
      have := Nat.nth_lt_of_lt_count hcard
      omega
    rw [Finset.prod_range_succ, ← Finset.mul_prod_erase S (fun p => p) hMS, mul_comm]
    exact Nat.mul_le_mul hnth ih'

/-- A squarefree `N` with `k` prime factors not divisible by the prime `q` satisfies
`P_k * p_k ≤ q * N`. -/
lemma key (k q N : ℕ) (hq : q.Prime) (hN : Squarefree N) (hk : N.primeFactors.card = k)
    (hqN : ¬ q ∣ N) :
    (∏ i ∈ range k, Nat.nth Nat.Prime i) * Nat.nth Nat.Prime k ≤ q * N := by
  have hqS : q ∉ N.primeFactors := by
    intro h; exact hqN (Nat.dvd_of_mem_primeFactors h)
  have h := prod_primes_ge (k + 1) (insert q N.primeFactors)
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hq
      · exact Nat.prime_of_mem_primeFactors hp)
    (by rw [Finset.card_insert_of_notMem hqS, hk])
  rw [Finset.prod_insert hqS, Nat.prod_primeFactors_of_squarefree hN,
    Finset.prod_range_succ] at h
  exact h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073918.main := by
  rintro ⟨C, K1, hC⟩ h2 m _
  obtain ⟨K2, hK2⟩ := h2 (C * Nat.nth Nat.Prime (m - 1))
  refine ⟨max K1 K2, fun k hk => ?_⟩
  obtain ⟨p, hp, hsq, hcard, hle⟩ := hC k (lt_of_le_of_lt (le_max_left _ _) hk)
  have hlt := hK2 k (lt_of_le_of_lt (le_max_right _ _) hk)
  set S := {p | p.Prime ∧ Squarefree (p - 1) ∧ (p - 1).primeFactors.card = k} with hSdef
  have hpS : p ∈ S := ⟨hp, hsq, hcard⟩
  have hmem : OMA.S_oeis_a073918.a k ∈ S := Nat.sInf_mem ⟨p, hpS⟩
  have hale : OMA.S_oeis_a073918.a k ≤ p := Nat.sInf_le hpS
  obtain ⟨_, hsqa, hcarda⟩ := hmem
  set N := OMA.S_oeis_a073918.a k - 1 with hNdef
  have hNle : N ≤ C * k * ∏ i ∈ range k, Nat.nth Nat.Prime i := by omega
  have hPpos : 0 < ∏ i ∈ range k, Nat.nth Nat.Prime i :=
    Finset.prod_pos (fun i _ => (Nat.prime_nth_prime i).pos)
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro q hq
    exact (Finset.mem_filter.mp hq).2.prime
  · intro q hq
    obtain ⟨hqr, hqp⟩ := Finset.mem_filter.mp hq
    have hqle : q ≤ Nat.nth Nat.Prime (m - 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqr)
    by_contra hdvd
    have h1 := key k q N hqp hsqa hcarda hdvd
    have h2 : q * N ≤ q * (C * k * ∏ i ∈ range k, Nat.nth Nat.Prime i) :=
      Nat.mul_le_mul_left q hNle
    have h3 : (∏ i ∈ range k, Nat.nth Nat.Prime i) * Nat.nth Nat.Prime k ≤
        (∏ i ∈ range k, Nat.nth Nat.Prime i) * (q * C * k) := by
      calc _ ≤ q * N := h1
        _ ≤ q * (C * k * ∏ i ∈ range k, Nat.nth Nat.Prime i) := h2
        _ = _ := by ring
    have h4 := Nat.le_of_mul_le_mul_left h3 hPpos
    have h5 : q * C * k ≤ C * Nat.nth Nat.Prime (m - 1) * k := by
      have := Nat.mul_le_mul_right (C * k) hqle
      calc q * C * k = q * (C * k) := by ring
        _ ≤ Nat.nth Nat.Prime (m - 1) * (C * k) := this
        _ = _ := by ring
    omega

end OMA.R_oeis_a073918_R1
