import OMAStatements.S_oeis_a275148

/-!
# OEIS A275148: record positions of A085099 are infinite under Bunyakovsky

AI-assisted (Claude). Credit @timlantin.

Proof sketch.
1. For n >= 1 the polynomial X^2 + n is monic of degree 2 without integer roots, hence
   irreducible; its values at 0 and 1 are n and n + 1, which share no prime factor. Bunyakovsky
   gives infinitely many natural x with x^2 + n prime, so one with x >= 1.
2. A085099 is unbounded (unconditionally, given existence): with A = (K!)^2 and n = A (A + 2),
   n + 1 = (A + 1)^2 and for 2 <= k <= K, k^2 divides n, so n + k^2 is composite.
3. Given N, bound A085099 on [0, N] by V and take the least m >= 1 with A085099 m > V; it
   exceeds N and is a record position.
-/

namespace OMA.P275148

open OMA.S_oeis_a275148 Polynomial

theorem exists_prime (hB : Bunyakovsky) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime := by
  have hmonic : (X ^ 2 + C (n : ℤ) : ℤ[X]).Monic := monic_X_pow_add_C _ (by norm_num)
  have hdeg : (X ^ 2 + C (n : ℤ) : ℤ[X]).natDegree = 2 := natDegree_X_pow_add_C
  have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hirr : Irreducible (X ^ 2 + C (n : ℤ) : ℤ[X]) := by
    rw [hmonic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    rw [mem_roots hmonic.ne_zero] at hx
    simp only [IsRoot.def, eval_add, eval_pow, eval_X, eval_C] at hx
    nlinarith [sq_nonneg x]
  have hinf := hB _ hirr (by rw [hmonic.leadingCoeff]; norm_num) (by
    intro p hp
    by_cases h : (p : ℤ) ∣ (n : ℤ)
    · refine ⟨1, ?_⟩
      simp only [eval_add, eval_pow, eval_X, eval_C]
      intro h2
      have h3 : (p : ℤ) ∣ 1 := by
        have := dvd_sub h2 h
        rwa [show (1 : ℤ) ^ 2 + n - n = 1 by ring] at this
      have h4 : p ∣ 1 := by exact_mod_cast h3
      exact hp.one_lt.ne' (Nat.dvd_one.mp h4)
    · refine ⟨0, ?_⟩
      simpa using h)
  obtain ⟨x, hx, hx0⟩ := hinf.exists_gt 0
  refine ⟨x, hx0, ?_⟩
  have hx : Prime ((X ^ 2 + C (n : ℤ) : ℤ[X]).eval (x : ℤ)) := hx
  simp only [eval_add, eval_pow, eval_X, eval_C] at hx
  rw [Nat.prime_iff_prime_int]
  have e : ((n + x ^ 2 : ℕ) : ℤ) = (x : ℤ) ^ 2 + n := by push_cast; ring
  rw [e]; exact hx

theorem composite_run (K : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, 1 ≤ k → k ≤ K → ¬ (n + k ^ 2).Prime := by
  have hA : 0 < (K.factorial) ^ 2 := pow_pos K.factorial_pos 2
  refine ⟨K.factorial ^ 2 * (K.factorial ^ 2 + 2), Nat.mul_pos hA (by omega), ?_⟩
  intro k hk1 hkK
  rcases Nat.lt_or_ge k 2 with hlt | hge
  · have hk : k = 1 := by omega
    subst hk
    have e : K.factorial ^ 2 * (K.factorial ^ 2 + 2) + 1 ^ 2
        = (K.factorial ^ 2 + 1) * (K.factorial ^ 2 + 1) := by ring
    rw [e]
    exact Nat.not_prime_mul (by omega) (by omega)
  · have hdvd : k ^ 2 ∣ K.factorial ^ 2 :=
      pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) hkK) 2
    obtain ⟨c, hc⟩ := hdvd
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h | h
      · rw [h] at hc; omega
      · exact h
    have e : K.factorial ^ 2 * (K.factorial ^ 2 + 2) + k ^ 2
        = k ^ 2 * (c * (K.factorial ^ 2 + 2) + 1) := by rw [hc]; ring
    rw [e]
    have hk2 : 1 < k ^ 2 := Nat.one_lt_pow (by norm_num) (by omega)
    have hpos : 0 < c * (K.factorial ^ 2 + 2) := Nat.mul_pos hc0 (by omega)
    exact Nat.not_prime_mul (by omega) (by omega)

theorem unbounded (hex : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime) (K : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ K < A085099 n := by
  obtain ⟨n, hn, h⟩ := composite_run K
  refine ⟨n, hn, ?_⟩
  have hmem : A085099 n ∈ {k : ℕ | 1 ≤ k ∧ (n + k ^ 2).Prime} := Nat.sInf_mem (hex n hn)
  by_contra hlt
  exact h _ hmem.1 (by omega) hmem.2

theorem records_infinite (hex : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (n + k ^ 2).Prime) :
    Set.Infinite {m : ℕ | IsRecord m} := by
  classical
  apply Set.infinite_of_forall_exists_gt
  intro N
  have hV : ∀ j ∈ Finset.range (N + 1), A085099 j ≤ (Finset.range (N + 1)).sup A085099 :=
    fun j hj => Finset.le_sup hj
  generalize (Finset.range (N + 1)).sup A085099 = V at hV
  have hP : ∃ m : ℕ, 1 ≤ m ∧ V < A085099 m := unbounded hex V
  refine ⟨Nat.find hP, ⟨(Nat.find_spec hP).1, ?_⟩, ?_⟩
  · intro j hj1 hjm
    have hnot := Nat.find_min hP hjm
    have : A085099 j ≤ V := by
      by_contra hc
      exact hnot ⟨hj1, by omega⟩
    have := (Nat.find_spec hP).2
    omega
  · by_contra hle
    have h1 := hV (Nat.find hP) (Finset.mem_range.mpr (by omega))
    have h2 := (Nat.find_spec hP).2
    omega

end OMA.P275148

theorem OMA.solution : type_of% @OMA.S_oeis_a275148.main := fun hB =>
  ⟨OMA.P275148.exists_prime hB, OMA.P275148.records_infinite (OMA.P275148.exists_prime hB)⟩
