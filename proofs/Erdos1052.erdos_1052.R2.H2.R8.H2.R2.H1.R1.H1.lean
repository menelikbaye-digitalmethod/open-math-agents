import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1
import Mathlib

/-!
Each positive iteration of the prime-peeling map `peel` replaces a prime factor `p`
with `p + 1` in strictly decreasing order while staying outside the excluded set.
Induction on the step count yields the finite set `P` of peeled primes and the
corresponding product balance.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R1.H1]
  set peel : ℕ × ℕ → ℕ × ℕ := fun s =>
    let p := (s.1.primeFactors \ {2, 3, 139}).sup id
    if p = 0 then s
    else if p < s.2 ∧ p ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
    then (s.1 / p * (p + 1), p) else (0, 0) with hpeel_def
  have hpeel_zero : ∀ k : ℕ, (peel^[k]) (0, 0) = (0, 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [hpeel_def]
  intro n b k v hv hterm
  induction k generalizing n b with
  | zero =>
    simp only [Function.iterate_zero, id_eq] at hterm
    refine ⟨∅, ?_, ?_⟩
    · intro p hp
      exact False.elim (Finset.notMem_empty p hp)
    · simp [hterm]
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hterm
    let S : Finset ℕ := n.primeFactors \ {2, 3, 139}
    let p : ℕ := S.sup id
    have hstep : peel (n, b) =
        if p = 0 then (n, b)
        else if p < b ∧ p ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
        then (n / p * (p + 1), p) else (0, 0) := rfl
    rw [hstep] at hterm
    by_cases hp0 : p = 0
    · rw [if_pos hp0] at hterm
      exact ih n b hterm
    · rw [if_neg hp0] at hterm
      by_cases hcond : p < b ∧ p ∉ ({5, 19, 23, 137, 151, 547, 4831, 9661} : Finset ℕ)
      · rw [if_pos hcond] at hterm
        have hSne : S.Nonempty := by
          by_contra hS
          rw [Finset.not_nonempty_iff_eq_empty] at hS
          exact hp0 (by simp [p, hS])
        obtain ⟨q, hqS, hpq⟩ := Finset.exists_mem_eq_sup S hSne id
        have hpS : p ∈ S := by
          simpa [p, hpq] using hqS
        have hp_mem : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hpS).1
        have hp_not_core : p ∉ ({2, 3, 139} : Finset ℕ) := (Finset.mem_sdiff.mp hpS).2
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
        obtain ⟨P', hP'_props, hP'_bal⟩ := ih (n / p * (p + 1)) p hterm
        have hp_not_in : p ∉ P' := fun h => lt_irrefl p (hP'_props p h).2.1
        refine ⟨insert p P', ?_, ?_⟩
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · refine ⟨hp_prime, hcond.1, ?_⟩
            have h1 := hp_not_core
            have h2 := hcond.2
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2 ⊢
            omega
          · obtain ⟨hr_prime, hr_lt, hr_not⟩ := hP'_props r hr'
            exact ⟨hr_prime, lt_trans hr_lt hcond.1, hr_not⟩
        · rw [Finset.prod_insert hp_not_in, Finset.prod_insert hp_not_in]
          have hdiv : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
          calc
            n * ((p + 1) * ∏ x ∈ P', (x + 1))
                = p * (n / p) * ((p + 1) * ∏ x ∈ P', (x + 1)) := by rw [hdiv]
            _ = p * (n / p * (p + 1) * ∏ x ∈ P', (x + 1)) := by ring
            _ = p * (v * ∏ x ∈ P', x) := congrArg (p * ·) hP'_bal
            _ = v * (p * ∏ x ∈ P', x) := by ring
      · rw [if_neg hcond, hpeel_zero k] at hterm
        simp only at hterm
        omega
