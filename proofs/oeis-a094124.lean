import OMAStatements.S_oeis_a094124

open OMA.S_oeis_a094124

theorem OMA.solution : type_of% @OMA.S_oeis_a094124.main := by
  intro q hq hqOdd
  have hqPos := hq.pos
  let b := Nat.factorial (q + 1)
  have hbPos : 0 < b := Nat.factorial_pos _
  -- The integers from b + 2 through b + q + 1 are composite.
  have composite (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ q + 1) : ¬ (b + k).Prime := by
    intro h
    have hd : k ∣ b := Nat.dvd_factorial (by omega) hk'
    have hd' : k ∣ b + k := dvd_add hd (dvd_refl k)
    rcases h.eq_one_or_self_of_dvd k hd' with he | he <;> omega
  have hex : ∃ p : ℕ, b + 2 ≤ p ∧ p.Prime := Nat.exists_infinite_primes _
  let p := Nat.find hex
  obtain ⟨hpLower, hpPrime⟩ : b + 2 ≤ p ∧ p.Prime := Nat.find_spec hex
  have hpGap : b + q + 1 < p := by
    by_contra! h
    have hc := composite (p - b) (by omega) (by omega)
    exact hc (by rwa [show b + (p - b) = p by omega])
  have earlier (r : ℕ) (hr : r.Prime) (hrp : r < p) : r < b + 2 := by
    by_contra! h
    exact Nat.find_min hex hrp ⟨h, hr⟩
  have mono : StrictMono (Nat.nth Nat.Prime) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpValue : q < nthPrime p := by
    have h := mono.add_le_nat (p - 1) 0
    rw [Nat.add_zero, Nat.nth_prime_zero_eq_two] at h
    unfold nthPrime
    omega
  have hpOdd : Odd (nthPrime p) := by
    apply (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (p - 1)).odd_of_ne_two
    have h := mono (show 0 < p - 1 by omega)
    rw [Nat.nth_prime_zero_eq_two] at h
    exact ne_of_gt h
  let n := nthPrime p - q
  refine ⟨n, ?_, p, hpPrime, ?_, ?_, hq, ?_⟩
  · obtain ⟨a, ha⟩ := hpOdd
    obtain ⟨c, hc⟩ := hqOdd
    exact ⟨a - c, by dsimp [n]; omega⟩
  · dsimp [n]
    omega
  · dsimp [n]
    omega
  · intro r hr hrp h
    have hrLower := hr.two_le
    have hrBound := earlier r hr hrp
    -- The increasing prime enumeration preserves the lower bound on the index gap.
    have hstep := mono.add_le_nat q (r - 1)
    have hbound := mono.monotone (show q + (r - 1) ≤ p - 1 by omega)
    change q + nthPrime r ≤ Nat.nth Nat.Prime (q + (r - 1)) at hstep
    change Nat.nth Nat.Prime (q + (r - 1)) ≤ nthPrime p at hbound
    have hlt := h.1
    dsimp [n] at hlt
    omega
