import OMAStatements.S_oeis_a391939

/-!
For a number with at most t primorial-base digits and digit sum c, its
primorial exponential is at most (2^t)^c, by Bertrand's postulate.
If it has exactly t digits, the number itself is at least (t-1)!.
For a composite number, the square of its arithmetic derivative is at
least the number. A fixed exponential cannot dominate the factorial.
-/

open OMA.S_oeis_a391939

namespace PrimorialDigits

private noncomputable abbrev primeAt (i : ℕ) := Nat.nth Nat.Prime i

private lemma prime_strict : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma prime_lower (i : ℕ) : i + 2 ≤ primeAt i := by
  induction i with
  | zero => simp [primeAt]
  | succ i ih =>
    change i + 2 < primeAt i.succ
    exact ih.trans_lt (prime_strict (Nat.lt_succ_self i))

private lemma prime_upper (i : ℕ) : primeAt i ≤ 2 ^ (i + 1) := by
  induction i with
  | zero => simp [primeAt]
  | succ i ih =>
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (primeAt i)
      (by have := prime_lower i; omega)
    obtain ⟨j, hj⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
    change primeAt j = p at hj
    rw [← hj] at hlt hle
    have hij : i < j := prime_strict.lt_iff_lt.mp hlt
    calc
      primeAt (i + 1) ≤ primeAt j := prime_strict.monotone hij
      _ ≤ 2 * primeAt i := hle
      _ ≤ 2 * 2 ^ (i + 1) := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (i + 1 + 1) := (pow_succ' _ _).symm

/-- Place value of digit i: the product of the first i primes. -/
private noncomputable def place : ℕ → ℕ
  | 0 => 1
  | i + 1 => place i * primeAt i

private lemma factorial_le_place (i : ℕ) : i.factorial ≤ place i := by
  induction i with
  | zero => simp [place]
  | succ i ih =>
    rw [Nat.factorial_succ, place, Nat.mul_comm (i+1)]
    exact Nat.mul_le_mul ih (by have := prime_lower i; omega)

private lemma place_strict : StrictMono place := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 0 < place i := (Nat.factorial_pos i).trans_le (factorial_le_place i)
  have hq : 1 < primeAt i := by have := prime_lower i; omega
  simpa [place] using Nat.mul_lt_mul_of_pos_left hq hp

private lemma locate {k : ℕ} (hk : 1 ≤ k) :
    ∃ m, place m ≤ k ∧ k < place (m+1) := by
  classical
  have hex : ∃ i, k < place i :=
    ⟨k+1, (Nat.lt_succ_self k).trans_le (place_strict.id_le _)⟩
  have h := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero =>
    rw [hm] at h
    change k < 1 at h
    omega
  | succ m =>
    refine ⟨m, Nat.le_of_not_gt (Nat.find_min hex (by rw [hm]; omega)), ?_⟩
    rwa [hm] at h

/-- Dropping a digit preserves the upper bound on the remaining place value. -/
private lemma digit_bound (t f i n : ℕ) (h : place i * n < place t) :
    pe f i n ≤ (2 ^ t) ^ ps f i n := by
  induction f generalizing i n with
  | zero => simp [pe, ps]
  | succ f ih =>
    by_cases hn : n = 0
    · simp [pe, ps, hn]
    have hplace : place i ≤ place i * n := by
      simpa using Nat.mul_le_mul_left (place i) (show 1 ≤ n by omega)
    have hit : i < t := place_strict.lt_iff_lt.mp (hplace.trans_lt h)
    have hprime : primeAt i ≤ 2 ^ t :=
      (prime_upper i).trans (Nat.pow_le_pow_right (by decide) hit)
    have hnext : place (i + 1) * (n / primeAt i) < place t := by
      apply lt_of_le_of_lt _ h
      rw [place, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n (primeAt i))
    simp only [pe, ps, if_neg hn, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hprime _) (ih _ _ hnext)

private lemma composite_le_derivative_sq {k : ℕ} (hk : 1 < k) (hc : ¬ k.Prime) :
    k ≤ ad k ^ 2 := by
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ k := Nat.minFac_dvd _
  have hm : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
  have hf : 1 ≤ k.factorization p := hp.factorization_pos_of_dvd (by omega) hd
  have hco : k / p ≤ ad k := calc
    k / p = 1 * (k / p) := (one_mul _).symm
    _ ≤ k.factorization p * (k / p) := Nat.mul_le_mul_right _ hf
    _ ≤ ad k := Finset.single_le_sum (f := fun q => k.factorization q * (k / q))
      (fun _ _ => Nat.zero_le _) hm
  calc
    k = p * (k / p) := (Nat.mul_div_cancel' hd).symm
    _ ≤ ad k * ad k := Nat.mul_le_mul ((Nat.minFac_le_div (by omega) hc).trans hco) hco
    _ = ad k ^ 2 := (pow_two _).symm

end PrimorialDigits

open PrimorialDigits in
theorem OMA.solution : type_of% @OMA.S_oeis_a391939.main := by
  intro c _
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Nat.eventually_pow_lt_factorial_sub (2 ^ (2*c)) 1)
  refine (Set.finite_lt_nat (place N)).subset ?_
  rintro k ⟨⟨hk, hc, hd⟩, hs⟩
  obtain ⟨m, hlo, hhi⟩ := locate hk.le
  have hpe := digit_bound (m+1) k 0 k (by simpa [place] using hhi)
  change ps k 0 k = c at hs
  change ad k ≤ pe k 0 k at hd
  rw [hs] at hpe
  have hbound : k ≤ (2 ^ (2*c)) ^ (m+1) := calc
    k ≤ ad k ^ 2 := composite_le_derivative_sq hk hc
    _ ≤ ((2 ^ (m+1)) ^ c) ^ 2 := Nat.pow_le_pow_left (hd.trans hpe) _
    _ = (2 ^ (2*c)) ^ (m+1) := by simp only [← pow_mul]; congr 1; ring
  have hindex : m + 1 < N := by
    by_contra! hn
    have hlarge : (2 ^ (2*c)) ^ (m+1) < m.factorial := by simpa using hN (m+1) hn
    exact (not_lt_of_ge hbound) (hlarge.trans_le ((factorial_le_place m).trans hlo))
  exact hhi.trans_le (place_strict.monotone hindex.le)
