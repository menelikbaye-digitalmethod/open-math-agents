import OMAStatements.S_oeis_a284004

open OMA.S_oeis_a284004

private theorem gray_step (x : ℕ) : A006068 x = x ^^^ A006068 (x/2) := by
  cases x with
  | zero => simp
  | succ x => rw [A006068]

private theorem gray_lt {k x : ℕ} (hx : x < 2^k) : A006068 x < 2^k := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, A006068]
  | succ k ih =>
    have hdiv : x/2 < 2^k := by rw [pow_succ] at hx; omega
    rw [gray_step]
    exact Nat.xor_lt_two_pow hx ((ih hdiv).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ k)))

private theorem high_xor {k x : ℕ} (hx : x < 2^k) :
    2^k + x = 2^k ^^^ x := by
  have hor := Nat.two_pow_add_eq_or_of_lt hx 1
  simp only [mul_one] at hor
  rw [hor]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : k = i
  · subst i
    simp [Nat.testBit_lt_two_pow hx]
  · simp [h]

private theorem gray_high (k : ℕ) {x : ℕ} (hx : x < 2^k) :
    A006068 (2^k+x) = (2^(k+1)-1) ^^^ A006068 x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    decide +kernel
  | succ k ih =>
    have hd : (2^(k+1)+x)/2 = 2^k+x/2 := by rw [pow_succ]; omega
    have hxd : x/2 < 2^k := by rw [pow_succ] at hx; omega
    have hpow : 0 < (2 : ℕ)^(k+1) := Nat.two_pow_pos _
    have hmask : 2^(k+1) ^^^ (2^(k+1)-1) = 2^(k+1+1)-1 := by
      rw [← high_xor (by omega : 2^(k+1)-1 < (2 : ℕ)^(k+1)), pow_succ]
      omega
    calc
      A006068 (2^(k+1)+x) =
          (2^(k+1) ^^^ x) ^^^ ((2^(k+1)-1) ^^^ A006068 (x/2)) := by
        rw [gray_step (2^(k+1)+x), hd, ih hxd, high_xor hx]
      _ = (2^(k+1) ^^^ (2^(k+1)-1)) ^^^ (x ^^^ A006068 (x/2)) := by ac_rfl
      _ = (2^(k+1+1)-1) ^^^ A006068 x := by rw [hmask, ← gray_step]

private def weight (k x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if x.testBit i then 1 else 0

private theorem weight_succ_low (k x : ℕ) (h : x < 2^k) :
    weight (k+1) x = weight k x := by
  unfold weight
  rw [Finset.sum_range_succ]
  simp only [Nat.testBit_lt_two_pow h, Bool.false_eq_true, if_false, add_zero]

private theorem weight_complement (k x : ℕ) :
    weight k ((2^k-1) ^^^ x) + weight k x = k := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.range k, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h := Finset.mem_range.mp hi
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
      cases hx : x.testBit i <;> simp [h]
    _ = k := by simp

private theorem run_next (k : ℕ) :
    run (k+1) = run k ++ (run k).map (fun x => (k+1)-x) := by
  cases k <;> rfl

private theorem run_length (k : ℕ) : (run k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [run_next, List.length_append, List.length_map, ih, pow_succ]
    omega

private theorem run_weight (k x : ℕ) (hx : x < 2^k) :
    (run k).getD x 0 = weight k (A006068 x) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, run, weight]
  | succ k ih =>
    rw [run_next]
    by_cases hl : x < 2^k
    · rw [List.getD_append _ _ _ _ (by simpa only [run_length] using hl), ih x hl]
      exact (weight_succ_low _ _ (gray_lt hl)).symm
    · have hlen : (run k).length ≤ x := by rw [run_length]; omega
      rw [List.getD_append_right _ _ _ _ hlen, run_length]
      let y := x-2^k
      have hpow : (2:ℕ)^(k+1) = 2^k*2 := pow_succ _ _
      have hy : y < 2^k := by dsimp [y]; omega
      have hxy : 2^k+y = x := by dsimp [y]; omega
      change ((run k).map _).getD y 0 = _
      have hget : ((run k).map (fun a => (k+1)-a)).getD y 0 =
          (k+1)-(run k).getD y 0 := by
        have hi : y < (run k).length := by rwa [run_length]
        rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
        simp
      rw [hget, ih y hy, ← hxy, gray_high k hy]
      have hsmall : weight (k+1) (A006068 y) = weight k (A006068 y) :=
        weight_succ_low _ _ (gray_lt hy)
      have he := weight_complement (k+1) (A006068 y)
      omega

private theorem bit_primes_next (k x : ℕ) :
    bitPrimes k x = (if x%2=1 then prime (k+1) else 1) * bitPrimes (k+1) (x/2) := by
  cases x with
  | zero => simp [bitPrimes]
  | succ x => rw [bitPrimes]

private theorem bit_primes_nonzero (k x : ℕ) : bitPrimes k x ≠ 0 := by
  induction x using Nat.strong_induction_on generalizing k with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx, bitPrimes]
    · have hp : (prime (k+1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
      rw [bit_primes_next]
      split <;> exact mul_ne_zero (by first | exact hp.ne_zero | decide) (ih _ (by omega) _)

private theorem factor_length (j k x : ℕ) (h : x < 2^j) :
    (bitPrimes k x).primeFactorsList.length = weight j x := by
  induction j generalizing k x with
  | zero =>
    have : x = 0 := by simpa using h
    simp [this, bitPrimes, weight]
  | succ j ih =>
    have hdiv : x/2 < 2^j := by rw [pow_succ] at h; omega
    have hp : (prime (k+1)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
    rw [bit_primes_next]
    unfold weight
    rw [Finset.sum_range_succ']
    simp only [Nat.testBit_succ, Nat.testBit_zero]
    by_cases hx : x%2=1
    · simp only [hx, if_true, decide_true]
      have hh := (Nat.perm_primeFactorsList_mul hp.ne_zero (bit_primes_nonzero (k+1) (x/2))).length_eq
      rw [List.length_append, Nat.primeFactorsList_prime hp, List.length_singleton] at hh
      rw [hh, ih (k+1) (x/2) hdiv]
      simp only [weight, add_comm]
    · simp [hx, ih (k+1) (x/2) hdiv, weight]

theorem OMA.solution : type_of% @OMA.S_oeis_a284004.main := by
  intro n
  have hn : n < 2^(n+1) := n.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
  congr 1
  change (bitPrimes 0 (A006068 n)).primeFactorsList.length = (run (n+1)).getD n 0
  exact (factor_length (n+1) 0 _ (gray_lt hn)).trans (run_weight _ _ hn).symm