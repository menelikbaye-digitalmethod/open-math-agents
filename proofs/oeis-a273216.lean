import OMAStatements.S_oeis_a273216

open Function OMA.S_oeis_a273216

private theorem oddComposite_infinite : (Set.ofPred OddComposite).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  refine ⟨3 * (2 * n + 3), ?_, by omega⟩
  change 1 < 3 * (2 * n + 3) ∧ (3 * (2 * n + 3)) % 2 = 1 ∧
    ¬ (3 * (2 * n + 3)).Prime
  refine ⟨by omega, by omega, ?_⟩
  rw [Nat.prime_mul_iff]
  omega

private theorem exists_firstPrime_of_reaches_one {x k : ℕ}
    (hx : 1 < x) (hk : (step^[k]) x = 1) : ∃ p, FirstPrime x p := by
  have hprime : ∃ j, ((step^[j]) x).Prime := by
    cases k with
    | zero =>
      change x = 1 at hk
      omega
    | succ j =>
      rw [Function.iterate_succ_apply'] at hk
      have step_eq_one (y : ℕ) (hy : step y = 1) : y = 2 := by
        unfold step at hy
        split at hy <;> omega
      exact ⟨j, step_eq_one _ hk ▸ Nat.prime_two⟩
  refine ⟨(step^[Nat.find hprime]) x, Nat.find_spec hprime, Nat.find hprime, rfl, ?_⟩
  intro j hj
  exact Nat.find_min hprime hj

private theorem step_mod_three_ne_zero {x : ℕ} (hx : x % 3 ≠ 0) :
    step x % 3 ≠ 0 := by
  unfold step
  split <;> omega

private theorem firstPrime_ne_three {x p : ℕ} (hx : OddComposite x)
    (hp : FirstPrime x p) : p ≠ 3 := by
  obtain ⟨_, hodd, hcomposite⟩ := hx
  obtain ⟨hprime, k, hhit, _⟩ := hp
  have havoid (j : ℕ) : (step^[j]) (step x) % 3 ≠ 0 := by
    induction j with
    | zero =>
      rw [Function.iterate_zero_apply, step, if_neg (show x % 2 ≠ 0 by omega)]
      omega
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact step_mod_three_ne_zero ih
  cases k with
  | zero =>
    change x = p at hhit
    exact (hcomposite (hhit ▸ hprime)).elim
  | succ j =>
    rw [Function.iterate_succ_apply] at hhit
    have hmod := havoid j
    rw [hhit] at hmod
    omega

/-- The chain from a power of two times p consists of halvings down to p. -/
private theorem halving_trace {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (step^[k]) (2 ^ k * p) = p ∧
      ∀ j < k, ¬ ((step^[j]) (2 ^ k * p)).Prime := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : 2 ^ (k + 1) * p = 2 * (2 ^ k * p) := by
      rw [pow_succ]
      ac_rfl
    have hstep : step (2 ^ (k + 1) * p) = 2 ^ k * p := by
      rw [hmul, step, if_pos (by omega)]
      omega
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep]
      exact ih.1
    · intro j hj
      cases j with
      | zero =>
        have hpow : 1 ≤ (2 : ℕ) ^ k := Nat.succ_le_of_lt (by positivity)
        have hle : p ≤ 2 ^ k * p := by
          simpa only [one_mul] using Nat.mul_le_mul_right p hpow
        have hpgt := hp.one_lt
        rw [Function.iterate_zero_apply, hmul, Nat.prime_mul_iff]
        omega
      | succ j =>
        rw [Function.iterate_succ_apply, hstep]
        exact ih.2 j (by omega)

/-- Choose a seed u > 1 with 3u + 1 equal to a positive power of two times p. -/
private theorem exists_seed {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    ∃ k u : ℕ, 1 < u ∧ 2 ^ k * p = 3 * u + 1 ∧ (2 ^ k * p) % 2 = 0 := by
  have hpgt := hp.one_lt
  have hmod : p % 3 ≠ 0 := by
    intro h
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm
  by_cases h : p % 3 = 1
  · refine ⟨2, (4 * p - 1) / 3, ?_⟩
    norm_num
    omega
  · refine ⟨3, (8 * p - 1) / 3, ?_⟩
    norm_num
    omega

private theorem exists_oddComposite_firstPrime {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    ∃ x, OddComposite x ∧ FirstPrime x p := by
  obtain ⟨k, u, hu, hseed, heven⟩ := exists_seed hp hne
  let v := 2 ^ k * p
  change v = 3 * u + 1 at hseed
  change v % 2 = 0 at heven
  -- Euler's theorem gives a positive exponent returning 2 to 1 modulo 3u.
  have hcop : Nat.Coprime 2 (3 * u) := by
    rw [Nat.prime_two.coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero]
    omega
  let t := Nat.totient (3 * u)
  have ht : 0 < t := Nat.totient_pos.mpr (by omega)
  have hpow : 1 < 2 ^ t := Nat.one_lt_pow (by omega) (by decide)
  have hperiod : (1 : ℕ) ≡ 2 ^ t [MOD 3 * u] := (Nat.ModEq.pow_totient hcop).symm
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (Nat.le_of_lt hpow)).mp hperiod
  have hfactor : 2 ^ t = 1 + (3 * u) * q := by omega
  have hqpos : 0 < q := by
    by_contra! hzero
    have hzero' : q = 0 := by omega
    simp [hzero'] at hfactor
    omega
  -- The new start is a product of two odd factors greater than one.
  let x := u * (1 + v * q)
  have hprod : 0 < v * q := Nat.mul_pos (by omega) hqpos
  have hxgt : 1 < x := by
    have hle := Nat.mul_le_mul_left u (show 1 ≤ 1 + v * q by omega)
    simp only [mul_one] at hle
    exact hu.trans_le hle
  have hxcomp : ¬ x.Prime := by
    change ¬ (u * (1 + v * q)).Prime
    rw [Nat.prime_mul_iff]
    omega
  have hxeq : 3 * x + 1 = v * 2 ^ t := by
    calc
      3 * x + 1 = (3 * u + 1) + v * ((3 * u) * q) := by dsimp [x]; ring
      _ = v * 2 ^ t := by rw [← hseed, hfactor]; ring
  have hxodd : x % 2 = 1 := by
    have hmod : (v * 2 ^ t) % 2 = 0 := by
      rw [Nat.mul_mod, heven, zero_mul, Nat.zero_mod]
    rw [← hxeq] at hmod
    omega
  have hxstep : step x = 2 ^ (k + t) * p := by
    rw [step, if_neg (show x % 2 ≠ 0 by omega), hxeq, pow_add]
    dsimp [v]
    ac_rfl
  obtain ⟨hhit, hbefore⟩ := halving_trace hp (k + t)
  refine ⟨x, ⟨hxgt, hxodd, hxcomp⟩, hp, (k + t).succ, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hxstep]
    exact hhit
  · intro j hj
    cases j with
    | zero => exact hxcomp
    | succ j =>
      rw [Function.iterate_succ_apply, hxstep]
      exact hbefore j (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a273216.main := by
  constructor
  · intro hCollatz n hn
    have hs : OddComposite (start n) := Nat.nth_mem_of_infinite oddComposite_infinite (n - 1)
    obtain ⟨k, hk⟩ := hCollatz (start n) (by have := hs.1; omega)
    obtain ⟨p, hp⟩ := exists_firstPrime_of_reaches_one hs.1 hk
    exact ⟨p, hn, hp⟩
  · intro p hp
    constructor
    · rintro ⟨n, _, hhit⟩
      exact firstPrime_ne_three (Nat.nth_mem_of_infinite oddComposite_infinite (n - 1)) hhit
    · intro hne
      obtain ⟨x, hx, hhit⟩ := exists_oddComposite_firstPrime hp hne
      have hr : x ∈ Set.range (Nat.nth OddComposite) := by
        rw [Nat.range_nth_of_infinite oddComposite_infinite]
        exact hx
      obtain ⟨i, hi⟩ := hr
      refine ⟨i + 1, by omega, ?_⟩
      simpa only [start, Nat.add_sub_cancel, hi] using hhit
