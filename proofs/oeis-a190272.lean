import OMAStatements.S_oeis_a190272

open OMA.S_oeis_a190272

private theorem derivative_prime_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    derivative (p * q) = p + q := by
  have factors := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
  rw [Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq] at factors
  unfold derivative
  rw [(factors.map (fun r => p * q / r)).sum_eq]
  simp [Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos, add_comm]

private theorem gcd_gt_one_of_common_prime {p a n : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hn : p ∣ n) (hnpos : 0 < n) : 1 < a.gcd n := by
  exact lt_of_lt_of_le hp.one_lt
    (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hnpos) (Nat.dvd_gcd ha hn))

private theorem infinitely_many_multiples (hd : Dickson) {p : ℕ} (hp : p.Prime) :
    {n ∈ terms | p ∣ n}.Infinite := by
  let slope : Fin 2 → ℤ := ![1, p]
  let intercept : Fin 2 → ℤ := ![1, -1]
  have hslope (i : Fin 2) : 0 < slope i := by
    fin_cases i <;> simp [slope, hp.pos]
  have hlocal (l : ℕ) (hl : l.Prime) :
      ∃ x : ℤ, ∀ i, ¬ ((l : ℤ) ∣ slope i * x + intercept i) := by
    have hone : ¬ ((l : ℤ) ∣ (1 : ℤ)) := by exact_mod_cast hl.not_dvd_one
    refine ⟨0, ?_⟩
    intro i
    fin_cases i <;> simpa [intercept, Int.dvd_neg] using hone
  have hinf := hd 2 slope intercept (by decide) hslope hlocal
  apply Set.infinite_of_forall_exists_gt
  intro bound
  obtain ⟨x, hx, hbound⟩ := hinf.exists_gt bound
  change 0 < x ∧ ∀ i, (slope i * (x : ℤ) + intercept i).toNat.Prime at hx
  let q := ((p : ℤ) * (x : ℤ) + (-1)).toNat
  have hq : q.Prime := by simpa [q, slope, intercept] using hx.2 1
  have ht : (x + 1).Prime := by simpa [slope, intercept] using hx.2 0
  have hmul : (2 : ℤ) * x ≤ (p : ℤ) * x := by
    gcongr
    exact_mod_cast hp.two_le
  have hxpos : (0 : ℤ) < x := by exact_mod_cast hx.1
  have hqCast : (q : ℤ) = (p : ℤ) * x - 1 := by
    calc
      (q : ℤ) = (p : ℤ) * x + (-1) := Int.toNat_of_nonneg (by omega)
      _ = (p : ℤ) * x - 1 := by ring
  have hderiv : p + q + 1 = p * (x + 1) := by
    have h : (p : ℤ) + (q : ℤ) + 1 = (p : ℤ) * ((x : ℤ) + 1) := by
      rw [hqCast]
      ring
    exact_mod_cast h
  have hxq : x ≤ q := by
    have h : (x : ℤ) ≤ (q : ℤ) := by omega
    exact_mod_cast h
  have hpn : p ∣ p * q := ⟨q, rfl⟩
  refine ⟨p * q, ⟨?_, hpn⟩, ?_⟩
  · refine ⟨hp.mul_isAlmostPrime_two hq, p * (x + 1), hp.mul_isAlmostPrime_two ht, ?_, ?_⟩
    · rw [derivative_prime_mul hp hq, hderiv]
    · exact gcd_gt_one_of_common_prime hp ⟨x + 1, rfl⟩ hpn (Nat.mul_pos hp.pos hq.pos)
  · have hqn : q ≤ p * q := by simpa using Nat.mul_le_mul_right q hp.one_lt.le
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a190272.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hd
    have hmultiples (p : ℕ) (hp : p.Prime) := infinitely_many_multiples hd hp
    exact ⟨(hmultiples 2 Nat.prime_two).mono (fun _ hn => hn.1), hmultiples⟩
  · intro p q r hw hoverlap
    obtain ⟨hp, _, hq, hr, _, heq⟩ := hw
    have hpn : p ∣ q * r := by
      rcases hoverlap with hpq | hpr
      · rw [hpq]
        exact ⟨r, rfl⟩
      · rw [hpr]
        exact ⟨q, Nat.mul_comm q r⟩
    refine ⟨hq.mul_isAlmostPrime_two hr, p * q, hp.mul_isAlmostPrime_two hq, ?_, ?_⟩
    · rw [derivative_prime_mul hq hr, heq]
    · exact gcd_gt_one_of_common_prime hp ⟨q, rfl⟩ hpn (Nat.mul_pos hq.pos hr.pos)
  · rintro n ⟨_, a, _, heq, hgcd⟩
    exact ⟨a, heq, hgcd⟩
  · rintro n ⟨hn, a, ha, heq, _⟩
    exact ⟨hn, a, ha, heq⟩
  · intro n hn
    obtain ⟨hn, heq⟩ := hn
    exact ⟨n - 2, by omega⟩
