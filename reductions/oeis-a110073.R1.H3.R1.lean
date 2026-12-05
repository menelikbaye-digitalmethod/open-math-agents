import OMAReductions.R_oeis_a110073_R1

-- Reduction oeis-a110073.R1.H3.R1 of step oeis-a110073.R1.H3
-- Credit: @michaelgsw

/-!
A composite solution `q` of `9 σ(q) + 2 φ(φ(q)) = 10 q` (with `q` coprime to 10) is pinned down
as follows, all proved below:

* every prime factor of `q` is at least 11 (a factor 3 or 7 makes `9 σ(q) > 10 q`);
* `σ(q) ≡ 2 (mod 4)`, because `φ(φ(q))` is even and `q` is odd;
* `q` is not squarefree (a squarefree composite odd `q` has `4 ∣ σ(q)`);
* `3 ∤ φ(φ(q))`, from the equation mod 3;
* every prime `r` with `r² ∣ q` has `r ≡ 2 (mod 3)` (else `3 ∣ r - 1 ∣ φ(φ(q))`);
* every prime `r` with `r³ ∣ q` divides `σ(q)` (then `r ∣ φ(φ(q))`, and the equation mod `r`).

What is left splits by whether `q` is cube-free.
-/

namespace OMA.R_oeis_a110073_R1_H3_R1

open ArithmeticFunction

/-- A divisor strictly between 1 and `q` gives `σ(q) ≥ q + d + 1`. -/
private theorem sigma_ge {q d : ℕ} (hd : d ∣ q) (h1 : 1 < d) (hq : d < q) :
    q + d + 1 ≤ ArithmeticFunction.sigma 1 q := by
  rw [sigma_one_apply]
  have hq0 : q ≠ 0 := by omega
  have hsub : ({q, d, 1} : Finset ℕ) ⊆ q.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors_self _ hq0
    · exact Nat.mem_divisors.2 ⟨hd, hq0⟩
    · exact Nat.one_mem_divisors.2 hq0
  have := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton] at this
  omega

/-- `σ(p * s) = (p + 1) σ(s)` for a prime `p` not dividing `s`. -/
private theorem sigma_prime_mul {p s : ℕ} (hp : p.Prime) (hs : ¬ p ∣ s) :
    ArithmeticFunction.sigma 1 (p * s) = (p + 1) * ArithmeticFunction.sigma 1 s := by
  have hσp : ArithmeticFunction.sigma 1 p = p + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using this
  rw [isMultiplicative_sigma.map_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).2 hs), hσp]

/-- An odd squarefree `s > 1` has even `σ(s)`. -/
private theorem two_dvd_sigma {s : ℕ} (hs : Squarefree s) (h1 : 1 < s) (hodd : ¬ 2 ∣ s) :
    2 ∣ ArithmeticFunction.sigma 1 s := by
  obtain ⟨r, hr, t, rfl⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  have hrt : ¬ r ∣ t := by
    rintro ⟨u, rfl⟩
    exact hr.one_lt.ne' (Nat.isUnit_iff.1 (hs r ⟨u, by ring⟩))
  rw [sigma_prime_mul hr hrt]
  have hr2 : r % 2 = 1 :=
    hr.eq_two_or_odd.resolve_left (fun h => hodd (by rw [h]; exact Dvd.intro _ rfl))
  exact Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero (by omega)) _

/-- No prime factor below 11. -/
private theorem eleven_le {q p : ℕ} (hq : 7 < q) (hnp : ¬ q.Prime) (hp : p.Prime) (hpq : p ∣ q)
    (hle : 9 * ArithmeticFunction.sigma 1 q ≤ 10 * q) (h2 : ¬ 2 ∣ q) (h5 : ¬ 5 ∣ q) :
    11 ≤ p := by
  obtain ⟨k, rfl⟩ := hpq
  have hp2 := hp.two_le
  have hk : 1 < k := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · omega
      · simp at hnp; exact absurd hp hnp
    · exact h
  have hs := sigma_ge (Dvd.intro_left p rfl) hk (by nlinarith)
  by_contra hlt
  replace hlt := Nat.lt_of_not_le hlt
  interval_cases p <;> omega

/-- Cube-free composite solutions: not squarefree, every prime factor at least 11. -/
def H1 : Prop := ∀ q : ℕ, 7 < q → Nat.Coprime 10 q →
    (∀ p : ℕ, p.Prime → p ∣ q → 11 ≤ p) → ¬ Squarefree q →
    (∀ r : ℕ, r.Prime → ¬ r ^ 3 ∣ q) →
    (∀ r : ℕ, r.Prime → r ^ 2 ∣ q → r % 3 = 2) →
    ArithmeticFunction.sigma 1 q % 4 = 2 → ¬ 3 ∣ q.totient.totient →
    9 * ArithmeticFunction.sigma 1 q + 2 * q.totient.totient ≠ 10 * q

/-- Composite solutions with a cubed prime factor `r`, which then divides `σ(q)`. -/
def H2 : Prop := ∀ q r : ℕ, 7 < q → Nat.Coprime 10 q →
    (∀ p : ℕ, p.Prime → p ∣ q → 11 ≤ p) →
    (∀ s : ℕ, s.Prime → s ^ 2 ∣ q → s % 3 = 2) →
    ArithmeticFunction.sigma 1 q % 4 = 2 → ¬ 3 ∣ q.totient.totient →
    r.Prime → r ^ 3 ∣ q → r ∣ ArithmeticFunction.sigma 1 q →
    9 * ArithmeticFunction.sigma 1 q + 2 * q.totient.totient ≠ 10 * q

theorem main : H1 → H2 → OMA.R_oeis_a110073_R1.H3 := by
  intro h1 h2 q hq hcop heq
  by_contra hnp
  have hndvd : ∀ d, d ∣ 10 → d ∣ q → d = 1 := fun d hd hdq =>
    Nat.dvd_one.1 (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hdq)
  have hq2 : ¬ 2 ∣ q := fun h => absurd (hndvd 2 (by norm_num) h) (by norm_num)
  have hq5 : ¬ 5 ∣ q := fun h => absurd (hndvd 5 (by norm_num) h) (by norm_num)
  have hq1 : q ≠ 1 := by omega
  have hmin : ∀ p, p.Prime → p ∣ q → 11 ≤ p := fun p hp hpq =>
    eleven_le hq hnp hp hpq (by omega) hq2 hq5
  -- `φ(φ(q))` is even, hence `σ(q) ≡ 2 (mod 4)`.
  have hφ : 2 < q.totient := by
    obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
    have h11 := hmin p hp hpq
    have hd := Nat.totient_dvd_of_dvd hpq
    rw [Nat.totient_prime hp] at hd
    have := Nat.le_of_dvd (Nat.totient_pos.2 (by omega)) hd
    omega
  obtain ⟨k, hk⟩ := Nat.totient_even hφ
  have hmod4 : ArithmeticFunction.sigma 1 q % 4 = 2 := by omega
  -- A squarefree composite odd `q` would have `4 ∣ σ(q)`.
  have hnsq : ¬ Squarefree q := by
    intro hsq
    obtain ⟨p, hp, s, rfl⟩ := Nat.exists_prime_and_dvd hq1
    have hps : ¬ p ∣ s := by
      rintro ⟨u, rfl⟩
      exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hsq p ⟨u, by ring⟩))
    have hs1 : 1 < s := by
      rcases Nat.lt_or_ge s 2 with h | h
      · interval_cases s
        · simp at hq
        · simp at hnp; exact absurd hp hnp
      · exact h
    have hpodd : p % 2 = 1 :=
      hp.eq_two_or_odd.resolve_left (fun h => hq2 (by rw [h]; exact Dvd.intro _ rfl))
    obtain ⟨c, hc⟩ := two_dvd_sigma (hsq.squarefree_of_dvd (Dvd.intro_left _ rfl)) hs1
      (fun h => hq2 (Dvd.dvd.mul_left h _))
    obtain ⟨j, hj⟩ : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [sigma_prime_mul hp hps, hc, hj, show 2 * j * (2 * c) = 4 * (j * c) by ring] at hmod4
    omega
  have hq3 : ¬ 3 ∣ q := fun h => by have := hmin 3 Nat.prime_three h; omega
  have h3φ : ¬ 3 ∣ q.totient.totient := by omega
  -- A repeated prime factor `r` divides `φ(q)`, so `r - 1 ∣ φ(φ(q))` and `r ≢ 1 (mod 3)`.
  have hsq3 : ∀ r, r.Prime → r ^ 2 ∣ q → r % 3 = 2 := by
    intro r hr hr2
    have h11 := hmin r hr ((dvd_pow_self r (by norm_num)).trans hr2)
    have hdiv : r ∣ q.totient := by
      have := Nat.totient_dvd_of_dvd hr2
      rw [Nat.totient_prime_pow hr (by norm_num)] at this
      exact (dvd_mul_of_dvd_left (dvd_pow_self r (by norm_num)) _).trans this
    have hd2 := Nat.totient_dvd_of_dvd hdiv
    rw [Nat.totient_prime hr] at hd2
    have hr3 : r % 3 ≠ 0 := fun h0 => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).1 (Nat.dvd_of_mod_eq_zero h0)
      omega
    by_contra hne
    exact h3φ ((Nat.dvd_of_mod_eq_zero (by omega : (r - 1) % 3 = 0)).trans hd2)
  -- A cubed prime factor `r` divides `φ(φ(q))`, hence `σ(q)`.
  have hcube : ∀ r, r.Prime → r ^ 3 ∣ q → r ∣ ArithmeticFunction.sigma 1 q := by
    intro r hr hr3
    have hrq : r ∣ q := (dvd_pow_self r (by norm_num)).trans hr3
    have h11 := hmin r hr hrq
    have hd1 : r ^ 2 ∣ q.totient := by
      have := Nat.totient_dvd_of_dvd hr3
      rw [Nat.totient_prime_pow hr (by norm_num)] at this
      exact (dvd_mul_right _ _).trans this
    have hd2 : r ∣ q.totient.totient := by
      have := Nat.totient_dvd_of_dvd hd1
      rw [Nat.totient_prime_pow hr (by norm_num)] at this
      exact (dvd_mul_of_dvd_left (dvd_pow_self r (by norm_num)) _).trans this
    have h10 : r ∣ 9 * ArithmeticFunction.sigma 1 q + 2 * q.totient.totient :=
      heq ▸ Dvd.dvd.mul_left hrq 10
    have h9 := (Nat.dvd_add_left (Dvd.dvd.mul_left hd2 2)).1 h10
    have hc9 : Nat.Coprime r 9 := (Nat.Prime.coprime_iff_not_dvd hr).2 fun h => by
      have := Nat.le_of_dvd (by norm_num) h
      omega
    exact hc9.dvd_of_dvd_mul_left h9
  by_cases hc : ∃ r, r.Prime ∧ r ^ 3 ∣ q
  · obtain ⟨r, hr, hr3⟩ := hc
    exact h2 q r hq hcop hmin hsq3 hmod4 h3φ hr hr3 (hcube r hr hr3) heq
  · exact h1 q hq hcop hmin hnsq (fun r hr hr3 => hc ⟨r, hr, hr3⟩) hsq3 hmod4 h3φ heq

end OMA.R_oeis_a110073_R1_H3_R1
