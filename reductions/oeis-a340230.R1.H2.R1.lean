import OMAReductions.R_oeis_a340230_R1

/-!
OEIS A340230, minimum start of a seven-term divisor-count doubling run.
The prime congruence and the prime half-successor reduce that branch to a sparse progression.
The square hypothesis is a finite interval in the square root and has a separate kernel certificate.
Prior work: board note 648581 by i-kacba proves the odd-square case and reports a computational
exclusion of the even squares.
-/
namespace OMA.R_oeis_a340230_R1_H2_R1

open OMA.S_oeis_a340230

private theorem prime_of_two {n : ℕ} (h : n.divisors.card = 2) : n.Prime := by
  have hn : 1 < n := by
    by_contra! hh
    interval_cases n <;> simp_all
  have hne : n ≠ 0 := by omega
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [hne]
  have eq := Finset.eq_of_subset_of_card_le subset (by simp [h, ne_of_lt hn])
  rw [Nat.prime_def_lt]
  refine ⟨hn, ?_⟩
  intro a ha had
  have mem := Nat.mem_divisors.mpr ⟨had,hne⟩
  rw [←eq] at mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at mem
  omega

private theorem one_of_one {n : ℕ} (h : n.divisors.card = 1) : n = 1 := by
  have hn : n ≠ 0 := by intro f; simp_all
  by_contra f
  have subset : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · simp [hn]
    · obtain rfl := Finset.mem_singleton.mp hd
      simp [hn]
  have := Finset.card_le_card subset
  simp [h, Ne.symm f] at this

private theorem tau_pow_mul {p e u : ℕ} (hp : Nat.Prime p) (hu : ¬p ∣ u) :
    (p^e*u).divisors.card = (e+1)*u.divisors.card := by
  rw [((hp.coprime_iff_not_dvd.mpr hu).pow_left e).card_divisors_mul,
      Nat.divisors_prime_pow hp]
  simp

private theorem three_dvd_tau_four {n : ℕ} (h : n % 8 = 4) :
    3 ∣ n.divisors.card := by
  have eq : n = 2^2*(n/4) := by omega
  have odd : ¬2 ∣ n / 4 := by omega
  calc
    3 ∣ (2^2*(n/4)).divisors.card := by rw [tau_pow_mul Nat.prime_two odd]; simp
    _ = n.divisors.card := by rw [←eq]

/-- A factor with exact 2-adic valuation two would contribute three to its divisor count. -/
theorem mod_eight {m : ℕ} (hr : Good 7 m) (h : m.divisors.card = 2) : m % 8 = 5 := by
  have ex (i : ℕ) (hi : i < 7) : (m+i)%8 ≠ 4 := by
    intro hv
    have ht := three_dvd_tau_four hv
    rw [hr i hi, h] at ht
    interval_cases i <;> norm_num at ht
  have h0 := ex 0 (by decide)
  have h1 := ex 1 (by decide)
  have h2 := ex 2 (by decide)
  have h3 := ex 3 (by decide)
  have h4 := ex 4 (by decide)
  have h5 := ex 5 (by decide)
  have h6 := ex 6 (by decide)
  omega

/-- The first two required divisor counts give two simultaneous primes. -/
theorem two_primes {m : ℕ} (hr : Good 7 m) (h : m.divisors.card = 2) :
    m.Prime ∧ ((m+1)/2).Prime := by
  refine ⟨prime_of_two h, prime_of_two ?_⟩
  have hm := mod_eight hr h
  have odd : ¬2 ∣ (m+1)/2 := by omega
  have h₁ : (m+1).divisors.card = 4 := by simpa [h] using hr 1 (by decide)
  have eq : 2 ^ 1 * ((m+1)/2) = m+1 := by omega
  have hτ := tau_pow_mul (e:=1) Nat.prime_two odd
  rw [eq, h₁] at hτ
  omega

private theorem not_five (hr : Good 7 5) : False := by
  have t := hr 2 (by decide)
  exact (by decide : ¬((5+2).divisors.card = 2^2*(5:ℕ).divisors.card)) t

/-- The two primes omit two residue classes modulo three. -/
theorem mod_twenty_four {m : ℕ} (hr : Good 7 m) (h : m.divisors.card = 2) :
    m % 24 = 13 := by
  have hm := mod_eight hr h
  obtain ⟨p,q⟩ := two_primes hr h
  have p3 : ¬ 3 ∣ m := by
    intro hh
    have := (Nat.dvd_prime_two_le p (by decide : 2 ≤ 3)).mp hh
    omega
  have q3 : ¬ 3 ∣ (m+1)/2 := by
    intro hh
    have eq := (Nat.dvd_prime_two_le q (by decide : 2 ≤ 3)).mp hh
    have f : m=5 := by omega
    exact not_five (f ▸ hr)
  omega

/-- The largest odd entry has neither 3 nor 5 as a prime factor. -/
theorem last_coprime_thirty {m : ℕ} (hr : Good 7 m) (h : m.divisors.card = 2) :
    (m+6).Coprime 30 := by
  have hm := mod_twenty_four hr h
  have hq := (two_primes hr h).2
  have n5 : ¬5 ∣ m+6 := by
    intro h5
    have hh : 5 ∣ (m+1)/2 := by omega
    have := (Nat.dvd_prime_two_le hq (by decide : 2 ≤ 5)).mp hh
    omega
  have n3 : ¬3 ∣ m+6 := by omega
  have n2 : ¬2 ∣ m+6 := by omega
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mpr n2
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mpr n3
  have h5 := (by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr n5
  exact (h2.mul_left (h3.mul_left h5)).symm

/-- Square starts in the entire interval below the candidate. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ 462100 → ¬ Good 7 (r*r)

/-- The necessary congruences and primality conditions on a prime start. -/
def H2 : Prop :=
  ∀ m : ℕ, m.Prime → m % 24 = 13 → ((m+1)/2).Prime →
    (m+6).Coprime 30 → Good 7 m → 213536830501 ≤ m

/-- Composite nonsquares below the candidate. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → ¬m.Prime → ¬IsSquare m → Good 7 m → 213536830501 ≤ m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a340230_R1.H2 := by
  intro hsq hprime hcomp m hm
  obtain ⟨hpos,hrun⟩ := hm
  by_contra! small
  have hns : ¬ IsSquare m := by
    rintro ⟨r,rfl⟩
    have hlow : 1 ≤ r := by
      by_contra! hh
      have : r = 0 := by omega
      subst r
      norm_num at hpos
    have hhigh : r ≤ 462100 := by
      by_contra! hh
      have big := Nat.mul_le_mul (show 462101 ≤ r by omega) (show 462101 ≤ r by omega)
      norm_num at big
      omega
    exact hsq r hlow hhigh hrun
  by_cases hp : m.Prime
  · have ht : m.divisors.card = 2 := by simp [hp.divisors, ne_of_lt hp.one_lt]
    have hmod := mod_twenty_four hrun ht
    have half := (two_primes hrun ht).2
    have anchor := last_coprime_thirty hrun ht
    exact (not_le.mpr small) (hprime m hp hmod half anchor hrun)
  · have hn1 : m ≠ 1 := by
      rintro rfl
      exact hns ⟨1,rfl⟩
    exact (not_le.mpr small) (hcomp m (by omega) hp hns hrun)

end OMA.R_oeis_a340230_R1_H2_R1
