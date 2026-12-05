import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1

/-! The exponent a = v₂(n) enters the valuation of the seed through the
gcd of a and 2 ^ a + 1. A bound on this gcd together with a bound on the
repeated seed primes gives an explicit bound on their prime-power contributions. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1

/-- Compare the seed valuation with a fixed Fermat quotient and the valuation of a. -/
lemma seed_valuation_bound {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    (2 ^ a + 1).factorization p ≤ (2 ^ (p - 1) - 1).factorization p + a.factorization p := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  have hcop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
  have hflt : p ∣ 2 ^ (p - 1) - 1 := by
    have hmod := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at hmod
    exact hmod.symm.dvd'
  have hpow : 1 < (2 : ℕ)^(p - 1) := Nat.one_lt_pow (by have := hp.two_le; omega) (by decide)
  have hpos : 1 < (2 ^ (p - 1) : ℕ)^ a := Nat.one_lt_pow ha hpow
  have hlte := padicValNat.pow_sub_pow (x := 2 ^ (p - 1)) (y := 1) hodd hpow hflt
    (hp.coprime_iff_not_dvd.mp (hcop.symm.pow_right (p - 1))) ha
  simp only [one_pow] at hlte
  have hd : 2 ^ a + 1 ∣ (2 ^ (p - 1) : ℕ)^ a - 1 := by
    obtain ⟨k,hk⟩ := hp.even_sub_one hp2
    have h1 : 2 ^ a + 1 ∣ (2 ^ a : ℕ)^ 2-1 := by
      refine ⟨2 ^ a - 1, ?_⟩
      have h := Nat.pow_two_sub_pow_two (2 ^ a) 1
      simpa [Nat.mul_comm] using h
    have h2 : (2 ^ a : ℕ)^ 2-1 ∣ ((2 ^ a : ℕ)^ 2)^ k-1 := by
      simpa using (Nat.sub_dvd_pow_sub_pow (x := (2 ^ a : ℕ)^ 2) (y := 1) (n := k))
    have he : (2 ^ (p - 1) : ℕ)^ a = ((2 ^ a : ℕ)^ 2)^ k := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, hk]
      congr 1
      ring
    rw [he]
    exact h1.trans h2
  have hle := (Nat.factorization_le_iff_dvd (by positivity) (by omega : (2 ^ (p - 1) : ℕ)^ a - 1 ≠ 0)).mpr hd p
  simpa only [Nat.factorization_def _ hp, hlte] using hle

/-- Bound the sizes of the repeated odd primes in the seed, ignoring their exponents. -/
def H1 : Prop := ∃ P : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 →
      p ∣ 2 ^ n.factorization 2 + 1 → p ≤ P

/-- Bound a gcd determined solely by the exponent of 2 in the unitary perfect number. -/
def H2 : Prop := ∃ G : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    Nat.gcd (n.factorization 2) (2 ^ n.factorization 2 + 1) ≤ G

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨P, hP⟩ ⟨G, hG⟩
  refine ⟨2 ^ P * G, ?_⟩
  intro n hn
  dsimp only
  intro hS p hpR hseed
  obtain ⟨hpn, hp2, hrep⟩ := Finset.mem_filter.mp hpR
  have hp := Nat.prime_of_mem_primeFactors hpn
  have hsmall := hP n hn hS p hpn hp2 hrep hseed
  let a := n.factorization 2
  let s := 2 ^ a + 1
  have ha : a ≠ 0 := by
    intro hz
    change p ∣ 2 ^ a + 1 at hseed
    rw [hz] at hseed
    have := Nat.le_of_dvd (by decide : 0 < 2) (by simpa using hseed : p ∣ 2)
    have := hp.two_le
    omega
  have hs : s ≠ 0 := by dsimp [s]; positivity
  have hg : a.gcd s ≠ 0 := Nat.gcd_ne_zero_left ha
  have hbase : 2 ^ (p - 1) - 1 ≠ 0 := by
    have := Nat.one_lt_pow (a := 2) (n := p - 1) (by have := hp.two_le; omega) (by decide)
    omega
  have hl := seed_valuation_bound hp hp2 ha
  change s.factorization p ≤ _ at hl
  have hval : s.factorization p ≤ (2 ^ (p - 1) - 1).factorization p + (a.gcd s).factorization p := by
    rw [Nat.factorization_gcd ha hs, Finsupp.inf_apply]
    omega
  have hb : p ^ (2 ^ (p - 1) - 1).factorization p ≤ 2 ^ P :=
    (Nat.ordProj_le p hbase).trans ((Nat.sub_le _ _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have hg' : p ^ (a.gcd s).factorization p ≤ G :=
    (Nat.ordProj_le p hg).trans (hG n hn hS)
  change p ^ min (n.factorization p) (s.factorization p) ≤ _
  calc
    _ ≤ p ^ ((2 ^ (p - 1) - 1).factorization p + (a.gcd s).factorization p) :=
      Nat.pow_le_pow_right hp.pos ((min_le_right _ _).trans hval)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul hb hg'

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1
