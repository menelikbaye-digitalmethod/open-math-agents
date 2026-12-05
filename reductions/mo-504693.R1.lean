import OMAStatements.S_mo_504693

-- Reduction mo-504693.R1 of Strings of noncototients
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_504693_R1

/-- Every interval of sufficiently many starting positions contains a block
avoiding powers of two and doubled prime-successor families. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ z : ℕ, ∃ x : ℕ, z ≤ x ∧ x ≤ z + B ∧
    ∀ m : ℕ, 2 * x + 2 ≤ m → m ≤ 2 * x + 2 * k → Even m →
      ∀ a : ℕ, m ≠ 2 ^ a ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → m ≠ 2 ^ a * (p + 1)

/-- Cototients coming from even inputs with composite odd part leave arbitrarily
long gaps. Only inputs at most twice the target need to be checked. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ z : ℕ, ∀ m : ℕ, 2 * z + 2 ≤ m → m ≤ 2 * z + 2 * L → Even m →
    ∀ a u : ℕ, Odd u → 1 < u → ¬ u.Prime → 2 ^ (a + 1) * u ≤ 2 * m →
      2 ^ (a + 1) * u - (2 ^ (a + 1) * u).totient ≠ m



lemma totient_two_mul_le (r : ℕ) : (2 * r).totient ≤ r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases Nat.even_or_odd r with he | ho
    · by_cases hz : r = 0
      · simp [hz]
      · rw [Nat.totient_two_mul_of_even he]
        obtain ⟨s, hs⟩ := he
        have hs' : r = 2 * s := by omega
        have h := ih s (by omega)
        rw [hs']
        omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.totient_le _

lemma cototient_preimage {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (he : Even m) (h : n - n.totient = m) : Even n ∧ n ≤ 2 * m := by
  have hlarge : 2 < n := by
    by_contra! hs
    interval_cases n <;> norm_num [Nat.totient_two] at h <;> subst_vars <;> simp_all
  have hnEven : Even n := by
    obtain ⟨a, ha⟩ := Nat.totient_even hlarge
    obtain ⟨b, hb⟩ := he
    exact ⟨a + b, by have := Nat.totient_le n; omega⟩
  refine ⟨hnEven, ?_⟩
  obtain ⟨r, hr⟩ := hnEven
  have hr' : n = 2 * r := by omega
  have hphi : n.totient ≤ r := hr' ▸ totient_two_mul_le r
  omega



lemma cototient_two_pow_mul_prime (a p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) :
    2 ^ (a + 1) * p - Nat.totient (2 ^ (a + 1) * p) = 2 ^ a * (p + 1) := by
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp₂)
  rw [Nat.totient_mul (hc.pow_left (a + 1)), Nat.totient_prime_pow_succ Nat.prime_two,
    Nat.totient_prime hp]
  simp only [Nat.reduceSub, mul_one, pow_succ, mul_assoc, ← Nat.mul_sub]
  have := hp.pos
  congr 1
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_504693.main := by
  intro hsieve hgap k
  obtain ⟨B, hB⟩ := hsieve k
  obtain ⟨z, hz⟩ := hgap (B + k)
  obtain ⟨x, hzx, hx, hscreen⟩ := hB z
  refine ⟨x, ?_⟩
  rintro m hleft hright he ⟨n, hn, hcot⟩
  have ⟨hen, hsize⟩ := cototient_preimage hn (by omega : 0 < m) he hcot
  obtain ⟨v, hv⟩ := hen
  obtain ⟨a, u, hu, hv'⟩ := Nat.exists_eq_two_pow_mul_odd (n := v) (by omega)
  have heq : n = 2 ^ (a + 1) * u := by rw [hv, hv', pow_succ]; ring
  have hscreen' := hscreen m hleft hright he a
  rw [heq] at hcot hsize
  by_cases h1 : u = 1
  · subst u
    simp only [mul_one, Nat.totient_prime_pow_succ Nat.prime_two, Nat.reduceSub] at hcot
    rw [pow_succ] at hcot
    exact hscreen'.1 (by omega)
  by_cases hp : u.Prime
  · have h₂ : u ≠ 2 := by rintro rfl; norm_num at hu
    rw [cototient_two_pow_mul_prime a u hp h₂] at hcot
    exact hscreen'.2 u hp h₂ hcot.symm
  · have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    exact hz m (by omega) (by omega) he a u hu (by omega) hp hsize hcot

end OMA.R_mo_504693_R1
