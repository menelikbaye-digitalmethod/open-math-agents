import OMAReductions.R_mse_3257373_R1_H2_R1

-- Credit: @witeg4
namespace OMA.R_mse_3257373_R1_H2_R1_H1_R1

/-- Exclude primes in the first of the two allowed residue classes. -/
def H1 : Prop := ∀ n : ℕ, 35 ≤ n → n % 4 = 3 →
    let v : ℚ := -(bernoulli (n+1))/((n : ℚ)+1)
    let N := v.num.toNat/v.den
    N%8=1 → ¬N.Prime

/-- Exclude primes in the other allowed residue class. -/
def H2 : Prop := ∀ n : ℕ, 35 ≤ n → n % 4 = 3 →
    let v : ℚ := -(bernoulli (n+1))/((n : ℚ)+1)
    let N := v.num.toNat/v.den
    N%8=7 → ¬N.Prime

private theorem residue_criterion {N : ℕ} (hp : N.Prime) (large : 2<N) :
    (2 : ZMod N)^((N-1)/2)=1 ↔ N%8=1 ∨ N%8=7 := by
  letI : Fact N.Prime := ⟨hp⟩
  letI : Fact (2<N) := ⟨large⟩
  have odd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h := legendreSym.eq_pow N (2 : ℤ)
  rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight,
      show N/2=(N-1)/2 by omega] at h
  by_cases r : N%8=1 ∨ N%8=7
  · have eq : (2 : ZMod N)^((N-1)/2)=1 := by simpa [r,odd] using h.symm
    simp [r,eq]
  · have eq : (2 : ZMod N)^((N-1)/2) = -1 := by simpa [r,odd] using h.symm
    simp [eq,r,ZMod.neg_one_ne_one]

theorem main : H1 → H2 → OMA.R_mse_3257373_R1_H2_R1.H1 := by
  intro one seven index hi h4
  let v : ℚ := -(bernoulli (index+1))/((index : ℚ)+1)
  let N := v.num.toNat/v.den
  change (∀ k : ℕ, 2≤k → k≤5000000 → v.den≤v.num.toNat%(v.den*k)) →
      (2 : ZMod N)^((N-1)/2)=1 →
      ∃ k : ℕ, 5000000<k ∧ k<N ∧ v.num.toNat%(v.den*k)<v.den
  intro sieve power
  have grow := OMA.R_mse_3257373_R1_H2_R1.floor_growth hi h4
  rw [OMA.R_mse_3257373_R1_H2_R1.exact_floor index (by omega)] at grow
  change ((63000001*4^(index-35) : ℕ) : ℤ) ≤ v.num/(v.den : ℤ) at grow
  have pos : 0 < (4 : ℕ)^(index-35) := by positivity
  have bnd : (2 : ℤ) < v.num/(v.den : ℤ) := by
    push_cast at grow
    exact lt_of_lt_of_le (by exact_mod_cast (show 2<63000001*4^(index-35) by omega)) grow
  have nn : 0 ≤ v.num := by
    by_contra! h
    have := Int.ediv_neg_of_neg_of_pos h (show (0 : ℤ)<v.den by exact_mod_cast v.den_pos)
    omega
  have big : 2<N := by
    apply Int.ofNat_lt.mp
    change (2:ℤ) < ((v.num.toNat/v.den : ℕ) : ℤ)
    rwa [Int.natCast_ediv, Int.toNat_of_nonneg nn]
  have hc : ¬ N.Prime := by
    intro hp
    rcases (residue_criterion hp big).mp power with h|h
    · exact one index hi h4 h hp
    · exact seven index hi h4 h hp
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega : 2≤N)).mp hc
  have htwo := (Nat.minFac_prime (by omega : N≠1)).two_le
  have hit := (OMA.R_mse_3257373_R1_H2_R1.divisor_test v.den_pos).mp
    (show N.minFac ∣ v.num.toNat / v.den from Nat.minFac_dvd N)
  exact ⟨N.minFac,by by_contra! h; exact (sieve _ htwo h).not_gt hit,hlt,hit⟩

end OMA.R_mse_3257373_R1_H2_R1_H1_R1
