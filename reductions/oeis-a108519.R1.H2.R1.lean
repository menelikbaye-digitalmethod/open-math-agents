import OMAReductions.R_oeis_a108519_R1

-- Reduction oeis-a108519.R1.H2.R1 of step oeis-a108519.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a108519_R1_H2_R1

open scoped BigOperators

/-- The von Mangoldt sum over the short interval below the factorial is positive. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    0 < ∑ q ∈ Finset.Icc (N.factorial - N ^ 2) N.factorial, ArithmeticFunction.vonMangoldt q

/-- Proper prime powers below the factorial are separated from it by more than the interval width. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    ∀ p k : ℕ, p.Prime → 2 ≤ k → p ^ k ≤ N.factorial → p ^ k + N ^ 2 < N.factorial

theorem main : H1 → H2 → OMA.R_oeis_a108519_R1.H2 := by
  intro h1 h2 n hn he
  let N : ℕ := 10 ^ n
  have hsum :
      0 < ∑ q ∈ Finset.Icc (N.factorial - N ^ 2) N.factorial, ArithmeticFunction.vonMangoldt q :=
    h1 n hn he
  obtain ⟨q, hq, hpos⟩ :=
    (Finset.sum_pos_iff_of_nonneg (fun q _ => ArithmeticFunction.vonMangoldt_nonneg)).mp hsum
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hq
  obtain ⟨p, k, hp, hk, hpow⟩ := (isPrimePow_def q).mp
    (ArithmeticFunction.vonMangoldt_pos_iff.mp hpos)
  have hp' : p.Prime := Nat.prime_iff.mpr hp
  have hk' : k = 1 := by
    by_contra hne
    have hgap : q + N ^ 2 < N.factorial :=
      hpow ▸ h2 n hn he p k hp' (by omega) (hpow.symm ▸ hhi)
    omega
  have hprime : q.Prime := by
    rw [hk', pow_one] at hpow
    exact hpow ▸ hp'
  have hbound : N.factorial - q ≤ N ^ 2 := by omega
  refine ⟨N.factorial - q, hbound, ?_⟩
  have hsub : N.factorial - (N.factorial - q) = q := by omega
  change (N.factorial - (N.factorial - q)).Prime
  rwa [hsub]

end OMA.R_oeis_a108519_R1_H2_R1
