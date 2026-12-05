import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2

-- Removing a simple prime leaves a deficient cofactor whose deficit
-- recovers the removed prime and whose two-adic valuation is preserved.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → 5 ≤ q →
    q ∣ n → n.factorization q = 1 →
    let m := n / q
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    m.Coprime q ∧ padicValNat 2 m = padicValNat 2 n ∧
      0 < 2 * m - s ∧ s = q * (2 * m - s)

-- A deficient cofactor can acquire a simple prime to become unitary
-- perfect only if its deficit divides its unitary divisor sum. Bound
-- the relative deficit when this quotient is an admissible prime.
def H2 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ,
    let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
    let d := 2 * m - s
    let r := s / d
    A < padicValNat 2 m → 0 < d → d ∣ s → r.Prime → 5 ≤ r →
    m.Coprime r → m ≤ padicValNat 2 m * d

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3.H1 := by
  rintro hremove ⟨A, hgap⟩
  refine ⟨A, ?_⟩
  intro n hn ha _ _ q hq hfive hdvd hsimple _
  let m := n / q
  let s := ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)
  let d := 2 * m - s
  obtain ⟨hc, hv, hd, hs⟩ := hremove n q hn hq hfive hdvd hsimple
  change 0 < d at hd
  change s = q * d at hs
  have hr : s / d = q := by rw [hs, Nat.mul_div_cancel _ hd]
  have hg := hgap m
  change _ → 0 < d → d ∣ s → (s / d).Prime → 5 ≤ s / d →
    m.Coprime (s / d) → m ≤ padicValNat 2 m * d at hg
  rw [hr, hv] at hg
  have hb := hg ha hd ⟨q, by simpa [Nat.mul_comm] using hs⟩ hq hfive hc
  have hsum : d + s = 2 * m := by dsimp [d] at hd ⊢; omega
  by_contra! h
  have hgt := Nat.mul_lt_mul_of_pos_right h hd
  nlinarith

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2
