import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R2.H3.R1
-- Splits the gcd(c, Q) bound by the parity of a = v₂(n):
-- (1) H1 (Odd a): proves 5 ≤ a, 3 * Q = 2^a + 1, and quadratic reciprocity for -2 forces every
--     prime p ∣ gcd(c, Q) to satisfy p % 8 = 1 ∨ p % 8 = 3.
-- (2) H2 (Even a): proves ¬ 3 ∣ Q (hence ¬ 3 ∣ gcd(c, Q)), 5 ≤ 2^(2^v₂(a)) + 1, and quadratic
--     reciprocity for -1 forces every prime p ∣ gcd(c, Q) to satisfy p % 4 = 1.

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2_H3_R1

open scoped Classical

private lemma mod_four_eq_one_of_dvd_two_pow_even_add_one {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hdvd : p ∣ 2 ^ (2 * k) + 1) :
    p % 4 = 1 := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have h2dvd : 2 ∣ 2 ^ (2 * k) := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hdvd
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨(2 ^ k : ZMod p), ?_⟩
    have hz : ((2 ^ (2 * k) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    have hpow : (2 : ZMod p) ^ (2 * k) = ((2 : ZMod p) ^ k) * ((2 : ZMod p) ^ k) := by
      rw [← pow_add, ← two_mul]
    rw [hpow] at hz
    exact (eq_neg_of_add_eq_zero_left hz).symm
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  omega

private lemma mod_eight_of_dvd_two_pow_odd_add_one {p k : ℕ}
    (hp : p.Prime) (hdvd : p ∣ 2 ^ (2 * k + 1) + 1) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have : (2 ^ (2 * k + 1) + 1) % 2 = 1 := by
      rw [pow_succ]
      omega
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 ^ (k + 1) : ZMod p), ?_⟩
    have hz : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    have h1 : (2 : ZMod p) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left hz
    have h2 : (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) =
        2 * (2 : ZMod p) ^ (2 * k + 1) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    rw [h2, h1]
    ring
  have hleg_ne : legendreSym p (-2 : ℤ) ≠ -1 := by
    intro hneg
    have h1 : legendreSym p (-2 : ℤ) = 1 ∨ ((-2 : ℤ) : ZMod p) = 0 := by
      obtain ⟨x, hx⟩ := hsq
      by_cases hx0 : x = 0
      · right; rw [hx0, mul_zero] at hx; exact_mod_cast hx
      · left
        have hnz : ((-2 : ℤ) : ZMod p) ≠ 0 := by
          intro h0
          have : x * x = 0 := by
            rw [← hx]
            exact_mod_cast h0
          exact hx0 (mul_self_eq_zero.mp this)
        exact (legendreSym.eq_one_iff p hnz).mpr (by exact_mod_cast (⟨x, hx⟩ : IsSquare (-2 : ZMod p)))
    rcases h1 with h1 | h0
    · omega
    · have h2z : ((2 : ℕ) : ZMod p) = 0 := by
        have : ((-2 : ℤ) : ZMod p) = -((2 : ℕ) : ZMod p) := by push_cast; ring
        rw [this] at h0
        exact neg_eq_zero.mp h0
      have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
      have := hp.two_le
      omega
  have hmul : legendreSym p (-2 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (2 : ℤ) := by
    rw [show (-2 : ℤ) = (-1) * 2 by norm_num, legendreSym.mul]
  rw [legendreSym.at_neg_one hp2, legendreSym.at_two hp2] at hmul
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hmod : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases hmod with h | h | h | h
  · left; exact h
  · right; exact h
  · exfalso
    have h4 : ZMod.χ₄ p = 1 := by
      rw [ZMod.χ₄_nat_mod_four]
      have : p % 4 = 1 := by omega
      rw [this]; decide
    have h8 : ZMod.χ₈ p = -1 := by
      rw [ZMod.χ₈_nat_mod_eight, h]; decide
    rw [h4, h8] at hmul
    exact hleg_ne (by omega)
  · exfalso
    have h4 : ZMod.χ₄ p = -1 := by
      rw [ZMod.χ₄_nat_mod_four]
      have : p % 4 = 3 := by omega
      rw [this]; decide
    have h8 : ZMod.χ₈ p = 1 := by
      rw [ZMod.χ₈_nat_mod_eight, h]; decide
    rw [h4, h8] at hmul
    exact hleg_ne (by omega)

private lemma not_three_dvd_two_pow_even_add_one (k : ℕ) : ¬ 3 ∣ 2 ^ (2 * k) + 1 := by
  have hmod : 2 ^ (2 * k) % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      omega
  omega

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let Q := (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)
    4 ≤ S.card → R.Nonempty → 5 ≤ a → Odd a → 1 < ordCompl[2] a →
    3 ≤ ordCompl[2] a → Odd (ordCompl[2] a) →
    3 * Q = 2 ^ a + 1 → Odd Q → Odd c →
    (∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd c Q → p % 8 = 1 ∨ p % 8 = 3) →
    Nat.gcd c Q ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let a := n.factorization 2
    let Q := (2 ^ a + 1) / (2 ^ (2 ^ a.factorization 2) + 1)
    4 ≤ S.card → R.Nonempty → 4 ≤ a → Even a → 1 < ordCompl[2] a →
    3 ≤ ordCompl[2] a → Odd (ordCompl[2] a) →
    (2 ^ (2 ^ a.factorization 2) + 1) ∣ (2 ^ a + 1) → Odd Q → Odd c →
    ¬ 3 ∣ Q →
    (∀ p ∈ R, p.Prime ∧ 3 ≤ p ∧ 2 ≤ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ∣ Nat.gcd c Q → p % 4 = 1) →
    Nat.gcd c Q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2.H3 := by
  intro h1 h2
  obtain ⟨B1, hB1⟩ := h1
  obtain ⟨B2, hB2⟩ := h2
  refine ⟨max B1 B2, ?_⟩
  intro n hUP
  dsimp only
  intro hS hR ha4 hord1 hord3 hordOdd hFdvd hQodd hcodd hRprop
  set a := n.factorization 2
  set F := 2 ^ (2 ^ a.factorization 2) + 1
  set Q := (2 ^ a + 1) / F
  have hQ_dvd : Q ∣ 2 ^ a + 1 := ⟨F, by rw [mul_comm, Nat.mul_div_cancel' hFdvd]⟩
  rcases Nat.even_or_odd a with hEven | hOdd
  · obtain ⟨k, hk⟩ := hEven
    have ha2k : a = 2 * k := by omega
    have hnot3 : ¬ 3 ∣ Q := by
      intro h3Q
      exact not_three_dvd_two_pow_even_add_one k (ha2k ▸ h3Q.trans hQ_dvd)
    have hqr : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) Q → p % 4 = 1 := by
      intro p hp hpgcd
      have hpQ : p ∣ Q := hpgcd.trans (Nat.gcd_dvd_right _ _)
      exact mod_four_eq_one_of_dvd_two_pow_even_add_one hp (by omega) (ha2k ▸ hpQ.trans hQ_dvd)
    have hle := hB2 n hUP hS hR ha4 ⟨k, hk⟩ hord1 hord3 hordOdd hFdvd hQodd hcodd hnot3 hRprop hqr
    exact le_trans hle (le_max_right B1 B2)
  · obtain ⟨k, hk⟩ := hOdd
    have ha5 : 5 ≤ a := by omega
    have hv2 : a.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      omega
    have hF3 : F = 3 := by
      dsimp only [F]
      rw [hv2]
      norm_num
    have h3Q : 3 * Q = 2 ^ a + 1 := by
      rw [← hF3]
      exact Nat.mul_div_cancel' hFdvd
    have hqr : ∀ p : ℕ, p.Prime → p ∣ Nat.gcd (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p) Q → p % 8 = 1 ∨ p % 8 = 3 := by
      intro p hp hpgcd
      have hpQ : p ∣ Q := hpgcd.trans (Nat.gcd_dvd_right _ _)
      exact mod_eight_of_dvd_two_pow_odd_add_one hp (hk ▸ hpQ.trans hQ_dvd)
    have hle := hB1 n hUP hS hR ha5 ⟨k, hk⟩ hord1 hord3 hordOdd h3Q hQodd hcodd hRprop hqr
    exact le_trans hle (le_max_left B1 B2)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R2_H3_R1
