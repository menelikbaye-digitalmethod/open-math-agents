import OMAStatements.S_mse_3587363

/-! The plus-sign cases of the factorial separation reduction, arXiv:2610.25661v1. -/

-- Credit: @perturbedmuffin

namespace OMA.R_mse_3587363_R2

/-- The square classification from Krasniqi, Theorems 2.6 and 2.8. -/
def H1 : Prop :=
  ∀ n k m : ℕ, 8 ≤ n → 3 < k → k < n → n.factorial + k = m ^ 2 →
    ∃ c d : ℕ, 2 ≤ c ∧ k = c ^ 2 ∧ Odd d ∧ Nat.Coprime d n.factorial ∧
      (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ d) ∧ n.factorial = c ^ 2 * (d ^ 2 - 1)

/-- The odd-prime classification, including the exclusions from Theorems 2.8, 3.4 and 4.3
and the initial fifth-power interval of Corollary 6.7. -/
def H2 : Prop :=
  ∀ n k m e : ℕ, 8 ≤ n → e.Prime → e ≠ 2 → 3 < k → k < n → n.factorial + k = m ^ e →
    5 ≤ e ∧ k.Prime ∧ n < 2 * k ∧ (e = 5 → 1100 < n) ∧
      ∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m

/-- The remaining scaled square case. -/
def H3 : Prop :=
  ∀ n c d : ℕ, 8 ≤ n → 2 ≤ c → c ^ 2 < n → Odd d → Nat.Coprime d n.factorial →
    (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ d) → n.factorial ≠ c ^ 2 * (d ^ 2 - 1)

/-- The remaining prime displacements at odd prime exponents. -/
def H4 : Prop :=
  ∀ n p m e : ℕ, 8 ≤ n → 5 ≤ e → e.Prime → p.Prime → 3 < p → p < n → n < 2 * p →
    (e = 5 → 1100 < n) → (∃ q : ℕ, q.Prime ∧ n + 2 < q ∧ q ∣ m) → n.factorial + p ≠ m ^ e

private theorem simpleFactor {v p a b : ℕ} (hp : p.Prime) (hd : p ∣ v) (hnd : ¬p ^ 2 ∣ v)
    (hb : 2 ≤ b) : v ≠ a ^ b := by
  intro h
  have ha : p ∣ a := hp.dvd_of_dvd_pow (h ▸ hd)
  apply hnd
  rw [h]
  exact (pow_dvd_pow p hb).trans (pow_dvd_pow_of_dvd ha b)

private theorem smallCases {n k a b : ℕ} (hn : n < 8) (hk : 3 < k) (hkn : k < n)
    (hb : 2 ≤ b) : n.factorial + k ≠ a ^ b := by
  have hcases : (n = 5 ∧ k = 4) ∨ (n = 6 ∧ k = 4) ∨ (n = 6 ∧ k = 5) ∨
      (n = 7 ∧ k = 4) ∨ (n = 7 ∧ k = 5) ∨ (n = 7 ∧ k = 6) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact simpleFactor (v := 124) (p := 31) (by decide) (by decide) (by decide) hb
  · exact simpleFactor (v := 724) (p := 181) (by norm_num) (by decide) (by decide) hb
  · exact simpleFactor (v := 725) (p := 29) (by decide) (by decide) (by decide) hb
  · exact simpleFactor (v := 5044) (p := 13) (by decide) (by decide) (by decide) hb
  · exact simpleFactor (v := 5045) (p := 5) (by decide) (by decide) (by decide) hb
  · exact simpleFactor (v := 5046) (p := 2) (by decide) (by decide) (by decide) hb

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_3587363.main := by
  intro hSquare hOdd hScaled hPrime n k a b hk hb heq
  by_contra! hkn
  by_cases hn : 8 ≤ n
  swap
  · exact smallCases (lt_of_not_ge hn) hk hkn hb heq
  obtain ⟨e, he, t, hbt⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hePower : n.factorial + k = (a ^ t) ^ e := by
    rw [heq, hbt, mul_comm e t, pow_mul]
  by_cases he2 : e = 2
  · subst e
    obtain ⟨c, d, hc, hkc, hd, hco, hfactor, hfac⟩ := hSquare n k (a ^ t) hn hk hkn hePower
    exact hScaled n c d hn hc (hkc ▸ hkn) hd hco hfactor hfac
  · obtain ⟨he5, hp, hnp, hFive, hFactor⟩ := hOdd n k (a ^ t) e hn he he2 hk hkn hePower
    exact hPrime n k (a ^ t) e hn he5 he hp hk hkn hnp hFive hFactor hePower

end OMA.R_mse_3587363_R2
