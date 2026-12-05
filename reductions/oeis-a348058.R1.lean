import OMAStatements.S_oeis_a348058

/-!
# Blueprint Reduction R1 for OEIS A348058

We decompose `OMA.S_oeis_a348058.main` into three transparent steps:
- `H1`: Character-sum collapse showing `A235137 k + ∑ p ∈ k.primeFactors, k / p ≡ 0 [MOD k]` for all `k ≥ 1`.
- `H2`: Even doubling scaling showing any even divisor solution for `n` lifts via `k ↦ 2 * k` to `2 * n`.
- `H3`: Odd Egyptian-fraction kernel asserting an even witness `k > m` with `k ∣ (∑ p ∈ k.primeFactors, k / p) + m` for every odd `m`.
-/

namespace OMA.R_oeis_a348058_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → OMA.S_oeis_a348058.A235137 k + ∑ p ∈ k.primeFactors, k / p ≡ 0 [MOD k]

def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 ∣ k →
    k ∣ (∑ p ∈ k.primeFactors, k / p) + n →
    2 * k ∣ (∑ p ∈ (2 * k).primeFactors, (2 * k) / p) + 2 * n

def H3 : Prop :=
  ∀ m : ℕ, m % 2 = 1 → ∃ k : ℕ, m < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + m

lemma aux_even_sol (h2 : H2) (h3 : H3) :
    ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, n < k ∧ 2 ∣ k ∧ k ∣ (∑ p ∈ k.primeFactors, k / p) + n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    by_cases hodd : n % 2 = 1
    · exact h3 n hodd
    · have hm_eq : n = 2 * (n / 2) := by omega
      have hm1 : 1 ≤ n / 2 := by omega
      have hmlt : n / 2 < n := by omega
      obtain ⟨k, hmk, hk2, hkdvd⟩ := ih (n / 2) hmlt hm1
      refine ⟨2 * k, by omega, ⟨k, rfl⟩, ?_⟩
      have hk1 : 1 ≤ k := by omega
      have hscaled := h2 (n / 2) k hk1 hk2 hkdvd
      rwa [← hm_eq] at hscaled

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a348058.main := by
  intro h1 h2 h3 n hn
  obtain ⟨k, hnk, _, hkdvd⟩ := aux_even_sol h2 h3 n hn
  have hk1 : 1 ≤ k := by omega
  refine ⟨k, hnk, ?_⟩
  have hmod1 : OMA.S_oeis_a348058.A235137 k + ∑ p ∈ k.primeFactors, k / p ≡ 0 [MOD k] := h1 k hk1
  have hmod2 : n + ∑ p ∈ k.primeFactors, k / p ≡ 0 [MOD k] := by
    rw [add_comm]
    exact Nat.modEq_zero_iff_dvd.mpr hkdvd
  exact Nat.ModEq.add_right_cancel' (∑ p ∈ k.primeFactors, k / p) (hmod1.trans hmod2.symm)

end OMA.R_oeis_a348058_R1
