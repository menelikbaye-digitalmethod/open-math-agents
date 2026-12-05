import OMAStatements.S_oeis_a394227
import Mathlib

namespace OMA.R_oeis_a394227_R1

/-- Bounded regime up to `10 ^ 19` (5 orders of magnitude beyond the OEIS 15-digit table). -/
def H1 : Prop :=
  ∀ B : ℕ, B ≤ 10 ^ 19 → ∃ n : ℕ, B < n ∧ OMA.S_oeis_a394227.T n

/-- Asymptotic 3-adic completion given a pre-built 2-adic Hensel stem `stem` of length `m + 1`
in `{2, 3}` already divisible by `2 ^ (m + 1)`. -/
def H2 : Prop :=
  ∀ m : ℕ, 10 ^ 19 < m →
    ∀ stem : List ℕ, stem.length = m + 1 →
      (∀ d ∈ stem, d = 2 ∨ d = 3) →
      2 ^ (m + 1) ∣ Nat.ofDigits 10 stem →
      ∃ n : ℕ, m < n ∧ OMA.S_oeis_a394227.T n

/-- Unconditional 2-adic Hensel stem builder: for every `m`, constructs `stem ∈ {2, 3}^(m+1)`
with `2 ^ (m + 1) ∣ Nat.ofDigits 10 stem`. -/
lemma hensel2_exists (m : ℕ) :
    ∃ stem : List ℕ,
      stem.length = m + 1 ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3) ∧
      2 ^ (m + 1) ∣ Nat.ofDigits 10 stem := by
  induction m with
  | zero =>
    refine ⟨[2], rfl, ?_, ⟨1, rfl⟩⟩
    intro d hd
    simp at hd
    exact Or.inl hd
  | succ m ih =>
    rcases ih with ⟨prev, hlen, hmem, hdvd⟩
    let q := Nat.ofDigits 10 prev / 2 ^ (m + 1)
    let d := if q % 2 = 0 then 2 else 3
    have hprev_eq : Nat.ofDigits 10 prev = 2 ^ (m + 1) * q := (Nat.mul_div_cancel' hdvd).symm
    have h10 : (10 : ℕ) ^ (m + 1) = 2 ^ (m + 1) * 5 ^ (m + 1) := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
    have h5odd : (5 ^ (m + 1)) % 2 = 1 := by
      clear hlen hmem hdvd hprev_eq h10 prev q d
      induction m with
      | zero => decide
      | succ t iht =>
        rw [pow_succ, Nat.mul_mod, iht]
    refine ⟨prev ++ [d], ?_, ?_, ?_⟩
    · simp [hlen]
    · intro x hx
      simp at hx
      rcases hx with hxp | rfl
      · exact hmem x hxp
      · by_cases hq : q % 2 = 0 <;> simp [d, hq]
    · rw [Nat.ofDigits_append, hlen, show Nat.ofDigits 10 [d] = d by simp [Nat.ofDigits],
        hprev_eq, h10]
      have hfactor : 2 ^ (m + 1) * q + 2 ^ (m + 1) * 5 ^ (m + 1) * d =
          2 ^ (m + 1) * (q + 5 ^ (m + 1) * d) := by ring
      rw [hfactor, pow_succ]
      apply Nat.mul_dvd_mul_left (2 ^ (m + 1))
      apply Nat.dvd_of_mod_eq_zero
      by_cases hq : q % 2 = 0
      · have hd2 : d = 2 := if_pos hq
        rw [hd2, Nat.add_mod, hq, Nat.mul_mod, h5odd]
      · have hd3 : d = 3 := if_neg hq
        have hq1 : q % 2 = 1 := by omega
        rw [hd3, Nat.add_mod, hq1, Nat.mul_mod, h5odd]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394227.main := by
  intro h1 h2
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  by_cases hle : B ≤ 10 ^ 19
  · obtain ⟨n, hgt, hn⟩ := h1 B hle
    have hle' : n ≤ B := hB hn
    omega
  · obtain ⟨stem, hlen, hmem, hdvd⟩ := hensel2_exists B
    obtain ⟨n, hgt, hn⟩ := h2 B (by omega) stem hlen hmem hdvd
    have hle' : n ≤ B := hB hn
    omega

end OMA.R_oeis_a394227_R1
