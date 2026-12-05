import OMAStatements.S_oeis_a378983

open OMA.S_oeis_a378983 ArithmeticFunction

private theorem next_value {p q : ℕ} (h₁ : p < q) (h₂ : q.Prime)
    (h₃ : ∀ r, p < r → r < q → ¬ r.Prime) : nextPrime p = q := by
  let S : Set ℕ := {r | p < r ∧ r.Prime}
  have hq : q ∈ S := ⟨h₁, h₂⟩
  have hs : sInf S ∈ S := Nat.sInf_mem ⟨q,hq⟩
  change sInf S = q
  apply le_antisymm (Nat.sInf_le hq)
  by_contra! hh
  exact h₃ _ hs.1 hh hs.2

set_option maxRecDepth 100000 in
private theorem value : A003961 970225 = 1940449 := by
  have h5 : nextPrime 5 = 7 := by
    apply next_value (by decide) (by decide)
    intro r h₁ h₂
    interval_cases r <;> decide
  have h197 : nextPrime 197 = 199 := by
    apply next_value (by decide) (by decide)
    intro r h₁ h₂
    interval_cases r <;> decide
  have hf : (970225 : ℕ).primeFactorsList = [5,5,197,197] := by decide +kernel
  norm_num [A003961, hf, h5, h197]

set_option maxRecDepth 100000 in
private theorem sigma_value : sigma 1 970225 = 1209217 := by
  have hcop : Nat.Coprime 25 38809 := by decide
  have h25 : sigma 1 25 = 31 := by decide +kernel
  have h38809 : sigma 1 38809 = 39007 := by decide +kernel
  rw [show (970225 : ℕ) = 25 * 38809 by decide,
    isMultiplicative_sigma.map_mul_of_coprime hcop, h25, h38809]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378983.main) := by
  intro h
  have hsq : InA028982 970225 := ⟨by decide, Or.inl ⟨985, by decide⟩⟩
  have hdiv : InA378983 970225 := by
    refine ⟨by decide, ?_⟩
    rw [value, sigma_value]
    decide
  obtain ⟨_, m, hm⟩ := (h 970225).mp ⟨hsq, hdiv⟩
  rw [sigma_value] at hm
  by_cases ha : m < 2
  · interval_cases m <;> norm_num at hm
  · have hshift : m = (m-2)+2 := by omega
    conv_rhs at hm => rw [hshift, pow_add]
    norm_num at hm
    omega