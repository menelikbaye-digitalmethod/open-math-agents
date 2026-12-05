import OMAStatements.S_oeis_a181741

open OMA.S_oeis_a181741

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181741.main) := by
  intro h
  have hp : 2 ∈ {p : ℕ | p.Prime} ∩ {m : ℕ | IsA089633 m} :=
    show Nat.Prime 2 ∧ IsA089633 2 from ⟨by decide, by unfold IsA089633 zeros; decide +kernel⟩
  rw [← h.2] at hp
  obtain ⟨_,t,k,hk,he⟩ := hp
  have hoddpow : (2:ℤ)^k = 2 * 2^(k-1) := by
    conv_lhs => rw [show k=k-1+1 by omega, pow_succ, mul_comm]
  rw [hoddpow] at he
  cases t with
  | zero =>
    simp only [pow_zero] at he
    have hpos : 0 < (2:ℤ)^(k-1) := by positivity
    omega
  | succ t =>
    rw [pow_succ] at he
    omega