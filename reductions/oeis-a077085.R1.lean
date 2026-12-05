import OMAStatements.S_oeis_a077085

-- Credit: @thehalvo

namespace OMA.R_oeis_a077085_R1

open Function OMA.S_oeis_a077085

/-- The listed seeds all reach the same value within fifteen iterations. -/
def H1 : Prop :=
  ∀ x ∈ ({534, 556, 557, 580, 624, 702, 710, 738, 739, 740, 748, 784,
      789, 822, 823, 841, 852, 853, 900, 912, 913, 916, 924, 931, 938,
      960, 961, 962, 1020, 1021, 1029, 1032, 1033, 1034, 1065, 1089,
      1092, 1093, 1098, 1126, 1136} : Finset ℕ),
    ∃ i ≤ 15, f^[i] x = 12960

/-- The orbit of the common value has arbitrarily late strict increases. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ k ≥ b, f^[k] 12960 < f^[k + 1] 12960

theorem rises_iff_never_fixed (g : ℕ → ℕ) (x : ℕ) :
    (∀ b : ℕ, ∃ k ≥ b, g^[k] x < g^[k + 1] x) ↔
      ∀ t : ℕ, g^[t + 1] x ≠ g^[t] x := by
  constructor
  · intro rises t he
    have fixed : g (g^[t] x) = g^[t] x := by
      simpa only [iterate_succ_apply'] using he
    have stable (j : ℕ) : g^[t + j] x = g^[t] x := by
      rw [Nat.add_comm t j, iterate_add_apply, iterate_fixed fixed]
    obtain ⟨k, htk, inc⟩ := rises t
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le htk
    rw [Nat.add_assoc, stable j, stable (j + 1)] at inc
    exact (lt_irrefl _ inc)
  · intro avoids b
    classical
    let P (n : ℕ) := ∃ k ≥ b, g^[k] x = n
    have existsValue : ∃ n, P n := ⟨_, b, le_rfl, rfl⟩
    obtain ⟨k, hbk, hk⟩ := Nat.find_spec existsValue
    have lower : Nat.find existsValue ≤ g^[k + 1] x :=
      Nat.find_min' existsValue ⟨k + 1, Nat.le_succ_of_le hbk, rfl⟩
    exact ⟨k, hbk, lt_of_le_of_ne (hk.le.trans lower) (avoids k).symm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a077085.main := by
  intro joins rises x hx t equal
  obtain ⟨i, _, hi⟩ := joins x hx
  have shift (k : ℕ) : f^[i] (f^[k] x) = f^[k] 12960 := by
    rw [← iterate_add_apply, Nat.add_comm i k, iterate_add_apply, hi]
  apply (rises_iff_never_fixed f 12960).mp rises t
  exact (shift (t + 1)).symm.trans ((congrArg (f^[i]) equal).trans (shift t))

end OMA.R_oeis_a077085_R1
