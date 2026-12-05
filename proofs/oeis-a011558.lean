import OMAStatements.S_oeis_a011558
import Mathlib

/-! The author of PR #26720 gave the first proof. This shortening builds on
the binary expansion argument contributed in PR #100147. -/

open OMA.S_oeis_a011558

/-- The remainder determines the small parts, and the quotient determines
the large parts. This also works when the first large part is any b ≥ 4. -/
private theorem selection_fiber {b n : ℕ} (hb : 4 ≤ b) (p : Selection) :
    weight b p = n ↔ p.one.toNat + 2 * p.two.toNat = n % b ∧
      p.exponents = (n / b).bitIndices.toFinset := by
  have hs : p.one.toNat + 2 * p.two.toNat < b := by
    have := Bool.toNat_le p.one
    have := Bool.toNat_le p.two
    omega
  rw [weight, ← Finset.mul_sum]
  constructor
  · rintro rfl
    simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hs, Nat.mod_eq_of_lt hs,
      show 0 < b by omega]
  · rintro ⟨h, e⟩
    rw [h, e, Finset.sum_toFinset_bitIndices_two_pow, Nat.mod_add_div]

theorem OMA.solution : type_of% @OMA.S_oeis_a011558.main := by
  intro n
  let pick (r : ℕ) : Selection :=
    ⟨decide (r % 2 = 1), decide (2 ≤ r), (n / 5).bitIndices.toFinset⟩
  have fiber : {p : Selection | weight 5 p = n} =
      (if n % 5 = 4 then ∅ else {pick (n % 5)}) := by
    ext ⟨o, t, e⟩
    rw [Set.mem_ofPred_eq, selection_fiber (by decide : 4 ≤ 5)]
    have hr := Nat.mod_lt n (by decide : 0 < 5)
    generalize n % 5 = r at *
    interval_cases r <;> cases o <;> cases t <;> simp [pick]
  rw [fiber, a]
  split_ifs <;> simp_all <;> omega
