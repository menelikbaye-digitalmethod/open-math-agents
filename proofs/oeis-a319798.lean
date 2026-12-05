import OMAStatements.S_oeis_a319798

open OMA.S_oeis_a319798

theorem OMA.solution : type_of% @OMA.S_oeis_a319798.main := by
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have K : ∀ b r q, r < b → 0 < q → q < b → if r ≤ q then kaprekar b (r + b*q) + (q + b*r) = r + b*q
      else kaprekar b (r + b*q) + (r + b*q) = q + b*r := by
    intro b r q h hq hb
    simp [kaprekar, Nat.digits_add _ (by omega) r q h (by omega), Nat.digits_of_lt _ q (by omega) hb, List.insertionSort]
    split_ifs <;> simp [Nat.ofDigits] <;> apply Nat.sub_add_cancel <;> nlinarith
  rw [show 3*(j+2)-1 = 3*j+5 by omega, show 3*(j+2)-2 = 3*j+4 by omega]
  refine ⟨⟨by positivity, ?_⟩, fun m ⟨h0, hm⟩ => ?_⟩
  · have := K (3*j+5) (2*j+3) (j+1) (by omega) (by omega) (by omega)
    rw [if_neg (by omega)] at this
    ring_nf at this ⊢
    omega
  by_contra H
  obtain ⟨r, q, hr, rfl⟩ : ∃ r q, r < 3*j+5 ∧ m = r + (3*j+5)*q :=
    ⟨_, _, Nat.mod_lt _ (by omega), (Nat.mod_add_div ..).symm⟩
  rcases q with _ | q
  · simp [kaprekar, Nat.digits_of_lt _ r (by omega) hr] at hm
    omega
  have := K _ r (q+1) hr (by omega) (by nlinarith)
  rw [hm] at this
  split_ifs at this <;> rcases lt_trichotomy r (2*q+3) with h|h|h <;> nlinarith
