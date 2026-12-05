import OMAStatements.S_oeis_a398768

-- Reduction oeis-a398768.R1 of A398768: every term is even.
-- Credit: @PieLord757
-- Proved here: an odd term would have only the digits 3, 5, 7 and 9, since an even digit makes
-- the digit product even, and the digit product divides the term. What remains is to rule out
-- odd k with digits in {3, 5, 7, 9} and (digit product) * (digit sum) dividing k:
-- H1 when 5 is a digit, H2 when it is not.

namespace OMA.R_oeis_a398768_R1

/-- No odd `k` whose digits lie in `{3, 5, 7, 9}` and include `5` has
`(digit product) * (digit sum) ∣ k`. -/
def H1 : Prop := ∀ k : ℕ, k % 2 = 1 →
  (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∈ Nat.digits 10 k →
  ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

/-- No odd `k` whose digits lie in `{3, 7, 9}` has `(digit product) * (digit sum) ∣ k`. -/
def H2 : Prop := ∀ k : ℕ, k % 2 = 1 →
  (∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9) → 5 ∉ Nat.digits 10 k →
  ¬ ((Nat.digits 10 k).prod * (Nat.digits 10 k).sum) ∣ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398768.main := by
  intro h1 h2 k hk
  obtain ⟨_, hd, hdvd⟩ := hk
  by_contra hev
  have hodd : k % 2 = 1 := by
    rcases Nat.even_or_odd k with h | h
    · exact absurd h hev
    · exact Nat.odd_iff.mp h
  have hdig : ∀ d ∈ Nat.digits 10 k, d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 9 := by
    intro d hdm
    have hlt := Nat.digits_lt_base (by norm_num) hdm
    have h01 := hd d hdm
    have hdo : d % 2 = 1 := by
      by_contra h
      have h2d : 2 ∣ d := by omega
      have h2k : 2 ∣ k :=
        (h2d.trans (List.dvd_prod hdm)).trans ((Dvd.intro _ rfl).trans hdvd)
      omega
    omega
  by_cases h5 : 5 ∈ Nat.digits 10 k
  · exact h1 k hodd hdig h5 hdvd
  · exact h2 k hodd hdig h5 hdvd

end OMA.R_oeis_a398768_R1
