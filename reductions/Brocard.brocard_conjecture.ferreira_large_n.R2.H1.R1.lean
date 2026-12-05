import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R2

-- Reduction Brocard.brocard_conjecture.ferreira_large_n.R2.H1.R1 of step Brocard.brocard_conjecture.ferreira_large_n.R2.H1
-- Credit: @Ankur-Deka

/-!
Eventual Legendre (a prime strictly between `m ^ 2` and `(m + 1) ^ 2` for every large `m`)
splits by the parity of `m`: the even-`m` instances and the odd-`m` instances of the same
eventual claim. Neither parity's instances alone cover every `m`, so both pieces are needed;
combined via `Nat.even_or_odd`, they give the claim for every sufficiently large `m`.
-/

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H1_R1

def H1 : Prop := ∀ᶠ m : ℕ in Filter.atTop, Even m → ∃ r : ℕ, r.Prime ∧ m ^ 2 < r ∧ r < (m + 1) ^ 2

def H2 : Prop := ∀ᶠ m : ℕ in Filter.atTop, Odd m → ∃ r : ℕ, r.Prime ∧ m ^ 2 < r ∧ r < (m + 1) ^ 2

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with m hm1 hm2
  rcases Nat.even_or_odd m with he | ho
  · exact hm1 he
  · exact hm2 ho

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R2_H1_R1
