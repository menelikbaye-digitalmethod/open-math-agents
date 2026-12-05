import OMAStatements.S_oeis_a235334

/-!
# Reduction of A235334 (`n` all of whose complementary divisor sums are squares)

The pair `(1, n)` gives `n + 1 = s^2`, so `n = (s - 1)(s + 1)`; the pair `(s - 1, s + 1)`
then gives `2s` a square, so `s = 2u^2` and `n = (2u^2 - 1)(2u^2 + 1)`. This proves the
second conjunct and reduces the first to the primality of `2u^2 - 1` (`H1`) and of
`2u^2 + 1` (`H2`).
-/

namespace OMA.R_oeis_a235334_R1

/-- The smaller factor `2u^2 - 1` is prime. -/
def H1 : Prop := ∀ u : ℕ, 1 ≤ u →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) → IsSquare (a + b)) →
    (2 * u ^ 2 - 1).Prime

/-- The larger factor `2u^2 + 1` is prime as well. -/
def H2 : Prop := ∀ u : ℕ, 1 ≤ u →
    (∀ a b : ℕ, 0 < a → 0 < b → a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) → IsSquare (a + b)) →
    (2 * u ^ 2 - 1).Prime → (2 * u ^ 2 + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235334.main := by
  intro h1 h2 n hn hall
  obtain ⟨s, hs⟩ := hall 1 n (by norm_num) (by omega) (one_mul n)
  have hs3 : 3 ≤ s := by nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have hnt : n = t * (t + 2) := by nlinarith
  obtain ⟨r, hr⟩ := hall t (t + 2) (by omega) (by omega) hnt.symm
  have hre : Even (r * r) := ⟨t + 1, by omega⟩
  obtain ⟨u, rfl⟩ : Even r := (Nat.even_mul.mp hre).elim id id
  have hu : t + 1 = 2 * u ^ 2 := by nlinarith
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; omega
    · exact h
  have hfac : (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) = n := by
    rw [hnt]; congr 1 <;> omega
  have hall' : ∀ a b : ℕ, 0 < a → 0 < b → a * b = (2 * u ^ 2 - 1) * (2 * u ^ 2 + 1) →
      IsSquare (a + b) := by
    intro a b ha hb hab; exact hall a b ha hb (hab.trans hfac)
  have hp1 := h1 u hu1 hall'
  have hp2 := h2 u hu1 hall' hp1
  refine ⟨⟨2 * u ^ 2 - 1, hp1, ?_, ?_⟩, ⟨t + 1, by rw [add_comm]; exact hs⟩⟩
  · convert hp2 using 1; omega
  · rw [← hfac]; congr 1; omega

end OMA.R_oeis_a235334_R1
