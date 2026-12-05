import OMAReductions.R_OeisA113213_conjecture_R1

-- Reduction OeisA113213.conjecture.R1.H1.R1 of step OeisA113213.conjecture.R1.H1
-- Credit: @Alewawa

namespace OMA.R_OeisA113213_conjecture_R1_H1_R1

private def candidates (n : ℕ) : Finset ℕ :=
  let x : ℕ := 2 ^ n
  let cutoff : ℕ := 2 ^ (n / 2 - 1)
  (Finset.range x).filter fun m =>
    2 ≤ x - m ∧ cutoff < (x - m).minFac ∧ cutoff < (x + m).minFac

private def discarded (n : ℕ) : Finset ℕ :=
  let x : ℕ := 2 ^ n
  let cutoff := (x + x).sqrt
  (candidates n).filter fun m =>
    (x - m).minFac ≤ cutoff ∨ (x + m).minFac ≤ cutoff

/-- A lower bound on the count after sieving up to `2 ^ (n / 2 - 1)`. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, 2 ^ n / (n + 1) ^ 2 < (candidates n).card

/-- An upper bound on the number removed by extending the sieve to the square root. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, (discarded n).card ≤ 2 ^ n / (n + 1) ^ 2

private theorem prime_of_sieve {a bound : ℕ} (ha : 0 < a) (hab : a ≤ bound)
    (hs : bound.sqrt < a.minFac) : a.Prime := by
  by_contra h
  exact (not_le_of_gt hs) (Nat.le_sqrt'.2 ((Nat.minFac_sq_le_self ha h).trans hab))

theorem main : H1 → H2 → OMA.R_OeisA113213_conjecture_R1.H1 := by
  intro h₁ h₂
  change ∀ᶠ n : ℕ in Filter.atTop, ∃ m, (2 ^ n - m).Prime ∧ (2 ^ n + m).Prime
  filter_upwards [h₁, h₂] with n hc hd
  obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_notMem_of_card_lt_card (hd.trans_lt hc)
  have hmem := Finset.mem_filter.mp (show m ∈ candidates n from hm)
  have hmx : m < 2 ^ n := Finset.mem_range.mp hmem.1
  have hleft : 2 ≤ 2 ^ n - m := hmem.2.1
  have hbad : ¬ ((2 ^ n - m).minFac ≤ (2 ^ n + 2 ^ n : ℕ).sqrt ∨
      (2 ^ n + m).minFac ≤ (2 ^ n + 2 ^ n : ℕ).sqrt) :=
    fun h => hmd (Finset.mem_filter.mpr ⟨hm, h⟩)
  have ⟨hsmall, hlarge⟩ := not_or.mp hbad
  exact ⟨m, prime_of_sieve (by omega) (by omega) (lt_of_not_ge hsmall),
    prime_of_sieve (by omega) (by omega) (lt_of_not_ge hlarge)⟩

end OMA.R_OeisA113213_conjecture_R1_H1_R1
