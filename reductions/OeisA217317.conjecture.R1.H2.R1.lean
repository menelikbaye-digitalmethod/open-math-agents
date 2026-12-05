import OMAReductions.R_OeisA217317_conjecture_R1

-- Reduction OeisA217317.conjecture.R1.H2.R1 of step OeisA217317.conjecture.R1.H2
-- Credit: @Alewawa

/-! A dyadic bound for the next prime and a refinement at the logarithmic endpoint. -/

namespace OMA.R_OeisA217317_conjecture_R1_H2_R1

/-- A prime occurs after each square within the dyadic upper bound on the window length. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000000000000000000 < n →
    ∃ d : ℕ, 0 < d ∧ d < (Nat.log 2 n + 1) ^ 2 ∧ Nat.Prime (n ^ 2 + d)

/-- A prime in the excess part of the dyadic window has a predecessor above the square. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000000000000000000 < n →
    ∀ d : ℕ, d < (Nat.log 2 n + 1) ^ 2 →
      (Real.logb 2 (n : ℝ)) ^ 2 < (d : ℝ) → Nat.Prime (n ^ 2 + d) →
      ∃ e : ℕ, 0 < e ∧ e < d ∧ Nat.Prime (n ^ 2 + e)

theorem main : H1 → H2 → OMA.R_OeisA217317_conjecture_R1.H2 := by
  intro h1 h2 n hn
  have hn0 : n ≠ 0 := by omega
  have hex := h1 n hn
  let d := Nat.find hex
  have hd : 0 < d ∧ d < (Nat.log 2 n + 1) ^ 2 ∧ Nat.Prime (n ^ 2 + d) :=
    Nat.find_spec hex
  have hlog : (d : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by
    by_contra! hlate
    obtain ⟨e, he, hed, hprime⟩ := h2 n hn d hd.2.1 hlate hd.2.2
    exact Nat.find_min hex hed ⟨he, hed.trans hd.2.1, hprime⟩
  let upper := Int.toNat ⌊(n : ℝ) ^ 2 + (Real.logb 2 (n : ℝ)) ^ 2⌋
  have hpReal : ((n ^ 2 + d : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 + (Real.logb 2 (n : ℝ)) ^ 2 := by
    push_cast
    exact add_le_add_right hlog _
  have hpUpper : n ^ 2 + d ≤ upper := by
    have hFloor : (↑(n ^ 2 + d : ℕ) : ℤ) ≤
        ⌊(n : ℝ) ^ 2 + (Real.logb 2 (n : ℝ)) ^ 2⌋ :=
      Int.le_floor.mpr (by exact_mod_cast hpReal)
    dsimp [upper]
    omega
  have hsub : (n ^ 2).primesLE ⊂ upper.primesLE := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.primesLE_mono ?_, ?_⟩
    · exact (Nat.le_add_right _ _).trans hpUpper
    · intro heq
      have hmem : n ^ 2 + d ∈ upper.primesLE :=
        Nat.mem_primesLE.mpr ⟨hpUpper, hd.2.2⟩
      have hle := Nat.le_of_mem_primesLE (heq.symm ▸ hmem)
      omega
  have hcount := Finset.card_lt_card hsub
  rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcount
  simpa only [OeisA217317.a, hn0, if_false] using Nat.sub_pos_of_lt hcount

end OMA.R_OeisA217317_conjecture_R1_H2_R1
