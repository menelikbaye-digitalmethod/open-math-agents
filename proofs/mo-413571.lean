import OMAStatements.S_mo_413571
import Mathlib

/-! Proof. Put `T = s p + p - 1` and `L = n + p + (p - j) - 1 ≥ n`. Then `ways n p j s` counts the
`x ∈ [0, n]` with `T - L ≤ x ≤ T`, so it is at most `n + 1`, with equality iff `n ≤ T ≤ L`
(test `x = n` and `x = 0`). The value `s = n / p` attains `n + 1`, so `r` is a maximizer iff
`n ≤ r p + p - 1 ≤ L`, i.e. iff the blocks `[n, n + p - j]` and `[r p, r p + p - 1]` meet, i.e. iff
`(n + i) / p = r` for some `i ≤ p - j`. -/

open OMA.S_mo_413571 in
theorem OMA.solution : type_of% @OMA.S_mo_413571.main := by
  intro n p j hp hj r
  have hle : ∀ s, ways n p j s ≤ n + 1 := fun s => by
    unfold ways
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hfull : ∀ s, ways n p j s = n + 1 ↔
      (n ≤ s * p + p - 1 ∧ s * p + p - 1 ≤ n + p + (p - j) - 1) := by
    intro s
    unfold ways
    constructor
    · intro h
      have heq : (Finset.range (n + 1)).filter (fun x => x ≤ s * p + p - 1 ∧
          s * p + p - 1 ≤ x + (n + p + (p - j) - 1)) = Finset.range (n + 1) :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h, Finset.card_range])
      rw [Finset.filter_eq_self] at heq
      have h0 := heq 0 (by simp)
      have hn := heq n (by simp)
      exact ⟨hn.1, by simpa using h0.2⟩
    · rintro ⟨h1, h2⟩
      rw [(Finset.filter_eq_self).mpr, Finset.card_range]
      intro x hx
      rw [Finset.mem_range] at hx
      generalize s * p = t at *
      constructor <;> omega
  have hex : ways n p j (n / p) = n + 1 := by
    rw [hfull]
    have h1 := Nat.lt_div_mul_add (a := n) hp
    have h2 := Nat.div_mul_le_self n p
    generalize n / p * p = q at *
    constructor <;> omega
  constructor
  · intro h
    have h1 : ways n p j r = n + 1 := le_antisymm (hle r) (hex ▸ h (n / p))
    rw [hfull] at h1
    obtain ⟨h1a, h1b⟩ := h1
    have hsucc : (r + 1) * p = r * p + p := by ring
    by_cases hrn : r * p ≤ n
    · refine ⟨0, Nat.zero_le _, Nat.div_eq_of_lt_le ?_ ?_⟩
      · omega
      · rw [hsucc]; generalize r * p = t at *; omega
    · refine ⟨r * p - n, ?_, Nat.div_eq_of_lt_le ?_ ?_⟩
      · generalize r * p = t at *; omega
      · omega
      · rw [hsucc]; generalize r * p = t at *; omega
  · rintro ⟨i, hi, hdiv⟩
    have hlo := Nat.div_mul_le_self (n + i) p
    have hhi := Nat.lt_div_mul_add (a := n + i) hp
    rw [hdiv] at hlo hhi
    have hfr : ways n p j r = n + 1 := by
      rw [hfull]
      generalize r * p = t at *
      constructor <;> omega
    intro s
    rw [hfr]
    exact hle s
