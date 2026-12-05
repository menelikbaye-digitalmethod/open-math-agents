import OMAReductions.R_Erdos68_erdos_68_R1
import Mathlib

-- Reduction Erdos68.erdos_68.R1.H1.R1 of step Erdos68.erdos_68.R1.H1
-- Credit: @Alewawa

namespace OMA.R_Erdos68_erdos_68_R1_H1_R1

open Finset

private def term (n : ℕ) : ℚ := 1 / (((n + 2).factorial : ℚ) - 1)

private noncomputable def invFactorial (n : ℕ) : ℝ := 1 / ((n + 1).factorial : ℝ)

private def scaledPartial (n : ℕ) : ℚ :=
  ((n + 1).factorial : ℚ) * ∑ j ∈ range n, term j

/-- Each term after the initial term is bounded by a telescoping difference. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (term n : ℝ) < invFactorial n - invFactorial (n + 1)

/-- The first integer strictly above the scaled partial sum fails the divisibility test
at arbitrarily large indices. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ¬ ((n + 1 : ℕ) : ℤ) ∣ (⌊scaledPartial n⌋ + 1)

private theorem term_cast (n : ℕ) : (term n : ℝ) = 1 / (((n + 2).factorial : ℝ) - 1) := by
  simp [term]

private theorem term_pos (n : ℕ) : 0 < (term n : ℝ) := by
  rw [term_cast]
  have h : 1 < ((n + 2).factorial : ℝ) := by simp
  exact one_div_pos.mpr (sub_pos.mpr h)

theorem main : H1 → H2 → OMA.R_Erdos68_erdos_68_R1.H1 := by
  intro hbound hdvd
  have hInv : Summable invFactorial := by
    exact (summable_nat_add_iff 1 (f := fun k : ℕ ↦ 1 / (k.factorial : ℝ))).2
      (by simpa using Real.summable_pow_div_factorial 1)
  have hTail (n : ℕ) (hn : 1 ≤ n) :
      Summable (fun j : ℕ ↦ (term (j + n) : ℝ)) ∧
      (∑' j : ℕ, (term (j + n) : ℝ)) < invFactorial n := by
    let u : ℕ → ℝ := fun j ↦ invFactorial (j + n)
    have hu : Summable u := (summable_nat_add_iff n).2 hInv
    have hu' : Summable (fun j ↦ u (j + 1)) := (summable_nat_add_iff 1).2 hu
    have huDiff := hu.sub hu'
    have hle (j : ℕ) : (term (j + n) : ℝ) < u j - u (j + 1) := by
      simpa [u, Nat.add_right_comm] using hbound (j + n) (by omega)
    have ht := Summable.of_nonneg_of_le
      (fun j ↦ (term_pos (j + n)).le) (fun j ↦ (hle j).le) huDiff
    refine ⟨ht, (Summable.tsum_lt_tsum (fun j ↦ (hle j).le) (hle 0) ht huDiff).trans_eq ?_⟩
    rw [Summable.tsum_sub hu hu']
    have hsplit := hu.sum_add_tsum_nat_add 1
    simp only [sum_range_one, u, zero_add] at hsplit
    linarith
  have hs : Summable (fun j : ℕ ↦ (term j : ℝ)) :=
    (summable_nat_add_iff 1).1 (hTail 1 le_rfl).1
  change Irrational (∑' n : ℕ, ∑' k : ℕ, (1 : ℝ) / ((n + 2).factorial : ℝ) ^ (k + 1))
  rw [← Erdos68.sum_factorial_inv_eq_geometric]
  simp only [← term_cast]
  rintro ⟨q, hq⟩
  obtain ⟨n, hn, hndvd⟩ := hdvd q.den
  have hn1 : 1 ≤ n := q.den_pos.trans_le hn
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos hn
  let z : ℤ := ((n + 1 : ℕ) : ℤ) * (q.num * (c : ℤ))
  have hz : (z : ℝ) = ((n + 1).factorial : ℝ) * (q : ℝ) := by
    rw [Rat.cast_def, Nat.factorial_succ, hc]
    push_cast [z]
    have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    field_simp [hden]
  obtain ⟨ht, hupper⟩ := hTail n hn1
  have hpos : 0 < ∑' j : ℕ, (term (j + n) : ℝ) :=
    ht.tsum_pos (fun j ↦ (term_pos (j + n)).le) 0 (term_pos (0 + n))
  have hgap : (z : ℝ) - (scaledPartial n : ℝ) =
      ((n + 1).factorial : ℝ) * (∑' j : ℕ, (term (j + n) : ℝ)) := by
    rw [hz, hq, ← hs.sum_add_tsum_nat_add n]
    push_cast [scaledPartial]
    ring
  have hfactor : 0 < ((n + 1).factorial : ℝ) := by positivity
  have hsmall : (z : ℝ) - (scaledPartial n : ℝ) < 1 := by
    rw [hgap]
    unfold invFactorial at hupper
    calc
      _ < ((n + 1).factorial : ℝ) * (1 / ((n + 1).factorial : ℝ)) :=
        mul_lt_mul_of_pos_left hupper hfactor
      _ = 1 := by field_simp
  have hlarge : 0 < (z : ℝ) - (scaledPartial n : ℝ) :=
    hgap.symm ▸ mul_pos hfactor hpos
  have hfloor : ⌊scaledPartial n⌋ = z - 1 := by
    rw [← Rat.floor_cast (α := ℝ), Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  exact hndvd ⟨q.num * (c : ℤ), by rw [hfloor, sub_add_cancel]⟩

end OMA.R_Erdos68_erdos_68_R1_H1_R1
