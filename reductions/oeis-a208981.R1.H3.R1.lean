import OMAReductions.R_oeis_a208981_R1

-- Reduction oeis-a208981.R1.H3.R1 of step oeis-a208981.R1.H3
-- Credit: @Alewawa

namespace OMA.R_oeis_a208981_R1_H3_R1

open OMA.S_oeis_a208981

/-- Each orbit starting in the residue class 15 modulo 16 is bounded. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 16 = 15 → ∃ B : ℕ, ∀ k : ℕ, collatz^[k] n ≤ B

/-- The only positive periodic points are the points of the known cycle. -/
def H2 : Prop :=
  ∀ x p : ℕ, 0 < x → 0 < p → collatz^[p] x = x → x = 1 ∨ x = 2 ∨ x = 4

private theorem collatz_pos {x : ℕ} (hx : 0 < x) : 0 < collatz x := by
  unfold collatz
  split <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a208981_R1.H3 := by
  intro hBounded hPeriodic n hn
  obtain ⟨B, hB⟩ := hBounded n hn
  obtain ⟨i, j, hij, heq⟩ := (Set.finite_Iic B).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => collatz^[k] n) (fun k => hB k)
  have hpos (k : ℕ) : 0 < collatz^[k] n := by
    induction k with
    | zero => simpa using (show 0 < n by omega)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact collatz_pos ih
  have hperiod : collatz^[j - i] (collatz^[i] n) = collatz^[i] n := by
    rw [← Function.iterate_add_apply, show j - i + i = j by omega, ← heq]
  rcases hPeriodic (collatz^[i] n) (j - i) (hpos i) (by omega) hperiod with h | h | h
  · exact ⟨i, 0, by simpa using h⟩
  · exact ⟨i, 1, by simpa using h⟩
  · exact ⟨i, 2, by simpa using h⟩

end OMA.R_oeis_a208981_R1_H3_R1
