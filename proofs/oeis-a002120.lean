import OMAStatements.S_oeis_a002120
import Mathlib

def OMA.fA : ℕ → ℤ
  | n => if h : n ≤ 2 then (if n = 2 then -2 else 0) else
      (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) - OMA.fA (n - 2) +
        ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q),
          (if h2 : 3 ≤ q then OMA.fA (n - q) else 0)
termination_by n => n
decreasing_by all_goals omega

theorem OMA.fA_spec (n : ℕ) (hn : 2 < n) :
    OMA.fA n = (if Nat.Prime n then (-1 : ℤ) ^ (n + 1) * n else 0) - OMA.fA (n - 2) +
        ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), OMA.fA (n - q) := by
  rw [OMA.fA, dif_neg (by omega)]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_filter] at hq
  rw [dif_pos hq.2.2]

theorem OMA.solution : type_of% @OMA.S_oeis_a002120.main := by
  refine ⟨OMA.fA, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [OMA.fA]; simp
  · rw [OMA.fA]; simp
  · rw [OMA.fA]; simp
  · intro n hn
    rw [OMA.fA_spec n hn]
    ring
  · intro b ⟨h0, h1, h2, hrec⟩
    funext n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : 2 < n
      · have e := hrec n hn
        rw [OMA.fA_spec n hn]
        have hs : ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), b (n - q)
            = ∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), OMA.fA (n - q) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.mem_filter, Finset.mem_range] at hq
          exact ih (n - q) (by omega)
        have h2' : b (n - 2) = OMA.fA (n - 2) := ih (n - 2) (by omega)
        rw [hs, h2'] at e
        linarith
      · interval_cases n
        · rw [h0, OMA.fA]; simp
        · rw [h1, OMA.fA]; simp
        · rw [h2, OMA.fA]; simp
