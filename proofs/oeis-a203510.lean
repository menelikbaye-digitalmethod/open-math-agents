import OMAStatements.S_oeis_a203510
import Mathlib.Tactic

namespace OMA.P_oeis_a203510

open OMA.S_oeis_a203510

private theorem prove_main : type_of% @OMA.S_oeis_a203510.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      simp [superfactorial, A203482]
    | succ r =>
      -- n = r + 2 ≥ 2, superfactorial (r + 1) = ∏ i ∈ Icc 1 (r + 1), i!
      -- The factor k = r + 2 in A203482 (r + 2) is ∏ j ∈ Ico 1 (r + 2), ((r + 2)! + j!)
      have hmem : r + 2 ∈ Finset.Icc 2 (r + 2) := by
        simp
      have hdvd_outer :
          (∏ j ∈ Finset.Ico 1 (r + 2), (Nat.factorial (r + 2) + Nat.factorial j)) ∣
            A203482 (r + 2) := by
        unfold A203482
        exact Finset.dvd_prod_of_mem _ hmem
      have hset : Finset.Icc 1 (r + 1) = Finset.Ico 1 (r + 2) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      have hdvd_inner :
          superfactorial (r + 1) ∣
            ∏ j ∈ Finset.Ico 1 (r + 2), (Nat.factorial (r + 2) + Nat.factorial j) := by
        unfold superfactorial
        rw [hset]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        have hfj : Nat.factorial j ∣ Nat.factorial (r + 2) :=
          Nat.factorial_dvd_factorial (by omega)
        exact dvd_add hfj (dvd_refl _)
      exact dvd_trans hdvd_inner hdvd_outer

end OMA.P_oeis_a203510

theorem OMA.solution : type_of% @OMA.S_oeis_a203510.main :=
  OMA.P_oeis_a203510.prove_main
