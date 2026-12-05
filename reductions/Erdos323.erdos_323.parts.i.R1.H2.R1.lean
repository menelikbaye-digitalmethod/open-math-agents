import OMAReductions.R_Erdos323_erdos_323_parts_i_R1

namespace OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1

open Filter Asymptotics
open Finset

/-! The open core states Hooley's moment bound with fibre cardinalities written
as finite-filter cardinalities; the parent's proved `fibre_card_eq` identifies
each such cardinality with the representation-set `ncard` of the step. -/

/-- Open core: the moment bound with finite-filter fibre cardinalities. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ ↦ ((∑ l ∈ Finset.Icc 1 N,
        (((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 N).filter
          (fun v => ∑ i, v i ^ k ≤ N)).filter
          (fun v => ∑ i, v i ^ k = l)).card ^ 2 : ℕ) : ℝ))
      =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ (1 + ε))

/-- Upstream-proved identification of each finite fibre with the positive-tuple
representation set. -/
def H2 : Prop :=
  ∀ k x l : ℕ, 1 ≤ k → l ≤ x →
    (((Fintype.piFinset fun _ : Fin k => Finset.Icc 1 x).filter
      (fun v => ∑ i, v i ^ k ≤ x)).filter
      (fun v => ∑ i, v i ^ k = l)).card =
    {v : Fin k → ℕ | (∀ i, 0 < v i) ∧ ∑ i, v i ^ k = l}.ncard

theorem main : H1 → H2 → OMA.R_Erdos323_erdos_323_parts_i_R1.H2 := by
  intro hcore hbridge k hk ε hε
  convert hcore k hk ε hε using 1
  ext N
  apply congrArg (fun t : ℕ => (t : ℝ))
  apply Finset.sum_congr rfl
  intro l hl
  have hlN : l ≤ N := (Finset.mem_Icc.mp hl).2
  exact (congrArg (fun t : ℕ => t ^ 2) (hbridge k N l (by omega) hlN)).symm

end OMA.R_Erdos323_erdos_323_parts_i_R1_H2_R1
