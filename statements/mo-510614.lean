import Mathlib

/-!
# Smallest possible first value of a longest increasing subsequence

Source: https://mathoverflow.net/questions/510614
Credit: @petepp2

For a uniformly random permutation `π ∈ Sₙ` with longest increasing subsequence length `L(π)`, let
`Mₙ` be the smallest possible first value `π_{i₁}` among all longest increasing subsequences
`π_{i₁} < ⋯ < π_{i_{L(π)}}`. The question asks for the order of `E[Mₙ]`, in particular whether
`E[Mₙ] ∼ c √n` for some constant `c ∈ (0, ∞)`.

We state that such a constant exists. Permutations act on `Fin n`, values are shifted to
`1, …, n`; an increasing subsequence is a set `S` of positions on which `π` is increasing, and its
first value is `π (min S) + 1`.
-/

namespace OMA.S_mo_510614

/-- `π` is increasing on the set of positions `S`. -/
def IsInc {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j

/-- The length of a longest increasing subsequence. -/
noncomputable def lis {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  sSup {k | ∃ S, IsInc π S ∧ S.card = k}

/-- `M(π)`: the smallest first value of a longest increasing subsequence (values in `1, …, n`). -/
noncomputable def firstMin {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  sInf {v | ∃ S : Finset (Fin n), ∃ h : S.Nonempty, IsInc π S ∧ S.card = lis π ∧
    v = (π (S.min' h) : ℕ) + 1}

/-- `E[Mₙ]` for a uniformly random permutation of `Fin n`. -/
noncomputable def expected (n : ℕ) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), (firstMin π : ℝ)) / n.factorial

/-- MathOverflow 510614: `E[Mₙ] ∼ c √n` for some constant `c > 0`. -/
theorem main : ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun n : ℕ => expected n / Real.sqrt n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_mo_510614
