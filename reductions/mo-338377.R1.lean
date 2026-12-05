import OMAStatements.S_mo_338377

-- Credit: @manolosake
-- The alternating sums below are ordered finite partial sums.

namespace OMA.R_mo_338377_R1

open Filter Topology OMA.S_mo_338377

-- Nonlinear stability of the actual orbit.
def H1 : Prop := Tendsto term atTop (𝓝 0)

-- The classical alternating prime series, with the first term positive.
def H2 : Prop :=
  ∃ q : ℝ, Tendsto (fun n : ℕ =>
    ∑ i ∈ Finset.range n, (-1 : ℝ)^i * (((i+1 : ℕ) : ℝ) / Nat.nth Nat.Prime i))
    atTop (𝓝 q)

lemma ordered_telescope (n : ℕ) :
    (∑ i ∈ Finset.range n, (-1 : ℝ)^(i+1) * term i^2) =
      (-1 : ℝ)^n * term n - 1 +
      ∑ i ∈ Finset.range n, (-1 : ℝ)^i * (((i+1 : ℕ) : ℝ) / Nat.nth Nat.Prime i) := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, pow_succ, term]
    push_cast
    ring

lemma signed_zero (h : H1) (k : ℕ) :
    Tendsto (fun n : ℕ => (-1 : ℝ)^(n+k) * term n) atTop (𝓝 0) := by
  change Tendsto term atTop (𝓝 0) at h
  rw [tendsto_zero_iff_abs_tendsto_zero] at h ⊢
  simpa only [Function.comp_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_338377.main := by
  intro h ⟨q, hq⟩
  refine ⟨⟨0, signed_zero h 1⟩, q-1, ?_⟩
  simp_rw [ordered_telescope]
  have limit := ((signed_zero h 0).sub_const 1).add hq
  simpa [sub_eq_add_neg, add_comm] using limit

end OMA.R_mo_338377_R1
