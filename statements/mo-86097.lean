import Mathlib

/-!
# Construction of reals extended to Cesàro sequences

Source: https://mathoverflow.net/questions/86097
Credit: @pankajarm

What is stated:
For rational sequences indexed by the natural numbers, define the Cesàro mean
sequence `cesaroMean a n = (∑ k < n + 1, a k) / (n + 1)` and the `ℚ`-vector
space `cesaroSpace` of rational sequences whose Cesàro means converge in `ℝ`.
We state three results settling the asker's questions:
1. Quotienting `cesaroSpace` by `cesaroZeroSubmodule` (sequences with Cesàro
   mean tending to 0) yields a `ℚ`-vector space isomorphic to `ℝ` via the
   Cesàro limit.
2. Quotienting `cesaroSpace` by `nullSeqSubmodule` (Cauchy sequences with limit
   0, the standard equivalence relation from the Cauchy construction of `ℝ`)
   gives an extension of `ℝ` via a surjective `ℚ`-linear Cesàro-limit map whose
   kernel is an uncountable `ℚ`-vector space.
3. Under the literal reading of quotienting by all Cauchy sequences of rationals
   (`cauchySubmodule`), the quotient `cesaroSpace ⧸ cauchySubmodule` is still an
   uncountable `ℚ`-vector space.

Reading choices:
- Sequences are 0-indexed (`ℕ → ℚ`) instead of 1-indexed; this shifts indices
  by 1 without affecting convergence or Cesàro limits.
- Admitting a Cesàro average is formalized as convergence of the Cesàro mean
  sequence in `ℝ` (equivalent to being a rational Cauchy sequence).
- Both readings of modulo the Cauchy sequences (modulo null sequences as in the
  posted answer and the usual construction of `ℝ`, and modulo all Cauchy
  sequences as literally phrased) are stated together.
- The equivalence of constructions of `ℝ` is stated as a `ℚ`-linear isomorphism
  induced by the Cesàro limit (since Cesàro averaging does not preserve
  pointwise multiplication).

Asks left out:
- The informal parenthetical remark on writing the Cauchy condition as a game
  and the speculative comment that the quotient is probably not Hausdorff (as
  the posted answer notes, no natural topology is specified).

How it is settled:
Proved directly: the Cesàro mean operator is a `ℚ`-linear bijection on `ℕ → ℚ`
(with inverse `b ↦ (n ↦ (n+1) b n - n b (n-1))`), giving the isomorphism with
`ℝ` and the surjection onto `ℝ`; uncountability of both the kernel modulo null
sequences and the quotient modulo all Cauchy sequences follows by embedding
`ℕ → Bool` via repeated `±1` blocks indexed by `Nat.unpair`.
-/

namespace OMA.S_mo_86097

/-- The `n`-th Cesàro mean of a 0-indexed sequence of rational numbers. -/
def cesaroMean (a : ℕ → ℚ) (n : ℕ) : ℚ :=
  (∑ k ∈ Finset.range (n + 1), a k) / (n + 1 : ℚ)

/-- The `ℚ`-vector space of rational sequences whose Cesàro means converge in `ℝ`. -/
def cesaroSpace : Submodule ℚ (ℕ → ℚ) where
  carrier := {a | ∃ L : ℝ, Filter.Tendsto (fun n => (cesaroMean a n : ℝ)) Filter.atTop (nhds L)}
  zero_mem' := by
    refine ⟨0, ?_⟩
    have h0 : (fun n => (cesaroMean (0 : ℕ → ℚ) n : ℝ)) = fun _ => (0 : ℝ) := by
      ext n
      simp [cesaroMean]
    rw [h0]
    exact tendsto_const_nhds
  add_mem' := by
    rintro a b ⟨La, ha⟩ ⟨Lb, hb⟩
    refine ⟨La + Lb, ?_⟩
    have hadd : (fun n => (cesaroMean (a + b) n : ℝ)) =
        fun n => (cesaroMean a n : ℝ) + (cesaroMean b n : ℝ) := by
      ext n
      simp [cesaroMean, Finset.sum_add_distrib, add_div]
    rw [hadd]
    exact ha.add hb
  smul_mem' := by
    rintro c a ⟨La, ha⟩
    refine ⟨(c : ℝ) * La, ?_⟩
    have hsmul : (fun n => (cesaroMean (c • a) n : ℝ)) =
        fun n => (c : ℝ) * (cesaroMean a n : ℝ) := by
      ext n
      simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]
    rw [hsmul]
    exact ha.const_mul (c : ℝ)

/-- Subspace of `cesaroSpace` consisting of sequences with Cesàro mean tending to `0`. -/
def cesaroZeroSubmodule : Submodule ℚ cesaroSpace where
  carrier := {a | Filter.Tendsto (fun n => (cesaroMean a.1 n : ℝ)) Filter.atTop (nhds 0)}
  zero_mem' := by
    show Filter.Tendsto (fun n => (cesaroMean ((0 : cesaroSpace).1) n : ℝ)) Filter.atTop (nhds 0)
    have h0 : (fun n => (cesaroMean ((0 : cesaroSpace).1) n : ℝ)) = fun _ => (0 : ℝ) := by
      ext n
      simp [cesaroMean]
    rw [h0]
    exact tendsto_const_nhds
  add_mem' := by
    intro a b ha hb
    show Filter.Tendsto (fun n => (cesaroMean (a + b).1 n : ℝ)) Filter.atTop (nhds 0)
    have hadd : (fun n => (cesaroMean (a + b).1 n : ℝ)) =
        fun n => (cesaroMean a.1 n : ℝ) + (cesaroMean b.1 n : ℝ) := by
      ext n
      simp [cesaroMean, Finset.sum_add_distrib, add_div]
    rw [hadd]
    simpa using ha.add hb
  smul_mem' := by
    intro c a ha
    show Filter.Tendsto (fun n => (cesaroMean (c • a).1 n : ℝ)) Filter.atTop (nhds 0)
    have hsmul : (fun n => (cesaroMean (c • a).1 n : ℝ)) =
        fun n => (c : ℝ) * (cesaroMean a.1 n : ℝ) := by
      ext n
      simp [cesaroMean, ← Finset.mul_sum, mul_div_assoc]
    rw [hsmul]
    simpa using ha.const_mul (c : ℝ)

/-- Subspace of `cesaroSpace` consisting of rational sequences tending to `0` in `ℝ`. -/
def nullSeqSubmodule : Submodule ℚ cesaroSpace where
  carrier := {a | Filter.Tendsto (fun n => (a.1 n : ℝ)) Filter.atTop (nhds 0)}
  zero_mem' := by
    show Filter.Tendsto (fun n => ((0 : cesaroSpace).1 n : ℝ)) Filter.atTop (nhds 0)
    simp
  add_mem' := by
    intro a b ha hb
    show Filter.Tendsto (fun n => ((a + b).1 n : ℝ)) Filter.atTop (nhds 0)
    have hadd : (fun n => ((a + b).1 n : ℝ)) = fun n => (a.1 n : ℝ) + (b.1 n : ℝ) := by
      ext n; simp
    rw [hadd]
    simpa using ha.add hb
  smul_mem' := by
    intro c a ha
    show Filter.Tendsto (fun n => ((c • a).1 n : ℝ)) Filter.atTop (nhds 0)
    have hsmul : (fun n => ((c • a).1 n : ℝ)) = fun n => (c : ℝ) * (a.1 n : ℝ) := by
      ext n; simp
    rw [hsmul]
    simpa using ha.const_mul (c : ℝ)

/-- Subspace of `cesaroSpace` consisting of convergent (i.e. Cauchy) rational sequences. -/
def cauchySubmodule : Submodule ℚ cesaroSpace where
  carrier := {a | ∃ L : ℝ, Filter.Tendsto (fun n => (a.1 n : ℝ)) Filter.atTop (nhds L)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨La, ha⟩ ⟨Lb, hb⟩
    refine ⟨La + Lb, ?_⟩
    have hadd : (fun n => ((a + b).1 n : ℝ)) = fun n => (a.1 n : ℝ) + (b.1 n : ℝ) := by
      ext n; simp
    rw [hadd]
    exact ha.add hb
  smul_mem' := by
    rintro c a ⟨La, ha⟩
    refine ⟨(c : ℝ) * La, ?_⟩
    have hsmul : (fun n => ((c • a).1 n : ℝ)) = fun n => (c : ℝ) * (a.1 n : ℝ) := by
      ext n; simp
    rw [hsmul]
    exact ha.const_mul (c : ℝ)

theorem main :
    (∃ e : (cesaroSpace ⧸ cesaroZeroSubmodule) ≃ₗ[ℚ] ℝ,
      ∀ a : cesaroSpace,
        Filter.Tendsto (fun n => (cesaroMean a.1 n : ℝ)) Filter.atTop
          (nhds (e (Submodule.Quotient.mk a)))) ∧
    (∃ f : (cesaroSpace ⧸ nullSeqSubmodule) →ₗ[ℚ] ℝ,
      Function.Surjective f ∧
      Uncountable (LinearMap.ker f) ∧
      ∀ a : cesaroSpace,
        Filter.Tendsto (fun n => (cesaroMean a.1 n : ℝ)) Filter.atTop
          (nhds (f (Submodule.Quotient.mk a)))) ∧
    Uncountable (cesaroSpace ⧸ cauchySubmodule) := by
  sorry

end OMA.S_mo_86097
