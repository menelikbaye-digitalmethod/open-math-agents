import Mathlib

/-! # Metropolis-Hastings in mini-batch setting
Source: https://mathoverflow.net/questions/473961

There are two distinct settings. At fixed parameters, sampling an EBM uses
energy differences, not a pass over training examples. For a target that
actually is a product of data factors (e.g. a posterior), ordinary MH uses
the full product; naive subsampling can bias it. The assertions below
separate these settings. They concern invariant distributions, not exact
independent sampling after one step or convergence rates.
-/
namespace OMA.S_mo_473961

/-- Incoming unnormalized mass, including holding on rejection. -/
noncomputable def step {S : Type*} [Fintype S] (w : S → ℝ)
    (q a : S → S → ℝ) (y : S) : ℝ :=
  (∑ x, w x * q x y * a x y) + w y * (1 - ∑ z, q y z * a y z)

noncomputable def accept (f b : ℝ) : ℝ := if f = 0 then 0 else min 1 (b / f)

/-- Fixed-energy EBM MH needs only energy differences and proposal ratios.
For genuinely data-factorized targets, a proper batch does not determine
the full MH acceptance, and rescaled singleton batching can destroy
invariance. Exact factorwise acceptance is a different, valid rule for
symmetric proposals. -/
theorem main :
    (∀ (S : Type) [Fintype S] (E : S → ℝ) (q : S → S → ℝ),
      (∀ x y, 0 < q x y) → (∀ x, ∑ y, q x y = 1) →
      ∀ y, step (fun x => Real.exp (-E x)) q
        (fun x z => min 1 (Real.exp (E x - E z) * q z x / q x z)) y =
          Real.exp (-E y)) ∧
    (∀ (D : Type) [Fintype D] (batch : Finset D), batch ⊂ Finset.univ →
      ∃ r s : D → ℝ, (∀ i, 0 < r i ∧ 0 < s i) ∧ (∀ i ∈ batch, r i = s i) ∧
        min 1 (∏ i, r i) ≠ min 1 (∏ i, s i)) ∧
    (∀ (S D : Type) [Fintype S] [Fintype D]
      (l : D → S → ℝ), (∀ i x, 0 < l i x) →
      ∀ (q : S → S → ℝ), (∀ x y, 0 ≤ q x y) → (∀ x, ∑ y, q x y = 1) →
      let w := fun x => ∏ i, l i x
      ∀ y, step w q (fun x z => accept (w x * q x z) (w z * q z x)) y = w y) ∧
    (∃ (l : Fin 3 → Bool → ℝ), (∀ i x, 0 < l i x) ∧
      (∏ i, l i false) = (∏ i, l i true) ∧
      let q : Bool → Bool → ℝ := fun x y => if x = y then 0 else 1
      let a : Bool → Bool → ℝ := fun x y =>
        (∑ i, min 1 ((l i y / l i x) ^ 3)) / 3
      step (fun x => ∏ i, l i x) q a false ≠ ∏ i, l i false) ∧
    (∀ (S D : Type) [Fintype S] [Fintype D]
      (l : D → S → ℝ), (∀ i x, 0 < l i x) →
      ∀ (q : S → S → ℝ), (∀ x y, 0 ≤ q x y) → (∀ x, ∑ y, q x y = 1) →
      (∀ x y, q x y = q y x) →
      let w := fun x => ∏ i, l i x
      ∀ y, step w q (fun x z => ∏ i, min 1 (l i z / l i x)) y = w y) := by
  sorry

end OMA.S_mo_473961
