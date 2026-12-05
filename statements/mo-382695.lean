import Mathlib

open scoped BigOperators Topology

namespace OMA.S_mo_382695

noncomputable def H {S : Type*} [Fintype S]
    (α : ℝ) (r : S → ℝ) (Q : S → S → ℝ) (v : S → ℝ) : S → ℝ :=
  fun s => r s + α * ∑ s', Q s s' * v s'

noncomputable def Ht {S : Type*} [Fintype S]
    (α : ℝ) (r : ℕ → S → ℝ) (Q : ℕ → S → S → ℝ) (t : ℕ) (v : S → ℝ) : S → ℝ :=
  fun s => r t s + α * ∑ s', Q t s s' * v s'

noncomputable def finiteHorizonFrom {S : Type*} [Fintype S]
    (α : ℝ) (r : ℕ → S → ℝ) (Q : ℕ → S → S → ℝ) (start : ℕ) :
    ℕ → (S → ℝ) → (S → ℝ)
  | 0, v => v
  | N + 1, v => Ht α r Q start (finiteHorizonFrom α r Q (start + 1) N v)

noncomputable def finiteHorizon {S : Type*} [Fintype S]
    (α : ℝ) (r : ℕ → S → ℝ) (Q : ℕ → S → S → ℝ) (N : ℕ) (v : S → ℝ) : S → ℝ :=
  finiteHorizonFrom α r Q 0 N v

theorem main :
    ∀ (S : Type*) [Fintype S] [Nonempty S]
      (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
      (r : ℕ → S → ℝ) (Q : ℕ → S → S → ℝ)
      (hQ0 : ∀ t s s', 0 ≤ Q t s s')
      (hQ1 : ∀ t s, ∑ s', Q t s s' ≤ 1)
      (hr : ∃ B : ℝ, ∀ t s, |r t s| ≤ B)
      (v : S → ℝ),
      (∃ V : S → ℝ,
        Filter.Tendsto (fun N => finiteHorizon α r Q N v) Filter.atTop (𝓝 V) ∧
        ∀ w : S → ℝ,
          Filter.Tendsto (fun N => finiteHorizon α r Q N w) Filter.atTop (𝓝 V)) ∧
      (∀ (r0 : S → ℝ) (Q0 : S → S → ℝ),
        (∀ s s', 0 ≤ Q0 s s') →
        (∀ s, ∑ s', Q0 s s' ≤ 1) →
        ∃! V : S → ℝ, H α r0 Q0 V = V) := by
  sorry

end OMA.S_mo_382695
