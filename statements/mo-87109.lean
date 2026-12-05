import Mathlib

/-!
# Recurrence for sets of finite measure on infinite measure space

Source: https://mathoverflow.net/questions/87109

The question states a claim and asks for it to be checked: 'Given an infinite measure space
$\left( X,\mathcal B, \mu\right)$ and an ergodic, invertible, measure preserving and conservative
transformation $T$. Let $n_i \in \mathbb Z, i \in \mathbb N$ and $W\in \mathcal B$ be an
exhaustive weakly wandering sequence. Then for any measurable set $A$ of finite measure, almost
every $x \in A, T^{n_i - n_k}x \in A$ finitely many times (where $k$ is chosen such that
$x \in T^{n_k}W$, and $n_i > n_k$).'

Answer stated here: yes, the claim holds.

Reading. The measure space is infinite (`μ Set.univ = ⊤`). T is a bijection of X
(`Equiv.Perm X`) that is measurable with measurable inverse, preserves μ, and is ergodic and
conservative (Mathlib's `Ergodic` and `MeasureTheory.Conservative`); integer powers are taken in
the group of bijections. As the question's own text spells out, an exhaustive weakly wandering
sequence means that the sets $T^{n_i}W$ (the images `(T ^ n i) '' W`) are pairwise disjoint for
i ≠ j and cover X. The conclusion: for μ-almost every x, if x ∈ A and x ∈ T^{n_k} W, then only
finitely many indices i have n_i > n_k and T^{n_i - n_k} x ∈ A.

Asks left out: none (the rest of the post is the asker's proof attempt).

The question had no accepted answer when read on 2026-11-29 UTC (one unaccepted answer points to
a reference). The answer and the proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_87109

open MeasureTheory

theorem main : ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X), μ Set.univ = ⊤ →
    ∀ (T : Equiv.Perm X), MeasurePreserving (fun x : X => T x) μ μ →
    Measurable (fun x : X => T.symm x) → Ergodic (fun x : X => T x) μ →
    Conservative (fun x : X => T x) μ →
    ∀ (n : ℕ → ℤ) (W : Set X), MeasurableSet W →
    (∀ i j : ℕ, i ≠ j → Disjoint ((T ^ (n i)) '' W) ((T ^ (n j)) '' W)) →
    (⋃ i : ℕ, (T ^ (n i)) '' W) = Set.univ →
    ∀ A : Set X, MeasurableSet A → μ A < ⊤ →
    ∀ᵐ x ∂μ, x ∈ A → ∀ k : ℕ, x ∈ (T ^ (n k)) '' W →
      {i : ℕ | n k < n i ∧ (T ^ (n i - n k)) x ∈ A}.Finite := by
  sorry

end OMA.S_mo_87109
