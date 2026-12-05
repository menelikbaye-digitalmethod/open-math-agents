import Mathlib

/-!
# Dedekind complete quotients of Riesz spaces

Source: https://mathoverflow.net/questions/228786
Credit: @harryxo

The question asks for a situation in which an order ideal $J$ of a Dedekind complete
Riesz space $E$ gives a Dedekind complete quotient $E/J$, in addition to the
case where $J$ is a band. Here $E$ is the space of bounded real sequences and
$J$ is the kernel of the limit along an ultrafilter extending the tail filter.

Formalization notes:
* Bounded continuous real functions on the discrete space $\mathbb N$ are precisely
  the bounded real sequences. They have the pointwise lattice order.
* Dedekind completeness is the existence of a least upper bound for each nonempty
  subset bounded above. Solidity expresses that the kernel submodule is an order ideal.
* The set of nonnegative elements in the ideal with a least upper bound outside the
  ideal witnesses failure of the band property.
* The quotient linear equivalence identifies the standard quotient order, in which
  the class of $x$ is at most the class of $y$ iff $x\le y+k$ for some $k\in J$,
  with the order on $\mathbb R$. In particular the quotient is Dedekind complete.
-/

namespace OMA.S_mo_228786

open Filter
open scoped Topology

abbrev Seq := BoundedContinuousFunction ℕ ℝ

theorem main :
    (∀ s : Set Seq, s.Nonempty → BddAbove s → ∃ a, IsLUB s a) ∧
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      ∃ L : Seq →ₗ[ℝ] ℝ,
        (∀ x : Seq, Tendsto (fun n => x n) (U : Filter ℕ) (𝓝 (L x))) ∧
        (∀ x y : Seq, |x| ≤ |y| → y ∈ LinearMap.ker L → x ∈ LinearMap.ker L) ∧
        (∃ s : Set Seq, s.Nonempty ∧
          (∀ x ∈ s, 0 ≤ x ∧ x ∈ LinearMap.ker L) ∧
          ∃ a, IsLUB s a ∧ a ∉ LinearMap.ker L) ∧
        ∃ e : (Seq ⧸ LinearMap.ker L) ≃ₗ[ℝ] ℝ,
          ∀ x y : Seq,
            e ((LinearMap.ker L).mkQ x) ≤ e ((LinearMap.ker L).mkQ y) ↔
              ∃ k ∈ LinearMap.ker L, x ≤ y + k := by
  sorry

end OMA.S_mo_228786
