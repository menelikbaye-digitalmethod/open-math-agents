import Mathlib

namespace OMA.S_arxiv_2507_14009

open scoped commutatorElement

universe u

private def isRationalGroup (G : Type u) [Group G] : Prop :=
  ∀ (g : G) (n : ℕ), 0 < n → ∃! x : G, x ^ n = g

/-- A free rational group has the universal property for homomorphisms
into groups with unique positive integral roots. -/
private def isFreeRationalGroup {S G : Type u} [Group G] (ι : S → G) : Prop :=
  isRationalGroup G ∧
    ∀ (H : Type u) [Group H], isRationalGroup H → ∀ f : S → H,
      ∃! lift : G →* H, ∀ s : S, lift (ι s) = f s

/-- Ordered products of conjugates of the powered terms represent the
powered chain in the definition of commutator length. -/
private def hasCommutatorExpression {G : Type u} [Group G] {m : ℕ}
    (chain : Fin m → G) (n k : ℕ) : Prop :=
  ∃ (t : Fin m → G) (a b : Fin k → G),
    (List.ofFn fun i => t i * chain i ^ n * (t i)⁻¹).prod =
      (List.ofFn fun j => ⁅a j, b j⁆).prod

/-- Section 2 gives the stable value as an infimum. Taking the infimum
of all attainable lengths gives the same value as minimizing separately
at each power. -/
private noncomputable def stableCommutatorLength {G : Type u} [Group G] {m : ℕ}
    (chain : Fin m → G) : ℝ :=
  sInf {r : ℝ | ∃ n k : ℕ, 0 < n ∧ hasCommutatorExpression chain n k ∧
    r = (k : ℝ) / (n : ℝ)}

/-- Fournier-Facio, arXiv:2507.14009, Conjecture D
(https://arxiv.org/html/2507.14009).
Stable commutator length takes rational values on rational chains of
finite stable length. By homogeneity one can clear denominators, and
negative integral coefficients are represented by inverses using the
power relation in the homogenized chain space. The domain condition
means the chain's image in real first homology vanishes. -/
theorem main :
    ∀ (S G : Type u) [Group G], ∀ ι : S → G, isFreeRationalGroup ι →
      ∀ (m : ℕ) (chain : Fin m → G),
        (∃ n : ℕ, 0 < n ∧ (List.ofFn fun i => chain i ^ n).prod ∈ commutator G) →
        ∃ q : ℚ, stableCommutatorLength chain = (q : ℝ) := by
  sorry

end OMA.S_arxiv_2507_14009
