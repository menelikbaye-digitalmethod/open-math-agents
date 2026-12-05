import Mathlib

/-!
# Basic defect estimates for quasimorphisms: products and commutators

Source: https://arxiv.org/abs/2002.10323, Lemma 2.13, Lemma 2.17 and Corollary 2.18
(Francesco Fournier-Facio, "Infinite sums of Brooks quasimorphisms and cup products in bounded
cohomology")

For a map φ from a group G to the reals, the defect D(φ) is the supremum over all g, h of
|φ(g) + φ(h) - φ(gh)|, and φ is a quasimorphism when this supremum is finite (Definition 2.9).
The map φ is alternating when φ(g⁻¹) = -φ(g) for all g (Definition 2.14). For a quasimorphism φ:

* (Lemma 2.13) for g_1, ..., g_n in G, |φ(g_1) + ... + φ(g_n) - φ(g_1 ⋯ g_n)| ≤ (n - 1) D(φ);
* (Lemma 2.17) if φ is alternating then |φ([g, h])| ≤ 3 D(φ) for all g, h;
* (Corollary 2.18) in general |φ([g, h])| ≤ 4 D(φ) for all g, h.

The three results are stated as one conjunction.

Modelling notes. The defect is the real supremum `⨆` over pairs, and being a quasimorphism is
boundedness above of the family it is taken over, so the supremum is the genuine one. In Lemma 2.13
the tuple g_1, ..., g_n is a nonempty list (n ≥ 1, as the bound (n - 1) D(φ) requires). The paper
writes the two commutator bounds without absolute value, but its proofs bound the absolute value,
which is what is stated here. The commutator is written out as g h g⁻¹ h⁻¹; since the bounds
hold for all g and h, the other convention g⁻¹ h⁻¹ g h gives the same statement. These are
preliminary results of the paper; its main theorems and open questions on cup products in bounded
cohomology are not what is stated here.
-/

namespace OMA.S_arxiv_2002_10323

/-- The defect of a map `φ : G → ℝ`: the supremum of `|φ g + φ h - φ (g * h)|` over all `g`, `h`. -/
noncomputable def defect {G : Type*} [Group G] (φ : G → ℝ) : ℝ :=
  ⨆ p : G × G, |φ p.1 + φ p.2 - φ (p.1 * p.2)|

/-- `φ` is a quasimorphism when its defect is finite, i.e. the family defining it is bounded. -/
def IsQuasimorphism {G : Type*} [Group G] (φ : G → ℝ) : Prop :=
  BddAbove (Set.range fun p : G × G => |φ p.1 + φ p.2 - φ (p.1 * p.2)|)

/-- `φ` is alternating when `φ g⁻¹ = -φ g` for every `g`. -/
def IsAlternating {G : Type*} [Group G] (φ : G → ℝ) : Prop :=
  ∀ g : G, φ g⁻¹ = -φ g

theorem main : ∀ (G : Type*) [Group G] (φ : G → ℝ), IsQuasimorphism φ →
    (∀ l : List G, l ≠ [] →
      |(l.map φ).sum - φ l.prod| ≤ ((l.length : ℝ) - 1) * defect φ) ∧
    (IsAlternating φ → ∀ g h : G, |φ (g * h * g⁻¹ * h⁻¹)| ≤ 3 * defect φ) ∧
    (∀ g h : G, |φ (g * h * g⁻¹ * h⁻¹)| ≤ 4 * defect φ) := by
  sorry

end OMA.S_arxiv_2002_10323
