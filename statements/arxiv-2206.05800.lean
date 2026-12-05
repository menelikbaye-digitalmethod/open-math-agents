import Mathlib

/-!
# Common graphs with arbitrary chromatic number

Source: https://arxiv.org/abs/2206.05800 (Daniel Kráľ, Jan Volec, Fan Wei, 2022; Compositio Math.
2024), abstract.

Abstract of the source (excerpt): A classification of graphs whose number of monochromatic copies
is minimized by the random 2-edge-coloring, which are referred to as common graphs, remains a
challenging open problem. [...] While examples of 3-chromatic common graphs were known for a long
time, the existence of a 4-chromatic common graph was open until 2012, and no common graph with a
larger chromatic number is known. We construct connected k-chromatic common graphs for every k.
This answers a question posed by Hatami, Hladký, Král', Norine and Razborov.

`main` states the answer to that question proved in the source: common graphs have unbounded
chromatic number, that is, for every `C` there is a common graph with chromatic number greater
than `C`. (Connectedness and the exact value `k` of the source are not part of `main`.)

Conventions:
* Graphs `H` are finite simple graphs. Following Hatami, Hladký, Král', Norine and Razborov, `H` is
  common iff `t(H, W) + t(H, 1 - W) ≥ 2 ^ (1 - e(H))` for every graphon `W`, where `t` is the
  homomorphism density. Step graphons are dense in the cut norm and `t(H, ·)` is cut-norm
  continuous, so it is equivalent to ask this for step graphons only: symmetric matrices
  `W : Fin n → Fin n → [0,1]` (any `n ≥ 1`, diagonal entries allowed), with
  `t(H, W) = n ^ (-v(H)) ∑_{φ : V(H) → Fin n} ∏_{uv ∈ E(H)} W (φ u) (φ v)`.
* These are the definitions of the merged statement `opg-chromatic-number-of-common-graphs`
  (credit @Dugongue), whose question is the one the source answers.
-/

namespace OMA.S_arxiv_2206_05800

/-- A step graphon with `n` steps: a symmetric `[0,1]`-valued matrix. -/
structure StepGraphon (n : ℕ) where
  W : Fin n → Fin n → ℝ
  symm : ∀ i j, W i j = W j i
  nonneg : ∀ i j, 0 ≤ W i j
  le_one : ∀ i j, W i j ≤ 1

/-- The complementary step graphon `1 - W`. -/
def StepGraphon.compl {n : ℕ} (W : StepGraphon n) : StepGraphon n where
  W i j := 1 - W.W i j
  symm i j := by rw [W.symm]
  nonneg i j := by linarith [W.le_one i j]
  le_one i j := by linarith [W.nonneg i j]

/-- The homomorphism density `t(H, W)`. -/
noncomputable def homDensity {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {n : ℕ} (W : StepGraphon n) : ℝ :=
  (∑ φ : V → Fin n, ∏ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun a b => W.W (φ a) (φ b), fun a b => W.symm (φ a) (φ b)⟩ e) /
    (n : ℝ) ^ Fintype.card V

/-- `H` is common. -/
def IsCommon {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    Prop :=
  ∀ (n : ℕ) (W : StepGraphon n), 0 < n →
    (2 : ℝ) ^ (1 - (H.edgeFinset.card : ℤ)) ≤ homDensity H W + homDensity H W.compl

/-- The source: common graphs have unbounded chromatic number. -/
theorem main : ∀ C : ℕ, ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V)
    (_ : DecidableRel H.Adj), IsCommon H ∧ (C : ℕ∞) < H.chromaticNumber := by
  sorry

end OMA.S_arxiv_2206_05800
