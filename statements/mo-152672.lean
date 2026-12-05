import Mathlib

/-!
# Property of local Sobolev space

Source: https://mathoverflow.net/questions/152672

The question recalls the local Sobolev space `W^{k,p}_{loc}(Ω)` on an open subset `Ω ⊆ ℝ^d` and
asks whether for every `u ∈ W^{k,p}_{loc}(Ω)` there exists a sequence `{u_n}` in `C^∞(Ω)` such
that `u_n → u` in `W^{k,p}(V)` for every compact `V ⊆ Ω`.

Answer stated here: yes (for `1 ≤ p < ∞`, matching the range where `C^∞(Ω)` is dense in
`W^{k,p}(Ω)`). In fact, there exists a sequence `u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ` of
globally smooth (`C^∞`) functions such that for every compact `V ⊆ Ω` and every multi-index `α`
with `∑ i, α i ≤ k`, `eLpNorm (partialIter α (u_seq n) - D α) p (volume.restrict V) → 0` as
`n → ∞`.

There were two posted answers (neither accepted) and no comments when read on 2026-11-30 UTC:
Dominik (2013-12-23) suggested standard mollifiers, and smyrlis (2013-12-23) sketched using a
compact exhaustion of `Ω` together with mollification and a diagonal argument. The formalization
and proof here follow the compact-exhaustion plus local mollification strategy.

Reading choices:
* `E := EuclideanSpace ℝ (Fin d)` equipped with Lebesgue measure `volume`.
* `partialDeriv i f x := fderiv ℝ f x (EuclideanSpace.single i 1)` is the `i`-th partial
  derivative, and `partialIter α f` iterates `partialDeriv i` `α i` times over `i : Fin d`.
* `HasWeakPartial Ω u g α` is the standard distributional identity
  `∫ x, g x * φ x = (-1) ^ (∑ i, α i) * ∫ x, u x * partialIter α φ x` for all test functions
  `φ ∈ C_c^∞(Ω)` (`ContDiff ℝ ∞ φ`, `HasCompactSupport φ`, `tsupport φ ⊆ Ω`).
* `InWkpLoc Ω k p u D` packages `u` together with its family of weak partial derivatives `D α`
  for `∑ i, α i ≤ k` (with `D 0 = u`), each belonging to `L^p(V)` on every compact `V ⊆ Ω`.
* `1 ≤ p` and `p ≠ ⊤` are assumed (the standard range `1 ≤ p < ∞` for smooth density in Sobolev
  spaces).
-/

namespace OMA.S_mo_152672

open MeasureTheory
open scoped ENNReal ContDiff

/-- Partial derivative of `f : EuclideanSpace ℝ (Fin d) → ℝ` along the `i`-th standard basis
vector `EuclideanSpace.single i 1`. -/
noncomputable def partialDeriv {d : ℕ} (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ))

/-- Iterated partial derivative `∂^α f` for a multi-index `α : Fin d → ℕ`, applying
`partialDeriv i` `α i` times for each coordinate `i : Fin d`. -/
noncomputable def partialIter {d : ℕ} (α : Fin d → ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  (List.finRange d).foldr (fun i g => (partialDeriv i)^[α i] g) f

/-- `g` is the weak `α`-th partial derivative of `u` on `Ω`: integration by parts holds against
every smooth compactly supported test function `φ` with `tsupport φ ⊆ Ω`. -/
def HasWeakPartial {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u g : EuclideanSpace ℝ (Fin d) → ℝ) (α : Fin d → ℕ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x, g x * φ x = (-1 : ℝ) ^ (∑ i : Fin d, α i) * ∫ x, u x * partialIter α φ x

/-- `u` belongs to the local Sobolev space `W^{k,p}_{loc}(Ω)` with weak derivatives `D`:
`D 0 = u`, and for every multi-index `α` with `∑ i, α i ≤ k`, `D α` is the weak `α`-th partial
derivative of `u` on `Ω` and lies in `L^p(V)` for every compact `V ⊆ Ω`. -/
def InWkpLoc {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (p : ℝ≥0∞)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  D 0 = u ∧
  ∀ α : Fin d → ℕ, ∑ i : Fin d, α i ≤ k →
    HasWeakPartial Ω u (D α) α ∧
    ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
      MemLp (D α) p (volume.restrict V)

theorem main :
    ∀ (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞),
      IsOpen Ω → 1 ≤ p → p ≠ ⊤ →
      ∀ (u : EuclideanSpace ℝ (Fin d) → ℝ)
        (D : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℝ),
        InWkpLoc Ω k p u D →
        ∃ u_seq : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ n, ContDiff ℝ ∞ (u_seq n)) ∧
          ∀ V : Set (EuclideanSpace ℝ (Fin d)), IsCompact V → V ⊆ Ω →
            ∀ α : Fin d → ℕ, ∑ i : Fin d, α i ≤ k →
              Filter.Tendsto
                (fun n => eLpNorm (fun x => partialIter α (u_seq n) x - D α x) p
                  (volume.restrict V))
                Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_152672
