import Mathlib

/-!
# Energy cutoff and rescaling of the Mott threshold graph

Alessandra Faggionato, *Mott's law for the v.r.h. random resistor network and for
Mott's random walk*, Lemma 10.1(i)–(ii). https://arxiv.org/abs/2301.06318

An edge in the threshold graph joins two distinct sites whose spatial distance plus the
energy penalty is at most the threshold. Sites above the energy cutoff are isolated.
On the retained sites, dividing positions by the threshold and multiplying marks by the
inverse temperature divided by the threshold gives exactly the unit-parameter graph.
The vertex indices label the same sites before and after this relabeling.
-/

namespace OMA.S_arxiv_2301_06318

def adjacent {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d)) (E : V → ℝ)
    (ζ β : ℝ) (u v : V) : Prop :=
  u ≠ v ∧ dist (x u) (x v) + β * (|E u| + |E v| + |E u - E v|) ≤ ζ

theorem main : ∀ {V : Type*} {d : ℕ} (x : V → EuclideanSpace ℝ (Fin d))
    (_distinctSites : Function.Injective x) (E : V → ℝ)
    {ζ β : ℝ} (hζ : 0 < ζ) (hβ : 0 < β),
    (∀ u v, adjacent x E ζ β u v → |E u| ≤ ζ / β ∧ |E v| ≤ ζ / β) ∧
    (∀ u v, |E u| ≤ ζ / β → |E v| ≤ ζ / β →
      (adjacent x E ζ β u v ↔
        adjacent (fun w => ζ⁻¹ • x w) (fun w => β * E w / ζ) 1 1 u v)) := by
  sorry

end OMA.S_arxiv_2301_06318
