import Mathlib

/-!
# Decay of the mass at one in the binary Derrida–Retaux system

Xinxing Chen, *Infinite differentiability of the free energy for a
Derrida-Retaux system*, Lemma 4.4.
https://arxiv.org/abs/2405.09741

The binary recursion takes the positive part of the sum of two independent
copies minus one. The initial law is a Bernoulli mixture of the given
positive law and an atom at zero. For the positive law, the mass c at
two or more equals one minus the mass at one.
-/

namespace OMA.S_arxiv_2405_09741

open scoped ENNReal NNReal

noncomputable def initial (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1) : PMF ℕ :=
  let coin : PMF Bool := PMF.ofFintype (fun b => cond b p (1 - p)) (by simp [hp])
  coin.bind fun b => if b then ν else PMF.pure 0

noncomputable def binaryStep (μ : PMF ℕ) : PMF ℕ :=
  μ.bind fun x => μ.map fun y => x + y - 1

noncomputable def mass (μ : PMF ℕ) (k : ℕ) : ℝ := (μ k).toReal

noncomputable def tailMass (ν : PMF ℕ) : ℝ := (ν.toMeasure (Set.Ici 2)).toReal

theorem main :
    ∀ (ν : PMF ℕ) (p : ℝ≥0) (hp : p ≤ 1), ν 0 = 0 →
      ∀ (hc : 0 < tailMass ν) (n : ℕ),
        ⌊Real.logb (5 / 4) (1 / tailMass ν)⌋₊ + 1 ≤ n →
        mass (binaryStep^[n] (initial ν p hp)) 1 ≤ 1 / 2 := by
  sorry

end OMA.S_arxiv_2405_09741
