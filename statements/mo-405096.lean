import Mathlib

/-!
# A nonzero codifferential with vanishing trace contraction

Source: https://mathoverflow.net/questions/405096
Credit: @marcusbuffett

The question asks for a smooth map from real three-space to itself for which
the trace of the tensor product of its differential and the codifferential of
its exterior-square differential vanishes, while the codifferential does not
vanish identically. We write both tensors in standard Euclidean coordinates
and use the sign convention for the codifferential in the source's expansion.
-/

namespace OMA.S_mo_405096

abbrev R3 := Fin 3 → ℝ

noncomputable def partialDeriv (i : Fin 3) (g : R3 → ℝ) (x : R3) : ℝ :=
  deriv (fun t => g (Function.update x i t)) (x i)

noncomputable def wedgeEntry (f : R3 → R3) (a b i j : Fin 3) (x : R3) : ℝ :=
  partialDeriv i (fun y => f y a) x * partialDeriv j (fun y => f y b) x -
  partialDeriv j (fun y => f y a) x * partialDeriv i (fun y => f y b) x

noncomputable def codiff (f : R3 → R3) (a b j : Fin 3) (x : R3) : ℝ :=
  ∑ i : Fin 3, partialDeriv i (wedgeEntry f a b i j) x

theorem main : ∃ f : R3 → R3, ContDiff ℝ ⊤ f ∧
    (∀ (x : R3) (c a b : Fin 3),
      (∑ j : Fin 3, partialDeriv j (fun y => f y c) x * codiff f a b j x) = 0) ∧
    (∃ (x : R3) (a b j : Fin 3), codiff f a b j x ≠ 0) := by sorry

end OMA.S_mo_405096
