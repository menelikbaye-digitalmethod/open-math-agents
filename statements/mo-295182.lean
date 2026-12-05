import Mathlib

/-!
# The first homotopic Baire class

Source: https://mathoverflow.net/questions/295182

Since the homotopic first Baire class is contained in the first Baire
class, inequivalence is witnessed by a pointwise limit of continuous
maps that admits no continuous interpolation of the kind in the source.
-/

namespace OMA.S_mo_295182

open Filter

theorem main :
    ∃ X Y : Set (EuclideanSpace ℝ (Fin 2)),
      IsPathConnected X ∧ IsPathConnected Y ∧
      ∃ f : X → Y,
        (∃ F : ℕ → C(X, Y), ∀ x : X,
          Tendsto (fun n => F n x) atTop (nhds (f x))) ∧
        ¬ ∃ H : C(X × NNReal, Y), ∀ x : X,
          Tendsto (fun n : ℕ => H (x, (n : NNReal))) atTop (nhds (f x)) := by
  sorry

end OMA.S_mo_295182
