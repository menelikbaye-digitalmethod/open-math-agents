import Mathlib

namespace OMA.S_mo_34949

def HypercubeEdge {n : ℕ} (x y : Fin n → Bool) : Prop :=
  ∃ i : Fin n, x i = false ∧ y = Function.update x i true

def hweight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

theorem main :
    ¬ ∃ n : ℕ, ∃ f : Fin 3 → (Fin n → Bool),
      HypercubeEdge (f 0) (f 1) ∧
      HypercubeEdge (f 1) (f 2) ∧
      HypercubeEdge (f 0) (f 2) := by
  sorry

end OMA.S_mo_34949
