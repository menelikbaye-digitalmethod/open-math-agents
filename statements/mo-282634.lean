import Mathlib
/-! # Special fibers of parahorics
https://mathoverflow.net/questions/282634

Counterexample in split SL₂: take the standard alcove (with its closure) and its hyperspecial vertex. In coordinates the Iwahori model has equation `ad - πbc = 1` and the map to the vertex model sends the coordinates to the matrix `[a,b;πc,d]`. Below we specialize π to zero. The Iwahori reductive projection is its diagonal torus coordinate: its kernel is the vector group with coordinates b,c (multiplication adds them at a=d=1). The vertex fiber SL₂ is already reductive. Descent even as a function on residue-field points is necessary for an induced injective morphism.
-/
namespace OMA.S_mo_282634
structure Alcove (k : Type*) [Field k] where
  a : k
  b : k
  c : k
  d : k
  det_one : a * d = 1

def torus {k : Type*} [Field k] (x : Alcove k) : kˣ :=
  ⟨x.a, x.d, x.det_one, mul_comm x.a x.d ▸ x.det_one⟩

def vertex {k : Type*} [Field k] (x : Alcove k) : Matrix.SpecialLinearGroup (Fin 2) k :=
  ⟨!![x.a, x.b; 0, x.d], by simpa [Matrix.det_fin_two] using x.det_one⟩

theorem main : ∀ (k : Type*) [Field k], ¬ ∃ f : kˣ → Matrix.SpecialLinearGroup (Fin 2) k,
    ∀ x : Alcove k, f (torus x) = vertex x := by sorry
end OMA.S_mo_282634
