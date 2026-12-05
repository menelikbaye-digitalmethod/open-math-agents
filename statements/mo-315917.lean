import Mathlib

/-!
# Generating graphs modulo local complementation
Adding a vertex to orbit representatives works because every local-complementation
sequence on the induced old vertices lifts to the extension. The formal theorem is the
lifting lemma in a labelled adjacency representation. The algorithm also uses
ordinary graph canonical labelling, described in the accompanying note.

Source: https://mathoverflow.net/questions/315917
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_315917

abbrev Adj (V : Type) := V → V → Bool

def lc {V : Type} [DecidableEq V] (v : V) (g : Adj V) : Adj V :=
  fun x y => if x ≠ y ∧ g v x = true ∧ g v y = true then !(g x y) else g x y

def applyLC {V : Type} [DecidableEq V] (g : Adj V) : List V → Adj V
  | [] => g
  | v :: vs => applyLC (lc v g) vs

def restrictAdj {U V : Type} (e : U ↪ V) (g : Adj V) : Adj U := fun x y => g (e x) (e y)

theorem main : ∀ {U V : Type} [DecidableEq U] [DecidableEq V] (e : U ↪ V) (g : Adj V) (vs : List U),
  restrictAdj e (applyLC g (vs.map e)) = applyLC (restrictAdj e g) vs := by
  sorry

end OMA.S_mo_315917
