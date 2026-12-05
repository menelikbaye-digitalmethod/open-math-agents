import Mathlib
/-! # Classes which interpret any structure
https://mathoverflow.net/questions/67360

This is a formal counterexample to reusing one tag count for all relation
symbols.  A two-element structure has two named unary predicates, each true
of one of the two elements.  Its graph coding has one component for each
predicate: a point node, a symbol node, an incidence edge, five pendant tags
on the point, and six pendant tags on the symbol.  The two symbol gadgets
therefore have the same six-tag shape. -/
namespace OMA.S_mo_67360
inductive Role where
  | point | symbol | incidence | dataTag (k : Fin 5) | symbolTag (k : Fin 6)
  deriving DecidableEq

def link : Role → Role → Prop
  | .point, .dataTag _ | .symbol, .symbolTag _ | .point, .incidence | .symbol, .incidence => True
  | _, _ => False

/-- The Boolean coordinate names the component.  The incidence edge in each
component connects its data point to its predicate-symbol node. -/
def Adj (x y : Bool × Role) : Prop :=
  x.1 = y.1 ∧ (link x.2 y.2 ∨ link y.2 x.2)

inductive EdgeRel : Nat → Type where
  | edge : EdgeRel 2

def L : FirstOrder.Language := ⟨fun _ => Empty, EdgeRel⟩

instance : L.Structure (Bool × Role) where
  funMap f := nomatch f
  RelMap := fun {n} r => match n, r with | _, .edge => fun v => Adj (v 0) (v 1)

/-- If all relation symbols receive the same six-tag gadget, the two named
symbols cannot be individually recovered by a parameter-free graph formula.
Thus a graph interpretation cannot know which recovered symbol is the first
or the second named predicate. -/
theorem main : ∀ i : Bool, ¬ ∃ φ : L.Formula Unit, ∀ b : Bool,
    φ.Realize (fun _ => (b, Role.symbol)) ↔ b = i := by sorry
end OMA.S_mo_67360
