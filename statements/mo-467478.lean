import Mathlib
/-! # Classifying stack for finite flat group scheme
Source: https://mathoverflow.net/questions/467478

The erroneous inference is that a smooth object has smooth diagonal.
Already the affine line is a counterexample. In coordinates its diagonal
is k[u][v] → k[u], v ↦ u. We state the counterexample over every
algebraically closed field (in fact it works over any field).
-/
namespace OMA.S_mo_467478
 theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k],
    Algebra.Smooth k (Polynomial k) ∧
    ¬ (Polynomial.evalRingHom (Polynomial.X : Polynomial k)).Smooth := by sorry
end OMA.S_mo_467478
