import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Convex.Basic

/-!
# Unbounded convex domains not biholomorphic to bounded convex domains

Source: Speedy, https://mathoverflow.net/questions/43880 (27 October 2010).
Credit: @DanielSiwecki

The question asks if every unbounded Kobayashi-hyperbolic convex domain
in complex dimension greater than one is biholomorphic to a bounded
convex domain. The answer is negative: Andrew Zimmer, "Kobayashi
hyperbolic convex domains not biholomorphic to bounded convex domains",
https://arxiv.org/abs/2006.07939, Corollary 1.2, supplies counterexamples
using tube domains over bounded strongly convex real domains.

For convex domains, Kobayashi hyperbolicity is equivalent to containing
no complex affine line (Barth, Convex domains and Kobayashi hyperbolicity,
Proc. Amer. Math. Soc. 79 (1980), 556-558). We use this equivalent
condition, avoiding a separate development of the Kobayashi distance.
Convexity is over the real scalars. Biholomorphisms are represented as
ambient functions with holomorphicity, range and inverse conditions
restricted to their respective domains. The statement formalizes the
known negative answer, not a new proof of Zimmer's result.
-/

namespace OMA.S_mo_43880

abbrev CSpace (n : Nat) := Fin n -> Complex

def convexDomain (n : Nat) (D : Set (CSpace n)) : Prop :=
  D.Nonempty /\ IsOpen D /\ Convex Real D

def noComplexLine (n : Nat) (D : Set (CSpace n)) : Prop :=
  forall a v : CSpace n,
    (forall c : Complex, a + c • v ∈ D) -> v = 0

def biholomorphic (n : Nat) (D E : Set (CSpace n)) : Prop :=
  exists F G : CSpace n -> CSpace n,
    DifferentiableOn Complex F D /\ DifferentiableOn Complex G E /\
    Set.MapsTo F D E /\ Set.MapsTo G E D /\
    (forall z : CSpace n, z ∈ D -> G (F z) = z) /\
    (forall w : CSpace n, w ∈ E -> F (G w) = w)

theorem main : exists (n : Nat) (D : Set (CSpace n)),
    1 < n /\ convexDomain n D /\ Not (Bornology.IsBounded D) /\
    noComplexLine n D /\
    Not (exists E : Set (CSpace n), convexDomain n E /\
      Bornology.IsBounded E /\ biholomorphic n D E) := by
  sorry

end OMA.S_mo_43880