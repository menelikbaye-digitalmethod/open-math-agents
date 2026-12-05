import Mathlib

/-!
# Irreducibility of the first cohomology local system over the full-level modular curve

Source: https://mathoverflow.net/questions/66958

For each integer level (N ge 3), let (f:E	o Y(N)) be the universal elliptic curve
over the complex modular curve for (Gamma(N)). The question asks whether
(R^1 f_* mathbb Q) is irreducible. The theorem states that it is.

Formalization notes:
* Use the monodromy description of the local system on
  (Y(N)=Gamma(N)ackslashmathbb H). On the simply connected upper half plane the
  homology of the fiber at (	au) has the ordered period basis ((	au,1)).
  If (gamma) has entries (a,b,c,d) and sends (	au) to (	au'), its map of
  fibers sends (z) to (z/(c	au+d)). The identities
  (	au/(c	au+d)=d	au'-b) and (1/(c	au+d)=a-c	au') make the homology
  transport matrix the inverse transpose of (gamma).
* The induced transport on rational first cohomology is therefore multiplication by
  (gamma) on rational column vectors. A sub-local system corresponds to a rational
  subspace stable under every such matrix. Irreducibility says that the only such
  subspaces are zero and the whole space.
-/

namespace OMA.S_mo_66958

open scoped MatrixGroups

theorem main : ∀ (N : ℕ), 3 ≤ N →
    ∀ W : Submodule ℚ (Fin 2 → ℚ),
      (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma N →
        ∀ v ∈ W, (γ.val.map (Int.castRingHom ℚ)).mulVec v ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
  sorry

end OMA.S_mo_66958
