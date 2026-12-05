import Mathlib

/-! # Restriction of the local Artin map on the valuation ring of a local field
https://mathoverflow.net/questions/475414

Finite-level formulation in terms of the standard norm and reciprocity data.
`F` and `L` are the multiplicative groups of the fields. `v` and `w` are their
normalized valuations in multiplicative notation, `N` is the norm,
`r` is reciprocity, and `res` is restriction to the maximal unramified
subextension. `frob` is arithmetic Frobenius, of order `f` (the residue degree).
The norm-valuation formula and normalization of unramified reciprocity are
included as input, so no construction of local reciprocity is needed.
The valuation-ring units are `v.ker`, and inertia is `res.ker`.
-/
namespace OMA.S_mo_475414

theorem main :
    ∀ (F L G U : Type*) [CommGroup F] [CommGroup L] [Group G] [Group U]
    (v : F →* Multiplicative ℤ) (w : L →* Multiplicative ℤ)
    (N : L →* F) (r : F →* G) (res : G →* U) (frob : U) (f : ℕ),
    0 < f → Function.Surjective v → Function.Surjective w →
    Function.Surjective r → r.ker = N.range → orderOf frob = f →
    (∀ y, (v (N y)).toAdd = (f : ℤ) * (w y).toAdd) →
    (∀ x, res (r x) = frob ^ (v x).toAdd) →
    r '' (v.ker : Set F) = (res.ker : Set G) ∧
    ((res.comp r).ker : Set F) = {x : F | (f : ℤ) ∣ (v x).toAdd} ∧
    (v.ker : Set F) ⊂ ((res.comp r).ker : Set F) := by
  sorry

end OMA.S_mo_475414
