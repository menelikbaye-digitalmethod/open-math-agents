import Mathlib

/-! # Weil cohomology theories "genuinely" of positive characteristic
https://mathoverflow.net/questions/332222

A necessary fragment of the Weil axioms is formalized here: divisor cycle
classes on the projective line are additive in the integer degree, and cup
product with every positive polarization is an isomorphism in dimension one.
These conditions already force characteristic zero.
-/
namespace OMA.S_mo_332222

theorem main : ∀ (K : Type*) [Field K] (H2 : Type*) [AddCommGroup H2] [Module K H2]
    (cl : ℤ →+ H2),
    (∀ d : ℕ, 0 < d → Function.Bijective (fun a : K => a • cl (d : ℤ))) →
    ringChar K = 0 := by sorry

end OMA.S_mo_332222
