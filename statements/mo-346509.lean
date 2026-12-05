import Mathlib
/-! # Local Tamagawa numbers for algebraic surfaces
https://mathoverflow.net/questions/346509

Test the asserted local compactness on the affine plane over F₂, along the divisor t=0, for the additive group. Its completed field is F₂(s)((t)).
-/
namespace OMA.S_mo_346509
theorem main : LocallyCompactSpace (LaurentSeries (RatFunc (ZMod 2))) := by sorry
end OMA.S_mo_346509
