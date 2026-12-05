import Mathlib

/-!
# Positivity of the three-lump KP1 denominator

John B. Little, *An algebraic-geometric construction of lump solutions of the KP1
equation*, the positivity assertion in the proof of Theorem 4 for equation (11).
https://arxiv.org/abs/2404.15200

The explicit polynomial in equation (11) is strictly positive at every real triple.
This is the denominator estimate that establishes the regularity of the KP1 field.
-/

namespace OMA.S_arxiv_2404_15200

noncomputable def tau (x y t : ℝ) : ℝ :=
  198*x + (3033/2)*x^2*t + (6615/2)*x^2*t^2 + (8883/2)*x*t^2 + 1494*x*t
  + 2592*y^2*x*t^2 + x^6 + 6561*x*t^3 + 306*x^2*y^2 + 576*y^4*t + 2970*y^2*t^2
  + 3240*x^2*t^3 + 180*x^4*t + 96*x^3*y^2 + 1080*x^3*t^2 + 741*x^3*t
  + 2592*y^2*t^3 + 1710*t*y^2 + 4860*t^4*x + 522*x*y^2 + 192*x*y^4
  + 1458*x*t^5 + 432*y^4*t^2 + 972*y^2*t^4 + 135*x^4*t^2 + 540*x^3*t^3
  + 18*x^5*t + 1215*x^2*t^4 + 48*x^2*y^4 + 12*x^4*y^2 + 864*x^2*y^2*t
  + 144*x^3*t*y^2 + 648*x^2*t^2*y^2 + 1908*x*y^2*t + 1296*x*y^2*t^3
  + 288*x*y^4*t + 729*t^6 + 64*y^6 + 405*y^2 + 2916*t^5 + 228*y^4
  + 12*x^5 + 261*x^2 + 2142*t^2 + 513/8 + (8667/2)*t^3 + (345/2)*x^3
  + (1125/2)*t + (249/4)*x^4 + (19521/4)*t^4

theorem main : ∀ x y t : ℝ, 0 < tau x y t := by
  sorry

end OMA.S_arxiv_2404_15200
