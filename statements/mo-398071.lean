import Mathlib

namespace OMA.S_mo_398071

/-- Source: https://mathoverflow.net/questions/398071
For U(1), identified with the complex unit circle, the character of weight m
times the character of weight n is the character of weight m+n, including
negative weights. Thus the U(1) tensor product has one constituent with
multiplicity one. Higher-dimensional decompositions are not addressed. -/
theorem main : ∀ m n : ℤ,
    (fun z : Circle => ((z^m : Circle) : ℂ) * ((z^n : Circle) : ℂ)) =
    (fun z : Circle => ((z^(m+n) : Circle) : ℂ)) := by
  sorry

end OMA.S_mo_398071