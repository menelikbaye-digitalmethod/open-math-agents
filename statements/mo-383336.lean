import Mathlib

/-!
# Concatenation of two radical ideals is radical

Source: https://mathoverflow.net/questions/383336 (atenao, 7 February 2021)
Credit: @sobrien032

Question: “Is it possible that this concatenated ideal is not radical in
$\mathbb{C}[x_1,x_2,\cdots, x_m, y_1,y_2,\cdots, y_n]$?”

`main` states that there exist two radical ideals with a nonradical concatenation.

Conventions:
* The input rings are multivariable polynomial rings over `ℂ` with variables indexed by
  `Fin m` and `Fin n`. The joint ring uses `Fin m ⊕ Fin n` to keep the two blocks disjoint.
* The indexed families `f` and `g` represent the given generators. The input ideals are
  their spans. `MvPolynomial.rename` along `Sum.inl` and `Sum.inr` embeds the generators
  into the joint ring, and the concatenated ideal is the span of their union.
* All four sizes are natural numbers. Empty blocks, empty or repeated generators, and the
  unit ideal are allowed. Radicality is Mathlib's `Ideal.IsRadical`.
* The Noetherianity parenthetical justifies choosing finite generators and does not ask
  for a separate assertion.
-/

namespace OMA.S_mo_383336

/-- Can the concatenation of two radical ideals fail to be radical? -/
theorem main :
    ∃ (m n k r : ℕ)
      (f : Fin k → MvPolynomial (Fin m) ℂ) (g : Fin r → MvPolynomial (Fin n) ℂ),
      (Ideal.span (Set.range f)).IsRadical ∧
      (Ideal.span (Set.range g)).IsRadical ∧
      ¬ (Ideal.span
        (Set.range (fun i =>
          MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Fin n) (f i)) ∪
         Set.range (fun j =>
          MvPolynomial.rename (Sum.inr : Fin n → Fin m ⊕ Fin n) (g j)))).IsRadical := by
  sorry

end OMA.S_mo_383336
