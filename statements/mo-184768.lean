import Mathlib

/-!
# Continuous functionals on germs of continuous functions at a point

Source: https://mathoverflow.net/questions/184768
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Consider set of all germs of continuous functions at some point.
>
> Question: What are some functions (“any/nice/constructive/whatever”) from this set to R
> (reals) ? (Except evalution at point and made of it).
>
> [...] “Counter” Examples: Recent MO question shows that there are NO continuous functions on
> germs in certain topology on germs. [...]

The (only) answer begins: “First an easy observation: The closure of the ideal
`{f ∈ C(ℝ) : f = 0 near 0}` in `C(ℝ)` with respect to the compact open topology equals the
ideal `{f ∈ C(ℝ) : f(0) = 0}`. Thus, if you want your functional on the space `C_0` of germs of
continuous functions to be continuous when composed with the quotient mapping `C(ℝ) → C_0`,
then it is `f ↦ F(f(0))` for some map `F`.”

Reading choices (for the reviewer):

* The point is `0 ∈ ℝ` (any point is equivalent by translation). Continuous functions are
  `C(ℝ, ℝ)`, carrying Mathlib's default topology on `C(ℝ, ℝ)`, the compact-open topology
  (the topology of locally uniform convergence), as in the answer.
* The space of germs is the quotient of `C(ℝ, ℝ)` by `f ~ g ↔ f =ᶠ[nhds 0] g`, with the
  quotient topology. A functional on germs is the same thing as a functional `Φ` on `C(ℝ, ℝ)`
  that is constant on germ classes, and it is continuous for the quotient topology exactly when
  `Φ` is continuous on `C(ℝ, ℝ)`. The statement is phrased in this equivalent form.
* “Nice” is read as “continuous” (for the topology above); values are in `ℝ` as in the
  question. Functionals are not assumed linear (the asker says “I do not mean linear”).
* The claim `main` is the negative partial answer: every such continuous functional factors
  through evaluation at the point, i.e. `f 0 = g 0` already forces `Φ f = Φ g`. So, in this
  topology, there are no continuous functionals “except evaluation at point and made of it”.
  This does not formalize the open-ended request for examples of discontinuous “nice”
  functionals (Hölder exponents, fractal dimensions), which has no single precise answer.
-/

namespace OMA.S_mo_184768

/-- Every continuous functional `Φ : C(ℝ, ℝ) → ℝ` (compact-open topology) that depends only on
the germ at `0` depends only on the value at `0`. -/
theorem main :
    ∀ Φ : C(ℝ, ℝ) → ℝ, Continuous Φ →
      (∀ f g : C(ℝ, ℝ), (⇑f =ᶠ[nhds (0 : ℝ)] ⇑g) → Φ f = Φ g) →
      ∀ f g : C(ℝ, ℝ), f 0 = g 0 → Φ f = Φ g := by
  sorry

end OMA.S_mo_184768
