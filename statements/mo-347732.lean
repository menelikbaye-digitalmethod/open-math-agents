import Mathlib

/-!
# Smooth derivations of a Banach space

Source: https://mathoverflow.net/questions/347732 (Ali Taghavi, 6 December 2019)
Credit: @sobrien032

Question (MathOverflow 347732). Let `E` be a real (or complex) Banach space, and let `C^∞(E)` be
the space of all functions `f : E → ℝ` (`f : E → ℂ`) that are smooth in the sense of Fréchet
differentiability. A derivation is a linear map `D : C^∞(E) → C^∞(E)` that satisfies
`D(fg) = D(f)g + fD(g)`. For example, a smooth map `H : E → E`, viewed as the vector field
`Z' = H(z)` on `E`, gives the derivation `D(f)(x) = df(x).H(x)`, where `df` is the Fréchet
differential of `f`. The question asks:

"Is there a Banach space `E` with a derivation `D` which does not arrive from a vector field as in
the above example?"

`main` states the affirmative answer, over the reals and over the complex numbers: there is a real
Banach space `E` with a derivation of `C^∞(E)` that does not arise from a smooth vector field, and
there is a complex Banach space with the same property.

Definitions and conventions:
* Scalars. The question is posed in parallel for real and for complex Banach spaces, with
  real-valued, respectively complex-valued, functions. `main` is the conjunction of the two
  versions: `ExistsNonVectorFieldDerivation ℝ ∧ ExistsNonVectorFieldDerivation ℂ`.
* Banach space. A complete normed space over `𝕜`:
  `NormedAddCommGroup E`, `NormedSpace 𝕜 E`, `CompleteSpace E`, with `E : Type`. The question
  puts no other condition on `E`. In finite dimension every derivation of `C^∞(E)` comes from a
  vector field (by Hadamard's lemma), so any witness is infinite-dimensional and no degenerate
  space settles the question.
* `C^∞(E)`. `smoothFunctions 𝕜 E` is the subalgebra of the pointwise algebra `E → 𝕜` of the
  functions `f` with `ContDiff 𝕜 ∞ f`: smooth (`C^∞`, infinitely Fréchet differentiable, the index
  `∞` of `open scoped ContDiff`, not the analytic index `ω`). In the complex case the Fréchet
  derivatives are complex linear (`ContDiff ℂ ∞`), the standard meaning of Fréchet
  differentiability for maps of complex Banach spaces. The same construction answers the question
  under the other reading as well (real-smooth complex-valued functions), so the answer does not
  depend on this choice.
* Derivation. Mathlib's `Derivation 𝕜 A A` for `A = smoothFunctions 𝕜 E`: a `𝕜`-linear map
  `D : A → A` with `D (f * g) = f • D g + g • D f`, which is the Leibniz rule
  `D(fg) = D(f)g + fD(g)` (here `•` is multiplication in `A`). The extra field `D 1 = 0` of
  Mathlib's structure follows from the Leibniz rule, so it adds no condition.
  No topology on `C^∞(E)` is involved, and the question asks for none.
* Arising from a vector field. `ArisesFromVectorField D` says that there is a smooth map
  `H : E → E` (`ContDiff 𝕜 ∞ H`, as in the question's example) with `D(f)(x) = df(x).H(x)`,
  written `(D f) x = fderiv 𝕜 f x (H x)`, for every `f ∈ C^∞(E)` and every `x ∈ E`. Here
  `fderiv 𝕜 f x : E →L[𝕜] 𝕜` is the Fréchet differential of `f` at `x` (`f` is differentiable,
  so no junk value of `fderiv` occurs).
* The claim. `ExistsNonVectorFieldDerivation 𝕜` says that some Banach space `E` over `𝕜` carries a
  derivation `D` of `C^∞(E)` with `¬ ArisesFromVectorField D`. Nothing is dropped from the
  question.
-/

namespace OMA.S_mo_347732

open scoped ContDiff

/-- `C^∞(E)`: the functions `E → 𝕜` that are smooth (`C^∞`) in the sense of Fréchet
differentiability, as a subalgebra of the pointwise algebra `E → 𝕜`. -/
def smoothFunctions (𝕜 : Type) [NontriviallyNormedField 𝕜] (E : Type) [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Subalgebra 𝕜 (E → 𝕜) where
  carrier := {f | ContDiff 𝕜 ∞ f}
  mul_mem' := fun {f g} (hf : ContDiff 𝕜 ∞ f) (hg : ContDiff 𝕜 ∞ g) => hf.mul hg
  add_mem' := fun {f g} (hf : ContDiff 𝕜 ∞ f) (hg : ContDiff 𝕜 ∞ g) => hf.add hg
  algebraMap_mem' := fun c => (contDiff_const : ContDiff 𝕜 ∞ fun _ : E => c)

/-- The derivation `D` of `C^∞(E)` arises from a vector field: there is a smooth map `H : E → E`
with `D(f)(x) = df(x).H(x)` for every smooth `f : E → 𝕜` and every `x : E`. -/
def ArisesFromVectorField {𝕜 : Type} [NontriviallyNormedField 𝕜] {E : Type}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (D : Derivation 𝕜 (smoothFunctions 𝕜 E) (smoothFunctions 𝕜 E)) : Prop :=
  ∃ H : E → E, ContDiff 𝕜 ∞ H ∧
    ∀ (f : smoothFunctions 𝕜 E) (x : E), (D f : E → 𝕜) x = fderiv 𝕜 (f : E → 𝕜) x (H x)

/-- There is a Banach space `E` over `𝕜` with a derivation of `C^∞(E)` that does not arise from a
vector field. -/
def ExistsNonVectorFieldDerivation (𝕜 : Type) [NontriviallyNormedField 𝕜] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E), CompleteSpace E ∧
    ∃ D : Derivation 𝕜 (smoothFunctions 𝕜 E) (smoothFunctions 𝕜 E), ¬ ArisesFromVectorField D

/-- Over the reals and over the complex numbers, some Banach space `E` has a derivation of
`C^∞(E)` that does not arise from a smooth vector field. -/
theorem main : ExistsNonVectorFieldDerivation ℝ ∧ ExistsNonVectorFieldDerivation ℂ := by
  sorry

end OMA.S_mo_347732
