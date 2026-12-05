import Mathlib

/-!
# Carlitz factorials and Euler-like series

Source: https://mathoverflow.net/questions/235100

Let `F` be a finite field of cardinality `q = p^k`. For each `i : ℕ`, define
`D_i = ∏ h` over all monic polynomials `h ∈ F[T]` of degree `i`. For `n : ℕ` with base-`q`
expansion `n = n_0 + n_1 q + ... + n_s q^s`, define the `n`-th Carlitz factorial
`g_n = ∏_{i=0}^s D_i^{n_i}`. For a nonzero prime ideal `P` of `F[T]` (a height-one prime),
let `F(T)_P` be the `P`-adic completion of the rational function field `F(T)`.
The question asks whether the series `∑_{n ≥ 0} g_n z^n` converges for every `z ∈ F(T)_P`.
-/

namespace OMA.S_mo_235100

open IsDedekindDomain

/-- The product of all monic polynomials of degree `i` over `F`. -/
noncomputable def carlitzD (F : Type*) [Field F] [Fintype F] (i : ℕ) : Polynomial F :=
  ∏ᶠ h : {h : Polynomial F // h.Monic ∧ h.natDegree = i}, (h : Polynomial F)

/-- The `n`-th Carlitz factorial `g_n = ∏ D_i^{n_i}` from the base-`|F|` digits of `n`. -/
noncomputable def carlitzFactorial (F : Type*) [Field F] [Fintype F] (n : ℕ) : Polynomial F :=
  let ds := Nat.digits (Fintype.card F) n
  ∏ i ∈ Finset.range ds.length, (carlitzD F i) ^ (ds.getD i 0)

/-- Does `∑_{n ≥ 0} g_n z^n` converge in the `P`-adic completion of `F(T)` for every `z`? -/
theorem main : ∀ (F : Type) [Field F] [Fintype F]
    (P : HeightOneSpectrum (Polynomial F))
    (z : P.adicCompletion (RatFunc F)),
    Summable (fun n : ℕ =>
      algebraMap (Polynomial F) (P.adicCompletion (RatFunc F)) (carlitzFactorial F n) * z ^ n) := by
  sorry

end OMA.S_mo_235100
