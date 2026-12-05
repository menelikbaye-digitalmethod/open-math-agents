import Mathlib

/-!
# Looking at versions of Implicit Function Theorem (IFT) on rings

Source: https://mathoverflow.net/questions/478397 (Mohsen Shahriari, 7 September 2024)
Credit: @sobrien032

Question (MathOverflow 478397), quoted with the LaTeX rendered:

  Let `𝒫 = {p_i(𝐱, y)}_{i=1}^l ⊆ ℤ[𝐱, y]` be a finite set of polynomials, where
  `𝐱 = (x_1, …, x_k)`. Given any ring `R` and any index `i`, let `p_i^R : R^{k+1} → R` denote
  the polynomial function corresponding to `p_i`. We say that `𝒫` defines a partial function
  over `R`, or `𝒫` has the implicit function property (IFP) over `R` whenever for every
  `𝐚 ∈ R^k` there is at most one `b ∈ R` such that `p_i^R(𝐚, b) = 0` for all indices `i`.
  [...] (here I'm not concerned with specifying a domain for the implicit function beforehand,
  and the domain can be taken as the set of those `𝐚 ∈ R^k` for which there exists a
  corresponding `b ∈ R` as above). Fixing the notation that `q` will always denote a (positive)
  power of a prime and `𝔽_q` being the corresponding Galois field, I'm interested in the
  following IFT in this post:

  > Assuming that `𝒫` has IFP over `ℤ_n` for every positive integer `n`, `𝒫` also has IFP
  > over `𝔽_q`.

  I still don't know whether the above IFT holds or not [...].

`main` states this IFT itself: for every `k` and every finite set `𝒫 ⊆ ℤ[x_1, …, x_k, y]`, if
`𝒫` has IFP over `ℤ/nℤ` for every positive integer `n`, then `𝒫` has IFP over `𝔽_q` for every
prime power `q`. A proof answers the question with yes and a disproof answers it with no.

Definitions and conventions:
* `ℤ[𝐱, y]` with `𝐱 = (x_1, …, x_k)` is `MvPolynomial (Option (Fin k)) ℤ`. The variable
  `some i` (for `i : Fin k`) is `x_{i+1}` and the variable `none` is `y`. `k` ranges over all
  natural numbers.
* The finite set `𝒫 = {p_1, …, p_l}` is a `Finset` `P` of such polynomials, with `l` its size.
* `polyFun p a b` is the value `p^R(𝐚, b)` of the polynomial function `p^R : R^{k+1} → R` at
  the point `(𝐚, b)`. Here `a : Fin k → R` is `𝐚 ∈ R^k` and `b : R` is the `y`-coordinate. It is
  `MvPolynomial.aeval` at the assignment `x_{i+1} ↦ a i`, `y ↦ b`: the integer polynomial `p` is
  evaluated in `R`, with its coefficients sent to `R` by the canonical ring map `ℤ → R`.
* `HasIFP P R` is the asker's IFP. For every `a ∈ R^k`, the set of `b ∈ R` with
  `p^R(a, b) = 0` for all `p ∈ P` has at most one element (`Set.Subsingleton`). No existence of
  `b` is required, as the question says: the domain of the implicit function is the set of `a`
  for which some `b` exists.
* Rings are commutative rings with `1` (`CommRing`). An integer polynomial defines a polynomial
  function in that setting, and every ring the claim uses (`ℤ/nℤ` and `𝔽_q`) is one.
* `ℤ_n` is `ZMod n = ℤ/nℤ` for a positive integer `n`. The asker calls these the finite rings
  `ℤ_n` and uses `ℤ_p`, `ℤ_{p^m}` as residue rings throughout. `ZMod 0 = ℤ` is excluded by
  `0 < n`.
* `q = p^e` with `p` prime and `e ≥ 1`, a positive power of a prime, and `𝔽_q` is Mathlib's
  `GaloisField p e`, a field with `p^e` elements. Every finite field is isomorphic to one of
  these, and IFP is invariant under ring isomorphisms. The conclusion holds for every such `q`,
  since `q` denotes an arbitrary prime power in the question.

Not stated: Observations 1 to 3 and the remarks after the displayed IFT. They are the asker's
motivation, with proofs sketched, not the question asked. The links to other posts are left out
for the same reason.
-/

namespace OMA.S_mo_478397

/-- The polynomial function `p^R : R^{k+1} → R` of `p ∈ ℤ[x_1, …, x_k, y]`, evaluated at the
point `(a, b)`: the variable `x_{i+1}` (`some i`) is sent to `a i` and `y` (`none`) to `b`. -/
noncomputable def polyFun {k : ℕ} (p : MvPolynomial (Option (Fin k)) ℤ) {R : Type*} [CommRing R]
    (a : Fin k → R) (b : R) : R :=
  MvPolynomial.aeval (fun v : Option (Fin k) => Option.elim v b a) p

/-- `P` has the implicit function property (IFP) over `R`: for every `a ∈ R^k` there is at most
one `b ∈ R` with `p^R(a, b) = 0` for all `p ∈ P`. -/
def HasIFP {k : ℕ} (P : Finset (MvPolynomial (Option (Fin k)) ℤ)) (R : Type*) [CommRing R] :
    Prop :=
  ∀ a : Fin k → R, {b : R | ∀ p ∈ P, polyFun p a b = 0}.Subsingleton

/-- The IFT of the question: IFP over `ℤ/nℤ` for every positive integer `n` implies IFP over
`𝔽_q = GaloisField p e` for every prime `p` and every `e ≥ 1`. -/
theorem main : ∀ (k : ℕ) (P : Finset (MvPolynomial (Option (Fin k)) ℤ)),
    (∀ n : ℕ, 0 < n → HasIFP P (ZMod n)) →
    ∀ (p : ℕ) [Fact p.Prime] (e : ℕ), 0 < e → HasIFP P (GaloisField p e) := by
  sorry

end OMA.S_mo_478397
