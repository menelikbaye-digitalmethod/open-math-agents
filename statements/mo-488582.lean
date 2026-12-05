import Mathlib

/-!
# Corestriction/trace map on group ring elements along a cyclotomic `ℤ_p` extension

Source: https://mathoverflow.net/questions/488582 (Naman Pratap, 27 February 2025).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source, beginning):

> Setup: An imaginary quadratic extension `K/ℚ` and an odd prime `p` such that `p` is inert in
> `K`. Let `K_∞` be the compositum of all `ℤ_p`-extensions over `K`, so `K_∞/K` is a
> `ℤ_p^2`-extension. [...] Let `K_c` be the cyclotomic `ℤ_p`-extension over `K`. [...]
> Let `A_n := Gal(K(p^n)'/K)` and `G_n := Gal((K_c)_n/K)`.
>
> Consider the group rings `ℤ_p[A_n]` and `ℤ_p[G_n]`. On these group rings, one can define
> projections (denoted by `π`, coming from the restriction map on the respective Galois groups)
> from `ℤ_p[A_n] → ℤ_p[A_{n-1}]` (similarly for `G_n`). One can also define a map
> `ℤ_p[A_{n-1}] → ℤ_p[A_n]` as follows: for `σ ∈ A_{n-1}`, let
> `cor_{A_{n-1}}^{A_n}(σ) := ∑_{π(τ) = σ, τ ∈ A_n} τ ∈ ℤ_p[A_n]`.
> We can similarly define `cor_{G_{n-1}}^{G_n}` and extend this definition to maps on [...]

The rest of the question (paraphrased): the asker compares the two composites
`ℤ_p[A_{n-1}] → ℤ_p[A_n] → ℤ_p[G_n]` (corestriction along `A`, then projection to `G`) and
`ℤ_p[A_{n-1}] → ℤ_p[G_{n-1}] → ℤ_p[G_n]` (projection to `G`, then corestriction along `G`),
and guesses that `cor_A` corresponds to `p · cor_G` after projecting. In an edit the asker makes
precise that the intended groups are `A_n ≅ (ℤ/p^n)^2` (the layers of the `ℤ_p^2`-tower) and
`G_n ≅ ℤ/p^n` (the layers of the cyclotomic tower). Both answers (David Loeffler, Chris
Wuthrich) confirm the factor `p`.

Reading choices (for the reviewer):

* The Galois groups are replaced by abstract groups of the types fixed by the asker's edit:
  `A_n = ZMod (p^n) × ZMod (p^n)` and `G_n = ZMod (p^n)`. The arithmetic hypotheses (`K`
  imaginary quadratic, `p` odd and inert in `K`) only serve to produce these groups; they are not
  used in this model, and the claim is stated for every prime `p`.
* The restriction maps `A_{n+1} → A_n` and `G_{n+1} → G_n` are the reduction maps
  `ZMod (p^(n+1)) → ZMod (p^n)` (`ZMod.castHom`), coordinatewise on `A`. Levels are indexed by
  `n` and `n + 1` instead of `n - 1` and `n`, avoiding natural-number subtraction.
* The restriction `A_n → G_n` to the cyclotomic quotient is the first projection
  `AddMonoidHom.fst`. Compatible bases of the `ℤ_p^2`-tower can always be chosen so that the
  cyclotomic `ℤ_p`-quotient is the first coordinate, so this is no loss of generality for the
  question asked.
* The group ring `ℤ_p[X]` is `AddMonoidAlgebra ℤ_[p] X` (the groups are written additively).
  The projection induced by a map `f` is the `ℤ_[p]`-linear map `single x r ↦ single (f x) r`
  (`AddMonoidAlgebra.mapDomainLinearMap`). `cor π` is the `ℤ_[p]`-linear map sending
  `single y r` to `r • ∑_{π x = y} single x 1`, exactly the asker's formula extended linearly.
* The asker's guess is read as the identity
  `proj_{A_{n+1} → G_{n+1}} ∘ cor_{A_n}^{A_{n+1}} = p • (cor_{G_n}^{G_{n+1}} ∘ proj_{A_n → G_n})`
  of maps `ℤ_p[A_n] → ℤ_p[G_{n+1}]`, stated pointwise for every `x`.
-/

namespace OMA.S_mo_488582

/-- The cyclotomic layer `G_n = ℤ/p^n`. -/
abbrev Gn (p n : ℕ) : Type := ZMod (p ^ n)

/-- The layer `A_n = (ℤ/p^n)^2` of the `ℤ_p^2`-tower. -/
abbrev An (p n : ℕ) : Type := ZMod (p ^ n) × ZMod (p ^ n)

/-- The restriction `G_{n+1} → G_n`: reduction modulo `p^n`. -/
def redG (p n : ℕ) : Gn p (n + 1) →+* Gn p n :=
  ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (Gn p n)

/-- The restriction `A_{n+1} → A_n`: reduction modulo `p^n` in both coordinates. -/
def redA (p n : ℕ) : An p (n + 1) →+ An p n :=
  (redG p n).toAddMonoidHom.prodMap (redG p n).toAddMonoidHom

/-- The restriction `A_n → G_n` to the cyclotomic quotient: the first coordinate. -/
def res (p n : ℕ) : An p n →+ Gn p n :=
  AddMonoidHom.fst _ _

/-- The projection `ℤ_p[X] → ℤ_p[Y]` induced by a map `f : X → Y`. -/
noncomputable def proj (p : ℕ) [Fact p.Prime] {X Y : Type} (f : X → Y) :
    AddMonoidAlgebra ℤ_[p] X →ₗ[ℤ_[p]] AddMonoidAlgebra ℤ_[p] Y :=
  AddMonoidAlgebra.mapDomainLinearMap ℤ_[p] ℤ_[p] f

/-- The asker's `cor` along `π : X → Y`: the `ℤ_p`-linear map `ℤ_p[Y] → ℤ_p[X]` sending a
basis element `y` to the sum of all `x` with `π x = y`. -/
noncomputable def cor (p : ℕ) [Fact p.Prime] {X Y : Type} [Fintype X] [DecidableEq Y]
    (π : X → Y) : AddMonoidAlgebra ℤ_[p] Y →ₗ[ℤ_[p]] AddMonoidAlgebra ℤ_[p] X :=
  Finsupp.linearCombination ℤ_[p]
      (fun y => ∑ x ∈ Finset.univ.filter (fun x => π x = y),
        AddMonoidAlgebra.single x (1 : ℤ_[p])) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℤ_[p]).toLinearMap

/-- The asker's guess: after projecting to the cyclotomic tower, corestriction along the
`ℤ_p^2`-tower is `p` times corestriction along the cyclotomic tower. For every prime `p`, every
`n` and every `x ∈ ℤ_p[A_n]`, `proj (cor_A x) = p • cor_G (proj x)` in `ℤ_p[G_{n+1}]`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : AddMonoidAlgebra ℤ_[p] (An p n)),
    proj p (res p (n + 1)) (cor p (redA p n) x) =
      (p : ℤ_[p]) • cor p (redG p n) (proj p (res p n) x) := by
  sorry

end OMA.S_mo_488582
