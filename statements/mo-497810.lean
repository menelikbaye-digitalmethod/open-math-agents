import Mathlib

/-!
# A Zariski dense subgroup has no nonzero fixed vector on the Lie algebra of a semisimple group

Source: https://mathoverflow.net/questions/497810

Question (MathOverflow 497810, titled Centralizer of Zariski dense subgroups in semisimple Lie
groups). The asker looks for references for the following statement. Let `H` be a connected
semisimple real algebraic group with Lie algebra `𝔥`. Let `Γ` be a discrete group and
`ρ : Γ → H` a homomorphism such that `ρ(Γ)` is Zariski dense in `H`. Then
`{x ∈ 𝔥 : Ad(ρ(γ)) · x = x for all γ ∈ Γ} = {0}`.

`main` states this claim itself (the affirmative statement, not a negation), for all `H`, `Γ` and
`ρ`, in the matrix model described below. The last bullet explains why it covers every reading of
the words connected and real algebraic.

## Conventions and modelling choices

* **Matrix model.** Semisimple real algebraic groups are linear, so `H` is realised as a subgroup
  of `GL_n(ℝ)` (`GLn n`) for an arbitrary `n : ℕ`, which is universally quantified in `main`. The
  Zariski topology on `H`, its Lie algebra and its adjoint action do not depend on the chosen
  faithful matrix realisation. A connected semisimple Lie group whose Zariski topology is defined
  through its adjoint representation is covered by taking `H` to be its image in `GL(𝔥)`.
* **Zariski topology.** The closed subsets of `GL_n(ℝ)` are the common zero sets of families of real
  polynomials in the `n²` matrix entries (`MvPolynomial (Fin n × Fin n) ℝ`); allowing `1/det` as an
  extra variable adds no closed sets because `det` has no zero on `GL_n(ℝ)`. `zariskiClosure A` is
  the set of points where every such polynomial that vanishes on `A` vanishes, which is the Zariski
  closure of `A`. `ZariskiDenseIn A B` means `A ⊆ B` and `B ⊆ zariskiClosure A`, that is, `A` is
  dense in `B` for the Zariski topology of `B` (the subspace topology). Here `A = ρ(Γ)` and `B = H`.
  Only real points and real polynomials are used, so this hypothesis is implied by Zariski density
  of `ρ(Γ)` in the complex points of the algebraic group, the other usual reading.
* **Lie algebra.** The Lie algebra `𝔥` of `H` is a `LieSubalgebra ℝ (Mat n)` (real `n × n`
  matrices with the commutator bracket), given together with the hypothesis `↑𝔥 = liealgSet H`,
  where `liealgSet H = {X | ∀ t : ℝ, exp (t • X) ∈ H}` and `exp` is the matrix exponential
  `NormedSpace.exp`. For a closed subgroup `H` of `GL_n(ℝ)` (for instance the group of real points
  of an algebraic group, or its identity component) this set is exactly the Lie algebra of the Lie
  group `H`, in particular a Lie subalgebra, so the hypothesis says that `𝔥` is the Lie algebra of
  `H` and determines `𝔥` from `H`. (Mathlib has no Lie algebra of a matrix group, hence `𝔥` is a
  hypothesis rather than a definition.)
* **Semisimple.** `LieAlgebra.IsSemisimple ℝ 𝔥` (Mathlib: `𝔥` is the direct sum of its minimal
  ideals and none of them is abelian, which for finite dimensional algebras over `ℝ` is equivalent
  to a trivial radical; the zero algebra counts as semisimple). A connected real algebraic group is
  semisimple iff its Lie algebra is.
* **Adjoint action.** `Ad g X = g X g⁻¹`, the adjoint action of a matrix group on its Lie algebra.
* **The group `Γ`.** An arbitrary group, in an arbitrary universe. A discrete group is just a group,
  and every homomorphism out of it is continuous, so no topology on `Γ` is needed.
* **Generality of `H`.** The statement does not require `H` to be Zariski closed or connected,
  because neither is needed for the conclusion. This is deliberate: depending on the author, a
  connected real algebraic group means the group of real points of a Zariski connected group (such
  as `SO(3,1)` or `PGL₂(ℝ)`, which have two components in the Euclidean topology), or the identity
  component of such a group (such as `SO(3,1)⁰`, or `PSL₂(ℝ)` realised as `SO(2,1)⁰`, which are not
  Zariski closed), or a Zariski closed subgroup connected in the Euclidean topology (such as
  `SL_n(ℝ)`). Each of these, realised as a subgroup of some `GL_n(ℝ)` with its Lie algebra `𝔥`, is
  an instance of `main`, so `main` implies the claim of the question under every such reading.
-/

namespace OMA.S_mo_497810

/-- Real `n × n` matrices. -/
abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ

/-- The real general linear group `GL_n(ℝ)`: the invertible real `n × n` matrices. -/
abbrev GLn (n : ℕ) : Type := Matrix.GeneralLinearGroup (Fin n) ℝ

/-- The commutator `⁅A, B⁆ = A * B - B * A` makes the real `n × n` matrices a Lie ring. (Mathlib
provides this structure on an associative ring only as a local instance.) -/
instance (n : ℕ) : LieRing (Mat n) := LieRing.ofAssociativeRing

/-- The value at `g ∈ GL_n(ℝ)` of a real polynomial in the `n²` matrix entries, the variable
`(i, j)` standing for the entry in row `i` and column `j`. -/
noncomputable def evalAt {n : ℕ} (p : MvPolynomial (Fin n × Fin n) ℝ) (g : GLn n) : ℝ :=
  MvPolynomial.eval (fun ij => (g : Mat n) ij.1 ij.2) p

/-- The Zariski closure of a subset `A` of `GL_n(ℝ)`: the points at which every real polynomial in
the matrix entries that vanishes on `A` also vanishes. -/
def zariskiClosure {n : ℕ} (A : Set (GLn n)) : Set (GLn n) :=
  {g | ∀ p : MvPolynomial (Fin n × Fin n) ℝ, (∀ a ∈ A, evalAt p a = 0) → evalAt p g = 0}

/-- `A` is Zariski dense in `B`: `A ⊆ B` and every point of `B` lies in the Zariski closure of
`A`. -/
def ZariskiDenseIn {n : ℕ} (A B : Set (GLn n)) : Prop :=
  A ⊆ B ∧ B ⊆ zariskiClosure A

/-- The Lie algebra of a subgroup `H` of `GL_n(ℝ)`, as a set of matrices: those `X` such that
`exp (t • X)` lies in `H` for every real number `t`. -/
def liealgSet {n : ℕ} (H : Subgroup (GLn n)) : Set (Mat n) :=
  {X | ∀ t : ℝ, ∃ g ∈ H, (g : Mat n) = NormedSpace.exp (t • X)}

/-- The adjoint action of `g ∈ GL_n(ℝ)` on a matrix `X`: `Ad g X = g X g⁻¹`. -/
def Ad {n : ℕ} (g : GLn n) (X : Mat n) : Mat n :=
  (g : Mat n) * X * ((g⁻¹ : GLn n) : Mat n)

/-- Let `H` be a subgroup of `GL_n(ℝ)` whose Lie algebra `𝔥` is semisimple, let `Γ` be a group and
`ρ : Γ → H` a homomorphism with Zariski dense image in `H`. Then the only `x ∈ 𝔥` with
`Ad (ρ γ) x = x` for all `γ ∈ Γ` is `x = 0`. -/
theorem main :
    ∀ (n : ℕ) (H : Subgroup (GLn n)) (h : LieSubalgebra ℝ (Mat n)),
      (h : Set (Mat n)) = liealgSet H →
      LieAlgebra.IsSemisimple ℝ h →
      ∀ (Γ : Type*) [Group Γ] (ρ : Γ →* H),
        ZariskiDenseIn (Set.range fun γ => ((ρ γ : H) : GLn n)) (H : Set (GLn n)) →
        {x : Mat n | x ∈ h ∧ ∀ γ : Γ, Ad ((ρ γ : H) : GLn n) x = x} = {0} := by
  sorry

end OMA.S_mo_497810
