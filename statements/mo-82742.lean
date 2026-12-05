import Mathlib

/-!
# Tor over non-noetherian local ring

Source: https://mathoverflow.net/questions/82742
Credit: @xor2k

The question, quoted exactly (plain text of the post):

'Let (A,m,k) be a local ring and let M be a finite torsion A-module.
Is Tor^A_1(M,k) finite over k?
I am aware that the conclusion holds for any finite A-module M when A in Noetherian,
a reference is e.g. Bourbaki Algebre X.103, Exemple 3.'

`main` is the positive claim as asked: for every local ring `(A, m, k)` and every finite torsion
`A`-module `M`, the module `Tor_1^A(M, k)` is finite. The title of the post is
'Tor over non-noetherian local ring', so `A` is not assumed noetherian.

Reading choices.

* A local ring is a commutative ring with exactly one maximal ideal (`IsLocalRing`); `k` is the
  residue field `A / m` (`IsLocalRing.ResidueField A`) with its usual `A`-module structure.
* A finite module is a finitely generated module (`Module.Finite`).
* Torsion is Mathlib's `Module.IsTorsion`: every element of `M` is killed by a non-zero-divisor
  of `A`. When `A` is a domain this is the usual notion (every element is killed by a nonzero
  element of `A`). The post does not say whether `A` is a domain; the reading here does not
  assume it. For a ring that is not a domain, the weaker reading (every element is killed by a
  nonzero element) allows more modules, so a counterexample to `main` in which `A` is a domain
  refutes the claim under each of these readings.
* `Tor_1^A(M, k)` is Mathlib's `CategoryTheory.Tor (ModuleCat A) 1`, the first left derived
  functor of `M ⊗ -` evaluated at `k` (computed from a projective resolution of `k`). It is an
  object of `ModuleCat A`.
* 'Finite over k' is stated as finite generation over `A`. The module `Tor_1^A(M, k)` is killed
  by `m`, its `k`-vector space structure is the one induced by its `A`-module structure through
  `A → k`, and the `A`-submodules are exactly the `k`-subspaces; so it is finitely generated over
  `A` if and only if it has finite dimension over `k`.
* The ring and the module live in `Type` (the lowest universe).

The dump of the page used for this file (ending April 2024) has no answer to this question; later
answers were not available.
-/

namespace OMA.S_mo_82742

open CategoryTheory

/-- For every local ring `A` with residue field `k` and every finitely generated torsion
`A`-module `M`, the `A`-module `Tor_1^A(M, k)` is finitely generated. -/
theorem main :
    ∀ (A : Type) [CommRing A] [IsLocalRing A] (M : Type) [AddCommGroup M] [Module A M],
      Module.Finite A M → Module.IsTorsion A M →
        Module.Finite A
          (((Tor (ModuleCat.{0} A) 1).obj (ModuleCat.of A M)).obj
            (ModuleCat.of A (IsLocalRing.ResidueField A))) := by
  sorry

end OMA.S_mo_82742
