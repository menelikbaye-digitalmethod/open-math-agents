import Mathlib

/-!
# Special groups, special resolutions and group cohomology

Source: https://mathoverflow.net/questions/431459

The question: for a non-abelian group `G`, can one find a resolution `F_• → ℤ` of the
trivial module `ℤ` by free left `ℤ[G]`-modules such that

* (1) the resolution is finite: every `F_i` is a finitely generated free `ℤ[G]`-module and
  `F_i = 0` for all sufficiently large `i`;
* (2) all differentials `F_{i+1} → F_i` and the augmentation `F_0 → ℤ` are maps of
  `ℤ[G]`-bimodules, where each free module `ℤ[G]^n` carries its obvious bimodule structure
  (left and right multiplication coordinatewise) and `ℤ` carries the trivial action on
  both sides?

The asker wants either a non-abelian example or a proof that none exists. We formalize the
assertion that **no non-abelian example exists**: every group admitting such a resolution
is abelian.

Formalization details:
* `R = MonoidAlgebra ℤ G`; the free module `F_i` is `Fin (n i) → R` with coordinatewise
  left/right multiplication. Finiteness: `n i = 0` for all `i > k`.
* `d i : F_(i+1) →+ F_i` are additive maps that commute with left multiplication and
  with right multiplication by every `r : R`, i.e. they are bimodule maps.
* `ε : F_0 →+ ℤ` is the augmentation. It is invariant under left and right multiplication
  by group elements, i.e. it is a bimodule map to the trivial bimodule `ℤ`.
* Exactness: `ε` is surjective, `ker ε = range (d 0)` and `ker (d i) = range (d (i+1))`
  for every `i`. Since `F_(k+1) = 0`, this includes injectivity of `d k`.
-/

universe u

namespace OMA.S_mo_431459

/-- Every group `G` with a finite free resolution of the trivial module `ℤ` by finitely
generated free `ℤ[G]`-modules whose differentials and augmentation are `ℤ[G]`-bimodule
maps is abelian. -/
theorem main : ∀ (G : Type u) [Group G],
    (∃ (n : ℕ → ℕ) (k : ℕ) (_ : ∀ i, k < i → n i = 0)
      (d : ∀ i, (Fin (n (i + 1)) → MonoidAlgebra ℤ G) →+ (Fin (n i) → MonoidAlgebra ℤ G))
      (ε : (Fin (n 0) → MonoidAlgebra ℤ G) →+ ℤ),
      (∀ i (r : MonoidAlgebra ℤ G) x, d i (fun j => r * x j) = fun j => r * d i x j) ∧
      (∀ i (r : MonoidAlgebra ℤ G) x, d i (fun j => x j * r) = fun j => d i x j * r) ∧
      (∀ (g : G) x, ε (fun j => MonoidAlgebra.of ℤ G g * x j) = ε x) ∧
      (∀ (g : G) x, ε (fun j => x j * MonoidAlgebra.of ℤ G g) = ε x) ∧
      Function.Surjective ε ∧
      (∀ x, ε x = 0 ↔ ∃ y, d 0 y = x) ∧
      (∀ i x, d i x = 0 ↔ ∃ y, d (i + 1) y = x)) →
    ∀ a b : G, a * b = b * a := by
  sorry

end OMA.S_mo_431459
