import Mathlib

/-!
# Decomposition of fiber product of $G$-sets in $G$-orbits

Source: https://mathoverflow.net/questions/412642
Credit: @faddat

The question: let `G` be a group and `H, K, B ≤ G` subgroups, and let `x, y ∈ G` satisfy
`x⁻¹ H x ⊆ B` and `y⁻¹ K y ⊆ B`, so that `R_x : G/H → G/B, gH ↦ gxB` and
`R_y : G/K → G/B, gK ↦ gyB` are well defined `G`-maps. Let
`F = G/H ×_{G/B} G/K ⊆ G/H × G/K` be the fibre product, the set of pairs `(aH, cK)` with
`a x B = c y B`, with the diagonal `G`-action. The asker shows that the orbits of `F` are the
`G • (eH, gK)` with `x⁻¹ g y ∈ B` and asks:

  Can the fiber product `F = G/H ×_{G/B} G/K` be decomposed in orbits over a more amenable
  parametrizing set without this `x⁻¹ g y ∈ B` condition? Maybe there exist a parametrization
  over double coset `H^x \ B / K^y`?

We formalize the affirmative answer to the last sentence: the map sending the double coset
`H^x b K^y` (`b ∈ B`, `H^x = x⁻¹ H x`, `K^y = y⁻¹ K y`) to the orbit `G • (eH, x b y⁻¹ K)` is a
well defined bijection from the set of `(H^x, K^y)`-double cosets of `B` onto the set of
`G`-orbits of `F`.

Interpretation choices.
* `fib H K B x y` is the fibre product as a subset of `G/H × G/K`: the pairs that can be written
  `(aH, cK)` with `(a x)⁻¹ (c y) ∈ B` (i.e. `a x B = c y B`). Under the hypotheses on `x, y`
  this condition does not depend on the representatives.
* `dc H K x y b` is the double coset `(x⁻¹ H x) b (y⁻¹ K y)` as a subset of `G`.
* Orbits are taken for the diagonal action of `G` on `G/H × G/K` (Mathlib's product action),
  as sets `MulAction.orbit G p`. The source of `f` is the set of double cosets of elements of
  `B`, the target is the set of orbits of points of `F`.
* The question says `G` is finite; finiteness is not needed and is not assumed.
-/

namespace OMA.S_mo_412642

/-- The fibre product `G/H ×_{G/B} G/K` as a subset of `G/H × G/K`: the pairs `(aH, cK)` with
`a x B = c y B`, i.e. `(a x)⁻¹ (c y) ∈ B`. -/
def fib {G : Type} [Group G] (H K B : Subgroup G) (x y : G) : Set ((G ⧸ H) × (G ⧸ K)) :=
  {p | ∃ a c : G, p = ((a : G ⧸ H), (c : G ⧸ K)) ∧ (a * x)⁻¹ * (c * y) ∈ B}

/-- The double coset `H^x b K^y`, where `H^x = x⁻¹ H x` and `K^y = y⁻¹ K y`. -/
def dc {G : Type} [Group G] (H K : Subgroup G) (x y b : G) : Set G :=
  {g | ∃ h ∈ H, ∃ k ∈ K, g = (x⁻¹ * h * x) * b * (y⁻¹ * k * y)}

/-- The `G`-orbits of the fibre product `G/H ×_{G/B} G/K` are parametrized by the double cosets
`H^x \ B / K^y`, via `H^x b K^y ↦ G • (eH, x b y⁻¹ K)`. -/
theorem main : ∀ (G : Type) [Group G] (H K B : Subgroup G) (x y : G),
    (∀ h ∈ H, x⁻¹ * h * x ∈ B) → (∀ k ∈ K, y⁻¹ * k * y ∈ B) →
    ∃ f : {D : Set G // ∃ b ∈ B, D = dc H K x y b} →
        {O : Set ((G ⧸ H) × (G ⧸ K)) // ∃ p ∈ fib H K B x y, O = MulAction.orbit G p},
      Function.Bijective f ∧
      ∀ (b : G) (hb : b ∈ B),
        (f ⟨dc H K x y b, b, hb, rfl⟩ : Set ((G ⧸ H) × (G ⧸ K))) =
          MulAction.orbit G (((1 : G) : G ⧸ H), ((x * b * y⁻¹ : G) : G ⧸ K)) := by
  sorry

end OMA.S_mo_412642
