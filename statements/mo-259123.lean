import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro

/-!
# Concrete formula for Shapiro's Lemma

Source: https://mathoverflow.net/questions/259123

Given a group `G`, a subgroup `S ≤ G`, a commutative ring `k` (in particular `ℤ`), and a
`k`-linear `S`-representation `A`, Shapiro's lemma gives an isomorphism
`Hⁿ(G, Coind_S^G(A)) ≅ Hⁿ(S, A)` for every `n : ℕ`.

This formalization states explicit cocycle maps realizing both directions on inhomogeneous
cocycles:
* Forward (`resEval`): restricts an `n`-cocycle `Gⁿ → Coind_S^G(A)` to `Sⁿ` and evaluates at `1 : G`.
* Backward (`shapiroLift`): given a normalized coset retraction `ρ : G → S` (`ρ 1 = 1` and
  `ρ (s * g) = s * ρ g` for `s : S`, `g : G`), lifts an `n`-cocycle `φ : Sⁿ → A` to the
  `n`-cocycle sending `(g₀, ..., gₙ₋₁)` to
  `x ↦ A.ρ (ρ x) (φ (i ↦ (ρ (x * P i))⁻¹ * ρ (x * P (i + 1))))`, where `P k = g₀ ⋯ gₖ₋₁`.
-/

namespace OMA.S_mo_259123

/-- Forward Shapiro map on inhomogeneous `n`-cochains: restrict to `S` and evaluate at `1 : G`. -/
def resEval {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S) (n : ℕ)
    (f : (Fin n → G) → Rep.coind S.subtype A) : (Fin n → S) → A :=
  fun s => (f (fun i => (s i : G))).1 1

/-- Backward Shapiro map on inhomogeneous `n`-cochains associated to an `S`-equivariant retraction
`ρ : G → S`. -/
def shapiroLift {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S)
    (ρ : G → S) (hρmul : ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g) (n : ℕ)
    (φ : (Fin n → S) → A) : (Fin n → G) → Rep.coind S.subtype A :=
  fun g =>
    ⟨fun x =>
      A.ρ (ρ x) (φ fun i : Fin n =>
        (ρ (x * Fin.partialProd g i.castSucc))⁻¹ * ρ (x * Fin.partialProd g i.succ)),
    fun s x => by
      have harg : ∀ (j : Fin (n + 1)),
          ρ ((s : G) * x * Fin.partialProd g j) = s * ρ (x * Fin.partialProd g j) := by
        intro j
        rw [mul_assoc, hρmul]
      have hratio : (fun i : Fin n =>
          (ρ ((s : G) * x * Fin.partialProd g i.castSucc))⁻¹ *
            ρ ((s : G) * x * Fin.partialProd g i.succ)) =
          (fun i : Fin n =>
            (ρ (x * Fin.partialProd g i.castSucc))⁻¹ * ρ (x * Fin.partialProd g i.succ)) := by
        ext1 i
        rw [harg i.castSucc, harg i.succ, mul_inv_rev, mul_assoc, ← mul_assoc s⁻¹ s,
          inv_mul_cancel, one_mul]
      dsimp only
      simp only [Subgroup.coe_subtype]
      rw [hratio, hρmul s x, map_mul]
      rfl⟩

/-- Both `resEval` and `shapiroLift` preserve inhomogeneous `n`-cocycles, satisfy
`resEval ∘ shapiroLift = id`, and realize Shapiro's lemma `groupCohomology.coindIso` in every
degree `n : ℕ`. -/
theorem main :
    ∀ {k G : Type} [CommRing k] [Group G] (S : Subgroup G) (A : Rep.{0} k S) (n : ℕ),
      (∃ ρ : G → S, ρ 1 = 1 ∧ ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g) ∧
      (∀ (ψ : groupCohomology.cocycles (Rep.coind S.subtype A) n),
        ∃ hψ : inhomogeneousCochains.d A n
          (resEval S A n (groupCohomology.iCocycles (Rep.coind S.subtype A) n ψ)) = 0,
          groupCohomology.π A n (groupCohomology.cocyclesMk _ hψ) =
            (groupCohomology.coindIso A n).hom
              (groupCohomology.π (Rep.coind S.subtype A) n ψ)) ∧
      (∀ (ρ : G → S), ρ 1 = 1 → (hρmul : ∀ (s : S) (g : G), ρ (s.1 * g) = s * ρ g) →
        ∀ (φ : groupCohomology.cocycles A n),
        resEval S A n (shapiroLift S A ρ hρmul n (groupCohomology.iCocycles A n φ)) =
          groupCohomology.iCocycles A n φ ∧
        ∃ hφ : inhomogeneousCochains.d (Rep.coind S.subtype A) n
          (shapiroLift S A ρ hρmul n (groupCohomology.iCocycles A n φ)) = 0,
          (groupCohomology.coindIso A n).inv (groupCohomology.π A n φ) =
            groupCohomology.π (Rep.coind S.subtype A) n
              (groupCohomology.cocyclesMk _ hφ)) := by
  sorry

end OMA.S_mo_259123
