import Mathlib

/-!
# Linear combination of characters

Source: https://mathoverflow.net/questions/273528

Let `G_i` be a sequence of finite abelian groups with `|G_i| → ∞`, and let `S_i ⊆ Ĝ_i` be
subsets of `ℚ̄`-valued characters satisfying:
1. For every `ε > 0`, `|⟨S_i⟩| ≫ |G_i|^{1 - ε}` as `i → ∞`.
2. `S_i` is `Gal(ℚ̄/ℚ)`-stable: if `s ∈ S_i` and `σ ∈ Gal(ℚ̄/ℚ)`, then `s^σ ∈ S_i`.
3. There exist a finite set `T ⊆ ℚ̄` independent of `i` and nonzero scalars `a_{i,s} ∈ ℚ̄`
   such that the image of `g ↦ ∑_{s ∈ S_i} a_{i,s} s(g)` is contained in `T`.

The question asks for a lower bound estimate on `|S_i|` and whether a power lower bound of
the form `|S_i| ≫ |G_i|^δ` for some `δ > 0` can hold.

We state both:
* An unconditional lower bound on `|S|` from `Gal(ℚ̄/ℚ)`-stability: for every finite abelian
  group `G` and `Gal(ℚ̄/ℚ)`-stable `S ⊆ Ĝ`, `|⟨S⟩| ≤ (2 |S|²)^{|S|}` (implying
  `|S_i| ≫ log |G_i| / log log |G_i|` under condition 1).
* The refutation of any power lower bound `|S_i| ≫ |G_i|^δ` (`δ > 0`): there exists a
  sequence `(G_i, S_i, a_i)` and a fixed finite set `T` satisfying all conditions (1)-(3)
  for which no `δ > 0` and `C > 0` satisfy `C · |G_i|^δ ≤ |S_i|` eventually.
-/

namespace OMA.S_mo_273528

/-- The algebraic closure `ℚ̄` of `ℚ`. -/
abbrev QBar : Type := AlgebraicClosure ℚ

/-- A `ℚ̄`-valued multiplicative character of a finite abelian group `G`. -/
abbrev Character (G : Type) [CommGroup G] : Type := G →* QBarˣ

/-- The Galois conjugate `s^σ` of a character `s` by `σ ∈ Gal(ℚ̄/ℚ)`. -/
noncomputable def conjugateChar {G : Type} [CommGroup G] (σ : QBar ≃ₐ[ℚ] QBar)
    (s : Character G) : Character G :=
  (Units.map σ.toMonoidHom).comp s

/-- A finite set `S` of characters is `Gal(ℚ̄/ℚ)`-stable if `s^σ ∈ S` for all `s ∈ S`
and `σ ∈ Gal(ℚ̄/ℚ)`. -/
def IsGaloisStable {G : Type} [CommGroup G] (S : Finset (Character G)) : Prop :=
  ∀ s ∈ S, ∀ σ : QBar ≃ₐ[ℚ] QBar, conjugateChar σ s ∈ S

/-- Both parts of MathOverflow #273528:
1. For every finite abelian group `G` and `Gal(ℚ̄/ℚ)`-stable `S ⊆ Ĝ`, `⟨S⟩` is finite and
   `|⟨S⟩| ≤ (2 |S|²)^{|S|}`.
2. No power lower bound `|S_i| ≫ |G_i|^δ` (`δ > 0`) holds in general under conditions
   (i), (ii), and (iii). -/
theorem main :
    (∀ (G : Type) [CommGroup G] [Fintype G] (S : Finset (Character G)),
      IsGaloisStable S →
      Finite (Subgroup.closure (S : Set (Character G))) ∧
      Nat.card (Subgroup.closure (S : Set (Character G))) ≤ (2 * S.card ^ 2) ^ S.card) ∧
    ¬ (∀ (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
        (S : ∀ i, Finset (Character (G i)))
        (T : Finset QBar)
        (a : ∀ i, Character (G i) → QBar),
        Filter.Tendsto (fun i => Fintype.card (G i)) Filter.atTop Filter.atTop →
        (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ I : ℕ, ∀ i ≥ I,
          c * (Fintype.card (G i) : ℝ) ^ (1 - ε) ≤
            (Nat.card (Subgroup.closure (S i : Set (Character (G i)))) : ℝ)) →
        (∀ i, IsGaloisStable (S i)) →
        (∀ i, ∀ s ∈ S i, a i s ≠ 0) →
        (∀ i, ∀ g : G i, (∑ s ∈ S i, a i s * (s g : QBar)) ∈ T) →
        ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∃ I : ℕ, ∀ i ≥ I,
          C * (Fintype.card (G i) : ℝ) ^ δ ≤ (S i).card) := by
  sorry

end OMA.S_mo_273528
