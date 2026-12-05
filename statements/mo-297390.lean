import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Naturality of the Milnor K-theory boundary map for discrete valuation fields

Source: https://mathoverflow.net/questions/297390

For a discrete valuation field `F` with residue field `k`, Milnor K-theory associates abelian
groups `K_n(F)` (presented by multilinearity and the Steinberg relations `{..., a, ..., 1 - a, ...} = 0`)
and boundary homomorphisms `∂_n : K_n(F) → K_{n-1}(k)` characterized by Milnor's uniqueness
property (Milnor 1970, Lemma 2.1). The source asks whether `∂_n` is a natural transformation with
respect to embeddings of discrete valuation fields `F → L` inducing `k_F → k_L`, i.e., whether
`∂_n^L ∘ K_n(φ) = K_{n-1}(φ̄) ∘ ∂_n^F` always holds.

Conventions:
* `DVData F k` packages a surjective discrete valuation `v : Fˣ → ℤ`, its valuation ring
  `valRing`, and the canonical residue homomorphism `res : valRing →+* k` with kernel the
  maximal ideal `{x | x = 0 ∨ v(x) > 0}`.
* `DVHom D₁ D₂` packages a field embedding `F₁ →+* F₂` carrying `D₁.valRing` into `D₂.valRing`
  together with the induced residue field homomorphism `k₁ →+* k₂`.
* `MilnorK n F` is the quotient of `FreeAbelianGroup (Fin n → Fˣ)` by multilinearity and
  Steinberg relations; `IsMilnorMap` specifies the functorial map induced by a field embedding.
* `IsMilnorBoundary n D bd` characterizes the boundary map `K_{n+1}(F) →+ K_n(k)` by its values
  on `{π, u₁, ..., uₙ}` (`v(π) = 1`, `v(uᵢ) = 0`) and on tuples of units (`v(uᵢ) = 0`).
-/

namespace OMA.S_mo_297390

/-- Discrete valuation data on a field `F` with residue field `k`. -/
structure DVData (F : Type) [Field F] (k : Type) [Field k] where
  v : Fˣ → ℤ
  v_one : v 1 = 0
  v_mul : ∀ a b : Fˣ, v (a * b) = v a + v b
  v_surj : Function.Surjective v
  v_add : ∀ (a b : Fˣ) (h : (a : F) + (b : F) ≠ 0),
    min (v a) (v b) ≤ v (Units.mk0 ((a : F) + (b : F)) h)
  valRing : Subring F
  mem_valRing : ∀ x : F, x ∈ valRing ↔ x = 0 ∨ ∃ hx : x ≠ 0, 0 ≤ v (Units.mk0 x hx)
  res : valRing →+* k
  res_surj : Function.Surjective res
  res_eq_zero : ∀ x : valRing, res x = 0 ↔ x.1 = 0 ∨ ∃ hx : x.1 ≠ 0, 0 < v (Units.mk0 x.1 hx)

/-- An embedding of discrete valuation fields `(F₁, k₁) → (F₂, k₂)` mapping the valuation ring
into the valuation ring, together with the induced residue field homomorphism `k₁ →+* k₂`. -/
structure DVHom {F₁ k₁ F₂ k₂ : Type} [Field F₁] [Field k₁] [Field F₂] [Field k₂]
    (D₁ : DVData F₁ k₁) (D₂ : DVData F₂ k₂) where
  toRingHom : F₁ →+* F₂
  maps_valRing : ∀ x : F₁, x ∈ D₁.valRing → toRingHom x ∈ D₂.valRing
  resRingHom : k₁ →+* k₂
  res_comm : ∀ x : D₁.valRing,
    resRingHom (D₁.res x) = D₂.res ⟨toRingHom x.1, maps_valRing x.1 x.2⟩

/-- The defining relations (multilinearity and Steinberg relations) of the `n`-th Milnor
`K`-group of a field `F`. -/
def MilnorRel (n : ℕ) (F : Type) [Field F] : AddSubgroup (FreeAbelianGroup (Fin n → Fˣ)) :=
  AddSubgroup.closure
    ({g | ∃ (x : Fin n → Fˣ) (i : Fin n) (a b : Fˣ),
        g = FreeAbelianGroup.of (Function.update x i (a * b))
            - FreeAbelianGroup.of (Function.update x i a)
            - FreeAbelianGroup.of (Function.update x i b)} ∪
     {g | ∃ (x : Fin n → Fˣ) (i j : Fin n),
        i ≠ j ∧ (x i : F) + (x j : F) = 1 ∧ g = FreeAbelianGroup.of x})

/-- The `n`-th Milnor `K`-group `K_n(F)` of a field `F`. -/
abbrev MilnorK (n : ℕ) (F : Type) [Field F] : Type :=
  FreeAbelianGroup (Fin n → Fˣ) ⧸ MilnorRel n F

/-- The Milnor symbol `{x 0, ..., x (n-1)} ∈ K_n(F)`. -/
def milnorSymbol {n : ℕ} {F : Type} [Field F] (x : Fin n → Fˣ) : MilnorK n F :=
  QuotientAddGroup.mk (FreeAbelianGroup.of x)

/-- Specification that `f : K_n(F₁) →+ K_n(F₂)` is the functorial map induced by `φ : F₁ →+* F₂`. -/
def IsMilnorMap {n : ℕ} {F₁ F₂ : Type} [Field F₁] [Field F₂]
    (φ : F₁ →+* F₂) (f : MilnorK n F₁ →+ MilnorK n F₂) : Prop :=
  ∀ x : Fin n → F₁ˣ, f (milnorSymbol x) = milnorSymbol (fun i => Units.map φ.toMonoidHom (x i))

/-- Specification that `bd : K_{n+1}(F) →+ K_n(k)` is the Milnor boundary homomorphism of
`(F, k, D)` (Milnor 1970, Lemma 2.1). -/
def IsMilnorBoundary (n : ℕ) {F k : Type} [Field F] [Field k] (D : DVData F k)
    (bd : MilnorK (n + 1) F →+ MilnorK n k) : Prop :=
  (∀ (π : Fˣ) (_ : D.v π = 1) (u : Fin n → Fˣ) (hu : ∀ i, D.v (u i) = 0),
      bd (milnorSymbol (Fin.cons π u)) =
        milnorSymbol (fun i =>
          let mem : (u i : F) ∈ D.valRing :=
            (D.mem_valRing _).2 (Or.inr ⟨(u i).ne_zero, by simp [hu i]⟩)
          let hne : D.res ⟨(u i : F), mem⟩ ≠ 0 := by
            intro hz
            rcases (D.res_eq_zero _).1 hz with h0 | ⟨hx, hpos⟩
            · exact (u i).ne_zero h0
            · have heq : Units.mk0 (⟨(u i : F), mem⟩ : D.valRing).1 hx = u i := by ext; rfl
              rw [heq, hu i] at hpos
              omega
          Units.mk0 (D.res ⟨(u i : F), mem⟩) hne)) ∧
  (∀ (u : Fin (n + 1) → Fˣ), (∀ i, D.v (u i) = 0) → bd (milnorSymbol u) = 0)

theorem main :
    ∀ (n : ℕ) (F₁ k₁ : Type) [Field F₁] [Field k₁] (D₁ : DVData F₁ k₁)
      (F₂ k₂ : Type) [Field F₂] [Field k₂] (D₂ : DVData F₂ k₂)
      (φ : DVHom D₁ D₂)
      (mapHi : MilnorK (n + 1) F₁ →+ MilnorK (n + 1) F₂)
      (mapLo : MilnorK n k₁ →+ MilnorK n k₂)
      (bd₁ : MilnorK (n + 1) F₁ →+ MilnorK n k₁)
      (bd₂ : MilnorK (n + 1) F₂ →+ MilnorK n k₂),
      IsMilnorMap φ.toRingHom mapHi →
      IsMilnorMap φ.resRingHom mapLo →
      IsMilnorBoundary n D₁ bd₁ →
      IsMilnorBoundary n D₂ bd₂ →
      bd₂.comp mapHi = mapLo.comp bd₁ := by
  sorry

end OMA.S_mo_297390
