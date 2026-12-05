import Mathlib

/-!
# Quotient of projective space `ℙⁿ` by the symmetric group `S_{n+1}`

Source: https://mathoverflow.net/questions/428874 (bernardorim, 20 August 2022)

The question (MathOverflow 428874):
The projective space `ℙⁿ` of dimension `n` over a field (take `ℂ` for simplicity) can be viewed
as the space of homogeneous coordinates `[x₀ : ⋯ : xₙ]` in the `n + 1` variables
`x₀, ..., xₙ ∈ ℂ`. Can we describe, in simple terms, the geometry of the quotient space
`ℙⁿ / S_{n+1}` where we consider the natural action of the symmetric group on `n + 1` elements,
`S_{n+1}`, by permutation of all coordinates? Is this a toric variety?
In particular, the quotient `ℙ¹ / S₂` appears to be `ℙ¹` again; how does this work in general?

What is stated:
1. For every `n : ℕ`, the elementary symmetric polynomials `(e₁, e₂, ..., eₙ₊₁)` induce a
   homeomorphism `ℙⁿ(ℂ) / S_{n+1} ≃ₜ ℙ(1, 2, ..., n + 1)` from the quotient of complex projective
   space by coordinate permutations to the complex weighted projective space with weights
   `(1, 2, ..., n + 1)`.
2. Algebraically (describing the projective GIT quotient `Proj(ℂ[x₀, ..., xₙ]^{S_{n+1}})`), the
   fundamental theorem isomorphism `MvPolynomial.esymmAlgEquiv` between `ℂ[y₀, ..., yₙ]` and the
   subalgebra of symmetric polynomials `MvPolynomial.symmetricSubalgebra (Fin (n + 1)) ℂ` is a
   graded `ℂ`-algebra isomorphism when `yᵢ` is given weight `i + 1` (the homogeneous coordinate
   ring of `ℙ(1, 2, ..., n + 1)`).
3. `ℙ(1, 2, ..., n + 1)` is a toric variety: the complex algebraic torus `(ℂˣ)ⁿ` acts continuously
   on `ℙ(1, 2, ..., n + 1)` (`t • [w₀ : w₁ : ⋯ : wₙ] = [w₀ : t₀ w₁ : ⋯ : tₙ₋₁ wₙ]`) and the
   orbit map of `[1 : ⋯ : 1]` is a dense open topological embedding `(ℂˣ)ⁿ ↪ ℙ(1, 2, ..., n + 1)`.
4. In dimension `n = 1`, `ℙ¹(ℂ) / S₂ ≃ₜ ℙ¹(ℂ)` (since `ℙ(1, 2) ≃ₜ ℙ¹(ℂ)`).

Reading choices:
* `ProjSpace n` is defined directly as `Quotient (projectivizationSetoid ℂ (Fin (n + 1) → ℂ))`
  (definitionally equal to Mathlib's `Projectivization ℂ (Fin (n + 1) → ℂ)`), inheriting the
  standard quotient topology from `ℂⁿ⁺¹ \ {0}`.
* `ProjSymQuot n` is the quotient of `ProjSpace n` by the coordinate-permutation action of
  `Equiv.Perm (Fin (n + 1))`, with the quotient topology.
* `WeightedProj n` is the quotient of `ℂⁿ⁺¹ \ {0}` by the weighted `ℂˣ`-action
  `(c •_w w)ᵢ = cⁱ⁺¹ * wᵢ` (`i : Fin (n + 1)`), with the quotient topology.
-/

namespace OMA.S_mo_428874

noncomputable section

/-- The complex projective space `ℙⁿ(ℂ)` as the quotient of nonzero vectors in `ℂⁿ⁺¹`
by the scalar action of `ℂˣ`, equipped with the quotient topology. -/
abbrev ProjSpace (n : ℕ) : Type :=
  Quotient (projectivizationSetoid ℂ (Fin (n + 1) → ℂ))

/-- Natural coordinate-permutation action of `S_{n+1}` on `ℙⁿ(ℂ)`:
`σ • [x₀ : ⋯ : xₙ] = [x_{σ⁻¹(0)} : ⋯ : x_{σ⁻¹(n)}]`. -/
def permProjSmul (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : ProjSpace n → ProjSpace n :=
  Quotient.map'
    (fun v => ⟨fun i => v.1 (σ⁻¹ i), fun h => v.2 (funext fun j => by
      have := congrFun h (σ j)
      simpa using this)⟩)
    (by
      rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨c, hc⟩
      refine ⟨c, funext fun i => ?_⟩
      exact congrFun hc (σ⁻¹ i))

/-- Orbit equivalence relation on `ℙⁿ(ℂ)` for the coordinate-permutation action of `S_{n+1}`. -/
def projSymSetoid (n : ℕ) : Setoid (ProjSpace n) where
  r x y := ∃ σ : Equiv.Perm (Fin (n + 1)), permProjSmul n σ y = x
  iseqv :=
    { refl := fun x => ⟨1, Quotient.inductionOn' x fun _ => rfl⟩
      symm := fun {x y} ⟨σ, hσ⟩ => ⟨σ⁻¹, by
        rw [← hσ]
        refine Quotient.inductionOn' y fun v => ?_
        apply Quotient.sound
        exact ⟨1, funext fun i => by simp⟩⟩
      trans := fun {x y z} ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ * τ, by
        rw [← hσ, ← hτ]
        refine Quotient.inductionOn' z fun v => ?_
        apply Quotient.sound
        exact ⟨1, funext fun i => by simp⟩⟩ }

/-- The quotient space `ℙⁿ(ℂ) / S_{n+1}`, equipped with the quotient topology. -/
abbrev ProjSymQuot (n : ℕ) : Type :=
  Quotient (projSymSetoid n)

/-- Canonical projection from `ℂⁿ⁺¹ \ {0}` to `ℙⁿ(ℂ) / S_{n+1}`. -/
def toProjSymQuot {n : ℕ} (v : { v : Fin (n + 1) → ℂ // v ≠ 0 }) : ProjSymQuot n :=
  Quotient.mk (projSymSetoid n) (Quotient.mk (projectivizationSetoid ℂ (Fin (n + 1) → ℂ)) v)

/-- Weighted scalar multiplication of `c : ℂ` on `ℂⁿ⁺¹` with weights `(1, 2, ..., n + 1)`:
`(wsmul c w)ᵢ = cⁱ⁺¹ * wᵢ`. -/
def wsmul {n : ℕ} (c : ℂ) (w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => c ^ (i.val + 1) * w i

/-- Orbit equivalence relation on `ℂⁿ⁺¹ \ {0}` for the weighted projective space
`ℙ(1, 2, ..., n + 1)`. -/
def weightedProjSetoid (n : ℕ) : Setoid { v : Fin (n + 1) → ℂ // v ≠ 0 } where
  r u v := ∃ c : ℂˣ, wsmul (c : ℂ) v.1 = u.1
  iseqv :=
    { refl := fun u => ⟨1, funext fun i => by simp [wsmul]⟩
      symm := fun {u v} ⟨c, hc⟩ => ⟨c⁻¹, funext fun i => by
        have hi := congrFun hc i
        simp only [wsmul] at hi ⊢
        rw [← hi, ← mul_assoc, ← mul_pow, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero,
          one_pow, one_mul]⟩
      trans := fun {u v w} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ⟨c₁ * c₂, funext fun i => by
        have hi₁ := congrFun h₁ i
        have hi₂ := congrFun h₂ i
        simp only [wsmul] at hi₁ hi₂ ⊢
        rw [Units.val_mul, mul_pow, mul_assoc, hi₂, hi₁]⟩ }

/-- The complex weighted projective space `ℙ(1, 2, ..., n + 1)`, equipped with the
quotient topology. -/
abbrev WeightedProj (n : ℕ) : Type :=
  Quotient (weightedProjSetoid n)

/-- Canonical projection from `ℂⁿ⁺¹ \ {0}` to `ℙ(1, 2, ..., n + 1)`. -/
def toWeightedProj {n : ℕ} (v : { v : Fin (n + 1) → ℂ // v ≠ 0 }) : WeightedProj n :=
  Quotient.mk (weightedProjSetoid n) v

/-- The vector of elementary symmetric polynomials `(e₁(v), e₂(v), ..., eₙ₊₁(v))`
evaluated at `v : Fin (n + 1) → ℂ`. -/
def esymmVec {n : ℕ} (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => MvPolynomial.aeval v (MvPolynomial.esymm (Fin (n + 1)) ℂ (i.val + 1))

/-- Action of the complex algebraic torus `(ℂˣ)ⁿ` on `ℙ(1, 2, ..., n + 1)`:
`t • [w₀ : w₁ : ⋯ : wₙ] = [w₀ : t₀ w₁ : ⋯ : tₙ₋₁ wₙ]`. -/
def weightedTorusSmul (n : ℕ) (t : Fin n → ℂˣ) : WeightedProj n → WeightedProj n :=
  Quotient.map'
    (fun w =>
      ⟨Fin.cons (w.1 0) (fun i => (t i : ℂ) * w.1 i.succ), fun h => w.2 (funext fun j => by
        refine Fin.cases ?_ (fun i => ?_) j
        · exact congrFun h 0
        · have hi := congrFun h i.succ
          simp only [Fin.cons_succ, Pi.zero_apply, mul_eq_zero] at hi
          exact hi.resolve_left (t i).ne_zero)⟩)
    (by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ ⟨c, hc⟩
      refine ⟨c, funext fun j => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa [wsmul] using congrFun hc 0
      · have hi := congrFun hc i.succ
        simp only [wsmul, Fin.cons_succ] at hi ⊢
        rw [← hi]; ring)

/-- `MulAction` instance packaging `weightedTorusSmul n` as a group action of `(ℂˣ)ⁿ`
on `WeightedProj n`. -/
instance weightedTorusAction (n : ℕ) : MulAction (Fin n → ℂˣ) (WeightedProj n) where
  smul := weightedTorusSmul n
  one_smul x := Quotient.inductionOn' x fun w => by
    apply Quotient.sound
    exact ⟨1, funext fun j => Fin.cases (by simp [wsmul]) (fun i => by simp [wsmul]) j⟩
  mul_smul t₁ t₂ x := Quotient.inductionOn' x fun w => by
    apply Quotient.sound
    refine ⟨1, funext fun j => Fin.cases (by simp [wsmul]) (fun i => ?_) j⟩
    simp only [wsmul, Fin.cons_succ, Units.val_one, one_pow, one_mul, Pi.mul_apply, Units.val_mul]
    ring

/-- The basepoint `[1 : 1 : ⋯ : 1]` in `ℙ(1, 2, ..., n + 1)`. -/
def weightedBasepoint (n : ℕ) : WeightedProj n :=
  toWeightedProj ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0)⟩

/-- For every `n : ℕ`:
1. The elementary symmetric polynomials `(e₁, ..., eₙ₊₁)` induce a homeomorphism
   `ℙⁿ(ℂ) / S_{n+1} ≃ₜ ℙ(1, 2, ..., n + 1)`.
2. The fundamental theorem isomorphism `MvPolynomial.esymmAlgEquiv` identifies the weighted
   polynomial ring `ℂ[y₀, ..., yₙ]` (with weights `1, 2, ..., n + 1`) as a graded `ℂ`-algebra
   with the `S_{n+1}`-invariant subalgebra `ℂ[x₀, ..., xₙ]^{S_{n+1}}`.
3. `ℙ(1, 2, ..., n + 1)` carries a continuous action of the algebraic torus `(ℂˣ)ⁿ`
   (`weightedTorusAction n`) whose orbit of `[1 : ⋯ : 1]` is an open dense topological
   embedding of `(ℂˣ)ⁿ` (exhibiting its toric variety structure).
4. In dimension `n = 1`, `ℙ¹(ℂ) / S₂ ≃ₜ ℙ¹(ℂ)`. -/
theorem main :
    (∀ n : ℕ, ∃ h : ProjSymQuot n ≃ₜ WeightedProj n,
      ∀ v : { v : Fin (n + 1) → ℂ // v ≠ 0 },
        ∃ hv : esymmVec v.1 ≠ 0,
          h (toProjSymQuot v) = toWeightedProj ⟨esymmVec v.1, hv⟩) ∧
    (∀ (n d : ℕ) (p : MvPolynomial (Fin (n + 1)) ℂ),
      MvPolynomial.IsWeightedHomogeneous (fun i : Fin (n + 1) => i.val + 1) p d ↔
        MvPolynomial.IsHomogeneous
          ((MvPolynomial.esymmAlgEquiv (Fin (n + 1)) ℂ (Fintype.card_fin (n + 1)) p).val) d) ∧
    (∀ n : ℕ,
      Continuous (fun p : (Fin n → ℂˣ) × WeightedProj n => p.1 • p.2) ∧
      Topology.IsOpenEmbedding (fun t : Fin n → ℂˣ => t • weightedBasepoint n) ∧
      DenseRange (fun t : Fin n → ℂˣ => t • weightedBasepoint n)) ∧
    Nonempty (ProjSymQuot 1 ≃ₜ ProjSpace 1) := by
  sorry

end

end OMA.S_mo_428874
