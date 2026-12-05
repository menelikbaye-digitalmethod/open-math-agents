import OMAStatements.S_mo_70139
import Mathlib

-- Credit: @Oceanswave
/-! Disproof of `mo-70139`: on `G = Multiplicative ℝ × DiscReal` (Euclidean × discrete), the swap
automorphism is discontinuous, so the semidirect product `G ⋊ ℤˣ` admits no group topology making
the inclusion `G → G ⋊ ℤˣ` a topological embedding. -/

private def DiscReal : Type := Multiplicative ℝ
private instance : Group DiscReal := inferInstanceAs (Group (Multiplicative ℝ))
private instance : TopologicalSpace DiscReal := ⊥
private instance : DiscreteTopology DiscReal := ⟨rfl⟩
private def toDisc : Multiplicative ℝ ≃* DiscReal := MulEquiv.refl _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_70139.main) := by
  intro h
  let G := Multiplicative ℝ × DiscReal
  let swap : MulAut G :=
    { toFun := fun p => (toDisc.symm p.2, toDisc p.1)
      invFun := fun p => (toDisc.symm p.2, toDisc p.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hneg : (-1 : ℤˣ) * (-1 : ℤˣ) = 1 := by decide
  let φ : ℤˣ →* MulAut G :=
    { toFun := fun u => if u = 1 then 1 else swap
      map_one' := if_pos rfl
      map_mul' := fun u v => by
        rcases Int.units_eq_one_or u with rfl | rfl <;>
        rcases Int.units_eq_one_or v with rfl | rfl
        · rw [mul_one, if_pos rfl, one_mul]
        · rw [one_mul, if_pos rfl, one_mul]
        · rw [mul_one, if_pos rfl, mul_one]
        · rw [hneg, if_pos rfl, if_neg hne]; exact MulEquiv.ext fun _ => rfl }
  let E := SemidirectProduct G ℤˣ φ
  rcases h G ℤˣ E SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective
    SemidirectProduct.range_inl_eq_ker_rightHom.symm with ⟨t, htG, hi, _, _⟩
  let _ : TopologicalSpace E := t
  have : IsTopologicalGroup E := htG
  have hconj : (SemidirectProduct.inl : G → E) ∘ swap =
      fun g => SemidirectProduct.inr (-1 : ℤˣ) * SemidirectProduct.inl g *
        SemidirectProduct.inr (-1 : ℤˣ) := funext fun g => by
    apply SemidirectProduct.ext
    · change swap g = 1 * φ (-1) g * φ ((-1) * 1) 1
      rw [one_mul, map_one, mul_one]
      change swap g = (if (-1 : ℤˣ) = 1 then 1 else swap) g
      rw [if_neg hne]
    · change (1 : ℤˣ) = (-1) * 1 * (-1)
      rw [mul_one, hneg]
  have hcont : Continuous (swap : G → G) := by
    rw [hi.toIsInducing.continuous_iff, hconj]
    have hinl : Continuous (SemidirectProduct.inl : G → E) :=
      hi.toIsInducing.continuous_iff.mp continuous_id
    exact (continuous_const.mul hinl).mul continuous_const
  let j : ℝ → G := fun x => (Multiplicative.ofAdd x, (1 : DiscReal))
  have hU : IsOpen ((Set.univ : Set (Multiplicative ℝ)) ×ˢ ({(1 : DiscReal)} : Set DiscReal)) :=
    isOpen_univ.prod (isOpen_discrete _)
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := by
    have hset : ({(0 : ℝ)} : Set ℝ) = (swap ∘ j) ⁻¹' (Set.univ ×ˢ {(1 : DiscReal)}) := by
      ext x
      change x = 0 ↔ True ∧ toDisc (Multiplicative.ofAdd x) = (1 : DiscReal)
      rw [true_and, toDisc.map_eq_one_iff]
      exact ⟨fun hx => hx ▸ rfl, fun hx => congrArg Multiplicative.toAdd hx⟩
    rw [hset]
    exact (hcont.comp (continuous_ofAdd.prodMk continuous_const)).isOpen_preimage _ hU
  rcases Metric.isOpen_iff.mp hopen 0 rfl with ⟨ε, hε, hball⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have h0 : ε / 2 = 0 := hball hmem
  linarith
