import OMAStatements.S_mo_383213

namespace OMA.S_mo_383213

section Helpers

private lemma commensurable_inf_right {G : Type*} [Group G] {A B C : Subgroup G}
    (h : A.Commensurable B) : (A ⊓ C).Commensurable (B ⊓ C) := by
  have aux : ∀ {X Y Z : Subgroup G}, X.relIndex Y ≠ 0 → (X ⊓ Z).relIndex (Y ⊓ Z) ≠ 0 := by
    intro X Y Z hXY
    have : Finite (↥Y ⧸ X.subgroupOf Y) := Nat.finite_of_card_ne_zero hXY
    let f : ↥(Y ⊓ Z) ⧸ (X ⊓ Z).subgroupOf (Y ⊓ Z) → ↥Y ⧸ X.subgroupOf Y :=
      Quotient.lift (fun y : ↥(Y ⊓ Z) => QuotientGroup.mk (s := X.subgroupOf Y) ⟨y.1, y.2.1⟩) (by
        intro a b hab
        apply QuotientGroup.eq.mpr
        exact (QuotientGroup.leftRel_apply.mp hab).1)
    have hf : Function.Injective f := by
      intro x y hxy
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          apply QuotientGroup.eq.mpr
          have h' : (⟨a.1, a.2.1⟩ : ↥Y)⁻¹ * ⟨b.1, b.2.1⟩ ∈ X.subgroupOf Y :=
            QuotientGroup.eq.mp hxy
          exact ⟨h', Z.mul_mem (Z.inv_mem a.2.2) b.2.2⟩
    have : Finite (↥(Y ⊓ Z) ⧸ (X ⊓ Z).subgroupOf (Y ⊓ Z)) := Finite.of_injective f hf
    exact Nat.card_pos.ne'
  exact ⟨aux h.1, aux h.2⟩

private lemma mem_normalizer_iff_forall_mul_mem {G : Type*} [Group G]
    (H : Subgroup G) [Finite H] (g : G) :
    g ∈ Subgroup.normalizer (H : Set G) ↔ ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
  constructor
  · intro hg h hh
    have := (Subgroup.mem_normalizer_iff.mp hg) h
    exact this.mp hh
  · intro hconj
    let φ : H → H := fun x => ⟨g * x.1 * g⁻¹, hconj x.1 x.2⟩
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      apply Subtype.ext
      have h' : g * x.1 * g⁻¹ = g * y.1 * g⁻¹ := congrArg Subtype.val hxy
      exact mul_left_cancel (mul_right_cancel h')
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · intro hx
      exact hconj x hx
    · intro hgx
      obtain ⟨⟨y, hy⟩, hy_eq⟩ := hφ_surj ⟨g * x * g⁻¹, hgx⟩
      have h' : g * y * g⁻¹ = g * x * g⁻¹ := congrArg Subtype.val hy_eq
      have hxy : y = x := mul_left_cancel (mul_right_cancel h')
      exact hxy ▸ hy

private noncomputable def evalGL {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℚ) :
    MvPolynomial (Fin n × Fin n) ℚ →+* ℚ :=
  MvPolynomial.eval (fun ij : Fin n × Fin n => (g : Matrix (Fin n) (Fin n) ℚ) ij.1 ij.2)

private noncomputable def commEntryPoly {n : ℕ}
    (h k : Matrix.GeneralLinearGroup (Fin n) ℚ) (i j : Fin n) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  ∑ l : Fin n, MvPolynomial.X (i, l) * MvPolynomial.C ((h : Matrix (Fin n) (Fin n) ℚ) l j) -
  ∑ l : Fin n, MvPolynomial.C ((k : Matrix (Fin n) (Fin n) ℚ) i l) * MvPolynomial.X (l, j)

private lemma evalGL_commEntryPoly {n : ℕ}
    (g h k : Matrix.GeneralLinearGroup (Fin n) ℚ) (i j : Fin n) :
    evalGL g (commEntryPoly h k i j) =
      ((g : Matrix (Fin n) (Fin n) ℚ) * (h : Matrix (Fin n) (Fin n) ℚ)) i j -
      ((k : Matrix (Fin n) (Fin n) ℚ) * (g : Matrix (Fin n) (Fin n) ℚ)) i j := by
  simp [evalGL, commEntryPoly, Matrix.mul_apply]

private lemma isAlgebraicOverQ_inf_normalizer {n : ℕ}
    {G H' : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ)}
    (hG : IsAlgebraicOverQ G) [Finite H'] :
    IsAlgebraicOverQ (G ⊓ Subgroup.normalizer (H' : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))) := by
  classical
  obtain ⟨S, hS⟩ := hG
  let F : Finset (Matrix.GeneralLinearGroup (Fin n) ℚ) := (Set.toFinite (H' : Set _)).toFinset
  have hmemF : ∀ x, x ∈ F ↔ x ∈ H' := fun x => Set.Finite.mem_toFinset _
  let Q : Matrix.GeneralLinearGroup (Fin n) ℚ → (↥F → Fin n × Fin n) →
      MvPolynomial (Fin n × Fin n) ℚ :=
    fun h f => ∏ k : ↥F, commEntryPoly h k.1 (f k).1 (f k).2
  let S' : Set (MvPolynomial (Fin n × Fin n) ℚ) :=
    S ∪ {p | ∃ (h : Matrix.GeneralLinearGroup (Fin n) ℚ) (_ : h ∈ F)
      (f : ↥F → Fin n × Fin n), p = Q h f}
  refine ⟨S', fun g => ?_⟩
  have hQ_iff : ∀ h : Matrix.GeneralLinearGroup (Fin n) ℚ,
      (∃ k ∈ H', (g : Matrix (Fin n) (Fin n) ℚ) * (h : Matrix (Fin n) (Fin n) ℚ) =
        (k : Matrix (Fin n) (Fin n) ℚ) * (g : Matrix (Fin n) (Fin n) ℚ)) ↔
      ∀ f : ↥F → Fin n × Fin n, evalGL g (Q h f) = 0 := by
    intro h
    constructor
    · rintro ⟨k, hk, hEq⟩ f
      simp only [Q, map_prod]
      apply Finset.prod_eq_zero (i := ⟨k, (hmemF k).mpr hk⟩) (Finset.mem_univ _)
      rw [evalGL_commEntryPoly, hEq, sub_self]
    · intro hAll
      by_contra hNot
      push Not at hNot
      have hEx : ∀ k : ↥F, ∃ ij : Fin n × Fin n,
          evalGL g (commEntryPoly h k.1 ij.1 ij.2) ≠ 0 := by
        intro k
        have hne := hNot k.1 ((hmemF k.1).mp k.2)
        by_contra hEq
        push Not at hEq
        apply hne
        ext i j
        have := hEq (i, j)
        rw [evalGL_commEntryPoly, sub_eq_zero] at this
        exact this
      choose f hf using hEx
      have hne0 : evalGL g (Q h f) ≠ 0 := by
        simp only [Q, map_prod]
        exact Finset.prod_ne_zero_iff.mpr (fun k _ => hf k)
      exact hne0 (hAll f)
  have hNorm_iff :
      g ∈ Subgroup.normalizer (H' : Set (Matrix.GeneralLinearGroup (Fin n) ℚ)) ↔
      ∀ h ∈ F, ∀ f : ↥F → Fin n × Fin n, evalGL g (Q h f) = 0 := by
    rw [mem_normalizer_iff_forall_mul_mem]
    constructor
    · intro hg h hh
      rw [← hQ_iff h]
      refine ⟨g * h * g⁻¹, hg h ((hmemF h).mp hh), ?_⟩
      simp
    · intro hAll h hh
      obtain ⟨k, hk, hEq⟩ := (hQ_iff h).mpr (hAll h ((hmemF h).mpr hh))
      have hEqGL : g * h = k * g := by
        apply Units.ext
        simpa using hEq
      have hconj : g * h * g⁻¹ = k := by
        rw [hEqGL, mul_inv_cancel_right]
      exact hconj ▸ hk
  constructor
  · rintro ⟨hgG, hgN⟩ p (hpS | ⟨h, hh, f, rfl⟩)
    · exact (hS g).mp hgG p hpS
    · exact (hNorm_iff.mp hgN) h hh f
  · intro hp
    refine ⟨(hS g).mpr (fun p hpS => hp p (Or.inl hpS)), ?_⟩
    exact hNorm_iff.mpr (fun h hh f => hp (Q h f) (Or.inr ⟨h, hh, f, rfl⟩))

end Helpers

end OMA.S_mo_383213

theorem OMA.solution : type_of% @OMA.S_mo_383213.main := by
  intro Γ _ hΓ H hH
  obtain ⟨n, G, hG_alg, ι, hι_inj, hι_le, hcomm⟩ := hΓ
  let H' : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ) := H.map ι
  have : Finite H' := by
    let e : H → H' := fun x => ⟨ι x.1, x.1, x.2, rfl⟩
    have he : Function.Surjective e := by
      rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact Finite.of_surjective e he
  let N' : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ) :=
    Subgroup.normalizer (H' : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
  let G' : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℚ) := G ⊓ N'
  have hG'_alg : OMA.S_mo_383213.IsAlgebraicOverQ G' :=
    OMA.S_mo_383213.isAlgebraicOverQ_inf_normalizer hG_alg
  let N : Subgroup Γ := Subgroup.normalizer (H : Set Γ)
  let ι' : N →* Matrix.GeneralLinearGroup (Fin n) ℚ := ι.comp N.subtype
  have hι'_inj : Function.Injective ι' := hι_inj.comp Subtype.val_injective
  have hι'_range : ι'.range = ι.range ⊓ G' := by
    ext x
    constructor
    · rintro ⟨⟨γ, hγ⟩, rfl⟩
      refine ⟨⟨γ, rfl⟩, hι_le ⟨γ, rfl⟩, ?_⟩
      change ι γ ∈ Subgroup.normalizer (H' : Set (Matrix.GeneralLinearGroup (Fin n) ℚ))
      rw [OMA.S_mo_383213.mem_normalizer_iff_forall_mul_mem]
      rintro _ ⟨h, hh, rfl⟩
      have hgh : γ * h * γ⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp hγ h).mp hh
      refine ⟨γ * h * γ⁻¹, hgh, ?_⟩
      simp [map_mul, map_inv]
    · rintro ⟨⟨γ, rfl⟩, _, hN'⟩
      have hγ : γ ∈ N := by
        rw [Subgroup.mem_normalizer_iff]
        intro h
        have hmem_map : ∀ y : Γ, ι y ∈ H' ↔ y ∈ H := by
          intro y
          constructor
          · rintro ⟨z, hz, hzy⟩
            exact hι_inj hzy ▸ hz
          · intro hy
            exact ⟨y, hy, rfl⟩
        have hconj := (Subgroup.mem_normalizer_iff.mp hN') (ι h)
        rw [← map_inv, ← map_mul, ← map_mul, hmem_map, hmem_map] at hconj
        exact hconj
      exact ⟨⟨γ, hγ⟩, rfl⟩
  have hι'_le : ι'.range ≤ G' := by
    rw [hι'_range]
    exact inf_le_right
  have hcomm' : ι'.range.Commensurable (G' ⊓ OMA.S_mo_383213.intPoints n) := by
    have hEq : G' ⊓ OMA.S_mo_383213.intPoints n = (G ⊓ OMA.S_mo_383213.intPoints n) ⊓ G' := by
      ext x
      simp only [Subgroup.mem_inf, G']
      tauto
    rw [hι'_range, hEq]
    exact OMA.S_mo_383213.commensurable_inf_right hcomm
  exact ⟨n, G', hG'_alg, ι', hι'_inj, hι'_le, hcomm'⟩
