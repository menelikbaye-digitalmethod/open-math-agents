import OMAStatements.S_mo_163041

/-!
The statement is false: for finite `A` and `G`, an extension whose middle group is isomorphic to
the middle group of a split extension with the same action is itself split.

Counting argument.  Let `S₁` be split by `s` and let `S₂` induce the same action.  Fix a group
homomorphism `φ : G → G`.  The homomorphisms `G → E₂` lying over `φ` are, once one of them `ψ₀` is
chosen, in bijection with the crossed homomorphisms `c : G → A` for the action twisted by `φ`,
through `ψ g = c g * ψ₀ g`.  The homomorphisms `G → E₁` over `φ` are in bijection with the same
crossed homomorphisms through `c g * s (φ g)`.  Choosing a base point `ψ₀` over every `φ` that has
one therefore gives an injection `Hom(G, E₂) → Hom(G, E₁)` which commutes with the projections to
`Hom(G, G)`.

If `E₁ ≃* E₂`, composing with the bijection `Hom(G, E₁) ≃ Hom(G, E₂)` gives an injective self-map
of the finite set `Hom(G, E₁)`.  It is surjective, so `s` is the image of some `ψ : G → E₂`, and
`ψ` lies over the identity of `G`: it is a splitting of `S₂`.
-/

namespace MO163041

variable {A G E₁ E₂ : Type} [CommGroup A] [Group G] [Group E₁] [Group E₂]

theorem exists_inl {E : Type} [Group E] (S : GroupExtension A E G) {x : E}
    (h : S.rightHom x = 1) : ∃ a, S.inl a = x := by
  have h1 : x ∈ S.rightHom.ker := h
  rw [← S.range_inl_eq_ker_rightHom] at h1
  exact h1

variable (S₁ : GroupExtension A E₁ G) (S₂ : GroupExtension A E₂ G)

/-- The element of `A` measuring the difference of two lifts of the same map. -/
noncomputable def dcoch (ψ ψ₀ : G →* E₂) (g : G) : A :=
  Function.invFun S₂.inl (ψ g * (ψ₀ g)⁻¹)

theorem inl_dcoch {ψ ψ₀ : G →* E₂} (h : S₂.rightHom.comp ψ₀ = S₂.rightHom.comp ψ) (g : G) :
    S₂.inl (dcoch S₂ ψ ψ₀ g) = ψ g * (ψ₀ g)⁻¹ := by
  apply Function.invFun_eq
  apply exists_inl
  have h1 : S₂.rightHom (ψ₀ g) = S₂.rightHom (ψ g) := DFunLike.congr_fun h g
  rw [map_mul, map_inv, h1, mul_inv_cancel]

theorem dcoch_mul {ψ ψ₀ : G →* E₂} (h : S₂.rightHom.comp ψ₀ = S₂.rightHom.comp ψ) (g k : G) :
    dcoch S₂ ψ ψ₀ (g * k) = dcoch S₂ ψ ψ₀ g * S₂.conjAct (ψ₀ g) (dcoch S₂ ψ ψ₀ k) := by
  apply S₂.inl_injective
  rw [map_mul S₂.inl, inl_dcoch S₂ h (g * k), inl_dcoch S₂ h g, S₂.inl_conjAct_comm,
    inl_dcoch S₂ h k, map_mul ψ, map_mul ψ₀]
  group

theorem dcoch_one {ψ ψ₀ : G →* E₂} (h : S₂.rightHom.comp ψ₀ = S₂.rightHom.comp ψ) :
    dcoch S₂ ψ ψ₀ 1 = 1 := by
  apply S₂.inl_injective
  rw [inl_dcoch S₂ h 1, map_one ψ, map_one ψ₀, map_one S₂.inl, inv_one, mul_one]

theorem rightHom_split (s : S₁.Splitting) (g : G) : S₁.rightHom (s.toMonoidHom g) = g :=
  s.rightHom_splitting g

/-- A lift `ψ` to `E₂`, measured against the base point `ψ₀`, transported to `E₁`. -/
noncomputable def transport (s : S₁.Splitting)
    (hact : ∀ (e₁ : E₁) (e₂ : E₂), S₁.rightHom e₁ = S₂.rightHom e₂ → S₁.conjAct e₁ = S₂.conjAct e₂)
    (ψ ψ₀ : G →* E₂) (h : S₂.rightHom.comp ψ₀ = S₂.rightHom.comp ψ) : G →* E₁ where
  toFun g := S₁.inl (dcoch S₂ ψ ψ₀ g) * s.toMonoidHom (S₂.rightHom (ψ g))
  map_one' := by
    rw [dcoch_one S₂ h, map_one S₁.inl, map_one ψ, map_one S₂.rightHom, map_one s.toMonoidHom,
      mul_one]
  map_mul' g k := by
    have h2 : S₂.conjAct (ψ₀ g) = S₁.conjAct (s.toMonoidHom (S₂.rightHom (ψ g))) := by
      symm
      apply hact
      rw [rightHom_split]
      exact (DFunLike.congr_fun h g).symm
    rw [dcoch_mul S₂ h, map_mul S₁.inl, map_mul ψ, map_mul S₂.rightHom, map_mul s.toMonoidHom, h2,
      S₁.inl_conjAct_comm]
    group

theorem transport_apply (s : S₁.Splitting)
    (hact : ∀ (e₁ : E₁) (e₂ : E₂), S₁.rightHom e₁ = S₂.rightHom e₂ → S₁.conjAct e₁ = S₂.conjAct e₂)
    (ψ ψ₀ : G →* E₂) (h : S₂.rightHom.comp ψ₀ = S₂.rightHom.comp ψ) (g : G) :
    transport S₁ S₂ s hact ψ ψ₀ h g =
      S₁.inl (dcoch S₂ ψ ψ₀ g) * s.toMonoidHom (S₂.rightHom (ψ g)) := rfl

theorem rightHom_transport (s : S₁.Splitting)
    (hact : ∀ (e₁ : E₁) (e₂ : E₂), S₁.rightHom e₁ = S₂.rightHom e₂ → S₁.conjAct e₁ = S₂.conjAct e₂)
    (ψ ψ₀ : G →* E₂) (h : S₂.rightHom.comp ψ₀ = S₂.rightHom.comp ψ) (g : G) :
    S₁.rightHom (transport S₁ S₂ s hact ψ ψ₀ h g) = S₂.rightHom (ψ g) := by
  rw [transport_apply, map_mul, S₁.rightHom_inl, one_mul, rightHom_split]

theorem transport_inj (s : S₁.Splitting)
    (hact : ∀ (e₁ : E₁) (e₂ : E₂), S₁.rightHom e₁ = S₂.rightHom e₂ → S₁.conjAct e₁ = S₂.conjAct e₂)
    {ψ χ ψ₀ χ₀ : G →* E₂} (h : S₂.rightHom.comp ψ₀ = S₂.rightHom.comp ψ)
    (hχ : S₂.rightHom.comp χ₀ = S₂.rightHom.comp χ) (h0 : ψ₀ = χ₀)
    (heq : ∀ g, transport S₁ S₂ s hact ψ ψ₀ h g = transport S₁ S₂ s hact χ χ₀ hχ g) :
    ψ = χ := by
  subst h0
  ext g
  have hφ : S₂.rightHom (ψ g) = S₂.rightHom (χ g) := by
    rw [← rightHom_transport S₁ S₂ s hact ψ ψ₀ h g, heq g, rightHom_transport]
  have h1 := heq g
  rw [transport_apply, transport_apply, hφ] at h1
  have h2 : dcoch S₂ ψ ψ₀ g = dcoch S₂ χ ψ₀ g := S₁.inl_injective (mul_right_cancel h1)
  have h3 : ψ g * (ψ₀ g)⁻¹ = χ g * (ψ₀ g)⁻¹ := by
    rw [← inl_dcoch S₂ h g, ← inl_dcoch S₂ hχ g, h2]
  exact mul_right_cancel h3

open Classical in
/-- A chosen lift of `φ` to `E₂`, when there is one. -/
noncomputable def base (φ : G →* G) : G →* E₂ :=
  if h : ∃ ψ : G →* E₂, S₂.rightHom.comp ψ = φ then h.choose else 1

theorem base_spec (ψ : G →* E₂) :
    S₂.rightHom.comp (base S₂ (S₂.rightHom.comp ψ)) = S₂.rightHom.comp ψ := by
  have h : ∃ χ : G →* E₂, S₂.rightHom.comp χ = S₂.rightHom.comp ψ := ⟨ψ, rfl⟩
  rw [base, dif_pos h]
  exact h.choose_spec

theorem splits [Finite A] [Finite G] (s : S₁.Splitting)
    (hact : ∀ (e₁ : E₁) (e₂ : E₂), S₁.rightHom e₁ = S₂.rightHom e₂ → S₁.conjAct e₁ = S₂.conjAct e₂)
    (e : E₁ ≃* E₂) : Nonempty S₂.Splitting := by
  have hfin : Finite E₁ := by
    refine Finite.of_surjective (fun p : A × G => S₁.inl p.1 * s.toMonoidHom p.2) fun x => ?_
    obtain ⟨a, ha⟩ := exists_inl S₁ (x := x * (s.toMonoidHom (S₁.rightHom x))⁻¹) (by
      rw [map_mul, map_inv, rightHom_split, mul_inv_cancel])
    refine ⟨(a, S₁.rightHom x), ?_⟩
    show S₁.inl a * s.toMonoidHom (S₁.rightHom x) = x
    rw [ha, inv_mul_cancel_right]
  have hfin2 : Finite (G →* E₁) := DFunLike.finite _
  let J : (G →* E₂) → (G →* E₁) := fun ψ =>
    transport S₁ S₂ s hact ψ (base S₂ (S₂.rightHom.comp ψ)) (base_spec S₂ ψ)
  let K : (G →* E₁) → (G →* E₂) := fun χ => e.toMonoidHom.comp χ
  have hK : Function.Injective K := by
    intro χ₁ χ₂ h
    ext g
    exact e.injective (DFunLike.congr_fun h g)
  have hJ : Function.Injective J := by
    intro ψ χ h
    have hφ : S₂.rightHom.comp ψ = S₂.rightHom.comp χ := by
      ext g
      have h1 : S₁.rightHom (J ψ g) = S₁.rightHom (J χ g) := by rw [h]
      rwa [rightHom_transport, rightHom_transport] at h1
    exact transport_inj S₁ S₂ s hact (base_spec S₂ ψ) (base_spec S₂ χ) (by rw [hφ])
      (fun g => DFunLike.congr_fun h g)
  have hsurj : Function.Surjective (J ∘ K) := Finite.injective_iff_surjective.mp (hJ.comp hK)
  obtain ⟨χ, hχ⟩ := hsurj s.toMonoidHom
  refine ⟨⟨K χ, fun g => ?_⟩⟩
  have h1 : S₁.rightHom (J (K χ) g) = S₂.rightHom (K χ g) := rightHom_transport _ _ _ _ _ _ _ _
  have h2 : J (K χ) = s.toMonoidHom := hχ
  rw [h2, rightHom_split] at h1
  exact h1.symm

end MO163041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163041.main) := by
  rintro ⟨A, G, E₁, E₂, iA, fA, iG, fG, iE₁, iE₂, S₁, S₂, hact, ⟨s⟩, hns, ⟨e⟩⟩
  obtain ⟨t⟩ := MO163041.splits S₁ S₂ s hact e
  exact hns.false t
