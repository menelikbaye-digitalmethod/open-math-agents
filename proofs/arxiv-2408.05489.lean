import OMAStatements.S_arxiv_2408_05489
-- Credit: @Oceanswave

/-!
By subgroup closure induction on the generators of the concise augmentation,
each group element descends along the surjective kei morphism `f` to a unique
element of `K.inner`. This constructs the unique compatible homomorphism
`G →* K.inner`, and closure induction on `K.inner` proves surjectivity.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_05489.main := by
  intro X Y G _ _ A K f hgen hf hhom
  have hex : ∀ g : G, ∃ σ : K.inner, ∀ x : X, σ.val (f x) = f (g • x) := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range A.element) := hgen.symm ▸ Subgroup.mem_top g
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨a, rfl⟩
      exact ⟨K.innerTranslation (f a), fun x => (hhom a x).symm⟩
    · exact ⟨1, fun x => by rw [one_smul]; rfl⟩
    · rintro g1 g2 _ _ ⟨σ1, h1⟩ ⟨σ2, h2⟩
      exact ⟨σ1 * σ2, fun x => by rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, h2, h1, mul_smul]⟩
    · rintro g1 _ ⟨σ, h⟩
      refine ⟨σ⁻¹, fun x => ?_⟩
      have h1 : σ.val (f (g1⁻¹ • x)) = f x := by
        rw [h, ← mul_smul, mul_inv_cancel, one_smul]
      calc (σ⁻¹).val (f x) = (σ⁻¹).val (σ.val (f (g1⁻¹ • x))) := by rw [h1]
        _ = (σ⁻¹ * σ).val (f (g1⁻¹ • x)) := by rw [Subgroup.coe_mul, Equiv.Perm.mul_apply]
        _ = f (g1⁻¹ • x) := by rw [inv_mul_cancel]; rfl
  have huniq : ∀ {σ1 σ2 : K.inner}, (∀ x : X, σ1.val (f x) = σ2.val (f x)) → σ1 = σ2 :=
    fun h => Subtype.ext (Equiv.ext fun y => by obtain ⟨x, rfl⟩ := hf y; exact h x)
  let ρ : G →* K.inner :=
    { toFun := fun g => (hex g).choose
      map_one' := huniq fun x => by rw [(hex 1).choose_spec, one_smul]; rfl
      map_mul' := fun g1 g2 => huniq fun x => by
        rw [(hex (g1 * g2)).choose_spec, mul_smul, ← (hex g1).choose_spec,
          ← (hex g2).choose_spec, Subgroup.coe_mul, Equiv.Perm.mul_apply] }
  refine ⟨⟨ρ, ⟨fun x => huniq fun y => by
      change ((hex (A.element x)).choose).val (f y) = (K.innerTranslation (f x)).val (f y)
      rw [(hex (A.element x)).choose_spec, hhom]; rfl,
    fun g x => (hex g).choose_spec x⟩,
    fun ρ' ⟨_, hact'⟩ => MonoidHom.ext fun g => huniq fun x => by
      change (ρ' g).val (f x) = ((hex g).choose).val (f x)
      rw [hact', (hex g).choose_spec]⟩, ?_⟩
  intro ρ' htr ⟨τ, hτ⟩
  dsimp only [OMA.S_arxiv_2408_05489.Kei.inner] at hτ
  refine Subgroup.closure_induction (p := fun τ' hτ' => ∃ g : G, ρ' g = ⟨τ', hτ'⟩)
    ?_ ?_ ?_ ?_ hτ
  · rintro _ ⟨y, rfl⟩; obtain ⟨x, rfl⟩ := hf y; exact ⟨A.element x, htr x⟩
  · exact ⟨1, map_one ρ'⟩
  · rintro _ _ _ _ ⟨g1, h1⟩ ⟨g2, h2⟩; exact ⟨g1 * g2, by rw [map_mul, h1, h2]; rfl⟩
  · rintro _ _ ⟨g1, h1⟩; exact ⟨g1⁻¹, by rw [map_inv, h1]; rfl⟩
