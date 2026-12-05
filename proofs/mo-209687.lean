import OMAStatements.S_mo_209687

/-!
Proof (the Margolis–Sapir–Weil claim holds, by an elementary argument).
Let `φ : F → (ZMod p)^n` be the map to the mod-`p` abelianisation. Since `H` is dense,
`φ(H)` is everything, so pick `h₁, …, hₙ ∈ H` with `φ(hᵢ) = eᵢ` and let `K = ⟨h₁, …, hₙ⟩`.
* `K` is dense: if not, its image in some finite `p`-group quotient `P` lies in a maximal
  subgroup `M`, which is normal of index `p` (finite `p`-groups are nilpotent). The map
  `F → P/M ≅ ZMod p` factors through `φ`, and `φ(K)` is everything, a contradiction
  (Burnside basis theorem).
* `K` has rank `n`: `K` is free (Nielsen–Schreier) on a set `ι`. It is a quotient of the free
  group of rank `n`, so `|ι| ≤ n`, and it maps onto `(ZMod p)^n`, so `n ≤ |ι|`.
-/

open OMA.S_mo_209687

private noncomputable def phi (p : ℕ) (α : Type) [DecidableEq α] :
    FreeGroup α →* Multiplicative (α → ZMod p) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

private theorem factor (p : ℕ) {α : Type} [Fintype α] [DecidableEq α] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] (ψ : FreeGroup α →* Multiplicative V) :
    ∃ χ : Multiplicative (α → ZMod p) →* Multiplicative V, ψ = χ.comp (phi p α) := by
  let w : α → V := fun i => Multiplicative.toAdd (ψ (FreeGroup.of i))
  let L : (α → ZMod p) →+ V :=
    { toFun := fun v => ∑ i, v i • w i
      map_zero' := by simp
      map_add' := by intro a b; simp [add_smul, Finset.sum_add_distrib] }
  refine ⟨AddMonoidHom.toMultiplicative L, ?_⟩
  apply FreeGroup.ext_hom
  intro j
  simp [phi, L, w, Pi.single_apply]

private theorem lift_surj (p : ℕ) [NeZero p] {β : Type} (m : ℕ) (g : β → Multiplicative (Fin m → ZMod p))
    (hg : ∀ i, ∃ b, g b = Multiplicative.ofAdd (Pi.single i 1)) :
    Function.Surjective (FreeGroup.lift g) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  rintro x -
  have hx : x = ∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ZMod p))) ^
      ((Multiplicative.toAdd x) i).val := by
    apply Multiplicative.toAdd.injective
    ext j
    simp [toAdd_prod, toAdd_pow, Finset.sum_apply, Pi.single_apply, -ZMod.natCast_val, Pi.natCast_apply, ZMod.natCast_zmod_val]
  rw [hx]
  refine Subgroup.prod_mem _ fun i _ => Subgroup.pow_mem _ ?_ _
  obtain ⟨b, hb⟩ := hg i
  exact ⟨FreeGroup.of b, by simp [hb]⟩

private theorem card_le (p : ℕ) [hp : Fact p.Prime] {α : Type} [Fintype α] [DecidableEq α]
    (m : ℕ) (ψ : FreeGroup α →* Multiplicative (Fin m → ZMod p))
    (hψ : Function.Surjective ψ) : m ≤ Fintype.card α := by
  obtain ⟨χ, rfl⟩ := factor p ψ
  have hχ : Function.Surjective χ := fun y => by
    obtain ⟨x, hx⟩ := hψ y
    exact ⟨_, hx⟩
  have := Nat.card_le_card_of_surjective χ hχ
  simp at this
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).1 this

theorem OMA.solution : type_of% @OMA.S_mo_209687.main := by
  classical
  intro p hp n H _ hdense
  have : Fact p.Prime := ⟨hp⟩
  set φ := phi p (Fin n) with hφdef
  have hφ : Function.Surjective φ := lift_surj p n _ (fun i => ⟨i, rfl⟩)
  have hcardV : Nat.card (Multiplicative (Fin n → ZMod p)) = p ^ n := by
    simp
  -- the image of `H` mod `p` is everything
  have hHφ : ∀ y, ∃ x ∈ H, φ x = y := by
    let e := QuotientGroup.quotientKerEquivOfSurjective φ hφ
    have hfin : Finite (FreeGroup (Fin n) ⧸ φ.ker) := Finite.of_equiv _ e.symm.toEquiv
    have hpg : IsPGroup p (FreeGroup (Fin n) ⧸ φ.ker) :=
      (IsPGroup.of_card hcardV).of_equiv e.symm
    have hsup := hdense φ.ker hfin hpg
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    have hx : x ∈ H ⊔ φ.ker := hsup ▸ Subgroup.mem_top x
    rw [← Subgroup.comap_map_eq] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    exact ⟨z, hz, hzx⟩
  choose h hmem hval using fun i : Fin n => hHφ (φ (FreeGroup.of i))
  set θ := FreeGroup.lift h with hθ
  have hφθ : φ.comp θ = φ := FreeGroup.ext_hom _ _ fun i => by simp [θ, hval]
  set K := θ.range with hK
  have hKφ : ∀ y, ∃ k ∈ K, φ k = y := by
    intro y
    obtain ⟨x, rfl⟩ := hφ y
    exact ⟨θ x, ⟨x, rfl⟩, by rw [← MonoidHom.comp_apply, hφθ]⟩
  refine ⟨K, FreeGroup.range_lift_le (Set.range_subset_iff.2 hmem), ?_, ?_⟩
  · -- `K` is free of rank `n`
    let eK : K ≃* FreeGroup (IsFreeGroup.Generators K) := IsFreeGroup.toFreeGroup K
    have hθ' : Function.Surjective θ.rangeRestrict := MonoidHom.rangeRestrict_surjective θ
    have hbound : ∀ (m : ℕ) (j : Fin m ↪ IsFreeGroup.Generators K), m ≤ n := by
      intro m j
      let g : IsFreeGroup.Generators K → Multiplicative (Fin m → ZMod p) :=
        Function.extend j (fun i => Multiplicative.ofAdd (Pi.single i 1)) 1
      have hg : Function.Surjective (FreeGroup.lift g) :=
        lift_surj p m g fun i => ⟨j i, j.injective.extend_apply _ _ i⟩
      have := card_le p m ((FreeGroup.lift g).comp (eK.toMonoidHom.comp θ.rangeRestrict))
        (hg.comp (eK.surjective.comp hθ'))
      simpa using this
    have hfinι : Finite (IsFreeGroup.Generators K) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      have := hbound (n + 1) ((Fin.valEmbedding).trans (Infinite.natEmbedding _))
      omega
    letI := Fintype.ofFinite (IsFreeGroup.Generators K)
    have h1 : Fintype.card (IsFreeGroup.Generators K) ≤ n :=
      hbound _ (Fintype.equivFin _).symm.toEmbedding
    have h2 : n ≤ Fintype.card (IsFreeGroup.Generators K) := by
      refine card_le p n (φ.comp (K.subtype.comp eK.symm.toMonoidHom)) ?_
      intro y
      obtain ⟨k, hk, rfl⟩ := hKφ y
      exact ⟨eK ⟨k, hk⟩, by simp⟩
    exact ⟨eK.trans (FreeGroup.freeGroupCongr
      (Fintype.equivFinOfCardEq (le_antisymm h1 h2)))⟩
  · -- `K` is pro-`p` dense (Burnside basis theorem argument)
    intro N _ hfin hpg
    set P := FreeGroup (Fin n) ⧸ N
    let π := QuotientGroup.mk' N
    by_contra hne
    have hL : K.map π ≠ ⊤ := by
      intro hL
      apply hne
      rw [← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq, hL, Subgroup.comap_top]
    have : Finite (Subgroup P) :=
      Finite.of_injective (fun S : Subgroup P => (S : Set P)) SetLike.coe_injective
    obtain ⟨M, hM, hLM⟩ := (eq_top_or_exists_le_coatom (K.map π)).resolve_left hL
    have := hpg.isNilpotent
    have hMn : M.Normal :=
      Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
    have hQp : IsPGroup p (P ⧸ M) := hpg.to_quotient M
    have hQne : Nat.card (P ⧸ M) ≠ 1 := by
      intro h1
      exact hM.1 (Subgroup.index_eq_one.1 h1)
    have hdvd : p ^ 1 ∣ Nat.card (P ⧸ M) := by
      rw [pow_one]
      exact (hQp.card_eq_or_dvd).resolve_left hQne
    obtain ⟨S, hS⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
    have hST : S = ⊤ := by
      have hc : M ≤ S.comap (QuotientGroup.mk' M) := by
        intro x hx
        show (x : P ⧸ M) ∈ S
        rw [(QuotientGroup.eq_one_iff x).2 hx]
        exact S.one_mem
      have hS' : S = (S.comap (QuotientGroup.mk' M)).map (QuotientGroup.mk' M) :=
        (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) S).symm
      rcases hM.le_iff.1 hc with h | h
      · rw [hS', h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
      · exfalso
        rw [h, QuotientGroup.map_mk'_self] at hS'
        rw [hS', Subgroup.card_bot, pow_one] at hS
        exact hp.one_lt.ne hS
    have hQcard : Nat.card (P ⧸ M) = p := by
      rw [← Subgroup.card_top (G := P ⧸ M), ← hST, hS, pow_one]
    let e : P ⧸ M ≃* Multiplicative (ZMod p) :=
      mulEquivOfPrimeCardEq hQcard (by simp)
    let ψ : FreeGroup (Fin n) →* Multiplicative (ZMod p) :=
      (e.toMonoidHom.comp (QuotientGroup.mk' M)).comp π
    have hψ : Function.Surjective ψ :=
      e.surjective.comp ((QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective N))
    obtain ⟨χ, hχ⟩ := factor p ψ
    obtain ⟨x, hx⟩ := hψ (Multiplicative.ofAdd 1)
    obtain ⟨k, hk, hkx⟩ := hKφ (φ x)
    have h1 : ψ k = Multiplicative.ofAdd 1 := by
      rw [← hx, hχ, MonoidHom.comp_apply, MonoidHom.comp_apply, hkx]
    have h2 : ψ k = 1 := by
      have : π k ∈ M := hLM ⟨k, hk, rfl⟩
      simp [ψ, QuotientGroup.eq_one_iff, this]
    rw [h1] at h2
    exact one_ne_zero (Multiplicative.ofAdd.injective h2)
