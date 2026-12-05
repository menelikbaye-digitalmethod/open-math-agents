import OMAStatements.S_mo_476575

/-!
Proof of MathOverflow 476575 (Stem extensions and quotients of Schur covers).

We prove:
1. Schur's theorem: if `[Group H]` has `FiniteIndex (Subgroup.center H)`, then
   `Finite (commutator H)`.
2. Every stem extension `π : Γ →* G` of a finite group `G` is finite.
3. Taking the free presentation `f : FreeGroup G →* G` with `R = f.ker`,
   `Fbar = FreeGroup G ⧸ ⁅⊤, R⁆`, `Rbar = R.map qFR ≤ center Fbar`, and
   `M = Rbar ⊓ commutator Fbar` (finite by Schur's theorem), any stem extension
   `π : Γ →* G` lifts to a surjection `ψbar : Fbar →* Γ` sending `M` onto
   `π.ker`.
4. Using `Fbar ⧸ commutator Fbar ≃ (G → ℤ)` (via `FreeGroup.lift` and
   `Pi.single`) and `Submodule.nonempty_basis_of_pid` over `ℤ`, `Rbar ⧸ M` is
   free abelian of finite rank, so `ψbar.ker ⊓ Rbar → Rbar ⧸ M` splits, giving
   a complement `C' ≤ ψbar.ker ⊓ Rbar` of `M` in `Rbar`.
5. `Q = Fbar ⧸ C'` is a Schur cover of `G` surjecting onto `Γ` compatibly with
   `π`.
6. Every quotient of a Schur cover by a subgroup of its kernel is a stem
   extension of `G`.
-/

namespace OMA.P476575

open OMA.S_mo_476575
open scoped commutatorElement

universe u

private lemma map_commutator_of_surjective {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) :
    (commutator A).map f = commutator B := by
  change Subgroup.map f ⁅(⊤ : Subgroup A), (⊤ : Subgroup A)⁆ =
    ⁅(⊤ : Subgroup B), (⊤ : Subgroup B)⁆
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective f hf]

private lemma commutatorElement_mul_center {H : Type*} [Group H]
    {a b z₁ z₂ : H} (hz₁ : z₁ ∈ Subgroup.center H) (hz₂ : z₂ ∈ Subgroup.center H) :
    ⁅a * z₁, b * z₂⁆ = ⁅a, b⁆ := by
  have c1 : ∀ g : H, z₁ * g = g * z₁ := fun g => (Subgroup.mem_center_iff.mp hz₁ g).symm
  have c2 : ∀ g : H, z₂ * g = g * z₂ := fun g => (Subgroup.mem_center_iff.mp hz₂ g).symm
  rw [commutatorElement_def, mul_inv_rev, mul_inv_rev]
  calc
    (a * z₁) * (b * z₂) * (z₁⁻¹ * a⁻¹) * (z₂⁻¹ * b⁻¹)
      = a * ((z₁ * (b * z₂)) * z₁⁻¹) * (a⁻¹ * z₂⁻¹) * b⁻¹ := by simp only [mul_assoc]
    _ = a * ((b * z₂ * z₁) * z₁⁻¹) * (a⁻¹ * z₂⁻¹) * b⁻¹ := by rw [c1 (b * z₂)]
    _ = a * b * (z₂ * a⁻¹ * z₂⁻¹) * b⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = a * b * (a⁻¹ * z₂ * z₂⁻¹) * b⁻¹ := by rw [c2 a⁻¹]
    _ = ⁅a, b⁆ := by simp only [mul_assoc, mul_inv_cancel, mul_one, commutatorElement_def]

private lemma normal_of_le_center {C : Type*} [Group C] {N : Subgroup C}
    (hN : N ≤ Subgroup.center C) : N.Normal where
  conj_mem n hn g := by
    have hcomm := Subgroup.mem_center_iff.mp (hN hn) g
    rw [hcomm, mul_inv_cancel_right]
    exact hn

/-- Schur's theorem: if the center of `H` has finite index, then `commutator H` is finite. -/
private lemma finite_commutator_of_finiteIndex_center {H : Type*} [Group H]
    [(Subgroup.center H).FiniteIndex] : Finite (commutator H) := by
  have : Finite (H ⧸ Subgroup.center H) := Subgroup.finite_quotient_of_finiteIndex
  let g : (H ⧸ Subgroup.center H) × (H ⧸ Subgroup.center H) → H :=
    fun p => ⁅Quotient.out p.1, Quotient.out p.2⁆
  have hsub : commutatorSet H ⊆ Set.range g := by
    rintro _ ⟨x, y, rfl⟩
    let qx : H ⧸ Subgroup.center H := QuotientGroup.mk x
    let qy : H ⧸ Subgroup.center H := QuotientGroup.mk y
    refine ⟨(qx, qy), ?_⟩
    have hx : ∃ z₁ ∈ Subgroup.center H, x = Quotient.out qx * z₁ := by
      have hq : (QuotientGroup.mk (Quotient.out qx) : H ⧸ Subgroup.center H) = qx :=
        Quotient.out_eq qx
      have hrel := QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
      refine ⟨(Quotient.out qx)⁻¹ * x, hrel, by group⟩
    have hy : ∃ z₂ ∈ Subgroup.center H, y = Quotient.out qy * z₂ := by
      have hq : (QuotientGroup.mk (Quotient.out qy) : H ⧸ Subgroup.center H) = qy :=
        Quotient.out_eq qy
      have hrel := QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
      refine ⟨(Quotient.out qy)⁻¹ * y, hrel, by group⟩
    rcases hx with ⟨z₁, hz₁, hx_eq⟩
    rcases hy with ⟨z₂, hz₂, hy_eq⟩
    rw [hx_eq, hy_eq]
    exact (commutatorElement_mul_center hz₁ hz₂).symm
  have : Finite (commutatorSet H) := ((Set.finite_range g).subset hsub).to_subtype
  infer_instance

private lemma finiteIndex_ker_of_finite_range {G Γ : Type*} [Group G] [Finite G] [Group Γ]
    (π : Γ →* G) : π.ker.FiniteIndex := by
  have : Finite (Γ ⧸ π.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective π)
  exact @Subgroup.finiteIndex_of_finite_quotient _ _ π.ker this

/-- Every stem extension of a finite group is finite. -/
private lemma finite_of_isStemExtension {G Γ : Type*} [Group G] [Finite G] [Group Γ]
    {π : Γ →* G} (hπ : IsStemExtension π) : Finite Γ := by
  have : π.ker.FiniteIndex := finiteIndex_ker_of_finite_range π
  have : (Subgroup.center Γ).FiniteIndex := Subgroup.finiteIndex_of_le hπ.2.1
  have : Finite (commutator Γ) := finite_commutator_of_finiteIndex_center
  have : Finite π.ker :=
    Finite.of_injective (Subgroup.inclusion hπ.2.2) (Subgroup.inclusion_injective hπ.2.2)
  have : Finite π.range := Finite.Set.subset Set.univ (Set.subset_univ _)
  exact (MonoidHom.finite_iff_finite_ker_range π).mpr ⟨‹_›, ‹_›⟩

/-- Universal abelianization map from `FreeGroup G` to `Multiplicative (G → ℤ)`. -/
private noncomputable def freeToPi (G : Type u) [DecidableEq G] :
    FreeGroup G →* Multiplicative (G → ℤ) :=
  FreeGroup.lift fun g => Multiplicative.ofAdd (Pi.single g (1 : ℤ))

private lemma ker_freeToPi (G : Type u) [Finite G] [DecidableEq G] :
    (freeToPi G).ker = commutator (FreeGroup G) := by
  cases nonempty_fintype G
  apply le_antisymm
  · intro x hx
    rw [MonoidHom.mem_ker] at hx
    let invMap : Multiplicative (G → ℤ) →* Abelianization (FreeGroup G) :=
      { toFun := fun f =>
          ∏ g : G, (Abelianization.of (FreeGroup.of g)) ^ (Multiplicative.toAdd f g)
        map_one' := by simp
        map_mul' := fun f₁ f₂ => by
          simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib] }
    have hinv : invMap.comp (Abelianization.lift (freeToPi G)) = MonoidHom.id _ := by
      apply Abelianization.lift.symm.injective
      apply FreeGroup.ext_hom
      intro g
      have hsingle : ∀ h : G,
          Abelianization.of (FreeGroup.of h) ^ ((Pi.single g (1 : ℤ) : G → ℤ) h) =
            if h = g then Abelianization.of (FreeGroup.of g) else 1 := by
        intro h
        by_cases hh : h = g
        · subst hh; simp
        · simp [hh]
      simp [invMap, freeToPi, hsingle]
    have hEq : Abelianization.of x = 1 := by
      have h1 := congrArg (fun φ => φ (Abelianization.of x)) hinv
      simp only [MonoidHom.comp_apply, Abelianization.lift_apply_of, hx, map_one,
        MonoidHom.id_apply] at h1
      exact h1.symm
    rwa [← Abelianization.ker_of (FreeGroup G), MonoidHom.mem_ker]
  · exact Abelianization.commutator_subset_ker (freeToPi G)

/-! ### Canonical free presentation `F ⧸ [F, R]` -/

private noncomputable def presf (G : Type u) [Group G] : FreeGroup G →* G :=
  FreeGroup.lift id

private lemma presf_surj (G : Type u) [Group G] : Function.Surjective (presf G) :=
  fun g => ⟨FreeGroup.of g, by simp [presf]⟩

private noncomputable def presR (G : Type u) [Group G] : Subgroup (FreeGroup G) :=
  (presf G).ker

private instance presR_normal (G : Type u) [Group G] : (presR G).Normal :=
  (presf G).normal_ker

private noncomputable def presFR (G : Type u) [Group G] : Subgroup (FreeGroup G) :=
  ⁅(⊤ : Subgroup (FreeGroup G)), presR G⁆

private instance presFR_normal (G : Type u) [Group G] : (presFR G).Normal :=
  Subgroup.commutator_normal (⊤ : Subgroup (FreeGroup G)) (presR G)

private lemma presFR_le_presR (G : Type u) [Group G] : presFR G ≤ presR G :=
  Subgroup.commutator_le_right ⊤ (presR G)

private abbrev presFbar (G : Type u) [Group G] : Type u :=
  FreeGroup G ⧸ presFR G

private noncomputable def presqFR (G : Type u) [Group G] : FreeGroup G →* presFbar G :=
  QuotientGroup.mk' (presFR G)

private lemma presqFR_surj (G : Type u) [Group G] : Function.Surjective (presqFR G) :=
  QuotientGroup.mk'_surjective (presFR G)

private noncomputable def presRbar (G : Type u) [Group G] : Subgroup (presFbar G) :=
  (presR G).map (presqFR G)

private lemma presRbar_normal (G : Type u) [Group G] : (presRbar G).Normal :=
  Subgroup.Normal.map (presR_normal G) (presqFR G) (presqFR_surj G)

private lemma presRbar_le_center (G : Type u) [Group G] :
    presRbar G ≤ Subgroup.center (presFbar G) := by
  rw [← Subgroup.commutator_top_left_eq_bot_iff_le_center]
  have htop : (⊤ : Subgroup (presFbar G)) = (⊤ : Subgroup (FreeGroup G)).map (presqFR G) := by
    rw [eq_comm, Subgroup.map_top_of_surjective (presqFR G) (presqFR_surj G)]
  rw [htop, presRbar, ← Subgroup.map_commutator]
  change (presFR G).map (presqFR G) = ⊥
  rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]
  intro x hx
  rw [Subgroup.mem_comap, Subgroup.mem_bot]
  change QuotientGroup.mk x = 1
  exact (QuotientGroup.eq_one_iff x).mpr hx

private noncomputable def presfbar (G : Type u) [Group G] : presFbar G →* G :=
  QuotientGroup.lift (presFR G) (presf G) (fun _ h => presFR_le_presR G h)

private lemma presfbar_surj (G : Type u) [Group G] : Function.Surjective (presfbar G) := by
  intro g
  obtain ⟨x, rfl⟩ := presf_surj G g
  exact ⟨presqFR G x, rfl⟩

private lemma presfbar_ker (G : Type u) [Group G] : (presfbar G).ker = presRbar G := by
  apply le_antisymm
  · intro xbar hxbar
    obtain ⟨x, rfl⟩ := presqFR_surj G xbar
    have hx : x ∈ presR G := hxbar
    exact Subgroup.mem_map_of_mem (presqFR G) hx
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

private noncomputable def presM (G : Type u) [Group G] : Subgroup (presFbar G) :=
  presRbar G ⊓ commutator (presFbar G)

private lemma presM_finite (G : Type u) [Group G] [Finite G] : Finite (presM G) := by
  have : (presfbar G).ker.FiniteIndex := finiteIndex_ker_of_finite_range (presfbar G)
  have : (Subgroup.center (presFbar G)).FiniteIndex :=
    Subgroup.finiteIndex_of_le ((presfbar_ker G) ▸ presRbar_le_center G)
  have : Finite (commutator (presFbar G)) := finite_commutator_of_finiteIndex_center
  exact Finite.of_injective (Subgroup.inclusion inf_le_right)
    (Subgroup.inclusion_injective inf_le_right)

private noncomputable def presPhi (G : Type u) [Group G] [Finite G] [DecidableEq G] :
    presFbar G →* Multiplicative (G → ℤ) :=
  QuotientGroup.lift (presFR G) (freeToPi G) fun _ h => by
    rw [ker_freeToPi]
    exact Subgroup.commutator_mono le_top le_top h

private lemma presPhi_ker (G : Type u) [Group G] [Finite G] [DecidableEq G] :
    (presPhi G).ker = commutator (presFbar G) := by
  apply le_antisymm
  · intro xbar hxbar
    obtain ⟨x, rfl⟩ := presqFR_surj G xbar
    have hx : x ∈ (freeToPi G).ker := hxbar
    rw [ker_freeToPi] at hx
    rw [← map_commutator_of_surjective (presqFR G) (presqFR_surj G)]
    exact Subgroup.mem_map_of_mem (presqFR G) hx
  · exact Abelianization.commutator_subset_ker (presPhi G)

/-- Any stem extension `π : H →* G` lifts to a surjection `presFbar G →* H` mapping
`presM G` onto `π.ker`. -/
private lemma lift_stem_to_cover {G H : Type*} [Group G] [Group H]
    {π : H →* G} (hπ : IsStemExtension π) :
    ∃ (ψbar : presFbar G →* H),
      Function.Surjective ψbar ∧ π.comp ψbar = presfbar G ∧
        (presM G).map ψbar = π.ker := by
  have hchoose : ∀ g : G, ∃ h : H, π h = g := hπ.1
  let s : G → H := fun g => (hchoose g).choose
  have hs : ∀ g : G, π (s g) = g := fun g => (hchoose g).choose_spec
  let ψ : FreeGroup G →* H := FreeGroup.lift s
  have hcomp : π.comp ψ = presf G := by
    ext g
    simp [ψ, presf, hs]
  have hFR_ker : presFR G ≤ ψ.ker := by
    rw [presFR, Subgroup.commutator_le]
    intro x _ r hr
    have hmem : ψ r ∈ π.ker := by
      rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomp]
      exact hr
    have hz : ψ r ∈ Subgroup.center H := hπ.2.1 hmem
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz (ψ x))
  let ψbar : presFbar G →* H := QuotientGroup.lift (presFR G) ψ (fun _ h => hFR_ker h)
  have hcomp_bar : π.comp ψbar = presfbar G := by
    refine MonoidHom.ext fun y => QuotientGroup.induction_on y fun x => ?_
    change π (ψ x) = presf G x
    rw [← MonoidHom.comp_apply, hcomp]
  have hcomm_le : commutator H ≤ ψbar.range := by
    change ⁅⊤, ⊤⁆ ≤ ψbar.range
    rw [Subgroup.commutator_le]
    intro γ₁ _ γ₂ _
    have hrep : ∀ γ : H, ∃ x : presFbar G, ∃ z ∈ Subgroup.center H, γ = ψbar x * z := by
      intro γ
      obtain ⟨x, hx⟩ := presfbar_surj G (π γ)
      refine ⟨x, (ψbar x)⁻¹ * γ, hπ.2.1 ?_, by group⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hcomp_bar, hx,
        inv_mul_cancel]
    obtain ⟨x₁, z₁, hz₁, rfl⟩ := hrep γ₁
    obtain ⟨x₂, z₂, hz₂, rfl⟩ := hrep γ₂
    rw [commutatorElement_mul_center hz₁ hz₂, ← map_commutatorElement]
    exact ⟨⁅x₁, x₂⁆, rfl⟩
  have hsurj : Function.Surjective ψbar := by
    intro γ
    obtain ⟨x, hx⟩ := presfbar_surj G (π γ)
    have hker : (ψbar x)⁻¹ * γ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, hcomp_bar, hx,
        inv_mul_cancel]
    obtain ⟨y, hy⟩ := hcomm_le (hπ.2.2 hker)
    refine ⟨x * y, ?_⟩
    rw [map_mul, hy]
    group
  have hM_map : (presM G).map ψbar = π.ker := by
    apply le_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomp_bar, ← MonoidHom.mem_ker,
        presfbar_ker]
      exact hy.1
    · intro a ha
      have ha_comm : a ∈ commutator H := hπ.2.2 ha
      rw [← map_commutator_of_surjective ψbar hsurj] at ha_comm
      obtain ⟨y, hy_comm, hy_eq⟩ := ha_comm
      refine ⟨y, ⟨?_, hy_comm⟩, hy_eq⟩
      rw [← presfbar_ker]
      show presfbar G y = 1
      rw [← hcomp_bar, MonoidHom.comp_apply, hy_eq]
      exact ha
  exact ⟨ψbar, hsurj, hcomp_bar, hM_map⟩

private noncomputable scoped instance presRbarCommGroup (G : Type u) [Group G] :
    CommGroup (presRbar G) :=
  { mul_comm := fun a b => Subtype.ext <|
      (Subgroup.mem_center_iff.mp (presRbar_le_center G a.2) b.1).symm }

/-- Given a surjection `ψbar : presFbar G →* Γ` mapping `presM G` onto `π.ker` with
`π.comp ψbar = presfbar G`, there is a complement `C'` of `presM G` in `presRbar G`
lying inside `ψbar.ker`. -/
private lemma exists_complement_in_ker {G Γ : Type u} [Group G] [Finite G] [Group Γ]
    {π : Γ →* G} {ψbar : presFbar G →* Γ} (hcomp : π.comp ψbar = presfbar G)
    (hM_map : (presM G).map ψbar = π.ker) :
    ∃ C' : Subgroup (presFbar G),
      C' ≤ presRbar G ∧ C' ≤ ψbar.ker ∧ presM G ⊓ C' = ⊥ ∧ presM G ⊔ C' = presRbar G := by
  classical
  cases nonempty_fintype G
  let αAdd : Additive (presRbar G) →+ (G → ℤ) :=
    { toFun := fun r => Multiplicative.toAdd (presPhi G r.toMul.1)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  let α : Additive (presRbar G) →ₗ[ℤ] (G → ℤ) := αAdd.toIntLinearMap
  let K_sub : Submodule ℤ (Additive (presRbar G)) :=
    { carrier := { r | ψbar r.toMul.1 = 1 }
      add_mem' := fun {a b} ha hb => by
        change ψbar (a + b).toMul.1 = 1
        rw [toMul_add, Subgroup.coe_mul, map_mul, show ψbar a.toMul.1 = 1 from ha,
          show ψbar b.toMul.1 = 1 from hb, mul_one]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha => by
        change ψbar ((c • a).toMul.1) = 1
        have hpow : (c • a).toMul.1 = a.toMul.1 ^ c := by
          change ((a.toMul ^ c : presRbar G) : presFbar G) = a.toMul.1 ^ c
          exact Subgroup.coe_zpow _ _ _
        rw [hpow, map_zpow, ha, one_zpow] }
  have hα_ker : ∀ r : Additive (presRbar G), α r = 0 ↔ r.toMul.1 ∈ presM G := by
    intro r
    change Multiplicative.toAdd (presPhi G r.toMul.1) = 0 ↔ r.toMul.1 ∈ presRbar G ⊓ commutator (presFbar G)
    rw [toAdd_eq_zero, ← MonoidHom.mem_ker, presPhi_ker]
    exact ⟨fun h => ⟨r.toMul.2, h⟩, fun h => h.2⟩
  have hK_surj : ∀ y : LinearMap.range α, ∃ u : K_sub, α u.1 = y.1 := by
    rintro ⟨y, r, rfl⟩
    have hψ_ker : ψbar r.toMul.1 ∈ π.ker := by
      rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, hcomp, ← MonoidHom.mem_ker, presfbar_ker]
      exact r.toMul.2
    rw [← hM_map] at hψ_ker
    obtain ⟨m, hmM, hm_eq⟩ := hψ_ker
    let m₀ : Additive (presRbar G) := Additive.ofMul ⟨m, hmM.1⟩
    refine ⟨⟨r - m₀, ?_⟩, ?_⟩
    · change ψbar ((r - m₀).toMul.1) = 1
      have heq : (r - m₀).toMul.1 = r.toMul.1 * m⁻¹ := by
        rw [toMul_sub, Subgroup.coe_div, div_eq_mul_inv]
        rfl
      rw [heq, map_mul, map_inv, hm_eq, mul_inv_cancel]
    · rw [map_sub]
      have hm0 : α m₀ = 0 := (hα_ker m₀).mpr hmM
      rw [hm0, sub_zero]
  obtain ⟨k, ⟨b⟩⟩ := Submodule.nonempty_basis_of_pid (Pi.basisFun ℤ G) (LinearMap.range α)
  let u : Fin k → K_sub := fun i => (hK_surj (b i)).choose
  have hu : ∀ i : Fin k, α (u i).1 = (b i).1 := fun i => (hK_surj (b i)).choose_spec
  let s : LinearMap.range α →ₗ[ℤ] K_sub := b.constr ℤ u
  have hs_sec : ∀ y : LinearMap.range α, α (s y).1 = y.1 := by
    have hlin : α.comp (K_sub.subtype.comp s) = (LinearMap.range α).subtype := by
      apply b.ext
      intro i
      simp [s, hu]
    intro y
    exact LinearMap.congr_fun hlin y
  let C' : Subgroup (presFbar G) :=
    { carrier := { x | ∃ h : x ∈ presRbar G, Additive.ofMul ⟨x, h⟩ ∈ LinearMap.range (K_sub.subtype.comp s) }
      one_mem' := ⟨(presRbar G).one_mem, 0, by simp; rfl⟩
      mul_mem' := fun {a b} ⟨ha, haC⟩ ⟨hb, hbC⟩ =>
        ⟨(presRbar G).mul_mem ha hb, Submodule.add_mem _ haC hbC⟩
      inv_mem' := fun {a} ⟨ha, haC⟩ =>
        ⟨(presRbar G).inv_mem ha, Submodule.neg_mem _ haC⟩ }
  refine ⟨C', ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hx.1
  · intro x hx
    rcases hx with ⟨hxR, y, hy⟩
    have hmemK : Additive.ofMul ⟨x, hxR⟩ ∈ K_sub := by
      rw [← hy]
      exact (s y).2
    exact hmemK
  · rw [eq_bot_iff]
    intro x ⟨hxM, hxC⟩
    rcases hxC with ⟨hxR, y, hy⟩
    have hαx : α (Additive.ofMul ⟨x, hxR⟩) = 0 := (hα_ker _).mpr hxM
    have hy0 : y.1 = 0 := by
      rw [← hs_sec y]
      change α ((K_sub.subtype ∘ₗ s) y) = 0
      rw [hy, hαx]
    have hy_eq : y = 0 := Subtype.ext hy0
    rw [hy_eq, map_zero] at hy
    have h1 : (⟨x, hxR⟩ : presRbar G) = 1 := hy.symm
    exact congrArg Subtype.val h1
  · apply le_antisymm
    · exact sup_le inf_le_left (fun _ hx => hx.1)
    · intro x hxR
      let r : Additive (presRbar G) := Additive.ofMul ⟨x, hxR⟩
      let y : LinearMap.range α := ⟨α r, r, rfl⟩
      let c : Additive (presRbar G) := K_sub.subtype (s y)
      have hcC : c.toMul.1 ∈ C' := ⟨c.toMul.2, y, rfl⟩
      have hmM : (r - c).toMul.1 ∈ presM G := by
        rw [← hα_ker (r - c), map_sub]
        change α r - α (s y).1 = 0
        rw [hs_sec y, sub_self]
      have hdecomp : x = (r - c).toMul.1 * c.toMul.1 := by
        rw [toMul_sub, Subgroup.coe_div, div_eq_mul_inv]
        change x = (x * (c.toMul.1)⁻¹) * c.toMul.1
        group
      rw [hdecomp]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hmM) (Subgroup.mem_sup_right hcC)

end OMA.P476575

open OMA.S_mo_476575 OMA.P476575

theorem OMA.solution : type_of% @OMA.S_mo_476575.main := by
  intro G Γ _ _ _ π
  refine ⟨?_, ?_⟩
  · intro hπ
    have hfin : Finite Γ := finite_of_isStemExtension hπ
    refine ⟨hfin, ?_⟩
    obtain ⟨ψbar, hψbar_surj, hcomp, hM_map⟩ := lift_stem_to_cover (G := G) hπ
    obtain ⟨C', hC'_R, hC'_ker, hMC'_disj, hMC'_sup⟩ :=
      exists_complement_in_ker hcomp hM_map
    have : C'.Normal := normal_of_le_center (hC'_R.trans (presRbar_le_center G))
    let Q := presFbar G ⧸ C'
    let qC' : presFbar G →* Q := QuotientGroup.mk' C'
    have hqC'_surj : Function.Surjective qC' := QuotientGroup.mk'_surjective C'
    let p : Q →* G := QuotientGroup.lift C' (presfbar G) fun _ hx => by
      rw [MonoidHom.mem_ker, ← MonoidHom.mem_ker, presfbar_ker]
      exact hC'_R hx
    let φ : Q →* Γ := QuotientGroup.lift C' ψbar fun _ hx => hC'_ker hx
    have hφ_surj : Function.Surjective φ := by
      intro γ
      obtain ⟨x, rfl⟩ := hψbar_surj γ
      exact ⟨qC' x, rfl⟩
    have hπφ : π.comp φ = p := by
      refine MonoidHom.ext fun y => QuotientGroup.induction_on y fun x => ?_
      change π (ψbar x) = presfbar G x
      rw [← MonoidHom.comp_apply, hcomp]
    have hp_surj : Function.Surjective p := by
      intro g
      obtain ⟨x, rfl⟩ := presfbar_surj G g
      exact ⟨qC' x, rfl⟩
    have hp_ker : p.ker = (presRbar G).map qC' := by
      apply le_antisymm
      · intro y hy
        obtain ⟨x, rfl⟩ := hqC'_surj y
        have hx : x ∈ (presfbar G).ker := hy
        rw [presfbar_ker] at hx
        exact Subgroup.mem_map_of_mem qC' hx
      · rintro _ ⟨x, hx, rfl⟩
        change presfbar G x = 1
        rw [← MonoidHom.mem_ker, presfbar_ker]
        exact hx
    have hp_center : p.ker ≤ Subgroup.center Q := by
      rw [hp_ker]
      rintro _ ⟨x, hx, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro y
      obtain ⟨z, rfl⟩ := hqC'_surj y
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (presRbar_le_center G hx) z]
    have hC'_bot : C'.map qC' = ⊥ := by
      rw [eq_bot_iff, Subgroup.map_le_iff_le_comap]
      intro x hx
      rw [Subgroup.mem_comap, Subgroup.mem_bot]
      change QuotientGroup.mk x = 1
      exact (QuotientGroup.eq_one_iff x).mpr hx
    have hp_comm : p.ker ≤ commutator Q := by
      rw [hp_ker, ← hMC'_sup, Subgroup.map_sup, hC'_bot, sup_bot_eq]
      rw [← map_commutator_of_surjective qC' hqC'_surj]
      exact Subgroup.map_mono inf_le_right
    have hp_stem : IsStemExtension p := ⟨hp_surj, hp_center, hp_comm⟩
    have hQ_fin : Finite Q := finite_of_isStemExtension hp_stem
    have hker_iso : presM G ≃* p.ker := by
      have hinj : Function.Injective (qC'.domRestrict (presM G)) := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        rintro ⟨x, hxM⟩ hx
        rw [MonoidHom.mem_ker] at hx
        have hxC' : x ∈ C' := (QuotientGroup.eq_one_iff x).mp hx
        have hxbot : x ∈ presM G ⊓ C' := ⟨hxM, hxC'⟩
        rw [hMC'_disj] at hxbot
        exact Subtype.ext hxbot
      have hsurj_ker : Function.Surjective (fun x : presM G => (⟨qC' x.1, by
          rw [hp_ker]; exact Subgroup.mem_map_of_mem qC' x.2.1⟩ : p.ker)) := by
        rintro ⟨y, hy⟩
        rw [hp_ker, ← hMC'_sup, Subgroup.map_sup, hC'_bot, sup_bot_eq] at hy
        obtain ⟨x, hxM, rfl⟩ := hy
        exact ⟨⟨x, hxM⟩, rfl⟩
      exact MulEquiv.ofBijective
        ({ toFun := fun x => ⟨qC' x.1, by rw [hp_ker]; exact Subgroup.mem_map_of_mem qC' x.2.1⟩
           map_one' := Subtype.ext (map_one qC')
           map_mul' := fun a b => Subtype.ext (map_mul qC' a.1 b.1) } : presM G →* p.ker)
        ⟨fun a b h => hinj (congrArg Subtype.val h), hsurj_ker⟩
    have hcard_Q : Nat.card Q = Nat.card p.ker * Nat.card G := by
      rw [← p.ker.card_mul_index]
      congr 1
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hp_surj]
      exact Nat.card_congr (Equiv.Set.univ G)
    have hp_cover : IsSchurCover p := by
      refine ⟨hp_stem, hQ_fin, ?_⟩
      intro H _ _ q hq
      obtain ⟨ψH, _, hcompH, hMH_map⟩ := lift_stem_to_cover (G := G) hq
      have hsurj_ker : Function.Surjective (fun m : presM G => (⟨ψH m.1, by
          rw [← hMH_map]; exact Subgroup.mem_map_of_mem ψH m.2⟩ : q.ker)) := by
        rintro ⟨a, ha⟩
        rw [← hMH_map] at ha
        obtain ⟨m, hm, rfl⟩ := ha
        exact ⟨⟨m, hm⟩, rfl⟩
      have hcard_ker : Nat.card q.ker ≤ Nat.card (presM G) :=
        @Nat.card_le_card_of_surjective _ _ (presM_finite G) _ hsurj_ker
      have hcard_H : Nat.card H = Nat.card q.ker * Nat.card G := by
        rw [← q.ker.card_mul_index]
        congr 1
        rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hq.1]
        exact Nat.card_congr (Equiv.Set.univ G)
      rw [hcard_H, hcard_Q, ← Nat.card_congr hker_iso.toEquiv]
      exact Nat.mul_le_mul_right (Nat.card G) hcard_ker
    exact ⟨Q, inferInstance, p, φ, hp_cover, hφ_surj, hπφ⟩
  · intro C _ p hp N hN
    have hN_norm : N.Normal := normal_of_le_center (hN.trans hp.1.2.1)
    refine ⟨hN_norm, ?_⟩
    intro _ q hq
    have hq_surj : Function.Surjective q := by
      intro g
      obtain ⟨c, rfl⟩ := hp.1.1 g
      exact ⟨QuotientGroup.mk' N c, by rw [← MonoidHom.comp_apply, hq]⟩
    have hq_center : q.ker ≤ Subgroup.center (C ⧸ N) := by
      intro y hy
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N y
      have hc : c ∈ p.ker := by
        rw [MonoidHom.mem_ker, ← hq, MonoidHom.comp_apply]
        exact hy
      rw [Subgroup.mem_center_iff]
      intro z
      obtain ⟨d, rfl⟩ := QuotientGroup.mk'_surjective N z
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hp.1.2.1 hc) d]
    have hq_comm : q.ker ≤ commutator (C ⧸ N) := by
      intro y hy
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N y
      have hc : c ∈ p.ker := by
        rw [MonoidHom.mem_ker, ← hq, MonoidHom.comp_apply]
        exact hy
      rw [← map_commutator_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)]
      exact Subgroup.mem_map_of_mem _ (hp.1.2.2 hc)
    exact ⟨hq_surj, hq_center, hq_comm⟩
