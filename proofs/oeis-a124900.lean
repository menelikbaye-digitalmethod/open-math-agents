import OMAStatements.S_oeis_a124900

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OeisA124900Proof

open scoped commutatorElement

/-! ### Part 1: Lower bound via the affine group AGL₁(𝔽_p) -/

private def affinePerm (p : ℕ) (u : (ZMod p)ˣ) (b : ZMod p) : Equiv.Perm (ZMod p) where
  toFun x := (u : ZMod p) * x + b
  invFun x := ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (x - b)
  left_inv x := by
    simp only [add_sub_cancel_right, ← mul_assoc]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := by
    simp only [← mul_assoc]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel]

private lemma affinePerm_mul (p : ℕ) (u₁ u₂ : (ZMod p)ˣ) (b₁ b₂ : ZMod p) :
    affinePerm p u₁ b₁ * affinePerm p u₂ b₂ =
      affinePerm p (u₁ * u₂) ((u₁ : ZMod p) * b₂ + b₁) := by
  ext x
  change (u₁ : ZMod p) * ((u₂ : ZMod p) * x + b₂) + b₁ =
    ((u₁ * u₂ : (ZMod p)ˣ) : ZMod p) * x + ((u₁ : ZMod p) * b₂ + b₁)
  rw [Units.val_mul]
  ring

private lemma affinePerm_one (p : ℕ) : affinePerm p 1 0 = 1 := by
  ext x
  change ((1 : (ZMod p)ˣ) : ZMod p) * x + 0 = x
  simp

private lemma affinePerm_inv (p : ℕ) (u : (ZMod p)ˣ) (b : ZMod p) :
    (affinePerm p u b)⁻¹ = affinePerm p u⁻¹ (-(((u⁻¹ : (ZMod p)ˣ) : ZMod p) * b)) := by
  ext x
  change ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (x - b) =
    ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * x + -(((u⁻¹ : (ZMod p)ˣ) : ZMod p) * b)
  ring

private lemma affinePerm_injective (p : ℕ) :
    Function.Injective (fun ab : (ZMod p)ˣ × ZMod p => affinePerm p ab.1 ab.2) := by
  rintro ⟨u₁, b₁⟩ ⟨u₂, b₂⟩ h
  have h0 : affinePerm p u₁ b₁ 0 = affinePerm p u₂ b₂ 0 := congrArg (fun f => f 0) h
  have h1 : affinePerm p u₁ b₁ 1 = affinePerm p u₂ b₂ 1 := congrArg (fun f => f 1) h
  simp only [affinePerm, Equiv.coe_fn_mk, mul_zero, zero_add, mul_one] at h0 h1
  subst h0
  have hu : (u₁ : ZMod p) = (u₂ : ZMod p) := add_right_cancel h1
  exact Prod.ext (Units.ext hu) rfl

private def aglSubgroup (p : ℕ) : Subgroup (Equiv.Perm (ZMod p)) where
  carrier := {σ | ∃ (u : (ZMod p)ˣ) (b : ZMod p), σ = affinePerm p u b}
  mul_mem' := by
    rintro _ _ ⟨u₁, b₁, rfl⟩ ⟨u₂, b₂, rfl⟩
    exact ⟨u₁ * u₂, (u₁ : ZMod p) * b₂ + b₁, affinePerm_mul p u₁ u₂ b₁ b₂⟩
  one_mem' := ⟨1, 0, (affinePerm_one p).symm⟩
  inv_mem' := by
    rintro _ ⟨u, b, rfl⟩
    exact ⟨u⁻¹, -(((u⁻¹ : (ZMod p)ˣ) : ZMod p) * b), affinePerm_inv p u b⟩

private noncomputable def aglEquiv (p : ℕ) : (ZMod p)ˣ × ZMod p ≃ aglSubgroup p :=
  Equiv.ofBijective (fun ab => ⟨affinePerm p ab.1 ab.2, ab.1, ab.2, rfl⟩)
    ⟨fun _ _ h => affinePerm_injective p (congrArg Subtype.val h),
      fun ⟨_, u, b, h⟩ => ⟨(u, b), Subtype.ext h.symm⟩⟩

private noncomputable def aglProj (p : ℕ) : aglSubgroup p →* (ZMod p)ˣ where
  toFun σ := (aglEquiv p).symm σ |>.1
  map_one' := by
    have h : (1 : aglSubgroup p) = aglEquiv p (1, 0) := Subtype.ext (affinePerm_one p).symm
    rw [h, Equiv.symm_apply_apply]
  map_mul' σ₁ σ₂ := by
    obtain ⟨⟨u₁, b₁⟩, rfl⟩ := (aglEquiv p).surjective σ₁
    obtain ⟨⟨u₂, b₂⟩, rfl⟩ := (aglEquiv p).surjective σ₂
    have hmul : aglEquiv p (u₁, b₁) * aglEquiv p (u₂, b₂) =
        aglEquiv p (u₁ * u₂, (u₁ : ZMod p) * b₂ + b₁) :=
      Subtype.ext (affinePerm_mul p u₁ u₂ b₁ b₂)
    rw [hmul, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma aglSubgroup_isSolvable (p : ℕ) : Group.IsSolvable (aglSubgroup p) := by
  have hker_comm : ∀ x y : (aglProj p).ker, x * y = y * x := by
    rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
    obtain ⟨⟨u₁, b₁⟩, rfl⟩ := (aglEquiv p).surjective σ₁
    obtain ⟨⟨u₂, b₂⟩, rfl⟩ := (aglEquiv p).surjective σ₂
    have hu₁ : u₁ = 1 := by
      have : aglProj p (aglEquiv p (u₁, b₁)) = 1 := h₁
      simpa [aglProj] using this
    have hu₂ : u₂ = 1 := by
      have : aglProj p (aglEquiv p (u₂, b₂)) = 1 := h₂
      simpa [aglProj] using this
    subst hu₁; subst hu₂
    apply Subtype.ext; apply Subtype.ext
    ext x
    change (1 : ZMod p) * ((1 : ZMod p) * x + b₂) + b₁ =
      (1 : ZMod p) * ((1 : ZMod p) * x + b₁) + b₂
    ring
  let _ : CommGroup (aglProj p).ker :=
    { (inferInstance : Group (aglProj p).ker) with mul_comm := hker_comm }
  exact Group.isSolvable_of_ker_le_range (aglProj p).ker.subtype (aglProj p)
    (by rw [Subgroup.range_subtype])

private lemma aglSubgroup_isPretransitive (p : ℕ) :
    MulAction.IsPretransitive (aglSubgroup p) (ZMod p) := by
  constructor
  intro x y
  refine ⟨⟨affinePerm p 1 (y - x), 1, y - x, rfl⟩, ?_⟩
  change ((1 : (ZMod p)ˣ) : ZMod p) * x + (y - x) = y
  simp

private lemma aglSubgroup_card (p : ℕ) (hp : p.Prime) :
    Nat.card (aglSubgroup p) = p * (p - 1) := by
  have _ : Fact p.Prime := ⟨hp⟩
  rw [← Nat.card_congr (aglEquiv p), Nat.card_prod]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime hp, ZMod.card, mul_comm]

private def zmodEquivFin (p : ℕ) [NeZero p] : ZMod p ≃ Fin p where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun i := (i.val : ZMod p)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by
    ext x
    simp [Equiv.permCongr]

private lemma exists_solvable_transitive_card (p : ℕ) (hp : p.Prime) :
    ∃ H : Subgroup (Equiv.Perm (Fin p)),
      Group.IsSolvable H ∧ MulAction.IsPretransitive H (Fin p) ∧ Nat.card H = p * (p - 1) := by
  have _ : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod p ≃ Fin p := zmodEquivFin p
  let φ : Equiv.Perm (ZMod p) ≃* Equiv.Perm (Fin p) := permCongrMulEquiv e
  let H : Subgroup (Equiv.Perm (Fin p)) := (aglSubgroup p).map φ.toMonoidHom
  let eH : aglSubgroup p ≃* H :=
    Subgroup.equivMapOfInjective (aglSubgroup p) φ.toMonoidHom φ.injective
  have _ : Group.IsSolvable (aglSubgroup p) := aglSubgroup_isSolvable p
  have _ : MulAction.IsPretransitive (aglSubgroup p) (ZMod p) := aglSubgroup_isPretransitive p
  refine ⟨H, ?_, ?_, ?_⟩
  · exact Group.isSolvable_of_surjective (f := eH.toMonoidHom) eH.surjective
  · constructor
    intro x y
    obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (aglSubgroup p) (e.symm x) (e.symm y)
    refine ⟨eH σ, ?_⟩
    change e (σ.1 (e.symm x)) = y
    have hσ' : σ.1 (e.symm x) = e.symm y := hσ
    rw [hσ', e.apply_symm_apply]
  · rw [← Nat.card_congr eH.toEquiv, aglSubgroup_card p hp]

/-! ### Part 2: Upper bound for any solvable transitive subgroup of Perm (Fin p) -/

private lemma exists_nontrivial_abelian_normal {G : Type*} [Group G]
    [Group.IsSolvable G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := by
  have hS : ∃ n : ℕ, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  classical
  let m := Nat.find hS
  have hm : derivedSeries G m = ⊥ := Nat.find_spec hS
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, derivedSeries_zero] at hm
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    have hx : x ∈ (⊥ : Subgroup G) := hm ▸ Subgroup.mem_top x
    have hy : y ∈ (⊥ : Subgroup G) := hm ▸ Subgroup.mem_top y
    rw [Subgroup.mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  let k := m - 1
  have hk_lt : k < m := Nat.sub_lt (Nat.pos_of_ne_zero hm_ne) Nat.one_pos
  have hk_succ : k + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm_ne)
  refine ⟨derivedSeries G k, inferInstance, Nat.find_min hS hk_lt, ?_⟩
  intro a ha b hb
  have hcomm : ⁅a, b⁆ ∈ derivedSeries G (k + 1) := by
    rw [derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ha hb
  rw [hk_succ, hm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
  exact hcomm

private lemma normal_nontrivial_isPretransitive {p : ℕ} (hp : p.Prime)
    (H : Subgroup (Equiv.Perm (Fin p))) [MulAction.IsPretransitive H (Fin p)]
    (N : Subgroup H) [N.Normal] (hN : N ≠ ⊥) :
    MulAction.IsPretransitive N (Fin p) := by
  classical
  let x₀ : Fin p := ⟨0, hp.pos⟩
  have horb_card_eq : ∀ x y : Fin p,
      Fintype.card (MulAction.orbit N x) = Fintype.card (MulAction.orbit N y) := by
    intro x y
    obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq H x y
    refine Fintype.card_congr
      { toFun := fun ⟨z, hz⟩ => ⟨h • z, by
          rcases hz with ⟨n, rfl⟩
          refine ⟨⟨h * n.1 * h⁻¹, Subgroup.Normal.conj_mem ‹_› n.1 n.2 h⟩, ?_⟩
          show ((h * n.1 * h⁻¹ : H) • (h • x)) = h • (n.1 • x)
          rw [mul_smul, mul_smul, inv_smul_smul]⟩
        invFun := fun ⟨z, hz⟩ => ⟨h⁻¹ • z, by
          rcases hz with ⟨n, rfl⟩
          refine ⟨⟨h⁻¹ * n.1 * h, by
            simpa using Subgroup.Normal.conj_mem ‹_› n.1 n.2 h⁻¹⟩, ?_⟩
          show ((h⁻¹ * n.1 * h : H) • x) = h⁻¹ • (n.1 • (h • x))
          rw [mul_smul, mul_smul]⟩
        left_inv := fun ⟨z, _⟩ => Subtype.ext (inv_smul_smul h z)
        right_inv := fun ⟨z, _⟩ => Subtype.ext (smul_inv_smul h z) }
  let d := Fintype.card (MulAction.orbit N x₀)
  have hd_dvd : d ∣ p := by
    let Q := MulAction.orbitRel.Quotient N (Fin p)
    have hcard : (Finset.univ : Finset (Fin p)).card =
        ∑ q : Q, (Finset.univ.filter (fun x : Fin p => (⟦x⟧ : Q) = q)).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun x : Fin p => (⟦x⟧ : Q))
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hfiber : ∀ q : Q, (Finset.univ.filter (fun x : Fin p => (⟦x⟧ : Q) = q)).card = d := by
      intro q
      induction q using Quotient.inductionOn with
      | _ x =>
        dsimp only [d]
        rw [horb_card_eq x₀ x]
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨y, hy⟩ => ⟨y, by
              have hq : (⟦y⟧ : Q) = ⟦x⟧ := (Finset.mem_filter.mp hy).2
              exact Quotient.exact hq⟩
            invFun := fun ⟨y, hy⟩ =>
              ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, Quotient.sound hy⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin] at hcard
    exact ⟨Fintype.card Q, by linarith⟩
  rcases hp.eq_one_or_self_of_dvd d hd_dvd with hd1 | hdp
  · exfalso
    apply hN
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hx_card : Fintype.card (MulAction.orbit N x) = 1 := by
      rw [← horb_card_eq x₀ x]; exact hd1
    have _ : Subsingleton (MulAction.orbit N x) := Fintype.card_le_one_iff_subsingleton.mp hx_card.le
    have hmem : (⟨n, hn⟩ : N) • x ∈ MulAction.orbit N x := ⟨⟨n, hn⟩, rfl⟩
    have hself : x ∈ MulAction.orbit N x := MulAction.mem_orbit_self x
    have heq : (⟨(⟨n, hn⟩ : N) • x, hmem⟩ : MulAction.orbit N x) = ⟨x, hself⟩ :=
      Subsingleton.elim _ _
    exact congrArg Subtype.val heq
  · have horb_univ : (MulAction.orbit N x₀).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Set.toFinset_card, Fintype.card_fin]; exact hdp)
    constructor
    intro x y
    have hx : x ∈ MulAction.orbit N x₀ :=
      Set.mem_toFinset.mp (horb_univ.symm ▸ Finset.mem_univ x)
    have hy : y ∈ MulAction.orbit N x₀ :=
      Set.mem_toFinset.mp (horb_univ.symm ▸ Finset.mem_univ y)
    obtain ⟨n₁, rfl⟩ := hx
    obtain ⟨n₂, rfl⟩ := hy
    refine ⟨n₂ * n₁⁻¹, ?_⟩
    rw [mul_smul, inv_smul_smul]

private lemma abelian_transitive_card {p : ℕ} (hp : p.Prime)
    (H : Subgroup (Equiv.Perm (Fin p)))
    (N : Subgroup H) [MulAction.IsPretransitive N (Fin p)]
    (hab : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) :
    Nat.card N = p := by
  let x₀ : Fin p := ⟨0, hp.pos⟩
  have hbij : Function.Bijective (fun n : N => n • x₀) := by
    refine ⟨?_, fun y => MulAction.exists_smul_eq N x₀ y⟩
    intro n₁ n₂ h
    dsimp only at h
    have hfix : (n₁⁻¹ * n₂) • x₀ = x₀ := by
      rw [mul_smul, ← h, inv_smul_smul]
    have hall : ∀ y : Fin p, (n₁⁻¹ * n₂) • y = y := by
      intro y
      obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq N x₀ y
      have hcomm : (n₁⁻¹ * n₂) * m = m * (n₁⁻¹ * n₂) :=
        Subtype.ext (hab _ (n₁⁻¹ * n₂).2 _ m.2)
      rw [← mul_smul, hcomm, mul_smul, hfix]
    have hone : n₁⁻¹ * n₂ = 1 := by
      apply Subtype.ext; apply Subtype.ext
      apply Equiv.ext
      intro y
      exact hall y
    exact eq_of_inv_mul_eq_one hone
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_fin]

private lemma mulAut_card_le_of_prime_card {N : Type*} [Group N] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card N = p) :
    Nat.card (MulAut N) ≤ p - 1 := by
  classical
  have _ : Finite N := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
  have _ : Fintype N := Fintype.ofFinite N
  have hfc : Fintype.card N = p := by rw [← Nat.card_eq_fintype_card, hcard]
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : IsCyclic N := isCyclic_of_prime_card hcard
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := N)
  have hg1 : g ≠ 1 := by
    intro h
    have : Fintype.card N ≤ 1 := by
      rw [Fintype.card_le_one_iff]
      intro a b
      obtain ⟨k, rfl⟩ := hg a
      obtain ⟨l, rfl⟩ := hg b
      simp [h]
    linarith [hp.two_le]
  let f : MulAut N → {x : N // x ≠ 1} := fun α =>
    ⟨α g, fun h => hg1 (α.injective (h.trans α.map_one.symm))⟩
  have hf : Function.Injective f := by
    intro α β h
    have hg_eq : α g = β g := congrArg Subtype.val h
    ext x
    obtain ⟨k, rfl⟩ := hg x
    rw [map_zpow, map_zpow, hg_eq]
  have _ : Finite (MulAut N) := Finite.of_injective f hf
  calc
    Nat.card (MulAut N) ≤ Nat.card {x : N // x ≠ 1} := Nat.card_le_card_of_injective f hf
    _ = Fintype.card {x : N // x ≠ 1} := Nat.card_eq_fintype_card
    _ = Fintype.card N - 1 := by
      have h1 : Fintype.card {x : N // x = 1} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, h1]
    _ = p - 1 := by rw [hfc]

private lemma solvable_transitive_card_le (p : ℕ) (hp : p.Prime)
    (H : Subgroup (Equiv.Perm (Fin p))) [Group.IsSolvable H]
    [MulAction.IsPretransitive H (Fin p)] :
    Nat.card H ≤ p * (p - 1) := by
  have _ : Nontrivial H := by
    let x₀ : Fin p := ⟨0, hp.pos⟩
    let x₁ : Fin p := ⟨1, hp.one_lt⟩
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x₀ x₁
    refine ⟨⟨h, 1, ?_⟩⟩
    intro h1
    rw [h1, one_smul] at hh
    have : (0 : ℕ) = 1 := congrArg Fin.val hh
    omega
  obtain ⟨N, hNnorm, hNne, hNab⟩ := exists_nontrivial_abelian_normal (G := H)
  have _ : N.Normal := hNnorm
  have _ : MulAction.IsPretransitive N (Fin p) :=
    normal_nontrivial_isPretransitive hp H N hNne
  have hNcard : Nat.card N = p := abelian_transitive_card hp H N hNab
  let φ : H →* MulAut N :=
    { toFun := fun h =>
        { toFun := fun n => ⟨h * n.1 * h⁻¹, hNnorm.conj_mem n.1 n.2 h⟩
          invFun := fun n => ⟨h⁻¹ * n.1 * h, by simpa using hNnorm.conj_mem n.1 n.2 h⁻¹⟩
          left_inv := fun n => Subtype.ext (by group)
          right_inv := fun n => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      map_one' := by ext n; simp
      map_mul' := fun h₁ h₂ => by ext n; simp [mul_assoc] }
  have hker_le : φ.ker ≤ N := by
    intro h hh
    let x₀ : Fin p := ⟨0, hp.pos⟩
    obtain ⟨n₀, hn₀⟩ := MulAction.exists_smul_eq N x₀ (h • x₀)
    have hcomm : ∀ m : N, h * m.1 = m.1 * h := by
      intro m
      have hm : (φ h) m = m := by
        rw [MonoidHom.mem_ker] at hh
        rw [hh]; rfl
      have hm' : h * m.1 * h⁻¹ = m.1 := congrArg Subtype.val hm
      calc h * m.1 = h * m.1 * h⁻¹ * h := by group
        _ = m.1 * h := by rw [hm']
    let g : H := n₀.1⁻¹ * h
    have hg_fix : g • x₀ = x₀ := by
      show (n₀.1⁻¹ * h) • x₀ = x₀
      rw [mul_smul, ← hn₀]
      exact inv_smul_smul n₀.1 x₀
    have hg_all : ∀ y : Fin p, g • y = y := by
      intro y
      obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq N x₀ y
      have hgm : g * m.1 = m.1 * g := by
        calc g * m.1 = n₀.1⁻¹ * (h * m.1) := by dsimp only [g]; group
          _ = n₀.1⁻¹ * (m.1 * h) := by rw [hcomm m]
          _ = (n₀.1⁻¹ * m.1) * h := by group
          _ = (m.1 * n₀.1⁻¹) * h := by rw [hNab _ (N.inv_mem n₀.2) _ m.2]
          _ = m.1 * g := by dsimp only [g]; group
      show g • (m.1 • x₀) = m.1 • x₀
      rw [← mul_smul, hgm, mul_smul, hg_fix]
    have hg1 : g = 1 := by
      apply Subtype.ext
      apply Equiv.ext
      intro y
      exact hg_all y
    have h_eq : h = n₀.1 := (eq_of_inv_mul_eq_one hg1).symm
    rw [h_eq]
    exact n₀.2
  have _ : Finite N := Nat.finite_of_card_ne_zero (by rw [hNcard]; exact hp.ne_zero)
  have hker_card : Nat.card φ.ker ≤ p :=
    (Nat.card_le_card_of_injective (Subgroup.inclusion hker_le)
      (Subgroup.inclusion_injective hker_le)).trans_eq hNcard
  have hrange_card : Nat.card φ.range ≤ p - 1 := by
    have _ : Finite (MulAut N) :=
      Finite.of_injective (fun α : MulAut N => (α : N → N)) (fun _ _ h => MulEquiv.ext (congrFun h))
    have hle : Nat.card φ.range ≤ Nat.card (MulAut N) :=
      Nat.card_le_card_of_injective φ.range.subtype Subtype.val_injective
    exact hle.trans (mulAut_card_le_of_prime_card hp hNcard)
  have hcard_H : Nat.card H = Nat.card φ.range * Nat.card φ.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv] at h1
    exact h1
  calc
    Nat.card H = Nat.card φ.range * Nat.card φ.ker := hcard_H
    _ = Nat.card φ.ker * Nat.card φ.range := mul_comm _ _
    _ ≤ p * (p - 1) := Nat.mul_le_mul hker_card hrange_card

private lemma a_prime_eq (p : ℕ) (hp : p.Prime) :
    OMA.S_oeis_a124900.a p = p * (p - 1) := by
  unfold OMA.S_oeis_a124900.a
  let S : Set ℕ := {k : ℕ | ∃ H : Subgroup (Equiv.Perm (Fin p)),
    Group.IsSolvable H ∧ MulAction.IsPretransitive H (Fin p) ∧ Nat.card H = k}
  have hmem : p * (p - 1) ∈ S := exists_solvable_transitive_card p hp
  have hle : ∀ k ∈ S, k ≤ p * (p - 1) := by
    rintro k ⟨H, hsol, htr, rfl⟩
    exact solvable_transitive_card_le p hp H
  have hbdd : BddAbove S := ⟨p * (p - 1), hle⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hle) (le_csSup hbdd hmem)

end OeisA124900Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a124900.main := by
  refine ⟨OeisA124900Proof.a_prime_eq, ?_⟩
  have hle : ∀ n : ℕ, n ≤ OMA.S_oeis_a124900.a (Nat.nth Nat.Prime n) := by
    intro n
    have hp : (Nat.nth Nat.Prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
    rw [OeisA124900Proof.a_prime_eq _ hp]
    have hn : n ≤ Nat.nth Nat.Prime n := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n
    have hsub : 1 ≤ Nat.nth Nat.Prime n - 1 := Nat.le_sub_of_add_le hp.two_le
    exact hn.trans (Nat.le_mul_of_pos_right _ hsub)
  exact Filter.tendsto_atTop_mono hle Filter.tendsto_id
