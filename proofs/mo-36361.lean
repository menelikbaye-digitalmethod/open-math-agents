import OMAStatements.S_mo_36361

open CategoryTheory Abelian Limits OMA.S_mo_36361

namespace OMA_mo_36361_Proof

universe u v

/-- Dimension-shifting isomorphism in the second variable of `Ext` for an injective presentation:
when `0 → X₁ → X₂ → X₃ → 0` is short exact with `X₂` injective, vanishing of `Ext X X₁ (k + 2)`
is equivalent to vanishing of `Ext X X₃ (k + 1)`. -/
private lemma subsingleton_ext_succ_iff_of_injective
    {R : Type u} [Ring R] (X : ModuleCat.{u} R)
    {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact) [Injective S.X₂] (k : ℕ) :
    Subsingleton (Ext X S.X₁ (k + 2)) ↔ Subsingleton (Ext X S.X₃ (k + 1)) := by
  constructor
  · intro h1
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hx : x.comp hS.extClass (rfl : (k + 1) + 1 = k + 2) = 0 := Subsingleton.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X hS x (rfl : (k + 1) + 1 = k + 2) hx
    rw [← hx₂, Ext.eq_zero_of_injective x₂, Ext.zero_comp]
  · intro h3
    refine subsingleton_of_forall_eq 0 fun e => ?_
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ X hS e (Ext.eq_zero_of_injective _)
      (rfl : (k + 1) + 1 = k + 2)
    rw [← hx, Subsingleton.elim x 0, Ext.zero_comp]

/-- When `Ext X S.X₁ 1` is subsingleton, every morphism `X ⟶ S.X₃` lifts through `S.g`. -/
private lemma exists_lift_of_subsingleton_ext_one
    {R : Type u} [Ring R] {S : ShortComplex (ModuleCat.{u} R)} (hS : S.ShortExact)
    {X : ModuleCat.{u} R} (hX : Subsingleton (Ext X S.X₁ 1)) (φ : X ⟶ S.X₃) :
    ∃ ψ : X ⟶ S.X₂, ψ ≫ S.g = φ := by
  have h0 : (Ext.mk₀ φ).comp hS.extClass (zero_add 1) = 0 := Subsingleton.elim _ _
  obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ φ) (zero_add 1) h0
  obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
  exact ⟨ψ, Ext.homEquiv₀.symm.injective (by simpa using hx₂)⟩

/-- Extend the ordinal chain of submodules by `⊤` at and above `len`. -/
private noncomputable def chainSub {R L : Type u} [Ring R] [AddCommGroup L] [Module R L]
    (len : Ordinal.{v}) (A : Ordinal.{v} → Submodule R L) (β : Ordinal.{v}) : Submodule R L :=
  if β < len then A β else ⊤

private lemma chainSub_mono {R L : Type u} [Ring R] [AddCommGroup L] [Module R L]
    {len : Ordinal.{v}} {A : Ordinal.{v} → Submodule R L}
    (hmono : ∀ ⦃α β⦄, α ≤ β → β < len → A α ≤ A β)
    {α β : Ordinal.{v}} (hab : α ≤ β) :
    chainSub len A α ≤ chainSub len A β := by
  by_cases hβ : β < len
  · have hα : α < len := lt_of_le_of_lt hab hβ
    simp only [chainSub, if_pos hα, if_pos hβ]
    exact hmono hab hβ
  · simp only [chainSub, if_neg hβ]
    exact le_top

/-- A partial lift of `φ : L ⟶ S.X₃` defined on `chainSub len A idx` for `idx ≤ len`. -/
private structure PartialLift {R L : Type u} [Ring R] [AddCommGroup L] [Module R L]
    (len : Ordinal.{v}) (A : Ordinal.{v} → Submodule R L)
    (S : ShortComplex (ModuleCat.{u} R)) (φ : ModuleCat.of R L ⟶ S.X₃) where
  idx : Ordinal.{v}
  hidx : idx ≤ len
  lift : chainSub len A idx →ₗ[R] S.X₂
  hlift : ∀ x : chainSub len A idx, S.g.hom (lift x) = φ.hom x.1

/-- Eklof's lemma in degree `1`: if `Ext¹(A 0, Y) = 0` and `Ext¹(A (succ α) / A α, Y) = 0`
for all `succ α < len` along a continuous exhausting chain `A`, then `Ext¹(L, Y) = 0`. -/
private lemma ext_one_subsingleton_of_chain
    {R L : Type u} [Ring R] [AddCommGroup L] [Module R L]
    (len : Ordinal.{v}) (hlen : 0 < len)
    (A : Ordinal.{v} → Submodule R L)
    (hmono : ∀ ⦃α β⦄, α ≤ β → β < len → A α ≤ A β)
    (hlim : ∀ β, β < len → Order.IsSuccLimit β → A β = ⨆ α : Set.Iio β, A α.val)
    (htop : (⨆ α : Set.Iio len, A α.val) = ⊤)
    (Y : ModuleCat.{u} R)
    (h0 : Subsingleton (Ext (ModuleCat.of R (A 0)) Y 1))
    (hsucc : ∀ α, Order.succ α < len →
      Subsingleton (Ext (chainQuot (A α) (A (Order.succ α))) Y 1)) :
    Subsingleton (Ext (ModuleCat.of R L) Y 1) := by
  let ⟨p⟩ := EnoughInjectives.presentation Y
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk p.f (cokernel.π p.f) (cokernel.condition p.f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel p.f }
  have : Injective S.X₂ := p.injective
  refine subsingleton_of_forall_eq 0 fun e => ?_
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ (ModuleCat.of R L) hS e
    (Ext.eq_zero_of_injective _) (zero_add 1)
  obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₃
  -- Construct a global lift `ψ : L ⟶ S.X₂` with `ψ ≫ S.g = φ` via Zorn's lemma on partial lifts.
  let : PartialOrder (PartialLift len A S φ) :=
    { le := fun p₁ p₂ =>
        p₁.idx ≤ p₂.idx ∧
          ∀ (x : L) (hx₁ : x ∈ chainSub len A p₁.idx) (hx₂ : x ∈ chainSub len A p₂.idx),
            p₂.lift ⟨x, hx₂⟩ = p₁.lift ⟨x, hx₁⟩
      le_refl := fun _ => ⟨le_rfl, fun _ _ _ => rfl⟩
      le_trans := fun p₁ p₂ p₃ h₁₂ h₂₃ =>
        ⟨le_trans h₁₂.1 h₂₃.1, fun x hx₁ hx₃ => by
          have hx₂ : x ∈ chainSub len A p₂.idx := chainSub_mono hmono h₁₂.1 hx₁
          exact (h₂₃.2 x hx₂ hx₃).trans (h₁₂.2 x hx₁ hx₂)⟩
      le_antisymm := fun p₁ p₂ h₁₂ h₂₁ => by
        have hidx : p₁.idx = p₂.idx := le_antisymm h₁₂.1 h₂₁.1
        cases p₁
        cases p₂
        simp only at hidx
        subst hidx
        congr 1
        ext x
        exact (h₁₂.2 x.1 x.2 x.2).symm }
  -- Base lift at ordinal `0`.
  have h0_eq : chainSub len A 0 = A 0 := if_pos hlen
  let φ₀ : ModuleCat.of R (A 0) ⟶ S.X₃ := ModuleCat.ofHom (φ.hom.comp (A 0).subtype)
  obtain ⟨ψ₀, hψ₀⟩ := exists_lift_of_subsingleton_ext_one hS h0 φ₀
  let p₀ : PartialLift len A S φ :=
    { idx := 0
      hidx := hlen.le
      lift := ψ₀.hom.comp (LinearEquiv.ofEq (chainSub len A 0) (A 0) h0_eq).toLinearMap
      hlift := fun x => by
        have hcomp := congrArg (fun (f : ModuleCat.of R (A 0) ⟶ S.X₃) =>
          f.hom ⟨x.1, h0_eq ▸ x.2⟩) hψ₀
        change S.g.hom (ψ₀.hom ⟨x.1, h0_eq ▸ x.2⟩) = φ.hom x.1
        simpa [φ₀] using hcomp }
  have : Nonempty (PartialLift len A S φ) := ⟨p₀⟩
  -- Every nonempty chain of partial lifts has an upper bound.
  have hchain : ∀ c : Set (PartialLift len A S φ),
      IsChain (· ≤ ·) c → c.Nonempty → BddAbove c := by
    intro c hc hne
    let s : Set Ordinal.{v} := PartialLift.idx '' c
    have hs_ne : s.Nonempty := hne.image _
    have hs_bdd : BddAbove s := ⟨len, by rintro _ ⟨q, _, rfl⟩; exact q.hidx⟩
    let μ : Ordinal.{v} := sSup s
    have hμ_le : μ ≤ len := csSup_le hs_ne (by rintro _ ⟨q, _, rfl⟩; exact q.hidx)
    have h_le_μ : ∀ q ∈ c, q.idx ≤ μ := fun q hq => le_csSup hs_bdd ⟨q, hq, rfl⟩
    by_cases hmem : ∃ m ∈ c, m.idx = μ
    · rcases hmem with ⟨m, hm, hm_eq⟩
      refine ⟨m, fun q hq => ?_⟩
      rcases hc.total hq hm with hqm | hmq
      · exact hqm
      · refine ⟨hm_eq.symm ▸ h_le_μ q hq, fun x hxq hxm => (hmq.2 x hxm hxq).symm⟩
    · have h_lt_μ : ∀ q ∈ c, q.idx < μ := fun q hq =>
        lt_of_le_of_ne (h_le_μ q hq) fun heq => hmem ⟨q, hq, heq⟩
      have hμ_lim : Order.IsSuccLimit μ := by
        refine ⟨?_, Order.isSuccPrelimit_of_succ_lt fun α hα => ?_⟩
        · rcases hne with ⟨q₀, hq₀⟩
          exact fun hmin => not_lt_of_ge (hmin (h_lt_μ q₀ hq₀).le) (h_lt_μ q₀ hq₀)
        · rcases (lt_csSup_iff hs_bdd hs_ne).mp hα with ⟨_, ⟨q, hq, rfl⟩, hαq⟩
          exact lt_of_le_of_lt (Order.succ_le_of_lt hαq) (h_lt_μ q hq)
      have hBμ : chainSub len A μ = ⨆ α : Set.Iio μ, A α.val := by
        by_cases hμ_lt : μ < len
        · simpa [chainSub, hμ_lt] using hlim μ hμ_lt hμ_lim
        · have hμ_eq : μ = len := le_antisymm hμ_le (le_of_not_gt hμ_lt)
          rw [hμ_eq]
          simpa [chainSub] using htop.symm
      have hcover : ∀ x ∈ chainSub len A μ, ∃ q ∈ c, x ∈ chainSub len A q.idx := by
        intro x hx
        rw [hBμ] at hx
        rcases hne with ⟨q₀, hq₀⟩
        have : Nonempty (Set.Iio μ) := ⟨⟨q₀.idx, h_lt_μ q₀ hq₀⟩⟩
        have hdir : Directed (· ≤ ·) (fun α : Set.Iio μ => A α.val) := by
          intro α₁ α₂
          have hmax : max α₁.val α₂.val < μ :=
            max_lt (Set.mem_Iio.mp α₁.2) (Set.mem_Iio.mp α₂.2)
          refine ⟨⟨max α₁.val α₂.val, Set.mem_Iio.mpr hmax⟩, ?_, ?_⟩
          · exact hmono (le_max_left _ _) (lt_of_lt_of_le hmax hμ_le)
          · exact hmono (le_max_right _ _) (lt_of_lt_of_le hmax hμ_le)
        rw [Submodule.mem_iSup_of_directed _ hdir] at hx
        rcases hx with ⟨⟨α, hα⟩, hxα⟩
        rcases (lt_csSup_iff hs_bdd hs_ne).mp hα with ⟨_, ⟨q, hq, rfl⟩, hαq⟩
        have hα_lt : α < len := lt_of_lt_of_le hα hμ_le
        have hxα' : x ∈ chainSub len A α := by simpa [chainSub, hα_lt] using hxα
        exact ⟨q, hq, chainSub_mono hmono hαq.le hxα'⟩
      have huniq : ∀ q₁ ∈ c, ∀ q₂ ∈ c, ∀ (x : L)
          (hx₁ : x ∈ chainSub len A q₁.idx) (hx₂ : x ∈ chainSub len A q₂.idx),
          q₁.lift ⟨x, hx₁⟩ = q₂.lift ⟨x, hx₂⟩ := by
        intro q₁ hq₁ q₂ hq₂ x hx₁ hx₂
        rcases hc.total hq₁ hq₂ with h₁₂ | h₂₁
        · exact (h₁₂.2 x hx₁ hx₂).symm
        · exact h₂₁.2 x hx₂ hx₁
      let f : chainSub len A μ → S.X₂ := fun x =>
        (hcover x.1 x.2).choose.lift ⟨x.1, (hcover x.1 x.2).choose_spec.2⟩
      have hf_eq : ∀ q ∈ c, ∀ (x : chainSub len A μ) (hx : x.1 ∈ chainSub len A q.idx),
          f x = q.lift ⟨x.1, hx⟩ := by
        intro q hq x hx
        exact huniq _ (hcover x.1 x.2).choose_spec.1 q hq x.1 _ hx
      let liftμ : chainSub len A μ →ₗ[R] S.X₂ :=
        { toFun := f
          map_add' := fun x y => by
            rcases hcover x.1 x.2 with ⟨q₁, hq₁, hx₁⟩
            rcases hcover y.1 y.2 with ⟨q₂, hq₂, hy₂⟩
            rcases hc.total hq₁ hq₂ with h₁₂ | h₂₁
            · have hx₂ : x.1 ∈ chainSub len A q₂.idx := chainSub_mono hmono h₁₂.1 hx₁
              have hxy₂ : (x + y).1 ∈ chainSub len A q₂.idx := (chainSub len A q₂.idx).add_mem hx₂ hy₂
              rw [hf_eq q₂ hq₂ (x + y) hxy₂, hf_eq q₂ hq₂ x hx₂, hf_eq q₂ hq₂ y hy₂,
                ← map_add q₂.lift ⟨x.1, hx₂⟩ ⟨y.1, hy₂⟩]
              rfl
            · have hy₁ : y.1 ∈ chainSub len A q₁.idx := chainSub_mono hmono h₂₁.1 hy₂
              have hxy₁ : (x + y).1 ∈ chainSub len A q₁.idx := (chainSub len A q₁.idx).add_mem hx₁ hy₁
              rw [hf_eq q₁ hq₁ (x + y) hxy₁, hf_eq q₁ hq₁ x hx₁, hf_eq q₁ hq₁ y hy₁,
                ← map_add q₁.lift ⟨x.1, hx₁⟩ ⟨y.1, hy₁⟩]
              rfl
          map_smul' := fun r x => by
            rcases hcover x.1 x.2 with ⟨q, hq, hx⟩
            have hrx : (r • x).1 ∈ chainSub len A q.idx := (chainSub len A q.idx).smul_mem r hx
            simp only [RingHom.id_apply]
            rw [hf_eq q hq (r • x) hrx, hf_eq q hq x hx, ← map_smul q.lift r ⟨x.1, hx⟩]
            rfl }
      refine ⟨{ idx := μ
                hidx := hμ_le
                lift := liftμ
                hlift := fun x => by
                  rcases hcover x.1 x.2 with ⟨q, hq, hx⟩
                  change S.g.hom (f x) = φ.hom x.1
                  rw [hf_eq q hq x hx]
                  exact q.hlift ⟨x.1, hx⟩ }, fun q hq =>
        ⟨h_le_μ q hq, fun x hxq hxμ => hf_eq q hq ⟨x, hxμ⟩ hxq⟩⟩
  -- Apply Zorn's lemma to obtain a maximal partial lift `m`.
  obtain ⟨m, hm⟩ := zorn_le_nonempty hchain
  -- A maximal partial lift must reach `m.idx = len`.
  have hm_eq : m.idx = len := by
    by_contra hne
    have hlt : m.idx < len := lt_of_le_of_ne m.hidx hne
    by_cases hsucc_lt : Order.succ m.idx < len
    · -- Extend `m.lift` across the successor step `m.idx → Order.succ m.idx`.
      let β := m.idx
      let β' := Order.succ β
      have hBβ : chainSub len A β = A β := if_pos hlt
      have hBβ' : chainSub len A β' = A β' := if_pos hsucc_lt
      have hsub : A β ≤ A β' := hmono (Order.le_succ β) hsucc_lt
      let ι : ModuleCat.of R (A β) ⟶ ModuleCat.of R (A β') :=
        ModuleCat.ofHom (Submodule.inclusion hsub)
      have : Mono ι := (ModuleCat.mono_iff_injective ι).mpr (Submodule.inclusion_injective hsub)
      let ψβ : ModuleCat.of R (A β) ⟶ S.X₂ :=
        ModuleCat.ofHom (m.lift.comp (LinearEquiv.ofEq (A β) (chainSub len A β) hBβ.symm).toLinearMap)
      let f : ModuleCat.of R (A β') ⟶ S.X₂ := Injective.factorThru ψβ ι
      have hf_comp : ι ≫ f = ψβ := Injective.comp_factorThru ψβ ι
      let d : A β' →ₗ[R] S.X₃ := φ.hom.comp (A β').subtype - S.g.hom.comp f.hom
      have hker : (A β).comap (A β').subtype ≤ LinearMap.ker d := by
        intro x hx
        rw [LinearMap.mem_ker]
        have hxβ : x.1 ∈ A β := hx
        let x₀ : A β := ⟨x.1, hxβ⟩
        have hfx : f.hom x = m.lift ⟨x.1, hBβ.symm ▸ hxβ⟩ := by
          have := congrArg (fun (k : ModuleCat.of R (A β) ⟶ S.X₂) => k.hom x₀) hf_comp
          change f.hom ((Submodule.inclusion hsub) x₀) =
            m.lift ((LinearEquiv.ofEq (A β) (chainSub len A β) hBβ.symm) x₀)
          simpa [ι, ψβ] using this
        have hgfx : S.g.hom (f.hom x) = φ.hom x.1 := by
          rw [hfx]
          exact m.hlift ⟨x.1, hBβ.symm ▸ hxβ⟩
        simp [d, hgfx]
      let dbar : chainQuot (A β) (A β') ⟶ S.X₃ :=
        ModuleCat.ofHom (Submodule.liftQ ((A β).comap (A β').subtype) d hker)
      obtain ⟨hbar, hhbar⟩ := exists_lift_of_subsingleton_ext_one hS (hsucc β hsucc_lt) dbar
      let ψβ' : A β' →ₗ[R] S.X₂ := f.hom + hbar.hom.comp ((A β).comap (A β').subtype).mkQ
      let m' : PartialLift len A S φ :=
        { idx := β'
          hidx := hsucc_lt.le
          lift := ψβ'.comp (LinearEquiv.ofEq (chainSub len A β') (A β') hBβ').toLinearMap
          hlift := fun x => by
            let x' : A β' := ⟨x.1, hBβ' ▸ x.2⟩
            have hq := congrArg (fun (k : chainQuot (A β) (A β') ⟶ S.X₃) =>
              k.hom (((A β).comap (A β').subtype).mkQ x')) hhbar
            have hq' : S.g.hom (hbar.hom (((A β).comap (A β').subtype).mkQ x')) = d x' := by
              simpa [dbar] using hq
            change S.g.hom (f.hom x' + hbar.hom (((A β).comap (A β').subtype).mkQ x')) = φ.hom x.1
            rw [map_add, hq']
            simp [d, x'] }
      have hle : m ≤ m' := by
        refine ⟨Order.le_succ β, fun x hx₁ hx₂ => ?_⟩
        have hxβ : x ∈ A β := hBβ ▸ hx₁
        have hxβ' : x ∈ A β' := hBβ' ▸ hx₂
        let x₀ : A β := ⟨x, hxβ⟩
        let x' : A β' := ⟨x, hxβ'⟩
        have hfx : f.hom x' = m.lift ⟨x, hx₁⟩ := by
          have := congrArg (fun (k : ModuleCat.of R (A β) ⟶ S.X₂) => k.hom x₀) hf_comp
          change f.hom ((Submodule.inclusion hsub) x₀) =
            m.lift ((LinearEquiv.ofEq (A β) (chainSub len A β) hBβ.symm) x₀)
          simpa [ι, ψβ] using this
        have hmk : ((A β).comap (A β').subtype).mkQ x' = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr hxβ
        change f.hom x' + hbar.hom (((A β).comap (A β').subtype).mkQ x') = m.lift ⟨x, hx₁⟩
        rw [hfx, hmk, map_zero, add_zero]
      have hge : m' ≤ m := hm hle
      exact not_lt_of_ge hge.1 (Order.lt_succ β)
    · -- `Order.succ m.idx = len`, so `A m.idx = ⊤ = chainSub len A len`.
      have hsucc_eq : Order.succ m.idx = len :=
        le_antisymm (Order.succ_le_of_lt hlt) (le_of_not_gt hsucc_lt)
      have hA_top : A m.idx = ⊤ := by
        rw [eq_top_iff, ← htop, iSup_le_iff]
        intro ⟨α, hα⟩
        have hα_le : α ≤ m.idx := Order.lt_succ_iff.mp (hsucc_eq.symm ▸ hα)
        exact hmono hα_le hlt
      have hB_eq : chainSub len A len = chainSub len A m.idx := by
        simp [chainSub, hlt, hA_top]
      let m' : PartialLift len A S φ :=
        { idx := len
          hidx := le_rfl
          lift := m.lift.comp (LinearEquiv.ofEq (chainSub len A len) (chainSub len A m.idx) hB_eq).toLinearMap
          hlift := fun x => m.hlift ⟨x.1, hB_eq ▸ x.2⟩ }
      have hle : m ≤ m' := ⟨m.hidx, fun _ _ _ => rfl⟩
      have hge : m' ≤ m := hm hle
      exact not_lt_of_ge hge.1 hlt
  -- Extract the global lift `ψ : L ⟶ S.X₂` from `m` at `m.idx = len`.
  have hB_top : chainSub len A m.idx = ⊤ := by simp [chainSub, hm_eq]
  let ψ : ModuleCat.of R L ⟶ S.X₂ :=
    ModuleCat.ofHom
      ((m.lift.comp (LinearEquiv.ofEq ⊤ (chainSub len A m.idx) hB_top.symm).toLinearMap).comp
        Submodule.topEquiv.symm.toLinearMap)
  have hψ : ψ ≫ S.g = φ := by
    ext x
    exact m.hlift ⟨x, hB_top.symm ▸ Submodule.mem_top⟩
  rw [← hx₃, Ext.homEquiv₀_symm_apply, ← hψ, ← Ext.mk₀_comp_mk₀_assoc,
    hS.comp_extClass, Ext.comp_zero]

/-- Generalized Eklof's lemma in every degree `k + 1` via injective dimension shifting. -/
private lemma ext_succ_subsingleton_of_chain
    {R L : Type u} [Ring R] [AddCommGroup L] [Module R L]
    (len : Ordinal.{v}) (hlen : 0 < len)
    (A : Ordinal.{v} → Submodule R L)
    (hmono : ∀ ⦃α β⦄, α ≤ β → β < len → A α ≤ A β)
    (hlim : ∀ β, β < len → Order.IsSuccLimit β → A β = ⨆ α : Set.Iio β, A α.val)
    (htop : (⨆ α : Set.Iio len, A α.val) = ⊤) :
    ∀ (k : ℕ) (Y : ModuleCat.{u} R),
      Subsingleton (Ext (ModuleCat.of R (A 0)) Y (k + 1)) →
      (∀ α, Order.succ α < len →
        Subsingleton (Ext (chainQuot (A α) (A (Order.succ α))) Y (k + 1))) →
      Subsingleton (Ext (ModuleCat.of R L) Y (k + 1)) := by
  intro k
  induction k with
  | zero =>
    intro Y h0 hsucc
    exact ext_one_subsingleton_of_chain len hlen A hmono hlim htop Y h0 hsucc
  | succ k ih =>
    intro Y h0 hsucc
    let ⟨p⟩ := EnoughInjectives.presentation Y
    let S : ShortComplex (ModuleCat.{u} R) :=
      ShortComplex.mk p.f (cokernel.π p.f) (cokernel.condition p.f)
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel p.f }
    have : Injective S.X₂ := p.injective
    have h0' : Subsingleton (Ext (ModuleCat.of R (A 0)) S.X₃ (k + 1)) :=
      (subsingleton_ext_succ_iff_of_injective _ hS k).mp h0
    have hsucc' : ∀ α, Order.succ α < len →
        Subsingleton (Ext (chainQuot (A α) (A (Order.succ α))) S.X₃ (k + 1)) :=
      fun α hα => (subsingleton_ext_succ_iff_of_injective _ hS k).mp (hsucc α hα)
    exact (subsingleton_ext_succ_iff_of_injective _ hS k).mpr (ih S.X₃ h0' hsucc')

end OMA_mo_36361_Proof

theorem OMA.solution : type_of% @OMA.S_mo_36361.main := by
  intro R L _ _ _ n len hlen A hmono hlim htop hA0 hsucc
  refine hasProjectiveDimensionLT_of_enoughInjectives (ModuleCat.of R L) (n + 1) fun Y => ?_
  have : HasProjectiveDimensionLT (ModuleCat.of R (A 0)) (n + 1) := hA0
  refine OMA_mo_36361_Proof.ext_succ_subsingleton_of_chain len hlen A hmono hlim htop n Y ?_ ?_
  · exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (A 0)) (n + 1) (n + 1) le_rfl Y
  · intro α hα
    have : HasProjectiveDimensionLT (chainQuot (A α) (A (Order.succ α))) (n + 1) := hsucc α hα
    exact HasProjectiveDimensionLT.subsingleton _ (n + 1) (n + 1) le_rfl Y
