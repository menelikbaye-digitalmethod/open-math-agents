import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1
import Mathlib

/-!
# Upper bound on the number of p-subgroups of S_m

Supporting lemmas and proof for `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H3.R1.H1`.
-/

namespace OMA.Erdos1162H1

open Finset

/- ### Part A: Normal-closure generation implies generation for finite p-groups -/

private theorem closure_eq_top_of_normalClosure_eq_top {p : ℕ} [Fact p.Prime]
    {H : Type*} [Group H] [Finite H] (hH : IsPGroup p H)
    {S : Set H} (hnc : Subgroup.normalClosure S = ⊤) :
    Subgroup.closure S = ⊤ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  by_contra hne
  let K : Subgroup H := Subgroup.closure S
  let cand : Finset (Subgroup H) :=
    Finset.univ.filter (fun M : Subgroup H => K ≤ M ∧ M ≠ ⊤)
  have hKmem : K ∈ cand := by
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hne⟩
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image cand (fun M => Fintype.card M) ⟨K, hKmem⟩
  simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at hMmem
  rcases hMmem with ⟨hKM, hMtop⟩
  have : Group.IsNilpotent H := hH.isNilpotent
  have hncCond : NormalizerCondition H := Group.normalizerCondition_of_isNilpotent
  have hMltTop : M < ⊤ := lt_top_iff_ne_top.mpr hMtop
  have hMltNorm : M < Subgroup.normalizer (M : Set H) := hncCond M hMltTop
  have hNormTop : Subgroup.normalizer (M : Set H) = ⊤ := by
    by_contra hnt
    have hNormMem : Subgroup.normalizer (M : Set H) ∈ cand := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hKM.trans Subgroup.le_normalizer, hnt⟩
    have hcardLe : Fintype.card (Subgroup.normalizer (M : Set H)) ≤ Fintype.card M :=
      hMmax (Subgroup.normalizer (M : Set H)) hNormMem
    obtain ⟨x, hxNorm, hxM⟩ := SetLike.exists_of_lt hMltNorm
    let emb : M ↪ Subgroup.normalizer (M : Set H) := ⟨fun y => ⟨y.1, Subgroup.le_normalizer y.2⟩,
      fun y₁ y₂ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
    have hxNot : (⟨x, hxNorm⟩ : Subgroup.normalizer (M : Set H)) ∉ Set.range emb := by
      rintro ⟨⟨y, hy⟩, hyx⟩
      have hyx' : y = x := congrArg Subtype.val hyx
      exact hxM (hyx' ▸ hy)
    have hcardLt : Fintype.card M < Fintype.card (Subgroup.normalizer (M : Set H)) :=
      Fintype.card_lt_of_injective_of_notMem emb emb.injective hxNot
    omega
  have : M.Normal := Subgroup.normalizer_eq_top_iff.mp hNormTop
  have hSsubM : S ⊆ (M : Set H) := Subgroup.subset_closure.trans hKM
  have hncLeM : Subgroup.normalClosure S ≤ M := Subgroup.normalClosure_le_normal hSsubM
  rw [hnc] at hncLeM
  exact hMtop (top_le_iff.mp hncLeM)

/- ### Part B: Normal-generation subadditivity across a normal subgroup -/

private theorem exists_normalClosure_of_quotient {G S : Type*} [Group G] [Group S]
    (E K : Subgroup G) [hEN : E.Normal] [K.Normal]
    (π : G →* S) (hπ : Function.Surjective π) (hker : π.ker = K)
    {T₁ : Finset G} (hT₁sub : (T₁ : Set G) ⊆ (E ⊓ K : Subgroup G))
    (hT₁gen : Subgroup.normalClosure (T₁ : Set G) = E ⊓ K)
    {T₂ : Finset S} (hT₂sub : (T₂ : Set S) ⊆ (E.map π : Subgroup S))
    (hT₂gen : Subgroup.normalClosure (T₂ : Set S) = E.map π) :
    ∃ T : Finset G, (T : Set G) ⊆ (E : Set G) ∧
      T.card ≤ T₁.card + T₂.card ∧ Subgroup.normalClosure (T : Set G) = E := by
  classical
  let lift : S → G := fun s =>
    if hs : s ∈ (E.map π : Subgroup S) then hs.choose else 1
  have hlift_mem : ∀ s ∈ (E.map π : Subgroup S), lift s ∈ E := by
    intro s hs
    simp only [lift, dif_pos hs]
    exact hs.choose_spec.1
  have hlift_map : ∀ s ∈ (E.map π : Subgroup S), π (lift s) = s := by
    intro s hs
    simp only [lift, dif_pos hs]
    exact hs.choose_spec.2
  refine ⟨T₁ ∪ T₂.image lift, ?_, ?_, ?_⟩
  · intro g hg
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe,
      Set.mem_image] at hg
    rcases hg with hg₁ | ⟨s, hs, rfl⟩
    · exact (hT₁sub hg₁).1
    · exact hlift_mem s (hT₂sub hs)
  · exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  · let L : Subgroup G := Subgroup.normalClosure ((T₁ ∪ T₂.image lift : Finset G) : Set G)
    change L = E
    have hTsubE : ((T₁ ∪ T₂.image lift : Finset G) : Set G) ⊆ (E : Set G) := by
      intro g hg
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Finset.mem_coe,
        Set.mem_image] at hg
      rcases hg with hg₁ | ⟨s, hs, rfl⟩
      · exact (hT₁sub hg₁).1
      · exact hlift_mem s (hT₂sub hs)
    have hLE : L ≤ E := Subgroup.normalClosure_le_normal hTsubE
    have hT₁subL : (T₁ : Set G) ⊆ (L : Set G) := by
      intro g hg
      exact Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_union_left _ hg))
    have hEK_le_L : E ⊓ K ≤ L := by
      rw [← hT₁gen]
      exact Subgroup.normalClosure_le_normal hT₁subL
    have : (L.map π).Normal := Subgroup.Normal.map inferInstance π hπ
    have hT₂subLmap : (T₂ : Set S) ⊆ (L.map π : Subgroup S) := by
      intro s hs
      have hmemE := hT₂sub hs
      have hmemT : lift s ∈ T₁ ∪ T₂.image lift :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem lift hs)
      have hmemL : lift s ∈ L := Subgroup.subset_normalClosure (Finset.mem_coe.mpr hmemT)
      exact ⟨lift s, hmemL, hlift_map s hmemE⟩
    have hEmap_le_Lmap : E.map π ≤ L.map π := by
      rw [← hT₂gen]
      exact Subgroup.normalClosure_le_normal hT₂subLmap
    refine le_antisymm hLE ?_
    intro e he
    have hπe : π e ∈ L.map π := hEmap_le_Lmap ⟨e, he, rfl⟩
    obtain ⟨l, hlL, hlπ⟩ := hπe
    have hlE : l ∈ E := hLE hlL
    have heK : e * l⁻¹ ∈ K := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hlπ, mul_inv_cancel]
    have heE : e * l⁻¹ ∈ E := E.mul_mem he (E.inv_mem hlE)
    have heEK : e * l⁻¹ ∈ L := hEK_le_L ⟨heE, heK⟩
    have heL : (e * l⁻¹) * l ∈ L := L.mul_mem heEK hlL
    simpa [mul_assoc] using heL

/- ### Part E: Counting subgroups of elementary abelian p-groups -/

private theorem weierstrass_prod_ge {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s his ih =>
    have ha0s : ∀ j ∈ s, 0 ≤ a j := fun j hj => ha0 j (Finset.mem_insert_of_mem hj)
    have ha1s : ∀ j ∈ s, a j ≤ 1 := fun j hj => ha1 j (Finset.mem_insert_of_mem hj)
    have ihs := ih ha0s ha1s
    have hai0 : 0 ≤ a i := ha0 i (Finset.mem_insert_self i s)
    have hai1 : a i ≤ 1 := ha1 i (Finset.mem_insert_self i s)
    have hsum0 : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg ha0s
    rw [Finset.sum_insert his, Finset.prod_insert his]
    have h1 : (1 - a i) * (1 - ∑ j ∈ s, a j) ≤ (1 - a i) * ∏ j ∈ s, (1 - a j) :=
      mul_le_mul_of_nonneg_left ihs (sub_nonneg.mpr hai1)
    have h2 : 1 - (a i + ∑ j ∈ s, a j) ≤ (1 - a i) * (1 - ∑ j ∈ s, a j) := by
      nlinarith [mul_nonneg hai0 hsum0]
    exact h2.trans h1

private theorem linearIndependent_finSnoc_field {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m : ℕ} (v : Fin m → V) (x : V)
    (hli : LinearIndependent K v) (hx : x ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (Fin.snoc v x) := by
  refine LinearIndependent.finSnoc' v x hli ?_
  intro c y hy hcy
  by_contra hc
  have hinv : x = (-c⁻¹) • y := by
    have hcx : c • x = -y := eq_neg_of_add_eq_zero_left hcy
    calc x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • (-y) := by rw [hcx]
      _ = (-c⁻¹) • y := by rw [smul_neg, neg_smul]
  exact hx (hinv ▸ Submodule.smul_mem _ _ hy)

private theorem card_linearIndependent_ge {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V] [DecidableEq V]
    {r k : ℕ} (hdim : Module.finrank (ZMod p) V = r) (hkr : k ≤ r) :
    ∏ i ∈ Finset.range k, (p ^ r - p ^ i) ≤
      Nat.card {b : Fin k → V // LinearIndependent (ZMod p) b} := by
  classical
  have hcardV : Fintype.card V = p ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card, hdim]
  induction k with
  | zero =>
    have : Nonempty {b : Fin 0 → V // LinearIndependent (ZMod p) b} :=
      ⟨⟨Fin.elim0, linearIndependent_empty_type⟩⟩
    rw [Nat.card_eq_fintype_card]
    simp
  | succ k ih =>
    have hk_le : k ≤ r := Nat.le_of_lt hkr
    have ihk := ih hk_le
    rw [Nat.card_eq_fintype_card] at ihk
    let Choice (b : {b : Fin k → V // LinearIndependent (ZMod p) b}) :=
      {x : V // x ∉ Submodule.span (ZMod p) (Set.range b.1)}
    let g : (Σ b : {b : Fin k → V // LinearIndependent (ZMod p) b}, Choice b) →
        {b : Fin (k + 1) → V // LinearIndependent (ZMod p) b} :=
      fun ⟨b, x⟩ => ⟨Fin.snoc b.1 x.1, linearIndependent_finSnoc_field b.1 x.1 b.2 x.2⟩
    have hgInj : Function.Injective g := by
      rintro ⟨⟨b₁, hb₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨b₂, hb₂⟩, ⟨x₂, hx₂⟩⟩ h
      have hfn : (g ⟨⟨b₁, hb₁⟩, ⟨x₁, hx₁⟩⟩).1 = (g ⟨⟨b₂, hb₂⟩, ⟨x₂, hx₂⟩⟩).1 :=
        congrArg Subtype.val h
      change @Fin.snoc k (fun _ => V) b₁ x₁ = @Fin.snoc k (fun _ => V) b₂ x₂ at hfn
      have hb : b₁ = b₂ := by
        ext i
        have := congrFun hfn i.castSucc
        simpa [Fin.snoc_castSucc] using this
      have hx : x₁ = x₂ := by
        have h1 := congrFun hfn (Fin.last k)
        simp only [Fin.snoc_last] at h1
        exact h1
      subst hb
      subst hx
      rfl
    have hchoice : ∀ b : {b : Fin k → V // LinearIndependent (ZMod p) b},
        p ^ r - p ^ k ≤ Fintype.card (Choice b) := by
      intro b
      let S := Submodule.span (ZMod p) (Set.range b.1)
      have hfinS : Module.finrank (ZMod p) S = k := by
        rw [finrank_span_eq_card b.2, Fintype.card_fin]
      have hcardS : Fintype.card S = p ^ k := by
        rw [Module.card_eq_pow_finrank (K := ZMod p) (V := S), ZMod.card, hfinS]
      have hCompl : Fintype.card (Choice b) + Fintype.card S = Fintype.card V := by
        have e : Choice b ⊕ S ≃ V :=
          { toFun := fun z => match z with | .inl x => x.1 | .inr y => y.1
            invFun := fun v => if hv : v ∈ S then .inr ⟨v, hv⟩ else .inl ⟨v, hv⟩
            left_inv := fun z => by
              cases z with
              | inl x => simp [S, x.2]
              | inr y => simp [S, y.2]
            right_inv := fun v => by
              by_cases hv : v ∈ S <;> simp [hv] }
        rw [← Fintype.card_sum, Fintype.card_congr e]
      rw [hcardS, hcardV] at hCompl
      omega
    calc ∏ i ∈ Finset.range (k + 1), (p ^ r - p ^ i)
        = (∏ i ∈ Finset.range k, (p ^ r - p ^ i)) * (p ^ r - p ^ k) :=
          Finset.prod_range_succ _ k
      _ ≤ Fintype.card {b : Fin k → V // LinearIndependent (ZMod p) b} * (p ^ r - p ^ k) :=
          Nat.mul_le_mul_right _ ihk
      _ = ∑ _ : {b : Fin k → V // LinearIndependent (ZMod p) b}, (p ^ r - p ^ k) := by
          simp [Finset.sum_const]
      _ ≤ ∑ b : {b : Fin k → V // LinearIndependent (ZMod p) b}, Fintype.card (Choice b) :=
          Finset.sum_le_sum (fun b _ => hchoice b)
      _ = Fintype.card (Σ b : {b : Fin k → V // LinearIndependent (ZMod p) b}, Choice b) :=
          (Fintype.card_sigma).symm
      _ ≤ Fintype.card {b : Fin (k + 1) → V // LinearIndependent (ZMod p) b} :=
          Fintype.card_le_of_injective g hgInj
      _ = Nat.card {b : Fin (k + 1) → V // LinearIndependent (ZMod p) b} :=
          (Nat.card_eq_fintype_card).symm

private theorem card_subgroups_elem_abelian_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (t : ℕ) :
    (Nat.card (Subgroup (Multiplicative (Fin t → ZMod p))) : ℝ) ≤
      2 * (t + 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
  classical
  let W := Fin t → ZMod p
  -- Bijection between Subgroup (Multiplicative W) and Submodule (ZMod p) W
  let toSubmod : Subgroup (Multiplicative W) → Submodule (ZMod p) W := fun H =>
    { carrier := {w : W | Multiplicative.ofAdd w ∈ H}
      add_mem' := fun ha hb => H.mul_mem ha hb
      zero_mem' := H.one_mem
      smul_mem' := fun a x hx => by
        change Multiplicative.ofAdd (a • x) ∈ H
        have hns : a.val • x = a • x := by
          ext i
          change a.val • x i = a * x i
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [← hns, ofAdd_nsmul]
        exact H.pow_mem hx a.val }
  have htoInj : Function.Injective toSubmod := by
    intro H₁ H₂ h
    ext x
    have hx : Multiplicative.toAdd x ∈ toSubmod H₁ ↔ Multiplicative.toAdd x ∈ toSubmod H₂ := by
      rw [h]
    simpa [toSubmod] using hx
  have hcardSub : Nat.card (Subgroup (Multiplicative W)) ≤ Fintype.card (Submodule (ZMod p) W) := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective toSubmod htoInj
  -- Partition Submodule (ZMod p) W by finrank r <= t
  have hsig : ∀ (r₁ r₂ : Fin (t + 1)) (hr : r₁ = r₂) (V : Submodule (ZMod p) W)
      (h₁ : Module.finrank (ZMod p) V = r₁.val) (h₂ : Module.finrank (ZMod p) V = r₂.val),
      (⟨r₁, ⟨V, h₁⟩⟩ :
        Σ r : Fin (t + 1), {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val}) =
      ⟨r₂, ⟨V, h₂⟩⟩ := by
    rintro r₁ _ rfl V h₁ h₂
    rfl
  let equivRank : Submodule (ZMod p) W ≃
      Σ r : Fin (t + 1), {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} :=
    { toFun := fun V => ⟨⟨Module.finrank (ZMod p) V, Nat.lt_succ_of_le (by
          have := Submodule.finrank_le V
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
          exact this)⟩, ⟨V, rfl⟩⟩
      invFun := fun ⟨_, V⟩ => V.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨r, ⟨V, hV⟩⟩ => hsig _ r (Fin.ext hV) V rfl hV }
  have hcardRank : Fintype.card (Submodule (ZMod p) W) =
      ∑ r : Fin (t + 1),
        Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} := by
    rw [Fintype.card_congr equivRank, Fintype.card_sigma]
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hperRank : ∀ r : Fin (t + 1),
      (Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} : ℝ) ≤
        2 * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
    intro r
    let RType := {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val}
    let Fiber (V : RType) := {b : Fin r.val → V.1 // LinearIndependent (ZMod p) b}
    let inj : (Σ V : RType, Fiber V) → (Fin r.val → W) :=
      fun ⟨_, b⟩ i => (b.1 i : W)
    have hinj : Function.Injective inj := by
      rintro ⟨⟨V₁, hV₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨V₂, hV₂⟩, ⟨b₂, hb₂⟩⟩ hfn
      dsimp [inj] at hfn
      have hspan : ∀ (V : Submodule (ZMod p) W) (hV : Module.finrank (ZMod p) V = r.val)
          (b : Fin r.val → V) (hb : LinearIndependent (ZMod p) b),
          Submodule.span (ZMod p) (Set.range fun i => (b i : W)) = V := by
        intro V hV b hb
        have htop : Submodule.span (ZMod p) (Set.range b) = ⊤ :=
          LinearIndependent.span_eq_top_of_card_eq_finrank' hb (by rw [Fintype.card_fin, hV])
        have hmap : Submodule.span (ZMod p) (Set.range fun i => (b i : W)) =
            (⊤ : Submodule (ZMod p) V).map V.subtype := by
          rw [← htop, Submodule.map_span]
          congr 1
          ext w
          simp
        simpa using hmap
      have hVeq : V₁ = V₂ := by
        rw [← hspan V₁ hV₁ b₁ hb₁, ← hspan V₂ hV₂ b₂ hb₂, hfn]
      subst hVeq
      have hbeq : b₁ = b₂ := by
        funext i
        exact Subtype.ext (congrFun hfn i)
      subst hbeq
      rfl
    have hleNat : Fintype.card RType * (∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i)) ≤
        p ^ (t * r.val) := by
      have hfib : ∀ V : RType, ∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i) ≤
          Fintype.card (Fiber V) :=
        fun V => by rw [← Nat.card_eq_fintype_card]; exact card_linearIndependent_ge V.2 le_rfl
      calc Fintype.card RType * (∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i))
          = ∑ _ : RType, (∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i)) := by
            simp [Finset.sum_const]
        _ ≤ ∑ V : RType, Fintype.card (Fiber V) := Finset.sum_le_sum (fun V _ => hfib V)
        _ = Fintype.card (Σ V : RType, Fiber V) := (Fintype.card_sigma).symm
        _ ≤ Fintype.card (Fin r.val → W) := Fintype.card_le_of_injective inj hinj
        _ = p ^ (t * r.val) := by
            rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
              ZMod.card, ← pow_mul]
    -- Lower bound the product in ℝ using Weierstrass
    let prodN := ∏ i ∈ Finset.range r.val, (p ^ r.val - p ^ i)
    have hprodReal : (1 / 2 : ℝ) * (p : ℝ) ^ (r.val * r.val) ≤ (prodN : ℝ) := by
      let a : ℕ → ℝ := fun j => (p : ℝ)⁻¹ ^ (j + 1)
      have ha0 : ∀ j ∈ Finset.range r.val, 0 ≤ a j := fun _ _ => by positivity
      have ha1 : ∀ j ∈ Finset.range r.val, a j ≤ 1 := by
        intro j _
        have hle1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        exact pow_le_one₀ (by positivity) hle1
      have hwei := weierstrass_prod_ge (Finset.range r.val) a ha0 ha1
      have hgeo : ∑ j ∈ Finset.range r.val, a j ≤ (1 / 2 : ℝ) := by
        have hsum_eq : ∑ j ∈ Finset.range r.val, a j * (p - 1 : ℝ) ≤ (p : ℝ)⁻¹ * p := by
          -- telescoping sum: a j * (p - 1) = p^(-j) - p^(-(j+1))
          have htel : ∀ j, a j * ((p : ℝ) - 1) = (p : ℝ)⁻¹ ^ j - (p : ℝ)⁻¹ ^ (j + 1) := by
            intro j
            simp only [a, pow_succ]
            field_simp
          simp_rw [htel, Finset.sum_range_sub' (fun j => (p : ℝ)⁻¹ ^ j) r.val]
          simp only [pow_zero]
          have hinv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ ^ r.val := by positivity
          have hpp : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hpR.ne'
          linarith
        have hpm1 : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
        have hsum_nn : 0 ≤ ∑ j ∈ Finset.range r.val, a j := Finset.sum_nonneg ha0
        have hmul2 : 2 * ∑ j ∈ Finset.range r.val, a j ≤ (∑ j ∈ Finset.range r.val, a j) * ((p : ℝ) - 1) := by
          nlinarith
        rw [← Finset.sum_mul] at hsum_eq
        have hpp : (p : ℝ)⁻¹ * (p : ℝ) = 1 := inv_mul_cancel₀ hpR.ne'
        linarith
      have hprod1m : (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.range r.val, (1 - a j) := by linarith
      -- Relate ∏ i < r, (p^r - p^i) to p^(r^2) * ∏ j < r, (1 - a j)
      have hcast : ∀ i ∈ Finset.range r.val,
          ((p ^ r.val - p ^ i : ℕ) : ℝ) = (p : ℝ) ^ r.val * (1 - (p : ℝ)⁻¹ ^ (r.val - i)) := by
        intro i hi
        have hir : i ≤ r.val := (Finset.mem_range.mp hi).le
        have hleN : p ^ i ≤ p ^ r.val := Nat.pow_le_pow_right hp.out.pos hir
        rw [Nat.cast_sub hleN, Nat.cast_pow, Nat.cast_pow]
        have hpow_eq : (p : ℝ) ^ i = (p : ℝ) ^ r.val * (p : ℝ)⁻¹ ^ (r.val - i) := by
          rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (by positivity)]
          rw [← pow_add, Nat.add_sub_cancel' hir]
        rw [hpow_eq]
        ring
      have hrew : (prodN : ℝ) = (p : ℝ) ^ (r.val * r.val) *
          ∏ i ∈ Finset.range r.val, (1 - (p : ℝ)⁻¹ ^ (r.val - i)) := by
        simp only [prodN, Nat.cast_prod]
        rw [Finset.prod_congr rfl hcast, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_range, ← pow_mul]
      have href : ∏ i ∈ Finset.range r.val, (1 - (p : ℝ)⁻¹ ^ (r.val - i)) =
          ∏ j ∈ Finset.range r.val, (1 - a j) := by
        rw [← Finset.prod_range_reflect (fun j => 1 - (p : ℝ)⁻¹ ^ (j + 1)) r.val]
        refine Finset.prod_congr rfl ?_
        intro i hi
        have hil : i < r.val := Finset.mem_range.mp hi
        have hsub : r.val - 1 - i + 1 = r.val - i := by omega
        simp only [hsub]
      rw [hrew, href]
      calc (1 / 2 : ℝ) * (p : ℝ) ^ (r.val * r.val)
          = (p : ℝ) ^ (r.val * r.val) * (1 / 2 : ℝ) := by ring
        _ ≤ (p : ℝ) ^ (r.val * r.val) * ∏ j ∈ Finset.range r.val, (1 - a j) :=
          mul_le_mul_of_nonneg_left hprod1m (by positivity)
    have hleReal : (Fintype.card RType : ℝ) * (prodN : ℝ) ≤ (p : ℝ) ^ (t * r.val) := by
      exact_mod_cast hleNat
    have hdiv : (Fintype.card RType : ℝ) * ((1 / 2 : ℝ) * (p : ℝ) ^ (r.val * r.val)) ≤
        (p : ℝ) ^ (t * r.val) := by
      calc _ ≤ (Fintype.card RType : ℝ) * (prodN : ℝ) :=
            mul_le_mul_of_nonneg_left hprodReal (Nat.cast_nonneg _)
        _ ≤ _ := hleReal
    have hrle : r.val ≤ t := Nat.lt_succ_iff.mp r.2
    have hexp_diff : t * r.val = r.val * r.val + r.val * (t - r.val) := by
      have : r.val + (t - r.val) = t := Nat.add_sub_cancel' hrle
      nlinarith
    rw [hexp_diff, pow_add] at hdiv
    have hprrPos : (0 : ℝ) < (p : ℝ) ^ (r.val * r.val) := by positivity
    have hstep1 : (Fintype.card RType : ℝ) * (1 / 2 : ℝ) ≤ (p : ℝ) ^ (r.val * (t - r.val)) := by
      nlinarith [mul_le_mul_of_nonneg_right hdiv (inv_pos.mpr hprrPos).le,
        inv_mul_cancel₀ hprrPos.ne']
    have hpow_rpow : (p : ℝ) ^ (r.val * (t - r.val)) =
        (p : ℝ) ^ ((r.val * (t - r.val) : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    have hquad : ((r.val * (t - r.val) : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 / 4 := by
      have hrR : (r.val : ℝ) ≤ t := by exact_mod_cast hrle
      have hsub : ((t - r.val : ℕ) : ℝ) = (t : ℝ) - r.val := Nat.cast_sub hrle
      rw [Nat.cast_mul, hsub]
      nlinarith [sq_nonneg ((t : ℝ) - 2 * r.val)]
    have hp1 : (1 : ℝ) ≤ p := by linarith
    calc (Fintype.card RType : ℝ)
        ≤ 2 * (p : ℝ) ^ (r.val * (t - r.val)) := by linarith
      _ = 2 * (p : ℝ) ^ ((r.val * (t - r.val) : ℕ) : ℝ) := by rw [hpow_rpow]
      _ ≤ 2 * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le hp1 hquad
  calc (Nat.card (Subgroup (Multiplicative (Fin t → ZMod p))) : ℝ)
      ≤ (Fintype.card (Submodule (ZMod p) W) : ℝ) := by exact_mod_cast hcardSub
    _ = ∑ r : Fin (t + 1),
          (Fintype.card {V : Submodule (ZMod p) W // Module.finrank (ZMod p) V = r.val} : ℝ) := by
        exact_mod_cast hcardRank
    _ ≤ ∑ _ : Fin (t + 1), 2 * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) :=
        Finset.sum_le_sum (fun r _ => hperRank r)
    _ = 2 * (t + 1 : ℝ) * (p : ℝ) ^ ((t : ℝ) ^ 2 / 4) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/- ### Part C Helpers: Prime-order permutation subgroups and shift module generation -/

private theorem padicValNat_factorial_self {p : ℕ} [hp : Fact p.Prime] :
    padicValNat p (Nat.factorial p) = 1 := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hmul : Nat.factorial p = p * Nat.factorial (p - 1) := (Nat.mul_factorial_pred hp0).symm
  have hnot : ¬ p ∣ Nat.factorial (p - 1) := by
    rw [hp.out.dvd_factorial]
    omega
  rw [hmul, padicValNat.mul hp0 (Nat.factorial_ne_zero _),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd hnot]

private theorem isPGroup_card_dvd_p_of_card_eq_p {p : ℕ} [hp : Fact p.Prime]
    {F : Type*} [Fintype F] [DecidableEq F] (hF : Fintype.card F = p)
    {K : Subgroup (Equiv.Perm F)} (hK : IsPGroup p K) :
    Nat.card K ∣ p := by
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hK
  have hdvd : Nat.card K ∣ Nat.card (Equiv.Perm F) := Subgroup.card_subgroup_dvd_card K
  rw [hr, Nat.card_eq_fintype_card (α := Equiv.Perm F), Fintype.card_perm, hF] at hdvd
  have hle : r ≤ padicValNat p (Nat.factorial p) :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero p)).mp hdvd
  rw [padicValNat_factorial_self] at hle
  rw [hr]
  simpa using Nat.pow_dvd_pow p hle

private theorem perm_prime_pow_fix {p : ℕ} [hp : Fact p.Prime] {α : Type*}
    (g : Equiv.Perm α) (hgp : g ^ p = 1) (x : α)
    {m : ℕ} (hm0 : 0 < m) (hmp : m < p) (hfix : (g ^ m) x = x) : g x = x := by
  let a : ZMod p := (m : ZMod p)
  have ha0 : a ≠ 0 := by
    intro h0
    have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
    exact Nat.not_dvd_of_pos_of_lt hm0 hmp hdvd
  let d : ℕ := (a⁻¹).val
  have hmul : ((m * d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    simp only [Nat.cast_mul, Nat.cast_one, a, d, ZMod.natCast_zmod_val, mul_inv_cancel₀ ha0]
  have hmod : m * d % p = 1 % p := (ZMod.natCast_eq_natCast_iff' (m * d) 1 p).mp hmul
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp.out.one_lt
  rw [h1mod] at hmod
  have hpow_eq : g ^ (m * d) = g := by
    have hdiv := Nat.div_add_mod (m * d) p
    rw [hmod] at hdiv
    conv_lhs => rw [← hdiv, pow_add, pow_mul, hgp, one_pow, one_mul, pow_one]
  have hfixd : ∀ n : ℕ, ((g ^ m) ^ n) x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hhd := hfixd d
  rw [← pow_mul, hpow_eq] at hhd
  exact hhd

private theorem perm_prime_pow_inj_of_not_fix {p : ℕ} [hp : Fact p.Prime] {α : Type*}
    (g : Equiv.Perm α) (hgp : g ^ p = 1) (x : α) (hnfx : g x ≠ x) :
    Function.Injective (fun z : ZMod p => (g ^ z.val) x) := by
  intro z₁ z₂ hz
  dsimp only at hz
  by_contra hne
  rcases lt_or_gt_of_ne (fun hv => hne ((@ZMod.val_injective p) hv)) with hlt | hgt
  · have hdiff : (g ^ (z₂.val - z₁.val)) x = x := by
      apply (g ^ z₁.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hz]
    exact hnfx (perm_prime_pow_fix g hgp x (Nat.sub_pos_of_lt hlt)
      (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt z₂)) hdiff)
  · have hdiff : (g ^ (z₁.val - z₂.val)) x = x := by
      apply (g ^ z₂.val).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hgt.le, ← hz]
    exact hnfx (perm_prime_pow_fix g hgp x (Nat.sub_pos_of_lt hgt)
      (lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt z₁)) hdiff)

private theorem perm_p_transitive_cyclic {p : ℕ} [hp : Fact p.Prime]
    {F : Type*} [Fintype F] [DecidableEq F] (hF : Fintype.card F = p)
    {H : Subgroup (Equiv.Perm F)} (hH : IsPGroup p H) (htrans : MulAction.IsPretransitive H F) :
    Nat.card H = p ∧ IsCyclic H ∧
      ∃ c : H, Subgroup.zpowers c = ⊤ ∧ orderOf c = p ∧
        ∀ x : F, Function.Bijective (fun z : ZMod p => (c.1 ^ z.val) x) := by
  have hdvd : Nat.card H ∣ p := isPGroup_card_dvd_p_of_card_eq_p hF hH
  have hneBot : H ≠ ⊥ := by
    intro hbot
    obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (hF ▸ hp.out.pos : 0 < Fintype.card F)
    have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (hF ▸ hp.out.one_lt)
    obtain ⟨y, hy⟩ := exists_ne x₀
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x₀ y
    have hmem : h.1 ∈ (⊥ : Subgroup (Equiv.Perm F)) := hbot ▸ h.2
    have hh1 : h = 1 := Subtype.ext (Subgroup.mem_bot.mp hmem)
    rw [hh1, one_smul] at hh
    exact hy hh.symm
  have hgt1 : 1 < Nat.card H := by
    rw [Finite.one_lt_card_iff_nontrivial]
    obtain ⟨h, hh⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hneBot
    exact ⟨⟨h, 1, hh⟩⟩
  have hcardH : Nat.card H = p := (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
  have hcyc : IsCyclic H := isCyclic_of_prime_card hcardH
  obtain ⟨c, hcOrd⟩ := hcyc.exists_ofOrder_eq_natCard
  rw [hcardH] at hcOrd
  have hzp : Subgroup.zpowers c = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hcOrd, hcardH]
  have hcp : c.1 ^ p = 1 := by
    have : c ^ p = 1 := hcOrd ▸ pow_orderOf_eq_one c
    exact congrArg Subtype.val this
  refine ⟨hcardH, hcyc, c, hzp, hcOrd, ?_⟩
  intro x
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card, hF]⟩
  apply perm_prime_pow_inj_of_not_fix c.1 hcp x
  intro hfix
  have hfixPow : ∀ n : ℕ, (c.1 ^ n) x = x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hfixInt : ∀ n : ℤ, (c.1 ^ n) x = x := by
    intro n
    cases n with
    | ofNat m => simpa using hfixPow m
    | negSucc m =>
      have : (c.1 ^ (m + 1)) x = x := hfixPow (m + 1)
      apply (c.1 ^ (m + 1)).injective
      rw [← Equiv.Perm.mul_apply, zpow_negSucc, mul_inv_cancel, Equiv.Perm.one_apply, this]
  have : Nontrivial F := Fintype.one_lt_card_iff_nontrivial.mp (hF ▸ hp.out.one_lt)
  obtain ⟨y, hy⟩ := exists_ne x
  obtain ⟨h, hh⟩ := MulAction.exists_smul_eq H x y
  have hmem : h ∈ Subgroup.zpowers c := hzp ▸ Subgroup.mem_top h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hval : h.1 = c.1 ^ n := by rw [← hn]; rfl
  change h.1 x = y at hh
  rw [hval, hfixInt n] at hh
  exact hy hh.symm

private theorem module_shift_gen {p : ℕ} [hp : Fact p.Prime]
    {B : Type*} [Fintype B] [DecidableEq B]
    (z : Equiv.Perm B) (hzp : z ^ p = 1) (_hnfp : ∀ b : B, z b ≠ b)
    (W : Submodule (ZMod p) (B → ZMod p))
    (hWinv : ∀ w ∈ W, (fun b => w (z⁻¹ b)) ∈ W) :
    ∃ (T : Finset W), T.card ≤ Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers z) B) ∧
      Submodule.span (ZMod p)
        {u : W | ∃ w ∈ T, ∃ r < p, u.1 = (fun b => w.1 ((z⁻¹ ^ r) b))} = ⊤ := by
  classical
  let S_op : (B → ZMod p) →ₗ[ZMod p] (B → ZMod p) :=
    { toFun := fun f b => f (z⁻¹ b)
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  have hS_pow : ∀ (r : ℕ) (f : B → ZMod p) (b : B), (S_op ^ r) f b = f ((z⁻¹ ^ r) b) := by
    intro r
    induction r with
    | zero => intro f b; simp
    | succ r ih =>
      intro f b
      rw [pow_succ', Module.End.mul_apply]
      change ((S_op ^ r) f) (z⁻¹ b) = f ((z⁻¹ ^ (r + 1)) b)
      rw [ih f (z⁻¹ b), pow_succ, Equiv.Perm.mul_apply]
  have hSp : S_op ^ p = 1 := by
    apply LinearMap.ext
    intro f
    ext b
    rw [hS_pow]
    have hinvp : z⁻¹ ^ p = 1 := by rw [inv_pow, hzp, inv_one]
    simp [hinvp]
  let T_op : Module.End (ZMod p) (B → ZMod p) := S_op - 1
  have hTp : T_op ^ p = 0 := by
    have hcomm : Commute S_op (-1 : Module.End (ZMod p) (B → ZMod p)) :=
      Commute.neg_right (Commute.one_right S_op)
    have hadd : T_op ^ p = (S_op + (-1)) ^ p := by
      dsimp [T_op]
      rw [sub_eq_add_neg]
    rw [hadd, hcomm.add_pow p]
    have hpEnd : (p : Module.End (ZMod p) (B → ZMod p)) = 0 := by
      apply LinearMap.ext
      intro f
      rw [Module.End.natCast_apply, LinearMap.zero_apply]
      ext b
      change (p • (f b) : ZMod p) = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have hkill : ∀ k ∈ Finset.range (p + 1), k ≠ 0 → k ≠ p →
        S_op ^ k * (-1 : Module.End (ZMod p) (B → ZMod p)) ^ (p - k) * ↑(p.choose k) = 0 := by
      intro k hk hk0 hkp
      have hklt : k < p := by
        have := Finset.mem_range.mp hk
        omega
      have hdvd : p ∣ p.choose k := hp.out.dvd_choose_self hk0 hklt
      obtain ⟨m, hm⟩ := hdvd
      rw [hm, Nat.cast_mul, hpEnd, zero_mul, mul_zero]
    rw [Finset.sum_eq_add_of_mem (0 : ℕ) p (by simp) (by simp) hp.out.ne_zero.symm
      (fun k hk hne => hkill k hk hne.1 hne.2)]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      Nat.sub_self, Nat.choose_self, hSp, one_mul]
    have hnegSq : (-1 : Module.End (ZMod p) (B → ZMod p)) ^ 2 = 1 :=
      LinearMap.ext fun f => by simp [pow_two]
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · obtain ⟨k0, hk0⟩ := (h2 ▸ even_two : Even p)
      have hneg1 : (-1 : Module.End (ZMod p) (B → ZMod p)) ^ p = 1 := by
        conv_lhs => rhs; rw [hk0]
        rw [← two_mul, pow_mul, hnegSq, one_pow]
      rw [hneg1]
      have hp2 : (1 + 1 : Module.End (ZMod p) (B → ZMod p)) = ↑p := by
        have h11 : (1 + 1 : Module.End (ZMod p) (B → ZMod p)) = ↑(2 : ℕ) := by
          rw [← Nat.cast_one, ← Nat.cast_add]
        rw [h11]
        exact congrArg Nat.cast h2.symm
      rw [hp2, hpEnd]
    · obtain ⟨k0, hk0⟩ := Nat.odd_iff.mpr hodd
      conv_lhs => lhs; rhs; rw [hk0]
      rw [pow_add, pow_mul, hnegSq, one_pow, one_mul, pow_one, neg_add_cancel]
  -- Rank of ker T_op is at most card (orbit quotient)
  let Cz : Subgroup (Equiv.Perm B) := Subgroup.zpowers z
  let Ω := MulAction.orbitRel.Quotient Cz B
  let toOrbFun : LinearMap.ker T_op →ₗ[ZMod p] (Ω → ZMod p) :=
    { toFun := fun f O => f.1 (Quotient.out O)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have htoOrbInj : Function.Injective toOrbFun := by
    intro f₁ f₂ hf
    ext b
    have hker : ∀ (f : LinearMap.ker T_op) (x : B), f.1 (z⁻¹ x) = f.1 x := by
      intro f x
      have hT : T_op f.1 = 0 := LinearMap.mem_ker.mp f.2
      have hS : S_op f.1 = f.1 := sub_eq_zero.mp hT
      exact congrFun hS x
    have hkerPow : ∀ (f : LinearMap.ker T_op) (n : ℕ) (x : B), f.1 ((z⁻¹ ^ n) x) = f.1 x := by
      intro f n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, hker f, ih x]
    have hinv_z : ∀ (f : LinearMap.ker T_op) (x : B), f.1 (z x) = f.1 x := by
      intro f x
      simpa using (hker f (z x)).symm
    have hkerNatPow : ∀ (f : LinearMap.ker T_op) (n : ℕ) (x : B), f.1 ((z ^ n) x) = f.1 x := by
      intro f n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, hinv_z f, ih x]
    have hkerZpow : ∀ (f : LinearMap.ker T_op) (n : ℤ) (x : B), f.1 ((z ^ n) x) = f.1 x := by
      intro f n x
      cases n with
      | ofNat m => simpa using hkerNatPow f m x
      | negSucc m =>
        have hx : (z ^ Int.negSucc m) x = (z⁻¹ ^ (m + 1)) x := by
          rw [zpow_negSucc, inv_pow]
        rw [hx, hkerPow f (m + 1) x]
    let O : Ω := Quotient.mk'' b
    have hrel : (MulAction.orbitRel Cz B).r b (Quotient.out O) :=
      Quotient.exact' (Quotient.out_eq O).symm
    obtain ⟨g, hg⟩ := hrel
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hgb : (z ^ n) (Quotient.out O) = b := by
      have hg1 : g.1 = z ^ n := hn.symm
      have hg' : g.1 (Quotient.out O) = b := hg
      rw [← hg1]
      exact hg'
    have h1 := hkerZpow f₁ n (Quotient.out O)
    have h2 := hkerZpow f₂ n (Quotient.out O)
    rw [hgb] at h1 h2
    have hO : toOrbFun f₁ O = toOrbFun f₂ O := congrFun hf O
    dsimp [toOrbFun] at hO
    rw [h1, h2, hO]
  have hfinKer : Module.finrank (ZMod p) (LinearMap.ker T_op) ≤ Fintype.card Ω := by
    calc Module.finrank (ZMod p) (LinearMap.ker T_op)
        ≤ Module.finrank (ZMod p) (Ω → ZMod p) :=
          LinearMap.finrank_le_finrank_of_injective htoOrbInj
      _ = Fintype.card Ω := Module.finrank_fintype_fun_eq_card (ZMod p)
  -- Restrict S_op and T_op to W
  let S_W : W →ₗ[ZMod p] W :=
    { toFun := fun w => ⟨S_op w.1, hWinv w.1 w.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hSW_pow : ∀ (r : ℕ) (w : W), ((S_W ^ r) w).1 = (S_op ^ r) w.1 := by
    intro r
    induction r with
    | zero => intro w; rfl
    | succ r ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      exact congrArg S_op (ih w)
  have hSWp : S_W ^ p = 1 := by
    ext w b
    have h1 := congrFun (congrArg Subtype.val (rfl : (S_W ^ p) w = (S_W ^ p) w)) b
    rw [hSW_pow p w, hSp]
    rfl
  let T_W : W →ₗ[ZMod p] W := S_W - 1
  have hTW_pow : ∀ (r : ℕ) (w : W), ((T_W ^ r) w).1 = (T_op ^ r) w.1 := by
    intro r
    induction r with
    | zero => intro w; rfl
    | succ r ih =>
      intro w
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change ((S_W - 1) ((T_W ^ r) w)).1 = (S_op - 1) ((T_op ^ r) w.1)
      have h1 := ih w
      change S_op ((T_W ^ r) w).1 - ((T_W ^ r) w).1 = S_op ((T_op ^ r) w.1) - (T_op ^ r) w.1
      rw [h1]
  have hTWp : T_W ^ p = 0 := by
    ext w b
    change ((T_W ^ p) w).1 b = 0
    rw [hTW_pow p w, hTp]
    rfl
  let kerInj : LinearMap.ker T_W →ₗ[ZMod p] LinearMap.ker T_op :=
    { toFun := fun w => ⟨w.1.1, by
        have h1 : T_W w.1 = 0 := LinearMap.mem_ker.mp w.2
        have h2 : (T_W w.1).1 = 0 := congrArg Subtype.val h1
        change T_op w.1.1 = 0
        have h3 := hTW_pow 1 w.1
        simp only [pow_one] at h3
        rw [← h3, h2]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hkerInj : Function.Injective kerInj := fun w₁ w₂ h =>
    Subtype.ext (Subtype.ext (congrArg (fun x : LinearMap.ker T_op => x.1) h))
  have hfinKerW : Module.finrank (ZMod p) (LinearMap.ker T_W) ≤ Fintype.card Ω :=
    (LinearMap.finrank_le_finrank_of_injective hkerInj).trans hfinKer
  have hfinQuot : Module.finrank (ZMod p) (W ⧸ LinearMap.range T_W) ≤ Fintype.card Ω := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range T_W)
    have h2 := LinearMap.finrank_range_add_finrank_ker T_W
    omega
  -- Basis of W / range T_W
  let basisQ := Module.finBasis (ZMod p) (W ⧸ LinearMap.range T_W)
  let d := Module.finrank (ZMod p) (W ⧸ LinearMap.range T_W)
  let liftW : Fin d → W := fun i =>
    (Submodule.mkQ_surjective (LinearMap.range T_W) (basisQ i)).choose
  have hliftW : ∀ i : Fin d, (LinearMap.range T_W).mkQ (liftW i) = basisQ i :=
    fun i => (Submodule.mkQ_surjective (LinearMap.range T_W) (basisQ i)).choose_spec
  let Tfin : Finset W := Finset.univ.image liftW
  have hTcard : Tfin.card ≤ Nat.card Ω := by
    rw [Nat.card_eq_fintype_card]
    exact (Finset.card_image_le.trans (by simp [d])).trans hfinQuot
  refine ⟨Tfin, hTcard, ?_⟩
  let genSet : Set W := {u : W | ∃ w ∈ Tfin, ∃ r < p, u.1 = (fun b => w.1 ((z⁻¹ ^ r) b))}
  let U : Submodule (ZMod p) W := Submodule.span (ZMod p) genSet
  change U = ⊤
  have hSW_gen : ∀ w ∈ Tfin, ∀ r < p, ((S_W ^ r) w) ∈ U := by
    intro w hw r hr
    apply Submodule.subset_span
    refine ⟨w, hw, r, hr, ?_⟩
    rw [hSW_pow r w]
    ext b
    rw [hS_pow]
  have hSU : ∀ u ∈ U, S_W u ∈ U := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨w, hw, r, hr, hx_eq⟩
      have hx_sw : x = (S_W ^ r) w := by
        ext b
        rw [hx_eq, hSW_pow r w, hS_pow]
      rw [hx_sw, ← Module.End.mul_apply, ← pow_succ']
      by_cases hr1 : r + 1 < p
      · exact hSW_gen w hw (r + 1) hr1
      · have hrp : r + 1 = p := by omega
        rw [hrp, hSWp, Module.End.one_apply]
        simpa using hSW_gen w hw 0 hp.out.pos
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul a _ _ hx => rw [map_smul]; exact U.smul_mem a hx
  have hTU : ∀ u ∈ U, T_W u ∈ U := by
    intro u hu
    exact U.sub_mem (hSU u hu) hu
  have hTW_pow_U : ∀ (r : ℕ) (u : W), u ∈ U → (T_W ^ r) u ∈ U := by
    intro r
    induction r with
    | zero => intro u hu; simpa using hu
    | succ r ih =>
      intro u hu
      rw [pow_succ', Module.End.mul_apply]
      exact hTU _ (ih u hu)
  have hbase : ∀ w : W, ∃ u ∈ U, ∃ v : W, w = u + T_W v := by
    intro w
    let q := (LinearMap.range T_W).mkQ w
    have hq : q = ∑ i : Fin d, basisQ.repr q i • basisQ i := (basisQ.sum_repr q).symm
    let u₀ : W := ∑ i : Fin d, basisQ.repr q i • liftW i
    have hu₀U : u₀ ∈ U := by
      apply Submodule.sum_mem
      intro i _
      apply U.smul_mem
      simpa using hSW_gen (liftW i) (Finset.mem_image_of_mem liftW (Finset.mem_univ i)) 0 hp.out.pos
    have hsub : w - u₀ ∈ LinearMap.range T_W := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change (LinearMap.range T_W).mkQ (w - u₀) = 0
      rw [map_sub, sub_eq_zero]
      change q = (LinearMap.range T_W).mkQ (∑ i : Fin d, basisQ.repr q i • liftW i)
      rw [map_sum]
      simp_rw [map_smul, hliftW]
      exact hq
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hsub
    exact ⟨u₀, hu₀U, v, by rw [hv]; abel⟩
  have hind : ∀ r : ℕ, ∀ w : W, ∃ u ∈ U, ∃ v : W, w = u + (T_W ^ r) v := by
    intro r
    induction r with
    | zero => intro w; exact ⟨0, U.zero_mem, w, by simp⟩
    | succ r ih =>
      intro w
      obtain ⟨u₁, hu₁, v₁, hw₁⟩ := ih w
      obtain ⟨u₂, hu₂, v₂, hv₁⟩ := hbase v₁
      refine ⟨u₁ + (T_W ^ r) u₂, U.add_mem hu₁ (hTW_pow_U r u₂ hu₂), v₂, ?_⟩
      rw [hw₁, hv₁, map_add, pow_succ, Module.End.mul_apply]
      abel
  rw [eq_top_iff]
  intro w _
  obtain ⟨u, hu, v, hw⟩ := hind p w
  have hv0 : (T_W ^ p) v = 0 := by rw [hTWp, LinearMap.zero_apply]
  rw [hw, hv0, add_zero]
  exact hu

/- ### Part C: Transitive p-group normal-generation bound -/

private theorem block_system_exists {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 2 ≤ k)
    {α : Type} [Fintype α] [DecidableEq α] (hcard : Fintype.card α = p ^ k)
    (G : Subgroup (Equiv.Perm α)) (hG : IsPGroup p G) (htrans : MulAction.IsPretransitive G α) :
    ∃ (M : Subgroup G),
      M.index = p ^ (k - 1) ∧
      ∃ proj : α → (G ⧸ M),
        (∀ (g : G) (x : α), proj (g • x) = g • proj x) ∧
        (∀ b : G ⧸ M, Nat.card {x : α // proj x = b} = p) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hcardPos : 0 < Fintype.card α := hcard ▸ pow_pos hp.out.pos k
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hcardPos
  let G₀ : Subgroup G := MulAction.stabilizer G x₀
  have hG₀idx : G₀.index = p ^ k := by
    rw [Subgroup.index_eq_card]
    have hOrb : MulAction.orbit G x₀ = Set.univ := MulAction.orbit_eq_univ G x₀
    have e := (MulAction.orbitEquivQuotientStabilizer G x₀).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    calc Fintype.card (MulAction.orbit G x₀)
        = Nat.card (MulAction.orbit G x₀) := (Nat.card_eq_fintype_card).symm
      _ = Nat.card (Set.univ : Set α) := by rw [hOrb]
      _ = Fintype.card α := by simp
      _ = p ^ k := hcard
  have hpk1 : 1 < p ^ k := one_lt_pow₀ hp.out.one_lt (by omega)
  have hG₀lt : G₀ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : G₀.index = 1 := by rw [htop, Subgroup.index_top]
    omega
  have : Group.IsNilpotent G := hG.isNilpotent
  have hG₀norm : G₀ < Subgroup.normalizer (G₀ : Set G) :=
    Group.normalizerCondition_of_isNilpotent G₀ hG₀lt
  let N : Subgroup G := Subgroup.normalizer (G₀ : Set G)
  let G₀N : Subgroup N := G₀.subgroupOf N
  have : G₀N.Normal := by
    constructor
    rintro ⟨m, hmN⟩ hmG ⟨n, hnN⟩
    have hm0 : m ∈ G₀ := hmG
    have hconj : n * m * n⁻¹ ∈ G₀ := by
      change n ∈ Subgroup.normalizer (G₀ : Set G) at hnN
      exact (hnN m).mp hm0
    exact hconj
  let Q := N ⧸ G₀N
  let f : N →* Q := QuotientGroup.mk' G₀N
  have hG₀N_ne_top : G₀N ≠ ⊤ := by
    intro htop
    have hNG₀ : N ≤ G₀ := by
      intro x hxN
      have hxtop : (⟨x, hxN⟩ : N) ∈ (⊤ : Subgroup N) := trivial
      rw [← htop] at hxtop
      exact hxtop
    exact hG₀norm.not_ge hNG₀
  have instQ : Nontrivial Q := QuotientGroup.nontrivial_iff.mpr hG₀N_ne_top
  have hN : IsPGroup p N := hG.to_subgroup N
  have hQ : IsPGroup p Q := hN.of_surjective f (QuotientGroup.mk'_surjective G₀N)
  have hpdvdQ : p ∣ Nat.card Q := by
    rcases hQ.card_eq_or_dvd with h1 | hd
    · exact False.elim ((not_subsingleton_iff_nontrivial.mpr instQ)
        (Nat.card_eq_one_iff_unique.mp h1).1)
    · exact hd
  obtain ⟨q, hqOrd⟩ := exists_prime_orderOf_dvd_card' p hpdvdQ
  let L_Q : Subgroup Q := Subgroup.zpowers q
  let L_N : Subgroup N := L_Q.comap f
  let M : Subgroup G := L_N.map N.subtype
  have hG₀M : G₀ ≤ M := by
    intro g hg
    have hgN : g ∈ N := Subgroup.le_normalizer hg
    refine ⟨⟨g, hgN⟩, ?_, rfl⟩
    change f ⟨g, hgN⟩ ∈ L_Q
    have hker : ⟨g, hgN⟩ ∈ f.ker := by
      rw [QuotientGroup.ker_mk']
      exact hg
    rw [MonoidHom.mem_ker.mp hker]
    exact L_Q.one_mem
  have hMN : M ≤ N := by
    intro g hg
    obtain ⟨⟨x, hxN⟩, _, rfl⟩ := hg
    exact hxN
  have hMsubN : M.subgroupOf N = L_N := Subgroup.comap_map_eq_self_of_injective N.subtype_injective L_N
  have hrelM : G₀.relIndex M = p := by
    have hk' : G₀N.relIndex L_N = f.ker.relIndex L_N :=
      congrArg (fun H : Subgroup N => H.relIndex L_N) (QuotientGroup.ker_mk' G₀N).symm
    calc G₀.relIndex M
        = G₀N.relIndex (M.subgroupOf N) := (Subgroup.relIndex_subgroupOf hMN).symm
      _ = G₀N.relIndex L_N := by rw [hMsubN]
      _ = f.ker.relIndex L_N := hk'
      _ = Nat.card (L_N.map f) := Subgroup.relIndex_ker L_N f
      _ = Nat.card L_Q := by
          rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective G₀N)]
      _ = orderOf q := Nat.card_zpowers q
      _ = p := hqOrd
  have hMidx : M.index = p ^ (k - 1) := by
    have hmul := Subgroup.relIndex_mul_index hG₀M
    rw [hrelM, hG₀idx] at hmul
    have hpow : p ^ k = p * p ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow] at hmul
    exact Nat.mul_left_cancel hp.out.pos hmul
  refine ⟨M, hMidx, ?_⟩
  have hex : ∀ x : α, ∃ g : G, g • x₀ = x := fun x => MulAction.exists_smul_eq G x₀ x
  let rep : α → G := fun x => (hex x).choose
  have hrep : ∀ x : α, rep x • x₀ = x := fun x => (hex x).choose_spec
  let proj : α → (G ⧸ M) := fun x => (rep x : G ⧸ M)
  have hsmul : ∀ (g : G) (x : α), proj (g • x) = g • proj x := by
    intro g x
    change (rep (g • x) : G ⧸ M) = ((g * rep x : G) : G ⧸ M)
    rw [QuotientGroup.eq]
    apply hG₀M
    change ((rep (g • x))⁻¹ * (g * rep x)) • x₀ = x₀
    calc ((rep (g • x))⁻¹ * (g * rep x)) • x₀
        = (rep (g • x))⁻¹ • ((g * rep x) • x₀) := mul_smul _ _ _
      _ = (rep (g • x))⁻¹ • (g • (rep x • x₀)) := by rw [mul_smul]
      _ = (rep (g • x))⁻¹ • (g • x) := by rw [hrep x]
      _ = (rep (g • x))⁻¹ • (rep (g • x) • x₀) := by rw [hrep (g • x)]
      _ = x₀ := inv_smul_smul _ _
  refine ⟨proj, hsmul, ?_⟩
  let _ : Fintype (G ⧸ M) := Fintype.ofFinite (G ⧸ M)
  let oneB : G ⧸ M := QuotientGroup.mk (1 : G)
  have hfib_eq : ∀ b : G ⧸ M,
      Fintype.card {x : α // proj x = b} = Fintype.card {x : α // proj x = oneB} := by
    intro b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
    have hg1 : g • oneB = (g : G ⧸ M) := by
      change ((g * 1 : G) : G ⧸ M) = (g : G ⧸ M)
      rw [mul_one]
    let e : {x : α // proj x = oneB} ≃ {x : α // proj x = (g : G ⧸ M)} :=
      { toFun := fun ⟨x, hx⟩ => ⟨g • x, by rw [hsmul, hx, hg1]⟩
        invFun := fun ⟨y, hy⟩ => ⟨g⁻¹ • y, by
          rw [hsmul, hy, ← hg1, inv_smul_smul]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul g x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (smul_inv_smul g y) }
    exact (Fintype.card_congr e).symm
  have hpart : (Σ b : G ⧸ M, {x : α // proj x = b}) ≃ α :=
    { toFun := fun ⟨_, x⟩ => x.1
      invFun := fun x => ⟨proj x, ⟨x, rfl⟩⟩
      left_inv := fun ⟨b, ⟨x, hx⟩⟩ => by subst hx; rfl
      right_inv := fun _ => rfl }
  have hsum : Fintype.card (G ⧸ M) * Fintype.card {x : α // proj x = oneB} = p ^ k := by
    calc Fintype.card (G ⧸ M) * Fintype.card {x : α // proj x = oneB}
        = ∑ _ : G ⧸ M, Fintype.card {x : α // proj x = oneB} := by
          simp [Finset.sum_const]
      _ = ∑ b : G ⧸ M, Fintype.card {x : α // proj x = b} :=
          Finset.sum_congr rfl (fun b _ => (hfib_eq b).symm)
      _ = Fintype.card (Σ b : G ⧸ M, {x : α // proj x = b}) := (Fintype.card_sigma).symm
      _ = Fintype.card α := Fintype.card_congr hpart
      _ = p ^ k := hcard
  have hcardB : Fintype.card (G ⧸ M) = p ^ (k - 1) := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hMidx]
  have hpk1pos : 0 < p ^ (k - 1) := pow_pos hp.out.pos (k - 1)
  have hpow : p ^ k = p ^ (k - 1) * p := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [hcardB, hpow] at hsum
  have hfib1 : Fintype.card {x : α // proj x = oneB} = p :=
    Nat.mul_left_cancel hpk1pos hsum
  intro b
  rw [Nat.card_eq_fintype_card]
  exact (hfib_eq b).trans hfib1

private theorem kernel_normal_gen {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 2 ≤ k)
    {α B : Type} [Fintype α] [DecidableEq α] [Fintype B] [DecidableEq B]
    (hcardB : Fintype.card B = p ^ (k - 1))
    (G : Subgroup (Equiv.Perm α)) (hG : IsPGroup p G)
    (proj : α → B) (π : G →* Equiv.Perm B)
    (hproj : ∀ (g : G) (x : α), proj (g • x) = π g (proj x))
    (hStrans : MulAction.IsPretransitive π.range B)
    (hfib : ∀ b : B, Fintype.card {x : α // proj x = b} = p)
    (E : Subgroup G) [E.Normal] :
    ∃ T₁ : Finset G, (T₁ : Set G) ⊆ (E ⊓ π.ker : Subgroup G) ∧
      T₁.card ≤ p ^ (k - 2) ∧ Subgroup.normalClosure (T₁ : Set G) = E ⊓ π.ker := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let K : Subgroup G := π.ker
  by_cases hKbot : K = ⊥
  · refine ⟨∅, by simp, Nat.zero_le _, ?_⟩
    have hinf : E ⊓ K = ⊥ := by rw [hKbot]; exact inf_bot_eq E
    rw [hinf]
    simp
  have hKN : K.Normal := inferInstance
  have hK : IsPGroup p K := hG.to_subgroup K
  let conjK (g : G) : K →* K :=
    { toFun := fun m => ⟨g * m.1 * g⁻¹, hKN.conj_mem m.1 m.2 g⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  let res (b : B) : K →* Equiv.Perm {x : α // proj x = b} :=
    { toFun := fun m =>
        { toFun := fun ⟨x, hx⟩ => ⟨m.1 • x, by
            have hm1 : π m.1 = 1 := m.2
            rw [hproj, hm1, Equiv.Perm.one_apply, hx]⟩
          invFun := fun ⟨x, hx⟩ => ⟨(m⁻¹).1 • x, by
            have hm1 : π (m⁻¹).1 = 1 := (m⁻¹).2
            rw [hproj, hm1, Equiv.Perm.one_apply, hx]⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul m.1 x)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (smul_inv_smul m.1 x) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun x y => by
        ext ⟨z, _⟩
        change ((x * y).1 • z) = (x.1 • (y.1 • z))
        rw [Subgroup.coe_mul, mul_smul] }
  have hres_inj : ∃ b₀ : B, (res b₀).range ≠ ⊥ := by
    obtain ⟨m₀, hm₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hKbot
    have hm₀perm : m₀.1 ≠ 1 := fun h => hm₀1 (Subtype.ext h)
    have hex : ∃ x : α, m₀.1 • x ≠ x := by
      by_contra hfix
      push Not at hfix
      apply hm₀perm
      ext x
      exact hfix x
    obtain ⟨x₀, hx₀⟩ := hex
    refine ⟨proj x₀, ?_⟩
    intro hbot
    have hmem : res (proj x₀) m₀ ∈ (⊥ : Subgroup (Equiv.Perm {x : α // proj x = proj x₀})) := by
      rw [← hbot]
      exact ⟨m₀, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    have hxEq := congrArg (fun σ : Equiv.Perm {x : α // proj x = proj x₀} => (σ ⟨x₀, rfl⟩).1) hmem
    exact hx₀ hxEq
  obtain ⟨b₀, hb₀⟩ := hres_inj
  have hres_card : ∀ b : B, Nat.card (res b).range = p := by
    have hcard0 : Nat.card (res b₀).range = p := by
      have hp0 : IsPGroup p (res b₀).range :=
        IsPGroup.of_surjective hK (res b₀).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
      have hdvd := isPGroup_card_dvd_p_of_card_eq_p (hfib b₀) hp0
      have hgt1 : 1 < Nat.card (res b₀).range := by
        rw [Finite.one_lt_card_iff_nontrivial]
        obtain ⟨u, hu1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hb₀
        exact ⟨⟨u, 1, hu1⟩⟩
      exact (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
    intro b
    obtain ⟨⟨_, g, rfl⟩, hg⟩ := MulAction.exists_smul_eq π.range b₀ b
    change π g b₀ = b at hg
    let eFib : {x : α // proj x = b₀} ≃ {x : α // proj x = b} :=
      { toFun := fun ⟨x, hx⟩ => ⟨g • x, by rw [hproj, hx, hg]⟩
        invFun := fun ⟨y, hy⟩ => ⟨g⁻¹ • y, by
          rw [hproj, hy, map_inv, ← hg]
          exact Equiv.symm_apply_apply (π g) b₀⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul g x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (smul_inv_smul g y) }
    let ePerm : Equiv.Perm {x : α // proj x = b₀} ≃* Equiv.Perm {x : α // proj x = b} :=
      { toEquiv := Equiv.permCongr eFib
        map_mul' := fun a b => by ext x; simp [Equiv.permCongr_apply] }
    have hePerm : ∀ (f : Equiv.Perm {x : α // proj x = b₀}) (x : {x : α // proj x = b}),
        (ePerm.toMonoidHom f x).1 = (eFib (f (eFib.symm x))).1 :=
      fun f x => congrArg Subtype.val (Equiv.permCongr_apply eFib f x)
    have hmapRange : ((res b₀).range).map ePerm.toMonoidHom = (res b).range := by
      ext σ
      constructor
      · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
        refine ⟨conjK g m, ?_⟩
        ext ⟨y, hy⟩
        rw [hePerm]
        dsimp [res, conjK, eFib]
        simp only [mul_smul, mul_assoc]
      · rintro ⟨m, rfl⟩
        refine ⟨res b₀ (conjK g⁻¹ m), ⟨conjK g⁻¹ m, rfl⟩, ?_⟩
        ext ⟨y, hy⟩
        rw [hePerm]
        dsimp [res, conjK, eFib]
        calc g • ((g⁻¹ * m.1 * g) • (g⁻¹ • y))
            = g • (g⁻¹ • (m.1 • (g • (g⁻¹ • y)))) := by simp only [mul_smul, mul_assoc]
          _ = m.1 • y := by simp only [smul_inv_smul]
    rw [← hmapRange, Nat.card_congr ((Subgroup.equivMapOfInjective _ _ ePerm.injective).toEquiv.symm)]
    exact hcard0
  -- Choose central element zbar of order p in S = π.range
  let S : Subgroup (Equiv.Perm B) := π.range
  have hS : IsPGroup p S :=
    IsPGroup.of_surjective hG π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  have hBNontriv : Nontrivial B :=
    Fintype.one_lt_card_iff_nontrivial.mp (hcardB ▸ one_lt_pow₀ hp.out.one_lt (by omega))
  have hSNontriv : Nontrivial S := by
    obtain ⟨b₁⟩ := Fintype.card_pos_iff.mp (hcardB ▸ pow_pos hp.out.pos (k - 1))
    obtain ⟨b₂, hb₂⟩ := exists_ne b₁
    obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S b₁ b₂
    refine ⟨⟨s, 1, fun h1 => ?_⟩⟩
    rw [h1, one_smul] at hs
    exact hb₂ hs.symm
  have hZNontriv : Nontrivial (Subgroup.center S) := IsPGroup.center_nontrivial hS
  have hZ : IsPGroup p (Subgroup.center S) := hS.to_subgroup (Subgroup.center S)
  have hpdvdZ : p ∣ Nat.card (Subgroup.center S) := by
    rcases hZ.card_eq_or_dvd with h1 | hd
    · exact absurd (Nat.card_eq_one_iff_unique.mp h1).1 (not_subsingleton_iff_nontrivial.mpr hZNontriv)
    · exact hd
  obtain ⟨zC, hzCOrd⟩ := exists_prime_orderOf_dvd_card' p hpdvdZ
  let zbar : S := zC.1
  have hzbar_ord : orderOf zbar = p := by
    change orderOf (zC : S) = p
    rw [Subgroup.orderOf_coe zC, hzCOrd]
  have hzbar1_ord : orderOf zbar.1 = p := by
    rw [← Subgroup.orderOf_coe zbar] at hzbar_ord
    exact hzbar_ord
  have hzbar_p : zbar.1 ^ p = 1 := hzbar1_ord ▸ pow_orderOf_eq_one zbar.1
  have hzbar_center : ∀ s : S, s * zbar = zbar * s := fun s =>
    (Subgroup.mem_center_iff.mp zC.2 s)
  have hzbar_nfp : ∀ b : B, zbar.1 b ≠ b := by
    intro b hb
    have hfixAll : ∀ b' : B, zbar.1 b' = b' := by
      intro b'
      obtain ⟨s, hs⟩ := MulAction.exists_smul_eq S b b'
      have hcomm := congrArg Subtype.val (hzbar_center s)
      have happ := congrArg (fun σ : Equiv.Perm B => σ b) hcomm
      change s.1 (zbar.1 b) = zbar.1 (s.1 b) at happ
      change s.1 b = b' at hs
      rw [hb, hs] at happ
      exact happ.symm
    have h1 : zbar.1 = 1 := Equiv.Perm.ext hfixAll
    rw [h1, orderOf_one] at hzbar1_ord
    exact hp.out.ne_one hzbar1_ord.symm
  obtain ⟨z, hzπ⟩ := zbar.2
  have hzpK : z ^ p ∈ K := by
    change π (z ^ p) = 1
    rw [map_pow, hzπ, hzbar_p]
  let zpK : K := ⟨z ^ p, hzpK⟩
  -- Orbits of Cz = zpowers zbar.1 on B
  let Cz : Subgroup (Equiv.Perm B) := Subgroup.zpowers zbar.1
  let Ω := MulAction.orbitRel.Quotient Cz B
  have hCz_card : Nat.card Cz = p := by rw [Nat.card_zpowers, hzbar1_ord]
  have hOrb_card : ∀ b : B, Nat.card (MulAction.orbit Cz b) = p := by
    intro b
    have hmul : Nat.card (MulAction.orbit Cz b) * Nat.card (MulAction.stabilizer Cz b) = Nat.card Cz := by
      rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer Cz b),
        ← Subgroup.index_eq_card, Subgroup.index_mul_card]
    rw [hCz_card] at hmul
    have hdvd : Nat.card (MulAction.orbit Cz b) ∣ p := ⟨_, hmul.symm⟩
    have hgt1 : 1 < Nat.card (MulAction.orbit Cz b) := by
      rw [Finite.one_lt_card_iff_nontrivial]
      refine ⟨⟨⟨b, MulAction.mem_orbit_self b⟩, ⟨zbar.1 b, ⟨⟨zbar.1, Subgroup.mem_zpowers zbar.1⟩, rfl⟩⟩, ?_⟩⟩
      intro h
      exact hzbar_nfp b (congrArg Subtype.val h).symm
    exact (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
  have hΩ_card : Fintype.card Ω = p ^ (k - 2) := by
    have hpartΩ : (Σ O : Ω, {b : B // (Quotient.mk'' b : Ω) = O}) ≃ B :=
      { toFun := fun ⟨_, b⟩ => b.1
        invFun := fun b => ⟨Quotient.mk'' b, ⟨b, rfl⟩⟩
        left_inv := fun ⟨O, ⟨b, hb⟩⟩ => by subst hb; rfl
        right_inv := fun _ => rfl }
    have hfibΩ : ∀ O : Ω, Fintype.card {b : B // (Quotient.mk'' b : Ω) = O} = p := by
      intro O
      let bO := Quotient.out O
      have hOeq : (Quotient.mk'' bO : Ω) = O := Quotient.out_eq O
      let eOrb : {b : B // (Quotient.mk'' b : Ω) = O} ≃ MulAction.orbit Cz bO :=
        { toFun := fun ⟨b, hb⟩ => ⟨b, by
            rw [← hOeq] at hb
            exact Quotient.exact' hb⟩
          invFun := fun ⟨b, hb⟩ => ⟨b, by
            rw [← hOeq]
            exact Quotient.sound' hb⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eOrb, hOrb_card bO]
    have hsumΩ : Fintype.card Ω * p = p ^ (k - 1) := by
      calc Fintype.card Ω * p
          = ∑ _ : Ω, p := by simp [Finset.sum_const]
        _ = ∑ O : Ω, Fintype.card {b : B // (Quotient.mk'' b : Ω) = O} :=
            Finset.sum_congr rfl (fun O _ => (hfibΩ O).symm)
        _ = Fintype.card (Σ O : Ω, {b : B // (Quotient.mk'' b : Ω) = O}) :=
            (Fintype.card_sigma).symm
        _ = Fintype.card B := Fintype.card_congr hpartΩ
        _ = p ^ (k - 1) := hcardB
    have hpow : p ^ (k - 1) = p ^ (k - 2) * p := by
      conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    rw [hpow] at hsumΩ
    exact Nat.mul_right_cancel hp.out.pos hsumΩ
  -- Isomorphism of (res (Quotient.out O)).range with Multiplicative (ZMod p)
  have hiso : ∀ O : Ω, Nonempty ((res (Quotient.out O)).range ≃* Multiplicative (ZMod p)) := by
    intro O
    let R := (res (Quotient.out O)).range
    have hcardR : Nat.card R = p := hres_card (Quotient.out O)
    have hcycR : IsCyclic R := isCyclic_of_prime_card hcardR
    obtain ⟨cO, hcO⟩ := hcycR.exists_ofOrder_eq_natCard
    rw [hcardR] at hcO
    have hcOp : cO ^ p = 1 := hcO ▸ pow_orderOf_eq_one cO
    let powHom : Multiplicative (ZMod p) →* R :=
      { toFun := fun x => cO ^ (Multiplicative.toAdd x).val
        map_one' := by simp
        map_mul' := fun x y => by
          change cO ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
            cO ^ (Multiplicative.toAdd x).val * cO ^ (Multiplicative.toAdd y).val
          rw [ZMod.val_add, ← pow_add]
          have hdiv := Nat.div_add_mod ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) p
          conv_rhs => rw [← hdiv, pow_add, pow_mul, hcOp, one_pow, one_mul] }
    have hinj : Function.Injective powHom := by
      intro x y hxy
      change cO ^ (Multiplicative.toAdd x).val = cO ^ (Multiplicative.toAdd y).val at hxy
      have hm : (Multiplicative.toAdd x).val = (Multiplicative.toAdd y).val := by
        have hlt_contra : ∀ (a b : Multiplicative (ZMod p)),
            cO ^ (Multiplicative.toAdd a).val = cO ^ (Multiplicative.toAdd b).val →
            (Multiplicative.toAdd a).val < (Multiplicative.toAdd b).val → False := by
          intro a b hab hlt
          have hpow1 : cO ^ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) = 1 := by
            apply mul_left_cancel (a := cO ^ (Multiplicative.toAdd a).val)
            rw [← pow_add, Nat.add_sub_cancel' hlt.le, hab, mul_one]
          have hdvd0 : orderOf cO ∣ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) :=
            orderOf_dvd_iff_pow_eq_one.mpr hpow1
          have hdvd : p ∣ ((Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val) := by
            conv_lhs => rw [← hcO]
            exact hdvd0
          have hpos : 0 < (Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val :=
            Nat.sub_pos_of_lt hlt
          have hltp : (Multiplicative.toAdd b).val - (Multiplicative.toAdd a).val < p :=
            lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt _)
          exact Nat.not_dvd_of_pos_of_lt hpos hltp hdvd
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact hlt_contra x y hxy hlt
        · exact hlt_contra y x hxy.symm hlt
      have hadd : Multiplicative.toAdd x = Multiplicative.toAdd y := by
        rw [← ZMod.natCast_zmod_val (Multiplicative.toAdd x),
          ← ZMod.natCast_zmod_val (Multiplicative.toAdd y), hm]
      exact hadd
    have hbij : Function.Bijective powHom := by
      refine (Fintype.bijective_iff_injective_and_card powHom).mpr ⟨hinj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardR]
      simp [ZMod.card]
    exact ⟨(MulEquiv.ofBijective powHom hbij).symm⟩
  let iso (O : Ω) : (res (Quotient.out O)).range ≃* Multiplicative (ZMod p) := (hiso O).some
  -- Unique orbit exponent jb : B -> ZMod p
  have hjb_ex : ∀ b : B, ∃ j : ZMod p, (zbar.1 ^ j.val) (Quotient.out (Quotient.mk'' b : Ω)) = b := by
    intro b
    let O : Ω := Quotient.mk'' b
    have hrel : (MulAction.orbitRel Cz B).r b (Quotient.out O) :=
      Quotient.exact' (Quotient.out_eq O).symm
    obtain ⟨g, hg⟩ := hrel
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hgn : g.1 = zbar.1 ^ n := hn.symm
    have hg' : g.1 (Quotient.out O) = b := hg
    rw [hgn] at hg'
    let j : ZMod p := (n : ZMod p)
    refine ⟨j, ?_⟩
    have hjz : zbar.1 ^ (j.val : ℤ) = zbar.1 ^ n := by
      have hm : ((j.val : ℤ) : ZMod p) = (n : ZMod p) := by simp [j]
      have hsub : ((n - (j.val : ℤ) : ℤ) : ZMod p) = 0 := by
        rw [Int.cast_sub, hm, sub_self]
      have hmod : (n - (j.val : ℤ)) % (p : ℤ) = 0 :=
        Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (n - (j.val : ℤ)) p).mp hsub)
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
      have hnq : n = (j.val : ℤ) + (p : ℤ) * q := by linarith
      rw [hnq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hzbar_p, one_zpow, mul_one]
    rw [← zpow_natCast, hjz, hg']
  let jb : B → ZMod p := fun b => (hjb_ex b).choose
  have hjb : ∀ b : B, (zbar.1 ^ (jb b).val) (Quotient.out (Quotient.mk'' b : Ω)) = b :=
    fun b => (hjb_ex b).choose_spec
  -- Define φFun : K -> (B -> ZMod p)
  let φFun : K → (B → ZMod p) := fun m b =>
    Multiplicative.toAdd (iso (Quotient.mk'' b)
      ((res (Quotient.out (Quotient.mk'' b : Ω))).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) m)))
  have hφ_one : φFun 1 = 0 := by
    ext b
    simp [φFun]
  have hφ_mul : ∀ m₁ m₂ : K, φFun (m₁ * m₂) = φFun m₁ + φFun m₂ := by
    intro m₁ m₂
    ext b
    simp [φFun]
  have hφ_pow : ∀ (a : ℕ) (m : K), φFun (m ^ a) = (a : ZMod p) • φFun m := by
    intro a m
    induction a with
    | zero => simp [hφ_one]
    | succ a ih =>
      rw [pow_succ, hφ_mul, ih, Nat.cast_succ, add_smul, one_smul, add_comm]
  have hφ_inj : Function.Injective φFun := by
    intro m₁ m₂ hm
    have hm' : φFun (m₁ * m₂⁻¹) = 0 := by
      have h12 : φFun (m₁ * m₂⁻¹) + φFun m₂ = φFun m₁ := by
        rw [← hφ_mul, inv_mul_cancel_right]
      rw [hm] at h12
      exact add_right_cancel (b := φFun m₂) (by simpa using h12)
    have hm_eq1 : m₁ * m₂⁻¹ = 1 := by
      ext x
      let b := proj x
      let O : Ω := Quotient.mk'' b
      let bO := Quotient.out O
      have hres0 := congrFun hm' b
      change Multiplicative.toAdd (iso O
        ((res bO).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) (m₁ * m₂⁻¹)))) = 0 at hres0
      have hres1 : (res bO).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) (m₁ * m₂⁻¹)) = 1 := by
        apply (iso O).injective
        exact Multiplicative.toAdd.injective (by simpa using hres0)
      have hx_fib : proj ((z⁻¹ ^ (jb b).val) • x) = bO := by
        rw [hproj, map_pow, map_inv, hzπ]
        change (zbar.1⁻¹ ^ (jb b).val) b = bO
        have hjb_eq : (zbar.1 ^ (jb b).val) bO = b := hjb b
        calc (zbar.1⁻¹ ^ (jb b).val) b
            = (zbar.1⁻¹ ^ (jb b).val) ((zbar.1 ^ (jb b).val) bO) := congrArg _ hjb_eq.symm
          _ = ((zbar.1 ^ (jb b).val)⁻¹ * (zbar.1 ^ (jb b).val)) bO := by
              rw [← inv_pow, Equiv.Perm.mul_apply]
          _ = bO := by rw [inv_mul_cancel, Equiv.Perm.one_apply]
      have hfix := congrArg (fun σ : (res bO).range =>
        (σ.1 ⟨(z⁻¹ ^ (jb b).val) • x, hx_fib⟩).1) hres1
      change ((conjK (z⁻¹ ^ (jb b).val) (m₁ * m₂⁻¹)).1 • ((z⁻¹ ^ (jb b).val) • x)) =
        (z⁻¹ ^ (jb b).val) • x at hfix
      change ((z⁻¹ ^ (jb b).val * (m₁ * m₂⁻¹).1 * (z⁻¹ ^ (jb b).val)⁻¹) •
        ((z⁻¹ ^ (jb b).val) • x)) = (z⁻¹ ^ (jb b).val) • x at hfix
      rw [← mul_smul, inv_mul_cancel_right, mul_smul] at hfix
      change (z⁻¹ ^ (jb b).val) • ((m₁ * m₂⁻¹).1 • x) = (z⁻¹ ^ (jb b).val) • x at hfix
      exact (z⁻¹ ^ (jb b).val).1.injective hfix
    exact mul_inv_eq_one.mp hm_eq1
  -- Shift identity: φFun (conjK z m) b = φFun m (zbar.1⁻¹ b)
  have hφ_shift : ∀ (m : K) (b : B), φFun (conjK z m) b = φFun m (zbar.1⁻¹ b) := by
    intro m b
    let b' := zbar.1⁻¹ b
    let O : Ω := Quotient.mk'' b
    let O' : Ω := Quotient.mk'' b'
    have hOO' : O = O' := by
      apply Quotient.sound'
      refine ⟨⟨zbar.1, Subgroup.mem_zpowers zbar.1⟩, ?_⟩
      change zbar.1 (zbar.1⁻¹ b) = b
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    have hbO : Quotient.out O' = Quotient.out O := by rw [← hOO']
    by_cases hj0 : (jb b).val = 0
    · have hj'_eq : jb b' = ((p - 1 : ℕ) : ZMod p) := by
        have h1 : (zbar.1 ^ (jb b').val) (Quotient.out O) = b' := by
          rw [← hbO]; exact hjb b'
        have hval1 : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]
        have h2 : (zbar.1 ^ (((p - 1 : ℕ) : ZMod p)).val) (Quotient.out O) = b' := by
          rw [hval1]
          have hb_eq : Quotient.out O = b := by
            have := hjb b
            rw [hj0, pow_zero, Equiv.Perm.one_apply] at this
            exact this
          rw [hb_eq]
          apply zbar.1.injective
          rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hp.out.pos, hzbar_p,
            Equiv.Perm.one_apply]
          change b = zbar.1 (zbar.1⁻¹ b)
          exact ((Equiv.Perm.mul_apply zbar.1 zbar.1⁻¹ b).symm.trans (by
            rw [mul_inv_cancel, Equiv.Perm.one_apply])).symm
        exact perm_prime_pow_inj_of_not_fix zbar.1 hzbar_p (Quotient.out O)
          (hzbar_nfp _) (h1.trans h2.symm)
      have hj'val : (jb b').val = p - 1 := by
        rw [hj'_eq, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hp.out.pos Nat.one_pos)]
      have hconj_eq : conjK (z⁻¹ ^ (jb b').val) m = zpK⁻¹ * conjK z m * zpK := by
        apply Subtype.ext
        simp only [conjK, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv,
          Subgroup.coe_mk, zpK, hj'val]
        have hz_l : z⁻¹ ^ (p - 1) = (z ^ p)⁻¹ * z := by
          apply mul_right_cancel (b := z⁻¹)
          rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, inv_pow, mul_assoc, mul_inv_cancel, mul_one]
        rw [hz_l]
        group
      have hrange_eq : (res (Quotient.out O)).rangeRestrict (conjK (z⁻¹ ^ (jb b').val) m) =
          ((res (Quotient.out O)).rangeRestrict zpK)⁻¹ *
            ((res (Quotient.out O)).rangeRestrict (conjK z m)) *
            ((res (Quotient.out O)).rangeRestrict zpK) := by
        rw [hconj_eq, map_mul, map_mul, map_inv]
      have hu : ∀ (u : (res (Quotient.out O)).range),
          iso O (u⁻¹ * (res (Quotient.out O)).rangeRestrict (conjK z m) * u) =
            iso O ((res (Quotient.out O)).rangeRestrict (conjK z m)) := by
        intro u
        rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
      have hiso0 : iso O ((res (Quotient.out O)).rangeRestrict (conjK (z⁻¹ ^ (jb b).val) (conjK z m))) =
          iso O ((res (Quotient.out O)).rangeRestrict (conjK z m)) := by
        have hzero : z⁻¹ ^ (jb b).val = 1 := by rw [hj0, pow_zero]
        have hc1 : conjK (1 : G) (conjK z m) = conjK z m := by ext; simp [conjK]
        rw [hzero, hc1]
      change Multiplicative.toAdd (iso O ((res (Quotient.out O)).rangeRestrict
        (conjK (z⁻¹ ^ (jb b).val) (conjK z m)))) =
          Multiplicative.toAdd (iso O' ((res (Quotient.out O')).rangeRestrict
            (conjK (z⁻¹ ^ (jb b').val) m)))
      have hsubst : ∀ {O₁ O₂ : Ω} (hO : O₁ = O₂) (k₀ : K),
          iso O₁ ((res (Quotient.out O₁)).rangeRestrict k₀) =
            iso O₂ ((res (Quotient.out O₂)).rangeRestrict k₀) := by
        rintro O₁ O₂ rfl k₀
        rfl
      rw [hiso0, hsubst hOO'.symm (conjK (z⁻¹ ^ (jb b').val) m), hrange_eq, hu]
    · have hjpos : 0 < (jb b).val := Nat.pos_of_ne_zero hj0
      let j' : ZMod p := jb b - 1
      have hj'val : j'.val + 1 = (jb b).val := by
        have hlt : (jb b).val < p := ZMod.val_lt _
        have hj'lt : (jb b).val - 1 < p := by omega
        have hj'_nat : j' = (((jb b).val - 1 : ℕ) : ZMod p) := by
          simp [j', Nat.cast_sub hjpos]
        rw [hj'_nat, ZMod.val_natCast, Nat.mod_eq_of_lt hj'lt]
        omega
      have hj'_eq : jb b' = j' := by
        have h1 : (zbar.1 ^ (jb b').val) (Quotient.out O) = b' := by
          rw [← hbO]; exact hjb b'
        have h2 : (zbar.1 ^ j'.val) (Quotient.out O) = b' := by
          apply zbar.1.injective
          rw [← Equiv.Perm.mul_apply, ← pow_succ', hj'val, hjb b]
          change b = zbar.1 (zbar.1⁻¹ b)
          exact ((Equiv.Perm.mul_apply zbar.1 zbar.1⁻¹ b).symm.trans (by
            rw [mul_inv_cancel, Equiv.Perm.one_apply])).symm
        exact perm_prime_pow_inj_of_not_fix zbar.1 hzbar_p (Quotient.out O)
          (hzbar_nfp _) (h1.trans h2.symm)
      have hconj_eq : conjK (z⁻¹ ^ (jb b).val) (conjK z m) = conjK (z⁻¹ ^ (jb b').val) m := by
        rw [hj'_eq, ← hj'val, pow_succ]
        ext
        simp [conjK, mul_assoc]
      change Multiplicative.toAdd (iso O ((res (Quotient.out O)).rangeRestrict
        (conjK (z⁻¹ ^ (jb b).val) (conjK z m)))) =
          Multiplicative.toAdd (iso O' ((res (Quotient.out O')).rangeRestrict
            (conjK (z⁻¹ ^ (jb b').val) m)))
      rw [hconj_eq]
      have hsubst : ∀ {O₁ O₂ : Ω} (hO : O₁ = O₂) (k₀ : K),
          iso O₁ ((res (Quotient.out O₁)).rangeRestrict k₀) =
            iso O₂ ((res (Quotient.out O₂)).rangeRestrict k₀) := by
        rintro O₁ O₂ rfl k₀
        rfl
      rw [hsubst hOO' _]
  -- Submodule W = image of E ⊓ K under φFun
  let W : Submodule (ZMod p) (B → ZMod p) :=
    { carrier := {w : B → ZMod p | ∃ m : K, m.1 ∈ E ∧ φFun m = w}
      zero_mem' := ⟨1, E.one_mem, hφ_one⟩
      add_mem' := by
        rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
        exact ⟨m₁ * m₂, E.mul_mem hm₁ hm₂, hφ_mul m₁ m₂⟩
      smul_mem' := by
        rintro a _ ⟨m, hm, rfl⟩
        refine ⟨m ^ a.val, E.pow_mem hm a.val, ?_⟩
        rw [hφ_pow, ZMod.natCast_zmod_val] }
  have hWinv : ∀ w ∈ W, (fun b => w (zbar.1⁻¹ b)) ∈ W := by
    rintro w ⟨m, hmE, rfl⟩
    refine ⟨conjK z m, Subgroup.Normal.conj_mem inferInstance m.1 hmE z, ?_⟩
    ext b
    exact hφ_shift m b
  obtain ⟨TW, hTWcard, hTWspan⟩ := module_shift_gen zbar.1 hzbar_p hzbar_nfp W hWinv
  have hTWcard' : TW.card ≤ p ^ (k - 2) := by
    calc TW.card ≤ Nat.card Ω := hTWcard
      _ = Fintype.card Ω := Nat.card_eq_fintype_card
      _ = p ^ (k - 2) := hΩ_card
  let liftEK : W → G := fun w => w.2.choose.1
  have hliftEK_K : ∀ w : W, liftEK w ∈ K := fun w => w.2.choose.2
  have hliftEK_E : ∀ w : W, liftEK w ∈ E := fun w => w.2.choose_spec.1
  have hliftEK_φ : ∀ w : W, φFun ⟨liftEK w, hliftEK_K w⟩ = w.1 := fun w => w.2.choose_spec.2
  let T₁ : Finset G := TW.image liftEK
  have hT₁sub : (T₁ : Set G) ⊆ (E ⊓ K : Subgroup G) := by
    intro g hg
    simp only [T₁, Finset.mem_coe, Finset.mem_image] at hg
    obtain ⟨w, _, rfl⟩ := hg
    exact ⟨hliftEK_E w, hliftEK_K w⟩
  have hT₁card : T₁.card ≤ p ^ (k - 2) := Finset.card_image_le.trans hTWcard'
  refine ⟨T₁, hT₁sub, hT₁card, ?_⟩
  let L : Subgroup G := Subgroup.normalClosure (T₁ : Set G)
  have : L.Normal := inferInstance
  refine le_antisymm (Subgroup.normalClosure_le_normal hT₁sub) ?_
  intro e ⟨heE, heK⟩
  let me : K := ⟨e, heK⟩
  let we : W := ⟨φFun me, me, heE, rfl⟩
  have hwe_mem : we ∈ (⊤ : Submodule (ZMod p) W) := trivial
  rw [← hTWspan] at hwe_mem
  have hgen : ∀ (u : W), u ∈ Submodule.span (ZMod p)
      {u : W | ∃ w ∈ TW, ∃ r < p, u.1 = (fun b => w.1 ((zbar.1⁻¹ ^ r) b))} →
      ∀ m : K, φFun m = u.1 → m.1 ∈ L := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u₁ hu₁ =>
      rcases hu₁ with ⟨w, hw, r, _, hu_eq⟩
      intro m hmφ
      let mw : K := ⟨liftEK w, hliftEK_K w⟩
      have hshiftPow : ∀ (s : ℕ) (m₀ : K) (b : B),
          φFun ((conjK z)^[s] m₀) b = φFun m₀ ((zbar.1⁻¹ ^ s) b) := by
        intro s
        induction s with
        | zero => intro m₀ b; simp
        | succ s ih =>
          intro m₀ b
          rw [Function.iterate_succ_apply', hφ_shift, ih m₀ (zbar.1⁻¹ b),
            pow_succ, Equiv.Perm.mul_apply]
      have heq_m : m = (conjK z)^[r] mw := by
        apply hφ_inj
        ext b
        rw [hmφ, hu_eq, hshiftPow r mw b, hliftEK_φ w]
      have hconj_L : ∀ (s : ℕ) (m₀ : K), m₀.1 ∈ L → ((conjK z)^[s] m₀).1 ∈ L := by
        intro s m₀ hm₀
        induction s with
        | zero => simpa using hm₀
        | succ s ih =>
          rw [Function.iterate_succ_apply']
          exact Subgroup.Normal.conj_mem inferInstance _ ih z
      have hmwL : mw.1 ∈ L :=
        Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_image_of_mem liftEK hw))
      rw [heq_m]
      exact hconj_L r mw hmwL
    | zero =>
      intro m hmφ
      have hm1 : m = 1 := hφ_inj (hmφ.trans hφ_one.symm)
      rw [hm1]
      exact L.one_mem
    | add u₁ u₂ _ _ ih₁ ih₂ =>
      intro m hmφ
      obtain ⟨m₁, _, hm₁⟩ := u₁.2
      obtain ⟨m₂, _, hm₂⟩ := u₂.2
      have hm_eq : m = m₁ * m₂ := hφ_inj (by
        rw [hφ_mul, hm₁, hm₂]
        exact hmφ)
      rw [hm_eq, Subgroup.coe_mul]
      exact L.mul_mem (ih₁ m₁ hm₁) (ih₂ m₂ hm₂)
    | smul a u₁ _ ih₁ =>
      intro m hmφ
      obtain ⟨m₁, _, hm₁⟩ := u₁.2
      have hm_eq : m = m₁ ^ a.val := hφ_inj (by
        rw [hφ_pow, ZMod.natCast_zmod_val, hm₁]
        exact hmφ)
      rw [hm_eq, Subgroup.coe_pow]
      exact L.pow_mem (ih₁ m₁ hm₁) a.val
  exact hgen we hwe_mem me rfl

private theorem transitive_pgroup_normal_gen {p : ℕ} [hp : Fact p.Prime] :
    ∀ k : ℕ, 2 ≤ k → ∀ {α : Type} [Fintype α] [DecidableEq α],
      Fintype.card α = p ^ k →
      ∀ (G : Subgroup (Equiv.Perm α)), IsPGroup p G → MulAction.IsPretransitive G α →
      ∀ (E : Subgroup G) [E.Normal],
        ∃ T : Finset G, (T : Set G) ⊆ (E : Set G) ∧
          T.card ≤ 2 * p ^ (k - 2) ∧ Subgroup.normalClosure (T : Set G) = E := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro α _ _ hcardα G hG htrans E hEN
    classical
    let _ : Fintype G := Fintype.ofFinite G
    obtain ⟨M, hMidx, proj, hproj_smul, hfib⟩ := block_system_exists hk hcardα G hG htrans
    let B := G ⧸ M
    let _ : Fintype B := Fintype.ofFinite B
    let π : G →* Equiv.Perm B := MulAction.toPermHom G B
    have hproj : ∀ (g : G) (x : α), proj (g • x) = π g (proj x) := hproj_smul
    have hcardB : Fintype.card B = p ^ (k - 1) := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hMidx]
    let S : Subgroup (Equiv.Perm B) := π.range
    have hS : IsPGroup p S :=
      IsPGroup.of_surjective hG π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
    have hStrans : MulAction.IsPretransitive S B := by
      constructor
      intro b₁ b₂
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective b₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective b₂
      refine ⟨⟨π (g₂ * g₁⁻¹), ⟨g₂ * g₁⁻¹, rfl⟩⟩, ?_⟩
      change (g₂ * g₁⁻¹) • (g₁ : G ⧸ M) = (g₂ : G ⧸ M)
      change (((g₂ * g₁⁻¹) * g₁ : G) : G ⧸ M) = (g₂ : G ⧸ M)
      simp [mul_assoc]
    obtain ⟨T₁, hT₁sub, hT₁card, hT₁gen⟩ :=
      kernel_normal_gen hk hcardB G hG proj π hproj hStrans
        (fun b => (Nat.card_eq_fintype_card (α := {x : α // proj x = b})).symm.trans (hfib b)) E
    let πS : G →* S := π.rangeRestrict
    have hπS_surj : Function.Surjective πS := MonoidHom.rangeRestrict_surjective π
    have hπS_ker : πS.ker = π.ker := MonoidHom.ker_rangeRestrict π
    let E_S : Subgroup S := E.map πS
    have : E_S.Normal := Subgroup.Normal.map hEN πS hπS_surj
    have hT₂ : ∃ T₂ : Finset S, (T₂ : Set S) ⊆ (E_S : Set S) ∧
        Subgroup.normalClosure (T₂ : Set S) = E_S ∧
        T₁.card + T₂.card ≤ 2 * p ^ (k - 2) := by
      by_cases hk2 : k = 2
      · have hcardBp : Fintype.card B = p := by rw [hcardB, hk2]; simp
        obtain ⟨hcardS, hcycS, c, hzpS, _, _⟩ := perm_p_transitive_cyclic hcardBp hS hStrans
        by_cases hEbot : E_S = ⊥
        · refine ⟨∅, by simp, ?_, ?_⟩
          · rw [hEbot]; simp
          · rw [hEbot] at *; simp [hk2] at *; exact le_trans hT₁card (by omega)
        · have hEtop : E_S = ⊤ := by
            have hdvd : Nat.card E_S ∣ Nat.card S := Subgroup.card_subgroup_dvd_card E_S
            rw [hcardS] at hdvd
            have hgt1 : 1 < Nat.card E_S := by
              rw [Finite.one_lt_card_iff_nontrivial]
              obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hEbot
              exact ⟨⟨x, 1, hx1⟩⟩
            have hcardE : Nat.card E_S = p := (Nat.dvd_prime hp.out).mp hdvd |>.resolve_left hgt1.ne'
            exact Subgroup.eq_top_of_card_eq E_S (hcardE.trans hcardS.symm)
          refine ⟨{c}, by rw [hEtop]; simp, ?_, ?_⟩
          · rw [hEtop]
            have hle1 : (⊤ : Subgroup S) ≤ Subgroup.normalClosure (Subgroup.zpowers c : Set S) := by
              conv_lhs => rw [← hzpS]
              exact Subgroup.le_normalClosure
            exact top_le_iff.mp (hle1.trans (by
              apply Subgroup.normalClosure_le_normal
              exact Subgroup.zpowers_le.mpr
                (Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_singleton_self c)))))
          · simp only [Finset.card_singleton]
            rw [hk2, Nat.sub_self, pow_zero] at hT₁card ⊢
            omega
      · have hk3 : 3 ≤ k := by omega
        have hk1 : 2 ≤ k - 1 := by omega
        obtain ⟨T₂, hT₂sub, hT₂card, hT₂gen⟩ :=
          ih (k - 1) (by omega) hk1 hcardB S hS hStrans E_S
        refine ⟨T₂, hT₂sub, hT₂gen, ?_⟩
        have hpow_le : 2 * p ^ (k - 1 - 2) ≤ p ^ (k - 2) := by
          have hexp : k - 2 = (k - 1 - 2) + 1 := by omega
          conv_rhs => rw [hexp, pow_succ']
          exact Nat.mul_le_mul_right _ hp.out.two_le
        omega
    obtain ⟨T₂, hT₂sub, hT₂gen, hsum⟩ := hT₂
    obtain ⟨T, hTsub, hTcard, hTgen⟩ :=
      exists_normalClosure_of_quotient E π.ker πS hπS_surj hπS_ker hT₁sub hT₁gen hT₂sub hT₂gen
    exact ⟨T, hTsub, hTcard.trans hsum, hTgen⟩

/- ### Part D: Generator bound for intransitive p-groups with all orbits >= p^2 -/

private theorem pgroup_gen_of_large_orbits {p : ℕ} [hp : Fact p.Prime]
    {β : Type} [Fintype β] [DecidableEq β]
    (H : Subgroup (Equiv.Perm β)) (hH : IsPGroup p H)
    (hlarge : ∀ x : β, p ^ 2 ≤ Nat.card (MulAction.orbit H x)) :
    ∃ T : Finset H, T.card ≤ 2 * (Fintype.card β / p ^ 2) ∧
      Subgroup.closure (T : Set H) = ⊤ := by
  classical
  let _ : Fintype H := Fintype.ofFinite H
  let Ω := MulAction.orbitRel.Quotient H β
  let t := Fintype.card Ω
  let eΩ : Ω ≃ Fin t := Fintype.equivFin Ω
  let O (i : Fin t) : Finset β :=
    Finset.univ.filter (fun x : β => eΩ (Quotient.mk'' x : Ω) = i)
  have hO_stab : ∀ (i : Fin t) (h : H) (x : β), x ∈ O i → h • x ∈ O i := by
    intro i h x hx
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    change eΩ ⟦h • x⟧ = i
    rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
    exact hx
  have hO_inv_stab : ∀ (i : Fin t) (h : H) (x : β), x ∈ O i → h⁻¹ • x ∈ O i :=
    fun i h x hx => hO_stab i h⁻¹ x hx
  have hO_info : ∀ i : Fin t, ∃ k : ℕ, 2 ≤ k ∧ Fintype.card {x : β // x ∈ O i} = p ^ k ∧
      p ^ 2 ∣ (O i).card := by
    intro i
    let orb := eΩ.symm i
    let x₀ := Quotient.out orb
    have hx₀ : (Quotient.mk'' x₀ : Ω) = orb := Quotient.out_eq orb
    have eFib : {x : β // x ∈ O i} ≃ MulAction.orbit H x₀ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hq : (Quotient.mk'' x : Ω) = orb := eΩ.injective (by simpa [orb] using hx)
          rw [← hx₀] at hq
          exact Quotient.exact' hq⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by
          simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
          have hq : (Quotient.mk'' x : Ω) = Quotient.mk'' x₀ := Quotient.sound' hx
          rw [hq, hx₀, Equiv.apply_symm_apply]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_orb := hH.card_orbit x₀
    obtain ⟨k, hk⟩ := hcard_orb
    have hcard_eq : Fintype.card {x : β // x ∈ O i} = p ^ k := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr eFib, hk]
    have hge : p ^ 2 ≤ p ^ k := hk ▸ hlarge x₀
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : p ^ k < p ^ 2 := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    refine ⟨k, hk2, hcard_eq, ?_⟩
    rw [← Fintype.card_coe (O i), hcard_eq]
    conv_rhs => rw [show k = (k - 2) + 2 by omega, pow_add]
    exact dvd_mul_left _ _
  let N (j : ℕ) : Subgroup H :=
    { carrier := {h : H | ∀ i : Fin t, j ≤ i.val → ∀ x ∈ O i, h.1 x = x}
      one_mem' := fun _ _ _ _ => rfl
      mul_mem' := by
        intro a b ha hb i hi x hx
        rw [Subgroup.coe_mul, Equiv.Perm.mul_apply, hb i hi x hx, ha i hi x hx]
      inv_mem' := by
        intro a ha i hi x hx
        apply a.1.injective
        rw [← Equiv.Perm.mul_apply, Subgroup.coe_inv, mul_inv_cancel, Equiv.Perm.one_apply,
          ha i hi x hx] }
  have hNNorm : ∀ j : ℕ, (N j).Normal := by
    intro j
    constructor
    intro a ha g i hi x hx
    have hxg : g⁻¹ • x ∈ O i := hO_inv_stab i g x hx
    have ha1 := ha i hi (g⁻¹ • x) hxg
    change (g * a * g⁻¹).1 x = x
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change a.1 ((g⁻¹).1 x) = (g⁻¹).1 x at ha1
    rw [ha1]
    change g.1 (g.1⁻¹ x) = x
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  have hN0 : N 0 = ⊥ := by
    rw [eq_bot_iff]
    intro h hh
    rw [Subgroup.mem_bot]
    ext x
    let i := eΩ (Quotient.mk'' x : Ω)
    have hx : x ∈ O i := by simp [O, i]
    exact hh i (Nat.zero_le _) x hx
  have hNt : N t = ⊤ := by
    rw [eq_top_iff]
    intro h _ i hi _ _
    exact absurd hi (not_le_of_gt i.isLt)
  have hind : ∀ j : ℕ, j ≤ t → ∃ T : Finset H, (T : Set H) ⊆ (N j : Set H) ∧
      T.card ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < j), 2 * ((O i).card / p ^ 2) ∧
      Subgroup.normalClosure (T : Set H) = N j := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨∅, by simp, Nat.zero_le _, ?_⟩
      rw [hN0]; simp
    | succ j ih =>
      intro hj1
      obtain ⟨Tj, hTj_sub, hTj_card, hTj_gen⟩ := ih (Nat.le_of_succ_le hj1)
      let i₀ : Fin t := ⟨j, hj1⟩
      let Fib := {x : β // x ∈ O i₀}
      let π : H →* Equiv.Perm Fib :=
        { toFun := fun h =>
            { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, hO_stab i₀ h x hx⟩
              invFun := fun ⟨x, hx⟩ => ⟨h⁻¹.1 x, hO_inv_stab i₀ h x hx⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (by
                change h.1⁻¹ (h.1 x) = x
                rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply])
              right_inv := fun ⟨x, _⟩ => Subtype.ext (by
                change h.1 (h.1⁻¹ x) = x
                rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]) }
          map_one' := by ext ⟨x, _⟩; rfl
          map_mul' := fun a b => by ext ⟨x, _⟩; rfl }
      have hker : N (j + 1) ⊓ π.ker = N j := by
        ext h
        simp only [Subgroup.mem_inf, MonoidHom.mem_ker, N, Subgroup.mem_mk]
        constructor
        · rintro ⟨hj1', hker'⟩ i hi x hx
          rcases eq_or_lt_of_le hi with heq | hlt
          · have hi0 : i = i₀ := Fin.ext heq.symm
            subst hi0
            have := congrArg (fun σ : Equiv.Perm Fib => (σ ⟨x, hx⟩).1) hker'
            exact this
          · exact hj1' i hlt x hx
        · intro hj'
          refine ⟨fun i hi x hx => hj' i (by omega) x hx, ?_⟩
          ext ⟨x, hx⟩
          exact hj' i₀ (le_refl j) x hx
      let S := π.range
      have hS : IsPGroup p S :=
        IsPGroup.of_surjective hH π.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
      have hStrans : MulAction.IsPretransitive S Fib := by
        constructor
        rintro ⟨x, hx⟩ ⟨y, hy⟩
        simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        have hq : (Quotient.mk'' y : Ω) = Quotient.mk'' x := eΩ.injective (hy.trans hx.symm)
        obtain ⟨h, hh⟩ := Quotient.exact' hq
        refine ⟨⟨π h, ⟨h, rfl⟩⟩, Subtype.ext hh⟩
      obtain ⟨k0, hk0_ge, hcardFib, hdvd0⟩ := hO_info i₀
      let πS : H →* S := π.rangeRestrict
      have hπS_surj : Function.Surjective πS := MonoidHom.rangeRestrict_surjective π
      have hπS_ker : πS.ker = π.ker := MonoidHom.ker_rangeRestrict π
      have : (N (j + 1)).Normal := hNNorm (j + 1)
      have : (π.ker).Normal := inferInstance
      let E_S : Subgroup S := (N (j + 1)).map πS
      have : E_S.Normal := Subgroup.Normal.map (hNNorm (j + 1)) πS hπS_surj
      obtain ⟨T₂, hT₂sub, hT₂card, hT₂gen⟩ :=
        transitive_pgroup_normal_gen k0 hk0_ge hcardFib S hS hStrans E_S
      rw [← hker] at hTj_sub hTj_gen
      obtain ⟨T, hTsub, hTcard, hTgen⟩ :=
        exists_normalClosure_of_quotient (N (j + 1)) π.ker πS hπS_surj hπS_ker hTj_sub hTj_gen
          hT₂sub hT₂gen
      refine ⟨T, hTsub, ?_, hTgen⟩
      have hT₂div : T₂.card ≤ 2 * ((O i₀).card / p ^ 2) := by
        have hkpow : 2 * p ^ (k0 - 2) = 2 * ((O i₀).card / p ^ 2) := by
          congr 1
          rw [← Fintype.card_coe (O i₀), hcardFib]
          have : p ^ k0 = p ^ 2 * p ^ (k0 - 2) := by
            conv_lhs => rw [show k0 = 2 + (k0 - 2) by omega, pow_add]
          rw [this, Nat.mul_div_right _ (pow_pos hp.out.pos 2)]
        exact hkpow ▸ hT₂card
      have hfilt : Finset.univ.filter (fun i : Fin t => i.val < j + 1) =
          insert i₀ (Finset.univ.filter (fun i : Fin t => i.val < j)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]
        omega
      have hi₀not : i₀ ∉ Finset.univ.filter (fun i : Fin t => i.val < j) := by
        simp [i₀]
      rw [hfilt, Finset.sum_insert hi₀not]
      omega
  obtain ⟨T, _, hTcard, hTgen⟩ := hind t le_rfl
  rw [hNt] at hTgen
  have hcl : Subgroup.closure (T : Set H) = ⊤ :=
    closure_eq_top_of_normalClosure_eq_top hH hTgen
  refine ⟨T, ?_, hcl⟩
  have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin t => i.val < t), 2 * ((O i).card / p ^ 2) ≤
      2 * (Fintype.card β / p ^ 2) := by
    have hfiltAll : Finset.univ.filter (fun i : Fin t => i.val < t) = Finset.univ := by
      ext i; simp
    rw [hfiltAll, ← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    have hdvdSum : p ^ 2 * ∑ i : Fin t, ((O i).card / p ^ 2) = Fintype.card β := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin t, p ^ 2 * ((O i).card / p ^ 2) = (O i).card := by
        intro i
        obtain ⟨_, _, _, hd⟩ := hO_info i
        exact Nat.mul_div_cancel' hd
      simp_rw [hterm]
      have hpartβ : (Σ i : Fin t, {x : β // x ∈ O i}) ≃ β :=
        { toFun := fun ⟨_, x⟩ => x.1
          invFun := fun x => ⟨eΩ (Quotient.mk'' x : Ω), ⟨x, by simp [O]⟩⟩
          left_inv := fun ⟨i, ⟨x, hx⟩⟩ => by
            simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            subst hx
            rfl
          right_inv := fun _ => rfl }
      calc ∑ i : Fin t, (O i).card
          = ∑ i : Fin t, Fintype.card {x : β // x ∈ O i} := by simp [Fintype.card_coe]
        _ = Fintype.card (Σ i : Fin t, {x : β // x ∈ O i}) := (Fintype.card_sigma).symm
        _ = Fintype.card β := Fintype.card_congr hpartβ
    exact (calc ∑ i : Fin t, ((O i).card / p ^ 2)
        = (p ^ 2 * ∑ i : Fin t, ((O i).card / p ^ 2)) / p ^ 2 :=
          (Nat.mul_div_right _ (pow_pos hp.out.pos 2)).symm
      _ = Fintype.card β / p ^ 2 := by rw [hdvdSum]).le
  exact hTcard.trans hsum_eq

/- ### Part F: Bounding total p-subgroups of S_m via block decomposition and parameterization -/

private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β :=
  { toEquiv := Equiv.permCongr e
    map_mul' := fun a b => by ext x; simp [Equiv.permCongr_apply] }

private theorem map_mulAut_conj_eq_permCongr {α : Type*} (σ : Equiv.Perm α)
    (H : Subgroup (Equiv.Perm α)) :
    H.map (MulAut.conj σ).toMonoidHom = H.map (permCongrMulEquiv σ).toMonoidHom := by
  have hfn : (MulAut.conj σ).toMonoidHom = (permCongrMulEquiv σ).toMonoidHom := by
    ext g x
    change (σ * g * σ⁻¹) x = (Equiv.permCongr σ g) x
    rw [Equiv.permCongr_apply]
    rfl
  rw [hfn]

private def shiftPerm {p k r : ℕ} (v : Fin k → ZMod p) :
    Equiv.Perm ((Fin k × ZMod p) ⊕ Fin r) :=
  { toFun := Sum.map (fun x => (x.1, x.2 + v x.1)) id
    invFun := Sum.map (fun x => (x.1, x.2 - v x.1)) id
    left_inv := fun s => by
      cases s with
      | inl x => simp
      | inr y => rfl
    right_inv := fun s => by
      cases s with
      | inl x => simp
      | inr y => rfl }

private def shiftHom (p k r : ℕ) :
    Multiplicative (Fin k → ZMod p) →* Equiv.Perm ((Fin k × ZMod p) ⊕ Fin r) :=
  { toFun := fun x => shiftPerm (Multiplicative.toAdd x)
    map_one' := by
      ext s
      cases s with
      | inl a => simp [shiftPerm]
      | inr b => rfl
    map_mul' := fun x y => by
      ext s
      cases s with
      | inl a =>
        change Sum.inl (a.1, a.2 + (Multiplicative.toAdd x a.1 + Multiplicative.toAdd y a.1)) =
          Sum.inl (a.1, (a.2 + Multiplicative.toAdd y a.1) + Multiplicative.toAdd x a.1)
        rw [add_comm (Multiplicative.toAdd x a.1), add_assoc]
      | inr b => rfl }

private theorem shiftHom_injective {p k r : ℕ} : Function.Injective (shiftHom p k r) := by
  intro x y h
  have hadd : Multiplicative.toAdd x = Multiplicative.toAdd y := by
    ext i
    have h0 := congrFun (congrArg DFunLike.coe h) (Sum.inl (i, (0 : ZMod p)))
    change Sum.inl (i, (0 : ZMod p) + Multiplicative.toAdd x i) =
      Sum.inl (i, (0 : ZMod p) + Multiplicative.toAdd y i) at h0
    have h1 := (Prod.mk.inj (Sum.inl.inj h0)).2
    simpa only [zero_add] using h1
  exact Multiplicative.toAdd.injective hadd

private noncomputable def canonEquiv (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    (Fin (Fintype.card α / p) × ZMod p) ⊕ Fin (Fintype.card α % p) ≃ α :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin,
      Nat.mul_comm, Nat.div_add_mod])

private noncomputable def embedD₀ (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    Multiplicative (Fin (Fintype.card α / p) → ZMod p) →* Equiv.Perm α :=
  (permCongrMulEquiv (canonEquiv p α)).toMonoidHom.comp (shiftHom p _ _)

private theorem embedD₀_injective (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] : Function.Injective (embedD₀ p α) :=
  (permCongrMulEquiv (canonEquiv p α)).injective.comp shiftHom_injective

private noncomputable def D₀ (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] : Subgroup (Equiv.Perm α) :=
  (embedD₀ p α).range

private noncomputable def D₀_equiv (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    D₀ p α ≃* Multiplicative (Fin (Fintype.card α / p) → ZMod p) :=
  (MonoidHom.ofInjective (embedD₀_injective p α)).symm

private theorem D₀_card (p : ℕ) [hp : Fact p.Prime]
    (α : Type) [Fintype α] [DecidableEq α] :
    Nat.card (D₀ p α) = p ^ (Fintype.card α / p) := by
  rw [Nat.card_congr (D₀_equiv p α).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, Fintype.card_fin, ZMod.card]

private theorem D₀_card_subgroups_le {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (α : Type) [Fintype α] [DecidableEq α] :
    (Nat.card (Subgroup (D₀ p α)) : ℝ) ≤
      2 * ((Fintype.card α / p : ℕ) + 1 : ℝ) *
        (p : ℝ) ^ (((Fintype.card α / p : ℕ) : ℝ) ^ 2 / 4) := by
  let eMul := D₀_equiv p α
  let eSub : Subgroup (D₀ p α) ≃ Subgroup (Multiplicative (Fin (Fintype.card α / p) → ZMod p)) :=
    { toFun := Subgroup.map eMul.toMonoidHom
      invFun := Subgroup.map eMul.symm.toMonoidHom
      left_inv := fun H => by
        rw [Subgroup.map_map]
        have hcomp : eMul.symm.toMonoidHom.comp eMul.toMonoidHom = MonoidHom.id _ := by
          ext x; simp
        rw [hcomp, Subgroup.map_id]
      right_inv := fun H => by
        rw [Subgroup.map_map]
        have hcomp : eMul.toMonoidHom.comp eMul.symm.toMonoidHom = MonoidHom.id _ := by
          ext x; simp
        rw [hcomp, Subgroup.map_id] }
  rw [Nat.card_congr eSub]
  exact card_subgroups_elem_abelian_le hp3 (Fintype.card α / p)

private theorem small_orbit_conj {p : ℕ} [hp : Fact p.Prime]
    {α : Type} [Fintype α] [DecidableEq α]
    (H₁ : Subgroup (Equiv.Perm α)) (hH₁ : IsPGroup p H₁)
    (hsmall : ∀ x : α, Nat.card (MulAction.orbit H₁ x) < p ^ 2) :
    ∃ σ₁ : Equiv.Perm α, H₁.map (MulAut.conj σ₁).toMonoidHom ≤ D₀ p α := by
  classical
  let n := Fintype.card α
  let _ : Fintype H₁ := Fintype.ofFinite H₁
  let Ω := MulAction.orbitRel.Quotient H₁ α
  let Ω_p : Finset Ω :=
    Finset.univ.filter (fun O : Ω => Nat.card (MulAction.orbit H₁ (Quotient.out O)) = p)
  let k := Ω_p.card
  let Fib (O : Ω) := {x : α // (Quotient.mk'' x : Ω) = O}
  have hpart : (Σ O : Ω, Fib O) ≃ α :=
    { toFun := fun ⟨_, x⟩ => x.1
      invFun := fun x => ⟨Quotient.mk'' x, ⟨x, rfl⟩⟩
      left_inv := fun ⟨O, ⟨x, hx⟩⟩ => by subst hx; rfl
      right_inv := fun _ => rfl }
  have hfib_card : ∀ O : Ω, Fintype.card (Fib O) = Nat.card (MulAction.orbit H₁ (Quotient.out O)) := by
    intro O
    let x₀ := Quotient.out O
    have hOeq : (Quotient.mk'' x₀ : Ω) = O := Quotient.out_eq O
    let eOrb : Fib O ≃ MulAction.orbit H₁ x₀ :=
      { toFun := fun ⟨x, hx⟩ => ⟨x, by rw [← hOeq] at hx; exact Quotient.exact' hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨x, by rw [← hOeq]; exact Quotient.sound' hx⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eOrb]
  have hfib_cases : ∀ O : Ω,
      Fintype.card (Fib O) = 1 ∨ Fintype.card (Fib O) = p := by
    intro O
    obtain ⟨r, hr⟩ := hH₁.card_orbit (Quotient.out O)
    have hlt : p ^ r < p ^ 2 := hr ▸ hsmall (Quotient.out O)
    have hrlt : r < 2 := by
      by_contra hge
      have hpow : p ^ 2 ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
      omega
    rw [hfib_card, hr]
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl <;> simp
  have hfixed_outside : ∀ (x : α), (Quotient.mk'' x : Ω) ∉ Ω_p → ∀ h : H₁, h.1 x = x := by
    intro x hx h
    let O : Ω := Quotient.mk'' x
    have hcard1 : Fintype.card (Fib O) = 1 := by
      rcases hfib_cases O with h1 | hp_eq
      · exact h1
      · exfalso
        apply hx
        simp only [Ω_p, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hfib_card O, hp_eq]
    have hsub : Subsingleton (Fib O) := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hx_in : (⟨x, rfl⟩ : Fib O) = ⟨h.1 x, by
        change (⟦h • x⟧ : Ω) = ⟦x⟧
        exact MulAction.orbitRel.Quotient.quotient_smul_eq⟩ :=
      Subsingleton.elim _ _
    exact (congrArg Subtype.val hx_in).symm
  have hk_le_mul : k * p ≤ n := by
    calc k * p
        = ∑ _ ∈ Ω_p, p := by simp [k, Finset.sum_const]
      _ = ∑ O ∈ Ω_p, Fintype.card (Fib O) := by
          refine Finset.sum_congr rfl ?_
          intro O hO
          simp only [Ω_p, Finset.mem_filter, Finset.mem_univ, true_and] at hO
          rw [hfib_card O, hO]
      _ ≤ ∑ O : Ω, Fintype.card (Fib O) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = Fintype.card (Σ O : Ω, Fib O) := (Fintype.card_sigma).symm
      _ = n := Fintype.card_congr hpart
  have hk_div : k ≤ n / p := (Nat.le_div_iff_mul_le hp.out.pos).mpr hk_le_mul
  let eΩp : Fin k ≃ {O : Ω // O ∈ Ω_p} := (Fintype.equivFinOfCardEq (Fintype.card_coe Ω_p)).symm
  let res (i : Fin k) : H₁ →* Equiv.Perm (Fib (eΩp i).1) :=
    { toFun := fun h =>
        { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, by
            change (⟦h • x⟧ : Ω) = (eΩp i).1
            rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
            exact hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨(h⁻¹).1 x, by
            change (⟦h⁻¹ • x⟧ : Ω) = (eΩp i).1
            rw [MulAction.orbitRel.Quotient.quotient_smul_eq]
            exact hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (inv_smul_smul h.1 x)
          right_inv := fun ⟨x, _⟩ => Subtype.ext (smul_inv_smul h.1 x) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun a b => by
        ext ⟨x, _⟩
        change (a * b).1 x = a.1 (b.1 x)
        rfl }
  have hcyc_orb : ∀ i : Fin k,
      ∃ (ψ : ZMod p ≃ Fib (eΩp i).1) (a : H₁ → ZMod p),
        ∀ (h : H₁) (z : ZMod p), res i h (ψ z) = ψ (z + a h) := by
    intro i
    let O := (eΩp i).1
    have hO_card : Fintype.card (Fib O) = p := by
      have hi := (eΩp i).2
      simp only [Ω_p, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [hfib_card O, hi]
    let Si := (res i).range
    have hSi : IsPGroup p Si :=
      IsPGroup.of_surjective hH₁ (res i).rangeRestrict (MonoidHom.rangeRestrict_surjective _)
    have hStrans : MulAction.IsPretransitive Si (Fib O) := by
      constructor
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hq : (Quotient.mk'' y : Ω) = Quotient.mk'' x := hy.trans hx.symm
      obtain ⟨h, hh⟩ := Quotient.exact' hq
      refine ⟨⟨res i h, ⟨h, rfl⟩⟩, Subtype.ext hh⟩
    obtain ⟨_, _, c, hzp, hcOrd, hbij⟩ := perm_p_transitive_cyclic hO_card hSi hStrans
    have hcp : c.1 ^ p = 1 := congrArg Subtype.val (hcOrd ▸ pow_orderOf_eq_one c)
    let x₀ : Fib O := ⟨Quotient.out O, Quotient.out_eq O⟩
    let ψ : ZMod p ≃ Fib O := Equiv.ofBijective (fun z => (c.1 ^ z.val) x₀) (hbij x₀)
    have hact_pow : ∀ (a z : ZMod p), (c.1 ^ a.val) (ψ z) = ψ (z + a) := by
      intro a z
      dsimp [ψ]
      rw [← Equiv.Perm.mul_apply, ← pow_add]
      have hdiv := Nat.div_add_mod (a.val + z.val) p
      have hmod : (a.val + z.val) % p = (z + a).val := by
        rw [add_comm a.val z.val, ← ZMod.val_add]
      rw [hmod] at hdiv
      conv_lhs => rw [← hdiv, pow_add, pow_mul, hcp, one_pow, one_mul]
    have ha_ex : ∀ h : H₁, ∃ a : ZMod p, (res i).rangeRestrict h = c ^ a.val := by
      intro h
      have hmem : (res i).rangeRestrict h ∈ Subgroup.zpowers c := hzp ▸ Subgroup.mem_top _
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
      let a : ZMod p := (m : ZMod p)
      refine ⟨a, ?_⟩
      have hcp_full : c ^ p = 1 := hcOrd ▸ pow_orderOf_eq_one c
      have hmz : c ^ (a.val : ℤ) = c ^ m := by
        have hcast : ((a.val : ℤ) : ZMod p) = (m : ZMod p) := by simp [a]
        have hsub : ((m - (a.val : ℤ) : ℤ) : ZMod p) = 0 := by rw [Int.cast_sub, hcast, sub_self]
        have hmod : (m - (a.val : ℤ)) % (p : ℤ) = 0 :=
          Int.emod_eq_zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (m - (a.val : ℤ)) p).mp hsub)
        obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hmod
        have hmq : m = (a.val : ℤ) + (p : ℤ) * q := by linarith
        rw [hmq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hcp_full, one_zpow, mul_one]
      rw [← zpow_natCast, hmz, hm]
    let aFun : H₁ → ZMod p := fun h => (ha_ex h).choose
    refine ⟨ψ, aFun, ?_⟩
    intro h z
    have hc_eq : res i h = c.1 ^ (aFun h).val := by
      have := congrArg Subtype.val (ha_ex h).choose_spec
      exact this
    rw [hc_eq]
    exact hact_pow (aFun h) z
  let ψ : ∀ i : Fin k, ZMod p ≃ Fib (eΩp i).1 := fun i => (hcyc_orb i).choose
  let aFun : ∀ i : Fin k, H₁ → ZMod p := fun i => (hcyc_orb i).choose_spec.choose
  have ha_act : ∀ (i : Fin k) (h : H₁) (z : ZMod p), res i h (ψ i z) = ψ i (z + aFun i h) :=
    fun i => (hcyc_orb i).choose_spec.choose_spec
  let Jlt := {j : Fin (n / p) // j.val < k}
  let Jge := {j : Fin (n / p) // ¬ j.val < k}
  let eJ : Jlt ≃ Fin k :=
    { toFun := fun ⟨j, hj⟩ => ⟨j.val, hj⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.isLt hk_div⟩, i.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eOrbSet : (Σ i : Fin k, Fib (eΩp i).1) ≃ {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} :=
    { toFun := fun ⟨i, x⟩ => ⟨x.1, by rw [x.2]; exact (eΩp i).2⟩
      invFun := fun ⟨x, hx⟩ =>
        let i := eΩp.symm ⟨Quotient.mk'' x, hx⟩
        ⟨i, ⟨x, by
          have hi : (eΩp i).1 = Quotient.mk'' x := congrArg Subtype.val (eΩp.apply_symm_apply _)
          exact hi.symm⟩⟩
      left_inv := fun ⟨i, ⟨x, hx⟩⟩ => by
        have hxO : (⟨Quotient.mk'' x, hx ▸ (eΩp i).2⟩ : {O : Ω // O ∈ Ω_p}) = eΩp i :=
          Subtype.ext hx
        have hi : eΩp.symm ⟨Quotient.mk'' x, hx ▸ (eΩp i).2⟩ = i := by
          rw [hxO, eΩp.symm_apply_apply]
        have hpair : ∀ (i₁ i₂ : Fin k) (h : i₁ = i₂) (y₁ : Fib (eΩp i₁).1) (y₂ : Fib (eΩp i₂).1),
            y₁.1 = y₂.1 → (⟨i₁, y₁⟩ : Σ i : Fin k, Fib (eΩp i).1) = ⟨i₂, y₂⟩ := by
          rintro i₁ _ rfl ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ hy
          subst hy
          rfl
        exact hpair _ i hi _ ⟨x, hx⟩ rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let ePS : (Fin k × ZMod p) ≃ (Σ _ : Fin k, ZMod p) :=
    { toFun := fun q => ⟨q.1, q.2⟩
      invFun := fun s => (s.1, s.2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eP' : (Jlt × ZMod p) ≃ {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} :=
    (Equiv.prodCongr eJ (Equiv.refl (ZMod p))).trans
      ((ePS.trans (Equiv.sigmaCongrRight ψ)).trans eOrbSet)
  have hcard_Jlt : Fintype.card Jlt = k := (Fintype.card_congr eJ).trans (Fintype.card_fin k)
  have hcard_Rest : Fintype.card ((Jge × ZMod p) ⊕ Fin (n % p)) =
      Fintype.card {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p} := by
    have h1 : Fintype.card (Jlt × ZMod p) = k * p := by
      rw [Fintype.card_prod, hcard_Jlt, ZMod.card]
    have h2 : Fintype.card {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} = k * p := by
      rw [← Fintype.card_congr eP', h1]
    have htot1 : Fintype.card ((Jlt × ZMod p) ⊕ ((Jge × ZMod p) ⊕ Fin (n % p))) = n := by
      have eSumJ : (Jlt ⊕ Jge) ≃ Fin (n / p) :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun j => if hj : j.val < k then .inl ⟨j, hj⟩ else .inr ⟨j, hj⟩
          left_inv := fun s => by
            cases s with
            | inl x => simp [x.2]
            | inr y => simp [y.2]
          right_inv := fun j => by by_cases hj : j.val < k <;> simp [hj] }
      have eFull : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)) ≃
          ((Jlt × ZMod p) ⊕ ((Jge × ZMod p) ⊕ Fin (n % p))) :=
        ((Equiv.sumCongr (Equiv.prodCongr eSumJ.symm (Equiv.refl (ZMod p))) (Equiv.refl _)).trans
          (Equiv.sumCongr (Equiv.sumProdDistrib Jlt Jge (ZMod p)) (Equiv.refl _))).trans
          (Equiv.sumAssoc _ _ _)
      rw [← Fintype.card_congr eFull, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        ZMod.card, Fintype.card_fin, Nat.mul_comm, Nat.div_add_mod]
    have htot2 : Fintype.card {x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} +
        Fintype.card {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p} = n := by
      rw [Fintype.card_subtype_compl, add_tsub_cancel_of_le]
      exact (Fintype.card_subtype_le _).trans le_rfl
    rw [Fintype.card_sum, h1] at htot1
    rw [h2] at htot2
    omega
  let eRest : ((Jge × ZMod p) ⊕ Fin (n % p)) ≃ {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p} :=
    Fintype.equivOfCardEq hcard_Rest
  let eSumJ : (Jlt ⊕ Jge) ≃ Fin (n / p) :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun j => if hj : j.val < k then .inl ⟨j, hj⟩ else .inr ⟨j, hj⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y => simp [y.2]
      right_inv := fun j => by by_cases hj : j.val < k <;> simp [hj] }
  let eFull : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)) ≃
      ((Jlt × ZMod p) ⊕ ((Jge × ZMod p) ⊕ Fin (n % p))) :=
    ((Equiv.sumCongr (Equiv.prodCongr eSumJ.symm (Equiv.refl (ZMod p))) (Equiv.refl _)).trans
      (Equiv.sumCongr (Equiv.sumProdDistrib Jlt Jge (ZMod p)) (Equiv.refl _))).trans
      (Equiv.sumAssoc _ _ _)
  let eSplitA : ({x : α // (Quotient.mk'' x : Ω) ∈ Ω_p} ⊕
      {x : α // (Quotient.mk'' x : Ω) ∉ Ω_p}) ≃ α :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x => if hx : (Quotient.mk'' x : Ω) ∈ Ω_p then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
      left_inv := fun s => by
        cases s with
        | inl x => simp [x.2]
        | inr y => simp [y.2]
      right_inv := fun x => by by_cases hx : (Quotient.mk'' x : Ω) ∈ Ω_p <;> simp [hx] }
  let eH : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)) ≃ α :=
    (eFull.trans (Equiv.sumCongr eP' eRest)).trans eSplitA
  let σ₁ : Equiv.Perm α := eH.symm.trans (canonEquiv p α)
  refine ⟨σ₁, ?_⟩
  rw [map_mulAut_conj_eq_permCongr]
  rintro _ ⟨h, hh, rfl⟩
  let v : Fin (n / p) → ZMod p := fun j =>
    if hj : j.val < k then aFun ⟨j.val, hj⟩ ⟨h, hh⟩ else 0
  refine ⟨Multiplicative.ofAdd v, ?_⟩
  have hconj_eq : ∀ y : ((Fin (n / p) × ZMod p) ⊕ Fin (n % p)),
      h (eH y) = eH (shiftPerm v y) := by
    intro y
    cases y with
    | inl jz =>
      rcases jz with ⟨j, z⟩
      by_cases hj : j.val < k
      · have heFull : eFull (.inl (j, z)) = .inl (⟨j, hj⟩, z) := by
          simp [eFull, eSumJ, hj]
        have heFull_shift : eFull (.inl (j, z + v j)) = .inl (⟨j, hj⟩, z + v j) := by
          simp [eFull, eSumJ, hj]
        have heH1 : eH (.inl (j, z)) = (ψ (eJ ⟨j, hj⟩) z).1 := by
          change eSplitA (Equiv.sumCongr eP' eRest (eFull (.inl (j, z)))) = _
          rw [heFull]
          rfl
        have heH2 : eH (.inl (j, z + v j)) = (ψ (eJ ⟨j, hj⟩) (z + v j)).1 := by
          change eSplitA (Equiv.sumCongr eP' eRest (eFull (.inl (j, z + v j)))) = _
          rw [heFull_shift]
          rfl
        change h (eH (.inl (j, z))) = eH (.inl (j, z + v j))
        rw [heH1, heH2]
        have hv : v j = aFun (eJ ⟨j, hj⟩) ⟨h, hh⟩ := by simp [v, eJ, hj]
        rw [hv]
        exact congrArg Subtype.val (ha_act (eJ ⟨j, hj⟩) ⟨h, hh⟩ z)
      · have heFull : eFull (.inl (j, z)) = .inr (.inl (⟨j, hj⟩, z)) := by
          simp [eFull, eSumJ, hj]
        have hv : v j = 0 := by simp [v, hj]
        change h (eH (.inl (j, z))) = eH (.inl (j, z + v j))
        rw [hv, add_zero]
        have hout : (Quotient.mk'' (eH (.inl (j, z))) : Ω) ∉ Ω_p := by
          change (Quotient.mk'' (eSplitA (Equiv.sumCongr eP' eRest (eFull (.inl (j, z))))) : Ω) ∉ Ω_p
          rw [heFull]
          exact (eRest (.inl (⟨j, hj⟩, z))).2
        exact hfixed_outside _ hout ⟨h, hh⟩
    | inr r =>
      have heFull : eFull (.inr r) = .inr (.inr r) := by simp [eFull]
      change h (eH (.inr r)) = eH (.inr r)
      have hout : (Quotient.mk'' (eH (.inr r)) : Ω) ∉ Ω_p := by
        change (Quotient.mk'' (eSplitA (Equiv.sumCongr eP' eRest (eFull (.inr r)))) : Ω) ∉ Ω_p
        rw [heFull]
        exact (eRest (.inr r)).2
      exact hfixed_outside _ hout ⟨h, hh⟩
  ext x
  let y := (canonEquiv p α).symm x
  have hx : x = canonEquiv p α y := ((canonEquiv p α).apply_symm_apply x).symm
  rw [hx]
  have hL : ((embedD₀ p α) (Multiplicative.ofAdd v)) ((canonEquiv p α) y) =
      (canonEquiv p α) (shiftPerm v y) := by
    change (Equiv.permCongr (canonEquiv p α) (shiftPerm v)) ((canonEquiv p α) y) = _
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hR : ((permCongrMulEquiv σ₁).toMonoidHom h) ((canonEquiv p α) y) =
      (canonEquiv p α) (eH.symm (h (eH y))) := by
    change (Equiv.permCongr σ₁ h) ((canonEquiv p α) y) = _
    rw [Equiv.permCongr_apply]
    simp only [σ₁, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  rw [hL, hR, hconj_eq y, eH.symm_apply_apply]

private def eSplit (m : ℕ) (A : Finset (Fin m)) :
    {x : Fin m // x ∈ A} ⊕ {x : Fin m // x ∉ A} ≃ Fin m :=
  { toFun := Sum.elim Subtype.val Subtype.val
    invFun := fun x => if hx : x ∈ A then .inl ⟨x, hx⟩ else .inr ⟨x, hx⟩
    left_inv := fun s => by
      cases s with
      | inl x => simp [x.2]
      | inr y => simp [y.2]
    right_inv := fun x => by by_cases hx : x ∈ A <;> simp [hx] }

private def prodPermHom (α β : Type*) : Equiv.Perm α × Equiv.Perm β →* Equiv.Perm (α ⊕ β) :=
  { toFun := fun p => Equiv.sumCongr p.1 p.2
    map_one' := by ext s; cases s <;> rfl
    map_mul' := fun _ _ => by ext s; cases s <;> rfl }

private theorem prodPermHom_injective (α β : Type*) : Function.Injective (prodPermHom α β) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : a₁ = a₂ := by
    ext x
    have := congrFun (congrArg DFunLike.coe h) (.inl x)
    exact Sum.inl.inj this
  have hb : b₁ = b₂ := by
    ext y
    have := congrFun (congrArg DFunLike.coe h) (.inr y)
    exact Sum.inr.inj this
  exact Prod.ext ha hb

private def blockEmbed (m : ℕ) (A : Finset (Fin m)) :
    Equiv.Perm {x : Fin m // x ∈ A} × Equiv.Perm {x : Fin m // x ∉ A} →* Equiv.Perm (Fin m) :=
  (permCongrMulEquiv (eSplit m A)).toMonoidHom.comp (prodPermHom _ _)

private theorem blockEmbed_injective (m : ℕ) (A : Finset (Fin m)) :
    Function.Injective (blockEmbed m A) :=
  (permCongrMulEquiv (eSplit m A)).injective.comp (prodPermHom_injective _ _)

private theorem conj_blockEmbed (m : ℕ) (A : Finset (Fin m))
    (σ₁ : Equiv.Perm {x : Fin m // x ∈ A}) (σ₂ : Equiv.Perm {x : Fin m // x ∉ A})
    (h₁ : Equiv.Perm {x : Fin m // x ∈ A}) (h₂ : Equiv.Perm {x : Fin m // x ∉ A}) :
    MulAut.conj (blockEmbed m A (σ₁, σ₂)) (blockEmbed m A (h₁, h₂)) =
      blockEmbed m A (MulAut.conj σ₁ h₁, MulAut.conj σ₂ h₂) := by
  have hmul : (blockEmbed m A (σ₁, σ₂)) * (blockEmbed m A (h₁, h₂)) *
      (blockEmbed m A (σ₁, σ₂))⁻¹ =
      blockEmbed m A ((σ₁, σ₂) * (h₁, h₂) * (σ₁, σ₂)⁻¹) := by
    rw [map_mul, map_mul, map_inv]
  exact hmul

private noncomputable def Q₀ (p : ℕ) [_hp : Fact p.Prime] (m : ℕ) (A : Finset (Fin m)) :
    Sylow p (Equiv.Perm {x : Fin m // x ∉ A}) := default

private theorem Q₀_card (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (A : Finset (Fin m)) :
    Nat.card (Q₀ p m A) = p ^ padicValNat p (Nat.factorial (m - A.card)) := by
  rw [Sylow.card_eq_multiplicity (Q₀ p m A), Nat.card_eq_fintype_card, Fintype.card_perm,
    Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, Nat.factorization_def _ hp.out]

private noncomputable def embDQ (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (A : Finset (Fin m)) :
    D₀ p {x : Fin m // x ∈ A} × (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})) →*
      Equiv.Perm (Fin m) :=
  (blockEmbed m A).comp
    (MonoidHom.prodMap
      (D₀ p {x : Fin m // x ∈ A}).subtype
      (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})).subtype)

private theorem embDQ_injective (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (A : Finset (Fin m)) :
    Function.Injective (embDQ p m A) := by
  refine (blockEmbed_injective m A).comp ?_
  intro a b h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private noncomputable def Param (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (A : Finset (Fin m)) : Type :=
  Equiv.Perm {x : Fin m // x ∈ A} ×
  Equiv.Perm {x : Fin m // x ∉ A} ×
  Subgroup (D₀ p {x : Fin m // x ∈ A}) ×
  (Fin (2 * ((m - A.card) / p ^ 2)) →
    D₀ p {x : Fin m // x ∈ A} × (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})))

private noncomputable def decode (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (A : Finset (Fin m)) :
    Param p m A → Subgroup (Equiv.Perm (Fin m)) :=
  fun ⟨σ₁, σ₂, U, g⟩ =>
    ((Subgroup.closure
        ((↑(U.map (MonoidHom.inl (D₀ p {x : Fin m // x ∈ A})
            (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})))) : Set _) ∪
          Set.range g)).map (embDQ p m A)).map
      (MulAut.conj (blockEmbed m A (σ₁, σ₂))⁻¹).toMonoidHom

private theorem decode_surjective (p : ℕ) [hp : Fact p.Prime] (m : ℕ)
    (P : Subgroup (Equiv.Perm (Fin m))) (hP : IsPGroup p P) :
    ∃ (A : Finset (Fin m)) (param : Param p m A), decode p m A param = P := by
  classical
  let A : Finset (Fin m) :=
    Finset.univ.filter (fun x : Fin m => Nat.card (MulAction.orbit P x) < p ^ 2)
  have hA_stab : ∀ (h : P) (x : Fin m), x ∈ A → h.1 x ∈ A := by
    intro h x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    let eOrb : MulAction.orbit P (h.1 x) ≃ MulAction.orbit P x :=
      { toFun := fun ⟨y, hy⟩ => ⟨y, by
          obtain ⟨g, hg⟩ := hy
          refine ⟨g * h, ?_⟩
          change (g * h) • x = y
          rw [mul_smul]
          exact hg⟩
        invFun := fun ⟨y, hy⟩ => ⟨y, by
          obtain ⟨g, hg⟩ := hy
          refine ⟨g * h⁻¹, ?_⟩
          change (g * h⁻¹) • h • x = y
          rw [← mul_smul, inv_mul_cancel_right]
          exact hg⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr eOrb]
    exact hx
  have hAc_stab : ∀ (h : P) (x : Fin m), x ∉ A → h.1 x ∉ A := by
    intro h x hx hmem
    have := hA_stab h⁻¹ (h.1 x) hmem
    have hinv : (h⁻¹).1 (h.1 x) = x := by
      change (h.1⁻¹ * h.1) x = x
      rw [inv_mul_cancel, Equiv.Perm.one_apply]
    rw [hinv] at this
    exact hx this
  let π₁ : P →* Equiv.Perm {x : Fin m // x ∈ A} :=
    { toFun := fun h =>
        { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, hA_stab h x hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨(h⁻¹).1 x, hA_stab h⁻¹ x hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1⁻¹ * h.1) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1 * h.1⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun _ _ => by ext ⟨x, _⟩; rfl }
  let π₂ : P →* Equiv.Perm {x : Fin m // x ∉ A} :=
    { toFun := fun h =>
        { toFun := fun ⟨x, hx⟩ => ⟨h.1 x, hAc_stab h x hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨(h⁻¹).1 x, hAc_stab h⁻¹ x hx⟩
          left_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1⁻¹ * h.1) x = x; rw [inv_mul_cancel, Equiv.Perm.one_apply])
          right_inv := fun ⟨x, _⟩ => Subtype.ext (by
            change (h.1 * h.1⁻¹) x = x; rw [mul_inv_cancel, Equiv.Perm.one_apply]) }
      map_one' := by ext ⟨x, _⟩; rfl
      map_mul' := fun _ _ => by ext ⟨x, _⟩; rfl }
  have hblock : ∀ h : P, h.1 = blockEmbed m A (π₁ h, π₂ h) := by
    intro h
    ext x
    by_cases hx : x ∈ A
    · have hs : (eSplit m A).symm x = .inl ⟨x, hx⟩ := by simp [eSplit, hx]
      dsimp [blockEmbed, permCongrMulEquiv, prodPermHom]
      rw [hs]
      rfl
    · have hs : (eSplit m A).symm x = .inr ⟨x, hx⟩ := by simp [eSplit, hx]
      dsimp [blockEmbed, permCongrMulEquiv, prodPermHom]
      rw [hs]
      rfl
  let H₁ := π₁.range
  let H₂ := π₂.range
  have hH₁ : IsPGroup p H₁ :=
    IsPGroup.of_surjective hP π₁.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  have hH₂ : IsPGroup p H₂ :=
    IsPGroup.of_surjective hP π₂.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  have hsmall : ∀ x : {x : Fin m // x ∈ A}, Nat.card (MulAction.orbit H₁ x) < p ^ 2 := by
    rintro ⟨x, hx⟩
    have hxlt : Nat.card (MulAction.orbit P x) < p ^ 2 := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact hx
    let toP : MulAction.orbit H₁ (⟨x, hx⟩ : {x : Fin m // x ∈ A}) → MulAction.orbit P x :=
      fun ⟨⟨y, _⟩, hy⟩ => ⟨y, by
        obtain ⟨⟨_, h, rfl⟩, hy_eq⟩ := hy
        exact ⟨h, congrArg Subtype.val hy_eq⟩⟩
    have htoP_inj : Function.Injective toP := by
      rintro ⟨⟨y₁, hy₁⟩, _⟩ ⟨⟨y₂, hy₂⟩, _⟩ h
      have h' : y₁ = y₂ := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext h')
    have hcard_le1 : Nat.card (MulAction.orbit H₁ (⟨x, hx⟩ : {x : Fin m // x ∈ A})) ≤
        Nat.card (MulAction.orbit P x) := by
      let _ : Fintype (MulAction.orbit H₁ (⟨x, hx⟩ : {x : Fin m // x ∈ A})) := Fintype.ofFinite _
      let _ : Fintype (MulAction.orbit P x) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective toP htoP_inj
    exact lt_of_le_of_lt hcard_le1 hxlt
  obtain ⟨σ₁, hσ₁⟩ := small_orbit_conj H₁ hH₁ hsmall
  obtain ⟨Q₂, hQ₂⟩ := hH₂.exists_le_sylow
  let _ : Finite (Sylow p (Equiv.Perm {x : Fin m // x ∉ A})) := inferInstance
  obtain ⟨σ₂, hσ₂⟩ := MulAction.exists_smul_eq (Equiv.Perm {x : Fin m // x ∉ A}) Q₂ (Q₀ p m A)
  have hQ₂_conj : H₂.map (MulAut.conj σ₂).toMonoidHom ≤ (Q₀ p m A : Subgroup _) := by
    have h1 : H₂.map (MulAut.conj σ₂).toMonoidHom ≤ (Q₂ : Subgroup _).map (MulAut.conj σ₂).toMonoidHom :=
      Subgroup.map_mono hQ₂
    have h2 : (Q₂ : Subgroup _).map (MulAut.conj σ₂).toMonoidHom = ↑(σ₂ • Q₂) := by
      rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
      rfl
    rw [h2, hσ₂] at h1
    exact h1
  let H₂' := H₂.map (MulAut.conj σ₂).toMonoidHom
  have hH₂' : IsPGroup p H₂' := hH₂.map _
  have hlarge : ∀ x : {x : Fin m // x ∉ A}, p ^ 2 ≤ Nat.card (MulAction.orbit H₂' x) := by
    intro x
    let z := σ₂⁻¹ x
    have hzge : p ^ 2 ≤ Nat.card (MulAction.orbit P z.1) := by
      have hzA := z.2
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hzA
      omega
    let toH₂' : MulAction.orbit P z.1 → MulAction.orbit H₂' x := fun ⟨y, hy⟩ =>
      ⟨σ₂ ⟨y, (MulAction.mem_orbit_iff.mp hy).elim (fun h hh => hh ▸ hAc_stab h z.1 z.2)⟩, by
        obtain ⟨h, hh⟩ := hy
        refine ⟨⟨MulAut.conj σ₂ (π₂ h), ⟨π₂ h, ⟨h, rfl⟩, rfl⟩⟩, ?_⟩
        apply Subtype.ext
        have hh' : h.1 z.1 = y := hh
        change ((σ₂ * π₂ h * σ₂⁻¹) x).1 = (σ₂ ⟨y, _⟩).1
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
        have hinv : σ₂⁻¹ x = z := rfl
        rw [hinv]
        exact congrArg (fun t : {x : Fin m // x ∉ A} => t.1)
          (congrArg σ₂ (Subtype.ext hh'))⟩
    have htoH₂'_inj : Function.Injective toH₂' := by
      rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ h
      have h1 : (toH₂' ⟨y₁, hy₁⟩).1 = (toH₂' ⟨y₂, hy₂⟩).1 := congrArg Subtype.val h
      have h2 : (⟨y₁, (MulAction.mem_orbit_iff.mp hy₁).elim (fun h hh => hh ▸ hAc_stab h z.1 z.2)⟩ :
          {x : Fin m // x ∉ A}) =
          ⟨y₂, (MulAction.mem_orbit_iff.mp hy₂).elim (fun h hh => hh ▸ hAc_stab h z.1 z.2)⟩ :=
        σ₂.injective h1
      have h3 : y₁ = y₂ := congrArg Subtype.val h2
      exact Subtype.ext h3
    have hcard_le2 : Nat.card (MulAction.orbit P z.1) ≤ Nat.card (MulAction.orbit H₂' x) := by
      let _ : Fintype (MulAction.orbit P z.1) := Fintype.ofFinite _
      let _ : Fintype (MulAction.orbit H₂' x) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective toH₂' htoH₂'_inj
    exact hzge.trans hcard_le2
  obtain ⟨T, hTcard, hTcl⟩ := pgroup_gen_of_large_orbits H₂' hH₂' hlarge
  have hTcard' : T.card ≤ 2 * ((m - A.card) / p ^ 2) := by
    have hcardAc : Fintype.card {x : Fin m // x ∉ A} = m - A.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
    rwa [hcardAc] at hTcard
  let tEnum : Fin T.card ≃ {u : H₂' // u ∈ T} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let yFin : Fin (2 * ((m - A.card) / p ^ 2)) → H₂' := fun i =>
    if hi : i.val < T.card then (tEnum ⟨i.val, hi⟩).1 else 1
  have hyFin_cl : Subgroup.closure (Set.range yFin) = ⊤ := by
    rw [eq_top_iff, ← hTcl, Subgroup.closure_le]
    intro u hu
    let k := tEnum.symm ⟨u, hu⟩
    have hk : k.val < 2 * ((m - A.card) / p ^ 2) := lt_of_lt_of_le k.isLt hTcard'
    apply Subgroup.subset_closure
    refine ⟨⟨k.val, hk⟩, ?_⟩
    simp only [yFin, dif_pos k.isLt]
    exact congrArg Subtype.val (tEnum.apply_symm_apply ⟨u, hu⟩)
  have hyFin_ex : ∀ i : Fin (2 * ((m - A.card) / p ^ 2)),
      ∃ h : P, MulAut.conj σ₂ (π₂ h) = (yFin i).1 := by
    intro i
    obtain ⟨h₂, ⟨h, rfl⟩, hh₂⟩ := (yFin i).2
    exact ⟨h, hh₂⟩
  let hPre (i : Fin (2 * ((m - A.card) / p ^ 2))) : P := (hyFin_ex i).choose
  have hhPre : ∀ i, MulAut.conj σ₂ (π₂ (hPre i)) = (yFin i).1 :=
    fun i => (hyFin_ex i).choose_spec
  let g : Fin (2 * ((m - A.card) / p ^ 2)) →
      D₀ p {x : Fin m // x ∈ A} × (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})) :=
    fun i =>
      (⟨MulAut.conj σ₁ (π₁ (hPre i)), hσ₁ ⟨π₁ (hPre i), ⟨hPre i, rfl⟩, rfl⟩⟩,
       ⟨(yFin i).1, hQ₂_conj (yFin i).2⟩)
  let σ : Equiv.Perm (Fin m) := blockEmbed m A (σ₁, σ₂)
  let P' : Subgroup (Equiv.Perm (Fin m)) := P.map (MulAut.conj σ).toMonoidHom
  let witness : P → D₀ p {x : Fin m // x ∈ A} ×
      (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})) := fun h =>
    (⟨MulAut.conj σ₁ (π₁ h), hσ₁ ⟨π₁ h, ⟨h, rfl⟩, rfl⟩⟩,
     ⟨MulAut.conj σ₂ (π₂ h), hQ₂_conj ⟨π₂ h, ⟨h, rfl⟩, rfl⟩⟩)
  have hwit : ∀ h : P, embDQ p m A (witness h) = MulAut.conj σ h.1 := by
    intro h
    change blockEmbed m A (MulAut.conj σ₁ (π₁ h), MulAut.conj σ₂ (π₂ h)) = MulAut.conj σ h.1
    rw [← conj_blockEmbed m A σ₁ σ₂ (π₁ h) (π₂ h), ← hblock h]
  have hP'_le : P' ≤ (embDQ p m A).range := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨witness ⟨h, hh⟩, hwit ⟨h, hh⟩⟩
  let P_DQ := P'.comap (embDQ p m A)
  let inlDQ := MonoidHom.inl (D₀ p {x : Fin m // x ∈ A})
    (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A}))
  let U : Subgroup (D₀ p {x : Fin m // x ∈ A}) := P_DQ.comap inlDQ
  have hg_mem : ∀ i, g i ∈ P_DQ := by
    intro i
    change embDQ p m A (g i) ∈ P'
    have heq : embDQ p m A (g i) = MulAut.conj σ (hPre i).1 := by
      change blockEmbed m A (MulAut.conj σ₁ (π₁ (hPre i)), (yFin i).1) = MulAut.conj σ (hPre i).1
      rw [← hhPre i, ← conj_blockEmbed m A σ₁ σ₂ (π₁ (hPre i)) (π₂ (hPre i)), ← hblock (hPre i)]
    rw [heq]
    exact ⟨(hPre i).1, (hPre i).2, rfl⟩
  have hcl_eq : Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g) = P_DQ := by
    refine le_antisymm ?_ ?_
    · rw [Subgroup.closure_le]
      intro x hx
      rcases hx with ⟨u, hu, rfl⟩ | ⟨i, rfl⟩
      · exact hu
      · exact hg_mem i
    · rintro ⟨d, q⟩ hmem
      have hmemP' : embDQ p m A (d, q) ∈ P' := hmem
      obtain ⟨h, hhP, hh_eq⟩ := hmemP'
      have heq_dq : witness ⟨h, hhP⟩ = (d, q) :=
        embDQ_injective p m A ((hwit ⟨h, hhP⟩).trans hh_eq)
      have hq_mem : q.1 ∈ H₂' := by
        have hq_eq : q = (witness ⟨h, hhP⟩).2 := (congrArg Prod.snd heq_dq).symm
        rw [hq_eq]
        exact ⟨π₂ ⟨h, hhP⟩, ⟨⟨h, hhP⟩, rfl⟩, rfl⟩
      let w : H₂' := ⟨q.1, hq_mem⟩
      have hw_cl : w ∈ Subgroup.closure (Set.range yFin) := hyFin_cl ▸ Subgroup.mem_top w
      have hsurj_snd : ∀ v ∈ Subgroup.closure (Set.range yFin),
          ∃ c ∈ Subgroup.closure (Set.range g), c.2.1 = v.1 := by
        intro v hv
        induction hv using Subgroup.closure_induction with
        | mem u₁ hu₁ =>
          obtain ⟨i, rfl⟩ := hu₁
          exact ⟨g i, Subgroup.subset_closure ⟨i, rfl⟩, rfl⟩
        | one => exact ⟨1, Subgroup.one_mem _, rfl⟩
        | mul a b _ _ ha hb =>
          obtain ⟨c₁, hc₁, hca⟩ := ha
          obtain ⟨c₂, hc₂, hcb⟩ := hb
          exact ⟨c₁ * c₂, Subgroup.mul_mem _ hc₁ hc₂, by
            change (c₁.2 * c₂.2).1 = (a * b).1
            rw [Subgroup.coe_mul, Subgroup.coe_mul, hca, hcb]⟩
        | inv a _ ha =>
          obtain ⟨c₁, hc₁, hca⟩ := ha
          exact ⟨c₁⁻¹, Subgroup.inv_mem _ hc₁, by
            change (c₁.2⁻¹).1 = (a⁻¹).1
            rw [Subgroup.coe_inv, Subgroup.coe_inv, hca]⟩
      obtain ⟨c, hc_cl, hcq⟩ := hsurj_snd w hw_cl
      have hc_P : c ∈ P_DQ := by
        have hsub : Subgroup.closure (Set.range g) ≤ P_DQ := by
          rw [Subgroup.closure_le]
          rintro _ ⟨i, rfl⟩
          exact hg_mem i
        exact hsub hc_cl
      have hqc_eq : c.2 = q := Subtype.ext hcq
      have hdiff : (d, q) * c⁻¹ ∈ U.map inlDQ := by
        refine ⟨d * c.1⁻¹, ?_, ?_⟩
        · change inlDQ (d * c.1⁻¹) ∈ P_DQ
          have heq_inl : inlDQ (d * c.1⁻¹) = (d, q) * c⁻¹ := by
            ext1
            · rfl
            · change 1 = q * c.2⁻¹
              rw [hqc_eq, mul_inv_cancel]
          rw [heq_inl]
          exact P_DQ.mul_mem hmem (P_DQ.inv_mem hc_P)
        · ext1
          · rfl
          · change 1 = q * c.2⁻¹
            rw [hqc_eq, mul_inv_cancel]
      have hc_cl2 : c ∈ Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g) :=
        Subgroup.closure_mono Set.subset_union_right hc_cl
      have hd_cl : (d, q) * c⁻¹ ∈
          Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g) :=
        Subgroup.subset_closure (Or.inl hdiff)
      have hprod := Subgroup.mul_mem _ hd_cl hc_cl2
      simpa [mul_assoc] using hprod
  refine ⟨A, ⟨σ₁, σ₂, U, g⟩, ?_⟩
  change ((Subgroup.closure ((↑(U.map inlDQ) : Set _) ∪ Set.range g)).map
      (embDQ p m A)).map (MulAut.conj σ⁻¹).toMonoidHom = P
  rw [hcl_eq, Subgroup.map_comap_eq_self hP'_le, Subgroup.map_map]
  have hcomp : (MulAut.conj σ⁻¹).toMonoidHom.comp (MulAut.conj σ).toMonoidHom = MonoidHom.id _ := by
    apply MonoidHom.ext
    intro x
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      MonoidHom.id_apply]
    group
  rw [hcomp, Subgroup.map_id]

private theorem param_card_bound {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (m : ℕ)
    (A : Finset (Fin m)) :
    (Nat.card (Param p m A) : ℝ) ≤
      (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
        (2 * ((A.card / p : ℕ) + 1 : ℝ)) *
        (p : ℝ) ^ (((A.card / p : ℕ) : ℝ) ^ 2 / 4 +
          (((A.card / p : ℕ) : ℝ) + (padicValNat p (Nat.factorial (m - A.card)) : ℝ)) *
            ((2 * ((m - A.card) / p ^ 2) : ℕ) : ℝ)) := by
  classical
  have hcardA : Fintype.card {x : Fin m // x ∈ A} = A.card := Fintype.card_coe A
  have hcardAc : Fintype.card {x : Fin m // x ∉ A} = m - A.card := by
    rw [Fintype.card_subtype_compl, hcardA, Fintype.card_fin]
  have h1 : (Nat.card (Equiv.Perm {x : Fin m // x ∈ A}) : ℝ) = (Nat.factorial A.card : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcardA]
  have h2 : (Nat.card (Equiv.Perm {x : Fin m // x ∉ A}) : ℝ) =
      (Nat.factorial (m - A.card) : ℝ) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, hcardAc]
  have h3 : (Nat.card (Subgroup (D₀ p {x : Fin m // x ∈ A})) : ℝ) ≤
      2 * ((A.card / p : ℕ) + 1 : ℝ) * (p : ℝ) ^ (((A.card / p : ℕ) : ℝ) ^ 2 / 4) := by
    simpa [hcardA] using D₀_card_subgroups_le hp3 {x : Fin m // x ∈ A}
  have h4 : (Nat.card (Fin (2 * ((m - A.card) / p ^ 2)) →
      D₀ p {x : Fin m // x ∈ A} × (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A}))) : ℝ) =
      (p : ℝ) ^ ((((A.card / p : ℕ) : ℝ) + (padicValNat p (Nat.factorial (m - A.card)) : ℝ)) *
        ((2 * ((m - A.card) / p ^ 2) : ℕ) : ℝ)) := by
    let _ : Fintype (D₀ p {x : Fin m // x ∈ A}) := Fintype.ofFinite _
    let _ : Fintype (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})) := Fintype.ofFinite _
    have hD : Nat.card (D₀ p {x : Fin m // x ∈ A}) = p ^ (A.card / p) := by
      simpa [hcardA] using D₀_card p {x : Fin m // x ∈ A}
    have hQ : Nat.card (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A})) =
        p ^ padicValNat p (Nat.factorial (m - A.card)) := Q₀_card p m A
    have hNat : Nat.card (Fin (2 * ((m - A.card) / p ^ 2)) →
        D₀ p {x : Fin m // x ∈ A} × (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A}))) =
        p ^ ((A.card / p + padicValNat p (Nat.factorial (m - A.card))) *
          (2 * ((m - A.card) / p ^ 2))) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
        ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hD, hQ, ← pow_add, ← pow_mul]
    rw [hNat, Nat.cast_pow, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hprod : (Nat.card (Param p m A) : ℝ) =
      (Nat.card (Equiv.Perm {x : Fin m // x ∈ A}) : ℝ) *
      (Nat.card (Equiv.Perm {x : Fin m // x ∉ A}) : ℝ) *
      (Nat.card (Subgroup (D₀ p {x : Fin m // x ∈ A})) : ℝ) *
      (Nat.card (Fin (2 * ((m - A.card) / p ^ 2)) →
        D₀ p {x : Fin m // x ∈ A} × (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A}))) : ℝ) := by
    have hNat : Nat.card (Param p m A) =
        Nat.card (Equiv.Perm {x : Fin m // x ∈ A}) *
        Nat.card (Equiv.Perm {x : Fin m // x ∉ A}) *
        Nat.card (Subgroup (D₀ p {x : Fin m // x ∈ A})) *
        Nat.card (Fin (2 * ((m - A.card) / p ^ 2)) →
          D₀ p {x : Fin m // x ∈ A} ×
            (Q₀ p m A : Subgroup (Equiv.Perm {x : Fin m // x ∉ A}))) := by
      simp only [Param, Nat.card_prod, mul_assoc]
    rw [hNat]
    push_cast
    ring
  rw [hprod, h1, h2, h4]
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hmul : (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
      (Nat.card (Subgroup (D₀ p {x : Fin m // x ∈ A})) : ℝ) *
      (p : ℝ) ^ ((((A.card / p : ℕ) : ℝ) + (padicValNat p (Nat.factorial (m - A.card)) : ℝ)) *
        ((2 * ((m - A.card) / p ^ 2) : ℕ) : ℝ)) ≤
      (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
        (2 * ((A.card / p : ℕ) + 1 : ℝ) * (p : ℝ) ^ (((A.card / p : ℕ) : ℝ) ^ 2 / 4)) *
      (p : ℝ) ^ ((((A.card / p : ℕ) : ℝ) + (padicValNat p (Nat.factorial (m - A.card)) : ℝ)) *
        ((2 * ((m - A.card) / p ^ 2) : ℕ) : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left h3 (by positivity)
  calc (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
      (Nat.card (Subgroup (D₀ p {x : Fin m // x ∈ A})) : ℝ) *
      (p : ℝ) ^ ((((A.card / p : ℕ) : ℝ) + (padicValNat p (Nat.factorial (m - A.card)) : ℝ)) *
        ((2 * ((m - A.card) / p ^ 2) : ℕ) : ℝ))
      ≤ _ := hmul
    _ = (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
        (2 * ((A.card / p : ℕ) + 1 : ℝ)) *
        ((p : ℝ) ^ (((A.card / p : ℕ) : ℝ) ^ 2 / 4) *
          (p : ℝ) ^ ((((A.card / p : ℕ) : ℝ) + (padicValNat p (Nat.factorial (m - A.card)) : ℝ)) *
            ((2 * ((m - A.card) / p ^ 2) : ℕ) : ℝ))) := by ring
    _ = _ := by rw [← Real.rpow_add hpPos]

private theorem exponent_bound {p : ℕ} [hp : Fact p.Prime] (hp11 : 11 ≤ p)
    {m m₁ m₂ : ℕ} (hsum : m₁ + m₂ = m) :
    ((m₁ / p : ℕ) : ℝ) ^ 2 / 4 +
        (((m₁ / p : ℕ) : ℝ) + (padicValNat p (Nat.factorial m₂) : ℝ)) *
          ((2 * (m₂ / p ^ 2) : ℕ) : ℝ) ≤
      (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) := by
  let P : ℝ := p
  let x₁ : ℝ := ((m₁ / p : ℕ) : ℝ)
  let v : ℝ := (padicValNat p (Nat.factorial m₂) : ℝ)
  let d : ℝ := ((2 * (m₂ / p ^ 2) : ℕ) : ℝ)
  let M₁ : ℝ := m₁
  let M₂ : ℝ := m₂
  let M : ℝ := m
  have hP11 : 11 ≤ P := by dsimp only [P]; exact_mod_cast hp11
  have hPpos : 0 < P := by linarith
  have hx0 : 0 ≤ x₁ := Nat.cast_nonneg _
  have hv0 : 0 ≤ v := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := Nat.cast_nonneg _
  have hM10 : 0 ≤ M₁ := Nat.cast_nonneg _
  have hM20 : 0 ≤ M₂ := Nat.cast_nonneg _
  have hxP : x₁ * P ≤ M₁ := by
    dsimp only [x₁, P, M₁]
    exact_mod_cast Nat.div_mul_le_self m₁ p
  have hv_le : (P - 1) * v ≤ M₂ := by
    have hnat : (p - 1) * padicValNat p (Nat.factorial m₂) ≤ m₂ := by
      have hfac := sub_one_mul_padicValNat_factorial (p := p) m₂
      change (p - 1) * padicValNat p (Nat.factorial m₂) = m₂ - (p.digits m₂).sum at hfac
      rw [hfac]
      exact Nat.sub_le _ _
    have hp1_nat : 1 ≤ p := by omega
    have hsub : ((p - 1 : ℕ) : ℝ) = P - 1 := by
      dsimp only [P]
      rw [Nat.cast_sub hp1_nat, Nat.cast_one]
    dsimp only [P, v, M₂]
    rw [← hsub]
    exact_mod_cast hnat
  have hd_le : P ^ 2 * d ≤ 2 * M₂ := by
    have hnat1 : p ^ 2 * (m₂ / p ^ 2) ≤ m₂ := Nat.mul_div_le m₂ (p ^ 2)
    have hnat2 : p ^ 2 * (2 * (m₂ / p ^ 2)) ≤ 2 * m₂ := by nlinarith
    dsimp only [P, d, M₂]
    exact_mod_cast hnat2
  have hMsum : M₁ + M₂ = M := by
    dsimp only [M₁, M₂, M]
    exact_mod_cast hsum
  have hsq : (x₁ * P) ^ 2 ≤ M₁ ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hx0 hPpos.le) hxP 2
  have hcross : 4 * x₁ * (P ^ 2 * d) ≤ 2 * M₁ * M₂ := by
    have h8 : 4 * x₁ * (P ^ 2 * d) ≤ 8 * x₁ * M₂ := by
      calc 4 * x₁ * (P ^ 2 * d) ≤ 4 * x₁ * (2 * M₂) :=
            mul_le_mul_of_nonneg_left hd_le (by linarith)
        _ = 8 * x₁ * M₂ := by ring
    have h41 : 4 * x₁ ≤ M₁ := by
      calc 4 * x₁ ≤ 11 * x₁ := by linarith
        _ ≤ P * x₁ := mul_le_mul_of_nonneg_right hP11 hx0
        _ = x₁ * P := mul_comm _ _
        _ ≤ M₁ := hxP
    have h2 : 8 * x₁ * M₂ ≤ 2 * M₁ * M₂ := by
      calc 8 * x₁ * M₂ = (4 * x₁) * (2 * M₂) := by ring
        _ ≤ M₁ * (2 * M₂) := mul_le_mul_of_nonneg_right h41 (by linarith)
        _ = 2 * M₁ * M₂ := by ring
    exact h8.trans h2
  have hquad2 : 4 * v * (P ^ 2 * d) ≤ M₂ ^ 2 := by
    have h8 : 4 * v * (P ^ 2 * d) ≤ 8 * v * M₂ := by
      calc 4 * v * (P ^ 2 * d) ≤ 4 * v * (2 * M₂) :=
            mul_le_mul_of_nonneg_left hd_le (by linarith)
        _ = 8 * v * M₂ := by ring
    have hv8 : 8 * v ≤ M₂ := by
      calc 8 * v ≤ (P - 1) * v := mul_le_mul_of_nonneg_right (by linarith) hv0
        _ ≤ M₂ := hv_le
    have hq : 8 * v * M₂ ≤ M₂ ^ 2 := by
      calc 8 * v * M₂ ≤ M₂ * M₂ := mul_le_mul_of_nonneg_right hv8 hM20
        _ = M₂ ^ 2 := (sq M₂).symm
    exact h8.trans hq
  have htot : 4 * P ^ 2 * (x₁ ^ 2 / 4 + (x₁ + v) * d) ≤ M ^ 2 := by
    have hid : 4 * P ^ 2 * (x₁ ^ 2 / 4 + (x₁ + v) * d) =
        (x₁ * P) ^ 2 + 4 * x₁ * (P ^ 2 * d) + 4 * v * (P ^ 2 * d) := by ring
    rw [hid]
    calc (x₁ * P) ^ 2 + 4 * x₁ * (P ^ 2 * d) + 4 * v * (P ^ 2 * d)
        ≤ M₁ ^ 2 + 2 * M₁ * M₂ + M₂ ^ 2 := by linarith
      _ = (M₁ + M₂) ^ 2 := by ring
      _ = M ^ 2 := by rw [hMsum]
  have h4p2 : 0 < 4 * P ^ 2 := by positivity
  exact (le_div_iff₀ h4p2).mpr (by linarith)

private theorem erdos1162_h1_bound :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1.H1 := by
  classical
  intro p m hpPrime hp11 hpm
  have : Fact p.Prime := ⟨hpPrime⟩
  have hp3 : 3 ≤ p := by omega
  have hm11 : 11 ≤ m := le_trans hp11 hpm
  have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
  have hp1R : (1 : ℝ) ≤ p := by exact_mod_cast hpPrime.one_lt.le
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  -- Encode p-subgroups via Sigma over A : Finset (Fin m) of Param p m A
  let enc : {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} →
      Σ A : Finset (Fin m), Param p m A := fun P =>
    ⟨(decode_surjective p m P.1 P.2).choose,
     (decode_surjective p m P.1 P.2).choose_spec.choose⟩
  have hencInj : Function.Injective enc := by
    intro P₁ P₂ h
    have hdec : decode p m (enc P₁).1 (enc P₁).2 = decode p m (enc P₂).1 (enc P₂).2 := by
      have : ∀ (A₁ A₂ : Finset (Fin m)) (hA : A₁ = A₂) (x₁ : Param p m A₁) (x₂ : Param p m A₂),
          (⟨A₁, x₁⟩ : Σ A : Finset (Fin m), Param p m A) = ⟨A₂, x₂⟩ →
          decode p m A₁ x₁ = decode p m A₂ x₂ := by
        rintro A₁ _ rfl x₁ x₂ hsig
        cases hsig
        rfl
      exact this _ _ (congrArg Sigma.fst h) _ _ h
    rw [(decode_surjective p m P₁.1 P₁.2).choose_spec.choose_spec,
        (decode_surjective p m P₂.1 P₂.2).choose_spec.choose_spec] at hdec
    exact Subtype.ext hdec
  have hcard_le : Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} ≤
      ∑ A : Finset (Fin m), Nat.card (Param p m A) := by
    let _ : ∀ A : Finset (Fin m), Finite (Param p m A) := fun A => by dsimp [Param]; infer_instance
    let _ : Fintype {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} := Fintype.ofFinite _
    let _ : ∀ A : Finset (Fin m), Fintype (Param p m A) := fun A => Fintype.ofFinite _
    calc Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P}
        = Fintype.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} :=
          Nat.card_eq_fintype_card
      _ ≤ Fintype.card (Σ A : Finset (Fin m), Param p m A) :=
          Fintype.card_le_of_injective enc hencInj
      _ = ∑ A : Finset (Fin m), Fintype.card (Param p m A) := Fintype.card_sigma
      _ = ∑ A : Finset (Fin m), Nat.card (Param p m A) :=
          Finset.sum_congr rfl (fun A _ => Nat.card_eq_fintype_card.symm)
  -- Per-A bound with uniform exponent m^2 / (4 p^2)
  have hA_bound : ∀ A : Finset (Fin m),
      (Nat.card (Param p m A) : ℝ) ≤
        (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
          (2 * ((A.card / p : ℕ) + 1 : ℝ)) *
          (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
    intro A
    have hAm : A.card ≤ m := (Finset.card_le_univ A).trans (by simp)
    have hexp := exponent_bound (p := p) hp11 (Nat.add_sub_cancel' hAm)
    calc (Nat.card (Param p m A) : ℝ)
        ≤ (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
            (2 * ((A.card / p : ℕ) + 1 : ℝ)) *
            (p : ℝ) ^ (((A.card / p : ℕ) : ℝ) ^ 2 / 4 +
              (((A.card / p : ℕ) : ℝ) +
                (padicValNat p (Nat.factorial (m - A.card)) : ℝ)) *
                ((2 * ((m - A.card) / p ^ 2) : ℕ) : ℝ)) := param_card_bound hp3 m A
      _ ≤ (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
            (2 * ((A.card / p : ℕ) + 1 : ℝ)) *
            (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hp1R hexp
  -- Partition Finset.univ by A.card = m₁ ∈ range (m + 1)
  have huniv : (Finset.univ : Finset (Finset (Fin m))) =
      (Finset.range (m + 1)).biUnion (fun m₁ => Finset.univ.powersetCard m₁) := by
    ext A
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, true_iff]
    exact ⟨A.card, Nat.lt_succ_of_le ((Finset.card_le_univ A).trans (by simp)), rfl⟩
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint
      (fun m₁ => (Finset.univ : Finset (Fin m)).powersetCard m₁) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro A hi hj
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hi hj
    exact hij (hi.symm.trans hj)
  have hsum_real : (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ) ≤
      (2 * ((m : ℝ) + 1) ^ 2 * (Nat.factorial m : ℝ)) *
        (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
    calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ)
        ≤ ∑ A : Finset (Fin m), (Nat.card (Param p m A) : ℝ) := by exact_mod_cast hcard_le
      _ = ∑ m₁ ∈ Finset.range (m + 1),
            ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
              (Nat.card (Param p m A) : ℝ) := by
          conv_lhs => rw [huniv, Finset.sum_biUnion hdisj]
      _ ≤ ∑ m₁ ∈ Finset.range (m + 1),
            ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
              ((Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
                (2 * ((A.card / p : ℕ) + 1 : ℝ)) *
                (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))) :=
          Finset.sum_le_sum (fun m₁ _ => Finset.sum_le_sum (fun A _ => hA_bound A))
      _ ≤ ∑ m₁ ∈ Finset.range (m + 1),
            (Nat.factorial m : ℝ) * (2 * ((m : ℝ) + 1)) *
              (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro m₁ hm₁
          have hm₁_le : m₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₁)
          have hterm : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
              (Nat.factorial A.card : ℝ) * (Nat.factorial (m - A.card) : ℝ) *
                (2 * ((A.card / p : ℕ) + 1 : ℝ)) *
                (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) ≤
              (Nat.factorial m₁ : ℝ) * (Nat.factorial (m - m₁) : ℝ) * (2 * ((m : ℝ) + 1)) *
                (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
            intro A hA
            simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA
            rw [hA]
            have hdiv_le : (m₁ / p : ℕ) ≤ m := (Nat.div_le_self m₁ p).trans hm₁_le
            have hdivR : ((m₁ / p : ℕ) : ℝ) ≤ m := by exact_mod_cast hdiv_le
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          calc ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁, _
              ≤ ∑ _ ∈ (Finset.univ : Finset (Fin m)).powersetCard m₁,
                  ((Nat.factorial m₁ : ℝ) * (Nat.factorial (m - m₁) : ℝ) *
                    (2 * ((m : ℝ) + 1)) *
                    (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))) :=
                Finset.sum_le_sum hterm
            _ = (Nat.choose m m₁ : ℝ) *
                  ((Nat.factorial m₁ : ℝ) * (Nat.factorial (m - m₁) : ℝ) *
                    (2 * ((m : ℝ) + 1)) *
                    (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))) := by
                rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
            _ = (Nat.factorial m : ℝ) * (2 * ((m : ℝ) + 1)) *
                  (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
                have hfac : ((Nat.choose m m₁ * Nat.factorial m₁ * Nat.factorial (m - m₁) : ℕ) : ℝ) =
                    (Nat.factorial m : ℝ) := by
                  have hnat : Nat.choose m m₁ * Nat.factorial m₁ * Nat.factorial (m - m₁) =
                      Nat.factorial m := Nat.choose_mul_factorial_mul_factorial hm₁_le
                  exact_mod_cast hnat
                push_cast at hfac
                calc (Nat.choose m m₁ : ℝ) *
                      ((Nat.factorial m₁ : ℝ) * (Nat.factorial (m - m₁) : ℝ) *
                        (2 * ((m : ℝ) + 1)) *
                        (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)))
                    = ((Nat.choose m m₁ : ℝ) * (Nat.factorial m₁ : ℝ) *
                        (Nat.factorial (m - m₁) : ℝ)) *
                        (2 * ((m : ℝ) + 1)) * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by ring
                  _ = (Nat.factorial m : ℝ) * (2 * ((m : ℝ) + 1)) *
                        (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by rw [hfac]
      _ = (2 * ((m : ℝ) + 1) ^ 2 * (Nat.factorial m : ℝ)) *
            (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hm11R : (11 : ℝ) ≤ m := by exact_mod_cast hm11
  have hpoly : 2 * ((m : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ (3 : ℕ) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) := by linarith
    have h2 : 2 * ((m : ℝ) + 1) ^ 2 ≤ 8 * (m : ℝ) ^ 2 := by nlinarith
    have h3 : 8 * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (3 : ℕ) := by
      have hm8 : (8 : ℝ) ≤ (m : ℝ) := by linarith
      calc 8 * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hm8 (sq_nonneg _)
        _ = (m : ℝ) ^ (3 : ℕ) := by ring
    exact h2.trans h3
  have hfac_le : (Nat.factorial m : ℝ) ≤ (m : ℝ) ^ m := by
    exact_mod_cast Nat.factorial_le_pow m
  have h3le : (3 : ℝ) ≤ (m : ℝ) / 2 := by linarith
  have hpref : 2 * ((m : ℝ) + 1) ^ 2 * (Nat.factorial m : ℝ) ≤
      (m : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) := by
    calc 2 * ((m : ℝ) + 1) ^ 2 * (Nat.factorial m : ℝ)
        ≤ (m : ℝ) ^ (3 : ℕ) * (m : ℝ) ^ m :=
          mul_le_mul hpoly hfac_le (Nat.cast_nonneg _) (by positivity)
      _ = (m : ℝ) ^ (3 : ℝ) * (m : ℝ) ^ (m : ℝ) := by
          rw [← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_natCast (m : ℝ) m]
          norm_num
      _ ≤ (m : ℝ) ^ ((m : ℝ) / 2) * (m : ℝ) ^ (m : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hm1R h3le
      _ = (m : ℝ) ^ ((m : ℝ) / 2 + (m : ℝ)) := (Real.rpow_add hmPos _ _).symm
      _ = (m : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) := by congr 1; ring
  have hp_log : (p : ℝ) = (2 : ℝ) ^ Real.logb 2 (p : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hpPos).symm
  have hm_log : (m : ℝ) = (2 : ℝ) ^ Real.logb 2 (m : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hmPos).symm
  calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ)
      ≤ (2 * ((m : ℝ) + 1) ^ 2 * (Nat.factorial m : ℝ)) *
          (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) :=
        hsum_real
    _ ≤ (m : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hpref (by positivity)
    _ = (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
          (m : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) := mul_comm _ _
    _ = ((2 : ℝ) ^ Real.logb 2 (p : ℝ)) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
          ((2 : ℝ) ^ Real.logb 2 (m : ℝ)) ^ ((3 / 2 : ℝ) * (m : ℝ)) := by
        have h1 : (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) =
            ((2 : ℝ) ^ Real.logb 2 (p : ℝ)) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) :=
          congrArg (fun x : ℝ => x ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))) hp_log
        have h2 : (m : ℝ) ^ ((3 / 2 : ℝ) * (m : ℝ)) =
            ((2 : ℝ) ^ Real.logb 2 (m : ℝ)) ^ ((3 / 2 : ℝ) * (m : ℝ)) :=
          congrArg (fun x : ℝ => x ^ ((3 / 2 : ℝ) * (m : ℝ))) hm_log
        rw [h1, h2]
    _ = (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))) *
          (2 : ℝ) ^ (Real.logb 2 (m : ℝ) * ((3 / 2 : ℝ) * (m : ℝ))) := by
        rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
    _ = (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) +
          Real.logb 2 (m : ℝ) * ((3 / 2 : ℝ) * (m : ℝ))) :=
        (Real.rpow_add (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) +
          (3 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        congr 1
        ring

end OMA.Erdos1162H1

theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1.H1 :=
  OMA.Erdos1162H1.erdos1162_h1_bound
