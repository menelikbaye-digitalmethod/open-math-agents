import OMAStatements.S_mo_284050

namespace MO284050Proof

private lemma exists_sub_compl {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    (P Q : Submodule K U) :
    ∃ C : Submodule K U, C ≤ Q ∧ P ⊓ C = ⊥ ∧ P ⊔ C = P ⊔ Q := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (P.comap Q.subtype)
  refine ⟨C₀.map Q.subtype, Submodule.map_subtype_le Q C₀, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hxP, ⟨y, hyC, rfl⟩⟩
    have hyP : y ∈ P.comap Q.subtype := hxP
    have hy0 : y ∈ (P.comap Q.subtype) ⊓ C₀ := ⟨hyP, hyC⟩
    rw [hC₀.inf_eq_bot, Submodule.mem_bot] at hy0
    simp [hy0]
  · refine le_antisymm
      (sup_le le_sup_left (le_trans (Submodule.map_subtype_le Q C₀) le_sup_right))
      (sup_le le_sup_left ?_)
    intro x hxQ
    have hmem : (⟨x, hxQ⟩ : Q) ∈ (P.comap Q.subtype) ⊔ C₀ := by
      rw [hC₀.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, v, hv, huv⟩
    have hsum : (u : U) + (v : U) = x := congrArg Subtype.val huv
    rw [← hsum]
    exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩

end MO284050Proof

theorem OMA.solution : type_of% @OMA.S_mo_284050.main := by
  intro K _ V A s t d e _ M N ⟨φ, hφ⟩
  let U : V → Type := fun v => Fin (d v) → K
  let Z : V → Type := fun v => Fin (e v - d v) → K
  let I_M : ∀ v, Submodule K (U v) := fun v =>
    ⨆ b : {b : A // t b = v}, LinearMap.range (b.2 ▸ M b.1)
  let K_M : ∀ v, Submodule K (U v) := fun v =>
    ⨅ a : {a : A // s a = v}, LinearMap.ker (a.2 ▸ M a.1)
  let K_N : ∀ v, Submodule K (U v) := fun v =>
    ⨅ a : {a : A // s a = v}, LinearMap.ker (a.2 ▸ N a.1)
  let f : ∀ v, U v →ₗ[K] U v := fun v =>
    (LinearMap.fst K (U v) (Z v)).comp
      ((φ v).toLinearMap.comp (LinearMap.inl K (U v) (Z v)))
  have hmem_I_M : ∀ (a : A) (m : U (s a)), M a m ∈ I_M (t a) := by
    intro a m
    exact Submodule.mem_iSup_of_mem ⟨a, rfl⟩ ⟨m, rfl⟩
  have hker_M : ∀ (a : A) {u : U (s a)}, u ∈ K_M (s a) → M a u = 0 := by
    intro a u hu
    rw [Submodule.mem_iInf] at hu
    exact hu ⟨a, rfl⟩
  have hker_N : ∀ (a : A) {u : U (s a)}, u ∈ K_N (s a) → N a u = 0 := by
    intro a u hu
    rw [Submodule.mem_iInf] at hu
    exact hu ⟨a, rfl⟩
  have hI_snd : ∀ (v : V) {u : U v}, u ∈ I_M v → (φ v (u, 0)).2 = 0 := by
    intro v u hu
    let g : U v →ₗ[K] Z v :=
      (LinearMap.snd K (U v) (Z v)).comp
        ((φ v).toLinearMap.comp (LinearMap.inl K (U v) (Z v)))
    change u ∈ LinearMap.ker g
    have hle : I_M v ≤ LinearMap.ker g := by
      refine iSup_le ?_
      rintro ⟨b, rfl⟩
      rintro _ ⟨m, rfl⟩
      change (φ (t b) (M b m, 0)).2 = 0
      rw [hφ b (m, 0)]
    exact hle hu
  have hK_MN : ∀ (v : V) (p : U v × Z v), p.1 ∈ K_M v → (φ v p).1 ∈ K_N v := by
    intro v p hp
    rw [Submodule.mem_iInf]
    rintro ⟨a, rfl⟩
    change N a (φ (s a) p).1 = 0
    have hM0 : M a p.1 = 0 := hker_M a hp
    have h1 := hφ a p
    rw [hM0] at h1
    have h0 : φ (t a) (0, 0) = (0, 0) := map_zero (φ (t a))
    rw [h0] at h1
    exact (congrArg Prod.fst h1).symm
  have hK_NM : ∀ (v : V) (p : U v × Z v), (φ v p).1 ∈ K_N v → p.1 ∈ K_M v := by
    intro v p hp
    rw [Submodule.mem_iInf]
    rintro ⟨a, rfl⟩
    change M a p.1 = 0
    have hN0 : N a (φ (s a) p).1 = 0 := hker_N a hp
    have h1 := hφ a p
    rw [hN0] at h1
    have h0 : φ (t a) (M a p.1, 0) = φ (t a) 0 := h1.trans (map_zero (φ (t a))).symm
    exact congrArg Prod.fst ((φ (t a)).injective h0)
  have hex : ∀ v : V, ∃ θv : U v ≃ₗ[K] U v,
      (∀ u ∈ I_M v, θv u = f v u) ∧
      (∀ u : U v, ∃ h : U v, u - h ∈ K_M v ∧ θv u - f v h ∈ K_N v) := by
    intro v
    obtain ⟨C_M, hC_M_le, hI_C_inf, hI_C_sup⟩ := MO284050Proof.exists_sub_compl (I_M v) (K_M v)
    obtain ⟨D_M, hD_M⟩ := Submodule.exists_isCompl (I_M v ⊔ K_M v)
    let H_M : Submodule K (U v) := I_M v ⊔ D_M
    have hcompM : IsCompl H_M C_M := by
      refine ⟨?_, ?_⟩
      · rw [disjoint_iff, eq_bot_iff]
        rintro x ⟨hxH, hxC⟩
        rcases Submodule.mem_sup.mp hxH with ⟨i, hi, d, hd, rfl⟩
        have hdIK : d ∈ I_M v ⊔ K_M v := by
          have hxK : i + d ∈ I_M v ⊔ K_M v := Submodule.mem_sup_right (hC_M_le hxC)
          have hiIK : i ∈ I_M v ⊔ K_M v := Submodule.mem_sup_left hi
          have hsub : (i + d) - i ∈ I_M v ⊔ K_M v := (I_M v ⊔ K_M v).sub_mem hxK hiIK
          simpa using hsub
        have hd0 : d = 0 := by
          have : d ∈ (I_M v ⊔ K_M v) ⊓ D_M := ⟨hdIK, hd⟩
          rw [hD_M.inf_eq_bot, Submodule.mem_bot] at this
          exact this
        subst hd0
        simp only [add_zero] at hxC ⊢
        have : i ∈ I_M v ⊓ C_M := ⟨hi, hxC⟩
        rw [hI_C_inf, Submodule.mem_bot] at this
        exact this
      · rw [codisjoint_iff]
        change (I_M v ⊔ D_M) ⊔ C_M = ⊤
        rw [sup_right_comm, hI_C_sup, hD_M.sup_eq_top]
    have hf_inj : ∀ {x : U v}, x ∈ H_M → f v x = 0 → x = 0 := by
      intro x hxH hfx
      have hxK : x ∈ K_M v := by
        apply hK_NM v (x, 0)
        change f v x ∈ K_N v
        rw [hfx]
        exact (K_N v).zero_mem
      rcases Submodule.mem_sup.mp hxH with ⟨i, hi, d, hd, rfl⟩
      have hdIK : d ∈ I_M v ⊔ K_M v := by
        have h1 : i + d ∈ I_M v ⊔ K_M v := Submodule.mem_sup_right hxK
        have h2 : i ∈ I_M v ⊔ K_M v := Submodule.mem_sup_left hi
        simpa using (I_M v ⊔ K_M v).sub_mem h1 h2
      have hd0 : d = 0 := by
        have : d ∈ (I_M v ⊔ K_M v) ⊓ D_M := ⟨hdIK, hd⟩
        rw [hD_M.inf_eq_bot, Submodule.mem_bot] at this
        exact this
      subst hd0
      simp only [add_zero] at hfx ⊢
      have hsnd : (φ v (i, 0)).2 = 0 := hI_snd v hi
      have hpair : φ v (i, 0) = (0, 0) := Prod.ext hfx hsnd
      have h0 : φ v (i, 0) = φ v 0 := hpair.trans (map_zero (φ v)).symm
      exact congrArg Prod.fst ((φ v).injective h0)
    let H_N : Submodule K (U v) := H_M.map (f v)
    have hH_N_sup : H_N ⊔ K_N v = ⊤ := by
      rw [eq_top_iff]
      intro w _
      let p : U v × Z v := (φ v).symm (w, 0)
      have hp : φ v p = (w, 0) := (φ v).apply_symm_apply (w, 0)
      have hp1 : p.1 ∈ H_M ⊔ C_M := by rw [hcompM.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hp1 with ⟨h, hh, c, hc, hpc⟩
      have hdiffK : (p - (h, 0)).1 ∈ K_M v := by
        change p.1 - h ∈ K_M v
        rw [← hpc, add_sub_cancel_left]
        exact hC_M_le hc
      have hK_img : (φ v (p - (h, 0))).1 ∈ K_N v := hK_MN v (p - (h, 0)) hdiffK
      have hval : (φ v (p - (h, 0))).1 = w - f v h := by
        rw [map_sub, hp]
        rfl
      rw [hval] at hK_img
      have hsum : f v h + (w - f v h) = w := add_sub_cancel (f v h) w
      rw [← hsum]
      exact Submodule.add_mem_sup ⟨h, hh, rfl⟩ hK_img
    obtain ⟨C_N, hC_N_le, hHN_CN_inf, hHN_CN_sup⟩ := MO284050Proof.exists_sub_compl H_N (K_N v)
    have hcompN : IsCompl H_N C_N := by
      refine ⟨disjoint_iff.mpr hHN_CN_inf, ?_⟩
      rw [codisjoint_iff, hHN_CN_sup, hH_N_sup]
    let gH : H_M →ₗ[K] H_N := (f v).restrict fun x hx => ⟨x, hx, rfl⟩
    have hgH_bij : Function.Bijective gH := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        have hsub : f v (x.1 - y.1) = 0 := by
          rw [map_sub, sub_eq_zero]
          exact congrArg Subtype.val hxy
        have h0 : x.1 - y.1 = 0 := hf_inj (H_M.sub_mem x.2 y.2) hsub
        exact Subtype.ext (sub_eq_zero.mp h0)
      · rintro ⟨y, ⟨x, hx, rfl⟩⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    let eH : H_M ≃ₗ[K] H_N := LinearEquiv.ofBijective gH hgH_bij
    have hrank : Module.finrank K C_M = Module.finrank K C_N := by
      have h1 : Module.finrank K H_M + Module.finrank K C_M = Module.finrank K (U v) :=
        Submodule.finrank_add_eq_of_isCompl hcompM
      have h2 : Module.finrank K H_N + Module.finrank K C_N = Module.finrank K (U v) :=
        Submodule.finrank_add_eq_of_isCompl hcompN
      have h3 : Module.finrank K H_M = Module.finrank K H_N := eH.finrank_eq
      omega
    let eC : C_M ≃ₗ[K] C_N := LinearEquiv.ofFinrankEq C_M C_N hrank
    let θv : U v ≃ₗ[K] U v :=
      (Submodule.prodEquivOfIsCompl H_M C_M hcompM).symm.trans
        ((LinearEquiv.prodCongr eH eC).trans
          (Submodule.prodEquivOfIsCompl H_N C_N hcompN))
    have hθ_app : ∀ (h : H_M) (c : C_M), θv (h.1 + c.1) = f v h.1 + (eC c).1 := by
      intro h c
      have hprod : h.1 + c.1 = Submodule.prodEquivOfIsCompl H_M C_M hcompM (h, c) := rfl
      rw [hprod]
      simp only [θv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply]
      rfl
    refine ⟨θv, ?_, ?_⟩
    · intro u hu
      have huH : u ∈ H_M := Submodule.mem_sup_left hu
      have h1 := hθ_app ⟨u, huH⟩ 0
      simpa using h1
    · intro u
      have hu : u ∈ H_M ⊔ C_M := by rw [hcompM.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hu with ⟨h, hh, c, hc, rfl⟩
      refine ⟨h, ?_, ?_⟩
      · simpa using hC_M_le hc
      · rw [hθ_app ⟨h, hh⟩ ⟨c, hc⟩, add_sub_cancel_left]
        exact hC_N_le (eC ⟨c, hc⟩).2
  choose θ hθ_I hθ_K using hex
  refine ⟨θ, ?_⟩
  intro a m
  obtain ⟨h, hm_sub, hθ_sub⟩ := hθ_K (s a) m
  have hM_eq : M a m = M a h := by
    have h0 : M a (m - h) = 0 := hker_M a hm_sub
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  have hN_eq : N a (θ (s a) m) = N a (f (s a) h) := by
    have h0 : N a (θ (s a) m - f (s a) h) = 0 := hker_N a hθ_sub
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  rw [hM_eq, hN_eq, hθ_I (t a) (M a h) (hmem_I_M a h)]
  change (φ (t a) (M a h, 0)).1 = N a (φ (s a) (h, 0)).1
  rw [hφ a (h, 0)]
