import OMAStatements.S_opg_direct_proof_of_a_theorem_about_compact_funcoids

open OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids Set Filter

namespace OMA_opg_compact_funcoids_Proof

private lemma fcd_mono {A B : Type} {δ : Set A → Set B → Prop} (hFcd : IsFuncoid δ)
    {X X' : Set A} {Y Y' : Set B} (hX : X ⊆ X') (hY : Y ⊆ Y') (h : δ X Y) :
    δ X' Y' := by
  have h1 : δ X' Y := by
    rw [← union_eq_right.mpr hX, hFcd.2.2.1]
    exact Or.inl h
  rw [← union_eq_right.mpr hY, hFcd.2.2.2]
  exact Or.inl h1

private lemma mem_fcdApp_iff {A B : Type} {δ : Set A → Set B → Prop} (hFcd : IsFuncoid δ)
    {F : Filter A} {T : Set B} :
    T ∈ fcdApp δ F ↔ ∃ X ∈ F, ¬ δ X Tᶜ := by
  constructor
  · intro hT
    rw [fcdApp, Filter.mem_generate_iff] at hT
    rcases hT with ⟨t, ht_sub, ht_fin, ht_inter⟩
    rcases ht_fin.exists_finset_coe with ⟨s, rfl⟩
    have hkey : ∀ (s : Finset (Set B)), (s : Set (Set B)) ⊆ {T | ∃ X ∈ F, ¬ δ X Tᶜ} →
        ∃ X ∈ F, ¬ δ X (⋂₀ (s : Set (Set B)))ᶜ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨univ, Filter.univ_mem, ?_⟩
        simp [hFcd.2.1]
      | insert T₁ s hT₁s ih =>
        intro hs
        rw [Finset.coe_insert] at hs ⊢
        have hT₁ : ∃ X₁ ∈ F, ¬ δ X₁ T₁ᶜ := hs (mem_insert T₁ _)
        have hs' : ∃ X₂ ∈ F, ¬ δ X₂ (⋂₀ (s : Set (Set B)))ᶜ :=
          ih (fun u hu => hs (mem_insert_of_mem T₁ hu))
        rcases hT₁ with ⟨X₁, hX₁, hd₁⟩
        rcases hs' with ⟨X₂, hX₂, hd₂⟩
        refine ⟨X₁ ∩ X₂, Filter.inter_mem hX₁ hX₂, ?_⟩
        rw [sInter_insert, compl_inter, hFcd.2.2.2]
        rintro (h | h)
        · exact hd₁ (fcd_mono hFcd inter_subset_left Subset.rfl h)
        · exact hd₂ (fcd_mono hFcd inter_subset_right Subset.rfl h)
    rcases hkey s ht_sub with ⟨X, hX, hd⟩
    exact ⟨X, hX, fun h => hd (fcd_mono hFcd Subset.rfl (compl_subset_compl.mpr ht_inter) h)⟩
  · intro h
    exact Filter.mem_generate_of_mem h

private lemma ultrafilter_limit_of_directlyCompact {A : Type} {δ : Set A → Set A → Prop}
    (hFcd : IsFuncoid δ) (hDC : DirectlyCompact δ) (hRefl : FcdReflexive δ)
    (u : Ultrafilter A) :
    ∃ x : A, ∀ X ∈ u, δ X {x} := by
  have hne : fcdApp δ (u : Filter A) ≠ ⊥ := by
    intro hbot
    have hmem : (∅ : Set A) ∈ fcdApp δ (u : Filter A) := by rw [hbot]; trivial
    rw [mem_fcdApp_iff hFcd] at hmem
    rcases hmem with ⟨X, hX, hd⟩
    have hXne : X.Nonempty := u.nonempty_of_mem hX
    rw [compl_empty] at hd
    exact hd (hRefl X univ (by simpa using hXne))
  have hcor : cor (fcdApp δ (u : Filter A)) ≠ ⊥ := hDC (u : Filter A) hne
  rw [cor, ne_eq, Filter.principal_eq_bot_iff, ← ne_eq, ← Set.nonempty_iff_ne_empty] at hcor
  rcases hcor with ⟨x, hx⟩
  refine ⟨x, fun X hX => ?_⟩
  by_contra hnd
  have hmem : ({x}ᶜ : Set A) ∈ fcdApp δ (u : Filter A) := by
    rw [mem_fcdApp_iff hFcd]
    exact ⟨X, hX, by simpa using hnd⟩
  exact (Filter.mem_ker.mp hx _ hmem) rfl

private lemma mem_rldComp_imp {A : Type} {g h : Filter (A × A)} {V : Set (A × A)}
    (hV : V ∈ rldComp g h) :
    ∃ F ∈ h, ∃ G ∈ g, relComp G F ⊆ V := by
  rw [rldComp, Filter.mem_generate_iff] at hV
  rcases hV with ⟨t, ht_sub, ht_fin, ht_inter⟩
  rcases ht_fin.exists_finset_coe with ⟨s, rfl⟩
  have hkey : ∀ (s : Finset (Set (A × A))),
      (s : Set (Set (A × A))) ⊆ {K | ∃ F ∈ h, ∃ G ∈ g, K = relComp G F} →
      ∃ F ∈ h, ∃ G ∈ g, relComp G F ⊆ ⋂₀ (s : Set (Set (A × A))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨univ, Filter.univ_mem, univ, Filter.univ_mem, by simp⟩
    | insert K s _ ih =>
      intro hs
      rw [Finset.coe_insert] at hs ⊢
      rcases hs (mem_insert K _) with ⟨F₁, hF₁, G₁, hG₁, rfl⟩
      rcases ih (fun u hu => hs (mem_insert_of_mem _ hu)) with ⟨F₂, hF₂, G₂, hG₂, hsub⟩
      refine ⟨F₁ ∩ F₂, Filter.inter_mem hF₁ hF₂, G₁ ∩ G₂, Filter.inter_mem hG₁ hG₂, ?_⟩
      rintro p ⟨b, ⟨hF₁b, hF₂b⟩, ⟨hG₁b, hG₂b⟩⟩
      rw [sInter_insert]
      exact ⟨⟨b, hF₁b, hG₁b⟩, hsub ⟨b, hF₂b, hG₂b⟩⟩
  rcases hkey s ht_sub with ⟨F, hF, G, hG, hsub⟩
  exact ⟨F, hF, G, hG, hsub.trans ht_inter⟩

private lemma diag_subset_of_mem {A : Type} {δ : Set A → Set A → Prop} {g : Filter (A × A)}
    (hRefl : FcdReflexive δ) (hEq : fcdOfRld g = δ) {V : Set (A × A)} (hV : V ∈ g) :
    diag A ⊆ V := by
  rintro ⟨x, y⟩ hxy
  change x = y at hxy
  subst hxy
  have hd : δ {x} {x} := hRefl {x} {x} ⟨x, rfl, rfl⟩
  rw [← hEq] at hd
  rcases hd V hV with ⟨⟨a, b⟩, ⟨ha, hb⟩, hVab⟩
  simp only [mem_singleton_iff] at ha hb
  subst ha
  subst hb
  exact hVab

private lemma rldInv_eq_self {A : Type} {δ : Set A → Set A → Prop} {g : Filter (A × A)}
    (hRefl : FcdReflexive δ) (hEq : fcdOfRld g = δ) (hGGinv : rldComp g (rldInv g) ≤ g) :
    rldInv g = g := by
  have hle : rldInv g ≤ g := by
    intro V hV
    rcases mem_rldComp_imp (hGGinv hV) with ⟨F, hF, G, hG, hsub⟩
    refine Filter.mem_of_superset hF ?_
    rintro ⟨a, b⟩ hab
    exact hsub ⟨b, hab, diag_subset_of_mem hRefl hEq hG rfl⟩
  refine le_antisymm hle ?_
  have hmap : Filter.map Prod.swap (rldInv g) ≤ Filter.map Prod.swap g :=
    Filter.map_mono hle
  rw [rldInv, Filter.map_map] at hmap
  have hswap : (Prod.swap ∘ Prod.swap : A × A → A × A) = id := funext fun ⟨_, _⟩ => rfl
  rwa [hswap, Filter.map_id] at hmap

private lemma exists_symm_comp_subset {A : Type} {δ : Set A → Set A → Prop} {g : Filter (A × A)}
    (hRefl : FcdReflexive δ) (hEq : fcdOfRld g = δ) (hGGinv : rldComp g (rldInv g) ≤ g)
    {V : Set (A × A)} (hV : V ∈ g) :
    ∃ U ∈ g, (∀ a b, (a, b) ∈ U → (b, a) ∈ U) ∧ relComp U U ⊆ V := by
  have hsym : rldInv g = g := rldInv_eq_self hRefl hEq hGGinv
  have htrans : rldComp g g ≤ g := by rwa [hsym] at hGGinv
  rcases mem_rldComp_imp (htrans hV) with ⟨F, hF, G, hG, hsub⟩
  let S : Set (A × A) := F ∩ G
  have hS : S ∈ g := Filter.inter_mem hF hG
  have hS_inv : Prod.swap ⁻¹' S ∈ g := by
    have : S ∈ rldInv g := by rwa [hsym]
    exact this
  refine ⟨S ∩ Prod.swap ⁻¹' S, Filter.inter_mem hS hS_inv, ?_, ?_⟩
  · intro a b hab
    exact ⟨hab.2, hab.1⟩
  · rintro p ⟨b, hp1, hp2⟩
    exact hsub ⟨b, hp1.1.1, hp2.1.2⟩

private lemma ball_mem_ultrafilter {A : Type} {δ : Set A → Set A → Prop} {g : Filter (A × A)}
    (hEq : fcdOfRld g = δ) {u : Ultrafilter A} {x : A}
    (hx : ∀ X ∈ u, δ X {x}) {W : Set (A × A)} (hW : W ∈ g)
    (hW_sym : ∀ a b, (a, b) ∈ W → (b, a) ∈ W) :
    {y | (x, y) ∈ W} ∈ u := by
  by_contra hnot
  have hc : {y | (x, y) ∈ W}ᶜ ∈ u := (Ultrafilter.compl_mem_iff_notMem).mpr hnot
  have hd : δ {y | (x, y) ∈ W}ᶜ {x} := hx _ hc
  rw [← hEq] at hd
  rcases hd W hW with ⟨⟨a, b⟩, ⟨ha, hb⟩, hWab⟩
  simp only [mem_singleton_iff] at hb
  subst hb
  exact ha (hW_sym a b hWab)

private lemma map_fst_eq_map_snd_of_diag {A : Type} {a : Ultrafilter (A × A)}
    (hdiag : diag A ∈ a) :
    Filter.map Prod.fst (a : Filter (A × A)) = Filter.map Prod.snd (a : Filter (A × A)) := by
  ext S
  simp only [Filter.mem_map]
  constructor <;> intro hS
  · refine Filter.mem_of_superset (Filter.inter_mem hS hdiag) ?_
    rintro ⟨x, y⟩ ⟨hx, hxy⟩
    change x = y at hxy
    simp only [mem_preimage] at hx ⊢
    rwa [← hxy]
  · refine Filter.mem_of_superset (Filter.inter_mem hS hdiag) ?_
    rintro ⟨x, y⟩ ⟨hy, hxy⟩
    change x = y at hxy
    simp only [mem_preimage] at hy ⊢
    rwa [hxy]

private lemma conjecture2 {A : Type} {δ : Set A → Set A → Prop} {g : Filter (A × A)}
    (hFcd : IsFuncoid δ) (hT1 : T1Separable δ) (hComp : Compact δ)
    (hRefl : FcdReflexive δ) (hSym : FcdSymmetric δ)
    (hEq : fcdOfRld g = δ) (hGGinv : rldComp g (rldInv g) ≤ g) :
    g = diagImage δ := by
  refine le_antisymm ?_ ?_
  · -- Direction 2: g ≤ diagImage δ
    rw [diagImage, Filter.le_generate_iff]
    intro T hT
    change ¬ prodRel δ (diag A) Tᶜ at hT
    by_contra hTnot
    have hne : g ⊓ Filter.principal Tᶜ ≠ ⊥ := by
      intro hbot
      rw [Filter.inf_principal_eq_bot] at hbot
      exact hTnot (by simpa using hbot)
    have : (g ⊓ Filter.principal Tᶜ).NeBot := ⟨hne⟩
    rcases Ultrafilter.exists_le (g ⊓ Filter.principal Tᶜ) with ⟨b, hb⟩
    have hbg : (b : Filter (A × A)) ≤ g := hb.trans inf_le_left
    have hTc : Tᶜ ∈ b := (hb.trans inf_le_right) (Filter.mem_principal_self Tᶜ)
    let u₁ : Ultrafilter A := Ultrafilter.map Prod.fst b
    let u₂ : Ultrafilter A := Ultrafilter.map Prod.snd b
    rcases ultrafilter_limit_of_directlyCompact hFcd hComp.1 hRefl u₁ with ⟨x₁, hx₁⟩
    rcases ultrafilter_limit_of_directlyCompact hFcd hComp.1 hRefl u₂ with ⟨x₂, hx₂⟩
    have hx_eq : x₁ = x₂ := by
      apply hT1
      rw [← hEq]
      intro V hV
      rcases exists_symm_comp_subset hRefl hEq hGGinv hV with ⟨U, hU, _, hUU⟩
      rcases exists_symm_comp_subset hRefl hEq hGGinv hU with ⟨W, hW, hW_sym, hWW⟩
      have hB₁ : {y | (x₁, y) ∈ W} ∈ u₁ := ball_mem_ultrafilter hEq hx₁ hW hW_sym
      have hB₂ : {y | (x₂, y) ∈ W} ∈ u₂ := ball_mem_ultrafilter hEq hx₂ hW hW_sym
      have hprod : ({y | (x₁, y) ∈ W} ×ˢ {y | (x₂, y) ∈ W}) ∈ b := by
        have h1 : Prod.fst ⁻¹' {y | (x₁, y) ∈ W} ∈ b := hB₁
        have h2 : Prod.snd ⁻¹' {y | (x₂, y) ∈ W} ∈ b := hB₂
        exact Filter.inter_mem h1 h2
      have hWb : W ∈ b := hbg hW
      rcases b.nonempty_of_mem (Filter.inter_mem hprod hWb) with ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, hy₁₂⟩
      refine ⟨(x₁, x₂), ⟨rfl, rfl⟩, ?_⟩
      have h12 : (x₁, y₂) ∈ U := hWW ⟨y₁, hy₁, hy₁₂⟩
      have h2x : (y₂, x₂) ∈ U := hWW ⟨y₂, diag_subset_of_mem hRefl hEq hW rfl, hW_sym x₂ y₂ hy₂⟩
      exact hUU ⟨y₂, h12, h2x⟩
    subst hx_eq
    apply hT
    refine ⟨pure (x₁, x₁), b, rfl, hTc, ?_, ?_⟩
    · intro X hX Y hY
      have hY' : δ Y {x₁} := hx₁ Y hY
      rw [hSym] at hY'
      exact fcd_mono hFcd (singleton_subset_iff.mpr hX) Subset.rfl hY'
    · intro X hX Y hY
      have hY' : δ Y {x₁} := hx₂ Y hY
      rw [hSym] at hY'
      exact fcd_mono hFcd (singleton_subset_iff.mpr hX) Subset.rfl hY'
  · -- Direction 1: diagImage δ ≤ g
    intro V hV
    refine Filter.mem_generate_of_mem ?_
    rintro ⟨a, b, hdiag, hVc, hrel1, hrel2⟩
    rcases exists_symm_comp_subset hRefl hEq hGGinv hV with ⟨U, hU, hU_sym, hUU⟩
    rcases exists_symm_comp_subset hRefl hEq hGGinv hU with ⟨W, hW, hW_sym, hWW⟩
    let u : Ultrafilter A := Ultrafilter.map Prod.fst a
    let u₁ : Ultrafilter A := Ultrafilter.map Prod.fst b
    let u₂ : Ultrafilter A := Ultrafilter.map Prod.snd b
    have hu_snd : Filter.map Prod.snd (a : Filter (A × A)) = (u : Filter A) :=
      (map_fst_eq_map_snd_of_diag hdiag).symm
    rcases ultrafilter_limit_of_directlyCompact hFcd hComp.1 hRefl u with ⟨x, hx⟩
    have hBW : {y | (x, y) ∈ W} ∈ u := ball_mem_ultrafilter hEq hx hW hW_sym
    have hBU₁ : {y | (x, y) ∈ U} ∈ u₁ := by
      by_contra hnot
      have hc : {y | (x, y) ∈ U}ᶜ ∈ u₁ := (Ultrafilter.compl_mem_iff_notMem).mpr hnot
      have hd : δ {y | (x, y) ∈ W} {y | (x, y) ∈ U}ᶜ := hrel1 _ hBW _ hc
      rw [← hEq] at hd
      rcases hd W hW with ⟨⟨z, y⟩, ⟨hz, hy⟩, hWzy⟩
      exact hy (hWW ⟨z, hz, hWzy⟩)
    have hBU₂ : {y | (x, y) ∈ U} ∈ u₂ := by
      by_contra hnot
      have hc : {y | (x, y) ∈ U}ᶜ ∈ u₂ := (Ultrafilter.compl_mem_iff_notMem).mpr hnot
      have hBW' : {y | (x, y) ∈ W} ∈ Filter.map Prod.snd (a : Filter (A × A)) := by
        rw [hu_snd]; exact hBW
      have hd : δ {y | (x, y) ∈ W} {y | (x, y) ∈ U}ᶜ := hrel2 _ hBW' _ hc
      rw [← hEq] at hd
      rcases hd W hW with ⟨⟨z, y⟩, ⟨hz, hy⟩, hWzy⟩
      exact hy (hWW ⟨z, hz, hWzy⟩)
    have hVb : V ∈ b := by
      have hprod : ({y | (x, y) ∈ U} ×ˢ {y | (x, y) ∈ U}) ∈ b :=
        Filter.inter_mem hBU₁ hBU₂
      refine Filter.mem_of_superset hprod ?_
      rintro ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩
      exact hUU ⟨x, hU_sym x y₁ hy₁, hy₂⟩
    have hempty : (∅ : Set (A × A)) ∈ b := by
      simpa using Filter.inter_mem hVb hVc
    exact b.empty_notMem hempty

end OMA_opg_compact_funcoids_Proof

open OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids OMA_opg_compact_funcoids_Proof

theorem OMA.solution :
    type_of% @OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids.main := by
  refine ⟨?_, ?_⟩
  · -- Conjecture 1 follows from Conjecture 2
    intro A δ g hFcd hT1 hComp hReflG hSymG hTransG hEq
    have hRefl : FcdReflexive δ := by
      intro X Y ⟨x, hxX, hxY⟩
      rw [← hEq]
      intro V hV
      exact ⟨(x, x), ⟨hxX, hxY⟩, hReflG hV rfl⟩
    have hSym : FcdSymmetric δ := by
      intro X Y
      rw [← hEq]
      constructor <;> intro h V hV
      · have hV' : Prod.swap ⁻¹' V ∈ g := by
          have : V ∈ rldInv g := by rwa [hSymG]
          exact this
        rcases h (Prod.swap ⁻¹' V) hV' with ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
        exact ⟨(b, a), ⟨hb, ha⟩, hab⟩
      · have hV' : Prod.swap ⁻¹' V ∈ g := by
          have : V ∈ rldInv g := by rwa [hSymG]
          exact this
        rcases h (Prod.swap ⁻¹' V) hV' with ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩
        exact ⟨(b, a), ⟨hb, ha⟩, hab⟩
    have hGGinv : rldComp g (rldInv g) ≤ g := by rwa [hSymG]
    exact conjecture2 hFcd hT1 hComp hRefl hSym hEq hGGinv
  · -- Conjecture 2
    intro A δ g hFcd hT1 hComp hRefl hSym hEq hGGinv
    exact conjecture2 hFcd hT1 hComp hRefl hSym hEq hGGinv
