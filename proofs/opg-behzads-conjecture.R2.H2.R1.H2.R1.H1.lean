import OMAReductions.R_opg_behzads_conjecture_R2_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `opg-behzads-conjecture.R2.H2.R1.H2.R1.H1`

We prove the bridge combining the Behzad–Chartrand–Cooper cyclic total coloring for small graphs
(`n ≤ D + 1`) with connected-component decomposition and `Fin n` transport:
1. `mod_add_cancel` and `mod_two_mul_cancel`: elementary modular cancellation mod any odd `m`.
2. `cyclic_total_coloring`: every simple graph on `Fin n` with `n ≤ D + 1` admits a valid total
   coloring in `Fin (D + 2)` via `cv i = (2 * i) % m` and `ce s(i, j) = (i + j) % m`, where
   `m = if Even n then n + 1 else n` is odd with `n ≤ m ≤ D + 2`.
3. `pullback_total_coloring`: pulling back a total coloring along a graph equivalence `e : W ≃ Fin n`.
4. Connected-component assembly: each `C : G.ConnectedComponent` is connected with
   `C.toSimpleGraph.maxDegree ≤ G.maxDegree`, so `cyclic_total_coloring` (when `|C| ≤ D + 1`) or
   the `H2` hypothesis (when `D + 2 ≤ |C|`) colors `C.toSimpleGraph`, and gluing component
   colorings produces a valid total coloring of `G`.
-/

private lemma mod_add_cancel {m a b c : ℕ} (ha : a < m) (hb : b < m)
    (h : (c + a) % m = (c + b) % m) : a = b := by
  by_contra hne
  have h1 := Nat.div_add_mod (c + a) m
  have h2 := Nat.div_add_mod (c + b) m
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq : (c + a) / m < (c + b) / m := by nlinarith
    have hq1 : (c + a) / m + 1 ≤ (c + b) / m := hq
    nlinarith
  · have hq : (c + b) / m < (c + a) / m := by nlinarith
    have hq1 : (c + b) / m + 1 ≤ (c + a) / m := hq
    nlinarith

private lemma mod_two_mul_cancel {m a b : ℕ} (hm : Odd m) (ha : a < m) (hb : b < m)
    (h : (2 * a) % m = (2 * b) % m) : a = b := by
  by_contra hne
  obtain ⟨t, rfl⟩ := hm
  have h1 := Nat.div_add_mod (2 * a) (2 * t + 1)
  have h2 := Nat.div_add_mod (2 * b) (2 * t + 1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hq_gt : (2 * a) / (2 * t + 1) < (2 * b) / (2 * t + 1) := by nlinarith
    have hq_lt : (2 * b) / (2 * t + 1) < (2 * a) / (2 * t + 1) + 2 := by nlinarith
    have hq_eq : (2 * b) / (2 * t + 1) = (2 * a) / (2 * t + 1) + 1 := by omega
    rw [hq_eq] at h2
    have hodd : 2 * b = 2 * a + (2 * t + 1) := by nlinarith
    omega
  · have hq_gt : (2 * b) / (2 * t + 1) < (2 * a) / (2 * t + 1) := by nlinarith
    have hq_lt : (2 * a) / (2 * t + 1) < (2 * b) / (2 * t + 1) + 2 := by nlinarith
    have hq_eq : (2 * a) / (2 * t + 1) = (2 * b) / (2 * t + 1) + 1 := by omega
    rw [hq_eq] at h1
    have hodd : 2 * a = 2 * b + (2 * t + 1) := by nlinarith
    omega

private lemma cyclic_total_coloring {n D : ℕ} (G : SimpleGraph (Fin n)) (hn : n ≤ D + 1) :
    ∃ (cv : Fin n → Fin (D + 2)) (ce : G.edgeSet → Fin (D + 2)),
      OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce := by
  let m : ℕ := if Even n then n + 1 else n
  have hm_odd : Odd m := by
    dsimp only [m]
    by_cases he : Even n
    · rw [if_pos he]
      exact he.add_one
    · rw [if_neg he]
      exact Nat.not_even_iff_odd.mp he
  have hm_pos : 0 < m := by
    obtain ⟨t, ht⟩ := hm_odd
    omega
  have hn_le_m : n ≤ m := by
    dsimp only [m]
    by_cases he : Even n
    · rw [if_pos he]; omega
    · rw [if_neg he]
  have hm_le : m ≤ D + 2 := by
    dsimp only [m]
    by_cases he : Even n
    · rw [if_pos he]; omega
    · rw [if_neg he]; omega
  let cv : Fin n → Fin (D + 2) := fun i =>
    Fin.castLE hm_le ⟨(2 * i.val) % m, Nat.mod_lt _ hm_pos⟩
  let ce_sym : Sym2 (Fin n) → Fin (D + 2) :=
    Sym2.lift ⟨fun i j => Fin.castLE hm_le ⟨(i.val + j.val) % m, Nat.mod_lt _ hm_pos⟩,
      fun i j => by
        apply Fin.ext
        simp only [Fin.val_castLE]
        rw [add_comm]⟩
  let ce : G.edgeSet → Fin (D + 2) := fun e => ce_sym e.1
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj heq
    have huv : u ≠ v := G.ne_of_adj hadj
    have hval := congrArg Fin.val heq
    simp only [cv, Fin.val_castLE] at hval
    have hveq : u.val = v.val :=
      mod_two_mul_cancel hm_odd (lt_of_lt_of_le u.isLt hn_le_m)
        (lt_of_lt_of_le v.isLt hn_le_m) hval
    exact huv (Fin.ext hveq)
  · intro e f hef ⟨v, hve, hvf⟩ heq
    obtain ⟨u, hue⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨w, hwf⟩ := Sym2.mem_iff_exists.mp hvf
    have huw : u ≠ w := by
      intro h
      apply hef
      apply Subtype.ext
      rw [hue, hwf, h]
    have hval := congrArg Fin.val heq
    simp only [ce, ce_sym, hue, hwf, Sym2.lift_mk, Fin.val_castLE] at hval
    have hveq : u.val = w.val :=
      mod_add_cancel (lt_of_lt_of_le u.isLt hn_le_m) (lt_of_lt_of_le w.isLt hn_le_m) hval
    exact huw (Fin.ext hveq)
  · intro e v hve heq
    obtain ⟨u, hue⟩ := Sym2.mem_iff_exists.mp hve
    have hadj : G.Adj v u := by
      have hmem : s(v, u) ∈ G.edgeSet := by
        rw [← hue]
        exact e.2
      rwa [SimpleGraph.mem_edgeSet] at hmem
    have hvu : v ≠ u := G.ne_of_adj hadj
    have hval := congrArg Fin.val heq
    simp only [ce, ce_sym, cv, hue, Sym2.lift_mk, Fin.val_castLE] at hval
    have h2v : 2 * v.val = v.val + v.val := by omega
    rw [h2v] at hval
    have hveq : u.val = v.val :=
      mod_add_cancel (lt_of_lt_of_le u.isLt hn_le_m) (lt_of_lt_of_le v.isLt hn_le_m) hval
    exact hvu (Fin.ext hveq.symm)

private lemma pullback_total_coloring {W : Type} {n D : ℕ}
    (H : SimpleGraph W) (G' : SimpleGraph (Fin n)) (e : W ≃ Fin n)
    (hadj_iff : ∀ u v : W, H.Adj u v ↔ G'.Adj (e u) (e v))
    (cv' : Fin n → Fin (D + 2)) (ce' : G'.edgeSet → Fin (D + 2))
    (hcol : OMA.S_opg_behzads_conjecture.IsTotalColoring G' cv' ce') :
    ∃ (cv : W → Fin (D + 2)) (ce : H.edgeSet → Fin (D + 2)),
      OMA.S_opg_behzads_conjecture.IsTotalColoring H cv ce := by
  have hmap_mem : ∀ edge : Sym2 W, edge ∈ H.edgeSet → Sym2.map e edge ∈ G'.edgeSet := by
    intro edge
    refine Sym2.ind (fun u v h => ?_) edge
    rw [SimpleGraph.mem_edgeSet] at h
    rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
    exact (hadj_iff u v).mp h
  let cv : W → Fin (D + 2) := fun v => cv' (e v)
  let ce : H.edgeSet → Fin (D + 2) := fun edge => ce' ⟨Sym2.map e edge.1, hmap_mem edge.1 edge.2⟩
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj
    exact hcol.1 (e u) (e v) ((hadj_iff u v).mp hadj)
  · intro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    have hne' : (⟨Sym2.map e e₁.1, hmap_mem e₁.1 e₁.2⟩ : G'.edgeSet) ≠
        ⟨Sym2.map e e₂.1, hmap_mem e₂.1 e₂.2⟩ := by
      intro heq
      apply hne
      apply Subtype.ext
      exact Sym2.map.injective e.injective (congrArg Subtype.val heq)
    have hv₁' : e v ∈ Sym2.map e e₁.1 := Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩
    have hv₂' : e v ∈ Sym2.map e e₂.1 := Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩
    exact hcol.2.1 _ _ hne' ⟨e v, hv₁', hv₂'⟩
  · intro edge v hv
    have hv' : e v ∈ Sym2.map e edge.1 := Sym2.mem_map.mpr ⟨v, hv, rfl⟩
    exact hcol.2.2 ⟨Sym2.map e edge.1, hmap_mem edge.1 edge.2⟩ (e v) hv'

theorem OMA.solution : OMA.R_opg_behzads_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro hconn V _ G _ hΔ
  classical
  let D : ℕ := G.maxDegree
  have hcomp_col : ∀ C : G.ConnectedComponent,
      ∃ (cv : C → Fin (D + 2)) (ce : C.toSimpleGraph.edgeSet → Fin (D + 2)),
        OMA.S_opg_behzads_conjecture.IsTotalColoring C.toSimpleGraph cv ce := by
    intro C
    let n : ℕ := Fintype.card C
    let eC : C ≃ Fin n := Fintype.equivFin C
    let G' : SimpleGraph (Fin n) := C.toSimpleGraph.comap eC.symm
    have hadj_iff : ∀ u v : C, C.toSimpleGraph.Adj u v ↔ G'.Adj (eC u) (eC v) := by
      intro u v
      simp only [G', SimpleGraph.comap_adj, Equiv.symm_apply_apply]
    by_cases hsmall : n ≤ D + 1
    · obtain ⟨cv', ce', hcol'⟩ := cyclic_total_coloring G' hsmall
      exact pullback_total_coloring C.toSimpleGraph G' eC hadj_iff cv' ce' hcol'
    · have hlarge : D + 2 ≤ n := by omega
      have hG'_conn : G'.Connected := by
        let iso : C.toSimpleGraph ≃g G' :=
          { toEquiv := eC
            map_rel_iff' := by
              intro a b
              exact (hadj_iff a b).symm }
        exact iso.connected_iff.mp C.connected_toSimpleGraph
      have hG'_deg : G'.maxDegree ≤ D := by
        apply SimpleGraph.maxDegree_le_of_forall_degree_le
        intro i
        have hle_C : G'.degree i ≤ C.toSimpleGraph.degree (eC.symm i) := by
          rw [← G'.card_neighborFinset_eq_degree, ← C.toSimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn (fun j => eC.symm j) ?_ ?_
          · intro j hj
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hj ⊢
            exact hj
          · intro a _ b _ hab
            exact eC.symm.injective hab
        have hle_G : C.toSimpleGraph.degree (eC.symm i) ≤ G.degree (eC.symm i).val := by
          rw [← C.toSimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
          refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
          · intro w hw
            rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢
            exact hw
          · intro a _ b _ hab
            exact Subtype.ext hab
        exact le_trans hle_C (le_trans hle_G (G.degree_le_maxDegree (eC.symm i).val))
      obtain ⟨cv', ce', hcol'⟩ := hconn n D G' hG'_conn hΔ hG'_deg hlarge
      exact pullback_total_coloring C.toSimpleGraph G' eC hadj_iff cv' ce' hcol'
  choose cvC ceC hcolC using hcomp_col
  have hedge_comp_ex : ∀ e : G.edgeSet,
      ∃ C : G.ConnectedComponent, ∀ v : V, v ∈ (e : Sym2 V) → v ∈ C.supp := by
    intro e
    rcases e with ⟨edge, hedge⟩
    revert hedge
    refine Sym2.ind (fun u w hadj => ?_) edge
    refine ⟨G.connectedComponentMk u, fun v hv => ?_⟩
    rw [SimpleGraph.mem_edgeSet] at hadj
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · rfl
    · exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
  let edgeComp : G.edgeSet → G.ConnectedComponent := fun e => Classical.choose (hedge_comp_ex e)
  have hedgeComp_spec : ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → v ∈ (edgeComp e).supp :=
    fun e => Classical.choose_spec (hedge_comp_ex e)
  have hedgeComp_eq : ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) →
      G.connectedComponentMk v = edgeComp e :=
    fun e v hv => (SimpleGraph.ConnectedComponent.mem_supp_iff (edgeComp e) v).mp
      (hedgeComp_spec e v hv)
  let projC : (C : G.ConnectedComponent) → V → C := fun C v =>
    if hv : v ∈ C.supp then ⟨v, hv⟩ else Classical.choice C.nonempty_supp.to_subtype
  have hprojC_val : ∀ (C : G.ConnectedComponent) (v : V) (hv : v ∈ C.supp),
      projC C v = ⟨v, hv⟩ := fun C v hv => dif_pos hv
  have hlift_mem : ∀ e : G.edgeSet,
      Sym2.map (projC (edgeComp e)) e.1 ∈ (edgeComp e).toSimpleGraph.edgeSet := by
    intro e
    have hspec := hedgeComp_spec e
    rcases e with ⟨edge, hedge⟩
    revert hedge hspec
    refine Sym2.ind (fun u w hadj hspec => ?_) edge
    have hu : u ∈ (edgeComp ⟨s(u, w), hadj⟩).supp := hspec u (Sym2.mem_iff.mpr (Or.inl rfl))
    have hw : w ∈ (edgeComp ⟨s(u, w), hadj⟩).supp := hspec w (Sym2.mem_iff.mpr (Or.inr rfl))
    rw [SimpleGraph.mem_edgeSet] at hadj
    change s(projC _ u, projC _ w) ∈ _
    rw [hprojC_val _ u hu, hprojC_val _ w hw, SimpleGraph.mem_edgeSet]
    exact hadj
  have hlift_unmap : ∀ e : G.edgeSet,
      Sym2.map Subtype.val (Sym2.map (projC (edgeComp e)) e.1) = e.1 := by
    intro e
    have hspec := hedgeComp_spec e
    rcases e with ⟨edge, hedge⟩
    revert hedge hspec
    refine Sym2.ind (fun u w hadj hspec => ?_) edge
    have hu : u ∈ (edgeComp ⟨s(u, w), hadj⟩).supp := hspec u (Sym2.mem_iff.mpr (Or.inl rfl))
    have hw : w ∈ (edgeComp ⟨s(u, w), hadj⟩).supp := hspec w (Sym2.mem_iff.mpr (Or.inr rfl))
    change s((projC _ u).val, (projC _ w).val) = s(u, w)
    rw [hprojC_val _ u hu, hprojC_val _ w hw]
  let cv : V → Fin (D + 2) := fun v => cvC (G.connectedComponentMk v) ⟨v, rfl⟩
  let ce : G.edgeSet → Fin (D + 2) := fun e =>
    ceC (edgeComp e) ⟨Sym2.map (projC (edgeComp e)) e.1, hlift_mem e⟩
  have hcv_congr : ∀ {C₁ C₂ : G.ConnectedComponent} (hEq : C₁ = C₂)
      (v : V) (hv₁ : v ∈ C₁.supp) (hv₂ : v ∈ C₂.supp),
      cvC C₁ ⟨v, hv₁⟩ = cvC C₂ ⟨v, hv₂⟩ := by
    intro C₁ C₂ hEq v hv₁ hv₂
    subst hEq
    rfl
  have hce_congr : ∀ {C₁ C₂ : G.ConnectedComponent} (hEq : C₁ = C₂)
      (s : Sym2 V) (hs₁ : Sym2.map (projC C₁) s ∈ C₁.toSimpleGraph.edgeSet)
      (hs₂ : Sym2.map (projC C₂) s ∈ C₂.toSimpleGraph.edgeSet),
      ceC C₁ ⟨Sym2.map (projC C₁) s, hs₁⟩ = ceC C₂ ⟨Sym2.map (projC C₂) s, hs₂⟩ := by
    intro C₁ C₂ hEq s hs₁ hs₂
    subst hEq
    rfl
  refine ⟨cv, ce, ?_, ?_, ?_⟩
  · intro u v hadj
    have hC : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
    dsimp only [cv]
    have hstep : cvC (G.connectedComponentMk v) ⟨v, rfl⟩ =
        cvC (G.connectedComponentMk u) ⟨v, hC.symm⟩ :=
      hcv_congr hC.symm v rfl hC.symm
    rw [hstep]
    exact (hcolC (G.connectedComponentMk u)).1 ⟨u, rfl⟩ ⟨v, hC.symm⟩ hadj
  · intro e f hef ⟨v, hve, hvf⟩
    have hCe : G.connectedComponentMk v = edgeComp e := hedgeComp_eq e v hve
    have hCf : G.connectedComponentMk v = edgeComp f := hedgeComp_eq f v hvf
    have hCef : edgeComp e = edgeComp f := hCe.symm.trans hCf
    let C := edgeComp e
    have hmem_fC : Sym2.map (projC C) f.1 ∈ C.toSimpleGraph.edgeSet :=
      (fun {C₁ C₂ : G.ConnectedComponent} (hEq : C₁ = C₂)
        (h : Sym2.map (projC C₁) f.1 ∈ C₁.toSimpleGraph.edgeSet) =>
          (by subst hEq; exact h : Sym2.map (projC C₂) f.1 ∈ C₂.toSimpleGraph.edgeSet))
        hCef.symm (hlift_mem f)
    have hce_f : ce f = ceC C ⟨Sym2.map (projC C) f.1, hmem_fC⟩ :=
      hce_congr hCef.symm f.1 (hlift_mem f) hmem_fC
    rw [hce_f]
    have hneC : (⟨Sym2.map (projC C) e.1, hlift_mem e⟩ : C.toSimpleGraph.edgeSet) ≠
        ⟨Sym2.map (projC C) f.1, hmem_fC⟩ := by
      intro heq
      apply hef
      apply Subtype.ext
      have hval := congrArg (fun x : C.toSimpleGraph.edgeSet => Sym2.map Subtype.val x.1) heq
      have huf : Sym2.map Subtype.val (Sym2.map (projC C) f.1) = f.1 :=
        (fun {C₁ C₂ : G.ConnectedComponent} (hEq : C₁ = C₂)
          (h : Sym2.map Subtype.val (Sym2.map (projC C₁) f.1) = f.1) =>
            (by subst hEq; exact h : Sym2.map Subtype.val (Sym2.map (projC C₂) f.1) = f.1))
          hCef.symm (hlift_unmap f)
      rw [hlift_unmap e, huf] at hval
      exact hval
    have hvC : v ∈ C.supp := hedgeComp_spec e v hve
    have hv_eC : (⟨v, hvC⟩ : C) ∈ Sym2.map (projC C) e.1 :=
      Sym2.mem_map.mpr ⟨v, hve, hprojC_val C v hvC⟩
    have hv_fC : (⟨v, hvC⟩ : C) ∈ Sym2.map (projC C) f.1 :=
      Sym2.mem_map.mpr ⟨v, hvf, hprojC_val C v hvC⟩
    exact (hcolC C).2.1 _ _ hneC ⟨⟨v, hvC⟩, hv_eC, hv_fC⟩
  · intro e v hve
    have hC : G.connectedComponentMk v = edgeComp e := hedgeComp_eq e v hve
    have hvC : v ∈ (edgeComp e).supp := hedgeComp_spec e v hve
    dsimp only [cv, ce]
    have hcv_eq : cvC (G.connectedComponentMk v) ⟨v, rfl⟩ = cvC (edgeComp e) ⟨v, hvC⟩ :=
      hcv_congr hC v rfl hvC
    rw [hcv_eq]
    have hv_eC : (⟨v, hvC⟩ : edgeComp e) ∈ Sym2.map (projC (edgeComp e)) e.1 :=
      Sym2.mem_map.mpr ⟨v, hve, hprojC_val (edgeComp e) v hvC⟩
    exact (hcolC (edgeComp e)).2.2 ⟨Sym2.map (projC (edgeComp e)) e.1, hlift_mem e⟩ ⟨v, hvC⟩ hv_eC
