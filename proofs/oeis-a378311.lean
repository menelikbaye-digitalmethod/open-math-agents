import OMAStatements.S_oeis_a378311

open OMA.S_oeis_a378311

/-!
# Proof of OEIS A378311: cyclic edge cuts of the n-prism vs the n-Moebius ladder

For `n ≥ 3`, we transport `prism n` and `moebius n` to graphs `Gp n` and `Gm n` on
`Fin n × Fin 2` whose `3 * n` edges are indexed by `Fin n × Fin 3`.
- Removing all `n` rungs (`allRungs ⊆ A`) yields `1` cyclic cut in `Gp n` (`A = allRungs`)
  and `0` in `Gm n`.
- When at least one rung survives (`¬ allRungs ⊆ A`), let `k₀` be the least surviving rung index.
  Flipping horizontal edges and vertices on columns `< k₀` defines an involution pairing
  cuts of `Gp n` with cuts of `Gm n` while preserving connected-component vertex counts and
  edge counts, hence preserving acyclicity via `SimpleGraph.isTree_iff_connected_and_card`.
-/

section Helpers

private lemma mem_image_sym2_iff {α β : Type*} (e : α ≃ β) (s : Set (Sym2 α))
    (x : Sym2 α) : Sym2.map e x ∈ Sym2.map e '' s ↔ x ∈ s := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h : y = x := by
      simpa [Sym2.map_map] using congrArg (Sym2.map e.symm) hyx
    exact h ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

private def deleteEdgesIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (F : Set (Sym2 V₁)) :
    (G₁.deleteEdges F) ≃g (G₂.deleteEdges (Sym2.map e '' F)) where
  toEquiv := e.toEquiv
  map_rel_iff' {u v} := by
    rw [SimpleGraph.deleteEdges_adj, SimpleGraph.deleteEdges_adj]
    refine and_congr ?_ (not_congr ?_)
    · exact e.map_rel_iff
    · exact mem_image_sym2_iff e.toEquiv F s(u, v)

private def ccEquiv {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) : H₁.ConnectedComponent ≃ H₂.ConnectedComponent where
  toFun := SimpleGraph.ConnectedComponent.map e.toHom
  invFun := SimpleGraph.ConnectedComponent.map e.symm.toHom
  left_inv C := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ v => simp [SimpleGraph.ConnectedComponent.map_mk]
  right_inv C := by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ v => simp [SimpleGraph.ConnectedComponent.map_mk]

private def induceCompIso {V₁ V₂ : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (e : H₁ ≃g H₂) (C : H₁.ConnectedComponent) :
    (H₁.induce C.supp) ≃g (H₂.induce (ccEquiv e C).supp) where
  toFun u := ⟨e u.1, by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ w =>
      have hu : u.1 ∈ (H₁.connectedComponentMk w).supp := u.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu ⊢
      simp only [ccEquiv, Equiv.coe_fn_mk, SimpleGraph.ConnectedComponent.map_mk]
      exact congrArg (SimpleGraph.ConnectedComponent.map e.toHom) hu⟩
  invFun v := ⟨e.symm v.1, by
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ w =>
      have hv : v.1 ∈ (ccEquiv e (H₁.connectedComponentMk w)).supp := v.2
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hv ⊢
      simp only [ccEquiv, Equiv.coe_fn_mk, SimpleGraph.ConnectedComponent.map_mk] at hv
      have := congrArg (SimpleGraph.ConnectedComponent.map e.symm.toHom) hv
      simpa [SimpleGraph.ConnectedComponent.map_mk] using this⟩
  left_inv u := Subtype.ext (e.left_inv u.1)
  right_inv v := Subtype.ext (e.right_inv v.1)
  map_rel_iff' := e.map_rel_iff

private lemma cyclicCutCount_congr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : cyclicCutCount G₁ = cyclicCutCount G₂ := by
  unfold cyclicCutCount
  refine Set.ncard_congr (fun F _ => Sym2.map e '' F) ?_ ?_ ?_
  · rintro F ⟨hF, hcyc⟩
    refine ⟨?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      have hx' := hF hx
      induction x using Sym2.ind with | _ a b =>
        simpa [SimpleGraph.mem_edgeSet] using e.map_rel_iff.mpr hx'
    · have hcard : {C : (G₁.deleteEdges F).ConnectedComponent |
            ¬(SimpleGraph.induce C.supp (G₁.deleteEdges F)).IsAcyclic}.ncard =
          {C : (G₂.deleteEdges (Sym2.map e '' F)).ConnectedComponent |
            ¬(SimpleGraph.induce C.supp (G₂.deleteEdges (Sym2.map e '' F))).IsAcyclic}.ncard := by
        refine Set.ncard_congr (fun C _ => ccEquiv (deleteEdgesIso e F) C) ?_ ?_ ?_
        · intro C hC
          simp only [Set.mem_ofPred_eq] at hC ⊢
          rwa [← (induceCompIso (deleteEdgesIso e F) C).isAcyclic_iff]
        · intro C₁ C₂ _ _ h
          exact (ccEquiv (deleteEdgesIso e F)).injective h
        · intro C₂ hC₂
          refine ⟨(ccEquiv (deleteEdgesIso e F)).symm C₂, ?_, by simp⟩
          simp only [Set.mem_ofPred_eq] at hC₂ ⊢
          have hiso := induceCompIso (deleteEdgesIso e F) ((ccEquiv (deleteEdgesIso e F)).symm C₂)
          rw [Equiv.apply_symm_apply] at hiso
          exact (hiso.isAcyclic_iff).not.mpr hC₂
      rw [← hcard]
      exact hcyc
  · intro F₁ F₂ _ _ h
    ext x
    have h' : Sym2.map e.toEquiv '' F₁ = Sym2.map e.toEquiv '' F₂ := h
    rw [← mem_image_sym2_iff e.toEquiv F₁ x, h', mem_image_sym2_iff e.toEquiv F₂ x]
  · rintro F₂ ⟨hF₂, hcyc⟩
    refine ⟨Sym2.map e.symm '' F₂, ⟨?_, ?_⟩, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      have hx' := hF₂ hx
      induction x using Sym2.ind with | _ a b =>
        simpa [SimpleGraph.mem_edgeSet] using e.symm.map_rel_iff.mpr hx'
    · have himg : Sym2.map e '' (Sym2.map e.symm '' F₂) = F₂ := by
        ext y
        constructor
        · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hz
        · intro hy; exact ⟨Sym2.map e.symm y, ⟨y, hy, rfl⟩, by simp [Sym2.map_map]⟩
      have hiso := deleteEdgesIso e (Sym2.map e.symm '' F₂)
      rw [himg] at hiso
      have hcard : {C : (G₁.deleteEdges (Sym2.map e.symm '' F₂)).ConnectedComponent |
            ¬(SimpleGraph.induce C.supp (G₁.deleteEdges (Sym2.map e.symm '' F₂))).IsAcyclic}.ncard =
          {C : (G₂.deleteEdges F₂).ConnectedComponent |
            ¬(SimpleGraph.induce C.supp (G₂.deleteEdges F₂)).IsAcyclic}.ncard := by
        refine Set.ncard_congr (fun C _ => ccEquiv hiso C) ?_ ?_ ?_
        · intro C hC
          simp only [Set.mem_ofPred_eq] at hC ⊢
          rwa [← (induceCompIso hiso C).isAcyclic_iff]
        · intro C₁ C₂ _ _ h
          exact (ccEquiv hiso).injective h
        · intro C₂ hC₂
          refine ⟨(ccEquiv hiso).symm C₂, ?_, by simp⟩
          simp only [Set.mem_ofPred_eq] at hC₂ ⊢
          have hiso' := induceCompIso hiso ((ccEquiv hiso).symm C₂)
          rw [Equiv.apply_symm_apply] at hiso'
          exact hiso'.isAcyclic_iff.not.mpr hC₂
      rw [hcard]
      exact hcyc
    · ext y
      constructor
      · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩; simpa [Sym2.map_map] using hz
      · intro hy; exact ⟨Sym2.map e.symm y, ⟨y, hy, rfl⟩, by simp [Sym2.map_map]⟩

private lemma pathGraph_isAcyclic (m : ℕ) : (SimpleGraph.pathGraph m).IsAcyclic := by
  cases m with
  | zero =>
    intro v
    exact v.elim0
  | succ k =>
    classical
    have hcard : Nat.card (SimpleGraph.pathGraph (k + 1)).edgeSet = k := by
      rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      calc (SimpleGraph.pathGraph (k + 1)).edgeFinset.card
          = (Finset.univ : Finset (Fin k)).card := by
              refine Eq.symm (Finset.card_bij
                (fun (i : Fin k) _ => s((⟨i.1, by omega⟩ : Fin (k + 1)), ⟨i.1 + 1, by omega⟩))
                ?_ ?_ ?_)
              · intro i _
                rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]
                left; simp
              · intro a _ b _ hab
                rw [Sym2.eq_iff] at hab
                rcases hab with ⟨h1, _⟩ | ⟨h1, h2⟩
                · exact Fin.ext (by simpa [Fin.ext_iff] using h1)
                · simp [Fin.ext_iff] at h1 h2; omega
              · intro e he
                induction e using Sym2.ind with | _ u v =>
                  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
                    SimpleGraph.pathGraph_adj] at he
                  rcases he with huv | hvu
                  · refine ⟨⟨u.1, by omega⟩, Finset.mem_univ _, ?_⟩
                    rw [Sym2.eq_iff]; left; constructor <;> ext <;> simp [huv]
                  · refine ⟨⟨v.1, by omega⟩, Finset.mem_univ _, ?_⟩
                    rw [Sym2.eq_iff]; right; constructor <;> ext <;> simp [hvu]
        _ = k := Finset.card_fin k
    have htree : (SimpleGraph.pathGraph (k + 1)).IsTree := by
      rw [SimpleGraph.isTree_iff_connected_and_card]
      exact ⟨SimpleGraph.pathGraph_connected k, by rw [hcard, Nat.card_fin]⟩
    exact htree.isAcyclic

private lemma isAcyclic_of_path_embed {W : Type*} (H : SimpleGraph W) {m : ℕ}
    (f : W → Fin m) (hinj : Function.Injective f)
    (hadj : ∀ u v, H.Adj u v → (SimpleGraph.pathGraph m).Adj (f u) (f v)) :
    H.IsAcyclic :=
  (pathGraph_isAcyclic m).comap ⟨f, fun {u v} => hadj u v⟩ hinj

end Helpers

section Graphs

private def edgeP (n : ℕ) [NeZero n] : Fin n × Fin 3 → Sym2 (Fin n × Fin 2)
  | (i, 0) => s((i, 0), (i + 1, 0))
  | (i, 1) => s((i, 1), (i + 1, 1))
  | (i, 2) => s((i, 0), (i, 1))

private def edgeM (n : ℕ) [NeZero n] : Fin n × Fin 3 → Sym2 (Fin n × Fin 2)
  | (i, 0) => s((i, 0), (i + 1, if i.1 + 1 = n then 1 else 0))
  | (i, 1) => s((i, 1), (i + 1, if i.1 + 1 = n then 0 else 1))
  | (i, 2) => s((i, 0), (i, 1))

private def Gp (n : ℕ) [NeZero n] : SimpleGraph (Fin n × Fin 2) :=
  SimpleGraph.fromEdgeSet (Set.range (edgeP n))

private def Gm (n : ℕ) [NeZero n] : SimpleGraph (Fin n × Fin 2) :=
  SimpleGraph.fromEdgeSet (Set.range (edgeM n))

private lemma fin_add_one_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have h1 : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  simp only [Fin.val_add, h1] at hv
  by_cases hi : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hi' : i.1 + 1 = n := by have := i.2; omega
    rw [hi', Nat.mod_self] at hv; omega

private lemma fin_add_two_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    i + 1 + 1 ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  have h1 : (1 : Fin n).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  simp only [Fin.val_add, h1, Nat.mod_add_mod] at hv
  by_cases hi : i.1 + 2 < n
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hlt : i.1 + 2 - n < n := by have := i.2; omega
    have hmod : (i.1 + 2) % n = i.1 + 2 - n := by
      rw [Nat.mod_eq_sub_mod (by have := i.2; omega), Nat.mod_eq_of_lt hlt]
    rw [hmod] at hv; have := i.2; omega

private lemma edgeP_not_isDiag {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ic : Fin n × Fin 3) :
    ¬ (edgeP n ic).IsDiag := by
  rcases ic with ⟨i, c⟩
  fin_cases c <;> simp only [edgeP, Sym2.mk_isDiag_iff, Prod.mk.injEq, not_and]
  · intro h _; exact (fin_add_one_ne hn i).symm h
  · intro h _; exact (fin_add_one_ne hn i).symm h
  · intro _ h; exact absurd h (by decide)

private lemma edgeM_not_isDiag {n : ℕ} [NeZero n] (hn : 3 ≤ n) (ic : Fin n × Fin 3) :
    ¬ (edgeM n ic).IsDiag := by
  rcases ic with ⟨i, c⟩
  fin_cases c <;> simp only [edgeM, Sym2.mk_isDiag_iff, Prod.mk.injEq, not_and]
  · intro h _; exact (fin_add_one_ne hn i).symm h
  · intro h _; exact (fin_add_one_ne hn i).symm h
  · intro _ h; exact absurd h (by decide)

private lemma edgeP_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (edgeP n) := by
  rintro ⟨i₁, ⟨c1, _⟩⟩ ⟨i₂, ⟨c2, _⟩⟩ h
  interval_cases c1 <;> interval_cases c2 <;>
    simp only [edgeP, Sym2.eq_iff, Prod.mk.injEq] at h <;>
    rcases h with ⟨⟨h1, hj1⟩, ⟨h2, hj2⟩⟩ | ⟨⟨h1, hj1⟩, ⟨h2, hj2⟩⟩ <;>
    (try exact absurd hj1 (by decide)) <;> (try exact absurd hj2 (by decide))
  · rw [h1]
  · exact False.elim (fin_add_two_ne hn i₁ (by rw [h2, ← h1]))
  · rw [h1]
  · exact False.elim (fin_add_two_ne hn i₁ (by rw [h2, ← h1]))
  · rw [h1]

private lemma edgeM_inj {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Function.Injective (edgeM n) := by
  rintro ⟨i₁, ⟨c1, _⟩⟩ ⟨i₂, ⟨c2, _⟩⟩ h
  interval_cases c1 <;> interval_cases c2 <;>
    simp only [edgeM, Sym2.eq_iff, Prod.mk.injEq] at h <;>
    rcases h with ⟨⟨h1, hj1⟩, ⟨h2, hj2⟩⟩ | ⟨⟨h1, hj1⟩, ⟨h2, hj2⟩⟩ <;>
    (try exact absurd hj1 (by decide)) <;> (try exact absurd hj2 (by decide))
  · rw [h1]
  · exact False.elim (fin_add_two_ne hn i₁ (by rw [h2, ← h1]))
  · by_cases ha : i₁.1 + 1 = n <;> by_cases hb : i₂.1 + 1 = n <;>
      simp [ha, hb] at hj1 hj2
    exact False.elim (fin_add_one_ne hn i₂
      (h1.symm.trans (Fin.ext (by have := i₁.2; have := i₂.2; omega) : i₁ = i₂)))
  · exact False.elim (fin_add_one_ne hn i₁ (h2.trans h1.symm))
  · by_cases ha : i₁.1 + 1 = n <;> by_cases hb : i₂.1 + 1 = n <;>
      simp [ha, hb] at hj1 hj2
    exact False.elim (fin_add_one_ne hn i₂
      (h1.symm.trans (Fin.ext (by have := i₁.2; have := i₂.2; omega) : i₁ = i₂)))
  · rw [h1]
  · exact False.elim (fin_add_two_ne hn i₁ (by rw [h2, ← h1]))
  · exact False.elim (fin_add_one_ne hn i₁ (h2.trans h1.symm))
  · exact False.elim (fin_add_one_ne hn i₂ (h2.symm.trans h1))
  · exact False.elim (fin_add_one_ne hn i₂ (h1.symm.trans h2))
  · rw [h1]

private lemma edgeSet_Gp {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (Gp n).edgeSet = Set.range (edgeP n) := by
  ext e
  rw [Gp, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
  refine ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ?_⟩⟩
  rcases h with ⟨ic, rfl⟩
  exact edgeP_not_isDiag hn ic

private lemma edgeSet_Gm {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (Gm n).edgeSet = Set.range (edgeM n) := by
  ext e
  rw [Gm, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Sym2.mem_diagSet]
  refine ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, ?_⟩⟩
  rcases h with ⟨ic, rfl⟩
  exact edgeM_not_isDiag hn ic

private def GpIsoPrism {n : ℕ} [NeZero n] (_hn : 3 ≤ n) :
    Gp n ≃g prism n := by
  refine
    { toFun := fun (i, j) => ((i.1 : ZMod n), j)
      invFun := fun (x, j) => (⟨x.val, by exact ZMod.val_lt x⟩, j)
      left_inv := fun (i, j) => by
        ext
        · exact ZMod.val_natCast_of_lt i.2
        · rfl
      right_inv := fun (x, j) => by
        ext
        · exact ZMod.natCast_zmod_val x
        · rfl
      map_rel_iff' := ?_ }
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  change (prism n).Adj ((i₁.1 : ZMod n), j₁) ((i₂.1 : ZMod n), j₂) ↔ (Gp n).Adj (i₁, j₁) (i₂, j₂)
  rw [Gp, SimpleGraph.fromEdgeSet_adj, prism, SimpleGraph.fromRel_adj]
  simp only [Set.mem_range, ne_eq, Prod.mk.injEq]
  have hz : ∀ a b : Fin n, ((a.1 : ZMod n) = (b.1 : ZMod n) ↔ a = b) := by
    intro a b
    rw [Fin.ext_iff]
    constructor
    · intro h
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt a.2, ZMod.val_natCast_of_lt b.2] at this
    · intro h; rw [h]
  have hzs : ∀ a b : Fin n, ((b.1 : ZMod n) = (a.1 : ZMod n) + 1 ↔ b = a + 1) := by
    intro a b
    have : ((a.1 : ZMod n) + 1 : ZMod n) = (((a + 1 : Fin n).1 : ℕ) : ZMod n) := by
      simp [Fin.val_add, ZMod.natCast_mod]
    rw [this]
    exact hz b (a + 1)
  constructor
  · rintro ⟨hne, hrel⟩
    have hne' : ¬ (i₁ = i₂ ∧ j₁ = j₂) := by
      rintro ⟨rfl, rfl⟩; exact hne ⟨rfl, rfl⟩
    refine ⟨?_, hne'⟩
    rcases hrel with (⟨hj, hi⟩ | ⟨hi, hj⟩) | (⟨hj, hi⟩ | ⟨hi, hj⟩)
    · rw [hzs] at hi
      fin_cases j₁
      · exact ⟨(i₁, 0), by simp [edgeP, hi, hj]⟩
      · exact ⟨(i₁, 1), by simp [edgeP, hi, hj]⟩
    · rw [hz] at hi
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hj
      · exact ⟨(i₁, 2), by simp [edgeP, hi]⟩
      · exact ⟨(i₁, 2), by simp [edgeP, hi, Sym2.eq_swap]⟩
      · exact absurd rfl hj
    · rw [hzs] at hi
      fin_cases j₂
      · exact ⟨(i₂, 0), by simp [edgeP, hi, hj, Sym2.eq_swap]⟩
      · exact ⟨(i₂, 1), by simp [edgeP, hi, hj, Sym2.eq_swap]⟩
    · rw [hz] at hi
      fin_cases j₁ <;> fin_cases j₂
      · exact absurd rfl hj
      · exact ⟨(i₁, 2), by simp [edgeP, hi]⟩
      · exact ⟨(i₁, 2), by simp [edgeP, hi, Sym2.eq_swap]⟩
      · exact absurd rfl hj
  · rintro ⟨⟨⟨i, ⟨cv, _⟩⟩, heq⟩, hne⟩
    refine ⟨fun h => hne (by rw [hz] at h; exact ⟨h.1, h.2⟩), ?_⟩
    interval_cases cv
    · simp only [edgeP, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩ | ⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩
      · left; left; exact ⟨by rw [← hj1, ← hj2], by rw [hzs, ← hi1, ← hi2]⟩
      · right; left; exact ⟨by rw [← hj1, ← hj2], by rw [hzs, ← hi1, ← hi2]⟩
    · simp only [edgeP, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩ | ⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩
      · left; left; exact ⟨by rw [← hj1, ← hj2], by rw [hzs, ← hi1, ← hi2]⟩
      · right; left; exact ⟨by rw [← hj1, ← hj2], by rw [hzs, ← hi1, ← hi2]⟩
    · simp only [edgeP, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩ | ⟨⟨hi1, hj1⟩, ⟨hi2, hj2⟩⟩
      · left; right; exact ⟨by rw [hz, ← hi1, ← hi2], by rw [← hj1, ← hj2]; decide⟩
      · left; right; exact ⟨by rw [hz, ← hi1, ← hi2], by rw [← hj1, ← hj2]; decide⟩

private def toZMoebius (n : ℕ) : Fin n × Fin 2 → ZMod (2 * n)
  | (i, j) => ((i.1 + n * j.1 : ℕ) : ZMod (2 * n))

private def GmIsoMoebius {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Gm n ≃g moebius n := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  let fromZ : ZMod (2 * n) → Fin n × Fin 2 := fun x =>
    (⟨x.val % n, Nat.mod_lt _ (by omega)⟩,
      ⟨x.val / n, Nat.div_lt_of_lt_mul (by have := ZMod.val_lt x; omega)⟩)
  have hlinv : ∀ v, fromZ (toZMoebius n v) = v := by
    rintro ⟨i, ⟨jv, hjv⟩⟩
    have hlt : i.1 + n * jv < 2 * n := by interval_cases jv <;> simp <;> omega
    have hval : (toZMoebius n (i, ⟨jv, hjv⟩)).val = i.1 + n * jv := ZMod.val_natCast_of_lt hlt
    ext
    · simp only [fromZ, hval]
      interval_cases jv <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · simp only [fromZ, hval]
      interval_cases jv
      · simp [Nat.div_eq_of_lt i.2]
      · simp; rw [Nat.add_div_right _ (by omega), Nat.div_eq_of_lt i.2]
  have hrinv : ∀ x, toZMoebius n (fromZ x) = x := by
    intro x
    simp only [toZMoebius, fromZ]
    have hdiv : x.val % n + n * (x.val / n) = x.val := Nat.mod_add_div x.val n
    rw [hdiv, ZMod.natCast_zmod_val]
  refine
    { toFun := toZMoebius n
      invFun := fromZ
      left_inv := hlinv
      right_inv := hrinv
      map_rel_iff' := ?_ }
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  change (moebius n).Adj (toZMoebius n (i₁, j₁)) (toZMoebius n (i₂, j₂)) ↔
    (Gm n).Adj (i₁, j₁) (i₂, j₂)
  rw [Gm, SimpleGraph.fromEdgeSet_adj, moebius, SimpleGraph.fromRel_adj]
  simp only [Set.mem_range, ne_eq, Prod.mk.injEq]
  have hinj : Function.Injective (toZMoebius n) := Function.LeftInverse.injective hlinv
  have hstep1 : ∀ i j, toZMoebius n (i, j) + 1 =
      toZMoebius n (i + 1, if i.1 + 1 = n then ⟨1 - j.1, by omega⟩ else j) := by
    intro i j
    simp only [toZMoebius]
    by_cases hi : i.1 + 1 = n
    · have hi0 : (i + 1 : Fin n).1 = 0 := by
        simp [Fin.val_add, hi]
      rw [hi0]
      fin_cases j
      · simp only [hi, ↓reduceIte, mul_zero, add_zero, zero_add, Nat.sub_zero, mul_one]
        norm_cast
        rw [hi]
      · simp only [hi, ↓reduceIte, mul_one, mul_zero, add_zero, Nat.sub_self]
        norm_cast
        have : i.1 + n + 1 = 2 * n := by omega
        rw [this]
        simp
    · have hi1 : (i + 1 : Fin n).1 = i.1 + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
      rw [hi1, if_neg hi]
      push_cast; ring
  have hstepn : ∀ i j, toZMoebius n (i, j) + (n : ZMod (2 * n)) =
      toZMoebius n (i, ⟨1 - j.1, by omega⟩) := by
    intro i j
    simp only [toZMoebius]
    fin_cases j
    · simp only [mul_zero, add_zero, Nat.sub_zero, mul_one]; norm_cast
    · simp only [mul_one, Nat.sub_self, mul_zero, add_zero]
      have : ((i.1 + n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) =
          ((i.1 + 2 * n : ℕ) : ZMod (2 * n)) := by push_cast; ring
      rw [this]
      simp
  constructor
  · rintro ⟨hne, hrel⟩
    have hne' : ¬ (i₁ = i₂ ∧ j₁ = j₂) := by rintro ⟨rfl, rfl⟩; exact hne rfl
    refine ⟨?_, hne'⟩
    rcases hrel with (h | h) | (h | h)
    · rw [hstep1] at h
      have h' := hinj h.symm
      rw [Prod.mk.injEq] at h'
      rcases h' with ⟨hi, hj⟩
      rcases j₁ with ⟨jv, _⟩
      interval_cases jv
      · refine ⟨(i₁, 0), ?_⟩
        rw [← hi, ← hj]; by_cases h1 : i₁.1 + 1 = n <;> simp [edgeM, h1]
      · refine ⟨(i₁, 1), ?_⟩
        rw [← hi, ← hj]; by_cases h1 : i₁.1 + 1 = n <;> simp [edgeM, h1]
    · rw [hstepn] at h
      have h' := hinj h.symm
      rw [Prod.mk.injEq] at h'
      rcases h' with ⟨hi, hj⟩
      rcases j₁ with ⟨jv, _⟩
      interval_cases jv
      · exact ⟨(i₁, 2), by rw [← hi, ← hj]; simp [edgeM]⟩
      · exact ⟨(i₁, 2), by rw [← hi, ← hj, Sym2.eq_swap]; simp [edgeM]⟩
    · rw [hstep1] at h
      have h' := hinj h.symm
      rw [Prod.mk.injEq] at h'
      rcases h' with ⟨hi, hj⟩
      rcases j₂ with ⟨jv, _⟩
      interval_cases jv
      · refine ⟨(i₂, 0), ?_⟩
        rw [Sym2.eq_swap, ← hi, ← hj]; by_cases h1 : i₂.1 + 1 = n <;> simp [edgeM, h1]
      · refine ⟨(i₂, 1), ?_⟩
        rw [Sym2.eq_swap, ← hi, ← hj]; by_cases h1 : i₂.1 + 1 = n <;> simp [edgeM, h1]
    · rw [hstepn] at h
      have h' := hinj h.symm
      rw [Prod.mk.injEq] at h'
      rcases h' with ⟨hi, hj⟩
      rcases j₂ with ⟨jv, _⟩
      interval_cases jv
      · exact ⟨(i₂, 2), by rw [Sym2.eq_swap, ← hi, ← hj]; simp [edgeM]⟩
      · exact ⟨(i₂, 2), by rw [← hi, ← hj]; simp [edgeM]⟩
  · rintro ⟨⟨⟨i, ⟨cv, hcv⟩⟩, heq⟩, hne⟩
    refine ⟨fun h => hne (by have := hinj h; exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩), ?_⟩
    interval_cases cv
    · simp only [edgeM, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, hj1⟩, ⟨rfl, hj2⟩⟩ | ⟨⟨rfl, hj1⟩, ⟨rfl, hj2⟩⟩
      · left; left; rw [← hj1, ← hj2, hstep1]
        apply congrArg (toZMoebius n); refine Prod.ext rfl (Fin.ext ?_); split_ifs <;> simp
      · right; left; rw [← hj1, ← hj2, hstep1]
        apply congrArg (toZMoebius n); refine Prod.ext rfl (Fin.ext ?_); split_ifs <;> simp
    · simp only [edgeM, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, hj1⟩, ⟨rfl, hj2⟩⟩ | ⟨⟨rfl, hj1⟩, ⟨rfl, hj2⟩⟩
      · left; left; rw [← hj1, ← hj2, hstep1]
        apply congrArg (toZMoebius n); refine Prod.ext rfl (Fin.ext ?_); split_ifs <;> simp
      · right; left; rw [← hj1, ← hj2, hstep1]
        apply congrArg (toZMoebius n); refine Prod.ext rfl (Fin.ext ?_); split_ifs <;> simp
    · simp only [edgeM, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · left; right; rw [hstepn]; rfl
      · right; right; rw [hstepn]; rfl

end Graphs

section Cuts

private def Hp (n : ℕ) [NeZero n] (A : Finset (Fin n × Fin 3)) :
    SimpleGraph (Fin n × Fin 2) :=
  (Gp n).deleteEdges (edgeP n '' (A : Set (Fin n × Fin 3)))

private def Hm (n : ℕ) [NeZero n] (A : Finset (Fin n × Fin 3)) :
    SimpleGraph (Fin n × Fin 2) :=
  (Gm n).deleteEdges (edgeM n '' (A : Set (Fin n × Fin 3)))

private noncomputable def cycComps {V : Type*} (H : SimpleGraph V) : ℕ :=
  {C : H.ConnectedComponent | ¬ (H.induce C.supp).IsAcyclic}.ncard

private lemma hp_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    {u v : Fin n × Fin 2} :
    (Hp n A).Adj u v ↔ ∃ ic : Fin n × Fin 3, ic ∉ A ∧ s(u, v) = edgeP n ic := by
  rw [Hp, SimpleGraph.deleteEdges_adj, Gp, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨ic, hic⟩, hne⟩, hnot⟩
    refine ⟨ic, fun hmem => hnot ⟨ic, hmem, hic⟩, hic.symm⟩
  · rintro ⟨ic, hnot, heq⟩
    refine ⟨⟨⟨ic, heq.symm⟩, ?_⟩, ?_⟩
    · intro h; subst h; exact edgeP_not_isDiag hn ic (by rw [← heq]; simp)
    · rintro ⟨ic', hmem, heq'⟩
      exact hnot (edgeP_inj hn (heq'.trans heq) ▸ hmem)

private lemma hm_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    {u v : Fin n × Fin 2} :
    (Hm n A).Adj u v ↔ ∃ ic : Fin n × Fin 3, ic ∉ A ∧ s(u, v) = edgeM n ic := by
  rw [Hm, SimpleGraph.deleteEdges_adj, Gm, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨⟨ic, hic⟩, hne⟩, hnot⟩
    refine ⟨ic, fun hmem => hnot ⟨ic, hmem, hic⟩, hic.symm⟩
  · rintro ⟨ic, hnot, heq⟩
    refine ⟨⟨⟨ic, heq.symm⟩, ?_⟩, ?_⟩
    · intro h; subst h; exact edgeM_not_isDiag hn ic (by rw [← heq]; simp)
    · rintro ⟨ic', hmem, heq'⟩
      exact hnot (edgeM_inj hn (heq'.trans heq) ▸ hmem)

private lemma cyclicCutCount_Gp {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    cyclicCutCount (Gp n) =
      {A : Finset (Fin n × Fin 3) | 2 ≤ cycComps (Hp n A)}.ncard := by
  unfold cyclicCutCount
  refine Eq.symm (Set.ncard_congr
    (fun A _ => edgeP n '' (A : Set (Fin n × Fin 3))) ?_ ?_ ?_)
  · intro A hA
    refine ⟨?_, hA⟩
    rw [edgeSet_Gp hn]
    exact Set.image_subset_range _ _
  · intro A₁ _ A₂ _ h
    exact Finset.coe_injective (Set.image_injective.mpr (edgeP_inj hn) h)
  · rintro F ⟨hF, hcyc⟩
    classical
    let A : Finset (Fin n × Fin 3) := Finset.univ.filter (fun ic => edgeP n ic ∈ F)
    have himg : edgeP n '' (A : Set (Fin n × Fin 3)) = F := by
      ext e
      simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ic, hic, rfl⟩; exact hic
      · intro he
        rw [edgeSet_Gp hn] at hF
        obtain ⟨ic, rfl⟩ := hF he
        exact ⟨ic, he, rfl⟩
    refine ⟨A, ?_, himg⟩
    change 2 ≤ cycComps (Hp n A)
    rw [Hp, himg]
    exact hcyc

private lemma cyclicCutCount_Gm {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    cyclicCutCount (Gm n) =
      {A : Finset (Fin n × Fin 3) | 2 ≤ cycComps (Hm n A)}.ncard := by
  unfold cyclicCutCount
  refine Eq.symm (Set.ncard_congr
    (fun A _ => edgeM n '' (A : Set (Fin n × Fin 3))) ?_ ?_ ?_)
  · intro A hA
    refine ⟨?_, hA⟩
    rw [edgeSet_Gm hn]
    exact Set.image_subset_range _ _
  · intro A₁ _ A₂ _ h
    exact Finset.coe_injective (Set.image_injective.mpr (edgeM_inj hn) h)
  · rintro F ⟨hF, hcyc⟩
    classical
    let A : Finset (Fin n × Fin 3) := Finset.univ.filter (fun ic => edgeM n ic ∈ F)
    have himg : edgeM n '' (A : Set (Fin n × Fin 3)) = F := by
      ext e
      simp only [A, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨ic, hic, rfl⟩; exact hic
      · intro he
        rw [edgeSet_Gm hn] at hF
        obtain ⟨ic, rfl⟩ := hF he
        exact ⟨ic, he, rfl⟩
    refine ⟨A, ?_, himg⟩
    change 2 ≤ cycComps (Hm n A)
    rw [Hm, himg]
    exact hcyc

private def allRungs (n : ℕ) : Finset (Fin n × Fin 3) :=
  Finset.univ.image (fun i : Fin n => (i, 2))

private lemma mem_allRungs_iff {n : ℕ} (ic : Fin n × Fin 3) :
    ic ∈ allRungs n ↔ ic.2 = 2 := by
  simp [allRungs, Prod.ext_iff, eq_comm]

private lemma path_reach_row {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    (j : Fin 2) (hrow : ∀ i : Fin n, (i, ⟨j.1, by omega⟩) ∉ A) :
    ∀ i : ℕ, (hi : i < n) → (Hp n A).Reachable (0, j) (⟨i, hi⟩, j) := by
  intro i
  induction i with
  | zero => intro _; exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    intro hm
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    rw [hp_adj_iff hn]
    refine ⟨(⟨m, by omega⟩, ⟨j.1, by omega⟩), hrow _, ?_⟩
    have hm1 : (⟨m, by omega⟩ + 1 : Fin n) = ⟨m + 1, hm⟩ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
    fin_cases j <;> simp [edgeP, hm1]

private lemma allRungs_Hm_not_cut {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    (hsub : allRungs n ⊆ A) :
    ¬ (2 ≤ cycComps (Hm n A)) := by
  by_cases heq : A = allRungs n
  · subst heq
    have h0 : ∀ i : ℕ, (hi : i < n) → (Hm n (allRungs n)).Reachable (0, 0) (⟨i, hi⟩, 0) := by
      intro i
      induction i with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [hm_adj_iff hn]
        refine ⟨(⟨m, by omega⟩, 0), by simp [mem_allRungs_iff], ?_⟩
        have hm1 : (⟨m, by omega⟩ + 1 : Fin n) = ⟨m + 1, hm⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
        simp [edgeM, hm1, show (⟨m, by omega⟩ : Fin n).1 + 1 ≠ n from by dsimp; omega]
    have hbridge : (Hm n (allRungs n)).Adj (⟨n - 1, by omega⟩, 0) (0, 1) := by
      rw [hm_adj_iff hn]
      refine ⟨(⟨n - 1, by omega⟩, 0), by simp [mem_allRungs_iff], ?_⟩
      have hn1 : (⟨n - 1, by omega⟩ + 1 : Fin n) = 0 := by
        ext; simp [Fin.val_add, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      simp [edgeM, hn1, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have h1 : ∀ i : ℕ, (hi : i < n) → (Hm n (allRungs n)).Reachable (0, 1) (⟨i, hi⟩, 1) := by
      intro i
      induction i with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ m ih =>
        intro hm
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        rw [hm_adj_iff hn]
        refine ⟨(⟨m, by omega⟩, 1), by simp [mem_allRungs_iff], ?_⟩
        have hm1 : (⟨m, by omega⟩ + 1 : Fin n) = ⟨m + 1, hm⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
        simp [edgeM, hm1, show (⟨m, by omega⟩ : Fin n).1 + 1 ≠ n from by dsimp; omega]
    have hreach0 : ∀ v : Fin n × Fin 2, (Hm n (allRungs n)).Reachable (0, 0) v := by
      rintro ⟨⟨i, hi⟩, j⟩
      fin_cases j
      · exact h0 i hi
      · exact (h0 (n - 1) (by omega)).trans (hbridge.reachable.trans (h1 i hi))
    have hconn : (Hm n (allRungs n)).Connected :=
      ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩
    have hsub1 : {C : (Hm n (allRungs n)).ConnectedComponent |
        ¬ ((Hm n (allRungs n)).induce C.supp).IsAcyclic} ⊆
        {(Hm n (allRungs n)).connectedComponentMk (0, 0)} := by
      intro C _
      induction C using SimpleGraph.ConnectedComponent.ind with
      | _ v => exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected v (0, 0))
    have hle1 : cycComps (Hm n (allRungs n)) ≤ 1 := by
      unfold cycComps
      calc {C : (Hm n (allRungs n)).ConnectedComponent | _}.ncard
          ≤ ({(Hm n (allRungs n)).connectedComponentMk (0, 0)} : Set _).ncard :=
            Set.ncard_le_ncard hsub1
        _ = 1 := Set.ncard_singleton _
    omega
  · obtain ⟨ic₀, hic₀, hnotr⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => heq h.symm⟩)
    rcases ic₀ with ⟨i₀, c₀⟩
    have hc₀ : c₀.1 < 2 := by
      rw [mem_allRungs_iff] at hnotr
      fin_cases c₀ <;> simp_all
    have fin2_idx_lt : ∀ (i : Fin n) (j : Fin 2), i.1 + n * j.1 < 2 * n := fun i j => by
      fin_cases j <;> simp <;> omega
    have fin3_idx_lt : ∀ (i : Fin n) (c : Fin 3), c.1 < 2 → i.1 + n * c.1 < 2 * n := fun i c hc => by
      fin_cases c <;> simp_all
    let toIdx : Fin n × Fin 2 → Fin (2 * n) := fun v =>
      ⟨v.1.1 + n * v.2.1, fin2_idx_lt v.1 v.2⟩
    have htoIdx_inj : Function.Injective toIdx := by
      rintro ⟨i₁, ⟨j1v, hj1⟩⟩ ⟨i₂, ⟨j2v, hj2⟩⟩ h
      rw [Fin.ext_iff] at h
      have h' : i₁.1 + n * j1v = i₂.1 + n * j2v := h
      have hi1 := i₁.2
      have hi2 := i₂.2
      interval_cases j1v <;> interval_cases j2v
      · refine Prod.ext (Fin.ext ?_) rfl; dsimp only; omega
      · omega
      · omega
      · refine Prod.ext (Fin.ext ?_) rfl; dsimp only; omega
    let K : Fin (2 * n) := ⟨i₀.1 + n * c₀.1, fin3_idx_lt i₀ c₀ hc₀⟩
    let rot : Fin n × Fin 2 → Fin (2 * n) := fun v => toIdx v - (K + 1)
    have hrot_inj : Function.Injective rot := fun u v h =>
      htoIdx_inj (sub_left_inj.mp h)
    have hadj : ∀ u v, (Hm n A).Adj u v → (SimpleGraph.pathGraph (2 * n)).Adj (rot u) (rot v) := by
      intro u v huv
      rw [hm_adj_iff hn] at huv
      rcases huv with ⟨⟨i, c⟩, hnotA, heq⟩
      have hc : c.1 < 2 := by
        have hnotr' : (i, c) ∉ allRungs n := fun hm => hnotA (hsub hm)
        rw [mem_allRungs_iff] at hnotr'
        fin_cases c <;> simp_all
      let X : Fin (2 * n) := ⟨i.1 + n * c.1, fin3_idx_lt i c hc⟩
      have hXK : X ≠ K := by
        intro h
        apply hnotA
        rw [Fin.ext_iff] at h
        simp only [X, K] at h
        rcases c with ⟨cv, hcv⟩
        rcases c₀ with ⟨c0v, hc0v⟩
        dsimp only at h hc hc₀
        have hi_eq : i = i₀ := Fin.ext (by interval_cases cv <;> interval_cases c0v <;> omega)
        have hc_eq : (⟨cv, hcv⟩ : Fin 3) = ⟨c0v, hc0v⟩ :=
          Fin.ext (by dsimp only; interval_cases cv <;> interval_cases c0v <;> omega)
        simpa [hi_eq, hc_eq] using hic₀
      have hpair : s(toIdx u, toIdx v) = s(X, X + 1) := by
        have hm1 : ∀ (a : Fin n) (d : Fin 2),
            toIdx (a + 1, if a.1 + 1 = n then ⟨1 - d.1, by omega⟩ else d) =
              ⟨a.1 + n * d.1, fin2_idx_lt a d⟩ + 1 := by
          intro a d
          ext
          by_cases ha : a.1 + 1 = n
          · have ha0 : (a + 1 : Fin n).1 = 0 := by simp [Fin.val_add, ha]
            fin_cases d <;> simp [toIdx, ha, ha0, Fin.val_add]
            · exact (Nat.mod_eq_of_lt (by omega)).symm
            · rw [show a.1 + n + 1 = 2 * n by omega, Nat.mod_self]
          · have ha1 : (a + 1 : Fin n).1 = a.1 + 1 := by
              simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : a.1 + 1 < n)]
            fin_cases d <;> simp [toIdx, ha, ha1, Fin.val_add]
            · rw [Nat.mod_eq_of_lt (by omega)]
            · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hmap := congrArg (Sym2.map toIdx) heq
        fin_cases c
        · have hm0 : toIdx (i + 1, if i.1 + 1 = n then 1 else 0) = X + 1 := by
            simpa [X] using hm1 i 0
          simp only [edgeM, Sym2.map_mk] at hmap
          have hx0 : toIdx (i, 0) = X := by ext; simp [toIdx, X]
          rw [hmap, hx0, hm0]
        · have hm1' : toIdx (i + 1, if i.1 + 1 = n then 0 else 1) = X + 1 := by
            simpa [X] using hm1 i 1
          simp only [edgeM, Sym2.map_mk] at hmap
          have hx1 : toIdx (i, 1) = X := by ext; simp [toIdx, X]
          rw [hmap, hx1, hm1']
        · simp at hc
      have hne1 : X - (K + 1) + 1 ≠ 0 := by
        intro h
        apply hXK
        calc X = (X - (K + 1)) + (K + 1) := by abel
          _ = (-1 : Fin (2 * n)) + (K + 1) := by
            have : X - (K + 1) = -1 := eq_neg_of_add_eq_zero_left h
            rw [this]
          _ = K := by abel
      have hlt : (X - (K + 1)).1 + 1 < 2 * n := by
        have := (X - (K + 1)).2
        by_contra hge
        have heq2n : (X - (K + 1)).1 + 1 = 2 * n := by omega
        apply hne1
        ext; simp [Fin.val_add, heq2n]
      have hval : ((X - (K + 1) + 1 : Fin (2 * n))).1 = (X - (K + 1)).1 + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
      rw [SimpleGraph.pathGraph_adj]
      rcases Sym2.eq_iff.mp hpair with ⟨hu', hv'⟩ | ⟨hu', hv'⟩
      · left; simp only [rot, hu', hv']; rw [show X + 1 - (K + 1) = X - (K + 1) + 1 by abel, hval]
      · right; simp only [rot, hu', hv']; rw [show X + 1 - (K + 1) = X - (K + 1) + 1 by abel, hval]
    have hacyc : (Hm n A).IsAcyclic := isAcyclic_of_path_embed (Hm n A) rot hrot_inj hadj
    have hzero : cycComps (Hm n A) = 0 := by
      unfold cycComps
      have : {C : (Hm n A).ConnectedComponent | ¬ ((Hm n A).induce C.supp).IsAcyclic} = ∅ := by
        ext C
        simp [hacyc.induce C.supp]
      rw [this, Set.ncard_empty]
    omega

private lemma reach_row_const {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    (hsub : allRungs n ⊆ A) {u v : Fin n × Fin 2} :
    (Hp n A).Reachable u v → u.2 = v.2 := by
  rintro ⟨w⟩
  induction w with
  | nil => rfl
  | @cons u0 v0 _ hadj _ ih =>
    rw [hp_adj_iff hn] at hadj
    rcases hadj with ⟨⟨i, c⟩, hnotA, heq⟩
    have hc : c ≠ 2 := fun hc2 => hnotA (hsub (by rw [mem_allRungs_iff]; exact hc2))
    have huv : u0.2 = v0.2 := by
      fin_cases c
      · simp only [edgeP, Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · simp only [edgeP, Sym2.eq_iff] at heq; rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      · exact absurd rfl hc
    exact huv.trans ih

private lemma row_induce_isAcyclic {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    (hsub : allRungs n ⊆ A) (i₀ : Fin n) (c₀ : Fin 3) (hc₀ : c₀.1 < 2)
    (hic₀ : (i₀, c₀) ∈ A) (C : (Hp n A).ConnectedComponent)
    (hrow : ∀ v ∈ C.supp, v.2.1 = c₀.1) :
    ((Hp n A).induce C.supp).IsAcyclic := by
  let f : C.supp → Fin n := fun v => v.1.1 - (i₀ + 1)
  have hinj : Function.Injective f := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext
    · exact sub_left_inj.mp huv
    · ext; rw [hrow u.1 u.2, hrow v.1 v.2]
  refine isAcyclic_of_path_embed ((Hp n A).induce C.supp) f hinj ?_
  intro u v huv
  change (Hp n A).Adj u.1 v.1 at huv
  rw [hp_adj_iff hn] at huv
  rcases huv with ⟨⟨i, c⟩, hnotA, heq⟩
  have hcc : c = c₀ := by
    have hu : u.1.2.1 = c₀.1 := hrow u.1 u.2
    have hnotr : (i, c) ∉ allRungs n := fun hm => hnotA (hsub hm)
    rw [mem_allRungs_iff] at hnotr
    fin_cases c <;> simp only [edgeP, Sym2.eq_iff, Prod.ext_iff] at heq
    · rcases heq with ⟨⟨_, h2⟩, _⟩ | ⟨⟨_, h2⟩, _⟩ <;> (ext; dsimp; omega)
    · rcases heq with ⟨⟨_, h2⟩, _⟩ | ⟨⟨_, h2⟩, _⟩ <;> (ext; dsimp; omega)
    · exact absurd rfl hnotr
  rw [hcc] at heq
  have hi_ne : i ≠ i₀ := fun hi => hnotA (hi ▸ hcc ▸ hic₀)
  have hpair : s(u.1.1, v.1.1) = s(i, i + 1) := by
    fin_cases c₀
    · simp only [edgeP, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [Sym2.eq_iff]
      · left; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      · right; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    · simp only [edgeP, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [Sym2.eq_iff]
      · left; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
      · right; exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2⟩
    · simp at hc₀
  have hne1 : i - (i₀ + 1) + 1 ≠ 0 := by
    intro h
    apply hi_ne
    calc i = (i - (i₀ + 1)) + (i₀ + 1) := by abel
      _ = (-1 : Fin n) + (i₀ + 1) := by
        have : i - (i₀ + 1) = -1 := eq_neg_of_add_eq_zero_left h
        rw [this]
      _ = i₀ := by abel
  have hlt : (i - (i₀ + 1)).1 + 1 < n := by
    have := (i - (i₀ + 1)).2
    by_contra hge
    have heqn : (i - (i₀ + 1)).1 + 1 = n := by omega
    apply hne1
    ext; simp [Fin.val_add, heqn]
  have hval : ((i - (i₀ + 1) + 1 : Fin n)).1 = (i - (i₀ + 1)).1 + 1 := by
    simp [Fin.val_add, Nat.mod_eq_of_lt hlt]
  rw [SimpleGraph.pathGraph_adj]
  rcases Sym2.eq_iff.mp hpair with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩
  · left; simp only [f, hu1, hv1]; rw [show i + 1 - (i₀ + 1) = i - (i₀ + 1) + 1 by abel, hval]
  · right; simp only [f, hu1, hv1]; rw [show i + 1 - (i₀ + 1) = i - (i₀ + 1) + 1 by abel, hval]

private lemma allRungs_Hp_cut_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    (hsub : allRungs n ⊆ A) :
    (2 ≤ cycComps (Hp n A)) ↔ A = allRungs n := by
  classical
  constructor
  · intro hge
    by_contra hne
    obtain ⟨ic₀, hic₀, hnotr⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩)
    rcases ic₀ with ⟨i₀, c₀⟩
    have hc₀ : c₀.1 < 2 := by
      rw [mem_allRungs_iff] at hnotr
      fin_cases c₀ <;> simp_all
    let j₀ : Fin 2 := ⟨c₀.1, hc₀⟩
    let j₁ : Fin 2 := ⟨1 - c₀.1, by omega⟩
    let c₁ : Fin 3 := ⟨1 - c₀.1, by omega⟩
    by_cases hother : ∃ i₁ : Fin n, (i₁, c₁) ∈ A
    · obtain ⟨i₁, hi₁⟩ := hother
      have hall : cycComps (Hp n A) = 0 := by
        unfold cycComps
        have hmt : {C : (Hp n A).ConnectedComponent | ¬ ((Hp n A).induce C.supp).IsAcyclic} = ∅ := by
          ext C
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
          induction C using SimpleGraph.ConnectedComponent.ind with
          | _ w =>
            rcases w with ⟨wi, wj⟩
            have hrow_const : ∀ v ∈ ((Hp n A).connectedComponentMk (wi, wj)).supp, v.2 = wj :=
              fun v hv => reach_row_const hn A hsub (SimpleGraph.ConnectedComponent.exact hv)
            by_cases hw : wj.1 = c₀.1
            · exact row_induce_isAcyclic hn A hsub i₀ c₀ hc₀ hic₀ _
                (fun v hv => by rw [hrow_const v hv, hw])
            · have hw1 : wj.1 = c₁.1 := by
                rcases c₀ with ⟨c0v, hc0v⟩
                rcases wj with ⟨wjv, hwjv⟩
                dsimp only [c₁] at hc₀ hw ⊢
                interval_cases c0v <;> interval_cases wjv <;> simp_all
              exact row_induce_isAcyclic hn A hsub i₁ c₁ (by dsimp [c₁]; omega) hi₁ _
                (fun v hv => by rw [hrow_const v hv, hw1])
        rw [hmt, Set.ncard_empty]
      omega
    · push Not at hother
      have hreach_row : ∀ i : Fin n, (Hp n A).Reachable (0, j₁) (i, j₁) := fun i =>
        path_reach_row hn A j₁ (fun k => by simpa [j₁, c₁] using hother k) i.1 i.2
      have hsub1 : {C : (Hp n A).ConnectedComponent | ¬ ((Hp n A).induce C.supp).IsAcyclic} ⊆
          {(Hp n A).connectedComponentMk (0, j₁)} := by
        intro C hC
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hC ⊢
        induction C using SimpleGraph.ConnectedComponent.ind with
        | _ w =>
          rcases w with ⟨wi, wj⟩
          have hrow_const : ∀ v ∈ ((Hp n A).connectedComponentMk (wi, wj)).supp, v.2 = wj :=
            fun v hv => reach_row_const hn A hsub (SimpleGraph.ConnectedComponent.exact hv)
          by_cases hw : wj.1 = c₀.1
          · exact False.elim (hC (row_induce_isAcyclic hn A hsub i₀ c₀ hc₀ hic₀ _
              (fun v hv => by rw [hrow_const v hv, hw])))
          · have hwj : wj = j₁ := by
              ext
              rcases c₀ with ⟨c0v, hc0v⟩
              rcases wj with ⟨wjv, hwjv⟩
              dsimp only [j₁] at hc₀ hw ⊢
              interval_cases c0v <;> interval_cases wjv <;> simp_all
            rw [hwj]
            exact SimpleGraph.ConnectedComponent.sound (hreach_row wi).symm
      have hle1 : cycComps (Hp n A) ≤ 1 := by
        unfold cycComps
        calc {C : (Hp n A).ConnectedComponent | _}.ncard
            ≤ ({(Hp n A).connectedComponentMk (0, j₁)} : Set _).ncard :=
              Set.ncard_le_ncard hsub1
          _ = 1 := Set.ncard_singleton _
      omega
  · rintro rfl
    let C₀ := (Hp n (allRungs n)).connectedComponentMk (0, 0)
    let C₁ := (Hp n (allRungs n)).connectedComponentMk (0, 1)
    have hne : C₀ ≠ C₁ := by
      intro h
      have := reach_row_const hn (allRungs n) Finset.Subset.rfl
        (SimpleGraph.ConnectedComponent.exact h)
      simp at this
    have hnot_acyc : ∀ j : Fin 2,
        ¬ ((Hp n (allRungs n)).induce ((Hp n (allRungs n)).connectedComponentMk (0, j)).supp).IsAcyclic := by
      intro j hacyc
      let C := (Hp n (allRungs n)).connectedComponentMk (0, j)
      have hreach_row : ∀ i : Fin n, (Hp n (allRungs n)).Reachable (0, j) (i, j) := fun i =>
        path_reach_row hn (allRungs n) j (fun k => by
          rw [mem_allRungs_iff]; intro h; apply_fun Fin.val at h; dsimp at h; omega) i.1 i.2
      have hsupp : ∀ i : Fin n, (i, j) ∈ C.supp := fun i =>
        SimpleGraph.ConnectedComponent.mem_supp_iff C (i, j) |>.mpr
          (SimpleGraph.ConnectedComponent.sound (hreach_row i).symm)
      have hV : Nat.card C.supp = n := by
        calc Nat.card C.supp = Fintype.card C.supp := Nat.card_eq_fintype_card
          _ = Fintype.card (Fin n) := by
              refine Eq.symm (Fintype.card_congr ?_)
              refine
                { toFun := fun i => ⟨(i, j), hsupp i⟩
                  invFun := fun v => v.1.1
                  left_inv := fun _ => rfl
                  right_inv := ?_ }
              rintro ⟨⟨i, j'⟩, hv⟩
              have hj' : j' = j :=
                reach_row_const hn (allRungs n) Finset.Subset.rfl
                  (SimpleGraph.ConnectedComponent.exact hv)
              subst hj'; rfl
          _ = n := Fintype.card_fin n
      have hE : n ≤ Nat.card ((Hp n (allRungs n)).induce C.supp).edgeSet := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
        let f : Fin n → Sym2 C.supp := fun i => s(⟨(i, j), hsupp i⟩, ⟨(i + 1, j), hsupp (i + 1)⟩)
        have hmem : ∀ i ∈ (Finset.univ : Finset (Fin n)),
            f i ∈ ((Hp n (allRungs n)).induce C.supp).edgeFinset := by
          intro i _
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          change (Hp n (allRungs n)).Adj (i, j) (i + 1, j)
          rw [hp_adj_iff hn]
          refine ⟨(i, ⟨j.1, by omega⟩), by
            rw [mem_allRungs_iff]; intro h; apply_fun Fin.val at h; dsimp at h; omega, ?_⟩
          fin_cases j <;> simp [edgeP]
        have hinj : ∀ a ∈ Finset.univ, ∀ b ∈ Finset.univ, f a = f b → a = b := by
          intro a _ b _ hab
          have := congrArg (Sym2.map Subtype.val) hab
          simp only [f, Sym2.map_mk] at this
          have hP : edgeP n (a, ⟨j.1, by omega⟩) = edgeP n (b, ⟨j.1, by omega⟩) := by
            fin_cases j <;> exact this
          have hab' := edgeP_inj hn hP
          exact congrArg Prod.fst hab'
        simpa using Finset.card_le_card_of_injOn f hmem (fun a ha b hb => hinj a ha b hb)
      have htree : ((Hp n (allRungs n)).induce C.supp).IsTree :=
        ⟨C.connected_toSimpleGraph, hacyc⟩
      have hcard := (SimpleGraph.isTree_iff_connected_and_card).mp htree |>.2
      omega
    have hsub2 : ({C₀, C₁} : Set _) ⊆
        {C : (Hp n (allRungs n)).ConnectedComponent |
          ¬ ((Hp n (allRungs n)).induce C.supp).IsAcyclic} := by
      intro C hC
      rcases hC with rfl | rfl
      · exact hnot_acyc 0
      · exact hnot_acyc 1
    unfold cycComps
    calc 2 = ({C₀, C₁} : Set _).ncard := (Set.ncard_pair hne).symm
      _ ≤ {C : (Hp n (allRungs n)).ConnectedComponent | _}.ncard := Set.ncard_le_ncard hsub2

end Cuts

section FlipBijection

private def flipEdge (n k : ℕ) (e : Fin n × Fin 3) : Fin n × Fin 3 :=
  (e.1, if e.1.1 < k ∧ e.2.1 < 2 then ⟨1 - e.2.1, by omega⟩ else e.2)

private lemma flipEdge_involutive (n k : ℕ) (e : Fin n × Fin 3) :
    flipEdge n k (flipEdge n k e) = e := by
  rcases e with ⟨i, c⟩
  unfold flipEdge
  by_cases hi : i.1 < k
  · fin_cases c <;> simp [hi]
  · simp [hi]

private lemma flipEdge_rung (n k : ℕ) (i : Fin n) :
    flipEdge n k (i, 2) = (i, 2) := by
  simp [flipEdge]

private def flipV (n k : ℕ) (v : Fin n × Fin 2) : Fin n × Fin 2 :=
  (v.1, if v.1.1 < k then ⟨1 - v.2.1, by omega⟩ else v.2)

private lemma flipV_involutive (n k : ℕ) (v : Fin n × Fin 2) :
    flipV n k (flipV n k v) = v := by
  rcases v with ⟨i, j⟩
  unfold flipV
  by_cases hi : i.1 < k
  · fin_cases j <;> simp [hi]
  · simp [hi]

private lemma flipV_inj (n k : ℕ) : Function.Injective (flipV n k) :=
  Function.Involutive.injective (flipV_involutive n k)

private def rungFilter {n : ℕ} (A : Finset (Fin n × Fin 3)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => (i, (2 : Fin 3)) ∉ A)

private lemma rungFilter_nonempty {n : ℕ} (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) : (rungFilter A).Nonempty := by
  rw [Finset.not_subset] at h
  rcases h with ⟨⟨i, c⟩, hm, hnot⟩
  rw [mem_allRungs_iff] at hm
  subst hm
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩⟩

private def firstRung {n : ℕ} (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) : ℕ :=
  ((rungFilter A).min' (rungFilter_nonempty A h)).1

private lemma firstRung_spec {n : ℕ} (A : Finset (Fin n × Fin 3)) (h : ¬ allRungs n ⊆ A) :
    ∃ hk : firstRung A h < n, (⟨firstRung A h, hk⟩, (2 : Fin 3)) ∉ A := by
  let m := (rungFilter A).min' (rungFilter_nonempty A h)
  have hm : m ∈ rungFilter A := Finset.min'_mem _ _
  rw [rungFilter, Finset.mem_filter] at hm
  exact ⟨m.2, by simpa [firstRung, Fin.eta] using hm.2⟩

private noncomputable def flipSet {n : ℕ} (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) : Finset (Fin n × Fin 3) :=
  A.image (flipEdge n (firstRung A h))

private lemma mem_flipSet_iff {n : ℕ} (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) (e : Fin n × Fin 3) :
    flipEdge n (firstRung A h) e ∈ flipSet A h ↔ e ∈ A := by
  rw [flipSet, Finset.mem_image]
  constructor
  · rintro ⟨e', he', heq⟩
    have := Function.Involutive.injective (flipEdge_involutive n (firstRung A h)) heq
    exact this ▸ he'
  · exact fun he => ⟨e, he, rfl⟩

private lemma flipSet_not_allRungs {n : ℕ} (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) : ¬ allRungs n ⊆ flipSet A h := by
  obtain ⟨hk, hnot⟩ := firstRung_spec A h
  intro hsub
  have hm : (⟨firstRung A h, hk⟩, (2 : Fin 3)) ∈ flipSet A h :=
    hsub (by simp [mem_allRungs_iff])
  rw [← flipEdge_rung n (firstRung A h) ⟨firstRung A h, hk⟩, mem_flipSet_iff] at hm
  exact hnot hm

private lemma firstRung_flipSet {n : ℕ} (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) :
    firstRung (flipSet A h) (flipSet_not_allRungs A h) = firstRung A h := by
  have hmem : ∀ i : Fin n, (i, (2 : Fin 3)) ∈ flipSet A h ↔ (i, (2 : Fin 3)) ∈ A := fun i => by
    conv_lhs => rw [← flipEdge_rung n (firstRung A h) i]
    exact mem_flipSet_iff A h (i, 2)
  have hrf : rungFilter (flipSet A h) = rungFilter A := by
    ext i
    simp only [rungFilter, Finset.mem_filter, Finset.mem_univ, true_and, hmem]
  simp only [firstRung, hrf]

private lemma flipSet_involutive {n : ℕ} (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) :
    flipSet (flipSet A h) (flipSet_not_allRungs A h) = A := by
  ext e
  rw [flipSet, firstRung_flipSet A h, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := hx
    rw [← flipEdge_involutive n (firstRung A h) x, mem_flipSet_iff] at hx'
    exact hx'
  · intro he
    refine ⟨flipEdge n (firstRung A h) e, ?_, flipEdge_involutive n (firstRung A h) e⟩
    exact (mem_flipSet_iff A h e).mpr he

private lemma flip_sym2_step {V : Type*} (H : SimpleGraph V) (f : V → V)
    {u v a b : V} (hpair : s(u, v) = s(a, b))
    (hab : H.Reachable (f a) (f b)) : H.Reachable (f u) (f v) := by
  rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hab
  · exact hab.symm

private lemma flip_reach_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Finset (Fin n × Fin 3))
    (h : ¬ allRungs n ⊆ A) :
    ∀ u v, (Hp n A).Reachable u v ↔
      (Hm n (flipSet A h)).Reachable (flipV n (firstRung A h) u) (flipV n (firstRung A h) v) := by
  let k := firstRung A h
  let A' := flipSet A h
  let φ := flipV n k
  obtain ⟨hk_lt, hk_notA⟩ := firstRung_spec A h
  have hk_notA' : (⟨k, hk_lt⟩, (2 : Fin 3)) ∉ A' := by
    rw [← flipEdge_rung n k ⟨k, hk_lt⟩, mem_flipSet_iff]; exact hk_notA
  have hrungP : (Hp n A).Adj (⟨k, hk_lt⟩, 0) (⟨k, hk_lt⟩, 1) := by
    rw [hp_adj_iff hn]; exact ⟨(⟨k, hk_lt⟩, 2), hk_notA, rfl⟩
  have hrungM : (Hm n A').Adj (⟨k, hk_lt⟩, 0) (⟨k, hk_lt⟩, 1) := by
    rw [hm_adj_iff hn]; exact ⟨(⟨k, hk_lt⟩, 2), hk_notA', rfl⟩
  have hfwd : ∀ u v, (Hp n A).Adj u v → (Hm n A').Reachable (φ u) (φ v) := by
    intro u v huv
    rw [hp_adj_iff hn] at huv
    rcases huv with ⟨⟨i, c⟩, hnotA, heq⟩
    have hnotA' : flipEdge n k (i, c) ∉ A' := by rwa [mem_flipSet_iff]
    have hadjM : ∀ a b, s(a, b) = edgeM n (flipEdge n k (i, c)) → (Hm n A').Adj a b := by
      intro a b hab; rw [hm_adj_iff hn]; exact ⟨flipEdge n k (i, c), hnotA', hab⟩
    fin_cases c
    · refine flip_sym2_step (Hm n A') φ heq ?_
      by_cases hi1 : i.1 + 1 = n
      · have hi_lt : ¬ (i.1 < k) := by omega
        have h0 : (i + 1 : Fin n) = 0 := by ext; simp [Fin.val_add, hi1]
        by_cases hk0 : k = 0
        · have hstep : (Hm n A').Adj (φ (i, 0)) (0, 1) := by
            apply hadjM; simp [φ, flipV, flipEdge, hk0, h0, edgeM, hi1]
          have h0v : (Hm n A').Reachable (0, 1) (φ (i + 1, 0)) := by
            have hkeq : (⟨k, hk_lt⟩ : Fin n) = 0 := Fin.ext hk0
            rw [h0]; simp only [φ, flipV, hk0, Nat.not_lt_zero, ↓reduceIte]
            simpa [hkeq] using hrungM.symm.reachable
          exact hstep.reachable.trans h0v
        · have h0lt : 0 < k := Nat.pos_of_ne_zero hk0
          exact (hadjM _ _ (by simp [φ, flipV, hi_lt, flipEdge, h0, h0lt, edgeM, hi1])).reachable
      · have hi_succ : (i + 1 : Fin n).1 = i.1 + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
        by_cases hik : i.1 + 1 < k
        · have hilt : i.1 < k := by omega
          exact (hadjM _ _ (by simp [φ, flipV, hilt, hi_succ, hik, flipEdge, edgeM, hi1])).reachable
        · by_cases hieqk : i.1 + 1 = k
          · have hilt : i.1 < k := by omega
            have h_eq : i + 1 = ⟨k, hk_lt⟩ := by ext; rw [hi_succ, hieqk]
            have hstep : (Hm n A').Adj (φ (i, 0)) (⟨k, hk_lt⟩, 1) := by
              apply hadjM; simp [φ, flipV, hilt, flipEdge, edgeM, hi1, h_eq]
            have h_back : (Hm n A').Reachable (⟨k, hk_lt⟩, 1) (φ (i + 1, 0)) := by
              simp only [φ, flipV, h_eq, Nat.lt_irrefl, ↓reduceIte]
              exact hrungM.symm.reachable
            exact hstep.reachable.trans h_back
          · have hnot1 : ¬ (i.1 < k) := by omega
            have hnot2 : ¬ ((i + 1 : Fin n).1 < k) := by omega
            exact (hadjM _ _ (by simp [φ, flipV, hnot1, hnot2, flipEdge, edgeM, hi1])).reachable
    · refine flip_sym2_step (Hm n A') φ heq ?_
      by_cases hi1 : i.1 + 1 = n
      · have hi_lt : ¬ (i.1 < k) := by omega
        have h0 : (i + 1 : Fin n) = 0 := by ext; simp [Fin.val_add, hi1]
        by_cases hk0 : k = 0
        · have hstep : (Hm n A').Adj (φ (i, 1)) (0, 0) := by
            apply hadjM; simp [φ, flipV, flipEdge, hk0, h0, edgeM, hi1]
          have h0v : (Hm n A').Reachable (0, 0) (φ (i + 1, 1)) := by
            have hkeq : (⟨k, hk_lt⟩ : Fin n) = 0 := Fin.ext hk0
            rw [h0]; simp only [φ, flipV, hk0, Nat.not_lt_zero, ↓reduceIte]
            simpa [hkeq] using hrungM.reachable
          exact hstep.reachable.trans h0v
        · have h0lt : 0 < k := Nat.pos_of_ne_zero hk0
          exact (hadjM _ _ (by simp [φ, flipV, hi_lt, flipEdge, h0, h0lt, edgeM, hi1])).reachable
      · have hi_succ : (i + 1 : Fin n).1 = i.1 + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
        by_cases hik : i.1 + 1 < k
        · have hilt : i.1 < k := by omega
          exact (hadjM _ _ (by simp [φ, flipV, hilt, hi_succ, hik, flipEdge, edgeM, hi1])).reachable
        · by_cases hieqk : i.1 + 1 = k
          · have hilt : i.1 < k := by omega
            have h_eq : i + 1 = ⟨k, hk_lt⟩ := by ext; rw [hi_succ, hieqk]
            have hstep : (Hm n A').Adj (φ (i, 1)) (⟨k, hk_lt⟩, 0) := by
              apply hadjM; simp [φ, flipV, hilt, flipEdge, edgeM, hi1, h_eq]
            have h_back : (Hm n A').Reachable (⟨k, hk_lt⟩, 0) (φ (i + 1, 1)) := by
              simp only [φ, flipV, h_eq, Nat.lt_irrefl, ↓reduceIte]
              exact hrungM.reachable
            exact hstep.reachable.trans h_back
          · have hnot1 : ¬ (i.1 < k) := by omega
            have hnot2 : ¬ ((i + 1 : Fin n).1 < k) := by omega
            exact (hadjM _ _ (by simp [φ, flipV, hnot1, hnot2, flipEdge, edgeM, hi1])).reachable
    · refine flip_sym2_step (Hm n A') φ heq ?_
      apply SimpleGraph.Adj.reachable; apply hadjM
      by_cases hilt : i.1 < k <;> simp [φ, flipV, hilt, flipEdge, edgeM, Sym2.eq_swap]
  have hbwd : ∀ u' v', (Hm n A').Adj u' v' → (Hp n A).Reachable (φ u') (φ v') := by
    intro u' v' huv
    rw [hm_adj_iff hn] at huv
    rcases huv with ⟨⟨i, c⟩, hnotA', heq⟩
    have hnotA : flipEdge n k (i, c) ∉ A := by
      intro hm; apply hnotA'; rw [← flipEdge_involutive n k (i, c), mem_flipSet_iff]; exact hm
    have hadjP : ∀ a b, s(a, b) = edgeP n (flipEdge n k (i, c)) → (Hp n A).Adj a b := by
      intro a b hab; rw [hp_adj_iff hn]; exact ⟨flipEdge n k (i, c), hnotA, hab⟩
    fin_cases c
    · refine flip_sym2_step (Hp n A) φ heq ?_
      by_cases hi1 : i.1 + 1 = n
      · have hi_lt : ¬ (i.1 < k) := by omega
        have h0 : (i + 1 : Fin n) = 0 := by ext; simp [Fin.val_add, hi1]
        by_cases hk0 : k = 0
        · have hstep : (Hp n A).Adj (φ (i, 0)) (0, 0) := by
            apply hadjP; simp [φ, flipV, flipEdge, hk0, h0, edgeP]
          have h0v : (Hp n A).Reachable (0, 0) (φ (i + 1, 1)) := by
            have hkeq : (⟨k, hk_lt⟩ : Fin n) = 0 := Fin.ext hk0
            rw [h0]; simp only [φ, flipV, hk0, Nat.not_lt_zero, ↓reduceIte]
            simpa [hkeq] using hrungP.reachable
          simpa [hi1] using hstep.reachable.trans h0v
        · have h0lt : 0 < k := Nat.pos_of_ne_zero hk0
          exact (hadjP _ _ (by simp [φ, flipV, hi_lt, flipEdge, h0, h0lt, edgeP, hi1])).reachable
      · have hi_succ : (i + 1 : Fin n).1 = i.1 + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
        by_cases hik : i.1 + 1 < k
        · have hilt : i.1 < k := by omega
          exact (hadjP _ _ (by simp [φ, flipV, hilt, hi_succ, hik, flipEdge, edgeP, hi1])).reachable
        · by_cases hieqk : i.1 + 1 = k
          · have hilt : i.1 < k := by omega
            have h_eq : i + 1 = ⟨k, hk_lt⟩ := by ext; rw [hi_succ, hieqk]
            have hstep : (Hp n A).Adj (φ (i, 0)) (⟨k, hk_lt⟩, 1) := by
              apply hadjP; simp [φ, flipV, hilt, flipEdge, edgeP, h_eq]
            have h_back : (Hp n A).Reachable (⟨k, hk_lt⟩, 1) (φ (i + 1, 0)) := by
              simp only [φ, flipV, h_eq, Nat.lt_irrefl, ↓reduceIte]
              exact hrungP.symm.reachable
            simpa [hi1] using hstep.reachable.trans h_back
          · have hnot1 : ¬ (i.1 < k) := by omega
            have hnot2 : ¬ ((i + 1 : Fin n).1 < k) := by omega
            exact (hadjP _ _ (by simp [φ, flipV, hnot1, hnot2, flipEdge, edgeP, hi1])).reachable
    · refine flip_sym2_step (Hp n A) φ heq ?_
      by_cases hi1 : i.1 + 1 = n
      · have hi_lt : ¬ (i.1 < k) := by omega
        have h0 : (i + 1 : Fin n) = 0 := by ext; simp [Fin.val_add, hi1]
        by_cases hk0 : k = 0
        · have hstep : (Hp n A).Adj (φ (i, 1)) (0, 1) := by
            apply hadjP; simp [φ, flipV, flipEdge, hk0, h0, edgeP]
          have h0v : (Hp n A).Reachable (0, 1) (φ (i + 1, 0)) := by
            have hkeq : (⟨k, hk_lt⟩ : Fin n) = 0 := Fin.ext hk0
            rw [h0]; simp only [φ, flipV, hk0, Nat.not_lt_zero, ↓reduceIte]
            simpa [hkeq] using hrungP.symm.reachable
          simpa [hi1] using hstep.reachable.trans h0v
        · have h0lt : 0 < k := Nat.pos_of_ne_zero hk0
          exact (hadjP _ _ (by simp [φ, flipV, hi_lt, flipEdge, h0, h0lt, edgeP, hi1])).reachable
      · have hi_succ : (i + 1 : Fin n).1 = i.1 + 1 := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)]
        by_cases hik : i.1 + 1 < k
        · have hilt : i.1 < k := by omega
          exact (hadjP _ _ (by simp [φ, flipV, hilt, hi_succ, hik, flipEdge, edgeP, hi1])).reachable
        · by_cases hieqk : i.1 + 1 = k
          · have hilt : i.1 < k := by omega
            have h_eq : i + 1 = ⟨k, hk_lt⟩ := by ext; rw [hi_succ, hieqk]
            have hstep : (Hp n A).Adj (φ (i, 1)) (⟨k, hk_lt⟩, 0) := by
              apply hadjP; simp [φ, flipV, hilt, flipEdge, edgeP, h_eq]
            have h_back : (Hp n A).Reachable (⟨k, hk_lt⟩, 0) (φ (i + 1, 1)) := by
              simp only [φ, flipV, h_eq, Nat.lt_irrefl, ↓reduceIte]
              exact hrungP.reachable
            simpa [hi1] using hstep.reachable.trans h_back
          · have hnot1 : ¬ (i.1 < k) := by omega
            have hnot2 : ¬ ((i + 1 : Fin n).1 < k) := by omega
            exact (hadjP _ _ (by simp [φ, flipV, hnot1, hnot2, flipEdge, edgeP, hi1])).reachable
    · refine flip_sym2_step (Hp n A) φ heq ?_
      apply SimpleGraph.Adj.reachable; apply hadjP
      by_cases hilt : i.1 < k <;> simp [φ, flipV, hilt, flipEdge, edgeP, Sym2.eq_swap]
  intro u v
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (hfwd _ _ hadj).trans ih
  · rintro ⟨w⟩
    have hwalk : ∀ a b, (Hm n A').Walk a b → (Hp n A).Reachable (φ a) (φ b) := by
      intro a b w'
      induction w' with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hadj _ ih => exact (hbwd _ _ hadj).trans ih
    simpa [φ, flipV_involutive] using hwalk (φ u) (φ v) w

private def fstE (n : ℕ) : Fin n × Fin 3 → Fin n × Fin 2
  | (i, 0) => (i, 0)
  | (i, 1) => (i, 1)
  | (i, 2) => (i, 0)

private def sndP (n : ℕ) [NeZero n] : Fin n × Fin 3 → Fin n × Fin 2
  | (i, 0) => (i + 1, 0)
  | (i, 1) => (i + 1, 1)
  | (i, 2) => (i, 1)

private def sndM (n : ℕ) [NeZero n] : Fin n × Fin 3 → Fin n × Fin 2
  | (i, 0) => (i + 1, if i.1 + 1 = n then 1 else 0)
  | (i, 1) => (i + 1, if i.1 + 1 = n then 0 else 1)
  | (i, 2) => (i, 1)

private lemma edgeP_eq_mk {n : ℕ} [NeZero n] (ic : Fin n × Fin 3) :
    edgeP n ic = s(fstE n ic, sndP n ic) := by
  rcases ic with ⟨i, c⟩; fin_cases c <;> rfl

private lemma edgeM_eq_mk {n : ℕ} [NeZero n] (ic : Fin n × Fin 3) :
    edgeM n ic = s(fstE n ic, sndM n ic) := by
  rcases ic with ⟨i, c⟩; fin_cases c <;> rfl

private lemma cycComps_flip_eq {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (A : Finset (Fin n × Fin 3)) (h : ¬ allRungs n ⊆ A) :
    cycComps (Hp n A) = cycComps (Hm n (flipSet A h)) := by
  classical
  let k := firstRung A h
  let A' := flipSet A h
  let φ := flipV n k
  have hreach := flip_reach_iff hn A h
  let toC : (Hp n A).ConnectedComponent → (Hm n A').ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun v => (Hm n A').connectedComponentMk (φ v))
      fun u v p _ => SimpleGraph.ConnectedComponent.sound ((hreach u v).mp p.reachable)
  let invC : (Hm n A').ConnectedComponent → (Hp n A).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift (fun v' => (Hp n A).connectedComponentMk (φ v'))
      fun u' v' p _ => SimpleGraph.ConnectedComponent.sound (by
        rw [hreach]
        simpa [A', k, φ, flipV_involutive] using p.reachable)
  let compEquiv : (Hp n A).ConnectedComponent ≃ (Hm n A').ConnectedComponent :=
    { toFun := toC
      invFun := invC
      left_inv C := by
        induction C using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          simp only [toC, invC, SimpleGraph.ConnectedComponent.lift_mk, φ, flipV_involutive]
      right_inv C' := by
        induction C' using SimpleGraph.ConnectedComponent.ind with
        | _ v' =>
          simp only [toC, invC, SimpleGraph.ConnectedComponent.lift_mk, φ, flipV_involutive] }
  have hsupp_iff : ∀ (C : (Hp n A).ConnectedComponent) (v : Fin n × Fin 2),
      v ∈ C.supp ↔ φ v ∈ (compEquiv C).supp := by
    intro C v
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ w =>
      change (Hp n A).connectedComponentMk v = (Hp n A).connectedComponentMk w ↔
        (Hm n A').connectedComponentMk (φ v) = toC ((Hp n A).connectedComponentMk w)
      simp only [toC, SimpleGraph.ConnectedComponent.lift_mk, SimpleGraph.ConnectedComponent.eq]
      exact hreach v w
  have hequiv_acyc : ∀ C : (Hp n A).ConnectedComponent,
      ((Hp n A).induce C.supp).IsAcyclic ↔ ((Hm n A').induce (compEquiv C).supp).IsAcyclic := by
    intro C
    let C' := compEquiv C
    have hV : Nat.card C.supp = Nat.card C'.supp := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      refine Fintype.card_congr
        { toFun := fun v => ⟨φ v.1, (hsupp_iff C v.1).mp v.2⟩
          invFun := fun v' => ⟨φ v'.1, (hsupp_iff C (φ v'.1)).mpr (by
            simp only [φ, flipV_involutive]; exact v'.2)⟩
          left_inv := fun v => Subtype.ext (flipV_involutive n k v.1)
          right_inv := fun v' => Subtype.ext (flipV_involutive n k v'.1) }
    let S₁ := {ic : Fin n × Fin 3 // ic ∉ A ∧ fstE n ic ∈ C.supp}
    let S₂ := {ic : Fin n × Fin 3 // ic ∉ A' ∧ fstE n ic ∈ C'.supp}
    have hE1 : Nat.card ((Hp n A).induce C.supp).edgeSet = Nat.card S₁ := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      symm
      let g : S₁ → ((Hp n A).induce C.supp).edgeSet := fun x =>
        have hadj : (Hp n A).Adj (fstE n x.1) (sndP n x.1) := by
          rw [hp_adj_iff hn]; exact ⟨x.1, x.2.1, (edgeP_eq_mk x.1).symm⟩
        have hsnd : sndP n x.1 ∈ C.supp := C.mem_supp_of_adj_mem_supp x.2.2 hadj
        ⟨s(⟨fstE n x.1, x.2.2⟩, ⟨sndP n x.1, hsnd⟩), hadj⟩
      refine Fintype.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
      · intro x y hxy
        have h1 := congrArg (Sym2.map Subtype.val ∘ Subtype.val) hxy
        simp only [g, Function.comp_apply, Sym2.map_mk, ← edgeP_eq_mk] at h1
        exact Subtype.ext (edgeP_inj hn h1)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          change (Hp n A).Adj u.1 v.1 at he
          rw [hp_adj_iff hn] at he
          rcases he with ⟨ic, hnot, heq⟩
          have hmem : fstE n ic ∈ C.supp := by
            rw [edgeP_eq_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨hu, _⟩ | ⟨_, hv⟩
            · rw [← hu]; exact u.2
            · rw [← hv]; exact v.2
          have hadj : (Hp n A).Adj (fstE n ic) (sndP n ic) := by
            rw [hp_adj_iff hn]; exact ⟨ic, hnot, (edgeP_eq_mk ic).symm⟩
          have hsnd : sndP n ic ∈ C.supp := C.mem_supp_of_adj_mem_supp hmem hadj
          refine ⟨⟨ic, hnot, hmem⟩, Subtype.ext ?_⟩
          have hmap : Sym2.map Subtype.val s(⟨fstE n ic, hmem⟩, ⟨sndP n ic, hsnd⟩) =
              Sym2.map Subtype.val s(u, v) := by
            simp only [Sym2.map_mk, ← edgeP_eq_mk, heq]
          exact Sym2.map.injective Subtype.val_injective hmap
    have hE2 : Nat.card ((Hm n A').induce C'.supp).edgeSet = Nat.card S₂ := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      symm
      let g : S₂ → ((Hm n A').induce C'.supp).edgeSet := fun x =>
        have hadj : (Hm n A').Adj (fstE n x.1) (sndM n x.1) := by
          rw [hm_adj_iff hn]; exact ⟨x.1, x.2.1, (edgeM_eq_mk x.1).symm⟩
        have hsnd : sndM n x.1 ∈ C'.supp := C'.mem_supp_of_adj_mem_supp x.2.2 hadj
        ⟨s(⟨fstE n x.1, x.2.2⟩, ⟨sndM n x.1, hsnd⟩), hadj⟩
      refine Fintype.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
      · intro x y hxy
        have h1 := congrArg (Sym2.map Subtype.val ∘ Subtype.val) hxy
        simp only [g, Function.comp_apply, Sym2.map_mk, ← edgeM_eq_mk] at h1
        exact Subtype.ext (edgeM_inj hn h1)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
          rw [SimpleGraph.mem_edgeSet] at he
          change (Hm n A').Adj u.1 v.1 at he
          rw [hm_adj_iff hn] at he
          rcases he with ⟨ic, hnot, heq⟩
          have hmem : fstE n ic ∈ C'.supp := by
            rw [edgeM_eq_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨hu, _⟩ | ⟨_, hv⟩
            · rw [← hu]; exact u.2
            · rw [← hv]; exact v.2
          have hadj : (Hm n A').Adj (fstE n ic) (sndM n ic) := by
            rw [hm_adj_iff hn]; exact ⟨ic, hnot, (edgeM_eq_mk ic).symm⟩
          have hsnd : sndM n ic ∈ C'.supp := C'.mem_supp_of_adj_mem_supp hmem hadj
          refine ⟨⟨ic, hnot, hmem⟩, Subtype.ext ?_⟩
          have hmap : Sym2.map Subtype.val s(⟨fstE n ic, hmem⟩, ⟨sndM n ic, hsnd⟩) =
              Sym2.map Subtype.val s(u, v) := by
            simp only [Sym2.map_mk, ← edgeM_eq_mk, heq]
          exact Sym2.map.injective Subtype.val_injective hmap
    have hS : Nat.card S₁ = Nat.card S₂ := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      have hmem_iff : ∀ ic : Fin n × Fin 3, ic ∉ A →
          (fstE n ic ∈ C.supp ↔ fstE n (flipEdge n k ic) ∈ C'.supp) := by
        intro ic hnot
        rcases ic with ⟨i, ⟨cv, hcv⟩⟩
        interval_cases cv
        · change fstE n (i, 0) ∈ C.supp ↔ fstE n (flipEdge n k (i, 0)) ∈ C'.supp
          rw [fstE, hsupp_iff C (i, 0)]
          by_cases hi : i.1 < k <;> simp [φ, flipV, flipEdge, fstE, hi, C']
        · change fstE n (i, 1) ∈ C.supp ↔ fstE n (flipEdge n k (i, 1)) ∈ C'.supp
          rw [fstE, hsupp_iff C (i, 1)]
          by_cases hi : i.1 < k <;> simp [φ, flipV, flipEdge, fstE, hi, C']
        · change fstE n (i, 2) ∈ C.supp ↔ fstE n (flipEdge n k (i, 2)) ∈ C'.supp
          rw [fstE, hsupp_iff C (i, 0)]
          simp only [flipEdge_rung, fstE]
          have hnot' : (i, (2 : Fin 3)) ∉ A' := by
            rwa [← flipEdge_rung n k i, mem_flipSet_iff]
          have hadj2 : (Hm n A').Adj (i, 0) (i, 1) := by
            rw [hm_adj_iff hn]; exact ⟨(i, 2), hnot', rfl⟩
          by_cases hi : i.1 < k
          · simp only [φ, flipV, hi, ↓reduceIte, Fin.val_zero, Nat.sub_zero]
            exact C'.mem_supp_congr_adj hadj2 |>.symm
          · simp [φ, flipV, hi, C']
      refine Fintype.card_congr (Equiv.ofBijective (fun x : S₁ =>
        (⟨flipEdge n k x.1, (mem_flipSet_iff A h x.1).not.mpr x.2.1,
          (hmem_iff x.1 x.2.1).mp x.2.2⟩ : S₂)) ⟨?_, ?_⟩)
      · intro x y hxy
        have h1 := congrArg Subtype.val hxy
        exact Subtype.ext (Function.Involutive.injective (flipEdge_involutive n k) h1)
      · rintro ⟨ic', hnot', hmem'⟩
        let ic := flipEdge n k ic'
        have hnot : ic ∉ A := by
          intro hm; apply hnot'
          rw [← flipEdge_involutive n k ic', mem_flipSet_iff]; exact hm
        have hmem : fstE n ic ∈ C.supp := by
          rw [hmem_iff ic hnot]
          simpa [ic, flipEdge_involutive] using hmem'
        exact ⟨⟨ic, hnot, hmem⟩, Subtype.ext (flipEdge_involutive n k ic')⟩
    have hE : Nat.card ((Hp n A).induce C.supp).edgeSet =
        Nat.card ((Hm n A').induce C'.supp).edgeSet :=
      hE1.trans (hS.trans hE2.symm)
    have hT1 := SimpleGraph.isTree_iff_connected_and_card (G := (Hp n A).induce C.supp)
    have hT2 := SimpleGraph.isTree_iff_connected_and_card (G := (Hm n A').induce C'.supp)
    have hc1 := C.connected_toSimpleGraph
    have hc2 := C'.connected_toSimpleGraph
    constructor
    · intro ha
      have ht1 : ((Hp n A).induce C.supp).IsTree := ⟨hc1, ha⟩
      have hcard1 := (hT1.mp ht1).2
      rw [hE, hV] at hcard1
      exact (hT2.mpr ⟨hc2, hcard1⟩).isAcyclic
    · intro ha
      have ht2 : ((Hm n A').induce C'.supp).IsTree := ⟨hc2, ha⟩
      have hcard2 := (hT2.mp ht2).2
      rw [← hE, ← hV] at hcard2
      exact (hT1.mpr ⟨hc1, hcard2⟩).isAcyclic
  unfold cycComps
  refine Set.ncard_congr (fun C _ => compEquiv C) ?_ ?_ ?_
  · intro C hC
    simp only [Set.mem_ofPred_eq] at hC ⊢
    rwa [← hequiv_acyc C]
  · intro C₁ _ C₂ _ h12
    exact compEquiv.injective h12
  · intro C' hC'
    refine ⟨compEquiv.symm C', ?_, by simp⟩
    simp only [Set.mem_ofPred_eq] at hC' ⊢
    rwa [hequiv_acyc (compEquiv.symm C'), Equiv.apply_symm_apply]

end FlipBijection

theorem OMA.solution : type_of% @OMA.S_oeis_a378311.main := by
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  rw [← cyclicCutCount_congr (GpIsoPrism hn), ← cyclicCutCount_congr (GmIsoMoebius hn)]
  rw [cyclicCutCount_Gp hn, cyclicCutCount_Gm hn]
  let P_all : Set (Finset (Fin n × Fin 3)) :=
    {A | allRungs n ⊆ A ∧ 2 ≤ cycComps (Hp n A)}
  let P_part : Set (Finset (Fin n × Fin 3)) :=
    {A | ¬ allRungs n ⊆ A ∧ 2 ≤ cycComps (Hp n A)}
  let M_all : Set (Finset (Fin n × Fin 3)) :=
    {A | allRungs n ⊆ A ∧ 2 ≤ cycComps (Hm n A)}
  let M_part : Set (Finset (Fin n × Fin 3)) :=
    {A | ¬ allRungs n ⊆ A ∧ 2 ≤ cycComps (Hm n A)}
  have hP_union : {A : Finset (Fin n × Fin 3) | 2 ≤ cycComps (Hp n A)} = P_all ∪ P_part := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_union, P_all, P_part]; tauto
  have hM_union : {A : Finset (Fin n × Fin 3) | 2 ≤ cycComps (Hm n A)} = M_all ∪ M_part := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_union, M_all, M_part]; tauto
  have hP_disj : Disjoint P_all P_part :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1.1
  have hM_disj : Disjoint M_all M_part :=
    Set.disjoint_left.mpr fun _ h1 h2 => h2.1 h1.1
  have hP_all : P_all = {allRungs n} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, P_all]
    constructor
    · rintro ⟨hsub, hcyc⟩
      exact (allRungs_Hp_cut_iff hn A hsub).mp hcyc
    · rintro rfl
      exact ⟨Finset.Subset.rfl,
        (allRungs_Hp_cut_iff hn (allRungs n) Finset.Subset.rfl).mpr rfl⟩
  have hM_all : M_all = ∅ := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, M_all]
    exact fun hsub => allRungs_Hm_not_cut hn A hsub
  have hpart : P_part.ncard = M_part.ncard := by
    refine Set.ncard_congr (fun A hA => flipSet A hA.1) ?_ ?_ ?_
    · rintro A ⟨hnot, hcyc⟩
      refine ⟨flipSet_not_allRungs A hnot, ?_⟩
      rwa [← cycComps_flip_eq hn A hnot]
    · intro A₁ A₂ hA₁ hA₂ heq
      have hcongr : ∀ {S₁ S₂ : Finset (Fin n × Fin 3)} (hs₁ : ¬ allRungs n ⊆ S₁)
          (hs₂ : ¬ allRungs n ⊆ S₂), S₁ = S₂ → flipSet S₁ hs₁ = flipSet S₂ hs₂ := by
        rintro S _ hs₁ hs₂ rfl; rfl
      rw [← flipSet_involutive A₁ hA₁.1, ← flipSet_involutive A₂ hA₂.1]
      exact hcongr _ _ heq
    · rintro B ⟨hnotB, hcycB⟩
      let A := flipSet B hnotB
      have hnotA : ¬ allRungs n ⊆ A := flipSet_not_allRungs B hnotB
      have hB_eq : flipSet A hnotA = B := flipSet_involutive B hnotB
      refine ⟨A, ⟨hnotA, ?_⟩, hB_eq⟩
      rw [cycComps_flip_eq hn A hnotA]
      rwa [hB_eq]
  rw [hP_union, hM_union, Set.ncard_union_eq hP_disj, Set.ncard_union_eq hM_disj,
    hP_all, hM_all, Set.ncard_singleton, Set.ncard_empty, zero_add, hpart, add_comm]
