import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1
import Mathlib

/-!
Interval-graph reconstruction on `Fin n`: Kelly degree reconstruction, extreme-degree cases, and `n = 3`.

Proves canonical `Fin n` transport, Kelly's edge-count and degree-correspondence lemmas (`3 ≤ n`),
complete reconstruction when a vertex is isolated or universal, and the full `n = 3` case,
splitting `4 ≤ n` interval graphs without isolated or universal vertices into disconnected (`H1`)
and connected (`H2`, Heinrich–Kiyomi–Otachi–Schweitzer 2025, Theorem 1) cases.
-/

namespace OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1

open SimpleGraph ReconstructionConjecture

private lemma ncard_dirEdges_iso {X Y : Type*} {K₁ : SimpleGraph X} {K₂ : SimpleGraph Y}
    (f : K₁ ≃g K₂) :
    {p : X × X | K₁.Adj p.1 p.2}.ncard = {q : Y × Y | K₂.Adj q.1 q.2}.ncard := by
  let ef : X × X ≃ Y × Y := Equiv.prodCongr f.toEquiv f.toEquiv
  have himg : ef '' {p : X × X | K₁.Adj p.1 p.2} = {q : Y × Y | K₂.Adj q.1 q.2} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact f.map_rel_iff.mpr hp
    · intro hq
      refine ⟨ef.symm q, ?_, ef.apply_symm_apply q⟩
      exact f.symm.map_rel_iff.mpr hq
  rw [← himg, Set.ncard_image_of_injective _ ef.injective]

private lemma kelly_degrees_eq {n : ℕ} (hn : 3 ≤ n) (G H : SimpleGraph (Fin n))
    (σ : Fin n ≃ Fin n)
    (cards : ∀ v : Fin n, Nonempty (G.induce {v}ᶜ ≃g H.induce {σ v}ᶜ)) :
    ∀ v : Fin n,
      {u : Fin n | G.Adj v u}.ncard = {w : Fin n | H.Adj (σ v) w}.ncard := by
  classical
  let adjF (K : SimpleGraph (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p => K.Adj p.1 p.2)
  let degF (K : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    (Finset.univ.filter (fun u => K.Adj v u)).card
  let cardDel (K : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
    {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) | (K.induce {v}ᶜ).Adj q.1 q.2}.ncard
  have hdeg_ncard : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      {u : Fin n | K.Adj v u}.ncard = degF K v := by
    intro K v
    have hset : {u : Fin n | K.Adj v u} = ((Finset.univ.filter (fun u => K.Adj v u) : Finset (Fin n)) : Set (Fin n)) := by
      ext u
      simp
    rw [hset, Set.ncard_coe_finset]
  have hcardDel_eq : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v = ((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)).card := by
    intro K v
    let emb : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) → Fin n × Fin n :=
      fun q => (q.1.1, q.2.1)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨⟨a₁, _⟩, ⟨b₁, _⟩⟩ ⟨⟨a₂, _⟩, ⟨b₂, _⟩⟩ h
      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      rfl
    have himg : emb '' {q : ({v}ᶜ : Set (Fin n)) × ({v}ᶜ : Set (Fin n)) |
        (K.induce {v}ᶜ).Adj q.1 q.2} =
        (((adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v) : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hadj, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, hx, hy⟩)
      · intro hmem
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hmem) with ⟨hadj_mem, ha, hb⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), (Finset.mem_filter.mp hadj_mem).2, rfl⟩
    dsimp only [cardDel]
    rw [← Set.ncard_image_of_injective _ hemb_inj, himg, Set.ncard_coe_finset]
  have hpart : ∀ (K : SimpleGraph (Fin n)) (v : Fin n),
      cardDel K v + 2 * degF K v = (adjF K).card := by
    intro K v
    rw [hcardDel_eq K v]
    let S₀ := (adjF K).filter (fun p => p.1 ≠ v ∧ p.2 ≠ v)
    let S₁ := (adjF K).filter (fun p => p.1 = v)
    let S₂ := (adjF K).filter (fun p => p.2 = v)
    have hdisj₀₁ : Disjoint S₀ S₁ :=
      Finset.disjoint_left.mpr fun p hp₀ hp₁ => (Finset.mem_filter.mp hp₀).2.1 (Finset.mem_filter.mp hp₁).2
    have hdisj₀₂ : Disjoint (S₀ ∪ S₁) S₂ := by
      refine Finset.disjoint_left.mpr fun p hp₀₁ hp₂ => ?_
      have hp2 : p.2 = v := (Finset.mem_filter.mp hp₂).2
      rcases Finset.mem_union.mp hp₀₁ with hp₀ | hp₁
      · exact (Finset.mem_filter.mp hp₀).2.2 hp2
      · have hp1 : p.1 = v := (Finset.mem_filter.mp hp₁).2
        have hadj : K.Adj p.1 p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
        rw [hp1, hp2] at hadj
        exact K.irrefl hadj
    have hunion : S₀ ∪ S₁ ∪ S₂ = adjF K := by
      ext p
      simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
      · intro hp
        by_cases h1 : p.1 = v
        · exact Or.inl (Or.inr ⟨hp, h1⟩)
        · by_cases h2 : p.2 = v
          · exact Or.inr ⟨hp, h2⟩
          · exact Or.inl (Or.inl ⟨hp, h1, h2⟩)
    have hc₁ : S₁.card = degF K v := by
      have himg : (Finset.univ.filter (fun u => K.Adj v u)).image (fun u => (v, u)) = S₁ := by
        ext ⟨a, b⟩
        simp only [S₁, adjF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨u, hadj, rfl, rfl⟩
          exact ⟨hadj, rfl⟩
        · rintro ⟨hadj, rfl⟩
          exact ⟨b, hadj, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    have hc₂ : S₂.card = degF K v := by
      have himg : (Finset.univ.filter (fun u => K.Adj v u)).image (fun u => (u, v)) = S₂ := by
        ext ⟨a, b⟩
        simp only [S₂, adjF, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨u, hadj, rfl, rfl⟩
          exact ⟨hadj.symm, rfl⟩
        · rintro ⟨hadj, rfl⟩
          exact ⟨a, hadj.symm, rfl, rfl⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
    have hcards := Finset.card_union_of_disjoint hdisj₀₂
    rw [hunion, Finset.card_union_of_disjoint hdisj₀₁, hc₁, hc₂] at hcards
    change S₀.card + 2 * degF K v = (adjF K).card
    omega
  have hsum_deg : ∀ K : SimpleGraph (Fin n), ∑ v : Fin n, degF K v = (adjF K).card := by
    intro K
    have hbi : (Finset.univ : Finset (Fin n)).biUnion
        (fun v => (Finset.univ.filter (fun u => K.Adj v u)).image (fun u => (v, u))) = adjF K := by
      ext ⟨a, b⟩
      simp [adjF]
    rw [← hbi, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => ?_
      rcases Finset.mem_image.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hkelly_sum : ∀ K : SimpleGraph (Fin n),
      ∑ v : Fin n, cardDel K v = (n - 2) * (adjF K).card := by
    intro K
    have hs : ∑ v : Fin n, (cardDel K v + 2 * degF K v) = ∑ _v : Fin n, (adjF K).card :=
      Finset.sum_congr rfl (fun v _ => hpart K v)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg K, Finset.sum_const,
      Finset.card_fin, smul_eq_mul] at hs
    have hsub : (n - 2) * (adjF K).card + 2 * (adjF K).card = n * (adjF K).card := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : 2 ≤ n)]
    omega
  have hcardDel_GH : ∀ v : Fin n, cardDel G v = cardDel H (σ v) := by
    intro v
    rcases cards v with ⟨fv⟩
    exact ncard_dirEdges_iso fv
  have hsum_GH : ∑ v : Fin n, cardDel G v = ∑ w : Fin n, cardDel H w := by
    calc ∑ v : Fin n, cardDel G v
        = ∑ v : Fin n, cardDel H (σ v) := Finset.sum_congr rfl fun v _ => hcardDel_GH v
      _ = ∑ w : Fin n, cardDel H w := Equiv.sum_comp σ (cardDel H)
  have hadj_eq : (adjF G).card = (adjF H).card := by
    rw [hkelly_sum G, hkelly_sum H] at hsum_GH
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - 2) hsum_GH
  intro v
  rw [hdeg_ncard G v, hdeg_ncard H (σ v)]
  have hpG := hpart G v
  have hpH := hpart H (σ v)
  have hcGH := hcardDel_GH v
  omega

private lemma extend_card_iso {n : ℕ} {G H : SimpleGraph (Fin n)} {v₀ w₀ : Fin n}
    (f₀ : G.induce {v₀}ᶜ ≃g H.induce {w₀}ᶜ)
    (hext : (∀ x : Fin n, ¬ G.Adj v₀ x) ∧ (∀ y : Fin n, ¬ H.Adj w₀ y) ∨
            (∀ x : Fin n, x ≠ v₀ → G.Adj v₀ x) ∧ (∀ y : Fin n, y ≠ w₀ → H.Adj w₀ y)) :
    Nonempty (G ≃g H) := by
  classical
  let toF : Fin n → Fin n := fun x => if hx : x = v₀ then w₀ else (f₀ ⟨x, hx⟩).1
  let invF : Fin n → Fin n := fun y => if hy : y = w₀ then v₀ else (f₀.symm ⟨y, hy⟩).1
  have hleft : Function.LeftInverse invF toF := by
    intro x
    dsimp only [toF, invF]
    by_cases hx : x = v₀
    · subst hx; simp
    · have hne : (f₀ ⟨x, hx⟩).1 ≠ w₀ := (f₀ ⟨x, hx⟩).2
      simp only [hx, dite_false, hne]
      exact congrArg Subtype.val (f₀.symm_apply_apply ⟨x, hx⟩)
  have hright : Function.RightInverse invF toF := by
    intro y
    dsimp only [toF, invF]
    by_cases hy : y = w₀
    · subst hy; simp
    · have hne : (f₀.symm ⟨y, hy⟩).1 ≠ v₀ := (f₀.symm ⟨y, hy⟩).2
      simp only [hy, dite_false, hne]
      exact congrArg Subtype.val (f₀.apply_symm_apply ⟨y, hy⟩)
  let eqv : Fin n ≃ Fin n := ⟨toF, invF, hleft, hright⟩
  refine ⟨⟨eqv, ?_⟩⟩
  intro a b
  change H.Adj (toF a) (toF b) ↔ G.Adj a b
  by_cases ha : a = v₀ <;> by_cases hb : b = v₀
  · subst ha; subst hb
    exact iff_of_false H.irrefl G.irrefl
  · subst ha
    have hfb_ne : (f₀ ⟨b, hb⟩).1 ≠ w₀ := (f₀ ⟨b, hb⟩).2
    dsimp only [toF]
    simp only [dite_true, hb, dite_false]
    rcases hext with ⟨hG0, hH0⟩ | ⟨hG1, hH1⟩
    · exact iff_of_false (hH0 _) (hG0 _)
    · exact iff_of_true (hH1 _ hfb_ne) (hG1 _ hb)
  · subst hb
    have hfa_ne : (f₀ ⟨a, ha⟩).1 ≠ w₀ := (f₀ ⟨a, ha⟩).2
    dsimp only [toF]
    simp only [ha, dite_false, dite_true]
    rcases hext with ⟨hG0, hH0⟩ | ⟨hG1, hH1⟩
    · exact iff_of_false (fun h => hH0 _ h.symm) (fun h => hG0 _ h.symm)
    · exact iff_of_true (hH1 _ hfa_ne).symm (hG1 _ ha).symm
  · dsimp only [toF]
    simp only [ha, hb, dite_false]
    exact f₀.map_rel_iff

private lemma no_deg_one_fin3 (G : SimpleGraph (Fin 3))
    (hreg1 : ∀ v : Fin 3, (∃ u : Fin 3, G.Adj v u) ∧ (∃ u : Fin 3, u ≠ v ∧ ¬ G.Adj v u)) :
    False := by
  classical
  have hdeg1 : ∀ v : Fin 3, (Finset.univ.filter (fun u : Fin 3 => G.Adj v u)).card = 1 := by
    intro v
    rcases hreg1 v with ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂_ne, hu₂_nadj⟩⟩
    have hge1 : 1 ≤ (Finset.univ.filter (fun u : Fin 3 => G.Adj v u)).card :=
      Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, hu₁⟩⟩
    have hsub : Finset.univ.filter (fun u : Fin 3 => G.Adj v u) ⊆ (Finset.univ.erase v).erase u₂ := by
      intro x hx
      have hadj : G.Adj v x := (Finset.mem_filter.mp hx).2
      have hxv : x ≠ v := (G.ne_of_adj hadj).symm
      have hxu₂ : x ≠ u₂ := fun h => hu₂_nadj (h ▸ hadj)
      exact Finset.mem_erase.mpr ⟨hxu₂, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩⟩
    have hcard_er : ((Finset.univ.erase v).erase u₂).card = 1 := by
      have hu₂_mem : u₂ ∈ (Finset.univ : Finset (Fin 3)).erase v :=
        Finset.mem_erase.mpr ⟨hu₂_ne, Finset.mem_univ u₂⟩
      rw [Finset.card_erase_of_mem hu₂_mem, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_fin]
    have hle1 : (Finset.univ.filter (fun u : Fin 3 => G.Adj v u)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq hcard_er
    omega
  have hsum3 : ∑ v : Fin 3, (Finset.univ.filter (fun u : Fin 3 => G.Adj v u)).card = 3 := by
    simp [hdeg1]
  have hcard_sum : ∀ v : Fin 3,
      (Finset.univ.filter (fun u : Fin 3 => G.Adj v u)).card =
        ∑ u : Fin 3, if G.Adj v u then 1 else 0 := by
    intro v
    rw [Finset.card_filter]
  simp only [hcard_sum, Fin.sum_univ_three] at hsum3
  have h00 : ¬ G.Adj 0 0 := G.irrefl
  have h11 : ¬ G.Adj 1 1 := G.irrefl
  have h22 : ¬ G.Adj 2 2 := G.irrefl
  have h10 : G.Adj 1 0 ↔ G.Adj 0 1 := G.adj_comm 1 0
  have h20 : G.Adj 2 0 ↔ G.Adj 0 2 := G.adj_comm 2 0
  have h21 : G.Adj 2 1 ↔ G.Adj 1 2 := G.adj_comm 2 1
  simp only [h00, h11, h22, h10, h20, h21, ite_false] at hsum3
  omega

/-- Disconnected interval graphs on `Fin n` (`4 ≤ n`) without isolated or universal vertices are reconstructible. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)),
    (∃ left right : Fin n → ℝ, (∀ v, left v ≤ right v) ∧
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    ¬ G.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    Hypomorphic G H → Nonempty (G ≃g H)

/-- Connected interval graphs on `Fin n` (`4 ≤ n`) without isolated or universal vertices are reconstructible. -/
def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G H : SimpleGraph (Fin n)),
    (∃ left right : Fin n → ℝ, (∀ v, left v ≤ right v) ∧
      ∀ x y, G.Adj x y ↔ x ≠ y ∧ left x ≤ right y ∧ left y ≤ right x) →
    G.Connected →
    (∀ v : Fin n, (∃ u, G.Adj v u) ∧ (∃ u, u ≠ v ∧ ¬ G.Adj v u)) →
    Hypomorphic G H → Nonempty (G ≃g H)

theorem main : H1 → H2 → OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1.H1 := by
  classical
  intro h1 h2 V W _ _ hn G H hint hhyp
  let n : ℕ := Fintype.card V
  have hn3 : 3 ≤ n := hn
  let eV : Fin n ≃ V := (Fintype.equivFin V).symm
  let eW : Fin n ≃ W := (Fintype.equivFinOfCardEq hhyp.card_eq.symm).symm
  let G' : SimpleGraph (Fin n) := G.comap eV
  let H' : SimpleGraph (Fin n) := H.comap eW
  have hG'_adj : ∀ x y : Fin n, G'.Adj x y ↔ G.Adj (eV x) (eV y) :=
    fun _ _ => SimpleGraph.comap_adj
  have hH'_adj : ∀ x y : Fin n, H'.Adj x y ↔ H.Adj (eW x) (eW y) :=
    fun _ _ => SimpleGraph.comap_adj
  have hint' : ∃ left' right' : Fin n → ℝ, (∀ v, left' v ≤ right' v) ∧
      ∀ x y, G'.Adj x y ↔ x ≠ y ∧ left' x ≤ right' y ∧ left' y ≤ right' x := by
    rcases hint with ⟨left, right, hlr, hadj_int⟩
    refine ⟨fun v => left (eV v), fun v => right (eV v), fun v => hlr (eV v), fun x y => ?_⟩
    rw [hG'_adj, hadj_int, eV.injective.ne_iff]
  rcases hhyp with ⟨σ, cards⟩
  let σ' : Fin n ≃ Fin n := eV.trans (σ.trans eW.symm)
  have cards' : ∀ i : Fin n, Nonempty (G'.induce {i}ᶜ ≃g H'.induce {σ' i}ᶜ) := by
    intro i
    rcases cards (eV i) with ⟨f_i⟩
    have heW_σ : eW (σ' i) = σ (eV i) := eW.apply_symm_apply (σ (eV i))
    let toS : ({i}ᶜ : Set (Fin n)) → ({σ' i}ᶜ : Set (Fin n)) := fun x =>
      let y := f_i ⟨eV x.1, eV.injective.ne x.2⟩
      ⟨eW.symm y.1, fun (h : eW.symm y.1 = σ' i) =>
        y.2 ((eW.apply_symm_apply y.1).symm.trans ((congrArg eW h).trans heW_σ))⟩
    let invS : ({σ' i}ᶜ : Set (Fin n)) → ({i}ᶜ : Set (Fin n)) := fun z =>
      let u := f_i.symm ⟨eW z.1, fun (h : eW z.1 = σ (eV i)) =>
        z.2 (eW.injective (h.trans heW_σ.symm))⟩
      ⟨eV.symm u.1, fun (h : eV.symm u.1 = i) =>
        u.2 ((eV.apply_symm_apply u.1).symm.trans (congrArg eV h))⟩
    have hlS : Function.LeftInverse invS toS := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      dsimp only [toS, invS]
      simp only [eW.apply_symm_apply]
      have hsub : f_i.symm (f_i ⟨eV x, eV.injective.ne hx⟩) = ⟨eV x, eV.injective.ne hx⟩ :=
        f_i.symm_apply_apply _
      have hval : (f_i.symm (f_i ⟨eV x, eV.injective.ne hx⟩)).1 = eV x :=
        congrArg Subtype.val hsub
      rw [hval, eV.symm_apply_apply]
    have hrS : Function.RightInverse invS toS := by
      rintro ⟨z, hz⟩
      apply Subtype.ext
      dsimp only [toS, invS]
      simp only [eV.apply_symm_apply]
      have hsub : f_i (f_i.symm ⟨eW z, fun h => hz (eW.injective (h.trans heW_σ.symm))⟩) =
          ⟨eW z, fun h => hz (eW.injective (h.trans heW_σ.symm))⟩ :=
        f_i.apply_symm_apply _
      have hval : (f_i (f_i.symm ⟨eW z, fun h => hz (eW.injective (h.trans heW_σ.symm))⟩)).1 = eW z :=
        congrArg Subtype.val hsub
      rw [hval, eW.symm_apply_apply]
    refine ⟨⟨⟨toS, invS, hlS, hrS⟩, ?_⟩⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    change H'.Adj (toS ⟨a, ha⟩).1 (toS ⟨b, hb⟩).1 ↔ G'.Adj a b
    rw [hH'_adj, hG'_adj]
    dsimp only [toS]
    simp only [eW.apply_symm_apply]
    exact f_i.map_rel_iff
  have hhyp' : Hypomorphic G' H' := ⟨σ', cards'⟩
  have hlift : Nonempty (G' ≃g H') → Nonempty (G ≃g H) := by
    rintro ⟨φ⟩
    refine ⟨⟨eV.symm.trans (φ.toEquiv.trans eW), ?_⟩⟩
    intro x y
    change H.Adj (eW (φ (eV.symm x))) (eW (φ (eV.symm y))) ↔ G.Adj x y
    rw [← hH'_adj, φ.map_rel_iff, hG'_adj, eV.apply_symm_apply, eV.apply_symm_apply]
  apply hlift
  have hdeg_eq := kelly_degrees_eq hn3 G' H' σ' cards'
  by_cases hiso : ∃ v₀ : Fin n, ¬ ∃ u : Fin n, G'.Adj v₀ u
  · rcases hiso with ⟨v₀, hv₀⟩
    rcases cards' v₀ with ⟨f₀⟩
    have hG0 : ∀ x : Fin n, ¬ G'.Adj v₀ x := fun x hx => hv₀ ⟨x, hx⟩
    have hdeg0 : {u : Fin n | G'.Adj v₀ u}.ncard = 0 := by
      have hempty : {u : Fin n | G'.Adj v₀ u} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr hG0
      rw [hempty, Set.ncard_empty]
    have hH_ncard0 : {w : Fin n | H'.Adj (σ' v₀) w}.ncard = 0 :=
      (hdeg_eq v₀).symm.trans hdeg0
    have hH_empty : {w : Fin n | H'.Adj (σ' v₀) w} = ∅ :=
      (Set.ncard_eq_zero (s := {w : Fin n | H'.Adj (σ' v₀) w})).mp hH_ncard0
    have hH0 : ∀ y : Fin n, ¬ H'.Adj (σ' v₀) y :=
      Set.eq_empty_iff_forall_notMem.mp hH_empty
    exact extend_card_iso f₀ (Or.inl ⟨hG0, hH0⟩)
  · by_cases huniv : ∃ v₀ : Fin n, ¬ ∃ u : Fin n, u ≠ v₀ ∧ ¬ G'.Adj v₀ u
    · rcases huniv with ⟨v₀, hv₀⟩
      rcases cards' v₀ with ⟨f₀⟩
      have hG1 : ∀ x : Fin n, x ≠ v₀ → G'.Adj v₀ x := by
        intro x hx
        by_contra hna
        exact hv₀ ⟨x, hx, hna⟩
      have hG_set : {u : Fin n | G'.Adj v₀ u} = ({v₀}ᶜ : Set (Fin n)) := by
        ext x
        change G'.Adj v₀ x ↔ x ≠ v₀
        exact ⟨fun h => (G'.ne_of_adj h).symm, hG1 x⟩
      have hcompl_card : ({v₀}ᶜ : Set (Fin n)).ncard = n - 1 := by
        have hcoe : ({v₀}ᶜ : Set (Fin n)) = (((Finset.univ.erase v₀) : Finset (Fin n)) : Set (Fin n)) := by
          ext x
          simp
        rw [hcoe, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ v₀),
          Finset.card_fin]
      have hH_ncard : {w : Fin n | H'.Adj (σ' v₀) w}.ncard = n - 1 := by
        rw [← hdeg_eq v₀, hG_set, hcompl_card]
      have hH_finset_sub : Finset.univ.filter (fun w : Fin n => H'.Adj (σ' v₀) w) ⊆
          Finset.univ.erase (σ' v₀) := by
        intro w hw
        exact Finset.mem_erase.mpr ⟨(H'.ne_of_adj (Finset.mem_filter.mp hw).2).symm, Finset.mem_univ w⟩
      have hH_fcard : (Finset.univ.filter (fun w : Fin n => H'.Adj (σ' v₀) w)).card = n - 1 := by
        have hcoe : (((Finset.univ.filter (fun w : Fin n => H'.Adj (σ' v₀) w)) : Finset (Fin n)) : Set (Fin n)) =
            {w : Fin n | H'.Adj (σ' v₀) w} := by
          ext w
          simp
        rw [← Set.ncard_coe_finset, hcoe, hH_ncard]
      have hH_er_card : ((Finset.univ : Finset (Fin n)).erase (σ' v₀)).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      have hH_eq : Finset.univ.filter (fun w : Fin n => H'.Adj (σ' v₀) w) =
          Finset.univ.erase (σ' v₀) :=
        Finset.eq_of_subset_of_card_le hH_finset_sub (by omega)
      have hH1 : ∀ y : Fin n, y ≠ σ' v₀ → H'.Adj (σ' v₀) y := by
        intro y hy
        have hmem : y ∈ (Finset.univ : Finset (Fin n)).erase (σ' v₀) :=
          Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩
        rw [← hH_eq] at hmem
        exact (Finset.mem_filter.mp hmem).2
      exact extend_card_iso f₀ (Or.inr ⟨hG1, hH1⟩)
    · have hreg : ∀ v : Fin n, (∃ u : Fin n, G'.Adj v u) ∧ (∃ u : Fin n, u ≠ v ∧ ¬ G'.Adj v u) := by
        intro v
        refine ⟨?_, ?_⟩
        · by_contra hno
          exact hiso ⟨v, hno⟩
        · by_contra hno
          exact huniv ⟨v, hno⟩
      by_cases hn4 : n = 3
      · exfalso
        let eq3 : Fin 3 ≃ Fin n := finCongr hn4.symm
        let G3 : SimpleGraph (Fin 3) := G'.comap eq3
        have hreg3 : ∀ v : Fin 3, (∃ u : Fin 3, G3.Adj v u) ∧ (∃ u : Fin 3, u ≠ v ∧ ¬ G3.Adj v u) := by
          intro v
          rcases hreg (eq3 v) with ⟨⟨u₁, hu₁⟩, ⟨u₂, hu₂_ne, hu₂_na⟩⟩
          refine ⟨⟨eq3.symm u₁, ?_⟩, ⟨eq3.symm u₂, fun h => hu₂_ne ?_, ?_⟩⟩
          · dsimp only [G3]
            rw [SimpleGraph.comap_adj, eq3.apply_symm_apply]
            exact hu₁
          · calc u₂ = eq3 (eq3.symm u₂) := (eq3.apply_symm_apply u₂).symm
              _ = eq3 v := congrArg eq3 h
          · dsimp only [G3]
            rw [SimpleGraph.comap_adj, eq3.apply_symm_apply]
            exact hu₂_na
        exact no_deg_one_fin3 G3 hreg3
      · have hn_ge4 : 4 ≤ n := by omega
        by_cases hconn : G'.Connected
        · exact h2 n hn_ge4 G' H' hint' hconn hreg hhyp'
        · exact h1 n hn_ge4 G' H' hint' hconn hreg hhyp'

end OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1
