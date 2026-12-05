import OMAStatements.S_arxiv_2206_06881

open Finset OMA.S_arxiv_2206_06881

private def R : Matrix (Fin 3) (Fin 7) (ZMod 2) := !![1, 0, 1, 0, 1, 0, 1; 0, 1, 1, 0, 0, 1, 1; 0, 0, 0, 1, 1, 1, 1]
private def col (e : Fin 7) (i : Fin 3) : ZMod 2 := R i e

private noncomputable def fn : Matroid (Fin 7) := by
  classical
  exact (IndepMatroid.ofFinite (Set.toFinite (Set.univ : Set (Fin 7))) (fun S => LinearIndepOn (ZMod 2) col S)
    linearIndependent_empty_type (fun _ _ h s => h.mono s) (fun I J hI hJ hc => by
      have ⟨e, heJ, he⟩ : ∃ e ∈ J, col e ∉ Submodule.span (ZMod 2) (col '' I) := by
        by_contra! h
        have hd := Submodule.finrank_mono (Submodule.span_le.2 (show col '' J ⊆ Submodule.span (ZMod 2) (col '' I) by rintro _ ⟨e, he, rfl⟩; exact h e he))
        have hi := finrank_span_eq_card hI; have hj := finrank_span_eq_card hJ
        have rI : Set.range (fun i : I => col i) = col '' I := by ext; simp
        have rJ : Set.range (fun i : J => col i) = col '' J := by ext; simp
        rw [rI] at hi; rw [rJ] at hj; rw [hi, hj] at hd
        simp only [Set.ncard_eq_toFinset_card', Set.toFinset_card] at hc; omega
      exact ⟨e, heJ, fun hi => he (Submodule.subset_span ⟨e, hi, rfl⟩), hI.insert he⟩)
    (fun _ _ => Set.subset_univ _)).matroid

private def cw : Finset (Finset (Fin 7)) := univ.filter fun t => ∑ j ∈ t, col j = 0
private def cl : Finset (Finset (Fin 7)) := (cw.erase ∅).erase univ
private def qv (C : Circuits fn) (e : Fin 7) : ZMod 2 := if e ∈ C.1 then 1 else 0

set_option maxRecDepth 100000 in
private lemma hchk :
    (∀ a ∈ cl, ∀ b ∈ cl, a ≠ b → 5 ≤ (a ∪ b).card) ∧
    (∀ X : Finset (Fin 7), X.card = 5 → (cl.filter (· ⊆ X)).card ≤ 3) ∧
    (∀ c ∈ cl, ∀ t ∈ cw, t ⊂ c → t = ∅) ∧
    ({0, 1, 2} : Finset (Fin 7)) ∈ cw :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private lemma li2 {ι V : Type} [DecidableEq ι] [AddCommGroup V] [Module (ZMod 2) V] (v : ι → V) (s : Finset ι) :
    LinearIndepOn (ZMod 2) v (s : Set ι) ↔ ∀ t ∈ s.powerset, ∑ j ∈ t, v j = 0 → t = ∅ := by
  rw [linearIndepOn_finset_iff]
  refine ⟨fun h t hts ht => by_contra fun hn => ?_, fun h f hf i hi => by_contra fun hfi => ?_⟩
  · have ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hn
    have hs : ∑ i ∈ s, (if i ∈ t then (1 : ZMod 2) else 0) • v i = 0 := by
      rw [← ht]; simp only [ite_smul, one_smul, zero_smul]; rw [sum_ite_mem, inter_eq_right.2 (mem_powerset.1 hts)]
    have := h _ hs j (mem_powerset.1 hts hj); simp [hj] at this
  · have hs : ∑ j ∈ s.filter (f · ≠ 0), v j = 0 := by
      rw [← hf, sum_filter]; refine sum_congr rfl fun j _ => ?_
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (f j) with e | e <;> simp [e]
    have ht := h _ (mem_powerset.2 (filter_subset _ _)) hs
    have hm : i ∈ s.filter (f · ≠ 0) := mem_filter.2 ⟨hi, hfi⟩
    rw [ht] at hm; simp at hm

private lemma ciff (C : Finset (Fin 7)) : fn.IsCircuit (C : Set (Fin 7)) ↔ C ∈ cl := by
  have ind (s : Finset (Fin 7)) : fn.Indep (s : Set (Fin 7)) ↔ ∀ t ∈ s.powerset, t ∈ cw → t = ∅ := by
    change LinearIndepOn (ZMod 2) col (s : Set (Fin 7)) ↔ _; rw [li2]; simp [cw]
  have nind {t} (ht : t ∈ cw) (hn : t ≠ ∅) : ¬ fn.Indep (t : Set (Fin 7)) := fun h => hn ((ind t).1 h t (mem_powerset_self t) ht)
  rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff]
  refine ⟨fun ⟨⟨hd, _⟩, hmin⟩ => ?_, fun hC => ?_⟩
  · rw [ind] at hd; push Not at hd; obtain ⟨t, htC, htw, htn⟩ := hd
    have e : t = C := by_contra fun hn => nind htw htn.ne_empty (hmin (coe_ssubset.2 (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 htC, hn⟩)))
    subst e; refine mem_erase.2 ⟨?_, mem_erase.2 ⟨htn.ne_empty, htw⟩⟩
    rintro rfl
    exact nind hchk.2.2.2 (by decide) (hmin (coe_ssubset.2 (by decide : ({0, 1, 2} : Finset (Fin 7)) ⊂ univ)))
  · have ⟨_, hne, hcw⟩ : C ≠ univ ∧ C ≠ ∅ ∧ C ∈ cw := by simpa [cl] using hC
    refine ⟨⟨nind hcw hne, Set.subset_univ _⟩, fun I hI => ?_⟩
    obtain ⟨u, rfl⟩ := (Set.toFinite I).exists_finset_coe
    exact (ind u).2 fun t htu htw => hchk.2.2.1 C hC t htw (lt_of_le_of_lt (mem_powerset.1 htu) (coe_ssubset.1 hI))

private def mkC (C : Finset (Fin 7)) (h : C ∈ cl) : Circuits fn := ⟨C, (ciff C).2 h⟩
private def c0 := mkC {0, 1, 2} (by decide +kernel)
private def c2 := mkC {1, 2, 3, 4} (by decide +kernel)
private def c3 := mkC {1, 3, 5} (by decide +kernel)
private def c6 := mkC {2, 4, 5} (by decide +kernel)
private def c7 := mkC {0, 1, 3, 6} (by decide +kernel)
private def c10 := mkC {0, 2, 4, 6} (by decide +kernel)
private def c11 := mkC {0, 5, 6} (by decide +kernel)
private def B1 : Finset (Circuits fn) := {c3, c7, c11}
private def B2 : Finset (Circuits fn) := {c6, c10, c11}
private def B3 : Finset (Circuits fn) := {c2, c3, c6}
private def B4 : Finset (Circuits fn) := {c0, c2, c7, c10}
private def W1 : Finset (Circuits fn) := {c3, c6, c7, c10}
private def W2 : Finset (Circuits fn) := {c2, c3, c7, c10}
private def S0 : Finset (Circuits fn) := {c0, c2, c3, c7}

set_option maxRecDepth 100000 in
private lemma hder :
    (support B1 = {0, 1, 3, 5, 6} ∧ ({0, 1, 3} : Finset (Fin 7)) ⊆ {0, 1, 3, 5, 6} ∧ (∀ t ∈ ({0, 1, 3} : Finset (Fin 7)).powerset, t ∈ cw → t = ∅)) ∧
    (support B2 = {0, 2, 4, 5, 6} ∧ ({0, 2, 4} : Finset (Fin 7)) ⊆ {0, 2, 4, 5, 6} ∧ (∀ t ∈ ({0, 2, 4} : Finset (Fin 7)).powerset, t ∈ cw → t = ∅)) ∧
    (support B3 = {1, 2, 3, 4, 5} ∧ ({1, 2, 3} : Finset (Fin 7)) ⊆ {1, 2, 3, 4, 5} ∧ (∀ t ∈ ({1, 2, 3} : Finset (Fin 7)).powerset, t ∈ cw → t = ∅)) ∧
    (support B4 = {0, 1, 2, 3, 4, 6} ∧ ({0, 1, 3} : Finset (Fin 7)) ⊆ {0, 1, 2, 3, 4, 6} ∧ (∀ t ∈ ({0, 1, 3} : Finset (Fin 7)).powerset, t ∈ cw → t = ∅)) ∧
    (B1 ∩ B2).card < 3 ∧ c11 ∈ B1 ∩ B2 ∧ (B1 ∪ B2).erase c11 = W1 ∧
    (B3 ∩ W1).card < 3 ∧ c6 ∈ B3 ∩ W1 ∧ (B3 ∪ W1).erase c6 = W2 ∧
    (B4 ∩ W2).card = 3 ∧ 5 < (support (B4 ∩ W2)).card ∧ c10 ∈ B4 ∩ W2 ∧ (B4 ∪ W2).erase c10 = S0 ∧
    (∀ t ∈ S0.powerset, ∑ C ∈ t, qv C = 0 → t = ∅) :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
   ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
   by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2206_06881.main) := by
  intro H
  have hqv (C : Circuits fn) : IsCircuitVector R C.1 (qv C) := by
    have hC := (ciff C.1).1 C.2
    refine ⟨?_, fun e => by unfold qv; split_ifs with h <;> simp [h]⟩
    have hm : R.mulVec (qv C) = ∑ j ∈ C.1, col j := by
      ext i; simp only [Matrix.mulVec, dotProduct, qv, mul_ite, mul_one, mul_zero, Finset.sum_apply]
      rw [sum_ite_mem, univ_inter]; rfl
    rw [hm]; exact (mem_filter.1 (mem_erase.1 (mem_erase.1 hC).2).2).2
  have hr3 (S : Finset (Fin 7)) : rank fn S ≤ 3 := by
    classical
    unfold rank; exact Finset.sup_le fun T hT => by
      have h : LinearIndepOn (ZMod 2) col (T : Set (Fin 7)) := (mem_filter.1 hT).2
      simpa [Module.finrank_fin_fun] using h.fintype_card_le_finrank
  let G (A : Finset (Circuits fn)) := 3 ≤ A.card ∧ (A.card = 3 → (support A).card ≤ 5)
  have hG : ∀ i, ∀ A ∈ stage fn i, G A := fun i => by
    classical
    induction i with
    | zero =>
      intro A hA
      have hr := hr3 (support A); unfold stage initial nullity at hA; dsimp at hA
      refine ⟨?_, fun h3 => by omega⟩
      by_contra hlt; push Not at hlt; interval_cases hc : A.card
      · omega
      · obtain ⟨C, rfl⟩ := card_eq_one.1 hc
        have hne : C.1.Nonempty := nonempty_iff_ne_empty.2 (mem_erase.1 (mem_erase.1 ((ciff C.1).1 C.2)).2).1
        have hlt : rank fn C.1 < C.1.card := by
          unfold rank; rw [Finset.sup_lt_iff (by simpa using hne.card_pos)]
          intro T hT; have ⟨h1, h2⟩ := mem_filter.1 hT
          exact card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨mem_powerset.1 h1, fun e => C.2.dep.not_indep (e ▸ h2)⟩)
        simp [support] at hA; omega
      · obtain ⟨C, D, hCD, rfl⟩ := card_eq_two.1 hc
        have h5 := hchk.1 C.1 ((ciff C.1).1 C.2) D.1 ((ciff D.1).1 D.2) (fun e => hCD (Subtype.ext e))
        simp [support] at hA hr; omega
    | succ i ih =>
      rintro A ⟨W, hW, hWA⟩
      have gW : G W := by
        rcases hW with hW | ⟨A1, h1, A2, h2, hI, C, hC, rfl⟩
        · exact ih W hW
        have h12 : ¬ A1 ⊆ A2 := fun h => hI (by rwa [inter_eq_left.2 h])
        have h21 : ¬ A2 ⊆ A1 := fun h => hI (by rwa [inter_eq_right.2 h])
        have hW := card_erase_add_one (mem_union_left A2 (mem_inter.1 hC).1)
        have l1 : A1.card < (A1 ∪ A2).card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left, fun e => h21 (e ▸ subset_union_right)⟩)
        have l2 : A2.card < (A1 ∪ A2).card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_right, fun e => h12 (e ▸ subset_union_left)⟩)
        have ⟨g1, g1'⟩ := ih A1 h1; have ⟨g2, g2'⟩ := ih A2 h2
        refine ⟨by omega, fun h3 => False.elim ?_⟩
        have c1 : A1.card = 3 := by omega
        have c2 : A2.card = 3 := by omega
        have ui := card_union_add_card_inter A1 A2
        obtain ⟨a, b, hab, hIab⟩ := card_eq_two.1 (show (A1 ∩ A2).card = 2 by omega)
        obtain ⟨x, hx⟩ := card_eq_one.1 (show (A1 \ A2).card = 1 by have := card_sdiff_add_card_inter A1 A2; omega)
        obtain ⟨y, hy⟩ := card_eq_one.1 (show (A2 \ A1).card = 1 by have := card_sdiff_add_card_inter A2 A1; rw [inter_comm] at this; omega)
        have hxA : x ∈ A1 ∧ x ∉ A2 := mem_sdiff.1 (hx ▸ mem_singleton_self x)
        have hyA : y ∈ A2 ∧ y ∉ A1 := mem_sdiff.1 (hy ▸ mem_singleton_self y)
        have haI : a ∈ A1 ∧ a ∈ A2 := mem_inter.1 (hIab ▸ by simp)
        have hbI : b ∈ A1 ∧ b ∈ A2 := mem_inter.1 (hIab ▸ by simp)
        have mem (C : Circuits fn) := (ciff C.1).1 C.2
        have neq {u v : Circuits fn} (h : u ≠ v) : u.1 ≠ v.1 := fun e => h (Subtype.ext e)
        have hab' : a.1 ≠ b.1 := neq hab
        have hax : a.1 ≠ x.1 := neq fun e => hxA.2 (e ▸ haI.2)
        have hbx : b.1 ≠ x.1 := neq fun e => hxA.2 (e ▸ hbI.2)
        have hay : a.1 ≠ y.1 := neq fun e => hyA.2 (e ▸ haI.1)
        have hby : b.1 ≠ y.1 := neq fun e => hyA.2 (e ▸ hbI.1)
        have hxy : x.1 ≠ y.1 := neq fun e => hyA.2 (e ▸ hxA.1)
        have hab5 := hchk.1 a.1 (mem a) b.1 (mem b) hab'
        have ins {z : Circuits fn} {B : Finset (Circuits fn)} (haB : a ∈ B) (hbB : b ∈ B) (hzB : z ∈ B) (hs : (support B).card ≤ 5) :
            z.1 ⊆ a.1 ∪ b.1 ∧ (a.1 ∪ b.1).card = 5 := by
          have hsub : a.1 ∪ b.1 ⊆ a.1 ∪ b.1 ∪ z.1 := subset_union_left
          have hle : (a.1 ∪ b.1 ∪ z.1).card ≤ 5 :=
            (card_le_card (union_subset (union_subset (subset_biUnion_of_mem _ haB) (subset_biUnion_of_mem _ hbB)) (subset_biUnion_of_mem _ hzB))).trans hs
          have hc := card_le_card hsub; have he := eq_of_subset_of_card_le hsub (by omega)
          exact ⟨he ▸ subset_union_right, by omega⟩
        have hxs := ins haI.1 hbI.1 hxA.1 (g1' c1); have hys := ins haI.2 hbI.2 hyA.1 (g2' c2)
        have h4 : ({a.1, b.1, x.1, y.1} : Finset (Finset (Fin 7))) ⊆ cl.filter (· ⊆ a.1 ∪ b.1) := fun c hc => by
          simp only [mem_insert, mem_singleton] at hc; rw [mem_filter]
          rcases hc with rfl | rfl | rfl | rfl
          · exact ⟨mem a, subset_union_left⟩
          · exact ⟨mem b, subset_union_right⟩
          · exact ⟨mem x, hxs.1⟩
          · exact ⟨mem y, hys.1⟩
        have hc4 : ({a.1, b.1, x.1, y.1} : Finset (Finset (Fin 7))).card = 4 := by
          rw [card_insert_of_notMem (by simp [hab', hax, hay]), card_insert_of_notMem (by simp [hbx, hby]), card_pair hxy]
        have := card_le_card h4; have := hchk.2.1 _ hxs.2; omega
      have hle := card_le_card hWA
      exact ⟨by omega, fun h3 => by cases eq_of_subset_of_card_le hWA (by omega); exact gW.2 h3⟩
  have mi (A : Finset (Circuits fn)) (S T : Finset (Fin 7)) (hS : support A = S) (hTS : T ⊆ S)
      (hT : ∀ t ∈ T.powerset, t ∈ cw → t = ∅) (hlt : S.card < A.card + T.card) : A ∈ stage fn 0 := by
    classical
    have hr : T.card ≤ rank fn S := le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hTS,
      (li2 col T).2 fun t ht hs => hT t ht (mem_filter.2 ⟨mem_univ _, hs⟩)⟩)
    have := card_le_card hTS; change nullity fn (support A) < A.card; unfold nullity; rw [hS]; omega
  have b1 := mi B1 _ _ hder.1.1 hder.1.2.1 hder.1.2.2 (by decide +kernel)
  have b2 := mi B2 _ _ hder.2.1.1 hder.2.1.2.1 hder.2.1.2.2 (by decide +kernel)
  have b3 := mi B3 _ _ hder.2.2.1.1 hder.2.2.1.2.1 hder.2.2.1.2.2 (by decide +kernel)
  have b4 := mi B4 _ _ hder.2.2.2.1.1 hder.2.2.2.1.2.1 hder.2.2.2.1.2.2 (by decide +kernel)
  have w1 : W1 ∈ stage fn 1 :=
    ⟨W1, Or.inr ⟨B1, b1, B2, b2, fun h => by have := (hG 0 _ h).1; have := hder.2.2.2.2.1; omega,
      c11, hder.2.2.2.2.2.1, hder.2.2.2.2.2.2.1.symm⟩, Subset.rfl⟩
  have w2 : W2 ∈ stage fn 2 :=
    ⟨W2, Or.inr ⟨B3, ⟨B3, Or.inl b3, Subset.rfl⟩, W1, w1, fun h => by have := (hG 1 _ h).1; have := hder.2.2.2.2.2.2.2.1; omega,
      c6, hder.2.2.2.2.2.2.2.2.1, hder.2.2.2.2.2.2.2.2.2.1.symm⟩, Subset.rfl⟩
  have ws : S0 ∈ stage fn 3 :=
    ⟨S0, Or.inr ⟨B4, ⟨B4, Or.inl ⟨B4, Or.inl b4, Subset.rfl⟩, Subset.rfl⟩, W2, w2,
      fun h => by have := (hG 2 _ h).2 hder.2.2.2.2.2.2.2.2.2.2.1; have := hder.2.2.2.2.2.2.2.2.2.2.2.1; omega,
      c10, hder.2.2.2.2.2.2.2.2.2.2.2.2.1, hder.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm⟩, Subset.rfl⟩
  exact H (ZMod 2) (Fin 7) fn 3 R ⟨rfl, fun _ => Iff.rfl⟩ qv hqv S0 ⟨3, ws⟩
    ((li2 qv S0).2 hder.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
