import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1

-- Credit: @Oceanswave
/-! Complete-bipartite cycle-spectrum evaluation and `Fin n` canonicalization (`Erdos65.erdos_65.parts.ii.R1.H1`). -/

open SimpleGraph
open scoped Classical

private lemma kbip_walk_balance {A B : Type} :
    ∀ {u v : A ⊕ B} (w : (completeBipartiteGraph A B).Walk u v),
      (((w.support.tail.filter Sum.isLeft).length : ℤ) -
        ((w.support.tail.filter Sum.isRight).length : ℤ) =
        if u.isLeft = v.isLeft then 0 else if v.isLeft then 1 else -1) ∧
      ((w.support.tail.filter Sum.isLeft).length +
        (w.support.tail.filter Sum.isRight).length = w.length)
  | u, _, .nil => by
    simp
  | u, v, .cons (v := x) h w' => by
    obtain ⟨hbal, hlen⟩ := kbip_walk_balance w'
    have hflip : x.isLeft = !u.isLeft := by
      cases u <;> cases x <;> simp [completeBipartiteGraph] at h ⊢
    have htail : (Walk.cons h w').support.tail = x :: w'.support.tail := by
      cases w' <;> rfl
    rw [htail]
    cases x with
    | inl a =>
      have hu : u.isLeft = false := by cases u <;> simp at hflip ⊢
      simp only [List.filter_cons, Sum.isLeft_inl, Sum.isRight_inl, ↓reduceIte,
        Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one, Walk.length_cons] at hbal ⊢
      cases hv : v.isLeft <;> simp [hu, hv] at hbal ⊢ <;> omega
    | inr b =>
      have hu : u.isLeft = true := by cases u <;> simp at hflip ⊢
      simp only [List.filter_cons, Sum.isLeft_inr, Sum.isRight_inr, ↓reduceIte,
        Bool.false_eq_true, List.length_cons, Nat.cast_add, Nat.cast_one, Walk.length_cons] at hbal ⊢
      cases hv : v.isLeft <;> simp [hu, hv] at hbal ⊢ <;> omega

private def kbipPathTo {A B : Type} {a b : ℕ} (eA : Fin a ≃ A) (eB : Fin b ≃ B)
    (j : ℕ) (hjA : j ≤ a) (hjB : j ≤ b) :
    (m : ℕ) → (hm : m < j) →
      (completeBipartiteGraph A B).Walk
        (Sum.inl (eA ⟨m, lt_of_lt_of_le hm hjA⟩))
        (Sum.inl (eA ⟨0, lt_of_le_of_lt (Nat.zero_le m) (lt_of_lt_of_le hm hjA)⟩))
  | 0, _ => Walk.nil
  | m + 1, hm =>
    have hm' : m < j := Nat.lt_of_succ_lt hm
    have h1 : (completeBipartiteGraph A B).Adj
        (Sum.inl (eA ⟨m + 1, lt_of_lt_of_le hm hjA⟩))
        (Sum.inr (eB ⟨m, lt_of_lt_of_le hm' hjB⟩)) := Or.inl ⟨rfl, rfl⟩
    have h2 : (completeBipartiteGraph A B).Adj
        (Sum.inr (eB ⟨m, lt_of_lt_of_le hm' hjB⟩))
        (Sum.inl (eA ⟨m, lt_of_lt_of_le hm' hjA⟩)) := Or.inr ⟨rfl, rfl⟩
    Walk.cons h1 (Walk.cons h2 (kbipPathTo eA eB j hjA hjB m hm'))

private lemma kbipPathTo_props {A B : Type} {a b : ℕ} (eA : Fin a ≃ A) (eB : Fin b ≃ B)
    (j : ℕ) (hjA : j ≤ a) (hjB : j ≤ b) :
    ∀ (m : ℕ) (hm : m < j),
      (kbipPathTo eA eB j hjA hjB m hm).length = 2 * m ∧
      (kbipPathTo eA eB j hjA hjB m hm).support.Nodup ∧
      (∀ x : Fin a, Sum.inl (eA x) ∈ (kbipPathTo eA eB j hjA hjB m hm).support → x.1 ≤ m) ∧
      (∀ y : Fin b, Sum.inr (eB y) ∈ (kbipPathTo eA eB j hjA hjB m hm).support → y.1 < m)
  | 0, hm => by
    refine ⟨rfl, by simp [kbipPathTo], ?_, ?_⟩
    · intro x hx
      simp only [kbipPathTo, Walk.support_nil, List.mem_singleton, Sum.inl.injEq] at hx
      have := congrArg Fin.val (eA.injective hx)
      dsimp only at this
      omega
    · intro y hy
      simp [kbipPathTo] at hy
  | m + 1, hm => by
    obtain ⟨hlen, hnod, hA, hB⟩ := kbipPathTo_props eA eB j hjA hjB m (Nat.lt_of_succ_lt hm)
    have hsupp : (kbipPathTo eA eB j hjA hjB (m + 1) hm).support =
        Sum.inl (eA ⟨m + 1, lt_of_lt_of_le hm hjA⟩) ::
        Sum.inr (eB ⟨m, lt_of_lt_of_le (Nat.lt_of_succ_lt hm) hjB⟩) ::
        (kbipPathTo eA eB j hjA hjB m (Nat.lt_of_succ_lt hm)).support := rfl
    have hlen' : (kbipPathTo eA eB j hjA hjB (m + 1) hm).length = 2 * (m + 1) := by
      change (kbipPathTo eA eB j hjA hjB m (Nat.lt_of_succ_lt hm)).length + 1 + 1 = 2 * (m + 1)
      omega
    refine ⟨hlen', ?_, ?_, ?_⟩
    · rw [hsupp, List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hnod⟩
      · intro hmem
        rcases List.mem_cons.mp hmem with h | h
        · cases h
        · have := hA ⟨m + 1, lt_of_lt_of_le hm hjA⟩ h; dsimp only at this; omega
      · intro hmem
        have := hB ⟨m, lt_of_lt_of_le (Nat.lt_of_succ_lt hm) hjB⟩ hmem; dsimp only at this; omega
    · intro x hx
      rw [hsupp] at hx
      rcases List.mem_cons.mp hx with h | h
      · have hEq : eA x = eA ⟨m + 1, lt_of_lt_of_le hm hjA⟩ := Sum.inl.inj h
        have := congrArg Fin.val (eA.injective hEq); dsimp only at this; omega
      · rcases List.mem_cons.mp h with h2 | h2
        · cases h2
        · exact Nat.le_succ_of_le (hA x h2)
    · intro y hy
      rw [hsupp] at hy
      rcases List.mem_cons.mp hy with h | h
      · cases h
      · rcases List.mem_cons.mp h with h2 | h2
        · have hEq : eB y = eB ⟨m, lt_of_lt_of_le (Nat.lt_of_succ_lt hm) hjB⟩ := Sum.inr.inj h2
          have := congrArg Fin.val (eB.injective hEq); dsimp only at this; omega
        · exact Nat.lt_succ_of_lt (hB y h2)

private lemma kbip_cycleLengths_eq (A B : Type) [Fintype A] [Fintype B] :
    (completeBipartiteGraph A B).cycleLengths =
      ((Finset.Icc 2 (min (Fintype.card A) (Fintype.card B))).image (fun j => 2 * j) : Set ℕ) := by
  ext m
  simp only [SimpleGraph.cycleLengths, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
    Finset.mem_Icc]
  constructor
  · rintro ⟨u, w, hcyc, rfl⟩
    obtain ⟨hbal, hlen⟩ := kbip_walk_balance w
    simp only [↓reduceIte] at hbal
    have h3 : 3 ≤ w.length := hcyc.three_le_length
    let L := (w.support.tail.filter Sum.isLeft).length
    let R := (w.support.tail.filter Sum.isRight).length
    have hLR : L = R := by omega
    have h2L : 2 * L = w.length := by omega
    have hnod : w.support.tail.Nodup := hcyc.support_nodup
    have hLA : L ≤ Fintype.card A := by
      have hnodL : (w.support.tail.filter Sum.isLeft).Nodup := hnod.filter _
      let sA : Finset A := (w.support.tail.filterMap (fun x => match x with | Sum.inl a => some a | Sum.inr _ => none)).toFinset
      have hlen_fm : (w.support.tail.filterMap (fun x => match x with | Sum.inl a => some a | Sum.inr _ => none)).length = L := by
        dsimp only [L]
        induction w.support.tail with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [List.filter_cons, ih]
      have hnod_fm : (w.support.tail.filterMap (fun x => match x with | Sum.inl a => some a | Sum.inr _ => none)).Nodup := by
        refine List.Nodup.filterMap (fun x y a hx hy => ?_) hnod
        cases x <;> cases y <;> simp_all
      calc L = (w.support.tail.filterMap (fun x => match x with | Sum.inl a => some a | Sum.inr _ => none)).length := hlen_fm.symm
        _ = sA.card := (List.toFinset_card_of_nodup hnod_fm).symm
        _ ≤ Fintype.card A := Finset.card_le_univ sA
    have hRB : R ≤ Fintype.card B := by
      let sB : Finset B := (w.support.tail.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr b => some b)).toFinset
      have hlen_fm : (w.support.tail.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr b => some b)).length = R := by
        dsimp only [R]
        induction w.support.tail with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [List.filter_cons, ih]
      have hnod_fm : (w.support.tail.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr b => some b)).Nodup := by
        refine List.Nodup.filterMap (fun x y b hx hy => ?_) hnod
        cases x <;> cases y <;> simp_all
      calc R = (w.support.tail.filterMap (fun x => match x with | Sum.inl _ => none | Sum.inr b => some b)).length := hlen_fm.symm
        _ = sB.card := (List.toFinset_card_of_nodup hnod_fm).symm
        _ ≤ Fintype.card B := Finset.card_le_univ sB
    exact ⟨L, ⟨by omega, le_min hLA (hLR ▸ hRB)⟩, h2L⟩
  · rintro ⟨j, ⟨hj2, hjmin⟩, rfl⟩
    have hjA : j ≤ Fintype.card A := le_trans hjmin (min_le_left _ _)
    have hjB : j ≤ Fintype.card B := le_trans hjmin (min_le_right _ _)
    let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let eB : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
    have hjm : j - 1 < j := by omega
    have h0 : 0 < Fintype.card A := by omega
    let p := kbipPathTo eA eB j hjA hjB (j - 1) hjm
    have h1 : (completeBipartiteGraph A B).Adj
        (Sum.inl (eA ⟨0, h0⟩))
        (Sum.inr (eB ⟨j - 1, lt_of_lt_of_le hjm hjB⟩)) := Or.inl ⟨rfl, rfl⟩
    have h2 : (completeBipartiteGraph A B).Adj
        (Sum.inr (eB ⟨j - 1, lt_of_lt_of_le hjm hjB⟩))
        (Sum.inl (eA ⟨j - 1, lt_of_lt_of_le hjm hjA⟩)) := Or.inr ⟨rfl, rfl⟩
    let w : (completeBipartiteGraph A B).Walk (Sum.inl (eA ⟨0, h0⟩)) (Sum.inl (eA ⟨0, h0⟩)) :=
      Walk.cons h1 (Walk.cons h2 p)
    obtain ⟨hlen_p, hnod_p, _, hB_p⟩ := kbipPathTo_props eA eB j hjA hjB (j - 1) hjm
    have hw_len : w.length = 2 * j := by
      dsimp only [w]
      rw [Walk.length_cons, Walk.length_cons, hlen_p]
      omega
    have htail_nodup : w.support.tail.Nodup := by
      show (Sum.inr (eB ⟨j - 1, lt_of_lt_of_le hjm hjB⟩) :: p.support).Nodup
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, hnod_p⟩
      have := hB_p ⟨j - 1, lt_of_lt_of_le hjm hjB⟩ hmem
      dsimp only at this
      omega
    have hcyc : w.IsCycle := by
      refine ⟨⟨?_, ?_⟩, htail_nodup⟩
      · rw [SimpleGraph.Walk.isTrail_def]
        have hlen3 : 3 ≤ w.length := by omega
        -- Closed walk of length ≥ 3 with `support.tail.Nodup` has distinct edges
        have he_sub : w.edges.Nodup := by
          have hpair : ∀ (v : A ⊕ B) (u : A ⊕ B) (h : (completeBipartiteGraph A B).Adj u v)
              (q : (completeBipartiteGraph A B).Walk v (Sum.inl (eA ⟨0, h0⟩))),
              q.support.Nodup → (u ∈ q.support → u = Sum.inl (eA ⟨0, h0⟩) ∧ 2 ≤ q.length) →
              (Walk.cons h q).edges.Nodup := by
            intro v u h q hqnod huq
            have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' hqnod
            rw [Walk.edges_cons, List.nodup_cons]
            refine ⟨?_, hqpath.isTrail.edges_nodup⟩
            intro hmem
            cases q with
            | nil => simp at hmem
            | cons h' q' =>
              rcases List.mem_cons.mp hmem with hEq | hmem'
              · rcases Sym2.eq_iff.mp hEq with ⟨huv, _⟩ | ⟨huw, _⟩
                · exact (completeBipartiteGraph A B).ne_of_adj h huv
                · subst huw
                  have huin : u ∈ (Walk.cons h' q').support := by
                    simp [Walk.support_cons]
                  obtain ⟨rfl, hlen2⟩ := huq huin
                  cases q' with
                  | nil => simp at hlen2
                  | cons h'' q'' =>
                    have hnod1 : (Walk.cons h'' q'').support.Nodup := (List.nodup_cons.mp hqnod).2
                    have hne_end : Sum.inl (eA ⟨0, h0⟩) ∉ q''.support := (List.nodup_cons.mp hnod1).1
                    exact hne_end (Walk.end_mem_support q'')
              · have huin : u ∈ q'.support := by
                  have h1' : u ∈ s(u, v) := Sym2.mem_mk_left u v
                  exact Walk.fst_mem_support_of_mem_edges q' hmem'
                have huin2 : u ∈ (Walk.cons h' q').support := List.mem_cons_of_mem _ huin
                obtain ⟨rfl, _⟩ := huq huin2
                -- `u` is the endpoint of `q'`, so the only edge of `q'` containing `u` must have `u` as the tail of `q'`
                -- Wait: `q'` is a path ending at `u`, so `s(u, v) ∈ q'.edges` implies `v ∈ q'.support`!
                have hvin : v ∈ q'.support := Walk.snd_mem_support_of_mem_edges q' hmem'
                exact (List.nodup_cons.mp hqnod).1 hvin
          refine hpair _ _ h1 (Walk.cons h2 p) htail_nodup ?_
          intro _
          refine ⟨rfl, ?_⟩
          rw [Walk.length_cons, hlen_p]
          omega
        exact he_sub
      · intro hnil; simp [w] at hnil
    exact ⟨Sum.inl (eA ⟨0, h0⟩), w, hcyc, hw_len⟩

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1.H1 := by
  intro h2 k hk n V hV G hn hVcard hGedge A B hA hB hABcard hKedge
  let a : ℕ := Fintype.card A
  let b : ℕ := Fintype.card B
  have hab_sum : a + b = n := by
    simpa [a, b, Fintype.card_sum] using hABcard
  have hKedge_nat : (completeBipartiteGraph A B).edgeSet.ncard = a * b := by
    let f : A × B → Sym2 (A ⊕ B) := fun p => s(Sum.inl p.1, Sum.inr p.2)
    have hfinj : Function.Injective f := by
      intro p q hpq
      rcases Sym2.eq_iff.mp hpq with ⟨h1, h2'⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2')
      · cases h1
    have himg : f '' Set.univ = (completeBipartiteGraph A B).edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Set.mem_image, Set.mem_univ, true_and, SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨⟨x, y⟩, hxy⟩
          rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · intro huv
          cases u with
          | inl x =>
            cases v with
            | inl _ => simp [completeBipartiteGraph] at huv
            | inr y => exact ⟨(x, y), rfl⟩
          | inr y =>
            cases v with
            | inl x => exact ⟨(x, y), Sym2.eq_swap⟩
            | inr _ => simp [completeBipartiteGraph] at huv
    rw [← himg, Set.ncard_image_of_injective _ hfinj, Set.ncard_univ, Nat.card_prod]
    simp only [a, b, Nat.card_eq_fintype_card]
  have hGedge_nat : G.edgeSet.ncard = a * b := by
    have h1 : (G.edgeSet.ncard : ℝ) = ((a * b : ℕ) : ℝ) := by
      rw [hGedge, ← hKedge, hKedge_nat]
    exact_mod_cast h1
  have hab_pos : 0 < a * b := by
    have h1 : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by
      rw [← hKedge_nat, hKedge]
      positivity
    exact_mod_cast h1
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_right hab_pos
  have hb_pos : 0 < b := Nat.pos_of_mul_pos_left hab_pos
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hVcard)
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj (e.symm x) (e.symm y)
      symm := ⟨fun _ _ h => G.adj_symm h⟩
      loopless := ⟨fun x h => G.loopless.irrefl (e.symm x) h⟩ }
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro x y
        change G.Adj (e.symm (e x)) (e.symm (e y)) ↔ G.Adj x y
        simp }
  have hG'edge : G'.edgeSet.ncard = a * b := by
    let f : Sym2 V → Sym2 (Fin n) := Sym2.map e
    have hfinj : Function.Injective f := Sym2.map.injective e.injective
    have himg : f '' G.edgeSet = G'.edgeSet := by
      ext s
      induction s using Sym2.ind with
      | _ x y =>
        simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
        constructor
        · rintro ⟨s0, hs0, hfs⟩
          induction s0 using Sym2.ind with
          | _ u v =>
            have huv : G.Adj u v := hs0
            have hsym : s(e u, e v) = s(x, y) := hfs
            rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · change G.Adj (e.symm (e u)) (e.symm (e v)); simpa using huv
            · change G.Adj (e.symm (e v)) (e.symm (e u)); simpa using G.adj_symm huv
        · intro hxy
          refine ⟨s(e.symm x, e.symm y), hxy, ?_⟩
          change s(e (e.symm x), e (e.symm y)) = s(x, y)
          simp
    rw [← himg, Set.ncard_image_of_injective _ hfinj, hGedge_nat]
  have hcyc_eq : G.cycleLengths = G'.cycleLengths := by
    ext m
    simp only [SimpleGraph.cycleLengths, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, w, hcyc, rfl⟩
      refine ⟨e v, w.map iso.toHom, ?_, Walk.length_map _ _⟩
      exact hcyc.map iso.injective
    · rintro ⟨v, w, hcyc, rfl⟩
      refine ⟨e.symm v, w.map iso.symm.toHom, ?_, Walk.length_map _ _⟩
      exact hcyc.map iso.symm.injective
  have hKsum : (∑ᶠ c ∈ (completeBipartiteGraph A B).cycleLengths, (1 : ℝ) / (c : ℝ)) =
      ∑ j ∈ Finset.Icc 2 (min a b), (1 : ℝ) / (2 * (j : ℝ)) := by
    rw [kbip_cycleLengths_eq A B]
    rw [finsum_mem_coe_finset]
    rw [Finset.sum_image (g := fun j : ℕ => 2 * j)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; rfl
    · intro x _ y _ hxy; dsimp only at hxy; omega
  rw [hKsum, hcyc_eq]
  exact h2 n a b G' hn ha_pos hb_pos hab_sum hG'edge
