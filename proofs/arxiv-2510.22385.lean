import OMAStatements.S_arxiv_2510_22385


namespace Part1Simsun

open OMA.S_arxiv_2510_22385
open scoped Classical

def extFn {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1))
    (v : Fin (n + 1)) : Fin (n + 1) :=
  if hv : v = 0 then 0 else f ⟨v, hv⟩

@[simp]
lemma extFn_zero {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1)) :
    extFn f 0 = 0 := by
  simp [extFn]

@[simp]
lemma extFn_ne_zero {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1))
    {v : Fin (n + 1)} (hv : v ≠ 0) :
    extFn f v = f ⟨v, hv⟩ := by
  simp [extFn, hv]

lemma extFn_iterate_zero {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1)) :
    ∀ k : ℕ, (extFn f)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by simp [Function.iterate_succ_apply, extFn_iterate_zero f k]

lemma extFn_iterate_add_eq_zero {n : ℕ} (f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1))
    {v : Fin (n + 1)} {k : ℕ} (hk : (extFn f)^[k] v = 0) :
    ∀ m : ℕ, k ≤ m → (extFn f)^[m] v = 0 := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hadd : (extFn f)^[k + d] v = (extFn f)^[d] ((extFn f)^[k] v) := by
    rw [Nat.add_comm k d, Function.iterate_add_apply]
  rw [hadd, hk, extFn_iterate_zero]

abbrev AcyclicParent (n : ℕ) : Type :=
  {f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1) //
    ∀ v : Fin (n + 1), (extFn f)^[n] v = 0}

lemma acyclicParent_exists_iter_zero {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) :
    ∃ k : ℕ, (extFn f.1)^[k] v = 0 :=
  ⟨n, f.2 v⟩

noncomputable def pDepth {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) : ℕ :=
  Nat.find (acyclicParent_exists_iter_zero f v)

lemma pDepth_spec {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) :
    (extFn f.1)^[pDepth f v] v = 0 :=
  Nat.find_spec (acyclicParent_exists_iter_zero f v)

lemma pDepth_min {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} {k : ℕ}
    (hk : (extFn f.1)^[k] v = 0) : pDepth f v ≤ k :=
  Nat.find_min' (acyclicParent_exists_iter_zero f v) hk

lemma pDepth_le {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) :
    pDepth f v ≤ n :=
  pDepth_min f (f.2 v)

@[simp]
lemma pDepth_zero {n : ℕ} (f : AcyclicParent n) : pDepth f 0 = 0 :=
  Nat.eq_zero_of_le_zero (pDepth_min f rfl)

lemma pDepth_eq_zero_iff {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} :
    pDepth f v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hs := pDepth_spec f v
    rw [h] at hs
    exact hs
  · rintro rfl
    exact pDepth_zero f

lemma pDepth_parent {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    pDepth f (f.1 ⟨v, hv⟩) + 1 = pDepth f v := by
  have hpos : 0 < pDepth f v :=
    Nat.pos_of_ne_zero fun h => hv ((pDepth_eq_zero_iff f).mp h)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hs := pDepth_spec f v
  rw [hm, Function.iterate_succ_apply, extFn_ne_zero f.1 hv] at hs
  have hle : pDepth f (f.1 ⟨v, hv⟩) ≤ m := pDepth_min f hs
  have hge : m ≤ pDepth f (f.1 ⟨v, hv⟩) := by
    by_contra hlt
    have hlt' : pDepth f (f.1 ⟨v, hv⟩) < m := Nat.lt_of_not_ge hlt
    have hs2 : (extFn f.1)^[pDepth f (f.1 ⟨v, hv⟩) + 1] v = 0 := by
      rw [Function.iterate_succ_apply, extFn_ne_zero f.1 hv]
      exact pDepth_spec f (f.1 ⟨v, hv⟩)
    have hle2 := pDepth_min f hs2
    omega
  omega

lemma pDepth_parent_lt {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    pDepth f (f.1 ⟨v, hv⟩) < pDepth f v := by
  have := pDepth_parent f hv
  omega

lemma parent_ne_self {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    f.1 ⟨v, hv⟩ ≠ v := by
  intro h
  have hlt := pDepth_parent_lt f hv
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

lemma parent_asymm {n : ℕ} (f : AcyclicParent n) {u v : Fin (n + 1)}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : f.1 ⟨u, hu⟩ = v) :
    f.1 ⟨v, hv⟩ ≠ u := by
  intro hvu
  have h1 := pDepth_parent_lt f hu
  have h2 := pDepth_parent_lt f hv
  rw [huv] at h1
  rw [hvu] at h2
  omega

def graphOfParent {n : ℕ} (f : AcyclicParent n) : SimpleGraph (Fin (n + 1)) where
  Adj u v := (∃ hu : u ≠ 0, f.1 ⟨u, hu⟩ = v) ∨ (∃ hv : v ≠ 0, f.1 ⟨v, hv⟩ = u)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hv, h⟩ | ⟨hv, h⟩ <;> exact parent_ne_self f hv h⟩

lemma adj_graphOfParent_parent {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (graphOfParent f).Adj v (f.1 ⟨v, hv⟩) :=
  Or.inl ⟨hv, rfl⟩

noncomputable def walkToZeroAux {n : ℕ} (f : AcyclicParent n) :
    ∀ (d : ℕ) (v : Fin (n + 1)), pDepth f v = d → (graphOfParent f).Walk v 0
  | 0, v, hv => by
      have hv0 : v = 0 := (pDepth_eq_zero_iff f).mp hv
      subst hv0
      exact SimpleGraph.Walk.nil
  | d + 1, v, hv => by
      have hv0 : v ≠ 0 := fun h => by
        rw [h, pDepth_zero] at hv
        omega
      have hd : pDepth f (f.1 ⟨v, hv0⟩) = d := by
        have := pDepth_parent f hv0
        omega
      exact SimpleGraph.Walk.cons (adj_graphOfParent_parent f hv0)
        (walkToZeroAux f d (f.1 ⟨v, hv0⟩) hd)

noncomputable def walkToZero {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) :
    (graphOfParent f).Walk v 0 :=
  walkToZeroAux f (pDepth f v) v rfl

lemma mem_support_walkToZeroAux_iff {n : ℕ} (f : AcyclicParent n) :
    ∀ (d : ℕ) (v u : Fin (n + 1)) (hd : pDepth f v = d),
      u ∈ (walkToZeroAux f d v hd).support ↔ ∃ k : ℕ, k ≤ d ∧ (extFn f.1)^[k] v = u
  | 0, v, u, hd => by
      have hv0 : v = 0 := (pDepth_eq_zero_iff f).mp hd
      subst hv0
      simp [walkToZeroAux, eq_comm]
  | d + 1, v, u, hd => by
      have hv0 : v ≠ 0 := fun h => by
        rw [h, pDepth_zero] at hd
        omega
      have hd' : pDepth f (f.1 ⟨v, hv0⟩) = d := by
        have := pDepth_parent f hv0
        omega
      simp only [walkToZeroAux, SimpleGraph.Walk.support_cons, List.mem_cons]
      rw [mem_support_walkToZeroAux_iff f d (f.1 ⟨v, hv0⟩) u hd']
      constructor
      · rintro (rfl | ⟨k, hk, hiter⟩)
        · exact ⟨0, Nat.zero_le _, rfl⟩
        · exact ⟨k + 1, Nat.succ_le_succ hk, by
            rw [Function.iterate_succ_apply, extFn_ne_zero f.1 hv0]
            exact hiter⟩
      · rintro ⟨k, hk, hiter⟩
        cases k with
        | zero => exact Or.inl hiter.symm
        | succ k =>
            right
            refine ⟨k, Nat.le_of_succ_le_succ hk, ?_⟩
            rw [Function.iterate_succ_apply, extFn_ne_zero f.1 hv0] at hiter
            exact hiter

lemma mem_support_walkToZero_iff {n : ℕ} (f : AcyclicParent n) (v u : Fin (n + 1)) :
    u ∈ (walkToZero f v).support ↔ ∃ k : ℕ, (extFn f.1)^[k] v = u := by
  rw [walkToZero, mem_support_walkToZeroAux_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    by_cases hle : k ≤ pDepth f v
    · exact ⟨k, hle, hk⟩
    · have hge : pDepth f v ≤ k := Nat.le_of_not_ge hle
      have h0 : u = 0 := by
        rw [← hk]
        exact extFn_iterate_add_eq_zero f.1 (pDepth_spec f v) k hge
      exact ⟨pDepth f v, le_rfl, (pDepth_spec f v).trans h0.symm⟩

lemma isPath_walkToZeroAux {n : ℕ} (f : AcyclicParent n) :
    ∀ (d : ℕ) (v : Fin (n + 1)) (hd : pDepth f v = d),
      (walkToZeroAux f d v hd).IsPath
  | 0, v, hd => by
      have hv0 : v = 0 := (pDepth_eq_zero_iff f).mp hd
      subst hv0
      simp [walkToZeroAux]
  | d + 1, v, hd => by
      have hv0 : v ≠ 0 := fun h => by
        rw [h, pDepth_zero] at hd
        omega
      have hd' : pDepth f (f.1 ⟨v, hv0⟩) = d := by
        have := pDepth_parent f hv0
        omega
      refine SimpleGraph.Walk.IsPath.cons (isPath_walkToZeroAux f d (f.1 ⟨v, hv0⟩) hd') ?_
      intro hmem
      rw [mem_support_walkToZeroAux_iff] at hmem
      obtain ⟨k, hk, hiter⟩ := hmem
      have hdepth : pDepth f ((extFn f.1)^[k] (f.1 ⟨v, hv0⟩)) = pDepth f v := by
        rw [hiter]
      have hle : pDepth f ((extFn f.1)^[k] (f.1 ⟨v, hv0⟩)) ≤ d := by
        have hstep : ∀ (m : ℕ) (x : Fin (n + 1)), pDepth f ((extFn f.1)^[m] x) ≤ pDepth f x := by
          intro m
          induction m with
          | zero => intro x; simp
          | succ m ih =>
              intro x
              rw [Function.iterate_succ_apply]
              by_cases hx : x = 0
              · subst hx; simp [extFn_iterate_zero]
              · rw [extFn_ne_zero f.1 hx]
                exact (ih _).trans (pDepth_parent_lt f hx).le
        exact (hstep k _).trans hd'.le
      omega

lemma isPath_walkToZero {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) :
    (walkToZero f v).IsPath :=
  isPath_walkToZeroAux f (pDepth f v) v rfl

lemma walkToZeroAux_snd {n : ℕ} (f : AcyclicParent n) :
    ∀ (d : ℕ) (v : Fin (n + 1)) (hd : pDepth f v = d) (hv : v ≠ 0),
      (walkToZeroAux f d v hd).snd = f.1 ⟨v, hv⟩
  | 0, v, hd, hv => absurd ((pDepth_eq_zero_iff f).mp hd) hv
  | d + 1, v, hd, hv => by
      simp [walkToZeroAux]

lemma walkToZero_snd {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (walkToZero f v).snd = f.1 ⟨v, hv⟩ :=
  walkToZeroAux_snd f (pDepth f v) v rfl hv

lemma graphOfParent_isTree {n : ℕ} (f : AcyclicParent n) : (graphOfParent f).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · exact (walkToZero f u).reachable.trans (walkToZero f v).reachable.symm
  · have hcard : (graphOfParent f).edgeFinset.card = n := by
      have hinj : Function.Injective (fun v : {v : Fin (n + 1) // v ≠ 0} => s(v.1, f.1 v)) := by
        intro u v huv
        rw [Sym2.eq_iff] at huv
        rcases huv with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          exact parent_asymm f u.2 v.2 h2 h1.symm
      have himg : Finset.image (fun v : {v : Fin (n + 1) // v ≠ 0} => s(v.1, f.1 v))
          Finset.univ = (graphOfParent f).edgeFinset := by
        ext e
        induction e using Sym2.ind with
        | _ u v =>
          rw [Finset.mem_image, SimpleGraph.mem_edgeFinset]
          simp only [Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet]
          constructor
          · rintro ⟨w, hw⟩
            rw [Sym2.eq_iff] at hw
            rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨w.2, rfl⟩
            · exact Or.inr ⟨w.2, rfl⟩
          · intro huv
            rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
            · exact ⟨⟨u, hu⟩, rfl⟩
            · exact ⟨⟨v, hv⟩, Sym2.eq_swap⟩
      have hcard_dom : (Finset.univ : Finset {v : Fin (n + 1) // v ≠ 0}).card = n := by
        have hbij : (Finset.univ : Finset {v : Fin (n + 1) // v ≠ 0}).card =
            ((Finset.univ : Finset (Fin (n + 1))).erase 0).card := by
          rw [Finset.card_univ, Fintype.card_subtype]
          congr 1
          ext x
          simp
        rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
        omega
      rw [← himg, Finset.card_image_of_injective _ hinj, hcard_dom]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card, hcard]

noncomputable def parentOfTree {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    AcyclicParent n :=
  let p : ∀ v : Fin (n + 1), {w : T.Walk v 0 // w.IsPath} := fun v =>
    ⟨(hT.existsUnique_path v 0).choose, (hT.existsUnique_path v 0).choose_spec.1⟩
  let f : {v : Fin (n + 1) // v ≠ 0} → Fin (n + 1) := fun v => (p v.1).1.snd
  have hp_unique : ∀ (v : Fin (n + 1)) (w : T.Walk v 0), w.IsPath → w = (p v).1 := fun v w hw =>
    (hT.existsUnique_path v 0).choose_spec.2 w hw
  have hlen_step : ∀ v : Fin (n + 1),
      (p (extFn f v)).1.length ≤ (p v).1.length - 1 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      have h0 : (p 0).1 = SimpleGraph.Walk.nil := (hp_unique 0 .nil SimpleGraph.Walk.IsPath.nil).symm
      simp [extFn, h0]
    · have hnotnil : ¬ (p v).1.Nil := SimpleGraph.Walk.not_nil_of_ne hv
      have htail_path : (p v).1.tail.IsPath := (p v).2.tail
      have htail_eq : (p v).1.tail = (p ((p v).1.snd)).1 := hp_unique _ _ htail_path
      have hlen : (p v).1.tail.length + 1 = (p v).1.length :=
        (p v).1.length_tail_add_one hnotnil
      rw [extFn_ne_zero f hv]
      change (p ((p v).1.snd)).1.length ≤ (p v).1.length - 1
      rw [← htail_eq]
      omega
  have hlen_iter : ∀ (k : ℕ) (v : Fin (n + 1)),
      (p ((extFn f)^[k] v)).1.length ≤ (p v).1.length - k := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply']
        exact (hlen_step _).trans (Nat.sub_le_sub_right (ih v) 1)
  have hlen_le_n : ∀ v : Fin (n + 1), (p v).1.length ≤ n := by
    intro v
    have hnodup : (p v).1.support.Nodup := (p v).2.support_nodup
    have hcard := hnodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hcard
    omega
  ⟨f, fun v => by
    have h0 := (hlen_iter n v).trans (Nat.sub_le_sub_right (hlen_le_n v) n)
    simp only [Nat.sub_self, Nat.le_zero] at h0
    generalize hx : (extFn f)^[n] v = x at h0 ⊢
    cases hw : (p x).1 with
    | nil => rfl
    | cons _ _ =>
        rw [hw] at h0
        simp at h0⟩

lemma graphOfParent_parentOfTree {n : ℕ} (T : SimpleGraph (Fin (n + 1))) (hT : T.IsTree) :
    graphOfParent (parentOfTree T hT) = T := by
  have hle : graphOfParent (parentOfTree T hT) ≤ T := by
    intro u v huv
    change (∃ hu : u ≠ 0, _) ∨ (∃ hv : v ≠ 0, _) at huv
    rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact ((hT.existsUnique_path u 0).choose).adj_snd (SimpleGraph.Walk.not_nil_of_ne hu)
    · exact (((hT.existsUnique_path v 0).choose).adj_snd (SimpleGraph.Walk.not_nil_of_ne hv)).symm
  have hsub : (graphOfParent (parentOfTree T hT)).edgeFinset ⊆ T.edgeFinset :=
    SimpleGraph.edgeFinset_mono hle
  have hcard1 : (graphOfParent (parentOfTree T hT)).edgeFinset.card = n := by
    have ht := (graphOfParent_isTree (parentOfTree T hT)).card_edgeFinset
    rw [Fintype.card_fin] at ht
    omega
  have hcard2 : T.edgeFinset.card = n := by
    have ht := hT.card_edgeFinset
    rw [Fintype.card_fin] at ht
    omega
  have heq : (graphOfParent (parentOfTree T hT)).edgeFinset = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  exact SimpleGraph.edgeFinset_inj.mp heq

lemma parentOfTree_graphOfParent {n : ℕ} (f : AcyclicParent n) :
    parentOfTree (graphOfParent f) (graphOfParent_isTree f) = f := by
  apply Subtype.ext
  funext v
  have hpath := isPath_walkToZero f v.1
  have huniq := ((graphOfParent_isTree f).existsUnique_path v.1 0).unique
    ((graphOfParent_isTree f).existsUnique_path v.1 0).choose_spec.1 hpath
  unfold parentOfTree
  dsimp only
  rw [huniq]
  exact walkToZero_snd f v.2

noncomputable def treeEquiv (n : ℕ) :
    {T : SimpleGraph (Fin (n + 1)) // T.IsTree} ≃ AcyclicParent n where
  toFun T := parentOfTree T.1 T.2
  invFun f := ⟨graphOfParent f, graphOfParent_isTree f⟩
  left_inv T := Subtype.ext (graphOfParent_parentOfTree T.1 T.2)
  right_inv f := parentOfTree_graphOfParent f

noncomputable def parentInv {n : ℕ} (f : AcyclicParent n) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun p =>
    0 < p.1 ∧ p.1 < p.2 ∧ ∃ k : ℕ, (extFn f.1)^[k] p.1 = p.2).card

noncomputable def parentLeaves {n : ℕ} (f : AcyclicParent n) : ℕ :=
  ((Finset.univ : Finset (Fin (n + 1))).filter fun v =>
    v ≠ 0 ∧ ∀ w : {w : Fin (n + 1) // w ≠ 0}, f.1 w ≠ v).card

lemma treeInv_graphOfParent {n : ℕ} (f : AcyclicParent n) :
    treeInv (graphOfParent f) = parentInv f := by
  unfold treeInv parentInv
  congr 1
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro _ _
  constructor
  · rintro ⟨w, hw, hj⟩
    have huniq := ((graphOfParent_isTree f).existsUnique_path i 0).unique hw (isPath_walkToZero f i)
    rw [huniq] at hj
    exact (mem_support_walkToZero_iff f i j).mp hj
  · intro hj
    exact ⟨walkToZero f i, isPath_walkToZero f i, (mem_support_walkToZero_iff f i j).mpr hj⟩

lemma degree_graphOfParent_eq_one_iff {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    (graphOfParent f).degree v = 1 ↔ ∀ w : {w : Fin (n + 1) // w ≠ 0}, f.1 w ≠ v := by
  have hmem : ∀ x : Fin (n + 1), x ∈ (graphOfParent f).neighborFinset v ↔
      x = f.1 ⟨v, hv⟩ ∨ ∃ w : {w : Fin (n + 1) // w ≠ 0}, f.1 w = v ∧ w.1 = x := by
    intro x
    rw [SimpleGraph.mem_neighborFinset]
    change ((∃ hv' : v ≠ 0, f.1 ⟨v, hv'⟩ = x) ∨ (∃ hx : x ≠ 0, f.1 ⟨x, hx⟩ = v)) ↔ _
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hx, hfx⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨x, hx⟩, hfx, rfl⟩
    · rintro (rfl | ⟨w, hfw, rfl⟩)
      · exact Or.inl ⟨hv, rfl⟩
      · exact Or.inr ⟨w.2, hfw⟩
  have hset : (graphOfParent f).neighborFinset v =
      insert (f.1 ⟨v, hv⟩)
        ((Finset.univ.filter fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v).image Subtype.val) := by
    ext x
    rw [hmem, Finset.mem_insert, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hnotmem : f.1 ⟨v, hv⟩ ∉
      (Finset.univ.filter fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v).image Subtype.val := by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨w, hfw, hw⟩
    exact parent_asymm f hv w.2 hw.symm hfw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnotmem,
    Finset.card_image_of_injective _ Subtype.coe_injective]
  constructor
  · intro h w hfw
    have h0 : (Finset.univ.filter fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v).card = 0 := by
      omega
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ w) hfw
  · intro h
    have h0 : Finset.univ.filter (fun w : {w : Fin (n + 1) // w ≠ 0} => f.1 w = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w _
      exact h w
    rw [h0, Finset.card_empty]

lemma treeLeaves_graphOfParent {n : ℕ} (f : AcyclicParent n) :
    treeLeaves (graphOfParent f) = parentLeaves f := by
  unfold treeLeaves parentLeaves
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
  intro hv
  exact degree_graphOfParent_eq_one_iff f hv

lemma treeInvEnum_eq_sum_acyclicParent (n : ℕ) (q : ℤ) :
    treeInvEnum n q =
      ∑ f : AcyclicParent n,
        Polynomial.C (q ^ parentInv f) * Polynomial.X ^ (parentLeaves f - 1) := by
  unfold treeInvEnum
  rw [Finset.sum_subtype (Finset.univ.filter SimpleGraph.IsTree)
    (p := SimpleGraph.IsTree) (fun _ => by simp)]
  refine Fintype.sum_equiv (treeEquiv n) _ _ fun T => ?_
  have hEq : graphOfParent (treeEquiv n T) = T.1 := graphOfParent_parentOfTree T.1 T.2
  rw [← treeInv_graphOfParent (treeEquiv n T), ← treeLeaves_graphOfParent (treeEquiv n T), hEq]

lemma treeInvEnum_zero (q : ℤ) : treeInvEnum 0 q = 1 := by
  rw [treeInvEnum_eq_sum_acyclicParent]
  let f0 : AcyclicParent 0 :=
    ⟨fun v => absurd (Fin.eq_zero v.1) v.2, fun v => by simp [Fin.eq_zero v]⟩
  have huniq : ∀ f : AcyclicParent 0, f = f0 := fun f => by
    apply Subtype.ext
    funext v
    exact absurd (Fin.eq_zero v.1) v.2
  rw [Fintype.sum_eq_single f0 (fun f hf => absurd (huniq f) hf)]
  have hinv : parentInv f0 = 0 := by
    unfold parentInv
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ _ ⟨hi, _⟩
    have hi0 : i = 0 := Fin.eq_zero i
    subst hi0
    exact lt_irrefl _ hi
  have hleaves : parentLeaves f0 = 0 := by
    unfold parentLeaves
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ ⟨hv, _⟩
    exact hv (Fin.eq_zero v)
  simp [hinv, hleaves]

lemma pDepth_iterate {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) :
    ∀ k : ℕ, k ≤ pDepth f v → pDepth f ((extFn f.1)^[k] v) + k = pDepth f v
  | 0, _ => by simp
  | k + 1, hk => by
      have ih := pDepth_iterate f v k (Nat.le_of_succ_le hk)
      have hne : (extFn f.1)^[k] v ≠ 0 := by
        intro h0
        rw [h0, pDepth_zero] at ih
        omega
      rw [Function.iterate_succ_apply', extFn_ne_zero f.1 hne]
      have hp := pDepth_parent f hne
      omega

lemma one_ne_zero_fin (m : ℕ) : (1 : Fin (m + 2)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 1 < m + 2 by omega)] at this

noncomputable def rootChild {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1))
    (_hv : v ≠ 0) : Fin (n + 1) :=
  (extFn f.1)^[pDepth f v - 1] v

lemma pDepth_pos_of_ne_zero {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    0 < pDepth f v :=
  Nat.pos_of_ne_zero fun h => hv ((pDepth_eq_zero_iff f).mp h)

lemma pDepth_rootChild {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    pDepth f (rootChild f v hv) = 1 := by
  have hpos := pDepth_pos_of_ne_zero f hv
  have hit := pDepth_iterate f v (pDepth f v - 1) (Nat.sub_le _ _)
  change pDepth f (rootChild f v hv) + (pDepth f v - 1) = pDepth f v at hit
  omega

lemma rootChild_ne_zero {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    rootChild f v hv ≠ 0 := by
  intro h0
  have h1 := pDepth_rootChild f v hv
  rw [h0, pDepth_zero] at h1
  omega

lemma parent_rootChild {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    f.1 ⟨rootChild f v hv, rootChild_ne_zero f v hv⟩ = 0 := by
  rw [← pDepth_eq_zero_iff f]
  have hp := pDepth_parent f (rootChild_ne_zero f v hv)
  rw [pDepth_rootChild] at hp
  omega

lemma rootChild_eq_self {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0)
    (hf0 : f.1 ⟨v, hv⟩ = 0) : rootChild f v hv = v := by
  have hp := pDepth_parent f hv
  rw [hf0, pDepth_zero] at hp
  unfold rootChild
  have h1 : pDepth f v - 1 = 0 := by omega
  rw [h1, Function.iterate_zero_apply]

lemma rootChild_parent {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0)
    (hp : f.1 ⟨v, hv⟩ ≠ 0) :
    rootChild f (f.1 ⟨v, hv⟩) hp = rootChild f v hv := by
  unfold rootChild
  have hdp := pDepth_parent f hv
  have hpos : 0 < pDepth f (f.1 ⟨v, hv⟩) := pDepth_pos_of_ne_zero f hp
  have heq : pDepth f v - 1 = (pDepth f (f.1 ⟨v, hv⟩) - 1) + 1 := by omega
  rw [heq, Function.iterate_succ_apply, extFn_ne_zero f.1 hv]

lemma rootChild_iterate {n : ℕ} (f : AcyclicParent n) {v : Fin (n + 1)} (hv : v ≠ 0) :
    ∀ (k : ℕ) (hk : (extFn f.1)^[k] v ≠ 0),
      rootChild f ((extFn f.1)^[k] v) hk = rootChild f v hv
  | 0, _ => rfl
  | k + 1, hk => by
      have hk' : (extFn f.1)^[k] v ≠ 0 := by
        intro h0
        rw [Function.iterate_succ_apply', h0, extFn_zero] at hk
        exact hk rfl
      have ih := rootChild_iterate f hv k hk'
      rw [← ih]
      have hk2 : extFn f.1 ((extFn f.1)^[k] v) ≠ 0 := by
        simpa [Function.iterate_succ_apply'] using hk
      have h3 : f.1 ⟨(extFn f.1)^[k] v, hk'⟩ ≠ 0 := by
        simpa [extFn_ne_zero f.1 hk'] using hk2
      have h4 : rootChild f (f.1 ⟨(extFn f.1)^[k] v, hk'⟩) h3 =
          rootChild f ((extFn f.1)^[k] v) hk' := rootChild_parent f hk' h3
      have heq_val : ((extFn f.1)^[k + 1] v) = f.1 ⟨(extFn f.1)^[k] v, hk'⟩ := by
        rw [Function.iterate_succ_apply', extFn_ne_zero f.1 hk']
      have hcongr : ∀ {a b : Fin (n + 1)} (ha : a ≠ 0) (hb : b ≠ 0), a = b →
          rootChild f a ha = rootChild f b hb := by
        intro a b ha hb hab
        subst hab
        rfl
      exact (hcongr hk h3 heq_val).trans h4

lemma exists_iterate_rootChild {n : ℕ} (f : AcyclicParent n) (v : Fin (n + 1)) (hv : v ≠ 0) :
    ∃ k : ℕ, (extFn f.1)^[k] v = rootChild f v hv :=
  ⟨pDepth f v - 1, rfl⟩

lemma iterate_eq_of_parent_zero {n : ℕ} (f : AcyclicParent n) {r : Fin (n + 1)}
    (hr : r ≠ 0) (hfr : f.1 ⟨r, hr⟩ = 0) :
    ∀ k : ℕ, (extFn f.1)^[k] r = if k = 0 then r else 0
  | 0 => rfl
  | k + 1 => by
      rw [Function.iterate_succ_apply, extFn_ne_zero f.1 hr, hfr, extFn_iterate_zero]
      simp

lemma one_le_parentLeaves {k : ℕ} (f : AcyclicParent (k + 1)) : 1 ≤ parentLeaves f := by
  let r := rootChild f 1 (one_ne_zero_fin k)
  have hfr : f.1 ⟨r, rootChild_ne_zero f 1 (one_ne_zero_fin k)⟩ = 0 :=
    parent_rootChild f 1 (one_ne_zero_fin k)
  let s : Finset (Fin (k + 2)) := (Finset.image f.1 Finset.univ).erase 0
  let t : Finset (Fin (k + 2)) := Finset.univ.filter (· ≠ 0)
  have h0mem : (0 : Fin (k + 2)) ∈ Finset.image f.1 Finset.univ :=
    Finset.mem_image.mpr ⟨⟨r, rootChild_ne_zero f 1 (one_ne_zero_fin k)⟩, Finset.mem_univ _, hfr⟩
  have hsub : s ⊆ t := by
    intro x hx
    simp only [s, Finset.mem_erase, t, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.1
  have hcard_t : t.card = k + 1 := by
    have ht : t = Finset.univ.erase (0 : Fin (k + 2)) := by
      ext x
      simp [t, Finset.mem_erase]
    rw [ht, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
    omega
  have hcard_s : s.card < t.card := by
    have hs : s.card + 1 = (Finset.image f.1 Finset.univ).card :=
      Finset.card_erase_add_one h0mem
    have himg : (Finset.image f.1 Finset.univ).card ≤
        (Finset.univ : Finset {v : Fin (k + 2) // v ≠ 0}).card :=
      Finset.card_image_le
    have hdom : (Finset.univ : Finset {v : Fin (k + 2) // v ≠ 0}).card = k + 1 := by
      rw [Finset.card_univ, Fintype.card_subtype]
      have heq : Finset.univ.filter (fun v : Fin (k + 2) => v ≠ 0) = t := rfl
      rw [heq, hcard_t]
    omega
  obtain ⟨v, hvt, hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_s
  have hv0 : v ≠ 0 := (Finset.mem_filter.mp hvt).2
  have hvnot : ∀ w : {w : Fin (k + 2) // w ≠ 0}, f.1 w ≠ v := by
    intro w hfw
    apply hvs
    rw [Finset.mem_erase, Finset.mem_image]
    exact ⟨hv0, ⟨w, Finset.mem_univ _, hfw⟩⟩
  exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0, hvnot⟩⟩

noncomputable def comp1 {m : ℕ} (f : AcyclicParent (m + 1)) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun v => ∃ hv : v ≠ 0, rootChild f v hv = rootChild f 1 (one_ne_zero_fin m)

lemma zero_notMem_comp1 {m : ℕ} (f : AcyclicParent (m + 1)) : (0 : Fin (m + 2)) ∉ comp1 f := by
  simp [comp1]

lemma one_mem_comp1 {m : ℕ} (f : AcyclicParent (m + 1)) : (1 : Fin (m + 2)) ∈ comp1 f := by
  simp [comp1]

lemma rootChild_mem_comp1 {m : ℕ} (f : AcyclicParent (m + 1)) :
    rootChild f 1 (one_ne_zero_fin m) ∈ comp1 f := by
  simp only [comp1, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨rootChild_ne_zero f 1 (one_ne_zero_fin m),
    rootChild_eq_self f (rootChild_ne_zero f 1 (one_ne_zero_fin m))
      (parent_rootChild f 1 (one_ne_zero_fin m))⟩

lemma comp1_closed {m : ℕ} (f : AcyclicParent (m + 1)) {v : Fin (m + 2)}
    (hvC : v ∈ comp1 f) (hvr : v ≠ rootChild f 1 (one_ne_zero_fin m)) :
    ∃ hv : v ≠ 0, f.1 ⟨v, hv⟩ ∈ comp1 f := by
  obtain ⟨hv, hrc⟩ := (Finset.mem_filter.mp hvC).2
  refine ⟨hv, ?_⟩
  have hne0 : f.1 ⟨v, hv⟩ ≠ 0 := by
    intro hf0
    apply hvr
    rw [← hrc, rootChild_eq_self f hv hf0]
  simp only [comp1, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hne0, (rootChild_parent f hv hne0).trans hrc⟩

lemma compl_comp1_closed {m : ℕ} (f : AcyclicParent (m + 1)) {v : Fin (m + 2)}
    (hvC : v ∉ comp1 f) (hv : v ≠ 0) : f.1 ⟨v, hv⟩ ∉ comp1 f := by
  intro hfC
  obtain ⟨hne0, hrc⟩ := (Finset.mem_filter.mp hfC).2
  apply hvC
  simp only [comp1, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hv, (rootChild_parent f hv hne0).symm.trans hrc⟩

noncomputable def eC {m i : ℕ} (C : Finset (Fin (m + 2))) (hC : C.card = i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C) : ↥C ≃ Fin (i + 1) :=
  let Cr := C.erase r
  have hCr : Cr.card = i := by
    have hadd : (C.erase r).card + 1 = C.card := Finset.card_erase_add_one hr
    change (C.erase r).card = i
    omega
  let iso : Fin i ≃o ↥Cr := Cr.orderIsoOfFin hCr
  { toFun := fun x =>
      if hx : x.1 = r then 0
      else (iso.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).succ
    invFun := Fin.cases ⟨r, hr⟩ fun k => ⟨(iso k).1, Finset.mem_of_mem_erase (iso k).2⟩
    left_inv := fun x => by
      by_cases hx : x.1 = r
      · simp [hx]
        exact Subtype.ext hx.symm
      · simp [hx]
    right_inv := fun k => by
      refine Fin.cases ?_ ?_ k
      · simp
      · intro j
        have hne : (iso j).1 ≠ r := Finset.ne_of_mem_erase (iso j).2
        simp [hne] }

@[simp]
lemma eC_root {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) : eC C hC r hr ⟨r, hr⟩ = 0 := by
  simp [eC]

lemma eC_eq_zero_iff {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) (x : ↥C) : eC C hC r hr x = 0 ↔ x.1 = r := by
  constructor
  · intro hx
    by_contra hne
    simp [eC, hne] at hx
  · intro hx
    have : x = ⟨r, hr⟩ := Subtype.ext hx
    rw [this, eC_root]

@[simp]
lemma eC_symm_zero {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) : (eC C hC r hr).symm 0 = ⟨r, hr⟩ := by
  simp [eC]

lemma eC_lt_iff {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1)
    {r : Fin (m + 2)} (hr : r ∈ C) {x y : ↥C} (hx : x.1 ≠ r) (hy : y.1 ≠ r) :
    eC C hC r hr x < eC C hC r hr y ↔ x.1 < y.1 := by
  simp only [eC, Equiv.coe_fn_mk, hx, hy, ↓reduceDIte, Fin.succ_lt_succ_iff]
  exact OrderIso.lt_iff_lt _

lemma sum_neg_one_pow_range (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), (-1 : ℤ) ^ k = if Even i then 1 else 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases he : Even i
      · have hodd : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using he
        have hpow : (-1 : ℤ) ^ (i + 1) = -1 := by
          rw [pow_succ, he.neg_one_pow]
          ring
        simp [he, hodd, hpow]
      · have he2 : Even (i + 1) := by simpa [Nat.even_add_one] using he
        have hpow : (-1 : ℤ) ^ (i + 1) = 1 := he2.neg_one_pow
        simp [he, he2, hpow]

lemma eC_filter_lt_card {m i : ℕ} {C : Finset (Fin (m + 2))} (hC : C.card = i + 1) :
    ∑ r ∈ C, ((-1 : ℤ) ^ (C.filter (· < r)).card) = if Even i then 1 else 0 := by
  let iso : Fin (i + 1) ≃o ↥C := C.orderIsoOfFin hC
  have hsum : ∑ r ∈ C, ((-1 : ℤ) ^ (C.filter (· < r)).card) =
      ∑ k : Fin (i + 1), ((-1 : ℤ) ^ (C.filter (· < (iso k).1)).card) := by
    rw [Finset.sum_subtype C (p := (· ∈ C)) (fun _ => Iff.rfl)]
    exact (Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)).symm
  rw [hsum]
  have hcard : ∀ k : Fin (i + 1), (C.filter (· < (iso k).1)).card = k.1 := by
    intro k
    have hset : C.filter (· < (iso k).1) =
        Finset.image (fun j : Fin (i + 1) => (iso j).1) (Finset.univ.filter (· < k)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hxC, hxlt⟩
        refine ⟨iso.symm ⟨x, hxC⟩, ?_, by simp⟩
        rw [← iso.lt_iff_lt]
        simpa using Subtype.coe_lt_coe.mp hxlt
      · rintro ⟨j, hj, rfl⟩
        refine ⟨(iso j).2, ?_⟩
        exact Subtype.coe_lt_coe.mpr (iso.lt_iff_lt.mpr hj)
    have hinj : Function.Injective (fun j : Fin (i + 1) => (iso j).1) :=
      Subtype.coe_injective.comp iso.injective
    rw [hset, Finset.card_image_of_injective _ hinj]
    have hsub : (Finset.univ.filter fun j : Fin (i + 1) => j < k) =
        (Finset.range k.1).attach.image fun j => ⟨j.1, lt_trans (Finset.mem_range.mp j.2) k.2⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Fin.ext_iff]
      constructor
      · intro hj
        exact ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩
      · rintro ⟨a, ha⟩
        exact Fin.lt_def.mpr (by rw [← ha]; exact Finset.mem_range.mp a.2)
    rw [hsub, Finset.card_image_of_injective _ (fun a b h => by
      simp only [Fin.mk.injEq] at h
      exact Subtype.ext h), Finset.card_attach, Finset.card_range]
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (-1 : ℤ) ^ k) (i + 1)]
  exact sum_neg_one_pow_range i

noncomputable def eRest {m i : ℕ} (C : Finset (Fin (m + 2)))
    (hR : (Finset.univ \ C).card = m - i + 1) :
    {v : Fin (m + 2) // v ∉ C} ≃o Fin (m - i + 1) :=
  let R := Finset.univ \ C
  let iso : Fin (m - i + 1) ≃o ↥R := R.orderIsoOfFin hR
  let eSub : {v : Fin (m + 2) // v ∉ C} ≃o ↥R :=
    { toFun := fun x => ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  eSub.trans iso.symm

lemma eRest_zero {m i : ℕ} {C : Finset (Fin (m + 2))} (h0 : (0 : Fin (m + 2)) ∉ C)
    (hR : (Finset.univ \ C).card = m - i + 1) :
    eRest C hR ⟨0, h0⟩ = 0 := by
  refine le_antisymm ?_ (Fin.zero_le _)
  have hle : eRest C hR ⟨0, h0⟩ ≤ (eRest C hR) ((eRest C hR).symm 0) := by
    rw [OrderIso.le_iff_le]
    exact Fin.zero_le _
  simpa using hle

lemma eRest_eq_zero_iff {m i : ℕ} {C : Finset (Fin (m + 2))} (h0 : (0 : Fin (m + 2)) ∉ C)
    (hR : (Finset.univ \ C).card = m - i + 1) (x : {v : Fin (m + 2) // v ∉ C}) :
    eRest C hR x = 0 ↔ x.1 = 0 := by
  constructor
  · intro hx
    rw [← eRest_zero h0 hR] at hx
    exact congrArg Subtype.val ((eRest C hR).injective hx)
  · intro hx
    have : x = ⟨0, h0⟩ := Subtype.ext hx
    rw [this, eRest_zero h0 hR]

lemma eRest_lt_iff {m i : ℕ} {C : Finset (Fin (m + 2))}
    (hR : (Finset.univ \ C).card = m - i + 1) {x y : {v : Fin (m + 2) // v ∉ C}} :
    eRest C hR x < eRest C hR y ↔ x.1 < y.1 :=
  (eRest C hR).lt_iff_lt

noncomputable def combineParentFun {m i : ℕ} (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i))
    (v : {v : Fin (m + 2) // v ≠ 0}) : Fin (m + 2) :=
  if hvC : v.1 ∈ C then
    if hvr : v.1 = r then 0
    else
      let u : Fin (i + 1) := eC C hC r hr ⟨v.1, hvC⟩
      have hu : u ≠ 0 := by
        intro hu0
        exact hvr ((eC_eq_zero_iff hC hr ⟨v.1, hvC⟩).mp hu0)
      ((eC C hC r hr).symm (f₁.1 ⟨u, hu⟩)).1
  else
    let u : Fin (m - i + 1) := eRest C hR ⟨v.1, hvC⟩
    have hu : u ≠ 0 := by
      intro hu0
      exact v.2 ((eRest_eq_zero_iff h0 hR ⟨v.1, hvC⟩).mp hu0)
    ((eRest C hR).symm (f₂.1 ⟨u, hu⟩)).1

lemma combineParent_iterate_notMem {m i : ℕ} (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C) (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i))
    {v : Fin (m + 2)} (hvC : v ∉ C) :
    ∀ k : ℕ, (extFn (combineParentFun C h0 hC hR r hr f₁ f₂))^[k] v =
      ((eRest C hR).symm ((extFn f₂.1)^[k] (eRest C hR ⟨v, hvC⟩))).1
  | 0 => by simp
  | k + 1 => by
      rw [Function.iterate_succ_apply', combineParent_iterate_notMem C h0 hC hR r hr f₁ f₂ hvC k,
        Function.iterate_succ_apply']
      set y := (extFn f₂.1)^[k] (eRest C hR ⟨v, hvC⟩)
      set x := (eRest C hR).symm y
      have hxC : x.1 ∉ C := x.2
      by_cases hy : y = 0
      · have hx0 : x.1 = 0 := by
          rw [← eRest_eq_zero_iff h0 hR x]
          simp [x, hy]
        have hsymm0 : ((eRest C hR).symm 0).1 = 0 := by
          rw [← eRest_zero h0 hR]
          simp
        simp [hy, hx0, hsymm0]
      · have hx0 : x.1 ≠ 0 := by
          intro h
          apply hy
          have h' := (eRest_eq_zero_iff h0 hR x).mpr h
          simpa [x] using h'
        rw [extFn_ne_zero _ hx0, extFn_ne_zero _ hy]
        simp [combineParentFun, hxC, x, y]

lemma combineParent_iterate_mem {m i : ℕ} (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C) (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i))
    {v : Fin (m + 2)} (hvC : v ∈ C) :
    ∀ k : ℕ,
      (k ≤ pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) →
        (extFn (combineParentFun C h0 hC hR r hr f₁ f₂))^[k] v =
          ((eC C hC r hr).symm ((extFn f₁.1)^[k] (eC C hC r hr ⟨v, hvC⟩))).1) ∧
      (pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) < k →
        (extFn (combineParentFun C h0 hC hR r hr f₁ f₂))^[k] v = 0)
  | 0 => by
      simp
  | k + 1 => by
      have ih := combineParent_iterate_mem C h0 hC hR r hr f₁ f₂ hvC k
      constructor
      · intro hk
        have ih_le := ih.1 (Nat.le_of_succ_le hk)
        rw [Function.iterate_succ_apply', ih_le, Function.iterate_succ_apply']
        set y := (extFn f₁.1)^[k] (eC C hC r hr ⟨v, hvC⟩)
        set x := (eC C hC r hr).symm y
        have hdy : pDepth f₁ y + k = pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) :=
          pDepth_iterate f₁ _ k (Nat.le_of_succ_le hk)
        have hy0 : y ≠ 0 := by
          intro h
          rw [h, pDepth_zero] at hdy
          omega
        have hx0 : x.1 ≠ 0 := fun h => h0 (h ▸ x.2)
        have hxr : x.1 ≠ r := by
          intro h
          apply hy0
          have h' := (eC_eq_zero_iff hC hr x).mpr h
          simpa [x] using h'
        rw [extFn_ne_zero _ hx0, extFn_ne_zero _ hy0]
        simp [combineParentFun, x.2, hxr, x, y]
      · intro hk
        by_cases hlt : pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) < k
        · rw [Function.iterate_succ_apply', ih.2 hlt, extFn_zero]
        · have heq : k = pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) := by omega
          have ih_le := ih.1 heq.le
          rw [Function.iterate_succ_apply', ih_le, heq, pDepth_spec f₁, eC_symm_zero]
          have hr0 : r ≠ 0 := fun h => h0 (h ▸ hr)
          rw [extFn_ne_zero _ hr0]
          simp [combineParentFun, hr]

noncomputable def combineParent {m i : ℕ} (_hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i)) : AcyclicParent (m + 1) :=
  ⟨combineParentFun C h0 hC hR r hr f₁ f₂, fun v => by
    by_cases hvC : v ∈ C
    · have hle : pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) ≤ i := pDepth_le f₁ _
      have hlt : pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) < m + 1 := by omega
      exact (combineParent_iterate_mem C h0 hC hR r hr f₁ f₂ hvC (m + 1)).2 hlt
    · rw [combineParent_iterate_notMem C h0 hC hR r hr f₁ f₂ hvC]
      have hle : m - i ≤ m + 1 := by omega
      have hiter : (extFn f₂.1)^[m + 1] (eRest C hR ⟨v, hvC⟩) = 0 :=
        extFn_iterate_add_eq_zero f₂.1 (f₂.2 _) (m + 1) hle
      rw [hiter]
      rw [← eRest_zero h0 hR]
      simp⟩

lemma pDepth_combineParent_mem {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i))
    {v : Fin (m + 2)} (hvC : v ∈ C) :
    pDepth (combineParent hi C h0 hC hR r hr f₁ f₂) v =
      pDepth f₁ (eC C hC r hr ⟨v, hvC⟩) + 1 := by
  let F := combineParent hi C h0 hC hR r hr f₁ f₂
  let d := pDepth f₁ (eC C hC r hr ⟨v, hvC⟩)
  have hit0 : (extFn F.1)^[d + 1] v = 0 :=
    (combineParent_iterate_mem C h0 hC hR r hr f₁ f₂ hvC (d + 1)).2 (Nat.lt_succ_self d)
  have hitd : (extFn F.1)^[d] v = r := by
    change (extFn (combineParentFun C h0 hC hR r hr f₁ f₂))^[d] v = r
    rw [(combineParent_iterate_mem C h0 hC hR r hr f₁ f₂ hvC d).1 le_rfl]
    change ((eC C hC r hr).symm ((extFn f₁.1)^[pDepth f₁ (eC C hC r hr ⟨v, hvC⟩)] _)).1 = r
    rw [pDepth_spec f₁, eC_symm_zero]
  have hr0 : r ≠ 0 := fun h => h0 (h ▸ hr)
  refine le_antisymm (pDepth_min F hit0) ?_
  by_contra hlt
  have hle : pDepth F v ≤ d := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
  have h0' : (extFn F.1)^[d] v = 0 := extFn_iterate_add_eq_zero F.1 (pDepth_spec F v) d hle
  rw [hitd] at h0'
  exact hr0 h0'

lemma rootChild_combineParent_mem {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i))
    {v : Fin (m + 2)} (hvC : v ∈ C) (hv : v ≠ 0) :
    rootChild (combineParent hi C h0 hC hR r hr f₁ f₂) v hv = r := by
  unfold rootChild
  rw [pDepth_combineParent_mem hi C h0 hC hR r hr f₁ f₂ hvC, Nat.add_sub_cancel]
  change (extFn (combineParentFun C h0 hC hR r hr f₁ f₂))^[pDepth f₁ (eC C hC r hr ⟨v, hvC⟩)] v = r
  rw [(combineParent_iterate_mem C h0 hC hR r hr f₁ f₂ hvC _).1 le_rfl, pDepth_spec f₁,
    eC_symm_zero]

lemma rootChild_combineParent_notMem {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i))
    {v : Fin (m + 2)} (hvC : v ∉ C) (hv : v ≠ 0) :
    rootChild (combineParent hi C h0 hC hR r hr f₁ f₂) v hv ∉ C := by
  unfold rootChild
  change (extFn (combineParentFun C h0 hC hR r hr f₁ f₂))^[
    pDepth (combineParent hi C h0 hC hR r hr f₁ f₂) v - 1] v ∉ C
  rw [combineParent_iterate_notMem C h0 hC hR r hr f₁ f₂ hvC]
  exact ((eRest C hR).symm _).2

lemma comp1_combineParent {m i : ℕ} (hi : i ≤ m)
    (C : Finset (Fin (m + 2))) (h0 : (0 : Fin (m + 2)) ∉ C) (h1 : (1 : Fin (m + 2)) ∈ C)
    (hC : C.card = i + 1) (hR : (Finset.univ \ C).card = m - i + 1)
    (r : Fin (m + 2)) (hr : r ∈ C)
    (f₁ : AcyclicParent i) (f₂ : AcyclicParent (m - i)) :
    comp1 (combineParent hi C h0 hC hR r hr f₁ f₂) = C := by
  have hrc1 : rootChild (combineParent hi C h0 hC hR r hr f₁ f₂) 1 (one_ne_zero_fin m) = r :=
    rootChild_combineParent_mem hi C h0 hC hR r hr f₁ f₂ h1 (one_ne_zero_fin m)
  ext v
  simp only [comp1, Finset.mem_filter, Finset.mem_univ, true_and, hrc1]
  constructor
  · rintro ⟨hv, hrc⟩
    by_contra hvC
    have hnot := rootChild_combineParent_notMem hi C h0 hC hR r hr f₁ f₂ hvC hv
    rw [hrc] at hnot
    exact hnot hr
  · intro hvC
    have hv0 : v ≠ 0 := fun h => h0 (h ▸ hvC)
    exact ⟨hv0, rootChild_combineParent_mem hi C h0 hC hR r hr f₁ f₂ hvC hv0⟩

abbrev Comp1Set (m : ℕ) : Type := {C : Finset (Fin (m + 2)) // (0 : Fin (m + 2)) ∉ C ∧ (1 : Fin (m + 2)) ∈ C}

lemma comp1Set_card_ge {m : ℕ} (C : Comp1Set m) : 1 ≤ C.1.card :=
  Finset.card_pos.mpr ⟨1, C.2.2⟩

lemma comp1Set_card_le {m : ℕ} (C : Comp1Set m) : C.1.card ≤ m + 1 := by
  have hsub : C.1 ⊆ Finset.univ.erase (0 : Fin (m + 2)) := by
    intro v hv
    exact Finset.mem_erase.mpr ⟨fun h => C.2.1 (h ▸ hv), Finset.mem_univ _⟩
  calc
    C.1.card ≤ (Finset.univ.erase (0 : Fin (m + 2))).card := Finset.card_mono hsub
    _ = m + 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
        omega

def comp1Card {m : ℕ} (C : Comp1Set m) : ℕ := C.1.card - 1

lemma comp1Card_le {m : ℕ} (C : Comp1Set m) : comp1Card C ≤ m := by
  have h := comp1Set_card_le C
  unfold comp1Card
  omega

lemma comp1Card_add_one {m : ℕ} (C : Comp1Set m) : C.1.card = comp1Card C + 1 := by
  have h := comp1Set_card_ge C
  unfold comp1Card
  omega

lemma comp1Rest_card {m : ℕ} (C : Comp1Set m) :
    (Finset.univ \ C.1).card = m - comp1Card C + 1 := by
  have hsub : C.1 ⊆ Finset.univ := Finset.subset_univ _
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_fin, comp1Card_add_one C]
  have := comp1Card_le C
  omega

noncomputable def extract1 {m : ℕ} (F : AcyclicParent (m + 1)) :
    AcyclicParent (comp1Card ⟨comp1 F, zero_notMem_comp1 F, one_mem_comp1 F⟩) :=
  let C : Comp1Set m := ⟨comp1 F, zero_notMem_comp1 F, one_mem_comp1 F⟩
  let i := comp1Card C
  have hC : C.1.card = i + 1 := comp1Card_add_one C
  let r := rootChild F 1 (one_ne_zero_fin m)
  have hr : r ∈ C.1 := rootChild_mem_comp1 F
  let f1Fun : {u : Fin (i + 1) // u ≠ 0} → Fin (i + 1) := fun u =>
    let x := (eC C.1 hC r hr).symm u.1
    have hxr : x.1 ≠ r := fun h => u.2 (by
      have := (eC_eq_zero_iff hC hr x).mpr h
      simpa [x] using this)
    have hxcl := comp1_closed F x.2 hxr
    eC C.1 hC r hr ⟨F.1 ⟨x.1, hxcl.1⟩, hxcl.2⟩
  have hiter_rel : ∀ (u : Fin (i + 1)) (k : ℕ),
      k ≤ pDepth F ((eC C.1 hC r hr).symm u).1 - 1 →
      (extFn F.1)^[k] ((eC C.1 hC r hr).symm u).1 ∈ C.1 ∧
        ∀ (hk : (extFn F.1)^[k] ((eC C.1 hC r hr).symm u).1 ∈ C.1),
          (extFn f1Fun)^[k] u = eC C.1 hC r hr ⟨(extFn F.1)^[k] ((eC C.1 hC r hr).symm u).1, hk⟩ := by
    intro u k
    induction k with
    | zero =>
        intro _
        refine ⟨((eC C.1 hC r hr).symm u).2, fun hk => ?_⟩
        simp
    | succ k ih =>
        intro hk_le
        have ih' := ih (Nat.le_of_succ_le hk_le)
        set x := ((eC C.1 hC r hr).symm u).1
        have hkC : (extFn F.1)^[k] x ∈ C.1 := ih'.1
        have hk_eq := ih'.2 hkC
        have hd_k : pDepth F ((extFn F.1)^[k] x) + k = pDepth F x :=
          pDepth_iterate F x k (by omega)
        have hne0_k : (extFn F.1)^[k] x ≠ 0 := by
          intro h
          rw [h, pDepth_zero] at hd_k
          omega
        have hrc_k : rootChild F ((extFn F.1)^[k] x) hne0_k = r :=
          ((Finset.mem_filter.mp hkC).2).choose_spec
        have hner_k : (extFn F.1)^[k] x ≠ r := by
          intro heq
          have hd1 := pDepth_rootChild F ((extFn F.1)^[k] x) hne0_k
          rw [hrc_k, ← heq] at hd1
          omega
        have hk_fun_ne0 : (extFn f1Fun)^[k] u ≠ 0 := by
          rw [hk_eq]
          intro h
          exact hner_k ((eC_eq_zero_iff hC hr ⟨_, hkC⟩).mp h)
        have hxcl := comp1_closed F hkC hner_k
        have hmem_succ : (extFn F.1)^[k + 1] x ∈ C.1 := by
          rw [Function.iterate_succ_apply', extFn_ne_zero F.1 hne0_k]
          exact hxcl.2
        refine ⟨hmem_succ, fun hk' => ?_⟩
        rw [Function.iterate_succ_apply', extFn_ne_zero f1Fun hk_fun_ne0]
        have hf1_eq : f1Fun ⟨(extFn f1Fun)^[k] u, hk_fun_ne0⟩ =
            f1Fun ⟨eC C.1 hC r hr ⟨(extFn F.1)^[k] x, hkC⟩, fun h =>
              hner_k ((eC_eq_zero_iff hC hr ⟨_, hkC⟩).mp h)⟩ :=
          congrArg f1Fun (Subtype.ext hk_eq)
        rw [hf1_eq]
        simp only [f1Fun, Equiv.symm_apply_apply]
        congr 1
        apply Subtype.ext
        dsimp only
        rw [← extFn_ne_zero F.1 hne0_k]
        exact (Function.iterate_succ_apply' (extFn F.1) k x).symm
  ⟨f1Fun, fun u => by
    let x := ((eC C.1 hC r hr).symm u).1
    have hxC : x ∈ C.1 := ((eC C.1 hC r hr).symm u).2
    have hx0 : x ≠ 0 := by
      intro h
      rw [h] at hxC
      exact C.2.1 hxC
    have hpd_pos : 0 < pDepth F x := pDepth_pos_of_ne_zero F hx0
    have hpd_le : pDepth F x ≤ i + 1 := by
      let g : Fin (pDepth F x) → Fin (m + 2) := fun j => (extFn F.1)^[j.1] x
      have hinj : Function.Injective g := by
        intro a b hab
        have ha : pDepth F (g a) + a.1 = pDepth F x := pDepth_iterate F x a.1 a.2.le
        have hb : pDepth F (g b) + b.1 = pDepth F x := pDepth_iterate F x b.1 b.2.le
        rw [hab] at ha
        exact Fin.ext (by omega)
      have hsub : Finset.image g Finset.univ ⊆ C.1 := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        have hj : j.1 < pDepth F x := j.2
        have hle_j : j.1 ≤ pDepth F ((eC C.1 hC r hr).symm u).1 - 1 := by
          change j.1 ≤ pDepth F x - 1
          omega
        exact (hiter_rel u j.1 hle_j).1
      have hcard := (Finset.card_mono hsub).trans hC.le
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      exact hcard
    have hrel := hiter_rel u (pDepth F x - 1) le_rfl
    have heq_r : (extFn F.1)^[pDepth F x - 1] x = r := by
      have hrc := ((Finset.mem_filter.mp hxC).2).choose_spec
      exact hrc
    have hit0 : (extFn f1Fun)^[pDepth F x - 1] u = 0 := by
      rw [hrel.2 hrel.1]
      exact (eC_eq_zero_iff hC hr ⟨_, hrel.1⟩).mpr heq_r
    exact extFn_iterate_add_eq_zero f1Fun hit0 i (by omega)⟩

noncomputable def extract2 {m : ℕ} (F : AcyclicParent (m + 1)) :
    AcyclicParent (m - comp1Card ⟨comp1 F, zero_notMem_comp1 F, one_mem_comp1 F⟩) :=
  let C : Comp1Set m := ⟨comp1 F, zero_notMem_comp1 F, one_mem_comp1 F⟩
  let i := comp1Card C
  have hR : (Finset.univ \ C.1).card = m - i + 1 := comp1Rest_card C
  let f2Fun : {u : Fin (m - i + 1) // u ≠ 0} → Fin (m - i + 1) := fun u =>
    let x := (eRest C.1 hR).symm u.1
    have hx0 : x.1 ≠ 0 := fun h => u.2 (by simpa [x] using (eRest_eq_zero_iff C.2.1 hR x).mpr h)
    have hnot : F.1 ⟨x.1, hx0⟩ ∉ C.1 := compl_comp1_closed F x.2 hx0
    eRest C.1 hR ⟨F.1 ⟨x.1, hx0⟩, hnot⟩
  have hiter_rel : ∀ (u : Fin (m - i + 1)) (k : ℕ),
      (extFn F.1)^[k] ((eRest C.1 hR).symm u).1 ∉ C.1 ∧
        ∀ (hk : (extFn F.1)^[k] ((eRest C.1 hR).symm u).1 ∉ C.1),
          (extFn f2Fun)^[k] u = eRest C.1 hR ⟨(extFn F.1)^[k] ((eRest C.1 hR).symm u).1, hk⟩ := by
    intro u k
    induction k with
    | zero =>
        refine ⟨((eRest C.1 hR).symm u).2, fun hk => ?_⟩
        simp only [Function.iterate_zero_apply]
        exact (OrderIso.apply_symm_apply (eRest C.1 hR) u).symm
    | succ k ih =>
        set x := ((eRest C.1 hR).symm u).1
        have hknotC : (extFn F.1)^[k] x ∉ C.1 := ih.1
        have hk_eq := ih.2 hknotC
        by_cases h0_k : (extFn F.1)^[k] x = 0
        · have hsucc0 : (extFn F.1)^[k + 1] x = 0 := by
            rw [Function.iterate_succ_apply', h0_k, extFn_zero]
          have hfun0 : (extFn f2Fun)^[k] u = 0 := by
            rw [hk_eq]
            exact (eRest_eq_zero_iff C.2.1 hR ⟨_, hknotC⟩).mpr h0_k
          refine ⟨by rw [hsucc0]; exact C.2.1, fun hk' => ?_⟩
          rw [Function.iterate_succ_apply', hfun0, extFn_zero]
          exact ((eRest_eq_zero_iff C.2.1 hR ⟨_, hk'⟩).mpr hsucc0).symm
        · have hsucc_notC : (extFn F.1)^[k + 1] x ∉ C.1 := by
            rw [Function.iterate_succ_apply', extFn_ne_zero F.1 h0_k]
            exact compl_comp1_closed F hknotC h0_k
          have hfun_ne0 : (extFn f2Fun)^[k] u ≠ 0 := by
            rw [hk_eq]
            intro h
            exact h0_k ((eRest_eq_zero_iff C.2.1 hR ⟨_, hknotC⟩).mp h)
          refine ⟨hsucc_notC, fun hk' => ?_⟩
          rw [Function.iterate_succ_apply', extFn_ne_zero f2Fun hfun_ne0]
          have hf2_eq : f2Fun ⟨(extFn f2Fun)^[k] u, hfun_ne0⟩ =
              f2Fun ⟨eRest C.1 hR ⟨(extFn F.1)^[k] x, hknotC⟩, fun h =>
                h0_k ((eRest_eq_zero_iff C.2.1 hR ⟨_, hknotC⟩).mp h)⟩ :=
            congrArg f2Fun (Subtype.ext hk_eq)
          rw [hf2_eq]
          simp only [f2Fun, OrderIso.symm_apply_apply]
          congr 1
          apply Subtype.ext
          dsimp only
          rw [← extFn_ne_zero F.1 h0_k]
          exact (Function.iterate_succ_apply' (extFn F.1) k x).symm
  ⟨f2Fun, fun u => by
    let x := ((eRest C.1 hR).symm u).1
    have hxnotC : x ∉ C.1 := ((eRest C.1 hR).symm u).2
    have hpd_le : pDepth F x ≤ m - i := by
      let g : Fin (pDepth F x + 1) → Fin (m + 2) := fun j => (extFn F.1)^[j.1] x
      have hinj : Function.Injective g := by
        intro a b hab
        have ha : pDepth F (g a) + a.1 = pDepth F x := pDepth_iterate F x a.1 (by omega)
        have hb : pDepth F (g b) + b.1 = pDepth F x := pDepth_iterate F x b.1 (by omega)
        rw [hab] at ha
        exact Fin.ext (by omega)
      have hsub : Finset.image g Finset.univ ⊆ Finset.univ \ C.1 := by
        intro y hy
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hiter_rel u j.1).1⟩
      have hcard := (Finset.card_mono hsub).trans hR.le
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have hrel := hiter_rel u (pDepth F x)
    have hit0 : (extFn f2Fun)^[pDepth F x] u = 0 := by
      rw [hrel.2 hrel.1]
      exact (eRest_eq_zero_iff C.2.1 hR ⟨_, hrel.1⟩).mpr (pDepth_spec F x)
    exact extFn_iterate_add_eq_zero f2Fun hit0 (m - i) hpd_le⟩

noncomputable def combineParentSigma {m : ℕ}
    (x : Σ (C : Comp1Set m) (_r : ↥C.1),
      AcyclicParent (comp1Card C) × AcyclicParent (m - comp1Card C)) : AcyclicParent (m + 1) :=
  combineParent (comp1Card_le x.1) x.1.1 x.1.2.1 (comp1Card_add_one x.1)
    (comp1Rest_card x.1) x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2

lemma combineParentSigma_bijective (m : ℕ) :
    Function.Bijective (combineParentSigma (m := m)) := by
  constructor
  · rintro ⟨C₁, r₁, f₁, g₁⟩ ⟨C₂, r₂, f₂, g₂⟩ hEq
    have hC1 : comp1 (combineParentSigma ⟨C₁, r₁, f₁, g₁⟩) = C₁.1 :=
      comp1_combineParent (comp1Card_le C₁) C₁.1 C₁.2.1 C₁.2.2
        (comp1Card_add_one C₁) (comp1Rest_card C₁) r₁.1 r₁.2 f₁ g₁
    have hC2 : comp1 (combineParentSigma ⟨C₂, r₂, f₂, g₂⟩) = C₂.1 :=
      comp1_combineParent (comp1Card_le C₂) C₂.1 C₂.2.1 C₂.2.2
        (comp1Card_add_one C₂) (comp1Rest_card C₂) r₂.1 r₂.2 f₂ g₂
    have hC : C₁ = C₂ := by
      apply Subtype.ext
      have h12 : comp1 (combineParentSigma ⟨C₁, r₁, f₁, g₁⟩) =
          comp1 (combineParentSigma ⟨C₂, r₂, f₂, g₂⟩) := congrArg comp1 hEq
      rw [hC1, hC2] at h12
      exact h12
    subst hC
    have hr1 : rootChild (combineParentSigma ⟨C₁, r₁, f₁, g₁⟩) 1 (one_ne_zero_fin m) = r₁.1 :=
      rootChild_combineParent_mem (comp1Card_le C₁) C₁.1 C₁.2.1
        (comp1Card_add_one C₁) (comp1Rest_card C₁) r₁.1 r₁.2 f₁ g₁ C₁.2.2 (one_ne_zero_fin m)
    have hr2 : rootChild (combineParentSigma ⟨C₁, r₂, f₂, g₂⟩) 1 (one_ne_zero_fin m) = r₂.1 :=
      rootChild_combineParent_mem (comp1Card_le C₁) C₁.1 C₁.2.1
        (comp1Card_add_one C₁) (comp1Rest_card C₁) r₂.1 r₂.2 f₂ g₂ C₁.2.2 (one_ne_zero_fin m)
    have hr : r₁ = r₂ := by
      apply Subtype.ext
      have h12 : rootChild (combineParentSigma ⟨C₁, r₁, f₁, g₁⟩) 1 (one_ne_zero_fin m) =
          rootChild (combineParentSigma ⟨C₁, r₂, f₂, g₂⟩) 1 (one_ne_zero_fin m) :=
        congrArg (fun F => rootChild F 1 (one_ne_zero_fin m)) hEq
      rw [hr1, hr2] at h12
      exact h12
    subst hr
    have hf : f₁ = f₂ := by
      apply Subtype.ext
      funext u
      let x := (eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2).symm u.1
      have hx0 : x.1 ≠ 0 := by
        intro h
        exact C₁.2.1 (by convert x.2; exact h.symm)
      have hxr : x.1 ≠ r₁.1 := fun h => u.2 (by
        have := (eC_eq_zero_iff (comp1Card_add_one C₁) r₁.2 x).mpr h
        simpa [x] using this)
      have hv := congrArg (fun F : AcyclicParent (m + 1) => F.1 ⟨x.1, hx0⟩) hEq
      simp only [combineParentSigma, combineParent, combineParentFun, x.2, hxr, ↓reduceDIte] at hv
      have hu_eq : u.1 = eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩ :=
        ((eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2).apply_symm_apply u.1).symm
      have hu_sub : u = ⟨eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩, by
          rw [← hu_eq]; exact u.2⟩ := Subtype.ext hu_eq
      rw [hu_sub]
      have hv' : (eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2).symm
            (f₁.1 ⟨eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) =
          (eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2).symm
            (f₂.1 ⟨eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2 ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) :=
        Subtype.ext hv
      exact (eC C₁.1 (comp1Card_add_one C₁) r₁.1 r₁.2).symm.injective hv'
    have hg : g₁ = g₂ := by
      apply Subtype.ext
      funext u
      let x := (eRest C₁.1 (comp1Rest_card C₁)).symm u.1
      have hx0 : x.1 ≠ 0 := by
        intro h
        apply u.2
        simpa [x] using (eRest_eq_zero_iff C₁.2.1 (comp1Rest_card C₁) x).mpr h
      have hv := congrArg (fun F : AcyclicParent (m + 1) => F.1 ⟨x.1, hx0⟩) hEq
      simp only [combineParentSigma, combineParent, combineParentFun, x.2, ↓reduceDIte] at hv
      have hu_eq : u.1 = eRest C₁.1 (comp1Rest_card C₁) ⟨x.1, x.2⟩ :=
        ((eRest C₁.1 (comp1Rest_card C₁)).apply_symm_apply u.1).symm
      have hu_sub : u = ⟨eRest C₁.1 (comp1Rest_card C₁) ⟨x.1, x.2⟩, by
          rw [← hu_eq]; exact u.2⟩ := Subtype.ext hu_eq
      rw [hu_sub]
      have hv' : (eRest C₁.1 (comp1Rest_card C₁)).symm
            (g₁.1 ⟨eRest C₁.1 (comp1Rest_card C₁) ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) =
          (eRest C₁.1 (comp1Rest_card C₁)).symm
            (g₂.1 ⟨eRest C₁.1 (comp1Rest_card C₁) ⟨x.1, x.2⟩, by
              rw [← hu_eq]; exact u.2⟩) :=
        Subtype.ext hv
      exact (eRest C₁.1 (comp1Rest_card C₁)).symm.injective hv'
    subst hf
    subst hg
    rfl
  · intro F
    let C : Comp1Set m := ⟨comp1 F, zero_notMem_comp1 F, one_mem_comp1 F⟩
    let r : ↥C.1 := ⟨rootChild F 1 (one_ne_zero_fin m), rootChild_mem_comp1 F⟩
    refine ⟨⟨C, r, extract1 F, extract2 F⟩, ?_⟩
    apply Subtype.ext
    funext v
    unfold combineParentSigma combineParent combineParentFun
    dsimp only
    by_cases hvC : v.1 ∈ C.1
    · simp only [hvC, ↓reduceDIte]
      split_ifs with hvr
      · have hv_eq : v = ⟨rootChild F 1 (one_ne_zero_fin m),
            rootChild_ne_zero F 1 (one_ne_zero_fin m)⟩ := Subtype.ext hvr
        rw [hv_eq]
        exact (parent_rootChild F 1 (one_ne_zero_fin m)).symm
      · let y := (eC (comp1 F) (comp1Card_add_one ⟨comp1 F, zero_notMem_comp1 F,
            one_mem_comp1 F⟩) (rootChild F 1 (one_ne_zero_fin m)) (rootChild_mem_comp1 F)).symm
            (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨v.1, hvC⟩)
        have hy_eq : y = ⟨v.1, hvC⟩ := by
          dsimp only [y, C, r]
          exact Equiv.symm_apply_apply _ _
        have hy0 : y.1 ≠ 0 := by
          rw [congrArg Subtype.val hy_eq]
          exact v.2
        have hF_eq : F.1 ⟨y.1, hy0⟩ = F.1 v :=
          congrArg F.1 (Subtype.ext (congrArg Subtype.val hy_eq : y.1 = v.1))
        have hF_sub : (⟨F.1 ⟨y.1, hy0⟩, (comp1_closed F y.2 (fun h => hvr (by
            rw [← (congrArg Subtype.val hy_eq : y.1 = v.1), h]))).2⟩ : ↥(comp1 F)) =
            ⟨F.1 v, (comp1_closed F hvC hvr).2⟩ := Subtype.ext hF_eq
        change ((eC C.1 (comp1Card_add_one C) r.1 r.2).symm
          (eC (comp1 F) (comp1Card_add_one ⟨comp1 F, zero_notMem_comp1 F, one_mem_comp1 F⟩)
            (rootChild F 1 (one_ne_zero_fin m)) (rootChild_mem_comp1 F)
            ⟨F.1 ⟨y.1, hy0⟩, _⟩)).1 = F.1 v
        rw [hF_sub]
        dsimp only [C, r]
        rw [Equiv.symm_apply_apply]
    · simp only [hvC, ↓reduceDIte]
      let y := (eRest (comp1 F) (comp1Rest_card ⟨comp1 F, zero_notMem_comp1 F,
          one_mem_comp1 F⟩)).symm (eRest C.1 (comp1Rest_card C) ⟨v.1, hvC⟩)
      have hy_eq : y = ⟨v.1, hvC⟩ := by
        dsimp only [y, C]
        exact OrderIso.symm_apply_apply _ _
      have hy0 : y.1 ≠ 0 := by
        rw [congrArg Subtype.val hy_eq]
        exact v.2
      have hF_eq : F.1 ⟨y.1, hy0⟩ = F.1 v :=
        congrArg F.1 (Subtype.ext (congrArg Subtype.val hy_eq : y.1 = v.1))
      have hF_sub : (⟨F.1 ⟨y.1, hy0⟩, compl_comp1_closed F y.2 hy0⟩ :
          {u : Fin (m + 2) // u ∉ comp1 F}) =
          ⟨F.1 v, compl_comp1_closed F hvC v.2⟩ := Subtype.ext hF_eq
      change ((eRest C.1 (comp1Rest_card C)).symm
        (eRest (comp1 F) (comp1Rest_card ⟨comp1 F, zero_notMem_comp1 F, one_mem_comp1 F⟩)
          ⟨F.1 ⟨y.1, hy0⟩, _⟩)).1 = F.1 v
      rw [hF_sub]
      dsimp only [C]
      rw [OrderIso.symm_apply_apply]

noncomputable def parentDecompEquiv (m : ℕ) :
    (Σ (C : Comp1Set m) (_r : ↥C.1),
      AcyclicParent (comp1Card C) × AcyclicParent (m - comp1Card C)) ≃ AcyclicParent (m + 1) :=
  Equiv.ofBijective combineParentSigma (combineParentSigma_bijective m)

lemma exists_parent_eq_zero {k : ℕ} (hk : 1 ≤ k) (f : AcyclicParent k) :
    ∃ w : {w : Fin (k + 1) // w ≠ 0}, f.1 w = 0 := by
  have h1 : (⟨1, by omega⟩ : Fin (k + 1)) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  exact ⟨⟨rootChild f ⟨1, by omega⟩ h1, rootChild_ne_zero f ⟨1, by omega⟩ h1⟩,
    parent_rootChild f ⟨1, by omega⟩ h1⟩

lemma one_le_parentLeaves_of_pos {k : ℕ} (hk : 1 ≤ k) (f : AcyclicParent k) :
    1 ≤ parentLeaves f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact one_le_parentLeaves f

lemma parentInv_combineParent {m : ℕ} (C : Comp1Set m) (r : ↥C.1)
    (f₁ : AcyclicParent (comp1Card C)) (f₂ : AcyclicParent (m - comp1Card C)) :
    parentInv (combineParent (comp1Card_le C) C.1 C.2.1 (comp1Card_add_one C)
      (comp1Rest_card C) r.1 r.2 f₁ f₂) =
      (C.1.filter (· < r.1)).card + parentInv f₁ + parentInv f₂ := by
  let F := combineParent (comp1Card_le C) C.1 C.2.1 (comp1Card_add_one C)
    (comp1Rest_card C) r.1 r.2 f₁ f₂
  let P : Fin (m + 2) × Fin (m + 2) → Prop := fun p =>
    0 < p.1 ∧ p.1 < p.2 ∧ ∃ k : ℕ, (extFn F.1)^[k] p.1 = p.2
  let s1 := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p =>
    P p ∧ p.1 ∈ C.1 ∧ p.2 = r.1
  let s2 := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p =>
    P p ∧ p.1 ∈ C.1 ∧ p.2 ∈ C.1 ∧ p.2 ≠ r.1
  let s3 := (Finset.univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p =>
    P p ∧ p.1 ∉ C.1 ∧ p.2 ∉ C.1
  have hpart : Finset.univ.filter P = s1 ∪ s2 ∪ s3 := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, s1, s2, s3]
    constructor
    · intro hp
      by_cases h1 : p.1 ∈ C.1
      · by_cases h2 : p.2 ∈ C.1
        · by_cases h2r : p.2 = r.1
          · exact Or.inl (Or.inl ⟨hp, h1, h2r⟩)
          · exact Or.inl (Or.inr ⟨hp, h1, h2, h2r⟩)
        · exfalso
          obtain ⟨k, hk⟩ := hp.2.2
          have hp2_ne0 : p.2 ≠ 0 := ne_of_gt (lt_trans hp.1 hp.2.1)
          by_cases hkle : k ≤ pDepth f₁ (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, h1⟩)
          · have hmem := (combineParent_iterate_mem C.1 C.2.1 (comp1Card_add_one C)
              (comp1Rest_card C) r.1 r.2 f₁ f₂ h1 k).1 hkle
            change (extFn F.1)^[k] p.1 = _ at hmem
            rw [hk] at hmem
            rw [hmem] at h2
            exact h2 ((eC C.1 (comp1Card_add_one C) r.1 r.2).symm _).2
          · have hgt : pDepth f₁ (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, h1⟩) < k := by omega
            have hz := (combineParent_iterate_mem C.1 C.2.1 (comp1Card_add_one C)
              (comp1Rest_card C) r.1 r.2 f₁ f₂ h1 k).2 hgt
            change (extFn F.1)^[k] p.1 = 0 at hz
            rw [hk] at hz
            exact hp2_ne0 hz
      · by_cases h2 : p.2 ∈ C.1
        · exfalso
          obtain ⟨k, hk⟩ := hp.2.2
          have hnot := combineParent_iterate_notMem C.1 C.2.1 (comp1Card_add_one C)
            (comp1Rest_card C) r.1 r.2 f₁ f₂ h1 k
          change (extFn F.1)^[k] p.1 = _ at hnot
          rw [hk] at hnot
          rw [hnot] at h2
          exact ((eRest C.1 (comp1Rest_card C)).symm _).2 h2
        · exact Or.inr ⟨hp, h1, h2⟩
    · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
  have hd12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, s1, s2] at hp1 hp2
    exact hp2.2.2.2.2 hp1.2.2.2
  have hd123 : Disjoint (s1 ∪ s2) s3 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp3
    simp only [Finset.mem_union, Finset.mem_filter, s1, s2, s3] at hp12 hp3
    rcases hp12 with hp1 | hp2
    · exact hp3.2.2.1 hp1.2.2.1
    · exact hp3.2.2.1 hp2.2.2.1
  have hs1 : s1.card = (C.1.filter (· < r.1)).card := by
    refine Finset.card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq heq => ?_)
      (fun x hx => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1] at hp
      exact Finset.mem_filter.mpr ⟨hp.2.1, hp.2.2 ▸ hp.1.2.1⟩
    · simp only [Finset.mem_filter, s1] at hp hq
      exact Prod.ext heq (hp.2.2.2.trans hq.2.2.2.symm)
    · simp only [Finset.mem_filter] at hx
      refine ⟨(x, r.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, s1, P]
      have hx0 : 0 < x := Fin.pos_of_ne_zero fun h => C.2.1 (h ▸ hx.1)
      refine ⟨⟨hx0, hx.2, pDepth f₁ (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨x, hx.1⟩), ?_⟩,
        hx.1, trivial⟩
      change (extFn (combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
        r.1 r.2 f₁ f₂))^[pDepth f₁ (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨x, hx.1⟩)] x = r.1
      rw [(combineParent_iterate_mem C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
        r.1 r.2 f₁ f₂ hx.1 _).1 le_rfl, pDepth_spec f₁, eC_symm_zero]
  have hs2 : s2.card = parentInv f₁ := by
    refine Finset.card_bij
      (fun p hp =>
        (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, ((Finset.mem_filter.mp hp).2).2.1⟩,
         eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.2, ((Finset.mem_filter.mp hp).2).2.2.1⟩))
      (fun p hp => ?_) (fun p hp q hq heq => ?_) (fun uv huv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s2, P] at hp ⊢
      rcases hp with ⟨⟨hp0, hplt, k, hk⟩, hp1C, hp2C, hp2r⟩
      have hp1r : p.1 ≠ r.1 := by
        intro h1r
        have hr0 : r.1 ≠ 0 := by
          intro h
          exact C.2.1 (by convert r.2; exact h.symm)
        have hfr : F.1 ⟨r.1, hr0⟩ = 0 := by
          change combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
            r.1 r.2 f₁ f₂ ⟨r.1, hr0⟩ = 0
          simp [combineParentFun, r.2]
        have hit := iterate_eq_of_parent_zero F hr0 hfr k
        rw [← h1r, hk] at hit
        split_ifs at hit with hk0
        · rw [hit] at hplt
          exact lt_irrefl _ hplt
        · rw [hit] at hplt
          exact not_lt_of_ge (Fin.zero_le _) hplt
      have hu0 : 0 < eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, hp1C⟩ :=
        Fin.pos_of_ne_zero fun h => hp1r ((eC_eq_zero_iff (comp1Card_add_one C) r.2 ⟨p.1, hp1C⟩).mp h)
      have huv_lt : eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, hp1C⟩ <
          eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.2, hp2C⟩ :=
        (eC_lt_iff (comp1Card_add_one C) r.2 hp1r hp2r).mpr hplt
      have hkle : k ≤ pDepth f₁ (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, hp1C⟩) := by
        by_contra hgt
        have hgt' : pDepth f₁ (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, hp1C⟩) < k := by omega
        have hz := (combineParent_iterate_mem C.1 C.2.1 (comp1Card_add_one C)
          (comp1Rest_card C) r.1 r.2 f₁ f₂ hp1C k).2 hgt'
        change (extFn F.1)^[k] p.1 = 0 at hz
        rw [hk] at hz
        exact C.2.1 (by convert hp2C; exact hz.symm)
      have hmem := (combineParent_iterate_mem C.1 C.2.1 (comp1Card_add_one C)
        (comp1Rest_card C) r.1 r.2 f₁ f₂ hp1C k).1 hkle
      change (extFn F.1)^[k] p.1 = _ at hmem
      rw [hk] at hmem
      refine ⟨hu0, huv_lt, k, ?_⟩
      have heq_sub : ((eC C.1 (comp1Card_add_one C) r.1 r.2).symm
          ((extFn f₁.1)^[k] (eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨p.1, hp1C⟩))) = ⟨p.2, hp2C⟩ :=
        Subtype.ext hmem.symm
      rw [← heq_sub, Equiv.apply_symm_apply]
    · simp only [Prod.mk.injEq] at heq
      have h1 := congrArg Subtype.val ((eC C.1 (comp1Card_add_one C) r.1 r.2).injective heq.1)
      have h2 := congrArg Subtype.val ((eC C.1 (comp1Card_add_one C) r.1 r.2).injective heq.2)
      exact Prod.ext h1 h2
    · rcases uv with ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rcases huv with ⟨hu0, huv_lt, k, hk⟩
      let x := (eC C.1 (comp1Card_add_one C) r.1 r.2).symm u
      let y := (eC C.1 (comp1Card_add_one C) r.1 r.2).symm v
      have hx_ne : x.1 ≠ r.1 := by
        intro h
        have h0' : u = 0 := by
          have := (eC_eq_zero_iff (comp1Card_add_one C) r.2 x).mpr h
          simpa [x] using this
        rw [h0'] at hu0
        exact lt_irrefl _ hu0
      have hy_ne : y.1 ≠ r.1 := by
        intro h
        have h0' : v = 0 := by
          have := (eC_eq_zero_iff (comp1Card_add_one C) r.2 y).mpr h
          simpa [y] using this
        rw [h0'] at huv_lt
        exact not_lt_of_ge (Fin.zero_le u) huv_lt
      have hx0 : 0 < x.1 := Fin.pos_of_ne_zero fun h => C.2.1 (by convert x.2; exact h.symm)
      have hxy_lt : x.1 < y.1 := by
        rw [← eC_lt_iff (comp1Card_add_one C) r.2 hx_ne hy_ne]
        simpa [x, y] using huv_lt
      have hkle : k ≤ pDepth f₁ (eC C.1 (comp1Card_add_one C) r.1 r.2 x) := by
        by_contra hgt
        have hle : pDepth f₁ u ≤ k := by
          simpa [x] using Nat.le_of_not_ge hgt
        have hz : (extFn f₁.1)^[k] u = 0 := extFn_iterate_add_eq_zero f₁.1 (pDepth_spec f₁ u) k hle
        rw [hk] at hz
        rw [hz] at huv_lt
        exact not_lt_of_ge (Fin.zero_le u) huv_lt
      have hiter : (extFn F.1)^[k] x.1 = y.1 := by
        change (extFn (combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
          r.1 r.2 f₁ f₂))^[k] x.1 = y.1
        rw [(combineParent_iterate_mem C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
          r.1 r.2 f₁ f₂ x.2 k).1 hkle]
        have hx_eq : eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨x.1, x.2⟩ = u :=
          (eC C.1 (comp1Card_add_one C) r.1 r.2).apply_symm_apply u
        rw [hx_eq, hk]
      refine ⟨(x.1, y.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s2, P]
        exact ⟨⟨hx0, hxy_lt, k, hiter⟩, x.2, y.2, hy_ne⟩
      · simp [x, y]
  have hs3 : s3.card = parentInv f₂ := by
    refine Finset.card_bij
      (fun p hp =>
        (eRest C.1 (comp1Rest_card C) ⟨p.1, ((Finset.mem_filter.mp hp).2).2.1⟩,
         eRest C.1 (comp1Rest_card C) ⟨p.2, ((Finset.mem_filter.mp hp).2).2.2⟩))
      (fun p hp => ?_) (fun p hp q hq heq => ?_) (fun uv huv => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s3, P] at hp ⊢
      rcases hp with ⟨⟨hp0, hplt, k, hk⟩, hp1nC, hp2nC⟩
      have hu0 : 0 < eRest C.1 (comp1Rest_card C) ⟨p.1, hp1nC⟩ := by
        rw [← eRest_zero C.2.1 (comp1Rest_card C), eRest_lt_iff]
        exact hp0
      have huv_lt : eRest C.1 (comp1Rest_card C) ⟨p.1, hp1nC⟩ <
          eRest C.1 (comp1Rest_card C) ⟨p.2, hp2nC⟩ := by
        rw [eRest_lt_iff]
        exact hplt
      have hnot := combineParent_iterate_notMem C.1 C.2.1 (comp1Card_add_one C)
        (comp1Rest_card C) r.1 r.2 f₁ f₂ hp1nC k
      change (extFn F.1)^[k] p.1 = _ at hnot
      rw [hk] at hnot
      have heq_sub : (eRest C.1 (comp1Rest_card C)).symm
          ((extFn f₂.1)^[k] (eRest C.1 (comp1Rest_card C) ⟨p.1, hp1nC⟩)) = ⟨p.2, hp2nC⟩ :=
        Subtype.ext hnot.symm
      refine ⟨hu0, huv_lt, k, ?_⟩
      rw [← heq_sub, OrderIso.apply_symm_apply]
    · simp only [Prod.mk.injEq] at heq
      have h1 := congrArg Subtype.val ((eRest C.1 (comp1Rest_card C)).injective heq.1)
      have h2 := congrArg Subtype.val ((eRest C.1 (comp1Rest_card C)).injective heq.2)
      exact Prod.ext h1 h2
    · rcases uv with ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      rcases huv with ⟨hu0, huv_lt, k, hk⟩
      let x := (eRest C.1 (comp1Rest_card C)).symm u
      let y := (eRest C.1 (comp1Rest_card C)).symm v
      have hx0 : 0 < x.1 := by
        have hlt := (eRest_lt_iff (comp1Rest_card C) (x := ⟨0, C.2.1⟩) (y := x)).mp
          (by simpa [x, eRest_zero C.2.1 (comp1Rest_card C)] using hu0)
        exact hlt
      have hxy_lt : x.1 < y.1 := by
        rw [← eRest_lt_iff (comp1Rest_card C) (x := x) (y := y)]
        simpa [x, y] using huv_lt
      have hiter : (extFn F.1)^[k] x.1 = y.1 := by
        change (extFn (combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
          r.1 r.2 f₁ f₂))^[k] x.1 = y.1
        rw [combineParent_iterate_notMem C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
          r.1 r.2 f₁ f₂ x.2 k]
        have hx_eq : eRest C.1 (comp1Rest_card C) ⟨x.1, x.2⟩ = u :=
          (eRest C.1 (comp1Rest_card C)).apply_symm_apply u
        rw [hx_eq, hk]
      refine ⟨(x.1, y.1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, s3, P]
        exact ⟨⟨hx0, hxy_lt, k, hiter⟩, x.2, y.2⟩
      · simp [x, y]
  change (Finset.univ.filter P).card = _
  rw [hpart, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hs1, hs2, hs3]

lemma parentLeaves_combineParent {m : ℕ} (C : Comp1Set m) (r : ↥C.1)
    (f₁ : AcyclicParent (comp1Card C)) (f₂ : AcyclicParent (m - comp1Card C)) :
    parentLeaves (combineParent (comp1Card_le C) C.1 C.2.1 (comp1Card_add_one C)
      (comp1Rest_card C) r.1 r.2 f₁ f₂) =
      (parentLeaves f₁ - 1) + 1 + parentLeaves f₂ := by
  let F := combineParent (comp1Card_le C) C.1 C.2.1 (comp1Card_add_one C)
    (comp1Rest_card C) r.1 r.2 f₁ f₂
  let P : Fin (m + 2) → Prop := fun v => v ≠ 0 ∧ ∀ w : {w : Fin (m + 2) // w ≠ 0}, F.1 w ≠ v
  let sC := (Finset.univ : Finset (Fin (m + 2))).filter fun v => P v ∧ v ∈ C.1
  let sR := (Finset.univ : Finset (Fin (m + 2))).filter fun v => P v ∧ v ∉ C.1
  have hpart : Finset.univ.filter P = sC ∪ sR := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sC, sR]
    tauto
  have hdisj : Disjoint sC sR := by
    rw [Finset.disjoint_left]
    intro v hvC hvR
    exact (Finset.mem_filter.mp hvR).2.2 (Finset.mem_filter.mp hvC).2.2
  have hsR : sR.card = parentLeaves f₂ := by
    refine Finset.card_bij
      (fun v hv => eRest C.1 (comp1Rest_card C) ⟨v, ((Finset.mem_filter.mp hv).2).2⟩)
      (fun v hv => ?_) (fun v hv w hw heq => ?_) (fun u hu => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sR, P] at hv ⊢
      rcases hv with ⟨⟨hv0, hnw⟩, hvnotC⟩
      have hu0 : eRest C.1 (comp1Rest_card C) ⟨v, hvnotC⟩ ≠ 0 := fun h =>
        hv0 ((eRest_eq_zero_iff C.2.1 (comp1Rest_card C) ⟨v, hvnotC⟩).mp h)
      refine ⟨hu0, fun w' hfw' => ?_⟩
      let x := (eRest C.1 (comp1Rest_card C)).symm w'.1
      have hx0 : x.1 ≠ 0 := by
        intro h
        apply w'.2
        simpa [x] using (eRest_eq_zero_iff C.2.1 (comp1Rest_card C) x).mpr h
      apply hnw ⟨x.1, hx0⟩
      change combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
        r.1 r.2 f₁ f₂ ⟨x.1, hx0⟩ = v
      simp only [combineParentFun, x.2, ↓reduceDIte]
      have hw_eq : w' = ⟨eRest C.1 (comp1Rest_card C) ⟨x.1, x.2⟩, by
          simp [x]; exact w'.2⟩ := Subtype.ext (by simp [x])
      have hfw'' : f₂.1 ⟨eRest C.1 (comp1Rest_card C) ⟨x.1, x.2⟩, by
          simp [x]; exact w'.2⟩ = eRest C.1 (comp1Rest_card C) ⟨v, hvnotC⟩ := by
        rwa [← hw_eq]
      rw [hfw'']
      simp
    · exact congrArg Subtype.val ((eRest C.1 (comp1Rest_card C)).injective heq)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with ⟨hu0, hnw⟩
      let v := (eRest C.1 (comp1Rest_card C)).symm u
      have hv0 : v.1 ≠ 0 := by
        intro h
        apply hu0
        simpa [v] using (eRest_eq_zero_iff C.2.1 (comp1Rest_card C) v).mpr h
      refine ⟨v.1, ?_, by simp [v]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, sR, P]
      refine ⟨⟨hv0, fun w hFw => ?_⟩, v.2⟩
      change combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
        r.1 r.2 f₁ f₂ w = v.1 at hFw
      unfold combineParentFun at hFw
      by_cases hwC : w.1 ∈ C.1
      · simp only [hwC, ↓reduceDIte] at hFw
        split_ifs at hFw
        · exact hv0 hFw.symm
        · exact v.2 (hFw ▸ ((eC C.1 (comp1Card_add_one C) r.1 r.2).symm _).2)
      · simp only [hwC, ↓reduceDIte] at hFw
        have heq_sub : (eRest C.1 (comp1Rest_card C)).symm
            (f₂.1 ⟨eRest C.1 (comp1Rest_card C) ⟨w.1, hwC⟩, _⟩) = v := Subtype.ext hFw
        have hfw2 := congrArg (eRest C.1 (comp1Rest_card C)) heq_sub
        rw [OrderIso.apply_symm_apply] at hfw2
        simp only [v, OrderIso.apply_symm_apply] at hfw2
        exact hnw _ hfw2
  have hsC : sC.card = (parentLeaves f₁ - 1) + 1 := by
    by_cases hi0 : comp1Card C = 0
    · have hC1 : C.1.card = 1 := by
        rw [comp1Card_add_one C, hi0]
      have hCr : ∀ v : Fin (m + 2), v ∈ C.1 → v = r.1 := by
        intro v hv
        have hle1 := Finset.card_le_one.mp hC1.le
        exact hle1 v hv r.1 r.2
      have hmem_r : r.1 ∈ sC := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sC, P]
        refine ⟨⟨fun h => C.2.1 (by convert r.2; exact h.symm), fun w hFw => ?_⟩, r.2⟩
        change combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
          r.1 r.2 f₁ f₂ w = r.1 at hFw
        unfold combineParentFun at hFw
        by_cases hwC : w.1 ∈ C.1
        · have hwr := hCr w.1 hwC
          simp only [hwr, ↓reduceDIte] at hFw
          split_ifs at hFw with hrC
          · exact C.2.1 (by have hrC' := r.2; rw [← hFw] at hrC'; exact hrC')
          · exact absurd r.2 hrC
        · simp only [hwC, ↓reduceDIte] at hFw
          exact ((eRest C.1 (comp1Rest_card C)).symm _).2 (hFw.symm ▸ r.2)
      have hsC_eq : sC = {r.1} := by
        ext v
        rw [Finset.mem_singleton]
        constructor
        · intro hv
          exact hCr v (Finset.mem_filter.mp hv).2.2
        · rintro rfl
          exact hmem_r
      have hf1_leaves : parentLeaves f₁ = 0 := by
        unfold parentLeaves
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u _ ⟨hu0, _⟩
        apply hu0
        have he : u.1 < comp1Card C + 1 := u.2
        have huval : u.1 = 0 := by omega
        exact Fin.ext huval
      rw [hsC_eq, Finset.card_singleton, hf1_leaves]
    · have hi_pos : 1 ≤ comp1Card C := Nat.pos_of_ne_zero hi0
      have hsC_eq : sC.card = parentLeaves f₁ := by
        refine Finset.card_bij
          (fun v hv => eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨v, ((Finset.mem_filter.mp hv).2).2⟩)
          (fun v hv => ?_) (fun v hv w hw heq => ?_) (fun u hu => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sC, P] at hv ⊢
          rcases hv with ⟨⟨hv0, hnw⟩, hvC⟩
          have hu0 : eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨v, hvC⟩ ≠ 0 := by
            intro h0
            have hvr : v = r.1 := (eC_eq_zero_iff (comp1Card_add_one C) r.2 ⟨v, hvC⟩).mp h0
            subst hvr
            obtain ⟨w1, hw1⟩ := exists_parent_eq_zero hi_pos f₁
            let x := (eC C.1 (comp1Card_add_one C) r.1 r.2).symm w1.1
            have hx0 : x.1 ≠ 0 := by
              intro h
              exact C.2.1 (by convert x.2; exact h.symm)
            have hxr : x.1 ≠ r.1 := fun h => w1.2 (by
              have := (eC_eq_zero_iff (comp1Card_add_one C) r.2 x).mpr h
              simpa [x] using this)
            apply hnw ⟨x.1, hx0⟩
            change combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
              r.1 r.2 f₁ f₂ ⟨x.1, hx0⟩ = r.1
            simp only [combineParentFun, x.2, hxr, ↓reduceDIte]
            have hw_eq : w1 = ⟨eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨x.1, x.2⟩, by
                simp [x]; exact w1.2⟩ := Subtype.ext (by simp [x])
            have hw1' : f₁.1 ⟨eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨x.1, x.2⟩, by
                simp [x]; exact w1.2⟩ = 0 := by
              rwa [← hw_eq]
            rw [hw1', eC_symm_zero]
          refine ⟨hu0, fun w' hfw' => ?_⟩
          let x := (eC C.1 (comp1Card_add_one C) r.1 r.2).symm w'.1
          have hx0 : x.1 ≠ 0 := by
            intro h
            exact C.2.1 (by convert x.2; exact h.symm)
          have hxr : x.1 ≠ r.1 := fun h => w'.2 (by
            have := (eC_eq_zero_iff (comp1Card_add_one C) r.2 x).mpr h
            simpa [x] using this)
          apply hnw ⟨x.1, hx0⟩
          change combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
            r.1 r.2 f₁ f₂ ⟨x.1, hx0⟩ = v
          simp only [combineParentFun, x.2, hxr, ↓reduceDIte]
          have hw_eq : w' = ⟨eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨x.1, x.2⟩, by
              simp [x]; exact w'.2⟩ := Subtype.ext (by simp [x])
          have hfw'' : f₁.1 ⟨eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨x.1, x.2⟩, by
              simp [x]; exact w'.2⟩ = eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨v, hvC⟩ := by
            rwa [← hw_eq]
          rw [hfw'']
          simp
        · exact congrArg Subtype.val ((eC C.1 (comp1Card_add_one C) r.1 r.2).injective heq)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rcases hu with ⟨hu0, hnw⟩
          let v := (eC C.1 (comp1Card_add_one C) r.1 r.2).symm u
          have hv0 : v.1 ≠ 0 := by
            intro h
            exact C.2.1 (by convert v.2; exact h.symm)
          have hvr : v.1 ≠ r.1 := fun h => hu0 (by
            have := (eC_eq_zero_iff (comp1Card_add_one C) r.2 v).mpr h
            simpa [v] using this)
          refine ⟨v.1, ?_, by simp [v]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, sC, P]
          refine ⟨⟨hv0, fun w hFw => ?_⟩, v.2⟩
          change combineParentFun C.1 C.2.1 (comp1Card_add_one C) (comp1Rest_card C)
            r.1 r.2 f₁ f₂ w = v.1 at hFw
          unfold combineParentFun at hFw
          by_cases hwC : w.1 ∈ C.1
          · simp only [hwC, ↓reduceDIte] at hFw
            split_ifs at hFw with hwr
            · exact hv0 hFw.symm
            · have heq_sub : (eC C.1 (comp1Card_add_one C) r.1 r.2).symm
                  (f₁.1 ⟨eC C.1 (comp1Card_add_one C) r.1 r.2 ⟨w.1, hwC⟩, _⟩) = v := Subtype.ext hFw
              have hfw1 := congrArg (eC C.1 (comp1Card_add_one C) r.1 r.2) heq_sub
              rw [Equiv.apply_symm_apply] at hfw1
              simp only [v, Equiv.apply_symm_apply] at hfw1
              exact hnw _ hfw1
          · simp only [hwC, ↓reduceDIte] at hFw
            exact ((eRest C.1 (comp1Rest_card C)).symm _).2 (hFw ▸ v.2)
      have h1 := one_le_parentLeaves_of_pos hi_pos f₁
      omega
  change (Finset.univ.filter P).card = _
  rw [hpart, Finset.card_union_of_disjoint hdisj, hsC, hsR]

def nonZeroOne (m : ℕ) : Finset (Fin (m + 2)) :=
  Finset.univ.filter fun v => v ≠ 0 ∧ v ≠ 1

lemma nonZeroOne_card (m : ℕ) : (nonZeroOne m).card = m := by
  have heq : nonZeroOne m = (Finset.univ.erase (0 : Fin (m + 2))).erase 1 := by
    ext v
    simp [nonZeroOne, Finset.mem_erase, and_comm]
  have h1mem : (1 : Fin (m + 2)) ∈ Finset.univ.erase (0 : Fin (m + 2)) :=
    Finset.mem_erase.mpr ⟨one_ne_zero_fin m, Finset.mem_univ _⟩
  rw [heq, Finset.card_erase_of_mem h1mem, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_fin]
  omega

def comp1SetEquiv (m : ℕ) :
    Comp1Set m ≃ Σ i : Fin (m + 1), ↥((nonZeroOne m).powersetCard i.1) where
  toFun C :=
    ⟨⟨comp1Card C, Nat.lt_succ_of_le (comp1Card_le C)⟩,
     ⟨C.1.erase 1, Finset.mem_powersetCard.mpr ⟨fun v hv => by
        rw [Finset.mem_erase] at hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => C.2.1 (h ▸ hv.2), hv.1⟩,
      by have h := Finset.card_erase_add_one C.2.2
         have hge := comp1Set_card_ge C
         change (C.1.erase 1).card = comp1Card C
         unfold comp1Card
         omega⟩⟩⟩
  invFun p :=
    ⟨insert (1 : Fin (m + 2)) p.2.1,
      fun h0 => by
        rcases Finset.mem_insert.mp h0 with h01 | h0S
        · exact one_ne_zero_fin m h01.symm
        · have hm := (Finset.mem_powersetCard.mp p.2.2).1 h0S
          exact (Finset.mem_filter.mp hm).2.1 rfl,
      Finset.mem_insert_self _ _⟩
  left_inv C := by
    apply Subtype.ext
    exact Finset.insert_erase C.2.2
  right_inv p := by
    dsimp only
    have h1not : (1 : Fin (m + 2)) ∉ p.2.1 := by
      intro h1S
      have hm := (Finset.mem_powersetCard.mp p.2.2).1 h1S
      exact (Finset.mem_filter.mp hm).2.2 rfl
    have her : (insert (1 : Fin (m + 2)) p.2.1).erase 1 = p.2.1 := Finset.erase_insert h1not
    have hcard : (insert (1 : Fin (m + 2)) p.2.1).card - 1 = p.1.1 := by
      rw [Finset.card_insert_of_notMem h1not, (Finset.mem_powersetCard.mp p.2.2).2]
      omega
    refine Sigma.ext (Fin.ext (by simpa [comp1Card] using hcard)) ?_
    refine (Subtype.heq_iff_coe_eq (fun x => by
      simp only [Finset.mem_powersetCard, comp1Card]
      rw [hcard])).mpr her

theorem treeInvEnum_succ (m : ℕ) :
    treeInvEnum (m + 1) (-1) =
      (if Even (m + 1) then (0 : Polynomial ℤ) else 1) * treeInvEnum m (-1) +
        Polynomial.X * ∑ i ∈ Finset.range m,
          Polynomial.C (Nat.choose m i : ℤ) * (if Even i then (1 : Polynomial ℤ) else 0) *
            treeInvEnum i (-1) * treeInvEnum (m - i) (-1) := by
  rw [treeInvEnum_eq_sum_acyclicParent]
  rw [← Fintype.sum_equiv (parentDecompEquiv m) _ _ (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  have hterm : ∀ C : Comp1Set m,
      (∑ x : Σ (_r : ↥C.1), AcyclicParent (comp1Card C) × AcyclicParent (m - comp1Card C),
        Polynomial.C ((-1 : ℤ) ^ parentInv (parentDecompEquiv m ⟨C, x⟩)) *
          Polynomial.X ^ (parentLeaves (parentDecompEquiv m ⟨C, x⟩) - 1)) =
      (if Even (comp1Card C) then (1 : Polynomial ℤ) else 0) *
        (if comp1Card C = m then 1 else Polynomial.X) *
        treeInvEnum (comp1Card C) (-1) * treeInvEnum (m - comp1Card C) (-1) := by
    intro C
    rw [Fintype.sum_sigma]
    have hr_sum : ∀ r : ↥C.1,
        (∑ fg : AcyclicParent (comp1Card C) × AcyclicParent (m - comp1Card C),
          Polynomial.C ((-1 : ℤ) ^ parentInv (parentDecompEquiv m ⟨C, r, fg⟩)) *
            Polynomial.X ^ (parentLeaves (parentDecompEquiv m ⟨C, r, fg⟩) - 1)) =
        Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r.1)).card) *
          (if comp1Card C = m then 1 else Polynomial.X) *
          treeInvEnum (comp1Card C) (-1) * treeInvEnum (m - comp1Card C) (-1) := by
      intro r
      rw [Fintype.sum_prod_type]
      have hterm_fg : ∀ (f₁ : AcyclicParent (comp1Card C)) (f₂ : AcyclicParent (m - comp1Card C)),
          Polynomial.C ((-1 : ℤ) ^ parentInv (parentDecompEquiv m ⟨C, r, f₁, f₂⟩)) *
            Polynomial.X ^ (parentLeaves (parentDecompEquiv m ⟨C, r, f₁, f₂⟩) - 1) =
          (Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r.1)).card) *
            (if comp1Card C = m then 1 else Polynomial.X)) *
          ((Polynomial.C ((-1 : ℤ) ^ parentInv f₁) * Polynomial.X ^ (parentLeaves f₁ - 1)) *
            (Polynomial.C ((-1 : ℤ) ^ parentInv f₂) * Polynomial.X ^ (parentLeaves f₂ - 1))) := by
        intro f₁ f₂
        change Polynomial.C ((-1 : ℤ) ^ parentInv (combineParent (comp1Card_le C) C.1 C.2.1
            (comp1Card_add_one C) (comp1Rest_card C) r.1 r.2 f₁ f₂)) *
            Polynomial.X ^ (parentLeaves (combineParent (comp1Card_le C) C.1 C.2.1
            (comp1Card_add_one C) (comp1Rest_card C) r.1 r.2 f₁ f₂) - 1) = _
        rw [parentInv_combineParent, parentLeaves_combineParent, pow_add, pow_add,
          map_mul, map_mul]
        by_cases hcm : comp1Card C = m
        · have hl2 : parentLeaves f₂ = 0 := by
            unfold parentLeaves
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro v _ ⟨hv0, _⟩
            apply hv0
            have hvlt : v.1 < m - comp1Card C + 1 := v.2
            have hv0' : v.1 = 0 := by omega
            exact Fin.ext hv0'
          rw [hl2]
          simp [hcm]
          ring
        · have hl2_pos : 1 ≤ parentLeaves f₂ := by
            have hle := comp1Card_le C
            exact one_le_parentLeaves_of_pos (by omega) f₂
          have hexp : (parentLeaves f₁ - 1) + 1 + parentLeaves f₂ - 1 =
              1 + (parentLeaves f₁ - 1) + (parentLeaves f₂ - 1) := by omega
          rw [if_neg hcm, hexp, pow_add, pow_add, pow_one]
          ring
      simp_rw [hterm_fg, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← treeInvEnum_eq_sum_acyclicParent (comp1Card C) (-1),
        ← treeInvEnum_eq_sum_acyclicParent (m - comp1Card C) (-1)]
      ring
    simp_rw [hr_sum, ← Finset.sum_mul]
    rw [← Finset.sum_subtype C.1 (p := (· ∈ C.1)) (fun _ => Iff.rfl)
      (f := fun r => Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r)).card))]
    have hmapC : (∑ r ∈ C.1, Polynomial.C ((-1 : ℤ) ^ (C.1.filter (· < r)).card)) =
        if Even (comp1Card C) then 1 else 0 := by
      rw [← map_sum, eC_filter_lt_card (comp1Card_add_one C)]
      by_cases he : Even (comp1Card C) <;> simp [he]
    rw [hmapC]
  simp_rw [hterm]
  rw [← Fintype.sum_equiv (comp1SetEquiv m).symm _ _ (fun _ => rfl), Fintype.sum_sigma]
  have hsum_i : ∀ i : Fin (m + 1),
      (∑ S : ↥((nonZeroOne m).powersetCard i.1),
        (if Even (comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩)) then (1 : Polynomial ℤ) else 0) *
          (if comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩) = m then 1 else Polynomial.X) *
          treeInvEnum (comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩)) (-1) *
          treeInvEnum (m - comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩)) (-1)) =
      Polynomial.C (Nat.choose m i.1 : ℤ) * (if Even i.1 then (1 : Polynomial ℤ) else 0) *
        (if i.1 = m then 1 else Polynomial.X) * treeInvEnum i.1 (-1) * treeInvEnum (m - i.1) (-1) := by
    intro i
    have hc_eq : ∀ S : ↥((nonZeroOne m).powersetCard i.1),
        comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩) = i.1 := by
      intro S
      have h1not : (1 : Fin (m + 2)) ∉ S.1 := by
        intro h1S
        have hm := (Finset.mem_powersetCard.mp S.2).1 h1S
        exact (Finset.mem_filter.mp hm).2.2 rfl
      simp only [comp1SetEquiv, comp1Card, Equiv.coe_fn_symm_mk]
      rw [Finset.card_insert_of_notMem h1not, (Finset.mem_powersetCard.mp S.2).2]
      omega
    have hconst : ∀ S : ↥((nonZeroOne m).powersetCard i.1),
        (if Even (comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩)) then (1 : Polynomial ℤ) else 0) *
          (if comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩) = m then 1 else Polynomial.X) *
          treeInvEnum (comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩)) (-1) *
          treeInvEnum (m - comp1Card ((comp1SetEquiv m).symm ⟨i, S⟩)) (-1) =
        (if Even i.1 then (1 : Polynomial ℤ) else 0) *
          (if i.1 = m then 1 else Polynomial.X) * treeInvEnum i.1 (-1) *
          treeInvEnum (m - i.1) (-1) := fun S => by
      rw [hc_eq S]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_powersetCard, nonZeroOne_card, nsmul_eq_mul]
    have hcast : ((Nat.choose m i.1 : ℕ) : Polynomial ℤ) = Polynomial.C (Nat.choose m i.1 : ℤ) := by
      simp
    rw [hcast]
    ring
  simp_rw [hsum_i]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Nat.choose_self, Nat.cast_one, map_one, one_mul, ↓reduceIte,
    Nat.sub_self, treeInvEnum_zero, mul_one, Fin.val_castSucc]
  have heven : (if Even m then (1 : Polynomial ℤ) else 0) = if Even (m + 1) then 0 else 1 := by
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hm1]
    · have hm1 : Even (m + 1) := by simpa [Nat.even_add_one] using hm
      simp [hm, hm1]
  rw [heven, add_comm]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
    Polynomial.C (Nat.choose m k : ℤ) * (if Even k then (1 : Polynomial ℤ) else 0) *
      (if k = m then 1 else Polynomial.X) * treeInvEnum k (-1) * treeInvEnum (m - k) (-1)) m]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≠ m := ne_of_lt (Finset.mem_range.mp hi)
  rw [if_neg him]
  ring

theorem treeInvEnum_recurrence (n : ℕ) (hn : 1 ≤ n) :
    treeInvEnum n (-1) =
      (if Even n then (0 : Polynomial ℤ) else 1) * treeInvEnum (n - 1) (-1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℤ) * (if Even i then (1 : Polynomial ℤ) else 0) *
            treeInvEnum i (-1) * treeInvEnum (n - 1 - i) (-1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact treeInvEnum_succ m


private noncomputable def conv (a b : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C (Nat.choose n k : ℚ) * a k * b (n - k)

private def shift (a : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ := a (n + 1)

private noncomputable def delta0 (n : ℕ) : Polynomial ℚ := if n = 0 then 1 else 0

private lemma conv_congr {a₁ a₂ b₁ b₂ : ℕ → Polynomial ℚ} {n : ℕ}
    (ha : ∀ k ≤ n, a₁ k = a₂ k) (hb : ∀ k ≤ n, b₁ k = b₂ k) :
    conv a₁ b₁ n = conv a₂ b₂ n := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ha k hk_le, hb (n - k) (Nat.sub_le n k)]

private lemma conv_comm (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    conv a b n = conv b a n := by
  unfold conv
  rw [← Finset.sum_range_reflect
    (fun k => Polynomial.C (Nat.choose n k : ℚ) * a k * b (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub, Nat.choose_symm hk_le, Nat.sub_sub_self hk_le]
  ring

private lemma conv_comm_fun (a b : ℕ → Polynomial ℚ) :
    conv a b = conv b a :=
  funext (conv_comm a b)

private lemma conv_add_left (a₁ a₂ b : ℕ → Polynomial ℚ) (n : ℕ) :
    conv (fun k => a₁ k + a₂ k) b n = conv a₁ b n + conv a₂ b n := by
  unfold conv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma conv_add_right (a b₁ b₂ : ℕ → Polynomial ℚ) (n : ℕ) :
    conv a (fun k => b₁ k + b₂ k) n = conv a b₁ n + conv a b₂ n := by
  rw [conv_comm, conv_add_left, conv_comm b₁ a, conv_comm b₂ a]

private lemma conv_sub_right (a b₁ b₂ : ℕ → Polynomial ℚ) (n : ℕ) :
    conv a (fun k => b₁ k - b₂ k) n = conv a b₁ n - conv a b₂ n := by
  unfold conv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma conv_smul_left (c : Polynomial ℚ) (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    conv (fun k => c * a k) b n = c * conv a b n := by
  unfold conv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma conv_smul_right (c : Polynomial ℚ) (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    conv a (fun k => c * b k) n = c * conv a b n := by
  rw [conv_comm, conv_smul_left, conv_comm]

private lemma conv_delta0_right (a : ℕ → Polynomial ℚ) (n : ℕ) :
    conv a delta0 n = a n := by
  unfold conv delta0
  rw [Finset.sum_eq_single n]
  · simp
  · intro k hk hkne
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : n - k ≠ 0 := by omega
    rw [if_neg hne, mul_zero]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_self n))

private lemma conv_delta0_left (a : ℕ → Polynomial ℚ) (n : ℕ) :
    conv delta0 a n = a n := by
  rw [conv_comm, conv_delta0_right]

private lemma conv_assoc (a b c : ℕ → Polynomial ℚ) (n : ℕ) :
    conv (conv a b) c n = conv a (conv b c) n := by
  unfold conv
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ => ⟨p.2, p.1 - p.2⟩)
    (fun q _ => ⟨q.1 + q.2, q.1⟩)
    (fun p hp => ?_)
    (fun q hq => ?_)
    (fun p hp => ?_)
    (fun q hq => ?_)
    (fun p hp => ?_)
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp; omega) HEq.rfl
  · simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact Sigma.ext rfl (heq_of_eq (by dsimp; omega))
  · simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hjk : p.2 ≤ p.1 := by omega
    have hchoose : Nat.choose n p.1 * Nat.choose p.1 p.2 =
        Nat.choose n p.2 * Nat.choose (n - p.2) (p.1 - p.2) :=
      Nat.choose_mul hjk
    have hchooseQ : (Nat.choose n p.1 : ℚ) * (Nat.choose p.1 p.2 : ℚ) =
        (Nat.choose n p.2 : ℚ) * (Nat.choose (n - p.2) (p.1 - p.2) : ℚ) := by
      exact_mod_cast hchoose
    have hsub : n - p.1 = n - p.2 - (p.1 - p.2) := by omega
    dsimp only
    rw [hsub]
    calc
      Polynomial.C (Nat.choose n p.1 : ℚ) *
          (Polynomial.C (Nat.choose p.1 p.2 : ℚ) * a p.2 * b (p.1 - p.2)) *
          c (n - p.2 - (p.1 - p.2))
        = Polynomial.C ((Nat.choose n p.1 : ℚ) * (Nat.choose p.1 p.2 : ℚ)) *
            a p.2 * b (p.1 - p.2) * c (n - p.2 - (p.1 - p.2)) := by
            rw [map_mul]; ring
      _ = Polynomial.C ((Nat.choose n p.2 : ℚ) * (Nat.choose (n - p.2) (p.1 - p.2) : ℚ)) *
            a p.2 * b (p.1 - p.2) * c (n - p.2 - (p.1 - p.2)) := by
            rw [hchooseQ]
      _ = Polynomial.C (Nat.choose n p.2 : ℚ) * a p.2 *
            (Polynomial.C (Nat.choose (n - p.2) (p.1 - p.2) : ℚ) *
              b (p.1 - p.2) * c (n - p.2 - (p.1 - p.2))) := by
            rw [map_mul]; ring

private lemma conv_succ (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    conv a b (n + 1) = conv (shift a) b n + conv a (shift b) n := by
  unfold conv shift
  rw [Finset.sum_range_succ' _ (n + 1)]
  have hL :
      ∑ k ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose (n + 1) (k + 1) : ℚ) * a (k + 1) * b (n + 1 - (k + 1)) =
        (∑ k ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose n k : ℚ) * a (k + 1) * b (n - k)) +
        ∑ k ∈ Finset.range n,
          Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k) := by
    have hsplit :
        ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose (n + 1) (k + 1) : ℚ) * a (k + 1) * b (n + 1 - (k + 1)) =
          (∑ k ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose n k : ℚ) * a (k + 1) * b (n - k)) +
          ∑ k ∈ Finset.range (n + 1),
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hc : (Nat.choose (n + 1) (k + 1) : ℚ) =
          (Nat.choose n k : ℚ) + (Nat.choose n (k + 1) : ℚ) := by
        exact_mod_cast Nat.choose_succ_succ n k
      rw [hsub, hc, map_add]
      ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_range_succ]
    simp
  have hR :
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (Nat.choose n k : ℚ) * a k * b (n - k + 1) =
        (∑ k ∈ Finset.range n,
          Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k)) +
        Polynomial.C (Nat.choose (n + 1) 0 : ℚ) * a 0 * b (n + 1 - 0) := by
    rw [Finset.sum_range_succ' _ n]
    have h1 :
        ∑ k ∈ Finset.range n,
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - (k + 1) + 1) =
          ∑ k ∈ Finset.range n,
            Polynomial.C (Nat.choose n (k + 1) : ℚ) * a (k + 1) * b (n - k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hsub : n - (k + 1) + 1 = n - k := by omega
      rw [hsub]
    rw [h1]
    simp
  rw [hL, hR]
  ring

private lemma derivative_conv (a b : ℕ → Polynomial ℚ) (n : ℕ) :
    Polynomial.derivative (conv a b n) =
      conv (fun k => Polynomial.derivative (a k)) b n +
        conv a (fun k => Polynomial.derivative (b k)) n := by
  unfold conv
  rw [Polynomial.derivative_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul]

private noncomputable def P (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  if n = 0 then 1 else Polynomial.X * E n

private noncomputable def W (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  if Even n then P E n else 0

private noncomputable def U (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  if Odd n then P E n else 0

private noncomputable def Wt (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  W E n + if n = 0 then Polynomial.X - 1 else 0

private lemma Wt_eq (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1) (n : ℕ) :
    Wt E n = if Even n then Polynomial.X * E n else 0 := by
  unfold Wt W P
  by_cases hn0 : n = 0
  · subst hn0
    simp [h0]
  · by_cases he : Even n
    · simp [hn0, he]
    · simp [hn0, he]

private lemma P_eq_W_add_U (E : ℕ → Polynomial ℚ) (n : ℕ) :
    P E n = W E n + U E n := by
  unfold W U
  by_cases he : Even n
  · have ho : ¬ Odd n := by
      rw [Nat.even_iff] at he
      rw [Nat.odd_iff]
      omega
    simp [he, ho]
  · have ho : Odd n := Nat.not_even_iff_odd.mp he
    simp [he, ho]

private lemma Wt_eq_W_add_delta0 (E : ℕ → Polynomial ℚ) (n : ℕ) :
    Wt E n = W E n + (Polynomial.X - 1) * delta0 n := by
  unfold Wt delta0
  by_cases hn : n = 0 <;> simp [hn]

private lemma W_succ (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (m : ℕ) :
    W E (m + 1) = conv (Wt E) (U E) m := by
  by_cases hm1 : Even (m + 1)
  · have hm_odd : Odd m := by
      rw [Nat.even_iff] at hm1
      rw [Nat.odd_iff]
      omega
    have hrec_m := hrec (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel, hm1, ↓reduceIte, zero_mul, zero_add] at hrec_m
    have hW : W E (m + 1) = Polynomial.X * E (m + 1) := by
      unfold W P
      simp [hm1]
    rw [hW, hrec_m]
    unfold conv
    rw [Finset.sum_range_succ]
    have hlast : Polynomial.C (Nat.choose m m : ℚ) * Wt E m * U E (m - m) = 0 := by
      simp [U]
    rw [hlast, add_zero, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hsub_ne : m - i ≠ 0 := by omega
    rw [Wt_eq E h0 i]
    by_cases hie : Even i
    · have hsub_odd : Odd (m - i) := by
        rw [Nat.even_iff] at hie
        rw [Nat.odd_iff] at hm_odd ⊢
        omega
      have hU : U E (m - i) = Polynomial.X * E (m - i) := by
        unfold U P
        simp [hsub_odd, hsub_ne]
      rw [hU]
      simp only [hie, ↓reduceIte, mul_one]
      ring
    · simp [hie]
  · have hW : W E (m + 1) = 0 := by
      unfold W
      simp [hm1]
    rw [hW]
    unfold conv
    refine Eq.symm (Finset.sum_eq_zero fun i hi => ?_)
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Wt_eq E h0 i]
    by_cases hie : Even i
    · have hm_even : Even m := by
        rw [Nat.even_iff] at hm1 ⊢
        omega
      have hsub_not_odd : ¬ Odd (m - i) := by
        rw [Nat.even_iff] at hm_even hie
        rw [Nat.odd_iff]
        omega
      have hU : U E (m - i) = 0 := by
        unfold U
        simp [hsub_not_odd]
      simp [hU]
    · simp [hie]

private lemma U_succ (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (m : ℕ) :
    U E (m + 1) = conv (Wt E) (W E) m := by
  by_cases hm1 : Even (m + 1)
  · have hm1_not_odd : ¬ Odd (m + 1) := by
      rw [Nat.even_iff] at hm1
      rw [Nat.odd_iff]
      omega
    have hm_odd : Odd m := by
      rw [Nat.even_iff] at hm1
      rw [Nat.odd_iff]
      omega
    have hU : U E (m + 1) = 0 := by
      unfold U
      simp [hm1_not_odd]
    rw [hU]
    unfold conv
    refine Eq.symm (Finset.sum_eq_zero fun i hi => ?_)
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Wt_eq E h0 i]
    by_cases hie : Even i
    · have hsub_not_even : ¬ Even (m - i) := by
        rw [Nat.even_iff] at hie ⊢
        rw [Nat.odd_iff] at hm_odd
        omega
      have hW : W E (m - i) = 0 := by
        unfold W
        simp [hsub_not_even]
      simp [hW]
    · simp [hie]
  · have hm1_odd : Odd (m + 1) := Nat.not_even_iff_odd.mp hm1
    have hm_even : Even m := by
      rw [Nat.even_iff] at hm1 ⊢
      omega
    have hrec_m := hrec (m + 1) (Nat.succ_pos m)
    simp only [Nat.add_sub_cancel, hm1, ↓reduceIte, one_mul] at hrec_m
    have hU : U E (m + 1) = Polynomial.X * E (m + 1) := by
      unfold U P
      simp [hm1_odd]
    rw [hU, hrec_m, mul_add]
    unfold conv
    rw [Finset.sum_range_succ]
    have hlast :
        Polynomial.C (Nat.choose m m : ℚ) * Wt E m * W E (m - m) =
          Polynomial.X * E m := by
      have hW0 : W E 0 = 1 := by
        unfold W P
        simp
      rw [Nat.sub_self, Nat.choose_self, hW0, Wt_eq E h0 m]
      simp [hm_even]
    rw [hlast, add_comm (Polynomial.X * E m)]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hsub_ne : m - i ≠ 0 := by omega
    rw [Wt_eq E h0 i]
    by_cases hie : Even i
    · have hsub_even : Even (m - i) := by
        rw [Nat.even_iff] at hm_even hie ⊢
        omega
      have hW : W E (m - i) = Polynomial.X * E (m - i) := by
        unfold W P
        simp [hsub_even, hsub_ne]
      rw [hW]
      simp only [hie, ↓reduceIte, mul_one]
      ring
    · simp [hie]

private lemma conv_W_sub_conv_U (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    conv (W E) (W E) n - conv (U E) (U E) n = delta0 n := by
  cases n with
  | zero =>
    unfold conv W U P delta0
    simp
  | succ m =>
    have hW : conv (W E) (W E) (m + 1) = 2 * conv (shift (W E)) (W E) m := by
      rw [conv_succ, conv_comm (W E) (shift (W E)) m, two_mul]
    have hU : conv (U E) (U E) (m + 1) = 2 * conv (shift (U E)) (U E) m := by
      rw [conv_succ, conv_comm (U E) (shift (U E)) m, two_mul]
    have hsW : conv (shift (W E)) (W E) m = conv (conv (Wt E) (U E)) (W E) m := by
      refine conv_congr (fun k _ => W_succ E h0 hrec k) (fun _ _ => rfl)
    have hsU : conv (shift (U E)) (U E) m = conv (conv (Wt E) (W E)) (U E) m := by
      refine conv_congr (fun k _ => U_succ E h0 hrec k) (fun _ _ => rfl)
    have heq : conv (shift (W E)) (W E) m = conv (shift (U E)) (U E) m := by
      rw [hsW, hsU, conv_assoc, conv_comm_fun (U E) (W E), ← conv_assoc]
    rw [hW, hU, heq, sub_self]
    simp [delta0]

private lemma two_mul_P_succ (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    2 * P E (n + 1) =
      conv (P E) (P E) n + 2 * (Polynomial.X - 1) * P E n + delta0 n := by
  have hPsucc : P E (n + 1) = conv (Wt E) (P E) n := by
    rw [P_eq_W_add_U E (n + 1), W_succ E h0 hrec n, U_succ E h0 hrec n]
    have hPfun : conv (Wt E) (P E) n = conv (Wt E) (fun k => W E k + U E k) n :=
      conv_congr (fun _ _ => rfl) (fun k _ => P_eq_W_add_U E k)
    rw [hPfun, conv_add_right]
    ring
  have hWt : conv (Wt E) (P E) n =
      conv (W E) (P E) n + (Polynomial.X - 1) * P E n := by
    have hcongr : conv (Wt E) (P E) n =
        conv (fun k => W E k + (Polynomial.X - 1) * delta0 k) (P E) n :=
      conv_congr (fun k _ => Wt_eq_W_add_delta0 E k) (fun _ _ => rfl)
    rw [hcongr, conv_add_left, conv_smul_left, conv_delta0_left]
  have hWP : conv (W E) (P E) n = conv (W E) (W E) n + conv (W E) (U E) n := by
    have hcongr : conv (W E) (P E) n = conv (W E) (fun k => W E k + U E k) n :=
      conv_congr (fun _ _ => rfl) (fun k _ => P_eq_W_add_U E k)
    rw [hcongr, conv_add_right]
  have hPP : conv (P E) (P E) n =
      conv (W E) (W E) n + 2 * conv (W E) (U E) n + conv (U E) (U E) n := by
    have hcongr : conv (P E) (P E) n =
        conv (fun k => W E k + U E k) (fun k => W E k + U E k) n :=
      conv_congr (fun k _ => P_eq_W_add_U E k) (fun k _ => P_eq_W_add_U E k)
    rw [hcongr, conv_add_left, conv_add_right, conv_add_right, conv_comm (U E) (W E)]
    ring
  have hdiff := conv_W_sub_conv_U E h0 hrec n
  rw [hPsucc, hWt, hWP, hPP]
  linear_combination hdiff

private noncomputable def Q (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  Polynomial.derivative (P E n)

private lemma derivative_delta0 (n : ℕ) : Polynomial.derivative (delta0 n) = 0 := by
  unfold delta0
  by_cases hn : n = 0 <;> simp [hn]

private lemma Q_succ (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    Q E (n + 1) =
      conv (P E) (Q E) n + P E n + (Polynomial.X - 1) * Q E n := by
  have h2 := congrArg Polynomial.derivative (two_mul_P_succ E h0 hrec n)
  have h2C : (2 : Polynomial ℚ) = Polynomial.C 2 :=
    (map_ofNat (Polynomial.C : ℚ →+* Polynomial ℚ) 2).symm
  have hdL : Polynomial.derivative (2 * P E (n + 1)) = 2 * Q E (n + 1) := by
    rw [h2C, Polynomial.derivative_C_mul]
    rfl
  have hdPP : Polynomial.derivative (conv (P E) (P E) n) =
      2 * conv (P E) (Q E) n := by
    rw [derivative_conv]
    change conv (Q E) (P E) n + conv (P E) (Q E) n = 2 * conv (P E) (Q E) n
    rw [conv_comm (Q E) (P E), two_mul]
  have hdX : Polynomial.derivative (2 * (Polynomial.X - 1) * P E n) =
      2 * (P E n + (Polynomial.X - 1) * Q E n) := by
    have hmul : 2 * (Polynomial.X - 1) * P E n =
        Polynomial.C 2 * ((Polynomial.X - 1) * P E n) := by
      rw [← h2C]
      ring
    rw [hmul, Polynomial.derivative_C_mul, Polynomial.derivative_mul,
      Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_one,
      sub_zero, one_mul]
    change Polynomial.C 2 * (P E n + (Polynomial.X - 1) * Q E n) =
      2 * (P E n + (Polynomial.X - 1) * Q E n)
    rw [← h2C]
  rw [hdL, Polynomial.derivative_add, Polynomial.derivative_add,
    hdPP, hdX, derivative_delta0, add_zero] at h2
  have h2_mul : 2 * Q E (n + 1) =
      2 * (conv (P E) (Q E) n + P E n + (Polynomial.X - 1) * Q E n) := by
    linear_combination h2
  exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℚ) ≠ 0) h2_mul

private lemma P_succ_succ (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    P E (n + 2) =
      conv (shift (P E)) (P E) n + (Polynomial.X - 1) * P E (n + 1) := by
  have h2 := two_mul_P_succ E h0 hrec (n + 1)
  have hd : delta0 (n + 1) = 0 := by simp [delta0]
  have hPP : conv (P E) (P E) (n + 1) = 2 * conv (shift (P E)) (P E) n := by
    rw [conv_succ, conv_comm (P E) (shift (P E)) n, two_mul]
  rw [hd, add_zero, hPP] at h2
  have h2_mul : 2 * P E (n + 2) =
      2 * (conv (shift (P E)) (P E) n + (Polynomial.X - 1) * P E (n + 1)) := by
    linear_combination h2
  exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℚ) ≠ 0) h2_mul

private lemma conv_P_succ_mul_P (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    conv (P E) (fun k => ((k + 1 : ℕ) : Polynomial ℚ) * P E k) n =
      ((n + 2 : ℕ) : Polynomial ℚ) * P E (n + 1) -
        ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * P E n - delta0 n := by
  have h2sum :
      2 * conv (P E) (fun k => ((k + 1 : ℕ) : Polynomial ℚ) * P E k) n =
        ((n + 2 : ℕ) : Polynomial ℚ) * conv (P E) (P E) n := by
    rw [two_mul]
    nth_rw 2 [conv_comm]
    unfold conv
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : ((n - k + 1 : ℕ) : Polynomial ℚ) + ((k + 1 : ℕ) : Polynomial ℚ) =
        ((n + 2 : ℕ) : Polynomial ℚ) := by
      exact_mod_cast (by omega : (n - k + 1) + (k + 1) = n + 2)
    calc
      Polynomial.C (Nat.choose n k : ℚ) * P E k *
            (((n - k + 1 : ℕ) : Polynomial ℚ) * P E (n - k)) +
          Polynomial.C (Nat.choose n k : ℚ) *
            (((k + 1 : ℕ) : Polynomial ℚ) * P E k) * P E (n - k)
        = Polynomial.C (Nat.choose n k : ℚ) *
            (((n - k + 1 : ℕ) : Polynomial ℚ) + ((k + 1 : ℕ) : Polynomial ℚ)) *
            P E k * P E (n - k) := by ring
      _ = ((n + 2 : ℕ) : Polynomial ℚ) *
            (Polynomial.C (Nat.choose n k : ℚ) * P E k * P E (n - k)) := by
          rw [hcast]
          ring
  have hPP := two_mul_P_succ E h0 hrec n
  have hdelta : ((n + 2 : ℕ) : Polynomial ℚ) * delta0 n = 2 * delta0 n := by
    cases n with
    | zero => simp [delta0]
    | succ m => simp [delta0]
  have h2_mul :
      2 * conv (P E) (fun k => ((k + 1 : ℕ) : Polynomial ℚ) * P E k) n =
        2 * (((n + 2 : ℕ) : Polynomial ℚ) * P E (n + 1) -
          ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * P E n - delta0 n) := by
    rw [h2sum]
    linear_combination -((n + 2 : ℕ) : Polynomial ℚ) * hPP - hdelta
  exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℚ) ≠ 0) h2_mul

private noncomputable def Gamma (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  P E (n + 1) - ((n + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * P E n -
    Polynomial.X * (2 - Polynomial.X) * Q E n

private noncomputable def Delta (E : ℕ → Polynomial ℚ) (n : ℕ) : Polynomial ℚ :=
  Gamma E n - delta0 n

private lemma Delta_zero (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i)) :
    Delta E 0 = 0 := by
  have h1 := hrec 1 (le_refl 1)
  simp [h0] at h1
  unfold Delta Gamma Q P delta0
  simp [h1]

private lemma Delta_succ (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i))
    (n : ℕ) :
    Delta E (n + 1) =
      conv (P E) (Delta E) n + (Polynomial.X - 1) * Delta E n := by
  have hdelta1 : delta0 (n + 1) = 0 := by simp [delta0]
  have hconv : conv (P E) (Delta E) n =
      conv (shift (P E)) (P E) n -
        (Polynomial.X - 1) * (((n + 2 : ℕ) : Polynomial ℚ) * P E (n + 1) -
          ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * P E n - delta0 n) -
        Polynomial.X * (2 - Polynomial.X) * conv (P E) (Q E) n - P E n := by
    have hfun : conv (P E) (Delta E) n =
        conv (P E) (fun k =>
          shift (P E) k -
            (Polynomial.X - 1) * (((k + 1 : ℕ) : Polynomial ℚ) * P E k) -
            Polynomial.X * (2 - Polynomial.X) * Q E k - delta0 k) n := by
      refine conv_congr (fun _ _ => rfl) fun k _ => ?_
      unfold Delta Gamma shift
      ring
    rw [hfun, conv_sub_right, conv_sub_right, conv_sub_right,
      conv_comm (P E) (shift (P E)) n, conv_smul_right, conv_smul_right,
      conv_delta0_right, conv_P_succ_mul_P E h0 hrec n]
  have hLHS : Delta E (n + 1) =
      conv (shift (P E)) (P E) n + (Polynomial.X - 1) * P E (n + 1) -
        ((n + 2 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * P E (n + 1) -
        Polynomial.X * (2 - Polynomial.X) *
          (conv (P E) (Q E) n + P E n + (Polynomial.X - 1) * Q E n) := by
    unfold Delta Gamma
    rw [hdelta1, sub_zero, P_succ_succ E h0 hrec n, Q_succ E h0 hrec n]
  rw [hLHS, hconv]
  have hGamma : (Polynomial.X - 1) * Delta E n =
      (Polynomial.X - 1) * (P E (n + 1) -
        ((n + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1) * P E n -
        Polynomial.X * (2 - Polynomial.X) * Q E n - delta0 n) := by
    rfl
  rw [hGamma]
  have hcast : ((n + 2 : ℕ) : Polynomial ℚ) = ((n + 1 : ℕ) : Polynomial ℚ) + 1 := by
    push_cast
    ring
  rw [hcast]
  ring

private lemma Delta_eq_zero (E : ℕ → Polynomial ℚ) (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i)) :
    ∀ n : ℕ, Delta E n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact Delta_zero E h0 hrec
    | succ m =>
      rw [Delta_succ E h0 hrec m]
      have hconv : conv (P E) (Delta E) m = 0 := by
        unfold conv
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hm_lt : m - k < m + 1 := by omega
        rw [ih (m - k) hm_lt, mul_zero]
      rw [hconv, ih m (Nat.lt_succ_self m), mul_zero, zero_add]

theorem recurrence_to_ode (E : ℕ → Polynomial ℚ)
    (h0 : E 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      E n = (if Even n then 0 else 1) * E (n - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (n - 1),
          Polynomial.C (Nat.choose (n - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (n - 1 - i)) :
    ∀ n : ℕ, 1 ≤ n →
      E (n + 1) = (1 + (n : Polynomial ℚ) * (Polynomial.X - 1)) * E n +
        Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (E n) := by
  intro n hn
  have hDelta := Delta_eq_zero E h0 hrec n
  have hn_ne : n ≠ 0 := by omega
  have hdelta : delta0 n = 0 := by simp [delta0, hn_ne]
  have hPn : P E n = Polynomial.X * E n := by
    unfold P
    simp [hn_ne]
  have hPn1 : P E (n + 1) = Polynomial.X * E (n + 1) := by
    unfold P
    simp
  have hQn : Q E n = E n + Polynomial.X * Polynomial.derivative (E n) := by
    unfold Q
    rw [hPn, Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
  unfold Delta Gamma at hDelta
  rw [hdelta, sub_zero, hPn1, hPn, hQn] at hDelta
  have hmul : Polynomial.X * E (n + 1) =
      Polynomial.X * ((1 + (n : Polynomial ℚ) * (Polynomial.X - 1)) * E n +
        Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (E n)) := by
    have hcast : ((n + 1 : ℕ) : Polynomial ℚ) = (n : Polynomial ℚ) + 1 := by
      push_cast
      ring
    rw [hcast] at hDelta
    linear_combination hDelta
  exact mul_left_cancel₀ Polynomial.X_ne_zero hmul


noncomputable def simsunPoly (m : ℕ) : Polynomial ℚ :=
  ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter IsSimsun,
    Polynomial.X ^ (m - permDes w)

theorem simsunPoly_zero : simsunPoly 0 = 1 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 0))) = {1} := by
    ext w
    simp [Subsingleton.elim w 1]
  have hsim : IsSimsun (1 : Equiv.Perm (Fin 0)) := by
    intro j i hi
    simp at hi
  have hdes : permDes (1 : Equiv.Perm (Fin 0)) = 0 := by
    simp [permDes]
  rw [simsunPoly, huniv, Finset.filter_singleton, if_pos hsim, Finset.sum_singleton, hdes]
  simp

private def insertMaxFun {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    Fin (m + 1) → Fin (m + 1) :=
  pos.insertNth (Fin.last m) (fun i => (v i).castSucc)

private def insertMaxInvFun {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    Fin (m + 1) → Fin (m + 1) :=
  (Fin.last m).insertNth pos (fun k => pos.succAbove (v⁻¹ k))

private lemma succAbove_last_eq_castSucc {m : ℕ} (k : Fin m) :
    (Fin.last m).succAbove k = k.castSucc := by
  simp [Fin.succAbove]

private lemma insertMaxInvFun_insertMaxFun {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (x : Fin (m + 1)) :
    insertMaxInvFun pos v (insertMaxFun pos v x) = x := by
  by_cases hx : x = pos
  · subst hx
    simp [insertMaxFun, insertMaxInvFun]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    have h1 : insertMaxFun pos v (pos.succAbove i) = (Fin.last m).succAbove (v i) := by
      simp [insertMaxFun, succAbove_last_eq_castSucc]
    rw [h1]
    simp [insertMaxInvFun]

private lemma insertMaxFun_insertMaxInvFun {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (y : Fin (m + 1)) :
    insertMaxFun pos v (insertMaxInvFun pos v y) = y := by
  by_cases hy : y = Fin.last m
  · subst hy
    simp [insertMaxFun, insertMaxInvFun]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hy
    have h1 : insertMaxInvFun pos v ((Fin.last m).succAbove k) = pos.succAbove (v⁻¹ k) := by
      simp [insertMaxInvFun]
    rw [h1]
    simp [insertMaxFun, succAbove_last_eq_castSucc]

private def insertMax {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) where
  toFun := insertMaxFun pos v
  invFun := insertMaxInvFun pos v
  left_inv := insertMaxInvFun_insertMaxFun pos v
  right_inv := insertMaxFun_insertMaxInvFun pos v

private lemma insertMax_apply_self {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    insertMax pos v pos = Fin.last m := by
  simp [insertMax, insertMaxFun]

private lemma insertMax_apply_succAbove {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (i : Fin m) :
    insertMax pos v (pos.succAbove i) = (v i).castSucc := by
  simp [insertMax, insertMaxFun]

private lemma insertMax_symm_last {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    (insertMax pos v)⁻¹ (Fin.last m) = pos := by
  rw [Equiv.Perm.inv_eq_iff_eq]
  exact (insertMax_apply_self pos v).symm

private lemma extract_lt {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (w ((w⁻¹ (Fin.last m)).succAbove i) : ℕ) < m := by
  have hne : w ((w⁻¹ (Fin.last m)).succAbove i) ≠ Fin.last m := by
    intro heq
    have : (w⁻¹ (Fin.last m)).succAbove i = w⁻¹ (Fin.last m) :=
      w.injective (by simpa using heq)
    exact Fin.succAbove_ne (w⁻¹ (Fin.last m)) i this
  have hlt := (w ((w⁻¹ (Fin.last m)).succAbove i)).isLt
  have hval : (w ((w⁻¹ (Fin.last m)).succAbove i) : ℕ) ≠ m := by
    intro hv
    apply hne
    ext
    exact hv
  omega

private def extractPermFun {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) : Fin m :=
  ⟨(w ((w⁻¹ (Fin.last m)).succAbove i) : ℕ), extract_lt w i⟩

private lemma extractPermFun_castSucc {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    (extractPermFun w i).castSucc = w ((w⁻¹ (Fin.last m)).succAbove i) := by
  ext
  rfl

private def extractPermInvFun {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (k : Fin m) : Fin m :=
  let pos := w⁻¹ (Fin.last m)
  let y := w⁻¹ k.castSucc
  if hy : (y : ℕ) < (pos : ℕ) then
    ⟨y.val, lt_of_lt_of_le hy (Nat.le_of_lt_succ pos.isLt)⟩
  else
    ⟨y.val - 1, by
      have hne : y ≠ pos := by
        intro heq
        have : k.castSucc = Fin.last m := by simpa [y, pos] using congrArg w heq
        exact Fin.castSucc_ne_last k this
      have hygt : (pos : ℕ) < (y : ℕ) := by
        have hne' : (y : ℕ) ≠ (pos : ℕ) := fun h => hne (Fin.ext h)
        omega
      have hylt := y.isLt
      omega⟩

private lemma succAbove_extractPermInvFun {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    (w⁻¹ (Fin.last m)).succAbove (extractPermInvFun w k) = w⁻¹ k.castSucc := by
  dsimp only [extractPermInvFun]
  split_ifs with hy
  · rw [Fin.succAbove_of_castSucc_lt]
    · ext; rfl
    · exact Fin.lt_def.mpr hy
  · have hne : w⁻¹ k.castSucc ≠ w⁻¹ (Fin.last m) := by
      intro heq
      have : k.castSucc = Fin.last m := by simpa using congrArg w heq
      exact Fin.castSucc_ne_last k this
    have hygt : (w⁻¹ (Fin.last m) : ℕ) < (w⁻¹ k.castSucc : ℕ) := by
      have hne' : (w⁻¹ k.castSucc : ℕ) ≠ (w⁻¹ (Fin.last m) : ℕ) := fun h => hne (Fin.ext h)
      omega
    rw [Fin.succAbove_of_le_castSucc]
    · apply Fin.ext
      change (w⁻¹ k.castSucc : ℕ) - 1 + 1 = (w⁻¹ k.castSucc : ℕ)
      omega
    · rw [Fin.le_def]
      change (w⁻¹ (Fin.last m) : ℕ) ≤ (w⁻¹ k.castSucc : ℕ) - 1
      omega

private lemma extractPerm_left_inv {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (i : Fin m) :
    extractPermInvFun w (extractPermFun w i) = i := by
  apply (w⁻¹ (Fin.last m)).succAbove_right_injective
  rw [succAbove_extractPermInvFun, extractPermFun_castSucc]
  simp

private lemma extractPerm_right_inv {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) (k : Fin m) :
    extractPermFun w (extractPermInvFun w k) = k := by
  apply Fin.castSucc_injective
  rw [extractPermFun_castSucc, succAbove_extractPermInvFun]
  simp

private def extractPerm {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) : Equiv.Perm (Fin m) where
  toFun := extractPermFun w
  invFun := extractPermInvFun w
  left_inv := extractPerm_left_inv w
  right_inv := extractPerm_right_inv w

private def insertMaxEquiv (m : ℕ) :
    (Fin (m + 1) × Equiv.Perm (Fin m)) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun p := insertMax p.1 p.2
  invFun w := (w⁻¹ (Fin.last m), extractPerm w)
  left_inv p := by
    rcases p with ⟨pos, v⟩
    ext1
    · exact insertMax_symm_last pos v
    · apply Equiv.Perm.ext
      intro i
      simp only [extractPerm, Equiv.coe_fn_mk]
      apply Fin.castSucc_injective
      rw [extractPermFun_castSucc, insertMax_symm_last, insertMax_apply_succAbove]
  right_inv w := by
    apply Equiv.Perm.ext
    intro x
    let pos := w⁻¹ (Fin.last m)
    by_cases hx : x = pos
    · subst hx
      rw [insertMax_apply_self]
      simp [pos]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
      rw [insertMax_apply_succAbove]
      simp only [extractPerm, Equiv.coe_fn_mk]
      exact extractPermFun_castSucc w i

/- Step 2: Simsun characterization under insertMax -/

private lemma coe_fin_list_eq_map {n : ℕ} (l : List (Fin n)) :
    (do let a ← l; pure (a : ℕ)) = l.map Fin.val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a : ℕ) :: (do let x ← l; pure (x : ℕ)) = (a : ℕ) :: l.map Fin.val
    rw [ih]

private lemma noDoubleDescent_map_val_iff {n : ℕ} (l : List (Fin n)) :
    NoDoubleDescent (l.map Fin.val) ↔ NoDoubleDescent l := by
  unfold NoDoubleDescent
  simp only [List.length_map, List.getElem_map]
  constructor
  · intro h i hi ⟨h1, h2⟩
    exact h i hi ⟨Fin.lt_def.mpr h1, Fin.lt_def.mpr h2⟩
  · intro h i hi ⟨h1, h2⟩
    exact h i hi ⟨Fin.lt_def.mp h1, Fin.lt_def.mp h2⟩

private lemma list_eq_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => nomatch (hmem b).mpr List.mem_cons_self
  | a :: _, [], _, _, hmem => nomatch (hmem a).mp List.mem_cons_self
  | a :: l₁', b :: l₂', h₁, h₂, hmem => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · have ha : a ∈ b :: l₂' := (hmem a).mp List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact False.elim (lt_irrefl _ hlt)
        · exact False.elim (lt_asymm hlt (h₂.1 a ha'))
      · rfl
      · have hb : b ∈ a :: l₁' := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact False.elim (lt_irrefl _ hgt)
        · exact False.elim (lt_asymm hgt (h₁.1 b hb'))
    subst hab
    congr 1
    apply list_eq_of_pairwise_lt h₁.2 h₂.2
    intro x
    by_cases hxa : x = a
    · subst hxa
      constructor
      · intro hx; exact False.elim (lt_irrefl _ (h₁.1 x hx))
      · intro hx; exact False.elim (lt_irrefl _ (h₂.1 x hx))
    · have h := hmem x
      simp only [List.mem_cons, hxa, false_or] at h
      exact h

private lemma pairwise_lt_finRange (n : ℕ) : (List.finRange n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa [Fin.lt_def] using hij

private lemma finRange_filter_ne_eq_map_succAbove {m : ℕ} (pos : Fin (m + 1)) :
    (List.finRange (m + 1)).filter (fun x => decide (x ≠ pos)) =
      (List.finRange m).map pos.succAbove := by
  apply list_eq_of_pairwise_lt
  · exact (pairwise_lt_finRange (m + 1)).filter _
  · exact (pairwise_lt_finRange m).map _ (fun a b hab => pos.strictMono_succAbove hab)
  · intro x
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
    constructor
    · intro hne
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact Fin.succAbove_ne pos i

private lemma filter_insertMax_le {m j : ℕ} (hj : j ≤ m) (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) :
    (((List.finRange (m + 1)).map (insertMax pos v)).filter fun x => (x : ℕ) < j) =
      (((List.finRange m).map v).filter fun x => (x : ℕ) < j) := by
  rw [coe_fin_list_eq_map, coe_fin_list_eq_map, List.map_map, List.map_map,
    List.filter_map, List.filter_map]
  have hfilt :
      (List.finRange (m + 1)).filter ((fun x => decide (x < j)) ∘ Fin.val ∘ ⇑(insertMax pos v)) =
        ((List.finRange (m + 1)).filter (fun x => decide (x ≠ pos))).filter
          ((fun x => decide (x < j)) ∘ Fin.val ∘ ⇑(insertMax pos v)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : x = pos
    · subst hx
      have hnot : ¬ ((insertMax x v x : ℕ) < j) := by
        rw [insertMax_apply_self]
        simp only [Fin.val_last]
        omega
      simp only [Function.comp_apply, decide_eq_false hnot, ne_eq, not_true_eq_false, decide_false,
        Bool.false_and]
    · simp [hx]
  rw [hfilt, finRange_filter_ne_eq_map_succAbove, ← List.filter_map, List.map_map]
  have hcomp : (Fin.val ∘ ⇑(insertMax pos v)) ∘ pos.succAbove = Fin.val ∘ ⇑v := by
    funext i
    change ((insertMax pos v (pos.succAbove i) : Fin (m + 1)) : ℕ) = (v i : ℕ)
    rw [insertMax_apply_succAbove]
    rfl
  rw [hcomp, ← List.filter_map]

private lemma filter_of_le {n j : ℕ} (hj : n ≤ j) (w : Equiv.Perm (Fin n)) :
    (((List.finRange n).map w).filter fun x => (x : ℕ) < j) =
      ((List.finRange n).map w).map Fin.val := by
  rw [coe_fin_list_eq_map]
  apply List.filter_eq_self.mpr
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨x, _, rfl⟩
  simp only [decide_eq_true_eq]
  exact lt_of_lt_of_le x.isLt hj

private lemma insertMax_apply_lt {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m + 1) (hklt : k < (pos : ℕ)) :
    insertMax pos v ⟨k, hk⟩ = (v ⟨k, lt_of_lt_of_le hklt (Nat.le_of_lt_succ pos.isLt)⟩).castSucc := by
  have hk' : k < m := lt_of_lt_of_le hklt (Nat.le_of_lt_succ pos.isLt)
  have hsub : pos.succAbove ⟨k, hk'⟩ = ⟨k, hk⟩ := by
    rw [Fin.succAbove_of_castSucc_lt]
    · rfl
    · exact Fin.lt_def.mpr hklt
  rw [← hsub, insertMax_apply_succAbove]

private lemma insertMax_apply_eq {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m + 1) (hkeq : k = (pos : ℕ)) :
    insertMax pos v ⟨k, hk⟩ = Fin.last m := by
  have : (⟨k, hk⟩ : Fin (m + 1)) = pos := Fin.ext hkeq
  rw [this, insertMax_apply_self]

private lemma insertMax_apply_gt {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {k : ℕ} (hk : k < m + 1) (hkgt : (pos : ℕ) < k) :
    insertMax pos v ⟨k, hk⟩ = (v ⟨k - 1, by omega⟩).castSucc := by
  have hk1 : k - 1 < m := by omega
  have hsub : pos.succAbove ⟨k - 1, hk1⟩ = ⟨k, hk⟩ := by
    rw [Fin.succAbove_of_le_castSucc]
    · ext; simp; omega
    · exact Fin.le_def.mpr (by simp; omega)
  rw [← hsub, insertMax_apply_succAbove]

private def isDesPos {m : ℕ} (v : Equiv.Perm (Fin m)) (pos : Fin (m + 1)) : Prop :=
  ∃ h : (pos : ℕ) + 1 < m, v ⟨(pos : ℕ) + 1, h⟩ < v ⟨pos, Nat.lt_of_succ_lt h⟩

private lemma noDoubleDescent_insertMax_iff {m : ℕ} (pos : Fin (m + 1))
    (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    NoDoubleDescent ((List.finRange (m + 1)).map (insertMax pos v)) ↔ ¬ isDesPos v pos := by
  have hvfull : NoDoubleDescent ((List.finRange m).map v) := by
    have h := hv m
    rw [filter_of_le (le_refl m) v, noDoubleDescent_map_val_iff] at h
    exact h
  unfold NoDoubleDescent at hvfull ⊢
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk] at hvfull ⊢
  constructor
  · intro hndd ⟨hpos, hlt⟩
    apply hndd (pos : ℕ) (by omega)
    have h0 : insertMax pos v ⟨(pos : ℕ), by omega⟩ = Fin.last m :=
      insertMax_apply_eq pos v (by omega) rfl
    have h1 : insertMax pos v ⟨(pos : ℕ) + 1, by omega⟩ =
        (v ⟨(pos : ℕ), Nat.lt_of_succ_lt hpos⟩).castSucc :=
      insertMax_apply_gt pos v (by omega) (Nat.lt_succ_self _)
    have h2 : insertMax pos v ⟨(pos : ℕ) + 2, by omega⟩ = (v ⟨(pos : ℕ) + 1, hpos⟩).castSucc :=
      insertMax_apply_gt pos v (by omega) (by omega)
    rw [h0]
    rw [h1]
    rw [h2]
    exact ⟨Fin.castSucc_lt_last _, Fin.castSucc_lt_castSucc_iff.mpr hlt⟩
  · intro hnot i hi ⟨h1, h2⟩
    rcases lt_trichotomy (pos : ℕ) i with hpi | hpi | hip
    · have ha : insertMax pos v ⟨i, by omega⟩ = (v ⟨i - 1, by omega⟩).castSucc :=
        insertMax_apply_gt pos v (by omega) hpi
      have hb : insertMax pos v ⟨i + 1, by omega⟩ = (v ⟨i, by omega⟩).castSucc :=
        insertMax_apply_gt pos v (by omega) (by omega)
      have hc : insertMax pos v ⟨i + 2, hi⟩ = (v ⟨i + 1, by omega⟩).castSucc :=
        insertMax_apply_gt pos v hi (by omega)
      rw [ha] at h1
      rw [hb] at h1 h2
      rw [hc] at h2
      have h1' := Fin.castSucc_lt_castSucc_iff.mp h1
      have h2' := Fin.castSucc_lt_castSucc_iff.mp h2
      have hi1 : (i - 1) + 2 < m := by omega
      have heq1 : (⟨i - 1 + 1, by omega⟩ : Fin m) = ⟨i, by omega⟩ := Fin.ext (by simp; omega)
      have heq2 : (⟨i - 1 + 2, hi1⟩ : Fin m) = ⟨i + 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [← heq1] at h1' h2'
      rw [← heq2] at h2'
      exact hvfull (i - 1) hi1 ⟨h1', h2'⟩
    · apply hnot
      have hpos : (pos : ℕ) + 1 < m := by omega
      refine ⟨hpos, ?_⟩
      have hb : insertMax pos v ⟨i + 1, by omega⟩ =
          (v ⟨(pos : ℕ), Nat.lt_of_succ_lt hpos⟩).castSucc := by
        rw [insertMax_apply_gt pos v (by omega) (by omega)]
        congr 2; ext; simp; omega
      have hc : insertMax pos v ⟨i + 2, hi⟩ = (v ⟨(pos : ℕ) + 1, hpos⟩).castSucc := by
        rw [insertMax_apply_gt pos v hi (by omega)]
        congr 2; ext; simp; omega
      rw [hb, hc] at h2
      exact Fin.castSucc_lt_castSucc_iff.mp h2
    · rcases Nat.lt_or_eq_of_le (by omega : i + 1 ≤ (pos : ℕ)) with hip1 | hpi1
      · rcases Nat.lt_or_eq_of_le (by omega : i + 2 ≤ (pos : ℕ)) with hip2 | hpi2
        · have ha : insertMax pos v ⟨i, by omega⟩ = (v ⟨i, by omega⟩).castSucc :=
            insertMax_apply_lt pos v (by omega) hip
          have hb : insertMax pos v ⟨i + 1, by omega⟩ = (v ⟨i + 1, by omega⟩).castSucc :=
            insertMax_apply_lt pos v (by omega) hip1
          have hc : insertMax pos v ⟨i + 2, hi⟩ = (v ⟨i + 2, by omega⟩).castSucc :=
            insertMax_apply_lt pos v hi hip2
          rw [ha] at h1
          rw [hb] at h1 h2
          rw [hc] at h2
          exact hvfull i (by omega)
            ⟨Fin.castSucc_lt_castSucc_iff.mp h1, Fin.castSucc_lt_castSucc_iff.mp h2⟩
        · have hc : insertMax pos v ⟨i + 2, hi⟩ = Fin.last m :=
            insertMax_apply_eq pos v hi hpi2
          rw [hc] at h2
          exact not_lt_of_ge (Fin.le_last _) h2
      · have hb : insertMax pos v ⟨i + 1, by omega⟩ = Fin.last m :=
          insertMax_apply_eq pos v (by omega) hpi1
        rw [hb] at h1
        exact not_lt_of_ge (Fin.le_last _) h1

private lemma isSimsun_insertMax_iff {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m)) :
    IsSimsun (insertMax pos v) ↔ IsSimsun v ∧ ¬ isDesPos v pos := by
  constructor
  · intro hsim
    have hv : IsSimsun v := by
      intro j
      by_cases hj : j ≤ m
      · have h := hsim j
        rwa [filter_insertMax_le hj pos v] at h
      · have h := hsim m
        rw [filter_insertMax_le (le_refl m) pos v] at h
        rw [filter_of_le (le_refl m) v, noDoubleDescent_map_val_iff] at h
        rw [filter_of_le (by omega) v, noDoubleDescent_map_val_iff]
        exact h
    refine ⟨hv, ?_⟩
    have h := hsim (m + 1)
    rw [filter_of_le (le_refl (m + 1)) (insertMax pos v), noDoubleDescent_map_val_iff] at h
    exact (noDoubleDescent_insertMax_iff pos v hv).mp h
  · rintro ⟨hv, hnot⟩ j
    by_cases hj : j ≤ m
    · rw [filter_insertMax_le hj pos v]
      exact hv j
    · rw [filter_of_le (by omega) (insertMax pos v), noDoubleDescent_map_val_iff]
      exact (noDoubleDescent_insertMax_iff pos v hv).mpr hnot

/- Step 3: Descent sets and counting -/

private def desSet {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m =>
    ∃ h : (i : ℕ) + 1 < m, v ⟨(i : ℕ) + 1, h⟩ < v i

private lemma card_desSet {m : ℕ} (v : Equiv.Perm (Fin m)) :
    (desSet v).card = permDes v :=
  rfl

private def desPlus1Set {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m =>
    ∃ _ : 0 < (j : ℕ), v j < v ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j.isLt⟩

private lemma card_desPlus1Set {m : ℕ} (v : Equiv.Perm (Fin m)) :
    (desPlus1Set v).card = permDes v := by
  rw [← card_desSet v]
  symm
  refine Finset.card_bij (fun i hi => ⟨(i : ℕ) + 1, ?_⟩) ?_ ?_ ?_
  · simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hi.1
  · intro i hi
    simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h, hlt⟩
    simp only [desPlus1Set, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Nat.succ_pos _, ?_⟩
    have heq : (⟨(i : ℕ) + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h⟩ : Fin m) = i :=
      Fin.ext (Nat.add_sub_cancel _ 1)
    rw [heq]
    exact hlt
  · intro a _ b _ hab
    ext
    have := congrArg Fin.val hab
    dsimp at this
    omega
  · intro j hj
    simp only [desPlus1Set, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hpos, hlt⟩
    refine ⟨⟨(j : ℕ) - 1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
    simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by have := j.isLt; omega, ?_⟩
    have heq : (⟨((j : ℕ) - 1) + 1, by have := j.isLt; omega⟩ : Fin m) = j :=
      Fin.ext (by dsimp; omega)
    rw [heq]
    exact hlt

private lemma desSet_disjoint_desPlus1Set {m : ℕ} (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    Disjoint (desSet v) (desPlus1Set v) := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi0
  simp only [desPlus1Set, Finset.mem_filter, Finset.mem_univ, true_and] at hi1
  rcases hi0 with ⟨hlt, h1⟩
  rcases hi1 with ⟨hpos, h2⟩
  have hvfull : NoDoubleDescent ((List.finRange m).map v) := by
    have h := hv m
    rwa [filter_of_le (le_refl m) v, noDoubleDescent_map_val_iff] at h
  unfold NoDoubleDescent at hvfull
  simp only [List.length_map, List.length_finRange, List.getElem_map, List.getElem_finRange,
    Fin.cast_mk] at hvfull
  apply hvfull ((i : ℕ) - 1) (by omega)
  have heq1 : (⟨(i : ℕ) - 1 + 1, by omega⟩ : Fin m) = i := Fin.ext (by simp; omega)
  have heq2 : (⟨(i : ℕ) - 1 + 2, by omega⟩ : Fin m) = ⟨(i : ℕ) + 1, hlt⟩ :=
    Fin.ext (by simp; omega)
  rw [heq1, heq2]
  exact ⟨h2, h1⟩

private lemma two_mul_permDes_le {m : ℕ} (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    2 * permDes v ≤ m := by
  have hcard : (desSet v ∪ desPlus1Set v).card ≤ (Finset.univ : Finset (Fin m)).card :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint (desSet_disjoint_desPlus1Set v hv),
    card_desSet, card_desPlus1Set, Finset.card_fin] at hcard
  omega

private def D0 {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin (m + 1)) :=
  (desSet v).map Fin.castSuccEmb

private def D1 {m : ℕ} (v : Equiv.Perm (Fin m)) : Finset (Fin (m + 1)) :=
  (desPlus1Set v).map Fin.castSuccEmb

private lemma mem_D0_iff {m : ℕ} (v : Equiv.Perm (Fin m)) (pos : Fin (m + 1)) :
    pos ∈ D0 v ↔ isDesPos v pos := by
  simp only [D0, Finset.mem_map, Fin.castSuccEmb_apply, desSet, Finset.mem_filter,
    Finset.mem_univ, true_and, isDesPos]
  constructor
  · rintro ⟨i, ⟨hi, hlt⟩, rfl⟩
    exact ⟨hi, hlt⟩
  · rintro ⟨hpos, hlt⟩
    refine ⟨⟨pos, Nat.lt_of_succ_lt hpos⟩, ⟨hpos, hlt⟩, by ext; rfl⟩

private lemma last_not_mem_D0 {m : ℕ} (v : Equiv.Perm (Fin m)) : Fin.last m ∉ D0 v := by
  simp only [D0, Finset.mem_map, Fin.castSuccEmb_apply]
  rintro ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma last_not_mem_D1 {m : ℕ} (v : Equiv.Perm (Fin m)) : Fin.last m ∉ D1 v := by
  simp only [D1, Finset.mem_map, Fin.castSuccEmb_apply]
  rintro ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

private lemma D0_disjoint_D1 {m : ℕ} (v : Equiv.Perm (Fin m)) (hv : IsSimsun v) :
    Disjoint (D0 v) (D1 v) := by
  rw [Finset.disjoint_left]
  intro pos h0 h1
  simp only [D0, D1, Finset.mem_map, Fin.castSuccEmb_apply] at h0 h1
  rcases h0 with ⟨i, hi, rfl⟩
  rcases h1 with ⟨j, hj, hij⟩
  have heq : i = j := Fin.castSucc_injective _ hij.symm
  subst heq
  exact Finset.disjoint_left.mp (desSet_disjoint_desPlus1Set v hv) hi hj

private lemma mem_desSet_insertMax_lt {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {q : ℕ} (hq : q < m) (hqlt : q + 1 < (pos : ℕ)) :
    (⟨q, Nat.lt_succ_of_lt hq⟩ : Fin (m + 1)) ∈ desSet (insertMax pos v) ↔
      (⟨q, hq⟩ : Fin m) ∈ desSet v := by
  simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha : insertMax pos v ⟨q, Nat.lt_succ_of_lt hq⟩ = (v ⟨q, hq⟩).castSucc :=
    insertMax_apply_lt pos v (Nat.lt_succ_of_lt hq) (by omega)
  have hb : insertMax pos v ⟨q + 1, by omega⟩ = (v ⟨q + 1, by omega⟩).castSucc :=
    insertMax_apply_lt pos v (by omega) hqlt
  constructor
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb] at hlt
    exact Fin.castSucc_lt_castSucc_iff.mp hlt
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb]
    exact Fin.castSucc_lt_castSucc_iff.mpr hlt

private lemma not_mem_desSet_insertMax_pred {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {q : ℕ} (hq : q < m) (hqeq : q + 1 = (pos : ℕ)) :
    (⟨q, Nat.lt_succ_of_lt hq⟩ : Fin (m + 1)) ∉ desSet (insertMax pos v) := by
  simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨_, hlt⟩
  rw [insertMax_apply_eq pos v (by omega) hqeq] at hlt
  exact not_lt_of_ge (Fin.le_last _) hlt

private lemma mem_desSet_insertMax_self {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hpos : (pos : ℕ) < m) :
    pos ∈ desSet (insertMax pos v) := by
  simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨by omega, ?_⟩
  rw [insertMax_apply_self, insertMax_apply_gt pos v (by omega) (Nat.lt_succ_self _)]
  exact Fin.castSucc_lt_last _

private lemma mem_desSet_insertMax_gt {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    {q : ℕ} (hq : q < m) (hqgt : (pos : ℕ) < q) :
    (⟨q, Nat.lt_succ_of_lt hq⟩ : Fin (m + 1)) ∈ desSet (insertMax pos v) ↔
      (⟨q - 1, by omega⟩ : Fin m) ∈ desSet v := by
  simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have ha : insertMax pos v ⟨q, Nat.lt_succ_of_lt hq⟩ = (v ⟨q - 1, by omega⟩).castSucc :=
    insertMax_apply_gt pos v (Nat.lt_succ_of_lt hq) hqgt
  have hb : insertMax pos v ⟨q + 1, by omega⟩ = (v ⟨q, hq⟩).castSucc := by
    rw [insertMax_apply_gt pos v (by omega) (by omega)]
    rfl
  have heq : (⟨q - 1 + 1, by omega⟩ : Fin m) = ⟨q, hq⟩ := Fin.ext (by simp; omega)
  constructor
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb] at hlt
    rw [heq]
    exact Fin.castSucc_lt_castSucc_iff.mp hlt
  · rintro ⟨_, hlt⟩
    refine ⟨by omega, ?_⟩
    rw [ha, hb]
    rw [heq] at hlt
    exact Fin.castSucc_lt_castSucc_iff.mpr hlt

private lemma last_not_mem_desSet {m : ℕ} (w : Equiv.Perm (Fin (m + 1))) :
    Fin.last m ∉ desSet w := by
  simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨habs, _⟩
  simp only [Fin.val_last] at habs
  omega

private lemma desSet_insertMax_not_mem_D1 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hnot : pos ∉ D1 v) :
    ∀ x : Fin (m + 1),
      x ∈ desSet (insertMax pos v) ↔
        (x = pos ∧ pos ≠ Fin.last m) ∨
          x ∈ (desSet v).map ⟨pos.succAbove, Fin.succAbove_right_injective⟩ := by
  intro x
  by_cases hx : x = pos
  · rw [hx]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hdes
      refine Or.inl ⟨trivial, ?_⟩
      intro heq
      rw [heq] at hdes
      exact last_not_mem_desSet _ hdes
    · rintro (⟨_, hne⟩ | ⟨i, _, hi⟩)
      · have hpos : (pos : ℕ) < m := by
          have := pos.isLt
          have : (pos : ℕ) ≠ m := fun h => hne (Fin.ext h)
          omega
        exact mem_desSet_insertMax_self pos v hpos
      · exact False.elim (Fin.succAbove_ne pos i hi)
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
    have hnotpos : pos.succAbove i ≠ pos := Fin.succAbove_ne pos i
    simp only [hnotpos, false_and, false_or, Finset.mem_map, Function.Embedding.coeFn_mk,
      (pos.succAbove_right_injective).eq_iff, exists_eq_right]
    by_cases hi : (i : ℕ) < (pos : ℕ)
    · have hsub : pos.succAbove i = ⟨(i : ℕ), Nat.lt_succ_of_lt i.isLt⟩ := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.lt_def.mpr hi
      rw [hsub]
      rcases Nat.lt_or_eq_of_le (by omega : (i : ℕ) + 1 ≤ (pos : ℕ)) with hpi | hpi
      · rw [mem_desSet_insertMax_lt pos v i.isLt hpi]
      · constructor
        · intro hdes
          exact False.elim (not_mem_desSet_insertMax_pred pos v i.isLt hpi hdes)
        · intro hides
          exfalso
          apply hnot
          simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hides
          rcases hides with ⟨hi1, hlt⟩
          simp only [D1, Finset.mem_map, Fin.castSuccEmb_apply, desPlus1Set, Finset.mem_filter,
            Finset.mem_univ, true_and]
          have hpos_lt : (pos : ℕ) < m := by omega
          have hpos_gt0 : 0 < (pos : ℕ) := by omega
          have hlt' : v ⟨(pos : ℕ), hpos_lt⟩ <
              v ⟨((⟨(pos : ℕ), hpos_lt⟩ : Fin m) : ℕ) - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpos_lt⟩ := by
            have ha : (⟨(pos : ℕ), hpos_lt⟩ : Fin m) = ⟨(i : ℕ) + 1, hi1⟩ := Fin.ext hpi.symm
            have hb : (⟨((⟨(pos : ℕ), hpos_lt⟩ : Fin m) : ℕ) - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hpos_lt⟩ : Fin m) = i :=
              Fin.ext (by dsimp; omega)
            rw [hb, ha]
            exact hlt
          exact ⟨⟨(pos : ℕ), hpos_lt⟩, ⟨hpos_gt0, hlt'⟩, Fin.ext rfl⟩
    · have hge : (pos : ℕ) ≤ (i : ℕ) := by omega
      have hsub : pos.succAbove i = i.succ := by
        rw [Fin.succAbove_of_le_castSucc]
        exact Fin.le_def.mpr hge
      rw [hsub]
      by_cases him : (i : ℕ) + 1 < m
      · have hsucc : i.succ = ⟨(i : ℕ) + 1, Nat.lt_succ_of_lt him⟩ := Fin.ext rfl
        rw [hsucc, mem_desSet_insertMax_gt pos v him (by omega)]
        have heq : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
        rw [heq]
      · have heqm : (i : ℕ) + 1 = m := by have := i.isLt; omega
        have hlast : i.succ = Fin.last m := Fin.ext (by simp; omega)
        rw [hlast]
        constructor
        · intro hdes
          exact False.elim (last_not_mem_desSet _ hdes)
        · intro hides
          simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hides
          exact False.elim (him hides.1)

private lemma permDes_insertMax_last {m : ℕ} (v : Equiv.Perm (Fin m)) :
    permDes (insertMax (Fin.last m) v) = permDes v := by
  rw [← card_desSet, ← card_desSet]
  have heq : desSet (insertMax (Fin.last m) v) =
      (desSet v).map ⟨(Fin.last m).succAbove, Fin.succAbove_right_injective⟩ := by
    ext x
    rw [desSet_insertMax_not_mem_D1 (Fin.last m) v (last_not_mem_D1 v) x]
    simp
  rw [heq, Finset.card_map]

private lemma permDes_insertMax_not_mem_S1 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hne : pos ≠ Fin.last m) (hnot : pos ∉ D1 v) :
    permDes (insertMax pos v) = permDes v + 1 := by
  rw [← card_desSet, ← card_desSet]
  have heq : desSet (insertMax pos v) =
      insert pos ((desSet v).map ⟨pos.succAbove, Fin.succAbove_right_injective⟩) := by
    ext x
    rw [desSet_insertMax_not_mem_D1 pos v hnot x, Finset.mem_insert]
    simp [hne]
  rw [heq, Finset.card_insert_of_notMem, Finset.card_map]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨i, _, hi⟩
  exact Fin.succAbove_ne pos i hi

private lemma permDes_insertMax_mem_D1 {m : ℕ} (pos : Fin (m + 1)) (v : Equiv.Perm (Fin m))
    (hmem : pos ∈ D1 v) :
    permDes (insertMax pos v) = permDes v := by
  simp only [D1, Finset.mem_map, Fin.castSuccEmb_apply, desPlus1Set, Finset.mem_filter,
    Finset.mem_univ, true_and] at hmem
  rcases hmem with ⟨j, ⟨hjpos, hjlt⟩, rfl⟩
  let p0 : Fin (m + 1) := ⟨(j : ℕ) - 1, by omega⟩
  rw [← card_desSet, ← card_desSet]
  have heq : desSet (insertMax j.castSucc v) =
      (desSet v).map ⟨p0.succAbove, Fin.succAbove_right_injective⟩ := by
    ext x
    by_cases hx : x = p0
    · rw [hx]
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hdes
        have hp0 : p0 = ⟨(j : ℕ) - 1, Nat.lt_succ_of_lt (by omega : (j : ℕ) - 1 < m)⟩ := rfl
        rw [hp0] at hdes
        exact False.elim (not_mem_desSet_insertMax_pred j.castSucc v (by omega)
          (by simp; omega) hdes)
      · rintro ⟨i, _, hi⟩
        exact False.elim (Fin.succAbove_ne p0 i hi)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hx
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
        (p0.succAbove_right_injective).eq_iff, exists_eq_right]
      rcases lt_trichotomy (i : ℕ) (p0 : ℕ) with hip | hip | hpi
      · have hsub : p0.succAbove i = ⟨(i : ℕ), Nat.lt_succ_of_lt i.isLt⟩ := by
          rw [Fin.succAbove_of_castSucc_lt]
          · rfl
          · exact Fin.lt_def.mpr hip
        have hltp : (i : ℕ) + 1 < (j.castSucc : ℕ) := by simp [p0] at hip ⊢; omega
        rw [hsub, mem_desSet_insertMax_lt j.castSucc v i.isLt hltp]
      · have hsub : p0.succAbove i = j.castSucc := by
          rw [Fin.succAbove_of_le_castSucc]
          · ext; simp [p0] at hip ⊢; omega
          · exact Fin.le_def.mpr (le_of_eq hip.symm)
        rw [hsub]
        constructor
        · intro _
          simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [p0] at hip ⊢; omega, ?_⟩
          have heq1 : (⟨(i : ℕ) + 1, by simp [p0] at hip ⊢; omega⟩ : Fin m) = j :=
            Fin.ext (by simp [p0] at hip ⊢; omega)
          have heq2 : i = ⟨(j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) j.isLt⟩ :=
            Fin.ext (by simp [p0] at hip ⊢; omega)
          rw [heq1, heq2]
          exact hjlt
        · intro _
          exact mem_desSet_insertMax_self j.castSucc v j.isLt
      · have hsub : p0.succAbove i = i.succ := by
          rw [Fin.succAbove_of_le_castSucc]
          exact Fin.le_def.mpr (le_of_lt hpi)
        rw [hsub]
        by_cases him : (i : ℕ) + 1 < m
        · have hsucc : i.succ = ⟨(i : ℕ) + 1, Nat.lt_succ_of_lt him⟩ := Fin.ext rfl
          have hgtj : (j.castSucc : ℕ) < (i : ℕ) + 1 := by simp [p0] at hpi ⊢; omega
          rw [hsucc, mem_desSet_insertMax_gt j.castSucc v him hgtj]
          have heq : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin m) = i := Fin.ext (by simp)
          rw [heq]
        · have heqm : (i : ℕ) + 1 = m := by have := i.isLt; omega
          have hlast : i.succ = Fin.last m := Fin.ext (by simp; omega)
          rw [hlast]
          constructor
          · intro hdes
            exact False.elim (last_not_mem_desSet _ hdes)
          · intro hides
            simp only [desSet, Finset.mem_filter, Finset.mem_univ, true_and] at hides
            exact False.elim (him hides.1)
  rw [heq, Finset.card_map]

private lemma poly_step_identity (m d : ℕ) (hd : 2 * d ≤ m) :
    ((1 + d : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - d) +
      ((m - 2 * d : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - (d + 1)) =
    (1 + ((m + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1)) * Polynomial.X ^ (m - d) +
      Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (Polynomial.X ^ (m - d)) := by
  by_cases hm : m = 0
  · subst hm
    have hd0 : d = 0 := by omega
    subst hd0
    simp
  · have hmd : 1 ≤ m - d := by omega
    obtain ⟨k, hk⟩ : ∃ k, m - d = k + 1 := ⟨m - d - 1, by omega⟩
    have hk1 : m + 1 - d = k + 2 := by omega
    have hk2 : m + 1 - (d + 1) = k + 1 := by omega
    rw [hk1, hk2, hk, Polynomial.derivative_X_pow]
    have hsub1 : ((m - 2 * d : ℕ) : Polynomial ℚ) = (m : Polynomial ℚ) - 2 * (d : Polynomial ℚ) := by
      rw [Nat.cast_sub hd]
      push_cast
      ring
    have hsub2 : Polynomial.C ((k + 1 : ℕ) : ℚ) = (m : Polynomial ℚ) - (d : Polynomial ℚ) := by
      have hk' : k + 1 = m - d := hk.symm
      rw [Polynomial.C_eq_natCast, hk', Nat.cast_sub (by omega)]
    rw [hsub1, hsub2]
    push_cast
    ring

theorem simsunPoly_recurrence (m : ℕ) :
    simsunPoly (m + 1) =
      (1 + ((m + 1 : ℕ) : Polynomial ℚ) * (Polynomial.X - 1)) * simsunPoly m +
        Polynomial.X * (2 - Polynomial.X) * Polynomial.derivative (simsunPoly m) := by
  rw [simsunPoly, simsunPoly]
  have hsum_lhs :
      (∑ p ∈ (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun (insertMax p.1 p.2)),
        (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (insertMax p.1 p.2))) =
      ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1)))).filter IsSimsun,
        (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes w) := by
    refine Finset.sum_bij (fun p _ => insertMax p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro a _ b _ hab
      exact (insertMaxEquiv m).injective hab
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨(insertMaxEquiv m).symm w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := (insertMaxEquiv m).apply_symm_apply w
        change insertMax ((insertMaxEquiv m).symm w).1 ((insertMaxEquiv m).symm w).2 = w at h
        rwa [h]
      · exact (insertMaxEquiv m).apply_symm_apply w
    · intro p _
      rfl
  rw [← hsum_lhs]
  have hfilt :
      (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun (insertMax p.1 p.2)) =
        (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun p.2 ∧ ¬ isDesPos p.2 p.1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isSimsun_insertMax_iff p.1 p.2
  rw [hfilt]
  have hprod :
      (∑ p ∈ (Finset.univ : Finset (Fin (m + 1) × Equiv.Perm (Fin m))).filter
          (fun p => IsSimsun p.2 ∧ ¬ isDesPos p.2 p.1),
        (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (insertMax p.1 p.2))) =
      ∑ v ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))).filter IsSimsun,
        ∑ pos ∈ (Finset.univ : Finset (Fin (m + 1))).filter (fun pos => ¬ isDesPos v pos),
          (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (insertMax pos v)) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro v _
    by_cases hv : IsSimsun v <;> simp [hv]
  rw [hprod]
  rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro v hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  let G := (Finset.univ : Finset (Fin (m + 1))).filter (fun pos => ¬ isDesPos v pos)
  let S1 := insert (Fin.last m) (D1 v)
  have hS1_sub : S1 ⊆ G := by
    intro pos hpos
    simp only [S1, Finset.mem_insert] at hpos
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, ← mem_D0_iff]
    rcases hpos with rfl | hmem
    · exact last_not_mem_D0 v
    · exact (Finset.disjoint_right.mp (D0_disjoint_D1 v hv)) hmem
  rw [← Finset.sum_sdiff hS1_sub]
  have hsum_S1 :
      ∑ pos ∈ S1, Polynomial.X ^ (m + 1 - permDes (insertMax pos v)) =
        ((1 + permDes v : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - permDes v) := by
    have hcongr :
        ∑ pos ∈ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (insertMax pos v)) =
          ∑ _pos ∈ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes v) := by
      refine Finset.sum_congr rfl ?_
      intro pos hpos
      simp only [S1, Finset.mem_insert] at hpos
      rcases hpos with rfl | hmem
      · rw [permDes_insertMax_last]
      · rw [permDes_insertMax_mem_D1 pos v hmem]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcardS1 : S1.card = 1 + permDes v := by
      dsimp only [S1]
      rw [Finset.card_insert_of_notMem (last_not_mem_D1 v), D1, Finset.card_map,
        card_desPlus1Set, add_comm]
    rw [hcardS1]
  have hsum_sdiff :
      ∑ pos ∈ G \ S1, Polynomial.X ^ (m + 1 - permDes (insertMax pos v)) =
        ((m - 2 * permDes v : ℕ) : Polynomial ℚ) * Polynomial.X ^ (m + 1 - (permDes v + 1)) := by
    have hcongr :
        ∑ pos ∈ G \ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - permDes (insertMax pos v)) =
          ∑ _pos ∈ G \ S1, (Polynomial.X : Polynomial ℚ) ^ (m + 1 - (permDes v + 1)) := by
      refine Finset.sum_congr rfl ?_
      intro pos hpos
      simp only [Finset.mem_sdiff, S1, Finset.mem_insert, not_or] at hpos
      rw [permDes_insertMax_not_mem_S1 pos v hpos.2.1 hpos.2.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcardG : G.card = m + 1 - permDes v := by
      have hGeq : G = Finset.univ \ D0 v := by
        ext pos
        simp [G, mem_D0_iff]
      rw [hGeq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
        Finset.card_fin, D0, Finset.card_map, card_desSet]
    have hcardS1 : S1.card = 1 + permDes v := by
      dsimp only [S1]
      rw [Finset.card_insert_of_notMem (last_not_mem_D1 v), D1, Finset.card_map,
        card_desPlus1Set, add_comm]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS1_sub, hcardG, hcardS1]
    congr 1
    omega
  rw [add_comm (∑ pos ∈ G \ S1, _), hsum_S1, hsum_sdiff]
  exact poly_step_identity m (permDes v) (two_mul_permDes_le v hv)


theorem part1_simsun : ∀ n : ℕ, 1 ≤ n →
    treeInvEnum n (-1) =
      ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (n - 1)))).filter IsSimsun,
        Polynomial.X ^ (n - 1 - permDes w) := by
  let E : ℕ → Polynomial ℚ := fun k => (treeInvEnum k (-1)).map (algebraMap ℤ ℚ)
  have hE0 : E 0 = 1 := by
    simp [E, treeInvEnum_zero]
  have hErec : ∀ k : ℕ, 1 ≤ k →
      E k = (if Even k then 0 else 1) * E (k - 1) +
        Polynomial.X * ∑ i ∈ Finset.range (k - 1),
          Polynomial.C (Nat.choose (k - 1) i : ℚ) * (if Even i then 1 else 0) *
            E i * E (k - 1 - i) := by
    intro k hk
    have ht := congrArg (Polynomial.map (algebraMap ℤ ℚ)) (treeInvEnum_recurrence k hk)
    simp only [E, ht, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sum,
      Polynomial.map_C, Polynomial.map_X]
    congr 1
    · by_cases hke : Even k <;> simp [hke]
    · congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hie : Even i <;> simp [hie]
  have hEode := recurrence_to_ode E hE0 hErec
  have hE1 : E 1 = 1 := by
    have h1 := hErec 1 (le_refl 1)
    simp [hE0] at h1
    exact h1
  have hEq : ∀ m : ℕ, E (m + 1) = simsunPoly m := by
    intro m
    induction m with
    | zero =>
        rw [zero_add, hE1, simsunPoly_zero]
    | succ m ih =>
        rw [hEode (m + 1) (Nat.le_add_left 1 m), ih, simsunPoly_recurrence]
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hm : E (m + 1) = simsunPoly m := hEq m
  have hmap : simsunPoly m =
      (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (m + 1 - 1)))).filter IsSimsun,
        Polynomial.X ^ (m + 1 - 1 - permDes w)).map (algebraMap ℤ ℚ) := by
    simp [simsunPoly, Polynomial.map_sum]
  rw [hmap] at hm
  exact Polynomial.map_injective (algebraMap ℤ ℚ) Int.cast_injective hm

end Part1Simsun


namespace Part2Alt

open scoped Classical
open OMA.S_arxiv_2510_22385

section Parking

lemma exists_notMem_ge (used : Finset ℕ) (p : ℕ) : ∃ m, p ≤ m ∧ m ∉ used := by
  by_contra h
  push Not at h
  have hsub : Finset.Ico p (p + used.card + 1) ⊆ used := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    exact h x hx.1
  have hcard := Finset.card_le_card hsub
  simp only [Nat.card_Ico] at hcard
  omega

/-- Smallest natural number `>= p` not in `used`. -/
noncomputable def firstFree (used : Finset ℕ) (p : ℕ) : ℕ :=
  Nat.find (exists_notMem_ge used p)

lemma le_firstFree (used : Finset ℕ) (p : ℕ) : p ≤ firstFree used p :=
  (Nat.find_spec (exists_notMem_ge used p)).1

lemma firstFree_notMem (used : Finset ℕ) (p : ℕ) : firstFree used p ∉ used :=
  (Nat.find_spec (exists_notMem_ge used p)).2

lemma lt_firstFree_mem {used : Finset ℕ} {p t : ℕ} (hpt : p ≤ t) (ht : t < firstFree used p) :
    t ∈ used := by
  by_contra hmem
  exact Nat.find_min (exists_notMem_ge used p) ht ⟨hpt, hmem⟩

lemma firstFree_eq_iff {used : Finset ℕ} {p s : ℕ} :
    firstFree used p = s ↔ p ≤ s ∧ s ∉ used ∧ ∀ t, p ≤ t → t < s → t ∈ used := by
  constructor
  · rintro rfl
    exact ⟨le_firstFree used p, firstFree_notMem used p, fun t h1 h2 => lt_firstFree_mem h1 h2⟩
  · rintro ⟨hps, hs, hmin⟩
    apply le_antisymm
    · exact Nat.find_le ⟨hps, hs⟩
    · by_contra hlt
      exact absurd (hmin _ (le_firstFree used p) (Nat.lt_of_not_le hlt)) (firstFree_notMem used p)

lemma firstFree_mono_subset {u₁ u₂ : Finset ℕ} (hsub : u₁ ⊆ u₂) (p : ℕ) :
    firstFree u₁ p ≤ firstFree u₂ p := by
  by_contra hlt
  have hlt' : firstFree u₂ p < firstFree u₁ p := Nat.lt_of_not_le hlt
  have hmem : firstFree u₂ p ∈ u₁ := lt_firstFree_mem (le_firstFree u₂ p) hlt'
  exact firstFree_notMem u₂ p (hsub hmem)

lemma firstFree_eq_of_agree_le {u₁ u₂ : Finset ℕ} {p r : ℕ}
    (hagree : ∀ t ≤ r, t ∈ u₁ ↔ t ∈ u₂) (hle : firstFree u₁ p ≤ r) :
    firstFree u₂ p = firstFree u₁ p := by
  rw [firstFree_eq_iff]
  refine ⟨le_firstFree u₁ p, ?_, ?_⟩
  · rw [← hagree _ hle]; exact firstFree_notMem u₁ p
  · intro t hpt ht
    rw [← hagree _ (le_trans ht.le hle)]
    exact lt_firstFree_mem hpt ht

lemma firstFree_gt_of_agree_le {u₁ u₂ : Finset ℕ} {p r : ℕ}
    (hagree : ∀ t ≤ r, t ∈ u₁ ↔ t ∈ u₂) (hgt : r < firstFree u₁ p) :
    r < firstFree u₂ p := by
  by_contra hle
  have hle' : firstFree u₂ p ≤ r := Nat.le_of_not_lt hle
  have heq : firstFree u₁ p = firstFree u₂ p :=
    firstFree_eq_of_agree_le (fun t ht => (hagree t ht).symm) hle'
  omega

/-- Simulate greedy car arrival on list `u`, returning `(spotMap, finalUsed)`. -/
noncomputable def parkRun {n : ℕ} (pref : Fin n → ℕ) :
    Finset ℕ → (Fin n → ℕ) → List (Fin n) → (Fin n → ℕ) × Finset ℕ
  | used, spot, [] => (spot, used)
  | used, spot, c :: cs =>
    let s := firstFree used (pref c)
    parkRun pref (insert s used) (Function.update spot c s) cs

@[simp] lemma parkRun_nil {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ) :
    parkRun pref used spot [] = (spot, used) := rfl

@[simp] lemma parkRun_cons {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (c : Fin n) (cs : List (Fin n)) :
    parkRun pref used spot (c :: cs) =
      parkRun pref (insert (firstFree used (pref c)) used)
        (Function.update spot c (firstFree used (pref c))) cs := rfl

lemma parkRun_append {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u v : List (Fin n)) :
    parkRun pref used spot (u ++ v) =
      parkRun pref (parkRun pref used spot u).2 (parkRun pref used spot u).1 v := by
  induction u generalizing used spot with
  | nil => rfl
  | cons c cs ih => simp [parkRun_cons, ih]

lemma parkRun_subset {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) : used ⊆ (parkRun pref used spot u).2 := by
  induction u generalizing used spot with
  | nil => exact Finset.Subset.rfl
  | cons c cs ih =>
    simp only [parkRun_cons]
    exact Finset.Subset.trans (Finset.subset_insert _ _) (ih _ _)

lemma parkRun_spot_of_notMem {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) {x : Fin n} (hx : x ∉ u) :
    (parkRun pref used spot u).1 x = spot x := by
  induction u generalizing used spot with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, not_or] at hx
    simp only [parkRun_cons]
    rw [ih _ _ hx.2, Function.update_of_ne hx.1]

lemma parkRun_used_eq {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) :
    (parkRun pref used spot u).2 = used ∪ u.toFinset.image (parkRun pref used spot u).1 := by
  induction u generalizing used spot with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [parkRun_cons, List.toFinset_cons]
    rw [ih _ _ hu.2]
    have hc : (parkRun pref (insert (firstFree used (pref c)) used)
        (Function.update spot c (firstFree used (pref c))) cs).1 c = firstFree used (pref c) := by
      rw [parkRun_spot_of_notMem _ _ _ cs hu.1, Function.update_self]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ((rfl | hy) | ⟨z, hz, rfl⟩)
      · right; exact ⟨c, Or.inl rfl, hc⟩
      · exact Or.inl hy
      · right; exact ⟨z, Or.inr hz, rfl⟩
    · rintro (hy | ⟨z, rfl | hz, rfl⟩)
      · exact Or.inl (Or.inr hy)
      · left; left; exact hc
      · exact Or.inr ⟨z, hz, rfl⟩

lemma parkRun_mem_used {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) {x : Fin n} (hx : x ∈ u) :
    (parkRun pref used spot u).1 x ∈ (parkRun pref used spot u).2 := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons]
    rcases hx with rfl | hcs
    · by_cases hmem : x ∈ cs
      · exact ih _ _ hmem
      · rw [parkRun_spot_of_notMem pref _ _ cs hmem, Function.update_self]
        exact parkRun_subset pref _ _ cs (Finset.mem_insert_self _ _)
    · exact ih _ _ hcs

lemma parkRun_notMem_initial_used {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) {x : Fin n} (hx : x ∈ u) :
    (parkRun pref used spot u).1 x ∉ used := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons]
    rcases hx with rfl | hcs
    · rw [parkRun_spot_of_notMem _ _ _ cs hu.1, Function.update_self]
      exact firstFree_notMem used (pref x)
    · exact fun hmem => ih _ _ hu.2 hcs (Finset.mem_insert_of_mem hmem)

lemma parkRun_injOn {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) :
    Set.InjOn (parkRun pref used spot u).1 u.toFinset := by
  induction u generalizing used spot with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [parkRun_cons, List.coe_toFinset, List.mem_cons]
    intro x hx y hy hxy
    have hnot : ∀ z ∈ cs,
        (parkRun pref (insert (firstFree used (pref c)) used)
          (Function.update spot c (firstFree used (pref c))) cs).1 z ≠
            firstFree used (pref c) := fun z hz heq =>
      parkRun_notMem_initial_used pref (insert (firstFree used (pref c)) used) _ cs hu.2 hz
        (by rw [heq]; exact Finset.mem_insert_self _ _)
    have hc : (parkRun pref (insert (firstFree used (pref c)) used)
        (Function.update spot c (firstFree used (pref c))) cs).1 c = firstFree used (pref c) := by
      rw [parkRun_spot_of_notMem _ _ _ cs hu.1, Function.update_self]
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · rw [hc] at hxy; exact absurd hxy.symm (hnot y hy)
    · rw [hc] at hxy; exact absurd hxy (hnot x hx)
    · exact ih _ _ hu.2 (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy) hxy

lemma parkRun_pref_le {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) {x : Fin n} (hx : x ∈ u) :
    pref x ≤ (parkRun pref used spot u).1 x := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons]
    rcases hx with rfl | hcs
    · rw [parkRun_spot_of_notMem _ _ _ cs hu.1, Function.update_self]
      exact le_firstFree used (pref x)
    · exact ih _ _ hu.2 hcs

lemma parkRun_le_of_notMem_used {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) {r : ℕ} (hr : r ∉ (parkRun pref used spot u).2)
    {x : Fin n} (hx : x ∈ u) (hpx : pref x ≤ r) :
    (parkRun pref used spot u).1 x < r := by
  induction u generalizing used spot with
  | nil => simp at hx
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons] at hx
    simp only [parkRun_cons] at hr ⊢
    rcases hx with rfl | hcs
    · rw [parkRun_spot_of_notMem _ _ _ cs hu.1, Function.update_self]
      have hr0 : r ∉ insert (firstFree used (pref x)) used :=
        fun h => hr (parkRun_subset pref _ _ cs h)
      rw [Finset.mem_insert, not_or] at hr0
      by_contra hge
      have hlt : r < firstFree used (pref x) :=
        lt_of_le_of_ne (Nat.le_of_not_lt hge) hr0.1
      exact hr0.2 (lt_firstFree_mem hpx hlt)
    · exact ih _ _ hu.2 hr hcs

lemma parkRun_used_card {n : ℕ} (pref : Fin n → ℕ) (used : Finset ℕ) (spot : Fin n → ℕ)
    (u : List (Fin n)) (hu : u.Nodup) :
    (parkRun pref used spot u).2.card = used.card + u.length := by
  induction u generalizing used spot with
  | nil => simp
  | cons c cs ih =>
    rw [List.nodup_cons] at hu
    simp only [parkRun_cons, List.length_cons]
    rw [ih _ _ hu.2, Finset.card_insert_of_notMem (firstFree_notMem used (pref c))]
    omega

/-- Any `Nodup` sublist of cars under a parking content `b` parks strictly within `{0, ..., n-1}`. -/
lemma parkRun_lt_of_pf_content {n : ℕ} (b : Fin n → Fin n)
    (hb : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card)
    (u : List (Fin n)) (hu : u.Nodup) {x : Fin n} (hx : x ∈ u) :
    (parkRun (fun c => (b c : ℕ)) ∅ (fun _ => n) u).1 x < n := by
  set res := parkRun (fun c => (b c : ℕ)) ∅ (fun _ => n) u
  by_contra hge
  have hge' : n ≤ res.1 x := Nat.le_of_not_lt hge
  have hcard_res : res.2.card = u.length := by
    simpa using parkRun_used_card (fun c => (b c : ℕ)) ∅ (fun _ => n) u hu
  have hlen_le : u.length ≤ n := by
    simpa [Fintype.card_fin] using hu.length_le_card
  have hnot_all : ∃ r ∈ Finset.range n, r ∉ res.2 := by
    by_contra hall
    push Not at hall
    have hxmem : res.1 x ∈ res.2 := parkRun_mem_used _ _ _ u hx
    have hsub : insert (res.1 x) (Finset.range n) ⊆ res.2 := by
      intro t ht
      rw [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · exact hxmem
      · exact hall t ht
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_range] at hle
    omega
  let empties := (Finset.range n).filter (· ∉ res.2)
  have hempties : empties.Nonempty := by
    rcases hnot_all with ⟨r, hr1, hr2⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨hr1, hr2⟩⟩
  let r := empties.max' hempties
  have hr_mem := Finset.max'_mem empties hempties
  rw [Finset.mem_filter, Finset.mem_range] at hr_mem
  have hr_not : r ∉ res.2 := hr_mem.2
  have habove : ∀ t, r < t → t < n → t ∈ res.2 := by
    intro t hrt htn
    by_contra hnt
    have htle := Finset.le_max' empties t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, hnt⟩)
    omega
  let bigSpots := insert (res.1 x) (Finset.Ico (r + 1) n)
  have hbig_sub : bigSpots ⊆ res.2 := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_Ico] at ht
    rcases ht with rfl | ⟨ht1, ht2⟩
    · exact parkRun_mem_used _ _ _ u hx
    · exact habove t ht1 ht2
  have hbig_card : n - r ≤ bigSpots.card := by
    rw [Finset.card_insert_of_notMem (by simp [Finset.mem_Ico]; omega), Nat.card_Ico]
    omega
  have hbig_eq : res.2 = u.toFinset.image res.1 := by
    simpa using parkRun_used_eq (fun c => (b c : ℕ)) ∅ (fun _ => n) u hu
  have hbig_from_gt : bigSpots ⊆ (u.toFinset.filter (fun c => r < (b c : ℕ))).image res.1 := by
    intro t ht
    have hmem : t ∈ u.toFinset.image res.1 := hbig_eq ▸ hbig_sub ht
    rcases Finset.mem_image.mp hmem with ⟨c, hcu, rfl⟩
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcu, ?_⟩, rfl⟩
    by_contra hle
    have hlt := parkRun_le_of_notMem_used (fun d => (b d : ℕ)) ∅ (fun _ => n) u hu hr_not
      (List.mem_toFinset.mp hcu) (Nat.le_of_not_lt hle)
    change res.1 c < r at hlt
    rw [Finset.mem_insert, Finset.mem_Ico] at ht
    rcases ht with htx | ⟨ht1, _⟩ <;> omega
  have hfilt_ge : n - r ≤ (u.toFinset.filter (fun c => r < (b c : ℕ))).card := by
    calc n - r ≤ bigSpots.card := hbig_card
    _ ≤ ((u.toFinset.filter (fun c => r < (b c : ℕ))).image res.1).card :=
        Finset.card_le_card hbig_from_gt
    _ ≤ (u.toFinset.filter (fun c => r < (b c : ℕ))).card := Finset.card_image_le
  have hle_univ : (u.toFinset.filter (fun c => r < (b c : ℕ))).card ≤
      (Finset.univ.filter (fun c : Fin n => r < (b c : ℕ))).card :=
    Finset.card_le_card (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
  have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun c => (b c : ℕ) ≤ r)
  have hsmall := hb ⟨r, hr_mem.1⟩
  have hsmall' : r + 1 ≤ (Finset.univ.filter (fun c : Fin n => (b c : ℕ) ≤ r)).card := by
    simpa [Fin.le_iff_val_le_val] using hsmall
  have hnot_eq : (Finset.univ.filter (fun c : Fin n => r < (b c : ℕ))) =
      (Finset.univ.filter (fun c : Fin n => ¬ (b c : ℕ) ≤ r)) := by
    ext c; simp [not_le]
  rw [← hnot_eq, Finset.card_univ, Fintype.card_fin] at hcomp
  omega

/-- If all cars `c` with `b c <= r` appear in `u`, then spot `r` is occupied after parking `u`. -/
lemma parkRun_mem_used_of_all_le {n : ℕ} (b : Fin n → Fin n)
    (hb : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card)
    (u : List (Fin n)) (hu : u.Nodup) (r : Fin n)
    (hall : ∀ c : Fin n, b c ≤ r → c ∈ u) :
    r.val ∈ (parkRun (fun c => (b c : ℕ)) ∅ (fun _ => n) u).2 := by
  by_contra hr
  set res := parkRun (fun c => (b c : ℕ)) ∅ (fun _ => n) u
  have hsub : Finset.univ.filter (fun c : Fin n => b c ≤ r) ⊆ u.toFinset :=
    fun c hc => List.mem_toFinset.mpr (hall c (Finset.mem_filter.mp hc).2)
  have himg_sub : (Finset.univ.filter (fun c : Fin n => b c ≤ r)).image res.1 ⊆ Finset.range r.val := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨c, hc, rfl⟩
    rw [Finset.mem_range]
    have hle : (b c : ℕ) ≤ r.val := Fin.le_iff_val_le_val.mp (Finset.mem_filter.mp hc).2
    exact parkRun_le_of_notMem_used _ ∅ (fun _ => n) u hu hr
      (hall c (Finset.mem_filter.mp hc).2) hle
  have hinj : Set.InjOn res.1 (Finset.univ.filter fun c : Fin n => b c ≤ r) :=
    (parkRun_injOn _ ∅ (fun _ => n) u hu).mono (fun x hx => hsub hx)
  have hcard := Finset.card_image_of_injOn hinj ▸ Finset.card_le_card himg_sub
  rw [Finset.card_range] at hcard
  have := hb r
  omega

/-- Key invariant when inserting `c` (with `r < pref c`) into a car sequence: spots `<= r` stay
fixed and `used` only grows above `r`. -/
lemma parkRun_insert_invariant {n : ℕ} (pref : Fin n → ℕ) (r : ℕ) :
    ∀ (v : List (Fin n)) (u₁ u₂ : Finset ℕ) (s₁ s₂ : Fin n → ℕ),
      u₁ ⊆ u₂ →
      (∀ t ≤ r, t ∈ u₁ ↔ t ∈ u₂) →
      (∀ x, (s₁ x ≤ r → s₂ x = s₁ x) ∧ (r < s₁ x → r < s₂ x)) →
      (parkRun pref u₁ s₁ v).2 ⊆ (parkRun pref u₂ s₂ v).2 ∧
      (∀ t ≤ r, t ∈ (parkRun pref u₁ s₁ v).2 ↔ t ∈ (parkRun pref u₂ s₂ v).2) ∧
      (∀ x, ((parkRun pref u₁ s₁ v).1 x ≤ r → (parkRun pref u₂ s₂ v).1 x = (parkRun pref u₁ s₁ v).1 x) ∧
            (r < (parkRun pref u₁ s₁ v).1 x → r < (parkRun pref u₂ s₂ v).1 x)) := by
  intro v
  induction v with
  | nil =>
    intro u₁ u₂ s₁ s₂ hu hagree hs
    exact ⟨hu, hagree, hs⟩
  | cons a vs ih =>
    intro u₁ u₂ s₁ s₂ hu hagree hs
    simp only [parkRun_cons]
    set p₁ := firstFree u₁ (pref a)
    set p₂ := firstFree u₂ (pref a)
    have hsub' : insert p₁ u₁ ⊆ insert p₂ u₂ := by
      intro t ht
      rw [Finset.mem_insert] at ht
      rcases ht with rfl | ht
      · by_cases hmem : p₁ ∈ u₂
        · exact Finset.mem_insert_of_mem hmem
        · have heq : p₂ = p₁ := le_antisymm (Nat.find_le ⟨le_firstFree u₁ (pref a), hmem⟩)
            (firstFree_mono_subset hu (pref a))
          rw [heq]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hu ht)
    have hagree' : ∀ t ≤ r, t ∈ insert p₁ u₁ ↔ t ∈ insert p₂ u₂ := by
      intro t htr
      by_cases hp1 : p₁ ≤ r
      · have hp2 : p₂ = p₁ := firstFree_eq_of_agree_le hagree hp1
        simp only [Finset.mem_insert, hp2, hagree t htr]
      · have hp1' : r < p₁ := Nat.lt_of_not_le hp1
        have hp2' : r < p₂ := firstFree_gt_of_agree_le hagree hp1'
        have hne1 : t ≠ p₁ := by omega
        have hne2 : t ≠ p₂ := by omega
        simp only [Finset.mem_insert, hne1, hne2, false_or, hagree t htr]
    have hs' : ∀ x, (Function.update s₁ a p₁ x ≤ r →
        Function.update s₂ a p₂ x = Function.update s₁ a p₁ x) ∧
        (r < Function.update s₁ a p₁ x → r < Function.update s₂ a p₂ x) := by
      intro x
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self]
        constructor
        · intro hp1; exact firstFree_eq_of_agree_le hagree hp1
        · intro hp1; exact firstFree_gt_of_agree_le hagree hp1
      · simp only [Function.update_of_ne hxa]
        exact hs x
    exact ih _ _ _ _ hsub' hagree' hs'

end Parking

section CorHopkins

lemma isParkingFunction_count {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π)
    (r : Fin n) : r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => π c ≤ r).card := by
  rcases hπ with ⟨σ, _, hle⟩
  have hsub : (Finset.univ.filter fun j : Fin n => j ≤ r).image σ ⊆
      Finset.univ.filter fun c : Fin n => π c ≤ r := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (hle j) (Finset.mem_filter.mp hj).2⟩
  have hle_card := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective] at hle_card
  have hflt : (Finset.univ.filter fun j : Fin n => j ≤ r).card = r.val + 1 := by
    have heq : (Finset.univ.filter fun j : Fin n => j ≤ r) =
        (Finset.range (r.val + 1)).attach.image fun j => ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) r.isLt⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      constructor
      · intro hj; exact ⟨j.val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hj), Fin.ext rfl⟩
      · rintro ⟨k, hk, hkj⟩; subst hkj; exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hk)
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congr_arg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  omega

lemma isParkingFunction_comp_perm {n : ℕ} {b : Fin n → Fin n} (hmono : Monotone b)
    (hle : ∀ j : Fin n, b j ≤ j) (w : Equiv.Perm (Fin n)) : IsParkingFunction (b ∘ w) :=
  ⟨w⁻¹, by simpa [Function.comp_def] using hmono, by simpa [Function.comp_def] using hle⟩

/-- Parking outcome map `Fin n -> ℕ`. -/
noncomputable def ocFun {n : ℕ} (π : Fin n → Fin n) : Fin n → ℕ :=
  (parkRun (fun c => (π c : ℕ)) ∅ (fun _ => n) (List.finRange n)).1

lemma ocFun_lt {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π) (i : Fin n) :
    ocFun π i < n :=
  parkRun_lt_of_pf_content π (isParkingFunction_count hπ) (List.finRange n)
    (List.nodup_finRange n) (List.mem_finRange i)

lemma ocFun_inj {n : ℕ} (π : Fin n → Fin n) : Function.Injective (ocFun π) := by
  intro i j hij
  exact parkRun_injOn _ ∅ (fun _ => n) (List.finRange n) (List.nodup_finRange n)
    (by simp) (by simp) hij

/-- Parking outcome permutation `oc(pi) in S_n`. -/
noncomputable def oc {n : ℕ} (π : Fin n → Fin n) (hπ : IsParkingFunction π) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i => ⟨ocFun π i, ocFun_lt hπ i⟩)
    (Finite.injective_iff_bijective.mp fun _ _ h => ocFun_inj π (congr_arg Fin.val h))

lemma oc_val {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π) (i : Fin n) :
    (oc π hπ i : ℕ) = ocFun π i := rfl

lemma parkRun_map_perm {n : ℕ} (b : Fin n → ℕ) (w : Equiv.Perm (Fin n)) :
    ∀ (l : List (Fin n)) (used : Finset ℕ) (s₁ s₂ : Fin n → ℕ),
      (∀ x, s₁ x = s₂ (w x)) →
      (parkRun (b ∘ w) used s₁ l).2 = (parkRun b used s₂ (l.map w)).2 ∧
      ∀ x, (parkRun (b ∘ w) used s₁ l).1 x = (parkRun b used s₂ (l.map w)).1 (w x) := by
  intro l
  induction l with
  | nil =>
    intro used s₁ s₂ hs
    exact ⟨rfl, hs⟩
  | cons c cs ih =>
    intro used s₁ s₂ hs
    simp only [List.map_cons, parkRun_cons, Function.comp_apply]
    apply ih
    intro x
    by_cases hxc : x = c
    · subst hxc; simp [Function.update_self]
    · simp [Function.update_of_ne hxc, Function.update_of_ne (w.injective.ne hxc), hs x]

lemma oc_comp_perm {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hble : ∀ j, b j ≤ j)
    (w : Equiv.Perm (Fin n)) (i : Fin n) :
    (oc (b ∘ w) (isParkingFunction_comp_perm hb hble w) i : ℕ) =
      (parkRun (fun c => (b c : ℕ)) ∅ (fun _ => n) ((List.finRange n).map w)).1 (w i) :=
  (parkRun_map_perm (fun c => (b c : ℕ)) w (List.finRange n) ∅ (fun _ => n) (fun _ => n)
    fun _ => rfl).2 i

lemma pow_X_eq_sum_powerset {n : ℕ} (s : Finset (Fin n)) :
    (Polynomial.X : Polynomial ℤ) ^ s.card =
      ∑ A ∈ s.powerset, (Polynomial.X - 1) ^ A.card := by
  have h1 : (Polynomial.X : Polynomial ℤ) ^ s.card =
      ∏ _ ∈ s, (1 + (Polynomial.X - 1 : Polynomial ℤ)) := by
    rw [add_sub_cancel, Finset.prod_const]
  rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const]

noncomputable def board {n : ℕ} (b : Fin n → Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < b p.2

def IsRook {n : ℕ} (b : Fin n → Fin n) (R : Finset (Fin n × Fin n)) : Prop :=
  R ⊆ board b ∧ ∀ p ∈ R, ∀ q ∈ R, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

noncomputable def rooks {n : ℕ} (b : Fin n → Fin n) : Finset (Finset (Fin n × Fin n)) :=
  (board b).powerset.filter (IsRook b)

noncomputable def excedSet {n : ℕ} (π : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i => i < π i

noncomputable def desSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∃ h : (i : ℕ) + 1 < n, w ⟨(i : ℕ) + 1, h⟩ < w i

noncomputable def remCols {n : ℕ} (R : Finset (Fin n × Fin n)) : Finset (Fin n) :=
  Finset.univ \ R.image Prod.snd

noncomputable def PermCols {n : ℕ} (R : Finset (Fin n × Fin n)) : Type :=
  {f : Fin (remCols R).card → Fin n // Function.Injective f ∧ Finset.univ.image f = remCols R}

noncomputable instance {n : ℕ} (R : Finset (Fin n × Fin n)) : Fintype (PermCols R) := by
  unfold PermCols
  infer_instance

lemma permCols_card_eq_lhs {n : ℕ} (b : Fin n → Fin n) (R : Finset (Fin n × Fin n))
    (hR : R ∈ rooks b) :
    (Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
      wa.2 ⊆ excedSet (b ∘ wa.1) ∧ wa.2.image (fun i => (i, wa.1 i)) = R).card =
      Fintype.card (PermCols R) := by
  have hRook : IsRook b R := (Finset.mem_filter.mp hR).2
  let rows := R.image Prod.fst
  let cols := R.image Prod.snd
  have hcard_rc : rows.card = R.card ∧ cols.card = R.card := by
    constructor
    · refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
      by_contra hne
      exact (hRook.2 p hp q hq hne).1 hpq
    · refine Finset.card_image_of_injOn fun p hp q hq hpq => ?_
      by_contra hne
      exact (hRook.2 p hp q hq hne).2 hpq
  have hrowCount : (Finset.univ \ rows).card = (remCols R).card := by
    rw [remCols, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    exact congrArg (n - ·) (hcard_rc.1.trans hcard_rc.2.symm)
  let rowIso := (Finset.univ \ rows).orderIsoOfFin hrowCount
  have hr_unique : ∀ r ∈ rows, ∃! c, (r, c) ∈ R := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨r', c'⟩, hmem, rfl⟩
    refine ⟨c', hmem, fun c hc => ?_⟩
    by_contra hne
    exact (hRook.2 _ hc _ hmem (by simp [hne])).1 rfl
  let Fset := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ excedSet (b ∘ wa.1) ∧ wa.2.image (fun i => (i, wa.1 i)) = R
  rw [← Fintype.card_coe Fset]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun ⟨⟨w, A⟩, hwA⟩ =>
        ⟨fun k => w (rowIso k).1,
          w.injective.comp (Subtype.val_injective.comp rowIso.injective), ?_⟩
      invFun := fun f => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hmem : A ⊆ excedSet (b ∘ w) ∧ A.image (fun i => (i, w i)) = R :=
      (Finset.mem_filter.mp hwA).2
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hkc⟩
      rw [remCols, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hcol
      rcases Finset.mem_image.mp hcol with ⟨⟨r', c'⟩, hmem', hc'⟩
      dsimp only at hc'
      let rk : Fin n := (rowIso k).1
      have hrc' : (r', w rk) ∈ R := hkc ▸ hc'.symm ▸ hmem'
      have hrcA : (r', w rk) ∈ A.image (fun i => (i, w i)) := hmem.2.symm ▸ hrc'
      rcases Finset.mem_image.mp hrcA with ⟨i, _, hi_eq⟩
      have hi1 : i = rk := w.injective (congr_arg Prod.snd hi_eq)
      have hir : i = r' := congr_arg Prod.fst hi_eq
      have hk_not : rk ∉ rows := (Finset.mem_sdiff.mp (rowIso k).2).2
      apply hk_not
      rw [← hi1, hir]
      exact Finset.mem_image.mpr ⟨(r', w rk), hrc', rfl⟩
    · intro hnot
      have hnot' : ∀ r' c', (r', c') ∈ R → c' ≠ c := by
        intro r' c' hmem' hc'
        rw [remCols, Finset.mem_sdiff] at hnot
        exact hnot.2 (Finset.mem_image.mpr ⟨(r', c'), hmem', hc'⟩)
      have hmem_diff : w⁻¹ c ∈ Finset.univ \ rows := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hrow
        rcases Finset.mem_image.mp hrow with ⟨⟨r', c'⟩, hmem', hreq⟩
        dsimp only at hreq
        have hmemA := hmem.2 ▸ hmem'
        rcases Finset.mem_image.mp hmemA with ⟨i, _, hi_eq⟩
        have hi1 : i = r' := congr_arg Prod.fst hi_eq
        have hi2 : w i = c' := congr_arg Prod.snd hi_eq
        rw [hi1, hreq] at hi2
        change w (w.symm c) = c' at hi2
        rw [w.apply_symm_apply] at hi2
        exact hnot' r' c' hmem' hi2.symm
      refine ⟨rowIso.symm ⟨w⁻¹ c, hmem_diff⟩, ?_⟩
      have heq := congr_arg Subtype.val (rowIso.apply_symm_apply ⟨w⁻¹ c, hmem_diff⟩)
      dsimp only at heq
      rw [heq]
      change w (w.symm c) = c
      exact w.apply_symm_apply c
  · -- invFun
    let g : Fin n → Fin n := fun r =>
      if hr : r ∈ rows then Classical.choose (hr_unique r hr).exists
      else f.1 (rowIso.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)
    have hf_img : ∀ k, f.1 k ∈ remCols R := fun k =>
      Eq.mp (congrArg (fun S => f.1 k ∈ S) f.2.2) (Finset.mem_image_of_mem f.1 (Finset.mem_univ k))
    have hg_inj : Function.Injective g := by
      intro r₁ r₂ hgeq
      by_cases h1 : r₁ ∈ rows <;> by_cases h2 : r₂ ∈ rows
      · have h1m := Classical.choose_spec (hr_unique r₁ h1).exists
        have h2m := Classical.choose_spec (hr_unique r₂ h2).exists
        simp only [g, dif_pos h1, dif_pos h2] at hgeq
        rw [hgeq] at h1m
        by_contra hne
        exact (hRook.2 _ h1m _ h2m (by simp [hne])).2 rfl
      · exfalso
        have h1m := Classical.choose_spec (hr_unique r₁ h1).exists
        simp only [g, dif_pos h1, dif_neg h2] at hgeq
        have hmem_rem := hf_img (rowIso.symm ⟨r₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩)
        rw [← hgeq, remCols, Finset.mem_sdiff] at hmem_rem
        exact hmem_rem.2 (Finset.mem_image.mpr ⟨_, h1m, rfl⟩)
      · exfalso
        have h2m := Classical.choose_spec (hr_unique r₂ h2).exists
        simp only [g, dif_neg h1, dif_pos h2] at hgeq
        have hmem_rem := hf_img (rowIso.symm ⟨r₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩)
        rw [hgeq, remCols, Finset.mem_sdiff] at hmem_rem
        exact hmem_rem.2 (Finset.mem_image.mpr ⟨_, h2m, rfl⟩)
      · simp only [g, dif_neg h1, dif_neg h2] at hgeq
        have hk := rowIso.symm.injective (f.2.1 hgeq)
        exact congr_arg Subtype.val hk
    let w := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
    refine ⟨(w, rows), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro r hr
      simp only [excedSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      have hrm := Classical.choose_spec (hr_unique r hr).exists
      have hbd := hRook.1 hrm
      rw [board, Finset.mem_filter] at hbd
      change r < b (g r)
      simpa [g, dif_pos hr] using hbd.2
    · ext ⟨r, c⟩
      simp only [Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨r', hr', rfl, rfl⟩
        have hrm := Classical.choose_spec (hr_unique r' hr').exists
        simpa [w, g, dif_pos hr'] using hrm
      · intro hrc
        have hr : r ∈ rows := Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
        refine ⟨r, hr, rfl, ?_⟩
        have hrm := Classical.choose_spec (hr_unique r hr).exists
        have hc_eq := (hr_unique r hr).unique hrm hrc
        simpa [w, g, dif_pos hr] using hc_eq
  · rintro ⟨⟨w, A⟩, hwA⟩
    have hmem : A ⊆ excedSet (b ∘ w) ∧ A.image (fun i => (i, w i)) = R :=
      (Finset.mem_filter.mp hwA).2
    have hA_eq : A = rows := by
      dsimp only [rows]
      rw [← hmem.2, Finset.image_image]
      ext x
      simp
    apply Subtype.ext
    ext1
    · ext r
      simp only [Equiv.ofBijective_apply]
      by_cases hr : r ∈ rows
      · have hrm : (r, Classical.choose (hr_unique r hr).exists) ∈ A.image (fun i => (i, w i)) := by
          rw [hmem.2]; exact Classical.choose_spec (hr_unique r hr).exists
        rcases Finset.mem_image.mp hrm with ⟨i, _, hi_eq⟩
        have hi1 : i = r := congr_arg Prod.fst hi_eq
        have hi2 : w i = _ := congr_arg Prod.snd hi_eq
        subst hi1
        simp [dif_pos hr, hi2]
      · simp [dif_neg hr, rowIso.apply_symm_apply]
    · exact hA_eq.symm
  · intro f
    apply Subtype.ext
    ext k
    simp only [Equiv.ofBijective_apply]
    have hk_not : (rowIso k).1 ∉ rows := (Finset.mem_sdiff.mp (rowIso k).2).2
    rw [dif_neg hk_not]
    have hsub : (⟨(rowIso k).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_not⟩⟩ : ↥(Finset.univ \ rows)) = rowIso k :=
      Subtype.ext rfl
    rw [hsub, rowIso.symm_apply_apply]

lemma lhs_fixed_content {n : ℕ} (b : Fin n → Fin n) :
    ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ pfExced (b ∘ w) =
      ∑ R ∈ rooks b, (Polynomial.X - 1) ^ R.card * Polynomial.C (Fintype.card (PermCols R) : ℤ) := by
  have h1 : ∀ w : Equiv.Perm (Fin n),
      (Polynomial.X : Polynomial ℤ) ^ pfExced (b ∘ w) =
        ∑ A ∈ (excedSet (b ∘ w)).powerset, (Polynomial.X - 1) ^ A.card :=
    fun w => pow_X_eq_sum_powerset (excedSet (b ∘ w))
  simp_rw [h1]
  let S := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ excedSet (b ∘ wa.1)
  have hS : (∑ w : Equiv.Perm (Fin n), ∑ A ∈ (excedSet (b ∘ w)).powerset, (Polynomial.X - 1 : Polynomial ℤ) ^ A.card) =
      ∑ wa ∈ S, (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card := by
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun w => (excedSet (b ∘ w)).powerset) (fun _ A => (Polynomial.X - 1 : Polynomial ℤ) ^ A.card)
    rw [hsig]
    refine Finset.sum_bij (fun p _ => (p.1, p.2))
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hp2⟩)
      (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
      (fun wa hwa => ⟨⟨wa.1, wa.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_powerset.mpr (Finset.mem_filter.mp hwa).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hS]
  have hmap : ∀ wa ∈ S, wa.2.image (fun i => (i, wa.1 i)) ∈ rooks b := by
    intro ⟨w, A⟩ hwa
    have hA : A ⊆ excedSet (b ∘ w) := (Finset.mem_filter.mp hwa).2
    rw [rooks, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_filter.mp (hA hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      have hi' := Finset.mem_filter.mp (hA hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hpq (by subst h; rfl)
      exact ⟨hij, w.injective.ne hij⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hcard_eq : ∀ wa ∈ S.filter (fun wa => wa.2.image (fun i => (i, wa.1 i)) = R),
      (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card = (Polynomial.X - 1 : Polynomial ℤ) ^ R.card := by
    intro ⟨w, A⟩ hwa
    have h2 := (Finset.mem_filter.mp hwa).2
    have hinj : Set.InjOn (fun i => (i, w i)) A := fun i _ j _ h => congr_arg Prod.fst h
    rw [← h2, Finset.card_image_of_injOn hinj]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Polynomial.C_eq_natCast]
  congr 1
  have hfilter : S.filter (fun wa => wa.2.image (fun i => (i, wa.1 i)) = R) =
      Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
        wa.2 ⊆ excedSet (b ∘ wa.1) ∧ wa.2.image (fun i => (i, wa.1 i)) = R := by
    ext wa; simp [S]
  rw [hfilter, permCols_card_eq_lhs b R hR]

noncomputable def phiRook {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j)
    (w : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  A.image fun i : Fin n =>
    (if h : (i : ℕ) + 1 < n then
      oc (b ∘ w) (isParkingFunction_comp_perm hb hle w) ⟨(i : ℕ) + 1, h⟩
     else ⟨0, Nat.zero_lt_of_lt i.isLt⟩, w i)

lemma parkRun_take_succ_eq_spot {n : ℕ} (pref : Fin n → ℕ) (i : Fin n) :
    let u₀ := (parkRun pref ∅ (fun _ => n) ((List.finRange n).take i.val)).2
    (parkRun pref ∅ (fun _ => n) (List.finRange n)).1 i = firstFree u₀ (pref i) := by
  have h2 : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
    rw [← List.cons_getElem_drop_succ (h := by simp [i.isLt])]; simp
  have hsplit : List.finRange n = (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
    conv_lhs => rw [← List.take_append_drop i.val (List.finRange n), h2]
    simp
  rw [hsplit, parkRun_append, parkRun_append]
  have hnot : i ∉ (List.finRange n).drop (i.val + 1) := by
    intro hmem
    have hnd := List.nodup_finRange n
    rw [hsplit, List.nodup_append] at hnd
    exact hnd.2.2 i (by simp) i hmem rfl
  rw [parkRun_spot_of_notMem _ _ _ _ hnot]
  simp [parkRun_cons, Function.update_self]

lemma phiRook_mem_rooks {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j)
    (w : Equiv.Perm (Fin n)) {A : Finset (Fin n)}
    (hA : A ⊆ desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w))) :
    phiRook b hb hle w A ∈ rooks b ∧ (phiRook b hb hle w A).card = A.card := by
  set σ := oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)
  have hcard : (phiRook b hb hle w A).card = A.card := by
    refine Finset.card_image_of_injOn fun i _ j _ hij => w.injective (congr_arg Prod.snd hij)
  refine ⟨?_, hcard⟩
  have hsub : phiRook b hb hle w A ⊆ board b := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi_des := Finset.mem_filter.mp (hA hi)
    rcases hi_des.2 with ⟨hi1, hlt⟩
    simp only [dif_pos hi1, board, Finset.mem_filter, Finset.mem_univ, true_and]
    change σ ⟨i.val + 1, hi1⟩ < b (w i)
    have hsplit : List.finRange n = (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) := by
      have h2 : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
        rw [← List.cons_getElem_drop_succ (h := by simp [i.isLt])]; simp
      conv_lhs => rw [← List.take_append_drop i.val (List.finRange n), h2]
      simp
    set pref := fun c : Fin n => (b (w c) : ℕ)
    set u₀ := (parkRun pref ∅ (fun _ => n) ((List.finRange n).take i.val)).2
    have hσi : (σ i : ℕ) = firstFree u₀ (pref i) := by
      simpa [σ, oc_val, ocFun, pref] using parkRun_take_succ_eq_spot pref i
    have hnot_u0 : (σ ⟨i.val + 1, hi1⟩ : ℕ) ∉ u₀ := by
      let r1 := parkRun pref ∅ (fun _ => n) ((List.finRange n).take i.val ++ [i])
      have hu0_sub : u₀ ⊆ r1.2 := by
        dsimp only [r1, u₀]; rw [parkRun_append]; exact parkRun_subset pref _ _ [i]
      have hdrop_nodup : ((List.finRange n).drop (i.val + 1)).Nodup :=
        List.Pairwise.drop (List.nodup_finRange n)
      have hi1_mem : ⟨i.val + 1, hi1⟩ ∈ (List.finRange n).drop (i.val + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨0, by simp; omega, ?_⟩
        simp
      have hσi1 : (σ ⟨i.val + 1, hi1⟩ : ℕ) =
          (parkRun pref r1.2 r1.1 ((List.finRange n).drop (i.val + 1))).1 ⟨i.val + 1, hi1⟩ := by
        have := congrArg (fun x => x.1 ⟨i.val + 1, hi1⟩) (parkRun_append pref ∅ (fun _ => n)
          ((List.finRange n).take i.val ++ [i]) ((List.finRange n).drop (i.val + 1)))
        have hjoin : (List.finRange n).take i.val ++ [i] ++ (List.finRange n).drop (i.val + 1) = List.finRange n :=
          hsplit.symm
        rw [hjoin] at this
        exact this
      intro hmem
      have := parkRun_notMem_initial_used pref r1.2 r1.1 ((List.finRange n).drop (i.val + 1)) hdrop_nodup hi1_mem
      rw [← hσi1] at this
      exact this (hu0_sub hmem)
    by_contra hle_bd
    have hle_bd' : (b (w i) : ℕ) ≤ (σ ⟨i.val + 1, hi1⟩ : ℕ) :=
      Nat.le_of_not_lt (Fin.lt_def.not.mp hle_bd)
    have hle_ff : firstFree u₀ (pref i) ≤ (σ ⟨i.val + 1, hi1⟩ : ℕ) :=
      Nat.find_le ⟨hle_bd', hnot_u0⟩
    rw [← hσi] at hle_ff
    have hlt' : (σ ⟨i.val + 1, hi1⟩ : ℕ) < (σ i : ℕ) := Fin.lt_def.mp hlt
    omega
  rw [rooks, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨hsub, hsub, ?_⟩
  · intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hpq (by subst h; rfl)
    have hi_des := (Finset.mem_filter.mp (hA hi)).2
    have hj_des := (Finset.mem_filter.mp (hA hj)).2
    rw [dif_pos hi_des.1, dif_pos hj_des.1]
    refine ⟨?_, w.injective.ne hij⟩
    intro heq
    have hidx := σ.injective heq
    exact hij (Fin.ext (by have := congr_arg Fin.val hidx; dsimp only at this; omega))

def insertBefore {α : Type*} [DecidableEq α] (c d : α) : List α → List α
  | [] => []
  | x :: xs => if x = d then c :: x :: xs else x :: insertBefore c d xs

lemma insertBefore_eq_append {α : Type*} [DecidableEq α] (c d : α) :
    ∀ (p s : List α), d ∉ p → insertBefore c d (p ++ d :: s) = p ++ c :: d :: s
  | [], s, _ => by simp [insertBefore]
  | x :: xs, s, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.cons_append, insertBefore, if_neg (Ne.symm hnot.1)]
    rw [insertBefore_eq_append c d xs s hnot.2]

lemma insertBefore_mem {α : Type*} [DecidableEq α] (c d : α) :
    ∀ (u : List α), d ∈ u → ∀ x, x ∈ insertBefore c d u ↔ x = c ∨ x ∈ u
  | [], hd, _ => by simp at hd
  | y :: ys, hd, x => by
    by_cases hyd : y = d
    · subst hyd; simp [insertBefore]
    · simp only [List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact absurd rfl hyd
      · simp only [insertBefore, if_neg hyd, List.mem_cons]
        rw [insertBefore_mem c d ys hd']
        tauto

lemma insertBefore_nodup {α : Type*} [DecidableEq α] (c d : α) :
    ∀ (u : List α), u.Nodup → c ∉ u → (insertBefore c d u).Nodup
  | [], _, _ => by simp [insertBefore]
  | y :: ys, hu, hcu => by
    rw [List.nodup_cons] at hu
    simp only [List.mem_cons, not_or] at hcu
    by_cases hyd : y = d
    · simp [insertBefore, if_pos hyd, List.nodup_cons, hcu.1, hcu.2, hu.1, hu.2]
    · simp only [insertBefore, if_neg hyd, List.nodup_cons]
      refine ⟨?_, insertBefore_nodup c d ys hu.2 hcu.2⟩
      intro hmem
      by_cases hdy : d ∈ ys
      · rw [insertBefore_mem c d ys hdy] at hmem
        rcases hmem with rfl | hmem'
        · exact hcu.1 rfl
        · exact hu.1 hmem'
      · have heq : insertBefore c d ys = ys := by
          clear hu hcu hmem
          induction ys with
          | nil => rfl
          | cons z zs ih =>
            simp only [List.mem_cons, not_or] at hdy
            simp [insertBefore, if_neg (Ne.symm hdy.1), ih hdy.2]
        rw [heq] at hmem
        exact hu.1 hmem

lemma erase_append_cons {α : Type*} [DecidableEq α] (c : α) :
    ∀ (p s : List α), c ∉ p → (p ++ c :: s).erase c = p ++ s
  | [], s, _ => by simp
  | x :: xs, s, hnot => by
    simp only [List.mem_cons, not_or] at hnot
    simp only [List.cons_append, List.erase_cons, beq_iff_eq, if_neg (Ne.symm hnot.1)]
    rw [erase_append_cons c xs s hnot.2]

lemma insertBefore_preserves_adj {α : Type*} [DecidableEq α] (c d c' d' : α) (hdd' : d ≠ d') :
    ∀ (p' s' : List α), ∃ p'' s'', insertBefore c d (p' ++ c' :: d' :: s') = p'' ++ c' :: d' :: s''
  | [], s' => by
    by_cases hcd : c' = d
    · exact ⟨[c], s', by simp [insertBefore, if_pos hcd]⟩
    · exact ⟨[], insertBefore c d s', by simp [insertBefore, if_neg hcd, if_neg hdd'.symm]⟩
  | a :: ps, s' => by
    by_cases had : a = d
    · exact ⟨c :: a :: ps, s', by simp [insertBefore, if_pos had]⟩
    · obtain ⟨p'', s'', ih⟩ := insertBefore_preserves_adj c d c' d' hdd' ps s'
      exact ⟨a :: p'', s'', by simp [insertBefore, if_neg had, ih]⟩

lemma erase_preserves_adj {α : Type*} [DecidableEq α] (c c' d' : α)
    (hcc' : c ≠ c') (hcd' : c ≠ d') :
    ∀ (p' s' : List α), ∃ p'' s'', (p' ++ c' :: d' :: s').erase c = p'' ++ c' :: d' :: s''
  | [], s' => ⟨[], s'.erase c, by simp [hcc'.symm, hcd'.symm]⟩
  | a :: ps, s' => by
    by_cases hac : a = c
    · exact ⟨ps, s', by simp [hac]⟩
    · obtain ⟨p'', s'', ih⟩ := erase_preserves_adj c c' d' hcc' hcd' ps s'
      exact ⟨a :: p'', s'', by simp [hac, ih]⟩

noncomputable def parkSpotList {n : ℕ} (b : Fin n → Fin n) (u : List (Fin n)) : Fin n → ℕ :=
  (parkRun (fun x => (b x : ℕ)) ∅ (fun _ => n) u).1

noncomputable def stepInsert {n : ℕ} (b : Fin n → Fin n) (u : List (Fin n))
    (rc : Fin n × Fin n) : List (Fin n) :=
  let d := (u.find? fun x => decide (parkSpotList b u x = rc.1.val)).getD rc.2
  insertBefore rc.2 d u

def StageInv {n : ℕ} (b : Fin n → Fin n) (rs_done rs_todo : List (Fin n × Fin n))
    (u : List (Fin n)) : Prop :=
  u.Nodup ∧
  u.toFinset = Finset.univ \ (rs_todo.map Prod.snd).toFinset ∧
  ∀ rc ∈ rs_done, ∃ p s d, u = p ++ rc.2 :: d :: s ∧
    parkSpotList b u d = rc.1.val ∧ rc.1.val < parkSpotList b u rc.2

lemma parkSpotList_insert_adj {n : ℕ} (b : Fin n → Fin n) (r : Fin n) (c : Fin n)
    (hrc : r < b c) (pref suff : List (Fin n)) (hc_not_pre : c ∉ pref) (hc_not_suff : c ∉ suff) :
    let u := pref ++ suff
    let u' := pref ++ c :: suff
    r.val < parkSpotList b u' c ∧
    ∀ x, (parkSpotList b u x ≤ r.val → parkSpotList b u' x = parkSpotList b u x) ∧
         (r.val < parkSpotList b u x → r.val < parkSpotList b u' x) := by
  intro u u'
  set pb := fun x : Fin n => (b x : ℕ)
  set r_pre := parkRun pb ∅ (fun _ => n) pref
  let sc := firstFree r_pre.2 (pb c)
  have hsc_gt : r.val < sc := lt_of_lt_of_le (Fin.lt_def.mp hrc) (le_firstFree _ _)
  have hu'_eq : u' = (pref ++ [c]) ++ suff := by simp [u']
  have hrun_u : (parkRun pb ∅ (fun _ => n) u) = parkRun pb r_pre.2 r_pre.1 suff := by
    dsimp only [u, r_pre]; rw [parkRun_append]
  have hrun_u' : (parkRun pb ∅ (fun _ => n) u') =
      parkRun pb (insert sc r_pre.2) (Function.update r_pre.1 c sc) suff := by
    rw [hu'_eq, parkRun_append, parkRun_append]
    simp [r_pre, sc, parkRun_cons]
  have hc_spot' : parkSpotList b u' c = sc := by
    dsimp only [parkSpotList]
    rw [hrun_u', parkRun_spot_of_notMem _ _ _ suff hc_not_suff, Function.update_self]
  refine ⟨hc_spot' ▸ hsc_gt, ?_⟩
  have hinv := parkRun_insert_invariant pb r.val suff r_pre.2 (insert sc r_pre.2) r_pre.1
    (Function.update r_pre.1 c sc) (Finset.subset_insert _ _)
    (fun t _ => by simp only [Finset.mem_insert]; constructor; exact Or.inr; rintro (rfl | h); omega; exact h)
    (fun x => by
      by_cases hxc : x = c
      · subst hxc
        rw [Function.update_self]
        dsimp only [r_pre]
        rw [parkRun_spot_of_notMem _ _ _ pref hc_not_pre]
        exact ⟨fun h => absurd h (by omega), fun _ => hsc_gt⟩
      · rw [Function.update_of_ne hxc]
        exact ⟨fun _ => rfl, id⟩)
  intro x
  have hx := hinv.2.2 x
  dsimp only [pb] at hx
  rw [← hrun_u, ← hrun_u'] at hx
  exact hx

lemma stepInsert_inv {n : ℕ} (b : Fin n → Fin n)
    (hbc : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card)
    (rs_done : List (Fin n × Fin n)) (rc : Fin n × Fin n) (rs_todo : List (Fin n × Fin n))
    (hsort : (rs_done ++ rc :: rs_todo).Pairwise fun p q => p.1 < q.1)
    (hcols : ((rs_done ++ rc :: rs_todo).map Prod.snd).Nodup)
    (hbd : ∀ p ∈ rs_done ++ rc :: rs_todo, p.1 < b p.2)
    (u : List (Fin n)) (hinv : StageInv b rs_done (rc :: rs_todo) u) :
    StageInv b (rs_done ++ [rc]) rs_todo (stepInsert b u rc) ∧
      (stepInsert b u rc).erase rc.2 = u := by
  rcases hinv with ⟨hu_nd, hu_fin, hu_done⟩
  have hrc_lt_b : rc.1 < b rc.2 := hbd rc (by simp)
  have htodo_gt : ∀ p ∈ rc :: rs_todo, rc.1 < b p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hrc_lt_b
    · have hlt_r : rc.1 < p.1 := by
        have hp_pw := (List.pairwise_append.mp hsort).2.1
        exact (List.pairwise_cons.mp hp_pw).1 p hp'
      exact lt_trans hlt_r (hbd p (by simp [hp']))
  have hall_le : ∀ x : Fin n, b x ≤ rc.1 → x ∈ u := by
    intro x hbx
    have hx_mem : x ∈ Finset.univ \ ((rc :: rs_todo).map Prod.snd).toFinset := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      simp only [List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨p, hp, rfl⟩
      have := htodo_gt p hp
      omega
    exact List.mem_toFinset.mp (hu_fin ▸ hx_mem)
  have hr_used := parkRun_mem_used_of_all_le b hbc u hu_nd rc.1 hall_le
  have hused_eq : (parkRun (fun x => (b x : ℕ)) ∅ (fun _ => n) u).2 =
      u.toFinset.image (parkSpotList b u) := by
    simpa [parkSpotList] using parkRun_used_eq (fun x => (b x : ℕ)) ∅ (fun _ => n) u hu_nd
  rw [hused_eq, Finset.mem_image] at hr_used
  rcases hr_used with ⟨d₀, hd₀_fin, hd₀_spot⟩
  have hd₀_u : d₀ ∈ u := List.mem_toFinset.mp hd₀_fin
  have hex_find : ∃ d, u.find? (fun x => decide (parkSpotList b u x = rc.1.val)) = some d := by
    by_cases hf : (u.find? fun x => decide (parkSpotList b u x = rc.1.val)).isSome
    · exact Option.isSome_iff_exists.mp hf
    · exfalso
      have hnone : u.find? (fun x => decide (parkSpotList b u x = rc.1.val)) = none :=
        Option.not_isSome_iff_eq_none.mp hf
      have := List.find?_eq_none.mp hnone d₀ hd₀_u
      simp [hd₀_spot] at this
  rcases hex_find with ⟨d, hfind⟩
  have hstep : stepInsert b u rc = insertBefore rc.2 d u := by
    simp [stepInsert, hfind]
  obtain ⟨hd_spot, pref, suff, hu_eq, hpref_not⟩ := List.find?_eq_some_iff_append.mp hfind
  have hd_eq : parkSpotList b u d = rc.1.val := by simpa using hd_spot
  have hd_not_pref : d ∉ pref := by
    intro hp
    have := hpref_not d hp
    simp [hd_eq] at this
  have hrc_not_u : rc.2 ∉ u := by
    intro hmem
    have hmem' : rc.2 ∈ Finset.univ \ ((rc :: rs_todo).map Prod.snd).toFinset := hu_fin ▸ List.mem_toFinset.mpr hmem
    rw [Finset.mem_sdiff] at hmem'
    exact hmem'.2 (by simp)
  have hu'_eq : stepInsert b u rc = pref ++ rc.2 :: d :: suff := by
    rw [hstep, hu_eq, insertBefore_eq_append rc.2 d pref suff hd_not_pref]
  have hnd_u' : (stepInsert b u rc).Nodup := by
    rw [hstep]; exact insertBefore_nodup rc.2 d u hu_nd hrc_not_u
  have herase_eq : (stepInsert b u rc).erase rc.2 = u := by
    rw [hu'_eq, erase_append_cons rc.2 pref (d :: suff) (fun h => hrc_not_u (hu_eq ▸ by simp [h])), ← hu_eq]
  have hc_not_pre : rc.2 ∉ pref := fun h => hrc_not_u (hu_eq ▸ by simp [h])
  have hc_not_suff : rc.2 ∉ d :: suff := fun h => hrc_not_u (hu_eq ▸ by simp [h])
  have hadj_ins := parkSpotList_insert_adj b rc.1 rc.2 hrc_lt_b pref (d :: suff) hc_not_pre hc_not_suff
  rw [← hu_eq, ← hu'_eq] at hadj_ins
  refine ⟨⟨hnd_u', ?_, ?_⟩, herase_eq⟩
  · ext x
    rw [hu'_eq]
    have hmem_u' : x ∈ pref ++ rc.2 :: d :: suff ↔ x = rc.2 ∨ x ∈ u := by
      rw [hu_eq]; simp [or_left_comm]
    simp only [List.mem_toFinset, hmem_u', Finset.mem_sdiff, Finset.mem_univ, true_and,
      List.mem_map, not_exists, not_and]
    have hx_u : x ∈ u ↔ ∀ p ∈ rc :: rs_todo, p.2 ≠ x := by
      have := congrArg (x ∈ ·) hu_fin
      simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_map,
        not_exists, not_and] at this
      exact eq_iff_iff.mp this
    rw [hx_u]
    constructor
    · rintro (rfl | hx) p hp hpx
      · have hnot_todo : rc.2 ∉ rs_todo.map Prod.snd := by
          have hnd_cols := hcols
          rw [List.map_append, List.nodup_append] at hnd_cols
          exact (List.nodup_cons.mp hnd_cols.2.1).1
        exact hnot_todo (List.mem_map.mpr ⟨p, hp, hpx⟩)
      · exact hx p (List.mem_cons_of_mem rc hp) hpx
    · intro hnot
      by_cases hxrc : x = rc.2
      · exact Or.inl hxrc
      · refine Or.inr fun p hp hpx => ?_
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hxrc hpx.symm
        · exact hnot p hp' hpx
  · intro rc' hrc'
    rw [List.mem_append, List.mem_singleton] at hrc'
    rcases hrc' with hdone | rfl
    · obtain ⟨p', s', d', hu_d', hd'_spot, hrc'_spot⟩ := hu_done rc' hdone
      have hlt_r : rc'.1 < rc.1 := (List.pairwise_append.mp hsort).2.2 rc' hdone rc (by simp)
      have hdd' : d ≠ d' := by
        intro heq; subst heq; have := Fin.lt_def.mp hlt_r; omega
      obtain ⟨p'', s'', hu'_adj⟩ := insertBefore_preserves_adj rc.2 d rc'.2 d' hdd' p' s'
      rw [← hu_d', ← hstep] at hu'_adj
      refine ⟨p'', s'', d', hu'_adj, ?_, ?_⟩
      · exact (hadj_ins.2 d').1 (by omega) |>.trans hd'_spot
      · by_cases hgt : rc.1.val < parkSpotList b u rc'.2
        · have := (hadj_ins.2 rc'.2).2 hgt
          have := Fin.lt_def.mp hlt_r
          omega
        · have heq := (hadj_ins.2 rc'.2).1 (Nat.le_of_not_lt hgt)
          omega
    · refine ⟨pref, suff, d, hu'_eq, ?_, hadj_ins.1⟩
      exact (hadj_ins.2 d).1 (le_of_eq hd_eq) |>.trans hd_eq

lemma stepDelete_inv {n : ℕ} (b : Fin n → Fin n)
    (rs_done : List (Fin n × Fin n)) (rc : Fin n × Fin n) (rs_todo : List (Fin n × Fin n))
    (hsort : (rs_done ++ rc :: rs_todo).Pairwise fun p q => p.1 < q.1)
    (hcols : ((rs_done ++ rc :: rs_todo).map Prod.snd).Nodup)
    (hbd : ∀ p ∈ rs_done ++ rc :: rs_todo, p.1 < b p.2)
    (u' : List (Fin n)) (hinv : StageInv b (rs_done ++ [rc]) rs_todo u') :
    StageInv b rs_done (rc :: rs_todo) (u'.erase rc.2) ∧
      stepInsert b (u'.erase rc.2) rc = u' := by
  rcases hinv with ⟨hu'_nd, hu'_fin, hu'_done⟩
  obtain ⟨pref, suff, d, hu'_eq, hd_spot', _⟩ := hu'_done rc (by simp)
  have hrc_lt_b : rc.1 < b rc.2 := hbd rc (by simp)
  have hu_nd_split : (pref ++ rc.2 :: d :: suff).Nodup := hu'_eq ▸ hu'_nd
  have hc_not_pre : rc.2 ∉ pref := fun h =>
    (List.nodup_append.mp hu_nd_split).2.2 rc.2 h rc.2 List.mem_cons_self rfl
  have hc_not_suff : rc.2 ∉ d :: suff :=
    ((List.nodup_cons.mp (List.nodup_append.mp hu_nd_split).2.1)).1
  have hd_not_pre : d ∉ pref := fun h =>
    (List.nodup_append.mp hu_nd_split).2.2 d h d (List.mem_cons_of_mem _ List.mem_cons_self) rfl
  have hu_eq : u'.erase rc.2 = pref ++ d :: suff := by
    rw [hu'_eq, erase_append_cons rc.2 pref (d :: suff) hc_not_pre]
  set u := u'.erase rc.2
  have hu_nd : u.Nodup := hu'_nd.erase rc.2
  have hadj := parkSpotList_insert_adj b rc.1 rc.2 hrc_lt_b pref (d :: suff) hc_not_pre hc_not_suff
  rw [← hu_eq, ← hu'_eq] at hadj
  have hd_spot : parkSpotList b u d = rc.1.val := by
    by_cases hle : parkSpotList b u d ≤ rc.1.val
    · exact (hadj.2 d).1 hle |>.symm.trans hd_spot'
    · exfalso; have := (hadj.2 d).2 (Nat.lt_of_not_le hle); omega
  have hfind : u.find? (fun x => decide (parkSpotList b u x = rc.1.val)) = some d := by
    have hneq : ∀ x ∈ pref, parkSpotList b u x ≠ rc.1.val := by
      intro x hxp hxp_spot
      have hinj := parkRun_injOn (fun y => (b y : ℕ)) ∅ (fun _ => n) u hu_nd
      have hx_mem : x ∈ u.toFinset := List.mem_toFinset.mpr (hu_eq ▸ List.mem_append_left _ hxp)
      have hd_mem : d ∈ u.toFinset := List.mem_toFinset.mpr (hu_eq ▸ List.mem_append_right _ List.mem_cons_self)
      have hxd : x = d := hinj hx_mem hd_mem (hxp_spot.trans hd_spot.symm)
      exact hd_not_pre (hxd ▸ hxp)
    rw [hu_eq, List.find?_eq_some_iff_append]
    refine ⟨by simpa [← hu_eq] using hd_spot, pref, suff, rfl, fun x hxp => ?_⟩
    have hx := hneq x hxp
    rw [← hu_eq]
    simp [hx]
  have hstep_eq : stepInsert b u rc = u' := by
    rw [stepInsert, hfind]; dsimp only [Option.getD]; rw [hu_eq, insertBefore_eq_append rc.2 d pref suff hd_not_pre, ← hu'_eq]
  refine ⟨⟨hu_nd, ?_, ?_⟩, hstep_eq⟩
  · ext x
    have hmem_u : x ∈ u ↔ x ≠ rc.2 ∧ x ∈ u' := by
      rw [hu_eq, hu'_eq]
      simp only [List.mem_append, List.mem_cons]
      constructor
      · intro hx
        refine ⟨fun h => ?_, ?_⟩
        · subst h
          rcases hx with h | rfl | h
          · exact hc_not_pre h
          · exact hc_not_suff List.mem_cons_self
          · exact hc_not_suff (List.mem_cons_of_mem _ h)
        · rcases hx with h | rfl | h <;> tauto
      · rintro ⟨hne, hx⟩
        rcases hx with h | rfl | h <;> tauto
    simp only [List.mem_toFinset, hmem_u, Finset.mem_sdiff, Finset.mem_univ, true_and,
      List.mem_map, not_exists, not_and]
    have hx_u' : x ∈ u' ↔ ∀ p ∈ rs_todo, p.2 ≠ x := by
      have := congrArg (x ∈ ·) hu'_fin
      simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_univ, true_and, List.mem_map,
        not_exists, not_and] at this
      exact eq_iff_iff.mp this
    rw [hx_u']
    constructor
    · rintro ⟨hne, hx⟩ p hp hpx
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hne hpx.symm
      · exact hx p hp' hpx
    · intro hnot
      refine ⟨fun h => hnot rc (by simp) h.symm, fun p hp hpx => hnot p (List.mem_cons_of_mem _ hp) hpx⟩
  · intro rc' hrc'
    obtain ⟨p', s', d', hu'_adj, hd'_spot', hrc'_spot'⟩ := hu'_done rc' (by simp [hrc'])
    have hlt_r : rc'.1 < rc.1 := (List.pairwise_append.mp hsort).2.2 rc' hrc' rc (by simp)
    have hcc' : rc.2 ≠ rc'.2 := by
      intro heq
      have hnd_cols := hcols
      rw [List.map_append, List.nodup_append] at hnd_cols
      exact hnd_cols.2.2 rc'.2 (List.mem_map.mpr ⟨rc', hrc', rfl⟩) rc.2 (by simp) heq.symm
    have hcd' : rc.2 ≠ d' := by
      intro heq; subst heq; have := Fin.lt_def.mp hlt_r; omega
    obtain ⟨p'', s'', hu_adj⟩ := erase_preserves_adj rc.2 rc'.2 d' hcc' hcd' p' s'
    rw [← hu'_adj] at hu_adj
    refine ⟨p'', s'', d', hu_adj, ?_, ?_⟩
    · by_cases hle : parkSpotList b u d' ≤ rc.1.val
      · exact (hadj.2 d').1 hle |>.symm.trans hd'_spot'
      · exfalso; have := (hadj.2 d').2 (Nat.lt_of_not_le hle); omega
    · by_cases hle : parkSpotList b u rc'.2 ≤ rc.1.val
      · have := (hadj.2 rc'.2).1 hle
        omega
      · have := Fin.lt_def.mp hlt_r
        have := Nat.lt_of_not_le hle
        omega

noncomputable def insertFold {n : ℕ} (b : Fin n → Fin n) (u : List (Fin n))
    (rs : List (Fin n × Fin n)) : List (Fin n) :=
  rs.foldl (stepInsert b) u

def deleteFold {n : ℕ} (u : List (Fin n)) (rs : List (Fin n × Fin n)) : List (Fin n) :=
  rs.reverse.foldl (fun acc rc => acc.erase rc.2) u

lemma insertFold_inv {n : ℕ} (b : Fin n → Fin n)
    (hbc : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card) :
    ∀ (rs_todo rs_done : List (Fin n × Fin n)) (u : List (Fin n)),
      (rs_done ++ rs_todo).Pairwise (fun p q => p.1 < q.1) →
      ((rs_done ++ rs_todo).map Prod.snd).Nodup →
      (∀ p ∈ rs_done ++ rs_todo, p.1 < b p.2) →
      StageInv b rs_done rs_todo u →
      StageInv b (rs_done ++ rs_todo) [] (insertFold b u rs_todo) ∧
        deleteFold (insertFold b u rs_todo) rs_todo = u := by
  intro rs_todo
  induction rs_todo with
  | nil =>
    intro rs_done u _ _ _ hinv
    simpa [insertFold, deleteFold] using hinv
  | cons rc rest ih =>
    intro rs_done u hsort hcols hbd hinv
    have hstep := stepInsert_inv b hbc rs_done rc rest hsort hcols hbd u hinv
    have hassoc : (rs_done ++ [rc]) ++ rest = rs_done ++ rc :: rest := by simp
    have ih' := ih (rs_done ++ [rc]) (stepInsert b u rc) (hassoc ▸ hsort) (hassoc ▸ hcols)
      (fun p hp => hbd p (hassoc ▸ hp)) hstep.1
    rw [hassoc] at ih'
    constructor
    · simpa [insertFold, List.foldl_cons] using ih'.1
    · have hdel : deleteFold (insertFold b u (rc :: rest)) (rc :: rest) =
          (deleteFold (insertFold b (stepInsert b u rc) rest) rest).erase rc.2 := by
        simp [deleteFold, insertFold, List.foldl_cons]
      rw [hdel, ih'.2, hstep.2]

lemma deleteFold_inv {n : ℕ} (b : Fin n → Fin n) :
    ∀ (rs_mid rs_done rs_todo : List (Fin n × Fin n)) (u' : List (Fin n)),
      ((rs_done ++ rs_mid) ++ rs_todo).Pairwise (fun p q => p.1 < q.1) →
      (((rs_done ++ rs_mid) ++ rs_todo).map Prod.snd).Nodup →
      (∀ p ∈ (rs_done ++ rs_mid) ++ rs_todo, p.1 < b p.2) →
      StageInv b (rs_done ++ rs_mid) rs_todo u' →
      StageInv b rs_done (rs_mid ++ rs_todo) (deleteFold u' rs_mid) ∧
        insertFold b (deleteFold u' rs_mid) rs_mid = u' := by
  intro rs_mid
  induction rs_mid using List.reverseRecOn with
  | nil =>
    intro rs_done rs_todo u' _ _ _ hinv
    simpa [deleteFold, insertFold] using hinv
  | append_singleton rs_init rc ih =>
    intro rs_done rs_todo u' hsort hcols hbd hinv
    have hassoc1 : (rs_done ++ (rs_init ++ [rc])) ++ rs_todo = (rs_done ++ rs_init) ++ rc :: rs_todo := by simp
    have hassoc2 : rs_done ++ (rs_init ++ [rc]) = (rs_done ++ rs_init) ++ [rc] := by simp
    have hdel_step := stepDelete_inv b (rs_done ++ rs_init) rc rs_todo
      (hassoc1 ▸ hsort) (hassoc1 ▸ hcols) (fun p hp => hbd p (hassoc1 ▸ hp)) u' (hassoc2 ▸ hinv)
    have ih' := ih rs_done (rc :: rs_todo) (u'.erase rc.2) (hassoc1 ▸ hsort) (hassoc1 ▸ hcols)
      (fun p hp => hbd p (hassoc1 ▸ hp)) hdel_step.1
    have hdel_eq : deleteFold u' (rs_init ++ [rc]) = deleteFold (u'.erase rc.2) rs_init := by
      simp [deleteFold, List.reverse_append]
    rw [hdel_eq]
    constructor
    · simpa [List.append_assoc] using ih'.1
    · simp only [insertFold, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change stepInsert b (insertFold b (deleteFold (u'.erase rc.2) rs_init) rs_init) rc = u'
      rw [ih'.2, hdel_step.2]

noncomputable def permOfList {n : ℕ} (u : List (Fin n)) (hlen : u.length = n) (hnd : u.Nodup) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => u[i.val]'(by omega))
    (Finite.injective_iff_bijective.mp fun _ _ hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij))

lemma list_map_permOfList {n : ℕ} (u : List (Fin n)) (hlen : u.length = n) (hnd : u.Nodup) :
    (List.finRange n).map (permOfList u hlen hnd) = u := by
  apply List.ext_getElem (by simp [hlen])
  intro i hi1 hi2
  simp [permOfList, List.getElem_map]

lemma permOfList_congr {n : ℕ} {u₁ u₂ : List (Fin n)} (h1 : u₁.length = n) (hn1 : u₁.Nodup)
    (h2 : u₂.length = n) (hn2 : u₂.Nodup) (heq : u₁ = u₂) :
    permOfList u₁ h1 hn1 = permOfList u₂ h2 hn2 := by
  subst heq; rfl

lemma permOfList_map {n : ℕ} (w : Equiv.Perm (Fin n)) :
    permOfList ((List.finRange n).map w) (by simp) ((List.nodup_finRange n).map w.injective) = w := by
  ext i
  simp [permOfList]

lemma permCols_card_eq_rhs {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j)
    (R : Finset (Fin n × Fin n)) (hR : R ∈ rooks b) :
    (Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
      wa.2 ⊆ desSet (oc (b ∘ wa.1) (isParkingFunction_comp_perm hb hle wa.1)) ∧
        phiRook b hb hle wa.1 wa.2 = R).card =
      Fintype.card (PermCols R) := by
  have hRook : IsRook b R := (Finset.mem_filter.mp hR).2
  let rows := R.image Prod.fst
  let cols := R.image Prod.snd
  have hr_unique : ∀ r ∈ rows, ∃! c, (r, c) ∈ R := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨r', c'⟩, hmem, rfl⟩
    refine ⟨c', hmem, fun c hc => ?_⟩
    by_contra hne
    exact (hRook.2 _ hc _ hmem (by simp [hne])).1 rfl
  have hc_unique : ∀ c ∈ cols, ∃! r, (r, c) ∈ R := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨⟨r', c'⟩, hmem, rfl⟩
    refine ⟨r', hmem, fun r hr => ?_⟩
    by_contra hne
    exact (hRook.2 _ hr _ hmem (by simp [hne])).2 rfl
  let rowCol : Fin n → Fin n := fun r =>
    if hr : r ∈ rows then Classical.choose (hr_unique r hr).exists else ⟨0, r.pos⟩
  have hrowCol_mem : ∀ r ∈ rows, (r, rowCol r) ∈ R := by
    intro r hr
    simpa [rowCol, dif_pos hr] using Classical.choose_spec (hr_unique r hr).exists
  let rs : List (Fin n × Fin n) := (rows.sort (· ≤ ·)).map fun r => (r, rowCol r)
  have hrs_mem : ∀ p ∈ rs, p ∈ R := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩
    exact hrowCol_mem r ((rows.mem_sort (· ≤ ·)).mp hr)
  have hrs_toFinset : rs.toFinset = R := by
    ext ⟨r, c⟩
    simp only [rs, List.mem_toFinset, List.mem_map, rows.mem_sort (· ≤ ·)]
    constructor
    · rintro ⟨r', hr', heq⟩
      have heq1 := congr_arg Prod.fst heq
      have heq2 := congr_arg Prod.snd heq
      subst heq1 heq2
      exact hrowCol_mem r' hr'
    · intro hrc
      have hr : r ∈ rows := Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
      refine ⟨r, hr, Prod.ext rfl ((hr_unique r hr).unique (hrowCol_mem r hr) hrc)⟩
  have hrs_sort : rs.Pairwise fun p q => p.1 < q.1 := by
    dsimp only [rs]
    rw [List.pairwise_map]
    exact rows.sortedLT_sort.pairwise
  have hrs_cols_nd : (rs.map Prod.snd).Nodup := by
    dsimp only [rs]
    rw [List.map_map]
    refine List.Nodup.map_on ?_ (rows.sortedLT_sort.pairwise.imp ne_of_lt)
    intro r₁ hr₁ r₂ hr₂ heq
    have h1 := hrowCol_mem r₁ ((rows.mem_sort (· ≤ ·)).mp hr₁)
    have h2 := hrowCol_mem r₂ ((rows.mem_sort (· ≤ ·)).mp hr₂)
    change rowCol r₁ = rowCol r₂ at heq
    rw [heq] at h1
    by_contra hne
    exact (hRook.2 _ h1 _ h2 (by simp [hne])).2 rfl
  have hrs_cols_set : (rs.map Prod.snd).toFinset = cols := by
    ext c
    simp only [List.mem_toFinset, List.mem_map, Prod.exists, exists_eq_right]
    constructor
    · rintro ⟨r, hr⟩
      exact Finset.mem_image.mpr ⟨(r, c), hrs_mem _ hr, rfl⟩
    · intro hc
      rcases Finset.mem_image.mp hc with ⟨⟨r, c'⟩, hrc, rfl⟩
      exact ⟨r, List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc)⟩
  have hrs_bd : ∀ p ∈ rs, p.1 < b p.2 := by
    intro p hp
    have hbd := hRook.1 (hrs_mem p hp)
    rw [board, Finset.mem_filter] at hbd
    exact hbd.2
  have hbc : ∀ r : Fin n, r.val + 1 ≤ (Finset.univ.filter fun c : Fin n => b c ≤ r).card :=
    isParkingFunction_count (isParkingFunction_comp_perm hb hle 1)
  let Gset := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ desSet (oc (b ∘ wa.1) (isParkingFunction_comp_perm hb hle wa.1)) ∧
      phiRook b hb hle wa.1 wa.2 = R
  rw [← Fintype.card_coe Gset]
  refine Fintype.card_congr ?_
  have hStage_of_Gset : ∀ wa ∈ Gset, StageInv b rs [] ((List.finRange n).map wa.1) := by
    rintro ⟨w, A⟩ hwa
    have hwA := (Finset.mem_filter.mp hwa).2
    dsimp only at hwA
    refine ⟨(List.nodup_finRange n).map w.injective, ?_, ?_⟩
    · ext x
      simp [w.surjective x]
    · intro rc hrc
      have hrcR : rc ∈ phiRook b hb hle w A := hwA.2.symm ▸ hrs_mem rc hrc
      rcases Finset.mem_image.mp hrcR with ⟨i, hiA, hi_eq⟩
      have hi_des := (Finset.mem_filter.mp (hwA.1 hiA)).2
      rcases hi_des with ⟨hi1, hlt⟩
      have hrc1 : rc.1 = oc (b ∘ w) (isParkingFunction_comp_perm hb hle w) ⟨i.val + 1, hi1⟩ :=
        (congr_arg Prod.fst hi_eq).symm.trans (by rw [dif_pos hi1])
      have hrc2 : rc.2 = w i := (congr_arg Prod.snd hi_eq).symm
      have hdrop : (List.finRange n).drop i.val = i :: ⟨i.val + 1, hi1⟩ :: (List.finRange n).drop (i.val + 2) := by
        have h1 : (List.finRange n).drop i.val = i :: (List.finRange n).drop (i.val + 1) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [i.isLt])]; simp
        have h2 : (List.finRange n).drop (i.val + 1) = ⟨i.val + 1, hi1⟩ :: (List.finRange n).drop (i.val + 2) := by
          rw [← List.cons_getElem_drop_succ (h := by simp [hi1])]; simp
        rw [h1, h2]
      have hsplit : (List.finRange n).map w =
          ((List.finRange n).take i.val).map w ++ w i :: w ⟨i.val + 1, hi1⟩ ::
            ((List.finRange n).drop (i.val + 2)).map w := by
        conv_lhs => rw [← List.take_append_drop i.val (List.finRange n), hdrop]
        simp [List.map_append]
      refine ⟨((List.finRange n).take i.val).map w, ((List.finRange n).drop (i.val + 2)).map w,
        w ⟨i.val + 1, hi1⟩, hrc2 ▸ hsplit, ?_, ?_⟩
      · have hoc := oc_comp_perm b hb hle w ⟨i.val + 1, hi1⟩
        change (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w) ⟨i.val + 1, hi1⟩ : ℕ) =
          parkSpotList b ((List.finRange n).map w) (w ⟨i.val + 1, hi1⟩) at hoc
        rw [hrc1, Fin.ext_iff] at *
        exact hoc.symm
      · have hoc0 := oc_comp_perm b hb hle w i
        change (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w) i : ℕ) =
          parkSpotList b ((List.finRange n).map w) (w i) at hoc0
        dsimp only
        rw [hrc2, ← hoc0, hrc1]
        exact Fin.lt_def.mp hlt
  have hStage_len : ∀ u : List (Fin n), StageInv b rs [] u → u.length = n := by
    intro u ⟨hu_nd, hu_fin, _⟩
    have hu_full : u.toFinset = Finset.univ := by simpa using hu_fin
    rw [← List.toFinset_card_of_nodup hu_nd, hu_full, Finset.card_univ, Fintype.card_fin]
  have hStage_to_Gset : ∀ (u : List (Fin n)) (hu : StageInv b rs [] u),
      let w := permOfList u (hStage_len u hu) hu.1
      let A := cols.image (w.symm : Fin n → Fin n)
      A ⊆ desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)) ∧
        phiRook b hb hle w A = R := by
    intro u hu
    rcases hu with ⟨hu_nd, hu_fin, hu_done⟩
    have hlen : u.length = n := hStage_len u ⟨hu_nd, hu_fin, hu_done⟩
    set w := permOfList u hlen hu_nd
    set A := cols.image (w.symm : Fin n → Fin n)
    have hu_map : (List.finRange n).map w = u := list_map_permOfList u hlen hu_nd
    have hstep_rc : ∀ {r' c' : Fin n} (p s : List (Fin n)) (d : Fin n),
        u = p ++ c' :: d :: s → parkSpotList b u d = (r' : ℕ) →
        ∃ (hi1 : (w.symm c' : ℕ) + 1 < n),
          (w.symm c' : ℕ) = p.length ∧
          w ⟨(w.symm c' : ℕ) + 1, hi1⟩ = d ∧
          (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w) ⟨(w.symm c' : ℕ) + 1, hi1⟩ : ℕ) =
            (r' : ℕ) := by
      intro r' c' p s d hu_eq hd_spot
      have hp_lt_u : p.length < u.length := by rw [hu_eq]; simp
      have hp1_lt_u : p.length + 1 < u.length := by rw [hu_eq]; simp
      have hp_lt_n : p.length < n := lt_of_lt_of_eq hp_lt_u hlen
      have hp1_lt_n : p.length + 1 < n := lt_of_lt_of_eq hp1_lt_u hlen
      have hget0 : u[p.length]'hp_lt_u = c' := by simp [hu_eq]
      have hget_w0 : w ⟨p.length, hp_lt_n⟩ = c' := by
        simpa [w, permOfList] using hget0
      have hinv : w.symm c' = ⟨p.length, hp_lt_n⟩ := by
        rw [← hget_w0]; exact Equiv.symm_apply_apply w _
      have hi_len : (w.symm c' : ℕ) = p.length := congr_arg Fin.val hinv
      have hi1 : (w.symm c' : ℕ) + 1 < n := by omega
      have hidx : (⟨(w.symm c' : ℕ) + 1, hi1⟩ : Fin n) = ⟨p.length + 1, hp1_lt_n⟩ :=
        Fin.ext (by simp [hi_len])
      have hget1 : u[p.length + 1]'hp1_lt_u = d := by simp [hu_eq]
      have hd_val : w ⟨(w.symm c' : ℕ) + 1, hi1⟩ = d := by
        rw [hidx]
        simpa [w, permOfList] using hget1
      have hoc1 := oc_comp_perm b hb hle w ⟨(w.symm c' : ℕ) + 1, hi1⟩
      change (oc (b ∘ w) _ ⟨(w.symm c' : ℕ) + 1, hi1⟩ : ℕ) =
        parkSpotList b ((List.finRange n).map w) _ at hoc1
      rw [hu_map, hd_val, hd_spot] at hoc1
      exact ⟨hi1, hi_len, hd_val, hoc1⟩
    have hdes : A ⊆ desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨c, hc, rfl⟩
      have hc' : c ∈ cols := hc
      rcases Finset.mem_image.mp hc' with ⟨⟨r, c'⟩, hrc, rfl⟩
      have hrc_rs : (r, c') ∈ rs := List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc)
      obtain ⟨p, s, d, hu_eq, hd_spot, hc_spot⟩ := hu_done (r, c') hrc_rs
      obtain ⟨hi1, _, _, hoc1⟩ := hstep_rc p s d hu_eq hd_spot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, ?_⟩
      have hoc0 := oc_comp_perm b hb hle w (w.symm c')
      change (oc (b ∘ w) _ (w.symm c') : ℕ) = parkSpotList b ((List.finRange n).map w) _ at hoc0
      rw [hu_map, w.apply_symm_apply] at hoc0
      rw [Fin.lt_def, hoc1, hoc0]
      exact hc_spot
    refine ⟨hdes, ?_⟩
    ext ⟨r, c⟩
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, hiA, hi_eq⟩
      have hi_des := (Finset.mem_filter.mp (hdes hiA)).2
      rcases Finset.mem_image.mp hiA with ⟨c₀, hc₀, rfl⟩
      have heq2 : c = c₀ := by
        have h2 := congr_arg Prod.snd hi_eq
        change w (w.symm c₀) = c at h2
        rw [w.apply_symm_apply] at h2
        exact h2.symm
      subst heq2
      rcases Finset.mem_image.mp hc₀ with ⟨⟨r₀, c₀'⟩, hrc₀, rfl⟩
      have hrc₀_rs : (r₀, c₀') ∈ rs := List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc₀)
      obtain ⟨p, s, d, hu_eq, hd_spot, _⟩ := hu_done (r₀, c₀') hrc₀_rs
      obtain ⟨_, _, _, hoc1⟩ := hstep_rc p s d hu_eq hd_spot
      have hr_eq : r = r₀ := by
        have h1 := congr_arg Prod.fst hi_eq
        dsimp only at h1
        rw [dif_pos hi_des.1] at h1
        exact Fin.ext ((congr_arg Fin.val h1).symm.trans hoc1)
      subst hr_eq
      exact hrc₀
    · intro hrc
      have hc_cols : c ∈ cols := Finset.mem_image.mpr ⟨(r, c), hrc, rfl⟩
      have hiA : w.symm c ∈ A := Finset.mem_image.mpr ⟨c, hc_cols, rfl⟩
      have hi_des := (Finset.mem_filter.mp (hdes hiA)).2
      refine Finset.mem_image.mpr ⟨w.symm c, hiA, Prod.ext ?_ ?_⟩
      · have hrc_rs : (r, c) ∈ rs := List.mem_toFinset.mp (hrs_toFinset.symm ▸ hrc)
        obtain ⟨p, s, d, hu_eq, hd_spot, _⟩ := hu_done (r, c) hrc_rs
        obtain ⟨_, _, _, hoc1⟩ := hstep_rc p s d hu_eq hd_spot
        rw [dif_pos hi_des.1]
        exact Fin.ext hoc1
      · exact w.apply_symm_apply c
  refine
    { toFun := fun ⟨⟨w, A⟩, hwa⟩ => ?_
      invFun := fun f => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hst := hStage_of_Gset (w, A) hwa
    have hdel := deleteFold_inv b rs [] [] ((List.finRange n).map w)
      (by simpa using hrs_sort) (by simpa using hrs_cols_nd) (by simpa using hrs_bd) (by simpa using hst)
    set u₀ := deleteFold ((List.finRange n).map w) rs
    have hu₀_nd : u₀.Nodup := hdel.1.1
    have hu₀_fin : u₀.toFinset = remCols R := by
      rw [hdel.1.2.1, List.append_nil, hrs_cols_set, remCols]
    have hu₀_len : u₀.length = (remCols R).card := by
      rw [← List.toFinset_card_of_nodup hu₀_nd, hu₀_fin]
    refine ⟨fun k => u₀[k.val]'(by omega),
      fun i j hij => Fin.ext ((List.Nodup.getElem_inj_iff hu₀_nd).mp hij), ?_⟩
    ext c
    have hc_mem : c ∈ remCols R ↔ c ∈ u₀ := by rw [← hu₀_fin, List.mem_toFinset]
    rw [hc_mem]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.val, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega⟩, rfl⟩
  · -- invFun from `f : PermCols R`
    let u₀ := List.ofFn f.1
    have hu₀_nd : u₀.Nodup := List.nodup_ofFn.mpr f.2.1
    have hu₀_fin : u₀.toFinset = Finset.univ \ (rs.map Prod.snd).toFinset := by
      rw [hrs_cols_set]
      change u₀.toFinset = remCols R
      rw [← f.2.2]
      ext c
      simp [u₀]
    have hst0 : StageInv b [] rs u₀ := ⟨hu₀_nd, hu₀_fin, fun _ h => by simp at h⟩
    have hins := insertFold_inv b hbc rs [] u₀ (by simpa using hrs_sort)
      (by simpa using hrs_cols_nd) (by simpa using hrs_bd) hst0
    have hst' : StageInv b rs [] (insertFold b u₀ rs) := by simpa using hins.1
    have hprop := hStage_to_Gset (insertFold b u₀ rs) hst'
    let w := permOfList (insertFold b u₀ rs) (hStage_len _ hst') hst'.1
    exact ⟨(w, cols.image (w.symm : Fin n → Fin n)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprop.1, hprop.2⟩⟩
  · -- left_inv
    rintro ⟨⟨w, A⟩, hwa⟩
    have hwA := (Finset.mem_filter.mp hwa).2
    have hst := hStage_of_Gset (w, A) hwa
    have hdel := deleteFold_inv b rs [] [] ((List.finRange n).map w)
      (by simpa using hrs_sort) (by simpa using hrs_cols_nd) (by simpa using hrs_bd) (by simpa using hst)
    set u₀ := deleteFold ((List.finRange n).map w) rs
    have hu₀_len : u₀.length = (remCols R).card := by
      rw [← List.toFinset_card_of_nodup hdel.1.1, hdel.1.2.1, List.append_nil, hrs_cols_set, remCols]
    have hofFn : List.ofFn (fun k : Fin (remCols R).card => u₀[k.val]'(by omega)) = u₀ := by
      apply List.ext_getElem (by simp [hu₀_len])
      intro i hi1 hi2
      simp
    have hw_eq : ∀ hlen hnd, permOfList (insertFold b (List.ofFn fun k : Fin (remCols R).card => u₀[k.val]'(by omega)) rs) hlen hnd = w := by
      intro hlen hnd
      exact (permOfList_congr hlen hnd (by simp) ((List.nodup_finRange n).map w.injective)
        (by rw [hofFn, hdel.2])).trans (permOfList_map w)
    apply Subtype.ext
    have hA_eq : cols.image (w.symm : Fin n → Fin n) = A := by
      have hcols' : cols = A.image w := by
        dsimp only [cols]
        rw [← hwA.2, phiRook, Finset.image_image]
        rfl
      rw [hcols', Finset.image_image]
      ext i; simp
    dsimp only
    rw [hw_eq _ _]
    exact Prod.ext rfl hA_eq
  · -- right_inv
    intro f
    let u₀ := List.ofFn f.1
    have hu₀_nd : u₀.Nodup := List.nodup_ofFn.mpr f.2.1
    have hu₀_fin : u₀.toFinset = Finset.univ \ (rs.map Prod.snd).toFinset := by
      rw [hrs_cols_set]; change u₀.toFinset = remCols R; rw [← f.2.2]; ext c; simp [u₀]
    have hst0 : StageInv b [] rs u₀ := ⟨hu₀_nd, hu₀_fin, fun _ h => by simp at h⟩
    have hins := insertFold_inv b hbc rs [] u₀ (by simpa using hrs_sort)
      (by simpa using hrs_cols_nd) (by simpa using hrs_bd) hst0
    have hst' : StageInv b rs [] (insertFold b u₀ rs) := by simpa using hins.1
    have hdel_eq : deleteFold ((List.finRange n).map
        (permOfList (insertFold b u₀ rs) (hStage_len _ hst') hst'.1)) rs = u₀ := by
      rw [list_map_permOfList, hins.2]
    apply Subtype.ext
    funext k
    have hget_congr : ∀ {l₁ l₂ : List (Fin n)} (heq : l₁ = l₂)
        {h1 : k.val < l₁.length} (h2 : k.val < l₂.length),
        l₁[k.val]'h1 = l₂[k.val]'h2 := fun heq _ _ => by subst heq; rfl
    exact (hget_congr hdel_eq (by simp [u₀])).trans (by simp [u₀])

lemma rhs_fixed_content {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j) :
    ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^
        permDes (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)) =
      ∑ R ∈ rooks b, (Polynomial.X - 1) ^ R.card * Polynomial.C (Fintype.card (PermCols R) : ℤ) := by
  have h1 : ∀ w : Equiv.Perm (Fin n),
      (Polynomial.X : Polynomial ℤ) ^ permDes (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)) =
        ∑ A ∈ (desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w))).powerset, (Polynomial.X - 1) ^ A.card :=
    fun w => pow_X_eq_sum_powerset (desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)))
  simp_rw [h1]
  let S := Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
    wa.2 ⊆ desSet (oc (b ∘ wa.1) (isParkingFunction_comp_perm hb hle wa.1))
  have hS : (∑ w : Equiv.Perm (Fin n), ∑ A ∈ (desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w))).powerset,
        (Polynomial.X - 1 : Polynomial ℤ) ^ A.card) =
      ∑ wa ∈ S, (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card := by
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun w => (desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w))).powerset)
      (fun _ A => (Polynomial.X - 1 : Polynomial ℤ) ^ A.card)
    rw [hsig]
    refine Finset.sum_bij (fun p _ => (p.1, p.2))
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨_, hp2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_powerset.mp hp2⟩)
      (fun p₁ _ p₂ _ h => by cases p₁; cases p₂; cases h; rfl)
      (fun wa hwa => ⟨⟨wa.1, wa.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_powerset.mpr (Finset.mem_filter.mp hwa).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hS]
  have hmap : ∀ wa ∈ S, phiRook b hb hle wa.1 wa.2 ∈ rooks b := by
    intro ⟨w, A⟩ hwa
    exact (phiRook_mem_rooks b hb hle w (Finset.mem_filter.mp hwa).2).1
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hcard_eq : ∀ wa ∈ S.filter (fun wa => phiRook b hb hle wa.1 wa.2 = R),
      (Polynomial.X - 1 : Polynomial ℤ) ^ wa.2.card = (Polynomial.X - 1 : Polynomial ℤ) ^ R.card := by
    intro ⟨w, A⟩ hwa
    have hwA := Finset.mem_filter.mp hwa
    have hA_mem : A ⊆ desSet (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)) :=
      (Finset.mem_filter.mp hwA.1).2
    rw [← hwA.2, (phiRook_mem_rooks b hb hle w hA_mem).2]
  rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, nsmul_eq_mul, mul_comm, ← Polynomial.C_eq_natCast]
  congr 1
  have hfilter : S.filter (fun wa => phiRook b hb hle wa.1 wa.2 = R) =
      Finset.univ.filter fun wa : Equiv.Perm (Fin n) × Finset (Fin n) =>
        wa.2 ⊆ desSet (oc (b ∘ wa.1) (isParkingFunction_comp_perm hb hle wa.1)) ∧
          phiRook b hb hle wa.1 wa.2 = R := by
    ext wa; simp [S]
  rw [hfilter, permCols_card_eq_rhs b hb hle R hR]

theorem thm_fixed_content {n : ℕ} (b : Fin n → Fin n) (hb : Monotone b) (hle : ∀ j, b j ≤ j) :
    ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^ pfExced (b ∘ w) =
      ∑ w : Equiv.Perm (Fin n), (Polynomial.X : Polynomial ℤ) ^
        permDes (oc (b ∘ w) (isParkingFunction_comp_perm hb hle w)) :=
  (lhs_fixed_content b).trans (rhs_fixed_content b hb hle).symm

noncomputable def pfContent {n : ℕ} (π : Fin n → Fin n) : Fin n → Fin n :=
  π ∘ Tuple.sort π

lemma pfContent_monotone {n : ℕ} (π : Fin n → Fin n) : Monotone (pfContent π) :=
  Tuple.monotone_sort π

lemma pfContent_comp_perm {n : ℕ} {b : Fin n → Fin n} (hb : Monotone b)
    (w : Equiv.Perm (Fin n)) : pfContent (b ∘ w) = b := by
  dsimp only [pfContent]
  rw [Tuple.comp_perm_comp_sort_eq_comp_sort]
  rw [Tuple.sort_eq_refl_iff_monotone.mpr hb]
  rfl

lemma pfCosum_comp_perm {n : ℕ} (b : Fin n → Fin n) (w : Equiv.Perm (Fin n)) :
    pfCosum (b ∘ w) = pfCosum b := by
  dsimp only [pfCosum]
  congr 1
  exact Equiv.sum_comp w (fun i => ((b i : ℕ) + 1))

lemma pfContent_eq_iff {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π) :
    ∀ j : Fin n, pfContent π j ≤ j := by
  rcases hπ with ⟨σ, hmono, hle⟩
  have hcomp := Tuple.comp_sort_eq_comp_iff_monotone.mpr hmono
  intro j
  have hj := hle j
  change (π ∘ σ) j ≤ j at hj
  rwa [hcomp] at hj

theorem cor_hopkins (n : ℕ) (q : ℤ) :
    tildeTreeInvEnum n q =
      ∑ π : Fin n → Fin n,
        if h : IsParkingFunction π then
          Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (oc π h)
        else 0 := by
  let PF := (Finset.univ : Finset (Fin n → Fin n)).filter IsParkingFunction
  let Contents := (Finset.univ : Finset (Fin n → Fin n)).filter fun b => Monotone b ∧ ∀ j, b j ≤ j
  have hmaps : ∀ π ∈ PF, pfContent π ∈ Contents := by
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pfContent_monotone π, pfContent_eq_iff hπ'⟩
  have hR_eq : (∑ π : Fin n → Fin n, if h : IsParkingFunction π then
        Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (oc π h) else 0) =
      ∑ π ∈ PF, if h : IsParkingFunction π then
        Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (oc π h) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases h : IsParkingFunction π
    · simp [h]
    · simp [h]
  rw [tildeTreeInvEnum, hR_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := PF) (t := Contents) hmaps
    (fun π => Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ pfExced π)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := PF) (t := Contents) hmaps
    (fun π => if h : IsParkingFunction π then
      Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (oc π h) else 0)]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb_prop := (Finset.mem_filter.mp hb).2
  let Stab : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun τ : Equiv.Perm (Fin n) => b ∘ ⇑τ = b
  have hstab_pos : 0 < Stab.card :=
    Finset.card_pos.mpr ⟨(1 : Equiv.Perm (Fin n)), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by ext i; rfl⟩⟩
  have hfib_sum : ∀ f : (Fin n → Fin n) → Polynomial ℤ,
      (Stab.card : ℤ) • (∑ π ∈ PF.filter (fun π => pfContent π = b), f π) =
        ∑ w : Equiv.Perm (Fin n), f (b ∘ w) := by
    intro f
    have hmaps_w : ∀ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        b ∘ w ∈ PF.filter (fun π => pfContent π = b) := by
      intro w _
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isParkingFunction_comp_perm hb_prop.1 hb_prop.2 w⟩, pfContent_comp_perm hb_prop.1 w⟩
    have hconst : ∀ π ∈ PF.filter (fun π => pfContent π = b),
        (Finset.univ.filter fun w : Equiv.Perm (Fin n) => b ∘ ⇑w = π).card = Stab.card := by
      intro π hπ
      have hπ_eq : pfContent π = b := (Finset.mem_filter.mp hπ).2
      let w₀ := (Tuple.sort π)⁻¹
      have hw₀ : b ∘ ⇑w₀ = π := by
        rw [← hπ_eq]
        ext i; simp [pfContent, w₀]
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨w, hw⟩ => ⟨w * w₀⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hbw : b ∘ ⇑w = π := (Finset.mem_filter.mp hw).2
            funext i
            have h2 := congrFun hbw (w₀⁻¹ i)
            have h3 := congrFun hw₀ (w₀⁻¹ i)
            change b ((w * w₀⁻¹) i) = b i
            rw [Equiv.Perm.mul_apply]
            change b (w (w₀⁻¹ i)) = π (w₀⁻¹ i) at h2
            change b (w₀ (w₀⁻¹ i)) = π (w₀⁻¹ i) at h3
            rw [h2, ← h3]; simp⟩⟩
          invFun := fun ⟨τ, hτ⟩ => ⟨τ * w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hbτ : b ∘ ⇑τ = b := (Finset.mem_filter.mp hτ).2
            funext i
            change b ((τ * w₀) i) = π i
            rw [Equiv.Perm.mul_apply, ← hw₀]
            exact congrFun hbτ (w₀ i)⟩⟩
          left_inv := fun ⟨w, _⟩ => Subtype.ext (by simp)
          right_inv := fun ⟨τ, _⟩ => Subtype.ext (by simp) }
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_w (fun w => f (b ∘ w))]
    have hfib_eq : ∀ π ∈ PF.filter (fun π => pfContent π = b),
        (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) => b ∘ ⇑w = π), f (b ∘ w)) =
          Stab.card • f π := by
      intro π hπ
      rw [Finset.sum_congr rfl fun w hw => congrArg f (Finset.mem_filter.mp hw).2]
      rw [Finset.sum_const, hconst π hπ]
    rw [Finset.sum_congr rfl hfib_eq, ← Finset.smul_sum]
    simp [zsmul_eq_mul, nsmul_eq_mul]
  have hsum1 := hfib_sum (fun π => Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ pfExced π)
  have hsum2 := hfib_sum (fun π => if h : IsParkingFunction π then
    Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (oc π h) else 0)
  have heq_w : (∑ w : Equiv.Perm (Fin n), Polynomial.C (q ^ pfCosum (b ∘ w)) * Polynomial.X ^ pfExced (b ∘ w)) =
      ∑ w : Equiv.Perm (Fin n),
        if h : IsParkingFunction (b ∘ w) then
          Polynomial.C (q ^ pfCosum (b ∘ w)) * Polynomial.X ^ permDes (oc (b ∘ w) h)
        else 0 := by
    simp_rw [pfCosum_comp_perm]
    have hrhs : (∑ w : Equiv.Perm (Fin n), if h : IsParkingFunction (b ∘ w) then
          Polynomial.C (q ^ pfCosum b) * Polynomial.X ^ permDes (oc (b ∘ w) h) else 0) =
        Polynomial.C (q ^ pfCosum b) * ∑ w : Equiv.Perm (Fin n),
          Polynomial.X ^ permDes (oc (b ∘ w) (isParkingFunction_comp_perm hb_prop.1 hb_prop.2 w)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [dif_pos (isParkingFunction_comp_perm hb_prop.1 hb_prop.2 w)]
    rw [hrhs, ← Finset.mul_sum, thm_fixed_content b hb_prop.1 hb_prop.2]
  have hcast : ((Stab.card : ℤ) : Polynomial ℤ) ≠ 0 := by
    rw [← Polynomial.C_eq_intCast]
    exact Polynomial.C_ne_zero.mpr (Int.natCast_ne_zero.mpr hstab_pos.ne')
  have hmul : ((Stab.card : ℤ) : Polynomial ℤ) *
        (∑ π ∈ PF.filter (fun π => pfContent π = b), Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ pfExced π) =
      ((Stab.card : ℤ) : Polynomial ℤ) *
        (∑ π ∈ PF.filter (fun π => pfContent π = b), if h : IsParkingFunction π then
          Polynomial.C (q ^ pfCosum π) * Polynomial.X ^ permDes (oc π h) else 0) := by
    simpa [zsmul_eq_mul] using hsum1.trans (heq_w.trans hsum2.symm)
  exact mul_left_cancel₀ hcast hmul

end CorHopkins

section TelescopingJacobi

def IsJacobiList : List ℕ → Prop
  | [] => True
  | x :: xs =>
    ∃ (p : Fin (x :: xs).length),
      (∀ a ∈ (x :: xs).take p.val, (x :: xs)[p.val] < a) ∧
      (∀ a ∈ (x :: xs).drop (p.val + 1), (x :: xs)[p.val] < a) ∧
      Even p.val ∧
      IsJacobiList ((x :: xs).take p.val) ∧
      IsJacobiList ((x :: xs).drop (p.val + 1))
termination_by l => l.length
decreasing_by
  all_goals (have hp := p.isLt; simp at hp ⊢; try omega)

def IsJn {n : ℕ} (γ : Equiv.Perm (Fin n)) : Prop :=
  IsJacobiList ((List.finRange n).map fun i => (γ i : ℕ))

lemma parkRun_take_used {n : ℕ} (pref : Fin n → ℕ) (k : ℕ) (hk : k ≤ n) :
    (parkRun pref ∅ (fun _ => n) ((List.finRange n).take k)).2 =
      (Finset.univ.filter fun j : Fin n => j.val < k).image
        (parkRun pref ∅ (fun _ => n) (List.finRange n)).1 := by
  let u := (List.finRange n).take k
  let v := (List.finRange n).drop k
  have hu_nd : u.Nodup := (List.nodup_finRange n).sublist (List.take_sublist _ _)
  have huv_eq : u ++ v = List.finRange n := List.take_append_drop k (List.finRange n)
  have hdisj : ∀ j ∈ u, j ∉ v := by
    intro j hj hv
    have hnd := List.nodup_finRange n
    rw [← huv_eq, List.nodup_append] at hnd
    exact hnd.2.2 j hj j hv rfl
  rw [parkRun_used_eq pref ∅ (fun _ => n) u hu_nd, Finset.empty_union]
  ext y
  simp only [Finset.mem_image, List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  have hmem_u : ∀ j : Fin n, j ∈ u ↔ j.val < k := by
    intro j
    rw [List.mem_iff_getElem]
    have hlen : u.length = k := by simp [u, hk]
    constructor
    · rintro ⟨m, hm, hmj⟩
      have hmk : m < k := lt_of_lt_of_eq hm hlen
      have hmn : m < n := lt_of_lt_of_le hmk hk
      have hget : u[m]'hm = ⟨m, hmn⟩ := Fin.ext (by simp [u])
      rw [hget] at hmj
      subst hmj
      exact hmk
    · intro hjk
      refine ⟨j.val, by simp [u, hk, hjk], Fin.ext (by simp [u])⟩
  have hspot : ∀ j ∈ u, (parkRun pref ∅ (fun _ => n) u).1 j =
      (parkRun pref ∅ (fun _ => n) (List.finRange n)).1 j := by
    intro j hj
    conv_rhs => rw [← huv_eq, parkRun_append]
    exact (parkRun_spot_of_notMem pref _ _ v (hdisj j hj)).symm
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (hmem_u j).mp hj, (hspot j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, (hmem_u j).mpr hj, hspot j ((hmem_u j).mpr hj)⟩

noncomputable def freeBelow {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset ℕ :=
  (Finset.range (σ i : ℕ)).filter fun r => ∀ j : Fin n, j < i → (σ j : ℕ) ≠ r

noncomputable def ell {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  if h : (freeBelow σ i).Nonempty then (freeBelow σ i).max' h + 1 else 0

lemma ell_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ell σ i ≤ (σ i : ℕ) := by
  dsimp only [ell]
  split_ifs with h
  · have hm := Finset.max'_mem (freeBelow σ i) h
    dsimp only [freeBelow] at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    exact hm.1
  · exact Nat.zero_le _

lemma isParkingFunction_of_le_perm {n : ℕ} {π : Fin n → Fin n} (σ : Equiv.Perm (Fin n))
    (hle : ∀ i : Fin n, (π i : ℕ) ≤ (σ i : ℕ)) : IsParkingFunction π := by
  refine ⟨Tuple.sort π, Tuple.monotone_sort π, fun j => ?_⟩
  by_contra hlt
  have hgt : j < (π ∘ Tuple.sort π) j := lt_of_not_ge hlt
  have hsub1 : (Finset.univ.filter fun k : Fin n => j ≤ k).image (Tuple.sort π) ⊆
      Finset.univ.filter fun c : Fin n => j < π c := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le hgt (Tuple.monotone_sort π (Finset.mem_filter.mp hk).2)⟩
  have hsub2 : (Finset.univ.filter fun k : Fin n => k ≤ j).image (σ.symm : Fin n → Fin n) ⊆
      Finset.univ.filter fun c : Fin n => π c ≤ j := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨k, hk, rfl⟩
    have h1 : (π (σ.symm k) : ℕ) ≤ (σ (σ.symm k) : ℕ) := hle (σ.symm k)
    rw [σ.apply_symm_apply k] at h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans (Fin.le_iff_val_le_val.mpr h1) (Finset.mem_filter.mp hk).2⟩
  have hc1 := Finset.card_le_card hsub1
  have hc2 := Finset.card_le_card hsub2
  rw [Finset.card_image_of_injective _ (Tuple.sort π).injective] at hc1
  rw [Finset.card_image_of_injective _ σ.symm.injective] at hc2
  have hdisj : Disjoint (Finset.univ.filter fun c : Fin n => j < π c)
      (Finset.univ.filter fun c : Fin n => π c ≤ j) := by
    rw [Finset.disjoint_filter]
    intro c _ h1 h2; omega
  have htot : (Finset.univ.filter fun c : Fin n => j < π c).card +
      (Finset.univ.filter fun c : Fin n => π c ≤ j).card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ
      ((Finset.univ.filter fun c : Fin n => j < π c) ∪ (Finset.univ.filter fun c : Fin n => π c ≤ j))
  have hjk1 : (Finset.univ.filter fun k : Fin n => j ≤ k).card +
      (Finset.univ.filter fun k : Fin n => k < j).card = n := by
    rw [← Finset.card_union_of_disjoint
      (by rw [Finset.disjoint_filter]; intro k _ a b; exact not_lt.mpr a b)]
    have huniv : (Finset.univ.filter fun k : Fin n => j ≤ k) ∪
        (Finset.univ.filter fun k : Fin n => k < j) = Finset.univ := by
      ext k; simp [le_or_gt]
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hjk2 : (Finset.univ.filter fun k : Fin n => k < j).card + 1 ≤
      (Finset.univ.filter fun k : Fin n => k ≤ j).card := by
    have hss : insert j (Finset.univ.filter fun k : Fin n => k < j) ⊆
        Finset.univ.filter fun k : Fin n => k ≤ j := by
      intro k hk
      rw [Finset.mem_insert] at hk
      rcases hk with rfl | hk
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hk).2⟩
    have hnot : j ∉ Finset.univ.filter fun k : Fin n => k < j := by simp
    have hci := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hnot] at hci
    exact hci
  omega

lemma mem_box_of_oc_eq {n : ℕ} {π : Fin n → Fin n} (hπ : IsParkingFunction π)
    {σ : Equiv.Perm (Fin n)} (hoc : oc π hπ = σ) :
    ∀ i : Fin n, ell σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ) := by
  intro i
  set pref := fun c : Fin n => (π c : ℕ)
  let u := (parkRun pref ∅ (fun _ => n) ((List.finRange n).take i.val)).2
  have hspot : (σ i : ℕ) = firstFree u (π i : ℕ) := by
    rw [← hoc, oc_val, ocFun]
    exact parkRun_take_succ_eq_spot pref i
  have hu_eq : u = (Finset.univ.filter fun j : Fin n => j.val < i.val).image
      fun j => (σ j : ℕ) := by
    have h1 := parkRun_take_used pref i.val (Nat.le_of_lt i.isLt)
    dsimp only [u]
    rw [h1]
    refine Finset.image_congr fun j _ => ?_
    rw [← hoc, oc_val, ocFun]
  refine ⟨?_, hspot ▸ le_firstFree u (π i : ℕ)⟩
  dsimp only [ell]
  split_ifs with hne
  · have hm := Finset.max'_mem (freeBelow σ i) hne
    dsimp only [freeBelow] at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    have hm_not : (freeBelow σ i).max' hne ∉ u := by
      rw [hu_eq, Finset.mem_image]
      rintro ⟨j, hj, heq⟩
      exact hm.2 j (Fin.lt_def.mpr (Finset.mem_filter.mp hj).2) heq
    have hlt_ff : (freeBelow σ i).max' hne < firstFree u (π i : ℕ) := hspot ▸ hm.1
    by_contra hbad
    have hle_pi : (π i : ℕ) ≤ (freeBelow σ i).max' hne := by omega
    exact hm_not (lt_firstFree_mem hle_pi hlt_ff)
  · exact Nat.zero_le _

lemma oc_eq_of_mem_box {n : ℕ} {π : Fin n → Fin n} (σ : Equiv.Perm (Fin n))
    (hbox : ∀ i : Fin n, ell σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ)) :
    ∃ hπ : IsParkingFunction π, oc π hπ = σ := by
  have hπ : IsParkingFunction π := isParkingFunction_of_le_perm σ fun i => (hbox i).2
  refine ⟨hπ, ?_⟩
  have hrec : ∀ k : ℕ, k ≤ n → ∀ j : Fin n, j.val < k → ocFun π j = (σ j : ℕ) := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      by_cases hjk : j.val < k
      · exact ih (Nat.le_of_lt hk) j hjk
      · have hjeq : j.val = k := by omega
        have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjeq
        subst hj_eq
        set pref := fun c : Fin n => (π c : ℕ)
        let u := (parkRun pref ∅ (fun _ => n) ((List.finRange n).take k)).2
        have hu_eq : u = (Finset.univ.filter fun m : Fin n => m.val < k).image
            fun m => (σ m : ℕ) := by
          dsimp only [u]
          rw [parkRun_take_used pref k (Nat.le_of_lt hk)]
          refine Finset.image_congr fun m hm => ?_
          exact ih (Nat.le_of_lt hk) m (Finset.mem_filter.mp hm).2
        have hspot : ocFun π ⟨k, hk⟩ = firstFree u (π ⟨k, hk⟩ : ℕ) :=
          parkRun_take_succ_eq_spot pref ⟨k, hk⟩
        rw [hspot, firstFree_eq_iff]
        refine ⟨(hbox ⟨k, hk⟩).2, ?_, ?_⟩
        · rw [hu_eq, Finset.mem_image]
          rintro ⟨m, hm, heq⟩
          have hmk := (Finset.mem_filter.mp hm).2
          have hm_eq : m = ⟨k, hk⟩ := σ.injective (Fin.ext heq)
          rw [hm_eq] at hmk
          exact Nat.lt_irrefl k hmk
        · intro r hr1 hr2
          by_contra hr_not
          have hr_mem : r ∈ freeBelow σ ⟨k, hk⟩ := by
            dsimp only [freeBelow]
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨hr2, fun m hm => ?_⟩
            intro heq
            exact hr_not (hu_eq ▸ Finset.mem_image.mpr
              ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, heq⟩)
          have hne : (freeBelow σ ⟨k, hk⟩).Nonempty := ⟨r, hr_mem⟩
          have hr_le : r + 1 ≤ ell σ ⟨k, hk⟩ := by
            dsimp only [ell]
            rw [dif_pos hne]
            exact Nat.succ_le_succ (Finset.le_max' (freeBelow σ ⟨k, hk⟩) r hr_mem)
          have hell := (hbox ⟨k, hk⟩).1
          omega
  ext i
  exact hrec n le_rfl i i.isLt

lemma negOne_pow_sub {a M : ℕ} (ha : a ≤ M) :
    (-1 : ℤ) ^ (M - a) = (-1 : ℤ) ^ M * (-1 : ℤ) ^ a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ha
  rw [hd, Nat.add_sub_cancel_left, pow_add]
  calc (-1 : ℤ) ^ d = (-1 : ℤ) ^ d * ((-1 : ℤ) ^ 2) ^ a := by norm_num
    _ = (-1 : ℤ) ^ d * (-1 : ℤ) ^ (2 * a) := by rw [← pow_mul]
    _ = (-1 : ℤ) ^ d * ((-1 : ℤ) ^ a * (-1 : ℤ) ^ a) := by rw [two_mul, pow_add]
    _ = (-1 : ℤ) ^ a * (-1 : ℤ) ^ d * (-1 : ℤ) ^ a := by ring

lemma negOne_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (-1 : ℤ) ^ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, pow_add, ih]

lemma sum_Icc_negOne_pow (a : ℕ) : ∀ d : ℕ,
    ∑ k ∈ Finset.Icc a (a + d), (-1 : ℤ) ^ (k + 1) =
      if Even d then (-1 : ℤ) ^ (a + d + 1) else 0
  | 0 => by simp
  | 1 => by
    have hIcc : Finset.Icc a (a + 1) = insert (a + 1) {a} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_singleton]
    have hodd : ¬ Even 1 := by decide
    rw [if_neg hodd, pow_succ]
    ring
  | d + 2 => by
    have ih := sum_Icc_negOne_pow a d
    have hIcc : Finset.Icc a (a + (d + 2)) =
        insert (a + d + 2) (insert (a + d + 1) (Finset.Icc a (a + d))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : a + d + 1 ∉ Finset.Icc a (a + d) := by simp [Finset.mem_Icc]
    have hnot2 : a + d + 2 ∉ insert (a + d + 1) (Finset.Icc a (a + d)) := by
      simp [Finset.mem_insert, Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih]
    have hev : Even (d + 2) ↔ Even d := by simp [Nat.even_add]
    by_cases hd : Even d
    · have hd2 : Even (d + 2) := hev.mpr hd
      rw [if_pos hd, if_pos hd2]
      have hp1 : a + d + 2 + 1 = (a + d + 1 + 1) + 1 := by omega
      have hp2 : a + d + 1 + 1 = (a + d + 1) + 1 := by omega
      have hp3 : a + (d + 2) + 1 = (a + d + 1 + 1) + 1 := by omega
      rw [hp3, hp1, hp2, pow_succ, pow_succ]
      ring
    · have hd2 : ¬ Even (d + 2) := mt hev.mp hd
      rw [if_neg hd, if_neg hd2, add_zero]
      have hp1 : a + d + 2 + 1 = (a + d + 1 + 1) + 1 := by omega
      rw [hp1, pow_succ]
      ring

def IsOn {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, Even ((σ i : ℕ) - ell σ i)

noncomputable def ocOrId {n : ℕ} (π : Fin n → Fin n) : Equiv.Perm (Fin n) :=
  if h : IsParkingFunction π then oc π h else 1

lemma sum_range_succ_eq_choose : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i + 1) = Nat.choose (n + 1) 2
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_succ_eq_choose m]
    have hch : Nat.choose (m + 1 + 1) 2 = Nat.choose (m + 1) 2 + (m + 1) := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]
    omega

lemma tildeTreeInvEnum_eq_on (n : ℕ) :
    tildeTreeInvEnum n (-1) =
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsOn,
        (Polynomial.X : Polynomial ℤ) ^ permDes σ := by
  let PF := (Finset.univ : Finset (Fin n → Fin n)).filter IsParkingFunction
  have hcor := cor_hopkins n (-1)
  have hpf_sum : tildeTreeInvEnum n (-1) =
      ∑ π ∈ PF, Polynomial.C ((-1 : ℤ) ^ pfCosum π) * Polynomial.X ^ permDes (ocOrId π) := by
    rw [hcor, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs with h
    · simp only [ocOrId, dif_pos h]
    · rfl
  rw [hpf_sum, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (fun _ _ => Finset.mem_univ _)]
  have hbox_eq : ∀ σ : Equiv.Perm (Fin n),
      PF.filter (fun π => ocOrId π = σ) =
        Finset.univ.filter fun π : Fin n → Fin n =>
          ∀ i : Fin n, ell σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ) := by
    intro σ
    ext π
    simp only [PF, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hπ, hoc⟩
      simp only [ocOrId, dif_pos hπ] at hoc
      exact mem_box_of_oc_eq hπ hoc
    · intro hbox
      obtain ⟨hπ, hoc⟩ := oc_eq_of_mem_box σ hbox
      refine ⟨hπ, ?_⟩
      simp only [ocOrId, dif_pos hπ, hoc]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑ π ∈ PF.filter (fun π => ocOrId π = σ),
        Polynomial.C ((-1 : ℤ) ^ pfCosum π) * (Polynomial.X : Polynomial ℤ) ^ permDes (ocOrId π)) =
        (if IsOn σ then (Polynomial.X : Polynomial ℤ) ^ permDes σ else 0) := by
    intro σ
    have hcongr : (∑ π ∈ PF.filter (fun π => ocOrId π = σ),
        Polynomial.C ((-1 : ℤ) ^ pfCosum π) * (Polynomial.X : Polynomial ℤ) ^ permDes (ocOrId π)) =
        (∑ π ∈ PF.filter (fun π => ocOrId π = σ),
          Polynomial.C ((-1 : ℤ) ^ pfCosum π)) * (Polynomial.X : Polynomial ℤ) ^ permDes σ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun π hπ => ?_
      rw [(Finset.mem_filter.mp hπ).2]
    rw [hcongr, hbox_eq σ, ← map_sum Polynomial.C]
    set Box := Finset.univ.filter fun π : Fin n → Fin n =>
      ∀ i : Fin n, ell σ i ≤ (π i : ℕ) ∧ (π i : ℕ) ≤ (σ i : ℕ)
    have hsum_box : (∑ π ∈ Box, (-1 : ℤ) ^ pfCosum π) = if IsOn σ then 1 else 0 := by
      have hM : ∑ i : Fin n, ((σ i : ℕ) + 1) = Nat.choose (n + 1) 2 := by
        rw [Equiv.sum_comp σ (fun k : Fin n => (k : ℕ) + 1),
          Fin.sum_univ_eq_sum_range (fun k : ℕ => k + 1) n]
        exact sum_range_succ_eq_choose n
      have hfac : ∀ π ∈ Box, (-1 : ℤ) ^ pfCosum π =
          (-1 : ℤ) ^ Nat.choose (n + 1) 2 * ∏ i : Fin n, (-1 : ℤ) ^ ((π i : ℕ) + 1) := by
        intro π hπ
        have hbox := (Finset.mem_filter.mp hπ).2
        have hle_sum : ∑ i : Fin n, ((π i : ℕ) + 1) ≤ Nat.choose (n + 1) 2 := by
          rw [← hM]
          exact Finset.sum_le_sum fun i _ => Nat.succ_le_succ (hbox i).2
        rw [pfCosum, negOne_pow_sub hle_sum]
        congr 1
        exact negOne_pow_sum Finset.univ (fun i => (π i : ℕ) + 1)
      rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
      let Sbox : (i : Fin n) → Finset ℕ := fun i => Finset.Icc (ell σ i) (σ i : ℕ)
      have hbij : (∑ π ∈ Box, ∏ i : Fin n, (-1 : ℤ) ^ ((π i : ℕ) + 1)) =
          ∑ g : ((i : Fin n) → ↥(Sbox i)), ∏ i : Fin n, (-1 : ℤ) ^ ((g i).1 + 1) := by
        refine Finset.sum_bij
          (fun π hπ i => ⟨(π i : ℕ), Finset.mem_Icc.mpr ((Finset.mem_filter.mp hπ).2 i)⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun π₁ _ π₂ _ h => by
            ext i
            exact congrArg Subtype.val (congrFun h i))
          (fun g _ => by
            refine ⟨fun i => ⟨(g i).1, lt_of_le_of_lt (Finset.mem_Icc.mp (g i).2).2 (σ i).isLt⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => Finset.mem_Icc.mp (g i).2⟩, ?_⟩
            ext i
            rfl)
          (fun _ _ => rfl)
      rw [hbij, ← Fintype.prod_sum (fun i (j : ↥(Sbox i)) => (-1 : ℤ) ^ (j.1 + 1))]
      have hprod_eval : (∏ i : Fin n, ∑ j : ↥(Sbox i), (-1 : ℤ) ^ (j.1 + 1)) =
          ∏ i : Fin n, if Even ((σ i : ℕ) - ell σ i) then (-1 : ℤ) ^ ((σ i : ℕ) + 1) else 0 := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hcoe : (∑ j : ↥(Sbox i), (-1 : ℤ) ^ (j.1 + 1)) =
            ∑ j ∈ Sbox i, (-1 : ℤ) ^ (j + 1) :=
          Finset.sum_coe_sort (Sbox i) (fun j => (-1 : ℤ) ^ (j + 1))
        rw [hcoe]
        have hell := ell_le σ i
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hell
        have hd_sub : d = (σ i : ℕ) - ell σ i := by omega
        dsimp only [Sbox]
        rw [hd, sum_Icc_negOne_pow (ell σ i) d, ← hd, hd_sub]
      rw [hprod_eval]
      by_cases hon : IsOn σ
      · rw [if_pos hon]
        have hpos : ∀ i : Fin n, (if Even ((σ i : ℕ) - ell σ i) then (-1 : ℤ) ^ ((σ i : ℕ) + 1) else 0) =
            (-1 : ℤ) ^ ((σ i : ℕ) + 1) := fun i => if_pos (hon i)
        rw [Finset.prod_congr rfl fun i _ => hpos i, ← negOne_pow_sum, hM]
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      · rw [if_neg hon]
        dsimp only [IsOn] at hon
        push Not at hon
        rcases hon with ⟨i₀, hi₀⟩
        have hzero : ∏ i : Fin n, (if Even ((σ i : ℕ) - ell σ i) then (-1 : ℤ) ^ ((σ i : ℕ) + 1) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
        rw [hzero, mul_zero]
    rw [hsum_box]
    by_cases hon : IsOn σ
    · rw [if_pos hon, if_pos hon, map_one, one_mul]
    · rw [if_neg hon, if_neg hon, map_zero, zero_mul]
  rw [Finset.sum_congr rfl fun σ _ => hinner σ]
  rw [Finset.sum_filter]

noncomputable def alpha {n : ℕ} (τ : Equiv.Perm (Fin n)) (p : Fin n) : ℕ :=
  let s := (Finset.range p.val).filter fun j => ∃ h : j < n, τ p < τ ⟨j, h⟩
  if h : s.Nonempty then s.max' h + 1 else 0

lemma ell_eq_alpha {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ell σ i = alpha σ⁻¹ (σ i) := by
  have hset : freeBelow σ i =
      (Finset.range (σ i : ℕ)).filter fun j => ∃ h : j < n, σ⁻¹ (σ i) < σ⁻¹ ⟨j, h⟩ := by
    ext r
    simp only [freeBelow, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hne⟩
      have hrn : r < n := lt_trans hr (σ i).isLt
      refine ⟨hr, hrn, ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      by_contra hle
      have hle' : σ⁻¹ ⟨r, hrn⟩ ≤ i := not_lt.mp hle
      rcases lt_or_eq_of_le hle' with hlt | heq
      · exact hne (σ⁻¹ ⟨r, hrn⟩) hlt (by
          change (σ (σ.symm ⟨r, hrn⟩) : ℕ) = r
          rw [σ.apply_symm_apply])
      · have heq' : (⟨r, hrn⟩ : Fin n) = σ i := by
          rw [← heq, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        have hval := congrArg Fin.val heq'
        dsimp only at hval
        omega
    · rintro ⟨hr, hrn, hlt⟩
      refine ⟨hr, fun j hj heq => ?_⟩
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hlt
      have hj_eq : (⟨r, hrn⟩ : Fin n) = σ j := Fin.ext heq.symm
      rw [hj_eq] at hlt
      simp only [Equiv.symm_apply_apply] at hlt
      omega
  dsimp only [ell, alpha]
  rw [hset]

def IsTn {n : ℕ} (τ : Equiv.Perm (Fin n)) : Prop :=
  ∀ p : Fin n, Even (p.val - alpha τ p)

lemma isOn_iff_isTn {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsOn σ ↔ IsTn σ⁻¹ := by
  constructor
  · intro hon p
    have h1 := hon (σ⁻¹ p)
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    rw [ell_eq_alpha] at h1
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
    exact h1
  · intro htn i
    rw [ell_eq_alpha]
    exact htn (σ i)

def betaSet (l : List ℕ) (p : Fin l.length) : Finset ℕ :=
  (Finset.range p.val).filter fun j => ∃ h : j < l.length, l[j]'h < l[p.val]

noncomputable def betaList (l : List ℕ) (p : Fin l.length) : ℕ :=
  if h : (betaSet l p).Nonempty then (betaSet l p).max' h + 1 else 0

lemma betaList_le (l : List ℕ) (p : Fin l.length) : betaList l p ≤ p.val := by
  dsimp only [betaList]
  split_ifs with h
  · have hm := Finset.max'_mem (betaSet l p) h
    dsimp only [betaSet] at hm
    rw [Finset.mem_filter, Finset.mem_range] at hm
    exact hm.1
  · exact Nat.zero_le _

lemma max'_filter_ge {s : Finset ℕ} {p₀ : ℕ} (hp₀ : p₀ ∈ s) :
    ∀ hs hs', s.max' hs = (s.filter (p₀ ≤ ·)).max' hs' := by
  intro hs hs'
  apply le_antisymm
  · refine Finset.max'_le _ _ _ fun x hx => ?_
    by_cases hxp : p₀ ≤ x
    · exact Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hx, hxp⟩)
    · exact le_trans (Nat.le_of_not_le hxp) (Finset.le_max' _ p₀ (Finset.mem_filter.mpr ⟨hp₀, le_rfl⟩))
  · exact Finset.max'_le _ _ _ fun x hx => Finset.le_max' _ x (Finset.mem_filter.mp hx).1

lemma isJacobiList_iff_beta_aux : ∀ m : ℕ, ∀ l : List ℕ, l.length ≤ m → l.Nodup →
    (IsJacobiList l ↔ ∀ p : Fin l.length, Even (p.val - betaList l p)) := by
  intro m
  induction m with
  | zero =>
    intro l hlen _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl
    simp [IsJacobiList]
  | succ m ih =>
    intro l hlen hnd
    cases l with
    | nil => simp [IsJacobiList]
    | cons x xs =>
      set l := x :: xs
      have hne : l.toFinset.Nonempty := ⟨x, List.mem_toFinset.mpr List.mem_cons_self⟩
      let minVal := l.toFinset.min' hne
      have hmin_mem : minVal ∈ l := List.mem_toFinset.mp (Finset.min'_mem l.toFinset hne)
      rcases List.mem_iff_getElem.mp hmin_mem with ⟨i₀, hi₀, hi₀_eq⟩
      let p₀ : Fin l.length := ⟨i₀, hi₀⟩
      have hp₀_lt : ∀ j : Fin l.length, j ≠ p₀ → l[p₀.val] < l[j.val] := by
        intro j hj
        have hle : l[p₀.val] ≤ l[j.val] := by
          rw [hi₀_eq]
          exact Finset.min'_le l.toFinset _ (List.mem_toFinset.mpr (List.getElem_mem _))
        have hne_val : l[p₀.val] ≠ l[j.val] := fun heq =>
          hj (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq.symm))
        exact lt_of_le_of_ne hle hne_val
      let u := l.take p₀.val
      let v := l.drop (p₀.val + 1)
      have hu_lt : ∀ a ∈ u, l[p₀.val] < a := by
        intro a ha
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, hka⟩
        have hkp : k < p₀.val := by simp [u] at hk; exact hk
        have hkl : k < l.length := lt_trans hkp p₀.isLt
        have hget : u[k]'hk = l[k]'hkl := by simp [u]
        rw [hget] at hka
        rw [← hka]
        exact hp₀_lt ⟨k, hkl⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
      have hv_lt : ∀ a ∈ v, l[p₀.val] < a := by
        intro a ha
        rcases List.mem_iff_getElem.mp ha with ⟨k, hk, hka⟩
        have hkl : p₀.val + 1 + k < l.length := by simp [v] at hk; omega
        have hget : v[k]'hk = l[p₀.val + 1 + k]'hkl := by simp [v]
        rw [hget] at hka
        rw [← hka]
        exact hp₀_lt ⟨p₀.val + 1 + k, hkl⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
      have hJ_iff : IsJacobiList l ↔ Even p₀.val ∧ IsJacobiList u ∧ IsJacobiList v := by
        constructor
        · intro hJ
          dsimp only [l] at hJ
          unfold IsJacobiList at hJ
          rcases hJ with ⟨p, hpu, hpv, hp_ev, hpJu, hpJv⟩
          have hp_eq : p = p₀ := by
            by_contra hne_p
            have hp_lt := p.isLt
            have hp0_lt' := p₀.isLt
            simp [l] at hp_lt hp0_lt'
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_p) with hlt | hgt
            · have hmem_v : l[p₀.val] ∈ l.drop (p.val + 1) := by
                rw [List.mem_iff_getElem]
                refine ⟨p₀.val - (p.val + 1), ?_, ?_⟩
                · simpa [l] using (by omega : p₀.val - (p.val + 1) < xs.length + 1 - (p.val + 1))
                · rw [List.getElem_drop]; congr 1; exact Nat.add_sub_of_le (Nat.succ_le_of_lt hlt)
              have h1 := hpv _ hmem_v
              have h1' : l[p.val] < l[p₀.val] := h1
              have h2 := hp₀_lt p hne_p
              omega
            · have hmem_u : l[p₀.val] ∈ l.take p.val := by
                rw [List.mem_iff_getElem]
                have htake_len : (l.take p.val).length = p.val := by simp [l]
                refine ⟨p₀.val, ?_, ?_⟩
                · rw [htake_len]; exact hgt
                · simp [l]
              have h1 := hpu _ hmem_u
              have h1' : l[p.val] < l[p₀.val] := h1
              have h2 := hp₀_lt p hne_p
              omega
          subst hp_eq
          exact ⟨hp_ev, hpJu, hpJv⟩
        · rintro ⟨hev, hJu, hJv⟩
          dsimp only [l]
          rw [IsJacobiList]
          exact ⟨p₀, hu_lt, hv_lt, hev, hJu, hJv⟩
      have hu_len : u.length ≤ m := by
        have h1 : u.length = p₀.val := by simp [u]
        have h2 : p₀.val < l.length := p₀.isLt
        omega
      have hv_len : v.length ≤ m := by
        have h1 : v.length = l.length - (p₀.val + 1) := by simp [v]
        omega
      have hu_nd : u.Nodup := hnd.sublist (List.take_sublist _ _)
      have hv_nd : v.Nodup := hnd.sublist (List.drop_sublist _ _)
      have ihu := ih u hu_len hu_nd
      have ihv := ih v hv_len hv_nd
      have hbeta_p0 : betaList l p₀ = 0 := by
        dsimp only [betaList]
        split_ifs with hs
        · exfalso
          rcases hs with ⟨j, hj⟩
          dsimp only [betaSet] at hj
          rw [Finset.mem_filter, Finset.mem_range] at hj
          rcases hj with ⟨hj1, hj2, hlt⟩
          have := hp₀_lt ⟨j, hj2⟩ (Fin.ne_of_val_ne (by dsimp only; omega))
          dsimp only at this
          omega
        · rfl
      have hbeta_left : ∀ (p : Fin l.length) (hp : p.val < p₀.val),
          betaList l p = betaList u ⟨p.val, by simp [u, hp]⟩ := by
        intro p hp
        let p' : Fin u.length := ⟨p.val, by simp [u, hp]⟩
        have hs : betaSet l p = betaSet u p' := by
          ext j
          dsimp only [betaSet]
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hj1, hj2, hlt⟩
            have hju : j < u.length := by simp [u]; omega
            refine ⟨hj1, hju, ?_⟩
            have hg1 : u[j]'hju = l[j]'hj2 := by simp [u]
            have hg2 : u[p'.val] = l[p.val] := by simp [u, p']
            rw [hg1, hg2]; exact hlt
          · rintro ⟨hj1, hj2, hlt⟩
            have hjl : j < l.length := by simp [u] at hj2; omega
            refine ⟨hj1, hjl, ?_⟩
            have hg1 : u[j]'hj2 = l[j]'hjl := by simp [u]
            have hg2 : u[p'.val] = l[p.val] := by simp [u, p']
            rw [← hg1, ← hg2]; exact hlt
        dsimp only [betaList]
        rw [hs]
      have hbeta_right : ∀ (p : Fin l.length) (hp : p₀.val < p.val),
          betaList l p = (p₀.val + 1) + betaList v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩ := by
        intro p hp
        set p'' : Fin v.length := ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩
        have hp0_mem : p₀.val ∈ betaSet l p := by
          dsimp only [betaSet]
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hp, p₀.isLt, hp₀_lt p (Fin.ne_of_val_ne (by omega))⟩
        have hs_nonempty : (betaSet l p).Nonempty := ⟨p₀.val, hp0_mem⟩
        have hfilt : (betaSet l p).filter (p₀.val ≤ ·) =
            insert p₀.val ((betaSet v p'').image (· + (p₀.val + 1))) := by
          ext j
          dsimp only [betaSet]
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨hj1, hj2, hlt⟩, hjp⟩
            rcases eq_or_lt_of_le hjp with rfl | hgt
            · left; rfl
            · right
              refine ⟨j - (p₀.val + 1), ⟨by dsimp only [p'']; omega, by simp [v]; omega, ?_⟩, by omega⟩
              have hg1 : v[j - (p₀.val + 1)]'(by simp [v]; omega) = l[j]'hj2 := by
                simp [v]; congr 1; omega
              have hg2 : v[p''.val] = l[p.val] := by
                simp [v, p'']; congr 1; omega
              rw [hg1, hg2]; exact hlt
          · rintro (rfl | ⟨k, ⟨hk1, hk2, hlt⟩, rfl⟩)
            · exact ⟨⟨hp, p₀.isLt, hp₀_lt p (Fin.ne_of_val_ne (by omega))⟩, le_rfl⟩
            · have hkl : k + (p₀.val + 1) < l.length := by simp [v] at hk2; omega
              refine ⟨⟨by dsimp only [p''] at hk1; omega, hkl, ?_⟩, by omega⟩
              have hg1 : v[k]'hk2 = l[k + (p₀.val + 1)]'hkl := by
                simp [v]; congr 1; omega
              have hg2 : v[p''.val] = l[p.val] := by
                simp [v, p'']; congr 1; omega
              rw [← hg1, ← hg2]; exact hlt
        dsimp only [betaList]
        rw [dif_pos hs_nonempty]
        have hs'_ne : ((betaSet l p).filter (p₀.val ≤ ·)).Nonempty :=
          ⟨p₀.val, Finset.mem_filter.mpr ⟨hp0_mem, le_rfl⟩⟩
        rw [max'_filter_ge hp0_mem hs_nonempty hs'_ne]
        by_cases hvs : (betaSet v p'').Nonempty
        · rw [dif_pos hvs]
          have him_ne : ((betaSet v p'').image (· + (p₀.val + 1))).Nonempty :=
            hvs.image _
          have hmax1 : ((betaSet l p).filter (p₀.val ≤ ·)).max' hs'_ne =
              ((betaSet v p'').image (· + (p₀.val + 1))).max' him_ne := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              rw [hfilt, Finset.mem_insert] at hj
              rcases hj with rfl | hj
              · obtain ⟨k, hk⟩ := hvs
                have hle_k : p₀.val ≤ k + (p₀.val + 1) :=
                  Nat.le_succ_of_le (Nat.le_add_left p₀.val k)
                exact le_trans hle_k (Finset.le_max'
                  ((betaSet v p'').image (· + (p₀.val + 1))) (k + (p₀.val + 1))
                  (Finset.mem_image_of_mem _ hk))
              · exact Finset.le_max' _ j hj
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              exact Finset.le_max' _ j (hfilt ▸ Finset.mem_insert_of_mem hj)
          have hmax2 : ((betaSet v p'').image (· + (p₀.val + 1))).max' him_ne =
              (betaSet v p'').max' hvs + (p₀.val + 1) := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
              exact Nat.add_le_add_right (Finset.le_max' _ k hk) _
            · exact Finset.le_max' ((betaSet v p'').image (· + (p₀.val + 1)))
                ((betaSet v p'').max' hvs + (p₀.val + 1))
                (Finset.mem_image_of_mem _ (Finset.max'_mem _ hvs))
          rw [hmax1, hmax2]; omega
        · rw [dif_neg hvs]
          have hsin : (betaSet l p).filter (p₀.val ≤ ·) = {p₀.val} := by
            rw [hfilt]
            have hem : betaSet v p'' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hvs
            simp [hem]
          have hmax : ((betaSet l p).filter (p₀.val ≤ ·)).max' hs'_ne = p₀.val := by
            apply le_antisymm
            · refine Finset.max'_le _ _ _ fun j hj => ?_
              rw [hsin, Finset.mem_singleton] at hj; omega
            · exact Finset.le_max' _ p₀.val (hsin ▸ Finset.mem_singleton_self _)
          rw [hmax]
      rw [hJ_iff, ihu, ihv]
      constructor
      · rintro ⟨hp0_ev, hbu, hbv⟩ p
        rcases lt_trichotomy p.val p₀.val with hlt | heq | hgt
        · rw [hbeta_left p hlt]
          exact hbu ⟨p.val, by simp [u, hlt]⟩
        · have hp_eq : p = p₀ := Fin.ext heq
          subst hp_eq
          rw [hbeta_p0, Nat.sub_zero]
          exact hp0_ev
        · rw [hbeta_right p hgt]
          have h1 := hbv ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩
          have hle_b := betaList_le v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩
          have heq_sub : p.val - (p₀.val + 1 + betaList v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩) =
              p.val - (p₀.val + 1) - betaList v ⟨p.val - (p₀.val + 1), by simp [v]; omega⟩ := by omega
          rw [heq_sub]
          exact h1
      · intro hall
        refine ⟨?_, ?_, ?_⟩
        · have h0 := hall p₀
          rw [hbeta_p0, Nat.sub_zero] at h0
          exact h0
        · intro p'
          have hp'_lt : p'.val < p₀.val := by have h := p'.isLt; simp [u] at h; exact h
          have h1 := hall ⟨p'.val, lt_trans hp'_lt p₀.isLt⟩
          rw [hbeta_left ⟨p'.val, lt_trans hp'_lt p₀.isLt⟩ hp'_lt] at h1
          exact h1
        · intro p''
          have hp''_lt : p''.val < l.length - (p₀.val + 1) := by
            have h := p''.isLt; simp [v] at h; exact h
          have hgt : p₀.val < p₀.val + 1 + p''.val := by omega
          let p : Fin l.length := ⟨p₀.val + 1 + p''.val, by omega⟩
          have h1 := hall p
          rw [hbeta_right p hgt] at h1
          have hp_eq : (⟨p.val - (p₀.val + 1), by simp [v]; omega⟩ : Fin v.length) = p'' :=
            Fin.ext (by simp [p])
          rw [hp_eq] at h1
          have hsub : p.val - (p₀.val + 1 + betaList v p'') = p''.val - betaList v p'' := by
            simp [p]; omega
          rwa [hsub] at h1

lemma isJacobiList_iff_beta (l : List ℕ) (hnd : l.Nodup) :
    IsJacobiList l ↔ ∀ p : Fin l.length, Even (p.val - betaList l p) :=
  isJacobiList_iff_beta_aux l.length l le_rfl hnd

lemma isTn_iff_isJn {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    IsTn τ ↔ IsJn (Fin.revPerm * τ) := by
  set γ := Fin.revPerm * τ
  let l := (List.finRange n).map fun i => (γ i : ℕ)
  have hnd : l.Nodup :=
    (List.nodup_finRange n).map fun i j hij => γ.injective (Fin.ext hij)
  have hlen : l.length = n := by simp [l]
  rw [IsJn, show (List.finRange n).map (fun i => (γ i : ℕ)) = l from rfl,
    isJacobiList_iff_beta l hnd]
  have halpha_beta : ∀ p : Fin n, alpha τ p = betaList l ⟨p.val, by simp [hlen, p.isLt]⟩ := by
    intro p
    let pL : Fin l.length := ⟨p.val, by simp [hlen, p.isLt]⟩
    have hs : (Finset.range p.val).filter (fun j => ∃ h : j < n, τ p < τ ⟨j, h⟩) =
        betaSet l pL := by
      ext j
      dsimp only [betaSet]
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hj1, hj2, hlt⟩
        refine ⟨hj1, by simp [hlen, hj2], ?_⟩
        have hgj : l[j]'(by simp [hlen, hj2]) = (γ ⟨j, hj2⟩ : ℕ) := by simp [l]
        have hgp : l[pL.val] = (γ p : ℕ) := by simp [l, pL]
        rw [hgj, hgp]
        change (Fin.rev (τ ⟨j, hj2⟩) : ℕ) < (Fin.rev (τ p) : ℕ)
        rw [Fin.val_rev, Fin.val_rev]
        have := Fin.lt_def.mp hlt
        omega
      · rintro ⟨hj1, hj2, hlt⟩
        have hjn : j < n := by simp [hlen] at hj2; exact hj2
        refine ⟨hj1, hjn, ?_⟩
        have hgj : l[j]'hj2 = (γ ⟨j, hjn⟩ : ℕ) := by simp [l]
        have hgp : l[pL.val] = (γ p : ℕ) := by simp [l, pL]
        rw [hgj, hgp] at hlt
        change (Fin.rev (τ ⟨j, hjn⟩) : ℕ) < (Fin.rev (τ p) : ℕ) at hlt
        rw [Fin.val_rev, Fin.val_rev] at hlt
        rw [Fin.lt_def]
        have htp := (τ p).isLt
        have htj := (τ ⟨j, hjn⟩).isLt
        omega
    dsimp only [alpha, betaList]
    rw [hs]
  constructor
  · intro htn pL
    have hpLn : pL.val < n := by have h := pL.isLt; simp [hlen] at h; exact h
    have hp := htn ⟨pL.val, hpLn⟩
    rwa [halpha_beta ⟨pL.val, hpLn⟩] at hp
  · intro hbt p
    have hp := hbt ⟨p.val, by simp [hlen, p.isLt]⟩
    rw [← halpha_beta p] at hp
    exact hp

lemma permDes_eq_sub_permDes_rev {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    permDes σ = n - 1 - permDes (Fin.revPerm * σ⁻¹)⁻¹ := by
  let γ := Fin.revPerm * σ⁻¹
  have hγinv : γ⁻¹ = σ * Fin.revPerm := by
    dsimp only [γ]
    have hrev_inv : (Fin.revPerm : Equiv.Perm (Fin n))⁻¹ = Fin.revPerm := by
      ext i; simp [Fin.revPerm, Fin.val_rev]
    rw [mul_inv_rev, inv_inv, hrev_inv]
  let Asc := (Finset.univ : Finset (Fin n)).filter fun k : Fin n =>
    ∃ h : (k : ℕ) + 1 < n, σ k < σ ⟨(k : ℕ) + 1, h⟩
  have hcard_des_asc : permDes σ + Asc.card = n - 1 := by
    let All := (Finset.univ : Finset (Fin n)).filter fun k : Fin n => (k : ℕ) + 1 < n
    have hunion : desSet σ ∪ Asc = All := by
      ext k
      simp only [Finset.mem_union, desSet, Asc, All, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        have hne : σ k ≠ σ ⟨(k : ℕ) + 1, h⟩ := by
          intro heq
          have := congrArg Fin.val (σ.injective heq)
          simp at this
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; exact ⟨h, hlt⟩
        · left; exact ⟨h, hgt⟩
    have hdisj : Disjoint (desSet σ) Asc := by
      dsimp only [desSet, Asc]
      rw [Finset.disjoint_filter]
      intro k _ ⟨h1, hlt1⟩ ⟨_, hlt2⟩
      exact absurd (lt_trans hlt1 hlt2) (lt_irrefl _)
    have hAll : All.card = n - 1 := by
      have hbij : All = (Finset.range (n - 1)).attach.image fun k =>
          ⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ := by
        ext k
        simp only [All, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hk; exact ⟨k.val, by omega, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; simp; omega
      rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    have hsum : (desSet σ).card + Asc.card = All.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [hAll] at hsum
    exact hsum
  have hcard_gamma : permDes γ⁻¹ = Asc.card := by
    rw [hγinv]
    change (desSet (σ * Fin.revPerm)).card = Asc.card
    refine Finset.card_bij
      (fun i hi => ⟨n - 2 - i.val, by
        have h1 := (Finset.mem_filter.mp hi).2.1
        omega⟩)
      (fun i hi => ?_)
      (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      (fun k hk => ?_)
    · obtain ⟨hi1, hlt⟩ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩
      simp only [Equiv.Perm.mul_apply, Fin.revPerm] at hlt
      have hrev1 : (Fin.rev ⟨(i : ℕ) + 1, hi1⟩ : Fin n) = ⟨n - 2 - (i : ℕ), by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have hrev2 : (Fin.rev i : Fin n) = ⟨(n - 2 - (i : ℕ)) + 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      simpa [hrev1, hrev2] using hlt
    · have h1 := (Finset.mem_filter.mp hi₁).2.1
      have h2 := (Finset.mem_filter.mp hi₂).2.1
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · obtain ⟨hk1, hlt⟩ := (Finset.mem_filter.mp hk).2
      refine ⟨⟨n - 2 - k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by dsimp only; omega, ?_⟩⟩,
        Fin.ext (by dsimp only; omega)⟩
      simp only [Equiv.Perm.mul_apply, Fin.revPerm]
      have hrev1 : (Fin.rev ⟨n - 2 - k.val + 1, by omega⟩ : Fin n) = k := by
        ext; simp [Fin.val_rev]; omega
      have hrev2 : (Fin.rev ⟨n - 2 - k.val, by omega⟩ : Fin n) = ⟨k.val + 1, hk1⟩ := by
        ext; simp [Fin.val_rev]; omega
      simpa [hrev1, hrev2] using hlt
  dsimp only [γ] at hcard_gamma
  omega

theorem tildeTreeInvEnum_eq_jacobi (n : ℕ) (hn : 1 ≤ n) :
    tildeTreeInvEnum n (-1) =
      ∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsJn,
        (Polynomial.X : Polynomial ℤ) ^ (n - 1 - permDes γ⁻¹) := by
  rw [tildeTreeInvEnum_eq_on n]
  refine Finset.sum_bij
    (fun σ _ => Fin.revPerm * σ⁻¹)
    (fun σ hσ => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isTn_iff_isJn σ⁻¹).mp ((isOn_iff_isTn σ).mp (Finset.mem_filter.mp hσ).2)⟩)
    (fun σ₁ _ σ₂ _ h => by
      have h1 := congrArg (fun x => (Fin.revPerm⁻¹ * x)⁻¹) h
      simpa using h1)
    (fun γ hγ => by
      let σ := (Fin.revPerm⁻¹ * γ)⁻¹
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [isOn_iff_isTn]
        have heq : σ⁻¹ = Fin.revPerm⁻¹ * γ := by simp [σ]
        rw [isTn_iff_isJn, heq, mul_inv_cancel_left]
        exact (Finset.mem_filter.mp hγ).2
      · simp [σ])
    (fun σ _ => by
      congr 1
      exact permDes_eq_sub_permDes_rev hn σ)

end TelescopingJacobi

end Part2Alt


namespace Part2ZigZag

open OMA.S_arxiv_2510_22385
open scoped Classical

def IsJacobiList : List ℕ → Prop
  | [] => True
  | x :: xs =>
    ∃ (p : Fin (x :: xs).length),
      (∀ a ∈ (x :: xs).take p.val, (x :: xs)[p.val] < a) ∧
      (∀ a ∈ (x :: xs).drop (p.val + 1), (x :: xs)[p.val] < a) ∧
      Even p.val ∧
      IsJacobiList ((x :: xs).take p.val) ∧
      IsJacobiList ((x :: xs).drop (p.val + 1))
termination_by l => l.length
decreasing_by all_goals simp <;> omega

def IsJn {n : ℕ} (γ : Equiv.Perm (Fin n)) : Prop :=
  IsJacobiList ((List.finRange n).map fun i => (γ i : ℕ))

/-! Stage 1: ZigZag arrays and alternating recurrence -/

def IsZigZag {n m : ℕ} (g : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
    if Even (i : ℕ) then g i ≤ g ⟨(i : ℕ) + 1, h⟩
    else g ⟨(i : ℕ) + 1, h⟩ ≤ g i

noncomputable def zigZagFinset (n m : ℕ) : Finset (Fin n → Fin m) :=
  (Finset.univ : Finset (Fin n → Fin m)).filter IsZigZag

noncomputable def zigZag (n m : ℕ) : ℕ :=
  (zigZagFinset n m).card

lemma zigZag_zero_left (m : ℕ) : zigZag 0 m = 1 := by
  have h : zigZagFinset 0 m = Finset.univ := by
    ext g
    simp only [zigZagFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i _
    exact Fin.elim0 i
  simp [zigZag, h]

lemma zigZag_zero_right {n : ℕ} (hn : 1 ≤ n) : zigZag n 0 = 0 := by
  have hempty : IsEmpty (Fin n → Fin 0) :=
    ⟨fun g => Fin.elim0 (g ⟨0, hn⟩)⟩
  simp [zigZag, zigZagFinset]

private noncomputable def firstZero {n m : ℕ} (g : Fin n → Fin m) : ℕ :=
  if h : ∃ (i : Fin n), (g i : ℕ) = 0 then
    (Fin.find (fun (i : Fin n) => (g i : ℕ) = 0) h : ℕ)
  else 0

private lemma firstZero_lt {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) : firstZero g < n := by
  simp only [firstZero, dif_pos h]
  exact (Fin.find (fun (i : Fin n) => (g i : ℕ) = 0) h).isLt

private lemma firstZero_spec {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) :
    (g ⟨firstZero g, firstZero_lt g h⟩ : ℕ) = 0 := by
  simp only [firstZero, dif_pos h, Fin.eta]
  exact Fin.find_spec h

private lemma firstZero_min {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) {k : Fin n}
    (hk : (k : ℕ) < firstZero g) : (g k : ℕ) ≠ 0 := by
  simp only [firstZero, dif_pos h] at hk
  exact Fin.find_min h (Fin.lt_def.mpr hk)

private lemma even_firstZero {n m : ℕ} {g : Fin n → Fin m} (hg : IsZigZag g)
    (h : ∃ (i : Fin n), (g i : ℕ) = 0) : Even (firstZero g) := by
  by_contra hodd
  have hpos : 0 < firstZero g := by
    by_contra hz
    have hz0 : firstZero g = 0 := by omega
    rw [hz0] at hodd
    exact hodd Even.zero
  have heven_prev : Even (firstZero g - 1) := by
    rw [Nat.even_iff] at hodd ⊢
    omega
  have hlt_n : firstZero g < n := firstZero_lt g h
  have hprev_lt : firstZero g - 1 < n := by omega
  have hstep := hg ⟨firstZero g - 1, hprev_lt⟩ (by dsimp; omega)
  simp only [if_pos heven_prev] at hstep
  have hidx : (⟨firstZero g - 1 + 1, by omega⟩ : Fin n) = ⟨firstZero g, hlt_n⟩ := by
    ext; dsimp; omega
  rw [hidx] at hstep
  have hle : (g ⟨firstZero g - 1, hprev_lt⟩ : ℕ) ≤ (g ⟨firstZero g, hlt_n⟩ : ℕ) := hstep
  rw [firstZero_spec g h] at hle
  have hne := firstZero_min g h (k := ⟨firstZero g - 1, hprev_lt⟩) (by dsimp; omega)
  omega

private lemma zigZag_no_zero_card (n m : ℕ) (hm : 1 ≤ m) :
    ((zigZagFinset n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = 0)).card =
      zigZag n (m - 1) := by
  rw [zigZag]
  refine Finset.card_bij
    (fun (g : Fin n → Fin m) hg (i : Fin n) =>
      ⟨(g i : ℕ) - 1, by
        simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg
        have hi := (g i).isLt
        have hne : (g i : ℕ) ≠ 0 := fun heq => hg.2 ⟨i, heq⟩
        omega⟩)
    ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg ⊢
    rcases hg with ⟨hz, hno⟩
    intro i hi
    have h1 : (g i : ℕ) ≠ 0 := fun heq => hno ⟨i, heq⟩
    have h2 : (g ⟨(i : ℕ) + 1, hi⟩ : ℕ) ≠ 0 := fun heq => hno ⟨⟨(i : ℕ) + 1, hi⟩, heq⟩
    have hstep := hz i hi
    by_cases hev : Even (i : ℕ)
    · simp only [if_pos hev] at hstep ⊢
      exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
    · simp only [if_neg hev] at hstep ⊢
      exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
  · intro g₁ hg₁ g₂ hg₂ h
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg₁ hg₂
    ext i
    have h1 : (g₁ i : ℕ) ≠ 0 := fun heq => hg₁.2 ⟨i, heq⟩
    have h2 : (g₂ i : ℕ) ≠ 0 := fun heq => hg₂.2 ⟨i, heq⟩
    have hv := congrArg (fun (f : Fin n → Fin (m - 1)) => (f i : ℕ)) h
    dsimp at hv
    omega
  · intro g' hg'
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg'
    refine ⟨fun i => ⟨(g' i : ℕ) + 1, by have := (g' i).isLt; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hstep := hg' i hi
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          exact Fin.le_def.mpr (Nat.add_le_add_right hstep 1)
        · simp only [if_neg hev] at hstep ⊢
          exact Fin.le_def.mpr (Nat.add_le_add_right hstep 1)
      · rintro ⟨i, hi⟩
        change (g' i : ℕ) + 1 = 0 at hi
        omega
    · ext i
      exact Nat.add_sub_cancel (g' i : ℕ) 1

private def mergeZero {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    (i : Fin n) : Fin m :=
  if h1 : (i : ℕ) < 2 * j then
    ⟨(p.1 ⟨i.val, h1⟩ : ℕ) + 1, by
      have hi := (p.1 ⟨i.val, h1⟩).isLt
      omega⟩
  else if h2 : (i : ℕ) = 2 * j then
    ⟨0, hm⟩
  else
    Fin.rev (p.2 ⟨i.val - (2 * j + 1), by
      have hi := i.isLt
      omega⟩)

private lemma mergeZero_lt {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    {i : Fin n} (h : (i : ℕ) < 2 * j) :
    (mergeZero hm hj p i : ℕ) = (p.1 ⟨i.val, h⟩ : ℕ) + 1 := by
  rw [mergeZero, dif_pos h]

private lemma mergeZero_eq {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    {i : Fin n} (h : (i : ℕ) = 2 * j) :
    (mergeZero hm hj p i : ℕ) = 0 := by
  rw [mergeZero, dif_neg (by omega), dif_pos h]

private lemma mergeZero_gt {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n)
    (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m))
    {i : Fin n} (h : 2 * j < (i : ℕ)) :
    mergeZero hm hj p i = Fin.rev (p.2 ⟨i.val - (2 * j + 1), by have := i.isLt; omega⟩) := by
  rw [mergeZero, dif_neg (by omega), dif_neg (by omega)]

private lemma zigZag_zero_fiber_card {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j < n) :
    ((zigZagFinset n m).filter
      (fun g => (∃ (i : Fin n), (g i : ℕ) = 0) ∧ firstZero g / 2 = j)).card =
      zigZag (2 * j) (m - 1) * zigZag (n - 1 - 2 * j) m := by
  rw [zigZag, zigZag, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : (Fin (2 * j) → Fin (m - 1)) × (Fin (n - 1 - 2 * j) → Fin m)) _ =>
      mergeZero hm hj p)
    ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, zigZagFinset,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    have hex : ∃ (i : Fin n), (mergeZero hm hj p i : ℕ) = 0 :=
      ⟨⟨2 * j, hj⟩, mergeZero_eq hm hj p (by dsimp)⟩
    refine ⟨?_, hex, ?_⟩
    · intro i hi
      by_cases h1 : (i : ℕ) + 1 < 2 * j
      · have h0 : (i : ℕ) < 2 * j := by omega
        have hstep := hp1 ⟨i.val, h0⟩ (by dsimp; omega)
        have hidx1 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < 2 * j := h1
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          rw [Fin.le_def, mergeZero_lt hm hj p h0, mergeZero_lt hm hj p hidx1]
          exact Nat.add_le_add_right hstep 1
        · simp only [if_neg hev] at hstep ⊢
          rw [Fin.le_def, mergeZero_lt hm hj p h0, mergeZero_lt hm hj p hidx1]
          exact Nat.add_le_add_right hstep 1
      · by_cases h2 : (i : ℕ) + 1 = 2 * j
        · have hodd : ¬ Even (i : ℕ) := by rw [Nat.even_iff]; omega
          have heq2 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) = 2 * j := h2
          simp only [if_neg hodd]
          rw [Fin.le_def, mergeZero_eq hm hj p heq2]
          exact Nat.zero_le _
        · by_cases h3 : (i : ℕ) = 2 * j
          · have hev : Even (i : ℕ) := by rw [Nat.even_iff]; omega
            simp only [if_pos hev]
            rw [Fin.le_def, mergeZero_eq hm hj p h3]
            exact Nat.zero_le _
          · have hgt1 : 2 * j < (i : ℕ) := by omega
            have hgt2 : 2 * j < ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
            have hstep := hp2 ⟨i.val - (2 * j + 1), by omega⟩ (by dsimp; omega)
            have hidx : (⟨(⟨i.val - (2 * j + 1), by omega⟩ : Fin (n - 1 - 2 * j)).val + 1,
                by dsimp; omega⟩ : Fin (n - 1 - 2 * j)) =
                ⟨(i.val + 1) - (2 * j + 1), by omega⟩ := by
              ext; dsimp; omega
            rw [hidx] at hstep
            have hpar : Even (i : ℕ) ↔ ¬ Even (i.val - (2 * j + 1)) := by
              rw [Nat.even_iff, Nat.even_iff]
              omega
            by_cases hev : Even (i : ℕ)
            · have hne : ¬ Even (i.val - (2 * j + 1)) := hpar.mp hev
              simp only [if_neg hne] at hstep
              simp only [if_pos hev]
              rw [mergeZero_gt hm hj p hgt1, mergeZero_gt hm hj p hgt2]
              exact Fin.rev_le_rev.mpr hstep
            · have hevr : Even (i.val - (2 * j + 1)) := by
                by_contra hcon
                exact hev (hpar.mpr hcon)
              simp only [if_pos hevr] at hstep
              simp only [if_neg hev]
              rw [mergeZero_gt hm hj p hgt1, mergeZero_gt hm hj p hgt2]
              exact Fin.rev_le_rev.mpr hstep
    · have hfind : Fin.find (fun (i : Fin n) => (mergeZero hm hj p i : ℕ) = 0) hex =
          ⟨2 * j, hj⟩ := by
        refine le_antisymm ?_ ?_
        · by_contra hgt
          rw [not_le] at hgt
          exact Fin.find_min hex hgt (mergeZero_eq hm hj p (by dsimp))
        · rw [← not_lt]
          intro hlt
          have hspec := Fin.find_spec hex
          have hlt' : (Fin.find (fun (i : Fin n) => (mergeZero hm hj p i : ℕ) = 0) hex : ℕ) < 2 * j :=
            Fin.lt_def.mp hlt
          rw [mergeZero_lt hm hj p hlt'] at hspec
          omega
      simp only [firstZero, dif_pos hex, hfind]
      omega
  · intro p₁ _ p₂ _ h
    ext k
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => (f ⟨k.val, by omega⟩ : ℕ)) h
      rw [mergeZero, dif_pos hk, mergeZero, dif_pos hk] at hv
      dsimp at hv
      omega
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => f ⟨2 * j + 1 + k.val, by omega⟩) h
      have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
      have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
      rw [mergeZero, dif_neg hn1, dif_neg hn2, mergeZero, dif_neg hn1, dif_neg hn2] at hv
      have hv' := Fin.rev_inj.mp hv
      have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin (n - 1 - 2 * j)) = k := by
        ext; dsimp; omega
      rw [hidx] at hv'
      exact Fin.val_eq_of_eq hv'
  · intro g hg
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨hz, hex, hdiv⟩
    have hev := even_firstZero hz hex
    have hfz : firstZero g = 2 * j := by
      rcases hev with ⟨r, hr⟩
      omega
    let p₁ : Fin (2 * j) → Fin (m - 1) := fun k =>
      ⟨(g ⟨k.val, by have hk := k.isLt; omega⟩ : ℕ) - 1, by
        have hk := k.isLt
        have hg_lt := (g ⟨k.val, by omega⟩).isLt
        have hne : (g ⟨k.val, by omega⟩ : ℕ) ≠ 0 :=
          firstZero_min g hex (k := ⟨k.val, by omega⟩) (by dsimp; omega)
        omega⟩
    let p₂ : Fin (n - 1 - 2 * j) → Fin m := fun k =>
      Fin.rev (g ⟨2 * j + 1 + k.val, by have hk := k.isLt; omega⟩)
    refine ⟨(p₁, p₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro k hk
        have hklt := k.isLt
        have hne1 : (g ⟨k.val, by omega⟩ : ℕ) ≠ 0 :=
          firstZero_min g hex (k := ⟨k.val, by omega⟩) (by dsimp; omega)
        have hne2 : (g ⟨k.val + 1, by omega⟩ : ℕ) ≠ 0 :=
          firstZero_min g hex (k := ⟨k.val + 1, by omega⟩) (by dsimp; omega)
        have hstep := hz ⟨k.val, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨k.val + 1, by omega⟩ := rfl
        rw [hidx] at hstep
        dsimp [p₁]
        by_cases hevk : Even (k : ℕ)
        · simp only [if_pos hevk] at hstep ⊢
          exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
        · simp only [if_neg hevk] at hstep ⊢
          exact Fin.le_def.mpr (Nat.sub_le_sub_right hstep 1)
      · intro k hk
        have hklt := k.isLt
        have hstep := hz ⟨2 * j + 1 + k.val, by omega⟩ (by dsimp; omega)
        have hpar : Even (2 * j + 1 + k.val) ↔ ¬ Even (k : ℕ) := by
          rw [Nat.even_iff, Nat.even_iff]
          omega
        have hidx : (⟨(⟨2 * j + 1 + k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨2 * j + 1 + (k.val + 1), by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at hstep
        dsimp [p₂]
        by_cases hevk : Even (k : ℕ)
        · have hne : ¬ Even (2 * j + 1 + k.val) := fun h => (hpar.mp h) hevk
          simp only [if_neg hne] at hstep
          simp only [if_pos hevk]
          exact Fin.rev_le_rev.mpr hstep
        · have hev2 : Even (2 * j + 1 + k.val) := hpar.mpr hevk
          simp only [if_pos hev2] at hstep
          simp only [if_neg hevk]
          exact Fin.rev_le_rev.mpr hstep
    · funext i
      by_cases h1 : (i : ℕ) < 2 * j
      · have hne : (g i : ℕ) ≠ 0 := firstZero_min g hex (by rw [hfz]; exact h1)
        rw [mergeZero, dif_pos h1]
        apply Fin.ext
        dsimp [p₁]
        have hgi : g ⟨i.val, by omega⟩ = g i := congrArg g (Fin.eta i _)
        rw [hgi]
        omega
      · by_cases h2 : (i : ℕ) = 2 * j
        · have hidx : i = ⟨firstZero g, firstZero_lt g hex⟩ := by
            ext; dsimp; omega
          have hgi : (g i : ℕ) = (g ⟨firstZero g, firstZero_lt g hex⟩ : ℕ) :=
            congrArg (fun (x : Fin n) => (g x : ℕ)) hidx
          rw [mergeZero, dif_neg h1, dif_pos h2]
          apply Fin.ext
          dsimp
          rw [hgi, firstZero_spec g hex]
        · have hi := i.isLt
          rw [mergeZero, dif_neg h1, dif_neg h2]
          dsimp only [p₂]
          rw [Fin.rev_rev]
          congr 1
          ext; dsimp; omega

lemma zigZag_oprec2 {n m : ℕ} (hm : 1 ≤ m) :
    zigZag n m = zigZag n (m - 1) +
      ∑ j ∈ Finset.range ((n + 1) / 2), zigZag (2 * j) (m - 1) * zigZag (n - 1 - 2 * j) m := by
  have hsplit : zigZag n m =
      ((zigZagFinset n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = 0)).card +
      ((zigZagFinset n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = 0)).card := by
    rw [zigZag, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := zigZagFinset n m)
      (fun g => ∃ (i : Fin n), (g i : ℕ) = 0)).symm
  rw [hsplit, zigZag_no_zero_card n m hm]
  congr 1
  have hmaps : Set.MapsTo (fun g => firstZero g / 2)
      (((zigZagFinset n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = 0)) : Set (Fin n → Fin m))
      ((Finset.range ((n + 1) / 2)) : Set ℕ) := by
    intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and,
      Finset.mem_range] at hg ⊢
    have hlt := firstZero_lt g hg.2
    have hev := even_firstZero hg.1 hg.2
    rcases hev with ⟨r, hr⟩
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hj2 : 2 * j < n := by omega
  rw [← zigZag_zero_fiber_card hm hj2]
  congr 1
  ext g
  simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and]
  tauto

private noncomputable def firstMax {n m : ℕ} (g : Fin n → Fin m) : ℕ :=
  if h : ∃ (i : Fin n), (g i : ℕ) = m - 1 then
    (Fin.find (fun (i : Fin n) => (g i : ℕ) = m - 1) h : ℕ)
  else 0

private lemma firstMax_lt {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) : firstMax g < n := by
  simp only [firstMax, dif_pos h]
  exact (Fin.find (fun (i : Fin n) => (g i : ℕ) = m - 1) h).isLt

private lemma firstMax_spec {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) :
    (g ⟨firstMax g, firstMax_lt g h⟩ : ℕ) = m - 1 := by
  simp only [firstMax, dif_pos h, Fin.eta]
  exact Fin.find_spec h

private lemma firstMax_min {n m : ℕ} (g : Fin n → Fin m)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) {k : Fin n}
    (hk : (k : ℕ) < firstMax g) : (g k : ℕ) ≠ m - 1 := by
  simp only [firstMax, dif_pos h] at hk
  exact Fin.find_min h (Fin.lt_def.mpr hk)

private lemma odd_firstMax_of_pos {n m : ℕ} {g : Fin n → Fin m} (hg : IsZigZag g)
    (h : ∃ (i : Fin n), (g i : ℕ) = m - 1) (hpos : 0 < firstMax g) :
    ¬ Even (firstMax g) := by
  intro hev
  have hodd_prev : ¬ Even (firstMax g - 1) := by
    rw [Nat.even_iff] at hev ⊢
    omega
  have hlt_n : firstMax g < n := firstMax_lt g h
  have hprev_lt : firstMax g - 1 < n := by omega
  have hstep := hg ⟨firstMax g - 1, hprev_lt⟩ (by dsimp; omega)
  simp only [if_neg hodd_prev] at hstep
  have hidx : (⟨firstMax g - 1 + 1, by omega⟩ : Fin n) = ⟨firstMax g, hlt_n⟩ := by
    ext; dsimp; omega
  rw [hidx] at hstep
  have hle : (g ⟨firstMax g, hlt_n⟩ : ℕ) ≤ (g ⟨firstMax g - 1, hprev_lt⟩ : ℕ) := hstep
  rw [firstMax_spec g h] at hle
  have hlt_m := (g ⟨firstMax g - 1, hprev_lt⟩).isLt
  have hne := firstMax_min g h (k := ⟨firstMax g - 1, hprev_lt⟩) (by dsimp; omega)
  omega

private lemma zigZag_no_max_card (n m : ℕ) (hm : 1 ≤ m) :
    ((zigZagFinset n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = m - 1)).card =
      zigZag n (m - 1) := by
  rw [zigZag]
  refine Finset.card_bij
    (fun (g : Fin n → Fin m) hg (i : Fin n) =>
      ⟨(g i : ℕ), by
        simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg
        have hi := (g i).isLt
        have hne : (g i : ℕ) ≠ m - 1 := fun heq => hg.2 ⟨i, heq⟩
        omega⟩)
    ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg ⊢
    rcases hg with ⟨hz, _⟩
    intro i hi
    have hstep := hz i hi
    by_cases hev : Even (i : ℕ)
    · simp only [if_pos hev] at hstep ⊢
      exact Fin.le_def.mpr hstep
    · simp only [if_neg hev] at hstep ⊢
      exact Fin.le_def.mpr hstep
  · intro g₁ _ g₂ _ h
    ext i
    exact congrArg (fun (f : Fin n → Fin (m - 1)) => (f i : ℕ)) h
  · intro g' hg'
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg'
    refine ⟨fun i => ⟨(g' i : ℕ), by have := (g' i).isLt; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i hi
        have hstep := hg' i hi
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
        · simp only [if_neg hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
      · rintro ⟨i, hi⟩
        have := (g' i).isLt
        change (g' i : ℕ) = m - 1 at hi
        omega
    · ext i
      rfl

private def prependMax2 {n m : ℕ} (hm : 1 ≤ m) (g₂ : Fin (n - 2) → Fin m)
    (i : Fin n) : Fin m :=
  if h : (i : ℕ) < 2 then ⟨m - 1, by omega⟩
  else g₂ ⟨i.val - 2, by have hi := i.isLt; omega⟩

private lemma prependMax2_lt {n m : ℕ} (hm : 1 ≤ m) (g₂ : Fin (n - 2) → Fin m)
    {i : Fin n} (h : (i : ℕ) < 2) :
    (prependMax2 hm g₂ i : ℕ) = m - 1 := by
  rw [prependMax2, dif_pos h]

private lemma prependMax2_ge {n m : ℕ} (hm : 1 ≤ m) (g₂ : Fin (n - 2) → Fin m)
    {i : Fin n} (h : 2 ≤ (i : ℕ)) :
    prependMax2 hm g₂ i = g₂ ⟨i.val - 2, by have := i.isLt; omega⟩ := by
  rw [prependMax2, dif_neg (by omega)]

private lemma zigZag_max_zero_card {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    ((zigZagFinset n m).filter
      (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ firstMax g = 0)).card =
      zigZag (n - 2) m := by
  rw [zigZag]
  refine (Finset.card_bij (fun g₂ _ => prependMax2 hm g₂) ?_ ?_ ?_).symm
  · intro g₂ hg₂
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg₂ ⊢
    have hex : ∃ (i : Fin n), (prependMax2 hm g₂ i : ℕ) = m - 1 :=
      ⟨⟨0, by omega⟩, prependMax2_lt hm g₂ (by dsimp; omega)⟩
    have hfind : Fin.find (fun (i : Fin n) => (prependMax2 hm g₂ i : ℕ) = m - 1) hex =
        ⟨0, by omega⟩ := by
      refine le_antisymm ?_ (Fin.le_def.mpr (Nat.zero_le _))
      by_contra hgt
      rw [not_le] at hgt
      exact Fin.find_min hex hgt (prependMax2_lt hm g₂ (by dsimp; omega))
    refine ⟨?_, hex, ?_⟩
    · intro i hi
      by_cases h0 : (i : ℕ) = 0
      · have hev : Even (i : ℕ) := by rw [Nat.even_iff]; omega
        have hlt1 : (i : ℕ) < 2 := by omega
        have hlt2 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < 2 := by dsimp; omega
        simp only [if_pos hev]
        rw [Fin.le_def, prependMax2_lt hm g₂ hlt1, prependMax2_lt hm g₂ hlt2]
      · by_cases h1 : (i : ℕ) = 1
        · have hodd : ¬ Even (i : ℕ) := by rw [Nat.even_iff]; omega
          have hn2 : 2 ≤ ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
          simp only [if_neg hodd]
          rw [Fin.le_def, prependMax2_ge hm g₂ hn2, prependMax2_lt hm g₂ (by omega)]
          exact Nat.le_sub_one_of_lt (g₂ _).isLt
        · have hge2 : 2 ≤ (i : ℕ) := by omega
          have hge2' : 2 ≤ ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
          have hstep := hg₂ ⟨i.val - 2, by omega⟩ (by dsimp; omega)
          have hidx : (⟨(⟨i.val - 2, by omega⟩ : Fin (n - 2)).val + 1, by dsimp; omega⟩ : Fin (n - 2)) =
              ⟨(i.val + 1) - 2, by omega⟩ := by
            ext; dsimp; omega
          rw [hidx] at hstep
          have hpar : Even (i : ℕ) ↔ Even (i.val - 2) := by
            rw [Nat.even_iff, Nat.even_iff]
            omega
          by_cases hev : Even (i : ℕ)
          · have hev2 : Even (i.val - 2) := hpar.mp hev
            simp only [if_pos hev2] at hstep
            simp only [if_pos hev]
            rw [prependMax2_ge hm g₂ hge2, prependMax2_ge hm g₂ hge2']
            exact hstep
          · have hne : ¬ Even (i.val - 2) := fun h => hev (hpar.mpr h)
            simp only [if_neg hne] at hstep
            simp only [if_neg hev]
            rw [prependMax2_ge hm g₂ hge2, prependMax2_ge hm g₂ hge2']
            exact hstep
    · simp only [firstMax, dif_pos hex, hfind, Fin.val_mk]
  · intro g₁ _ g₂ _ h
    ext k
    have hk := k.isLt
    have hn2 : ¬ (k.val + 2 < 2) := by omega
    have hv := congrArg (fun (f : Fin n → Fin m) => f ⟨k.val + 2, by omega⟩) h
    rw [prependMax2, dif_neg hn2, prependMax2, dif_neg hn2] at hv
    have hidx : (⟨k.val + 2 - 2, by omega⟩ : Fin (n - 2)) = k := by
      ext; dsimp; omega
    rw [hidx] at hv
    exact Fin.val_eq_of_eq hv
  · intro g hg
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨hz, hex, hfm⟩
    have hg0 : (g ⟨0, by omega⟩ : ℕ) = m - 1 := by
      have hs := firstMax_spec g hex
      have hidx : (⟨firstMax g, firstMax_lt g hex⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; exact hfm
      rwa [hidx] at hs
    have hg1 : (g ⟨1, by omega⟩ : ℕ) = m - 1 := by
      have hstep := hz ⟨0, by omega⟩ (by dsimp; omega)
      simp only [if_pos Even.zero] at hstep
      have hle : (g ⟨0, by omega⟩ : ℕ) ≤ (g ⟨1, by omega⟩ : ℕ) := hstep
      have hlt := (g ⟨1, by omega⟩).isLt
      omega
    refine ⟨fun k => g ⟨k.val + 2, by have hk := k.isLt; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and]
      intro k hk
      have hklt := k.isLt
      have hstep := hz ⟨k.val + 2, by omega⟩ (by dsimp; omega)
      have hpar : Even (k.val + 2) ↔ Even (k : ℕ) := by
        rw [Nat.even_iff, Nat.even_iff]
        omega
      have hidx : (⟨(⟨k.val + 2, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
          ⟨(k.val + 1) + 2, by omega⟩ := Fin.ext (Nat.add_right_comm k.val 2 1)
      rw [hidx] at hstep
      by_cases hevk : Even (k : ℕ)
      · have hev2 : Even (k.val + 2) := hpar.mpr hevk
        simp only [if_pos hev2] at hstep
        simp only [if_pos hevk]
        exact hstep
      · have hne : ¬ Even (k.val + 2) := fun h => hevk (hpar.mp h)
        simp only [if_neg hne] at hstep
        simp only [if_neg hevk]
        exact hstep
    · funext i
      by_cases hlt2 : (i : ℕ) < 2
      · rw [prependMax2, dif_pos hlt2]
        apply Fin.ext
        dsimp
        have hcas : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by omega
        rcases hcas with h0 | h1
        · have hi0 : i = ⟨0, by omega⟩ := by ext; exact h0
          rw [hi0]
          exact hg0.symm
        · have hi1 : i = ⟨1, by omega⟩ := by ext; exact h1
          rw [hi1]
          exact hg1.symm
      · have hi := i.isLt
        rw [prependMax2, dif_neg hlt2]
        congr 1
        ext; dsimp; omega

private def mergeMax {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    (i : Fin n) : Fin m :=
  if h1 : (i : ℕ) < 2 * j + 1 then
    ⟨(p.1 ⟨i.val, h1⟩ : ℕ), by
      have hi := (p.1 ⟨i.val, h1⟩).isLt
      omega⟩
  else if h2 : (i : ℕ) = 2 * j + 1 then
    ⟨m - 1, by omega⟩
  else
    p.2 ⟨i.val - (2 * j + 2), by
      have hi := i.isLt
      omega⟩

private lemma mergeMax_lt {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    {i : Fin n} (h : (i : ℕ) < 2 * j + 1) :
    (mergeMax hm hj p i : ℕ) = (p.1 ⟨i.val, h⟩ : ℕ) := by
  rw [mergeMax, dif_pos h]

private lemma mergeMax_eq {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    {i : Fin n} (h : (i : ℕ) = 2 * j + 1) :
    (mergeMax hm hj p i : ℕ) = m - 1 := by
  rw [mergeMax, dif_neg (by omega), dif_pos h]

private lemma mergeMax_gt {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n)
    (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m))
    {i : Fin n} (h : 2 * j + 1 < (i : ℕ)) :
    mergeMax hm hj p i = p.2 ⟨i.val - (2 * j + 2), by have := i.isLt; omega⟩ := by
  rw [mergeMax, dif_neg (by omega), dif_neg (by omega)]

private lemma zigZag_max_fiber_card {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 * j + 1 < n) :
    ((zigZagFinset n m).filter
      (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ 0 < firstMax g ∧
        firstMax g / 2 = j)).card =
      zigZag (2 * j + 1) (m - 1) * zigZag (n - 1 - (2 * j + 1)) m := by
  rw [zigZag, zigZag, ← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : (Fin (2 * j + 1) → Fin (m - 1)) × (Fin (n - 1 - (2 * j + 1)) → Fin m)) _ =>
      mergeMax hm hj p)
    ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, zigZagFinset,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨hp1, hp2⟩
    have hex : ∃ (i : Fin n), (mergeMax hm hj p i : ℕ) = m - 1 :=
      ⟨⟨2 * j + 1, hj⟩, mergeMax_eq hm hj p (by dsimp)⟩
    have hfind : Fin.find (fun (i : Fin n) => (mergeMax hm hj p i : ℕ) = m - 1) hex =
        ⟨2 * j + 1, hj⟩ := by
      refine le_antisymm ?_ ?_
      · by_contra hgt
        rw [not_le] at hgt
        exact Fin.find_min hex hgt (mergeMax_eq hm hj p (by dsimp))
      · rw [← not_lt]
        intro hlt
        have hspec := Fin.find_spec hex
        have hlt' : (Fin.find (fun (i : Fin n) => (mergeMax hm hj p i : ℕ) = m - 1) hex : ℕ) <
            2 * j + 1 := Fin.lt_def.mp hlt
        rw [mergeMax_lt hm hj p hlt'] at hspec
        have hbd := (p.1 ⟨(Fin.find _ hex : ℕ), hlt'⟩).isLt
        omega
    refine ⟨?_, hex, ?_, ?_⟩
    · intro i hi
      by_cases h1 : (i : ℕ) + 1 < 2 * j + 1
      · have h0 : (i : ℕ) < 2 * j + 1 := by omega
        have hstep := hp1 ⟨i.val, h0⟩ (by dsimp; omega)
        have h1' : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) < 2 * j + 1 := h1
        by_cases hev : Even (i : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          rw [Fin.le_def, mergeMax_lt hm hj p h0, mergeMax_lt hm hj p h1']
          exact hstep
        · simp only [if_neg hev] at hstep ⊢
          rw [Fin.le_def, mergeMax_lt hm hj p h0, mergeMax_lt hm hj p h1']
          exact hstep
      · by_cases h2 : (i : ℕ) + 1 = 2 * j + 1
        · have h0 : (i : ℕ) < 2 * j + 1 := by omega
          have hev : Even (i : ℕ) := by rw [Nat.even_iff]; omega
          have heq2 : ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) = 2 * j + 1 := h2
          simp only [if_pos hev]
          rw [Fin.le_def, mergeMax_lt hm hj p h0, mergeMax_eq hm hj p heq2]
          have hbd := (p.1 ⟨i.val, h0⟩).isLt
          omega
        · by_cases h3 : (i : ℕ) = 2 * j + 1
          · have hodd : ¬ Even (i : ℕ) := by rw [Nat.even_iff]; omega
            have hgt2 : 2 * j + 1 < ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
            simp only [if_neg hodd]
            rw [Fin.le_def, mergeMax_eq hm hj p h3, mergeMax_gt hm hj p hgt2]
            exact Nat.le_sub_one_of_lt (p.2 _).isLt
          · have hgt1 : 2 * j + 1 < (i : ℕ) := by omega
            have hgt2 : 2 * j + 1 < ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by dsimp; omega
            have hstep := hp2 ⟨i.val - (2 * j + 2), by omega⟩ (by dsimp; omega)
            have hidx : (⟨(⟨i.val - (2 * j + 2), by omega⟩ : Fin (n - 1 - (2 * j + 1))).val + 1,
                by dsimp; omega⟩ : Fin (n - 1 - (2 * j + 1))) =
                ⟨(i.val + 1) - (2 * j + 2), by omega⟩ := by
              ext; dsimp; omega
            rw [hidx] at hstep
            have hpar : Even (i : ℕ) ↔ Even (i.val - (2 * j + 2)) := by
              rw [Nat.even_iff, Nat.even_iff]
              omega
            by_cases hev : Even (i : ℕ)
            · have hev2 : Even (i.val - (2 * j + 2)) := hpar.mp hev
              simp only [if_pos hev2] at hstep
              simp only [if_pos hev]
              rw [mergeMax_gt hm hj p hgt1, mergeMax_gt hm hj p hgt2]
              exact hstep
            · have hne : ¬ Even (i.val - (2 * j + 2)) := fun h => hev (hpar.mpr h)
              simp only [if_neg hne] at hstep
              simp only [if_neg hev]
              rw [mergeMax_gt hm hj p hgt1, mergeMax_gt hm hj p hgt2]
              exact hstep
    · simp only [firstMax, dif_pos hex, hfind]
      omega
    · simp only [firstMax, dif_pos hex, hfind]
      omega
  · intro p₁ _ p₂ _ h
    ext k
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => (f ⟨k.val, by omega⟩ : ℕ)) h
      rw [mergeMax, dif_pos hk, mergeMax, dif_pos hk] at hv
      exact hv
    · have hk := k.isLt
      have hv := congrArg (fun (f : Fin n → Fin m) => f ⟨2 * j + 2 + k.val, by omega⟩) h
      have hn1 : ¬ (2 * j + 2 + (k : ℕ) < 2 * j + 1) := by omega
      have hn2 : ¬ (2 * j + 2 + (k : ℕ) = 2 * j + 1) := by omega
      rw [mergeMax, dif_neg hn1, dif_neg hn2, mergeMax, dif_neg hn1, dif_neg hn2] at hv
      have hidx : (⟨2 * j + 2 + (k : ℕ) - (2 * j + 2), by omega⟩ : Fin (n - 1 - (2 * j + 1))) = k := by
        ext; dsimp; omega
      rw [hidx] at hv
      exact Fin.val_eq_of_eq hv
  · intro g hg
    simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and] at hg
    rcases hg with ⟨hz, hex, hpos, hdiv⟩
    have hodd := odd_firstMax_of_pos hz hex hpos
    have hfm : firstMax g = 2 * j + 1 := by
      rw [Nat.even_iff] at hodd
      omega
    let p₁ : Fin (2 * j + 1) → Fin (m - 1) := fun k =>
      ⟨(g ⟨k.val, by have hk := k.isLt; omega⟩ : ℕ), by
        have hk := k.isLt
        have hg_lt := (g ⟨k.val, by omega⟩).isLt
        have hne : (g ⟨k.val, by omega⟩ : ℕ) ≠ m - 1 :=
          firstMax_min g hex (k := ⟨k.val, by omega⟩) (by dsimp; omega)
        omega⟩
    let p₂ : Fin (n - 1 - (2 * j + 1)) → Fin m := fun k =>
      g ⟨2 * j + 2 + k.val, by have hk := k.isLt; omega⟩
    refine ⟨(p₁, p₂), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro k hk
        have hklt := k.isLt
        have hstep := hz ⟨k.val, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨k.val + 1, by omega⟩ := rfl
        rw [hidx] at hstep
        dsimp [p₁]
        by_cases hev : Even (k : ℕ)
        · simp only [if_pos hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
        · simp only [if_neg hev] at hstep ⊢
          exact Fin.le_def.mpr hstep
      · intro k hk
        have hklt := k.isLt
        have hstep := hz ⟨2 * j + 2 + k.val, by omega⟩ (by dsimp; omega)
        have hidx : (⟨(⟨2 * j + 2 + k.val, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨2 * j + 2 + (k.val + 1), by omega⟩ := by
          ext; dsimp; omega
        rw [hidx] at hstep
        have hpar : Even (2 * j + 2 + k.val) ↔ Even (k : ℕ) := by
          rw [Nat.even_iff, Nat.even_iff]
          omega
        dsimp [p₂]
        by_cases hevk : Even (k : ℕ)
        · have hev2 : Even (2 * j + 2 + k.val) := hpar.mpr hevk
          simp only [if_pos hev2] at hstep
          simp only [if_pos hevk]
          exact hstep
        · have hne : ¬ Even (2 * j + 2 + k.val) := fun h => hevk (hpar.mp h)
          simp only [if_neg hne] at hstep
          simp only [if_neg hevk]
          exact hstep
    · funext i
      by_cases h1 : (i : ℕ) < 2 * j + 1
      · rw [mergeMax, dif_pos h1]
      · by_cases h2 : (i : ℕ) = 2 * j + 1
        · have hidx : i = ⟨firstMax g, firstMax_lt g hex⟩ := by
            ext; dsimp; omega
          have hgi : (g i : ℕ) = (g ⟨firstMax g, firstMax_lt g hex⟩ : ℕ) :=
            congrArg (fun (x : Fin n) => (g x : ℕ)) hidx
          rw [mergeMax, dif_neg h1, dif_pos h2]
          apply Fin.ext
          dsimp
          rw [hgi, firstMax_spec g hex]
        · have hi := i.isLt
          rw [mergeMax, dif_neg h1, dif_neg h2]
          dsimp only [p₂]
          congr 1
          ext; dsimp; omega

lemma zigZag_oprec1 {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    zigZag n m = zigZag n (m - 1) + zigZag (n - 2) m +
      ∑ j ∈ Finset.range (n / 2),
        zigZag (2 * j + 1) (m - 1) * zigZag (n - 1 - (2 * j + 1)) m := by
  have hsplit1 : zigZag n m =
      ((zigZagFinset n m).filter (fun g => ¬ ∃ (i : Fin n), (g i : ℕ) = m - 1)).card +
      ((zigZagFinset n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1)).card := by
    rw [zigZag, add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := zigZagFinset n m)
      (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1)).symm
  have hsplit2 :
      ((zigZagFinset n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1)).card =
      ((zigZagFinset n m).filter
        (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ firstMax g = 0)).card +
      ((zigZagFinset n m).filter
        (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ 0 < firstMax g)).card := by
    have h0 := (Finset.card_filter_add_card_filter_not
      (s := (zigZagFinset n m).filter (fun g => ∃ (i : Fin n), (g i : ℕ) = m - 1))
      (fun g => firstMax g = 0)).symm
    rw [h0]
    congr 1
    · congr 1
      ext g
      simp only [Finset.mem_filter]
      tauto
    · congr 1
      ext g
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hg, hex⟩, h0'⟩
        exact ⟨hg, hex, by omega⟩
      · rintro ⟨hg, hex, h0'⟩
        exact ⟨⟨hg, hex⟩, by omega⟩
  rw [hsplit1, hsplit2, zigZag_no_max_card n m hm, zigZag_max_zero_card hn hm, ← add_assoc]
  congr 1
  have hmaps : Set.MapsTo (fun g => firstMax g / 2)
      (((zigZagFinset n m).filter
        (fun g => (∃ (i : Fin n), (g i : ℕ) = m - 1) ∧ 0 < firstMax g)) : Set (Fin n → Fin m))
      ((Finset.range (n / 2)) : Set ℕ) := by
    intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and,
      Finset.mem_range] at hg ⊢
    have hlt := firstMax_lt g hg.2.1
    have hodd := odd_firstMax_of_pos hg.1 hg.2.1 hg.2.2
    rw [Nat.even_iff] at hodd
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hj2 : 2 * j + 1 < n := by omega
  rw [← zigZag_max_fiber_card hm hj2]
  congr 1
  ext g
  simp only [Finset.mem_filter, zigZagFinset, Finset.mem_univ, true_and]
  tauto

lemma zigZag_eq_alt {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    (zigZag (n - 2) m : ℤ) =
      ∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ k * (zigZag k (m - 1) : ℤ) * (zigZag (n - 1 - k) m : ℤ) := by
  have hev_sum :
      (∑ k ∈ (Finset.range n).filter Even,
        (-1 : ℤ) ^ k * (zigZag k (m - 1) : ℤ) * (zigZag (n - 1 - k) m : ℤ)) =
      ∑ j ∈ Finset.range ((n + 1) / 2),
        (zigZag (2 * j) (m - 1) : ℤ) * (zigZag (n - 1 - 2 * j) m : ℤ) := by
    refine (Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, even_two_mul j⟩
    · intro a₁ _ a₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      rcases hk.2 with ⟨r, hr⟩
      refine ⟨r, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro j _
      have hpow : (-1 : ℤ) ^ (2 * j) = 1 := by
        rw [pow_mul]
        norm_num
      rw [hpow, one_mul]
  have hodd_sum :
      (∑ k ∈ (Finset.range n).filter (fun k => ¬ Even k),
        (-1 : ℤ) ^ k * (zigZag k (m - 1) : ℤ) * (zigZag (n - 1 - k) m : ℤ)) =
      - ∑ j ∈ Finset.range (n / 2),
        (zigZag (2 * j + 1) (m - 1) : ℤ) * (zigZag (n - 1 - (2 * j + 1)) m : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff]
      exact ⟨by omega, by omega⟩
    · intro a₁ _ a₂ _ h
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range, Nat.even_iff] at hk
      refine ⟨k / 2, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro j _
      have hpow : (-1 : ℤ) ^ (2 * j + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [hpow]
      ring
  have hsplit :
      (∑ k ∈ Finset.range n,
        (-1 : ℤ) ^ k * (zigZag k (m - 1) : ℤ) * (zigZag (n - 1 - k) m : ℤ)) =
      (∑ k ∈ (Finset.range n).filter Even,
        (-1 : ℤ) ^ k * (zigZag k (m - 1) : ℤ) * (zigZag (n - 1 - k) m : ℤ)) +
      (∑ k ∈ (Finset.range n).filter (fun k => ¬ Even k),
        (-1 : ℤ) ^ k * (zigZag k (m - 1) : ℤ) * (zigZag (n - 1 - k) m : ℤ)) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range n) Even _).symm
  have h2 := congrArg (Nat.cast (R := ℤ)) (zigZag_oprec2 (n := n) (m := m) hm)
  have h1 := congrArg (Nat.cast (R := ℤ)) (zigZag_oprec1 hn hm)
  push_cast at h1 h2
  rw [hsplit, hev_sum, hodd_sum]
  omega

/-! Stage 2: Jacobi permutations and PJ = zigZag -/

noncomputable def PJ (n m : ℕ) : ℕ :=
  if n = 0 then 1
  else ∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsJn,
    Nat.choose (m + n - 1 - permDes γ⁻¹) n

lemma permDes_lt {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : permDes σ < n := by
  have hsub : (Finset.univ : Finset (Fin n)).filter
      (fun (i : Fin n) => ∃ h : (i : ℕ) + 1 < n, σ ⟨(i : ℕ) + 1, h⟩ < σ i) ⊆
      (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h, _⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  have hle : permDes σ ≤ ((Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
  omega

private noncomputable def nonDesBefore {n : ℕ} (P : Fin n → Prop) (i : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ P j)).card

private lemma nonDesBefore_zero {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Prop) :
    nonDesBefore P ⟨0, hn⟩ = 0 := by
  have hempty : (Finset.univ : Finset (Fin n)).filter
      (fun (j : Fin n) => (j : ℕ) < (⟨0, hn⟩ : Fin n).val ∧ ¬ P j) = ∅ := by
    ext j
    simp
  rw [nonDesBefore, hempty, Finset.card_empty]

private lemma nonDesBefore_succ {n : ℕ} (P : Fin n → Prop) {i : Fin n} (hi : (i : ℕ) + 1 < n) :
    nonDesBefore P ⟨(i : ℕ) + 1, hi⟩ = nonDesBefore P i + if P i then 0 else 1 := by
  by_cases hPi : P i
  · rw [if_pos hPi, add_zero, nonDesBefore, nonDesBefore]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hnp⟩
      refine ⟨?_, hnp⟩
      by_contra hge
      have heq : j = i := by ext; omega
      rw [heq] at hnp
      exact hnp hPi
    · rintro ⟨hlt, hnp⟩
      exact ⟨by omega, hnp⟩
  · rw [if_neg hPi]
    have hnot : i ∉ (Finset.univ : Finset (Fin n)).filter
        (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ P j) := by
      simp
    have hins : (Finset.univ : Finset (Fin n)).filter
        (fun (j : Fin n) => (j : ℕ) < (⟨(i : ℕ) + 1, hi⟩ : Fin n).val ∧ ¬ P j) =
        insert i ((Finset.univ : Finset (Fin n)).filter
          (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ P j)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hnp⟩
        by_cases heq : (j : ℕ) = (i : ℕ)
        · left; exact Fin.ext heq
        · right; exact ⟨by omega, hnp⟩
      · rintro (rfl | ⟨hlt, hnp⟩)
        · exact ⟨by omega, hPi⟩
        · exact ⟨by omega, hnp⟩
    rw [nonDesBefore, hins, Finset.card_insert_of_notMem hnot, nonDesBefore]

private lemma nonDesBefore_le_val {n : ℕ} (P : Fin n → Prop) (i : Fin n) :
    nonDesBefore P i ≤ (i : ℕ) := by
  have hsub : (Finset.univ : Finset (Fin n)).filter
      (fun (j : Fin n) => (j : ℕ) < (i : ℕ) ∧ ¬ P j) ⊆
      (Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ)) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ))).card =
      (i : ℕ) := by
    conv_rhs => rw [← Finset.card_range (i : ℕ)]
    refine Finset.card_bij (fun (j : Fin n) _ => (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
      exact hj
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      have hi := i.isLt
      exact ⟨⟨k, Nat.lt_trans hk hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  calc nonDesBefore P i
      ≤ ((Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < (i : ℕ))).card :=
        Finset.card_le_card hsub
    _ = (i : ℕ) := hcard

private lemma nonDesBefore_last {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Prop)
    (hP : ∀ (i : Fin n), P i → (i : ℕ) + 1 < n) :
    nonDesBefore P ⟨n - 1, by omega⟩ + ((Finset.univ : Finset (Fin n)).filter P).card = n - 1 := by
  let s := (Finset.univ : Finset (Fin n)).filter (fun (j : Fin n) => (j : ℕ) < n - 1)
  have hs_card : s.card = n - 1 := by
    rw [← Finset.card_range (n - 1)]
    refine Finset.card_bij (fun (j : Fin n) _ => (j : ℕ)) ?_ ?_ ?_
    · intro j hj
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj]
    · intro j₁ _ j₂ _ h
      exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simp [s, hk], rfl⟩
  have hs_split := Finset.card_filter_add_card_filter_not (s := s) P
  have h1 : s.filter (fun (j : Fin n) => ¬ P j) =
      (Finset.univ : Finset (Fin n)).filter
        (fun (j : Fin n) => (j : ℕ) < (⟨n - 1, by omega⟩ : Fin n).val ∧ ¬ P j) := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 : s.filter P = (Finset.univ : Finset (Fin n)).filter P := by
    ext j
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨by have := hP j h; omega, h⟩⟩
  rw [h1, h2] at hs_split
  rw [nonDesBefore, add_comm]
  exact hs_split.trans hs_card

private lemma starsAndBarsCard {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (P : Fin n → Prop) (hP : ∀ (i : Fin n), P i → (i : ℕ) + 1 < n) :
    ((Finset.univ : Finset (Fin n → Fin m)).filter
      (fun a => Monotone a ∧ ∀ (i : Fin n), P i → ∀ (h : (i : ℕ) + 1 < n),
        a i < a ⟨(i : ℕ) + 1, h⟩)).card =
      Nat.choose (m + n - 1 - ((Finset.univ : Finset (Fin n)).filter P).card) n := by
  let d := ((Finset.univ : Finset (Fin n)).filter P).card
  have hd_le : d ≤ n - 1 := by
    have hlast := nonDesBefore_last hn P hP
    have hcd : ((Finset.univ : Finset (Fin n)).filter P).card = d := rfl
    rw [hcd] at hlast
    omega
  rw [← Finset.card_range (m + n - 1 - d), ← Finset.card_powersetCard n]
  let hValid : ∀ (a : Fin n → Fin m),
      Monotone a ∧ (∀ (i : Fin n), P i → ∀ (h : (i : ℕ) + 1 < n), a i < a ⟨(i : ℕ) + 1, h⟩) →
      StrictMono (fun (i : Fin n) => (a i : ℕ) + nonDesBefore P i) := by
    intro a ha
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have hi : (i.castSucc : ℕ) + 1 < n' + 1 := by simp
    have hidx : (⟨(i.castSucc : ℕ) + 1, hi⟩ : Fin (n' + 1)) = i.succ := by
      ext; simp
    have hsucc := nonDesBefore_succ P hi
    rw [hidx] at hsucc
    rw [hsucc]
    by_cases hPi : P i.castSucc
    · have hlt := ha.2 i.castSucc hPi hi
      rw [hidx] at hlt
      have hlt' : (a i.castSucc : ℕ) < (a i.succ : ℕ) := Fin.lt_def.mp hlt
      simp only [if_pos hPi, add_zero]
      omega
    · have hle : a i.castSucc ≤ a i.succ := ha.1 (Fin.castSucc_le_succ i)
      have hle' : (a i.castSucc : ℕ) ≤ (a i.succ : ℕ) := hle
      simp only [if_neg hPi]
      omega
  refine Finset.card_bij
    (fun (a : Fin n → Fin m) _ =>
      (Finset.univ : Finset (Fin n)).image (fun (i : Fin n) => (a i : ℕ) + nonDesBefore P i))
    ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hsm := hValid a ha
    simp only [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
      rcases hy with ⟨i, rfl⟩
      simp only [Finset.mem_range]
      have hlast_le : i ≤ ⟨n - 1, by omega⟩ := Fin.le_def.mpr (by have := i.isLt; dsimp; omega)
      have hmono := hsm.monotone hlast_le
      have hval := (a ⟨n - 1, by omega⟩).isLt
      have hnd := nonDesBefore_last hn P hP
      have hcd : ((Finset.univ : Finset (Fin n)).filter P).card = d := rfl
      rw [hcd] at hnd
      change (a i : ℕ) + nonDesBefore P i ≤ (a ⟨n - 1, by omega⟩ : ℕ) + nonDesBefore P ⟨n - 1, by omega⟩ at hmono
      omega
    · rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
  · intro a₁ ha₁ a₂ ha₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    have hsm1 := hValid a₁ ha₁
    have hsm2 := hValid a₂ ha₂
    let S := (Finset.univ : Finset (Fin n)).image
      (fun (i : Fin n) => (a₁ i : ℕ) + nonDesBefore P i)
    let e₁ : Fin n ≃o S := hsm1.orderIsoOfSurjective
      (fun (i : Fin n) => ⟨(a₁ i : ℕ) + nonDesBefore P i, by simp [S]⟩)
      (by
        rintro ⟨y, hy⟩
        simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hy
        rcases hy with ⟨i, rfl⟩
        exact ⟨i, rfl⟩)
    let e₂ : Fin n ≃o S := hsm2.orderIsoOfSurjective
      (fun (i : Fin n) => ⟨(a₂ i : ℕ) + nonDesBefore P i, by
        have hmem : (a₂ i : ℕ) + nonDesBefore P i ∈
            (Finset.univ : Finset (Fin n)).image (fun (j : Fin n) => (a₂ j : ℕ) + nonDesBefore P j) := by
          simp
        rw [← h] at hmem
        exact hmem⟩)
      (by
        rintro ⟨y, hy⟩
        have hy' : y ∈ (Finset.univ : Finset (Fin n)).image
            (fun (j : Fin n) => (a₂ j : ℕ) + nonDesBefore P j) := by
          rw [← h]; exact hy
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy'
        rcases hy' with ⟨i, rfl⟩
        exact ⟨i, rfl⟩)
    have heq : e₁ = e₂ := Subsingleton.elim e₁ e₂
    ext i
    have hi := congrArg (fun (e : Fin n ≃o S) => (e i : ℕ)) heq
    have hi' : (a₁ i : ℕ) + nonDesBefore P i = (a₂ i : ℕ) + nonDesBefore P i := hi
    omega
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    rcases hS with ⟨hSsub, hScard⟩
    let e : Fin n ≃o S := S.orderIsoOfFin hScard
    let b : Fin n → ℕ := fun i => (e i : ℕ)
    have hb_sm : StrictMono b := fun i j hij => e.strictMono hij
    have hb_lt : ∀ (i : Fin n), b i < m + n - 1 - d := by
      intro i
      have hmem : b i ∈ S := (e i).2
      have hmem' := hSsub hmem
      simp only [Finset.mem_range] at hmem'
      exact hmem'
    have hstep_le : ∀ (k : ℕ) (hk : k + 1 < n),
        b ⟨k, by omega⟩ + (if P ⟨k, by omega⟩ then 0 else 1) ≤ b ⟨k + 1, hk⟩ := by
      intro k hk
      have hlt : b ⟨k, by omega⟩ < b ⟨k + 1, hk⟩ := hb_sm (Fin.lt_def.mpr (by dsimp; omega))
      split_ifs <;> omega
    have hb_ge_nd : ∀ (k : ℕ) (hk : k < n), nonDesBefore P ⟨k, hk⟩ ≤ b ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        rw [nonDesBefore_zero hk P]
        exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        have hsucc := nonDesBefore_succ P (i := ⟨k, by omega⟩) hk
        have hidx : (⟨(⟨k, by omega⟩ : Fin n).val + 1, hk⟩ : Fin n) = ⟨k + 1, hk⟩ := rfl
        rw [hidx] at hsucc
        rw [hsucc]
        have hst := hstep_le k hk
        omega
    have hb_diff_mono : ∀ (i j : Fin n), i ≤ j →
        b i - nonDesBefore P i ≤ b j - nonDesBefore P j := by
      intro i j hij
      have hdiff : ∀ (dlt : ℕ) (k : ℕ) (hk : k + dlt < n),
          b ⟨k, by omega⟩ - nonDesBefore P ⟨k, by omega⟩ ≤
          b ⟨k + dlt, hk⟩ - nonDesBefore P ⟨k + dlt, hk⟩ := by
        intro dlt
        induction dlt with
        | zero =>
          intro k hk
          simp
        | succ dlt ih =>
          intro k hk
          have h1 := ih k (by omega)
          have hst := hstep_le (k + dlt) hk
          have hidx_b : (⟨k + dlt + 1, hk⟩ : Fin n) = ⟨k + (dlt + 1), hk⟩ :=
            Fin.ext (Nat.add_assoc k dlt 1)
          rw [hidx_b] at hst
          have hsucc := nonDesBefore_succ P (i := ⟨k + dlt, by omega⟩) hk
          have hidx : (⟨(⟨k + dlt, by omega⟩ : Fin n).val + 1, hk⟩ : Fin n) =
              ⟨k + (dlt + 1), hk⟩ := by
            ext; dsimp; omega
          rw [hidx] at hsucc
          have hge1 := hb_ge_nd (k + dlt) (by omega)
          have h2 : b ⟨k + dlt, by omega⟩ - nonDesBefore P ⟨k + dlt, by omega⟩ ≤
              b ⟨k + (dlt + 1), hk⟩ - nonDesBefore P ⟨k + (dlt + 1), hk⟩ := by
            rw [hsucc]
            omega
          exact le_trans h1 h2
      have hle_val : (i : ℕ) ≤ (j : ℕ) := hij
      have hj_eq : j = ⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ := by
        ext; dsimp; omega
      have hres := hdiff (j.val - i.val) i.val (by have := j.isLt; omega)
      rw [← hj_eq] at hres
      exact hres
    let a : Fin n → Fin m := fun i =>
      ⟨b i - nonDesBefore P i, by
        have hlast := hb_diff_mono i ⟨n - 1, by omega⟩ (Fin.le_def.mpr (by have := i.isLt; dsimp; omega))
        have hbl := hb_lt ⟨n - 1, by omega⟩
        have hge_last := hb_ge_nd (n - 1) (by omega)
        have hnd := nonDesBefore_last hn P hP
        have hcd : ((Finset.univ : Finset (Fin n)).filter P).card = d := rfl
        rw [hcd] at hnd
        omega⟩
    refine ⟨a, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro i j hij
        exact Fin.le_def.mpr (hb_diff_mono i j hij)
      · intro i hPi hi
        have hlt : b i < b ⟨(i : ℕ) + 1, hi⟩ := hb_sm (Fin.lt_def.mpr (by dsimp; omega))
        have hsucc := nonDesBefore_succ P hi
        rw [if_pos hPi, add_zero] at hsucc
        have hge := hb_ge_nd i.val i.isLt
        have hge' := hb_ge_nd ((i : ℕ) + 1) hi
        simp only [Fin.eta] at hge
        apply Fin.lt_def.mpr
        change b i - nonDesBefore P i < b ⟨(i : ℕ) + 1, hi⟩ - nonDesBefore P ⟨(i : ℕ) + 1, hi⟩
        rw [hsucc]
        omega
    · have himg : (Finset.univ : Finset (Fin n)).image
          (fun (i : Fin n) => (a i : ℕ) + nonDesBefore P i) =
          (Finset.univ : Finset (Fin n)).image b := by
        refine Finset.image_congr fun i _ => ?_
        have hge := hb_ge_nd i.val i.isLt
        simp only [Fin.eta] at hge
        dsimp [a]
        omega
      rw [himg]
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · intro hy
        exact ⟨e.symm ⟨y, hy⟩, by simp [b]⟩

def IsSJ {n m : ℕ} (p : Equiv.Perm (Fin n) × (Fin n → Fin m)) : Prop :=
  IsJn p.1 ∧ Monotone p.2 ∧
    ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
      p.1⁻¹ ⟨(i : ℕ) + 1, h⟩ < p.1⁻¹ i → p.2 i < p.2 ⟨(i : ℕ) + 1, h⟩

noncomputable def SJFinset (n m : ℕ) :
    Finset (Equiv.Perm (Fin n) × (Fin n → Fin m)) :=
  Finset.univ.filter IsSJ

lemma SJCard_zero_left (m : ℕ) : (SJFinset 0 m).card = 1 := by
  have h : SJFinset 0 m = Finset.univ := by
    ext ⟨γ, a⟩
    simp only [SJFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    refine ⟨?_, ?_, ?_⟩
    · simp [IsJn, IsJacobiList]
    · intro i _ _; exact Fin.elim0 i
    · intro i _; exact Fin.elim0 i
  rw [h, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  simp

lemma SJCard_zero_right {n : ℕ} (hn : 1 ≤ n) : (SJFinset n 0).card = 0 := by
  have hempty : IsEmpty (Equiv.Perm (Fin n) × (Fin n → Fin 0)) :=
    ⟨fun p => Fin.elim0 (p.2 ⟨0, hn⟩)⟩
  simp [SJFinset]

lemma SJCard_eq_PJ (n m : ℕ) : (SJFinset n m).card = PJ n m := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [SJCard_zero_left, PJ, if_pos rfl]
  · have hn : 1 ≤ n := by omega
    rw [PJ, if_neg hn0]
    by_cases hm0 : m = 0
    · subst hm0
      rw [SJCard_zero_right hn]
      symm
      refine Finset.sum_eq_zero fun γ _ => ?_
      have hlt := permDes_lt hn γ⁻¹
      exact Nat.choose_eq_zero_of_lt (by omega)
    · have hm : 1 ≤ m := by omega
      have hmaps : Set.MapsTo Prod.fst (SJFinset n m : Set (Equiv.Perm (Fin n) × (Fin n → Fin m)))
          (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsJn) : Set (Equiv.Perm (Fin n))) := by
        intro p hp
        simp only [Finset.mem_coe, SJFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun γ hγ => ?_
      let P : Fin n → Prop := fun (i : Fin n) =>
        ∃ (h : (i : ℕ) + 1 < n), γ⁻¹ ⟨(i : ℕ) + 1, h⟩ < γ⁻¹ i
      have hP : ∀ (i : Fin n), P i → (i : ℕ) + 1 < n := fun _ h => h.1
      have hfib : {p ∈ SJFinset n m | p.1 = γ}.card =
          ((Finset.univ : Finset (Fin n → Fin m)).filter
            (fun a => Monotone a ∧ ∀ (i : Fin n), P i → ∀ (h : (i : ℕ) + 1 < n),
              a i < a ⟨(i : ℕ) + 1, h⟩)).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, SJFinset, Finset.mem_univ, true_and] at hp ⊢
          rcases hp with ⟨⟨_, hmo, hdes⟩, rfl⟩
          exact ⟨hmo, fun i hPi h => hdes i h (by rcases hPi with ⟨_, hlt⟩; exact hlt)⟩
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          ext1
          · exact hp₁.2.trans hp₂.2.symm
          · exact h
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
          refine ⟨(γ, a), ?_, rfl⟩
          simp only [Finset.mem_filter, SJFinset, Finset.mem_univ, true_and]
          exact ⟨⟨hγ, ha.1, fun i hi hlt => ha.2 i ⟨hi, hlt⟩ hi⟩, trivial⟩
      have hdes_eq : permDes γ⁻¹ = (Finset.univ.filter P).card := rfl
      rw [hfib, hdes_eq]
      convert starsAndBarsCard hn hm P hP

private lemma isJacobiList_map_iff (f : ℕ → ℕ) (l : List ℕ)
    (hf : ∀ a ∈ l, ∀ b ∈ l, a < b → f a < f b) :
    IsJacobiList (l.map f) ↔ IsJacobiList l := by
  induction hn_len : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp [IsJacobiList]
    | cons x xs =>
      have hinj : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, f a = f b → a = b := by
        intro a ha b hb heq
        rcases lt_trichotomy a b with hlt | rfl | hgt
        · exfalso; exact absurd heq (ne_of_lt (hf a ha b hb hlt))
        · rfl
        · exfalso; exact absurd heq (ne_of_gt (hf b hb a ha hgt))
      have hlt_iff : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, f a < f b ↔ a < b := by
        intro a ha b hb
        refine ⟨fun hflt => ?_, hf a ha b hb⟩
        by_contra hnot
        rcases lt_or_eq_of_le (le_of_not_gt hnot) with hgt | rfl
        · exact lt_asymm hflt (hf b hb a ha hgt)
        · exact lt_irrefl _ hflt
      simp only [List.map_cons, IsJacobiList]
      have hlen_eq : (f x :: xs.map f).length = (x :: xs).length := by simp
      constructor
      · rintro ⟨p, htake, hdrop, hev, hJt, hJd⟩
        let p' : Fin (x :: xs).length := ⟨p.val, by have := p.isLt; simp at this ⊢; omega⟩
        have hmem_p : (x :: xs)[p'.val] ∈ x :: xs := List.getElem_mem _
        have hget : (f x :: xs.map f)[p.val] = f (x :: xs)[p'.val] := by
          change ((x :: xs).map f)[p.val] = _
          exact List.getElem_map f
        have htake_eq : (f x :: xs.map f).take p.val = ((x :: xs).take p'.val).map f := by
          change ((x :: xs).map f).take p.val = _
          exact (List.map_take).symm
        have hdrop_eq : (f x :: xs.map f).drop (p.val + 1) = ((x :: xs).drop (p'.val + 1)).map f := by
          change ((x :: xs).map f).drop (p.val + 1) = _
          exact (List.map_drop).symm
        refine ⟨p', ?_, ?_, hev, ?_, ?_⟩
        · intro a ha
          have ha' := htake (f a) (by rw [htake_eq]; exact List.mem_map_of_mem ha)
          rw [hget] at ha'
          exact (hlt_iff _ hmem_p _ (List.mem_of_mem_take ha)).mp ha'
        · intro a ha
          have ha' := hdrop (f a) (by rw [hdrop_eq]; exact List.mem_map_of_mem ha)
          rw [hget] at ha'
          exact (hlt_iff _ hmem_p _ (List.mem_of_mem_drop ha)).mp ha'
        · rw [htake_eq] at hJt
          have hlt_len : ((x :: xs).take p'.val).length < k := by
            simp [← hn_len]; omega
          have hsub : ∀ a ∈ (x :: xs).take p'.val, ∀ b ∈ (x :: xs).take p'.val, a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
          exact (ih _ hlt_len _ hsub rfl).mp hJt
        · rw [hdrop_eq] at hJd
          have hlt_len : ((x :: xs).drop (p'.val + 1)).length < k := by
            simp only [List.length_drop, ← hn_len]; simp
          have hsub : ∀ a ∈ (x :: xs).drop (p'.val + 1),
              ∀ b ∈ (x :: xs).drop (p'.val + 1), a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb)
          exact (ih _ hlt_len _ hsub rfl).mp hJd
      · rintro ⟨p', htake, hdrop, hev, hJt, hJd⟩
        let p : Fin (f x :: xs.map f).length := ⟨p'.val, by have := p'.isLt; simp at this ⊢; omega⟩
        have hmem_p : (x :: xs)[p'.val] ∈ x :: xs := List.getElem_mem _
        have hget : (f x :: xs.map f)[p.val] = f (x :: xs)[p'.val] := by
          change ((x :: xs).map f)[p'.val] = _
          exact List.getElem_map f
        have htake_eq : (f x :: xs.map f).take p.val = ((x :: xs).take p'.val).map f := by
          change ((x :: xs).map f).take p'.val = _
          exact (List.map_take).symm
        have hdrop_eq : (f x :: xs.map f).drop (p.val + 1) = ((x :: xs).drop (p'.val + 1)).map f := by
          change ((x :: xs).map f).drop (p'.val + 1) = _
          exact (List.map_drop).symm
        refine ⟨p, ?_, ?_, hev, ?_, ?_⟩
        · intro a' ha'
          rw [htake_eq, List.mem_map] at ha'
          rcases ha' with ⟨a, ha, rfl⟩
          rw [hget]
          exact hf _ hmem_p _ (List.mem_of_mem_take ha) (htake a ha)
        · intro a' ha'
          rw [hdrop_eq, List.mem_map] at ha'
          rcases ha' with ⟨a, ha, rfl⟩
          rw [hget]
          exact hf _ hmem_p _ (List.mem_of_mem_drop ha) (hdrop a ha)
        · rw [htake_eq]
          have hlt_len : ((x :: xs).take p'.val).length < k := by
            simp [← hn_len]; omega
          have hsub : ∀ a ∈ (x :: xs).take p'.val, ∀ b ∈ (x :: xs).take p'.val, a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_take ha) b (List.mem_of_mem_take hb)
          exact (ih _ hlt_len _ hsub rfl).mpr hJt
        · rw [hdrop_eq]
          have hlt_len : ((x :: xs).drop (p'.val + 1)).length < k := by
            simp only [List.length_drop, ← hn_len]; simp
          have hsub : ∀ a ∈ (x :: xs).drop (p'.val + 1),
              ∀ b ∈ (x :: xs).drop (p'.val + 1), a < b → f a < f b :=
            fun a ha b hb => hf a (List.mem_of_mem_drop ha) b (List.mem_of_mem_drop hb)
          exact (ih _ hlt_len _ hsub rfl).mpr hJd

private lemma perm_inv_apply {α : Type*} (σ : Equiv.Perm α) (x : α) : σ⁻¹ (σ x) = x :=
  σ.symm_apply_apply x

private lemma perm_apply_inv {α : Type*} (σ : Equiv.Perm α) (x : α) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

private lemma isJn_split {n : ℕ} (hn : 1 ≤ n) (γ : Equiv.Perm (Fin n)) (hJn : IsJn γ) :
    Even (γ⁻¹ ⟨0, hn⟩ : ℕ) ∧
    IsJacobiList (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).take (γ⁻¹ ⟨0, hn⟩ : ℕ)) ∧
    IsJacobiList (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).drop ((γ⁻¹ ⟨0, hn⟩ : ℕ) + 1)) := by
  let l := (List.finRange n).map fun (i : Fin n) => (γ i : ℕ)
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcons : l = (γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)) := by
    dsimp [l]
    have hfr : List.finRange n = ⟨0, hn⟩ :: (List.finRange n').map (fun (k : Fin n') => ⟨k.val + 1, by omega⟩) := by
      refine List.ext_getElem ?_ ?_
      · simp [hn']
      · intro i hi1 hi2
        rcases i with _ | i
        · simp
        · simp [List.getElem_finRange]
    rw [hfr, List.map_cons, List.map_map]
    rfl
  have hJn' : IsJacobiList l := hJn
  rw [hcons, IsJacobiList] at hJn'
  rcases hJn' with ⟨p, htake, hdrop, hev, hJt, hJd⟩
  let pv : ℕ := p.val
  have hp_lt : pv < n := by
    have := p.isLt
    change pv < ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map _).length at this
    simp only [List.length_cons, List.length_map, List.length_finRange] at this
    omega
  have hget_p : l[pv]'(by simp [l, hp_lt]) = ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)))[p.val] := by
    simp only [hcons]; rfl
  have htake_l : l.take pv = ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).take p.val := by
    rw [hcons]
  have hdrop_l : l.drop (pv + 1) = ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).drop (p.val + 1) := by
    rw [hcons]
  have hzero_eq : pv = (γ⁻¹ ⟨0, hn⟩ : ℕ) := by
    let q := (γ⁻¹ ⟨0, hn⟩ : ℕ)
    have hq_lt : q < n := (γ⁻¹ ⟨0, hn⟩).isLt
    have hlq : l[q]'(by simp [l, hq_lt]) = 0 := by
      simp [l, List.getElem_finRange, q]
    by_contra hne
    have hlt_or : q < pv ∨ pv < q := by omega
    rcases hlt_or with hlt | hgt
    · have hmem : 0 ∈ l.take pv := by
        rw [← hlq, List.mem_iff_getElem]
        refine ⟨q, by simp [l]; omega, ?_⟩
        rw [List.getElem_take]
      rw [htake_l] at hmem
      have := htake 0 hmem
      omega
    · have hmem : 0 ∈ l.drop (pv + 1) := by
        rw [← hlq, List.mem_iff_getElem]
        refine ⟨q - (pv + 1), by simp [l]; omega, ?_⟩
        rw [List.getElem_drop]
        congr 1
        omega
      rw [hdrop_l] at hmem
      have := hdrop 0 hmem
      omega
  change Even pv at hev
  rw [hzero_eq] at hev htake_l hdrop_l
  refine ⟨hev, ?_, ?_⟩
  · rw [htake_l]; exact hJt
  · rw [hdrop_l]; exact hJd

private lemma isJn_of_split {n : ℕ} (hn : 1 ≤ n) (γ : Equiv.Perm (Fin n)) (j : ℕ)
    (hj : 2 * j < n) (hpos : (γ⁻¹ ⟨0, hn⟩ : ℕ) = 2 * j)
    (hJt : IsJacobiList (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).take (2 * j)))
    (hJd : IsJacobiList (((List.finRange n).map fun (i : Fin n) => (γ i : ℕ)).drop (2 * j + 1))) :
    IsJn γ := by
  let l := (List.finRange n).map fun (i : Fin n) => (γ i : ℕ)
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcons : l = (γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)) := by
    dsimp [l]
    have hfr : List.finRange n = ⟨0, hn⟩ :: (List.finRange n').map (fun (k : Fin n') => ⟨k.val + 1, by omega⟩) := by
      refine List.ext_getElem ?_ ?_
      · simp [hn']
      · intro i hi1 hi2
        rcases i with _ | i
        · simp
        · simp [List.getElem_finRange]
    rw [hfr, List.map_cons, List.map_map]
    rfl
  have hget : l[2 * j]'(by simp [l]; exact hj) = 0 := by
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    have hidx : (⟨2 * j, hj⟩ : Fin n) = γ⁻¹ ⟨0, hn⟩ := Fin.ext hpos.symm
    rw [hidx, perm_apply_inv]
  have htake_l : ∀ a ∈ l.take (2 * j), l[2 * j]'(by simp [l]; exact hj) < a := by
    intro a ha
    rw [hget]
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨k, hk, rfl⟩
    rw [List.getElem_take]
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    simp only [l, List.length_take, List.length_map, List.length_finRange] at hk
    have hne : γ ⟨k, by omega⟩ ≠ ⟨0, hn⟩ := by
      intro heq
      have hinv := congrArg (fun x => γ⁻¹ x) heq
      rw [perm_inv_apply] at hinv
      have hv := congrArg Fin.val hinv
      rw [hpos] at hv
      dsimp at hv
      omega
    exact Nat.pos_of_ne_zero (fun hz => hne (Fin.ext hz))
  have hdrop_l : ∀ a ∈ l.drop (2 * j + 1), l[2 * j]'(by simp [l]; exact hj) < a := by
    intro a ha
    rw [hget]
    rw [List.mem_iff_getElem] at ha
    rcases ha with ⟨k, hk, rfl⟩
    rw [List.getElem_drop]
    simp only [l, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
    simp only [l, List.length_drop, List.length_map, List.length_finRange] at hk
    have hne : γ ⟨2 * j + 1 + k, by omega⟩ ≠ ⟨0, hn⟩ := by
      intro heq
      have hinv := congrArg (fun x => γ⁻¹ x) heq
      rw [perm_inv_apply] at hinv
      have hv := congrArg Fin.val hinv
      rw [hpos] at hv
      dsimp at hv
      omega
    exact Nat.pos_of_ne_zero (fun hz => hne (Fin.ext hz))
  change IsJacobiList l
  rw [hcons, IsJacobiList]
  let p : Fin ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).length :=
    ⟨2 * j, by simp; omega⟩
  have hopt : ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map
      (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)))[2 * j]? = some 0 := by
    rw [← hcons, List.getElem?_eq_getElem (by simp [l]; exact hj), hget]
  have hj' : 2 * j < n'.succ := hn' ▸ hj
  have hlen_rhs : 2 * j < ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map
      (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ))).length := by
    simp; exact Nat.le_of_lt_succ hj'
  have hget_rhs : ((γ ⟨0, hn⟩ : ℕ) :: (List.finRange n').map
      (fun (k : Fin n') => (γ ⟨k.val + 1, by omega⟩ : ℕ)))[2 * j]'hlen_rhs = 0 := by
    have h2 := List.getElem?_eq_getElem hlen_rhs
    rw [hopt] at h2
    exact Option.some.inj h2.symm
  refine ⟨p, ?_, ?_, even_two_mul j, ?_, ?_⟩
  · intro a ha
    dsimp only [p] at ha ⊢
    rw [← hcons] at ha
    have ha0 := htake_l a ha
    rw [hget] at ha0
    change _ < a
    rw [hget_rhs]
    exact ha0
  · intro a ha
    dsimp only [p] at ha ⊢
    rw [← hcons] at ha
    have ha0 := hdrop_l a ha
    rw [hget] at ha0
    change _ < a
    rw [hget_rhs]
    exact ha0
  · dsimp only [p]; rw [← hcons]; exact hJt
  · dsimp only [p]; rw [← hcons]; exact hJd

private lemma sj_mono_inv {n m : ℕ} {γ : Equiv.Perm (Fin n)} {a : Fin n → Fin m}
    (ha : Monotone a)
    (hdes : ∀ (i : Fin n) (h : (i : ℕ) + 1 < n), γ⁻¹ ⟨(i : ℕ) + 1, h⟩ < γ⁻¹ i →
      a i < a ⟨(i : ℕ) + 1, h⟩)
    {x y : Fin n} (hxy : x < y) (heq : a x = a y) : γ⁻¹ x < γ⁻¹ y := by
  have hstep : ∀ (dlt : ℕ) (k : ℕ) (hk : k + dlt + 1 < n),
      a ⟨k, by omega⟩ = a ⟨k + dlt + 1, hk⟩ →
      γ⁻¹ ⟨k, by omega⟩ < γ⁻¹ ⟨k + dlt + 1, hk⟩ := by
    intro dlt
    induction dlt with
    | zero =>
      intro k hk haeq
      have hnot : ¬ γ⁻¹ ⟨k + 0 + 1, hk⟩ < γ⁻¹ ⟨k, by omega⟩ := by
        intro hlt
        have hlt_a := hdes ⟨k, by omega⟩ (by dsimp; omega) hlt
        have hidx : (⟨(⟨k, by omega⟩ : Fin n).val + 1, by dsimp; omega⟩ : Fin n) =
            ⟨k + 0 + 1, hk⟩ := by rfl
        rw [hidx, haeq] at hlt_a
        exact lt_irrefl _ hlt_a
      have hle : γ⁻¹ ⟨k, by omega⟩ ≤ γ⁻¹ ⟨k + 0 + 1, hk⟩ := le_of_not_gt hnot
      have hne : γ⁻¹ ⟨k, by omega⟩ ≠ γ⁻¹ ⟨k + 0 + 1, hk⟩ := by
        intro hinv
        have hv := congrArg Fin.val (γ⁻¹.injective hinv)
        dsimp at hv
        omega
      exact lt_of_le_of_ne hle hne
    | succ dlt ih =>
      intro k hk haeq
      let z : Fin n := ⟨k + dlt + 1, by omega⟩
      have hxz : ⟨k, by omega⟩ ≤ z := Fin.le_def.mpr (by dsimp [z]; omega)
      have hzy : z ≤ ⟨k + (dlt + 1) + 1, hk⟩ := Fin.le_def.mpr (by dsimp [z]; omega)
      have haz1 : a ⟨k, by omega⟩ = a z :=
        le_antisymm (ha hxz) (by rw [haeq]; exact ha hzy)
      have haz2 : a z = a ⟨k + (dlt + 1) + 1, hk⟩ := by
        rw [← haz1, haeq]
      have h1 := ih k (by omega) haz1
      have h2 : γ⁻¹ z < γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ := by
        have hnot : ¬ γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ < γ⁻¹ z := by
          intro hlt
          have hlt_a := hdes z (by dsimp [z]; omega) hlt
          have hidx : (⟨z.val + 1, by dsimp [z]; omega⟩ : Fin n) = ⟨k + (dlt + 1) + 1, hk⟩ := by
            ext; dsimp [z]; omega
          rw [hidx, ← haz2] at hlt_a
          exact lt_irrefl _ hlt_a
        have hle : γ⁻¹ z ≤ γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ := le_of_not_gt hnot
        have hne : γ⁻¹ z ≠ γ⁻¹ ⟨k + (dlt + 1) + 1, hk⟩ := by
          intro hinv
          have hv := congrArg Fin.val (γ⁻¹.injective hinv)
          dsimp [z] at hv
          omega
        exact lt_of_le_of_ne hle hne
      exact lt_trans h1 h2
  have hlt_val : (x : ℕ) < (y : ℕ) := Fin.lt_def.mp hxy
  have hy_eq : y = ⟨x.val + (y.val - x.val - 1) + 1, by have := y.isLt; omega⟩ := by
    ext; dsimp; omega
  have hx_eq : x = ⟨x.val, by have := y.isLt; omega⟩ := rfl
  rw [hy_eq] at heq ⊢
  exact hstep (y.val - x.val - 1) x.val (by have := y.isLt; omega) heq

private lemma sj_no_zero_card (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ((SJFinset n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) ≠ 0)).card =
      (SJFinset n (m - 1)).card := by
  have : NeZero n := ⟨by omega⟩
  refine Finset.card_bij
    (fun p hp => (p.1, fun (i : Fin n) => ⟨(p.2 i : ℕ) - 1, by
      simp only [Finset.mem_filter, SJFinset, Finset.mem_univ, true_and] at hp
      have hmo := hp.1.2.1 (Fin.zero_le i)
      have h0 : 0 < (p.2 ⟨0, hn⟩ : ℕ) := Nat.pos_of_ne_zero hp.2
      have hi := (p.2 i).isLt
      omega⟩))
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, SJFinset, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨⟨hJn, hmo, hdes⟩, hne0⟩
    refine ⟨hJn, ?_, ?_⟩
    · intro i j hij
      exact Fin.le_def.mpr (Nat.sub_le_sub_right (hmo hij) 1)
    · intro i hi hlt
      have hlt_a := hdes i hi hlt
      have h0 : 0 < (p.2 ⟨0, hn⟩ : ℕ) := Nat.pos_of_ne_zero hne0
      have hge1 : 1 ≤ (p.2 i : ℕ) := le_trans h0 (hmo (Fin.zero_le i))
      have hge2 : 1 ≤ (p.2 ⟨(i : ℕ) + 1, hi⟩ : ℕ) :=
        le_trans h0 (hmo (Fin.zero_le _))
      apply Fin.lt_def.mpr
      dsimp
      have hlt' : (p.2 i : ℕ) < (p.2 ⟨(i : ℕ) + 1, hi⟩ : ℕ) := Fin.lt_def.mp hlt_a
      omega
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, SJFinset, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases Prod.mk.inj h with ⟨hf, hs⟩
    ext1
    · exact hf
    · funext i
      have hv := congrArg (fun (f : Fin n → Fin (m - 1)) => (f i : ℕ)) hs
      dsimp at hv
      have h1 : 1 ≤ (p₁.2 i : ℕ) := le_trans (Nat.pos_of_ne_zero hp₁.2) (hp₁.1.2.1 (Fin.zero_le i))
      have h2 : 1 ≤ (p₂.2 i : ℕ) := le_trans (Nat.pos_of_ne_zero hp₂.2) (hp₂.1.2.1 (Fin.zero_le i))
      exact Fin.ext (by omega)
  · intro q hq
    simp only [SJFinset, Finset.mem_univ, Finset.mem_filter, true_and] at hq
    rcases hq with ⟨hJn, hmo, hdes⟩
    refine ⟨(q.1, fun (i : Fin n) => ⟨(q.2 i : ℕ) + 1, by have := (q.2 i).isLt; omega⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, SJFinset, Finset.mem_univ, true_and]
      refine ⟨⟨hJn, ?_, ?_⟩, by dsimp; omega⟩
      · intro i j hij
        exact Fin.le_def.mpr (Nat.add_le_add_right (hmo hij) 1)
      · intro i hi hlt
        apply Fin.lt_def.mpr
        dsimp
        have hlt' : (q.2 i : ℕ) < (q.2 ⟨(i : ℕ) + 1, hi⟩ : ℕ) := Fin.lt_def.mp (hdes i hi hlt)
        omega
    · ext1
      · rfl
      · funext i
        exact Fin.ext (Nat.add_sub_cancel (q.2 i : ℕ) 1)

private def keyT {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    Unit ⊕ Fin n₁ ⊕ Fin n₂ → ℕ ×ₗ (ℕ ×ₗ ℕ)
  | Sum.inl () => toLex (0, toLex (0, 0))
  | Sum.inr (Sum.inl i₁) => toLex ((a₁ i₁ : ℕ) + 1, toLex (1, i₁.val))
  | Sum.inr (Sum.inr i₂) => toLex ((a₂ i₂ : ℕ), toLex (2, i₂.val))

private lemma keyT_injective {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    Function.Injective (keyT a₁ a₂) := by
  rintro (_ | i₁ | i₂) (_ | j₁ | j₂) h <;> simp only [keyT] at h
  · rfl
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    congr 1; congr 1; exact Fin.ext h1.2
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    omega
  · have h1 := Prod.ext_iff.mp (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)
    congr 1; congr 1; exact Fin.ext h1.2

private def valOfT {n₁ n₂ m : ℕ} (hm : 1 ≤ m) (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    Unit ⊕ Fin n₁ ⊕ Fin n₂ → Fin m
  | Sum.inl () => ⟨0, hm⟩
  | Sum.inr (Sum.inl i₁) => ⟨(a₁ i₁ : ℕ) + 1, by have := (a₁ i₁).isLt; omega⟩
  | Sum.inr (Sum.inr i₂) => a₂ i₂

private def posToT {n j : ℕ} (hj : 2 * j < n)
    (γ₁ : Equiv.Perm (Fin (2 * j))) (γ₂ : Equiv.Perm (Fin (n - 1 - 2 * j))) :
    Fin n ≃ Unit ⊕ Fin (2 * j) ⊕ Fin (n - 1 - 2 * j) where
  toFun k :=
    if h1 : (k : ℕ) < 2 * j then Sum.inr (Sum.inl (γ₁ ⟨k.val, h1⟩))
    else if h2 : (k : ℕ) = 2 * j then Sum.inl ()
    else Sum.inr (Sum.inr (γ₂ ⟨k.val - (2 * j + 1), by have := k.isLt; omega⟩))
  invFun
    | Sum.inl () => ⟨2 * j, hj⟩
    | Sum.inr (Sum.inl i₁) => ⟨(γ₁.symm i₁).val, by have := (γ₁.symm i₁).isLt; omega⟩
    | Sum.inr (Sum.inr i₂) =>
        ⟨2 * j + 1 + (γ₂.symm i₂).val, by have := (γ₂.symm i₂).isLt; omega⟩
  left_inv k := by
    by_cases h1 : (k : ℕ) < 2 * j
    · simp [h1]
    · by_cases h2 : (k : ℕ) = 2 * j
      · simp [h2]; exact Fin.ext h2.symm
      · have hk := k.isLt
        simp [h1, h2]
        ext; dsimp; omega
  right_inv
    | Sum.inl () => by simp
    | Sum.inr (Sum.inl i₁) => by
      have hi := (γ₁.symm i₁).isLt
      simp [hi]
    | Sum.inr (Sum.inr i₂) => by
      have hi := (γ₂.symm i₂).isLt
      have hn1 : ¬ (2 * j + 1 + (γ₂.symm i₂).val < 2 * j) := by omega
      have hn2 : ¬ (2 * j + 1 + (γ₂.symm i₂).val = 2 * j) := by omega
      simp [hn1, hn2]

private noncomputable def keySet {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1))
    (a₂ : Fin n₂ → Fin m) : Finset (ℕ ×ₗ (ℕ ×ₗ ℕ)) :=
  Finset.univ.image (keyT a₁ a₂)

private lemma keySet_card {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1)) (a₂ : Fin n₂ → Fin m) :
    (keySet a₁ a₂).card = 1 + n₁ + n₂ := by
  rw [keySet, Finset.card_image_of_injective _ (keyT_injective a₁ a₂), Finset.card_univ,
      Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]
  omega

private noncomputable def keyEquiv {n₁ n₂ m : ℕ} (a₁ : Fin n₁ → Fin (m - 1))
    (a₂ : Fin n₂ → Fin m) :
    Unit ⊕ Fin n₁ ⊕ Fin n₂ ≃ keySet a₁ a₂ :=
  Equiv.ofBijective
    (fun t => ⟨keyT a₁ a₂ t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩)
    ⟨fun _ _ h => keyT_injective a₁ a₂ (congrArg Subtype.val h),
     fun ⟨_, hy⟩ => by
       simp only [keySet, Finset.mem_image, Finset.mem_univ, true_and] at hy
       rcases hy with ⟨t, rfl⟩
       exact ⟨t, rfl⟩⟩

private noncomputable def mergeOrder {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m) :
    Fin n ≃ Unit ⊕ Fin (2 * j) ⊕ Fin (n - 1 - 2 * j) :=
  let hcard : (keySet a₁ a₂).card = n := by rw [keySet_card]; omega
  ((keySet a₁ a₂).orderIsoOfFin hcard).toEquiv.trans (keyEquiv a₁ a₂).symm

private lemma mergeOrder_lt {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m)
    (x y : Fin n) :
    x < y ↔ keyT a₁ a₂ (mergeOrder hj a₁ a₂ x) < keyT a₁ a₂ (mergeOrder hj a₁ a₂ y) := by
  let hcard : (keySet a₁ a₂).card = n := by rw [keySet_card]; omega
  let o := (keySet a₁ a₂).orderIsoOfFin hcard
  have hkey : ∀ z : Fin n, keyT a₁ a₂ (mergeOrder hj a₁ a₂ z) = (o z : ℕ ×ₗ (ℕ ×ₗ ℕ)) := by
    intro z
    dsimp [mergeOrder]
    have hap : keyEquiv a₁ a₂ ((keyEquiv a₁ a₂).symm (o z)) = o z :=
      (keyEquiv a₁ a₂).apply_symm_apply (o z)
    exact congrArg Subtype.val hap
  rw [hkey x, hkey y]
  exact o.lt_iff_lt.symm

private lemma mergeOrder_le {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m)
    (x y : Fin n) :
    x ≤ y ↔ keyT a₁ a₂ (mergeOrder hj a₁ a₂ x) ≤ keyT a₁ a₂ (mergeOrder hj a₁ a₂ y) := by
  let hcard : (keySet a₁ a₂).card = n := by rw [keySet_card]; omega
  let o := (keySet a₁ a₂).orderIsoOfFin hcard
  have hkey : ∀ z : Fin n, keyT a₁ a₂ (mergeOrder hj a₁ a₂ z) = (o z : ℕ ×ₗ (ℕ ×ₗ ℕ)) := by
    intro z
    dsimp [mergeOrder]
    have hap : keyEquiv a₁ a₂ ((keyEquiv a₁ a₂).symm (o z)) = o z :=
      (keyEquiv a₁ a₂).apply_symm_apply (o z)
    exact congrArg Subtype.val hap
  rw [hkey x, hkey y]
  exact o.le_iff_le.symm

private lemma mergeOrder_unique {n j m : ℕ} (hj : 2 * j < n)
    (a₁ : Fin (2 * j) → Fin (m - 1)) (a₂ : Fin (n - 1 - 2 * j) → Fin m)
    (f : Fin n → Unit ⊕ Fin (2 * j) ⊕ Fin (n - 1 - 2 * j))
    (hf_sm : ∀ x y : Fin n, x < y → keyT a₁ a₂ (f x) < keyT a₁ a₂ (f y))
    (hf_surj : Function.Surjective f) :
    ∀ x : Fin n, mergeOrder hj a₁ a₂ x = f x := by
  let hcard : (keySet a₁ a₂).card = n := by rw [keySet_card]; omega
  let o := (keySet a₁ a₂).orderIsoOfFin hcard
  let o' : Fin n ≃o keySet a₁ a₂ :=
    StrictMono.orderIsoOfSurjective (fun x => keyEquiv a₁ a₂ (f x))
      (fun x y h => hf_sm x y h)
      (fun s => by
        rcases (keyEquiv a₁ a₂).surjective s with ⟨t, ht⟩
        rcases hf_surj t with ⟨x, rfl⟩
        exact ⟨x, ht⟩)
  have heq : o = o' := Subsingleton.elim o o'
  intro x
  have hx := congrArg (fun (e : Fin n ≃o keySet a₁ a₂) => e x) heq
  dsimp [mergeOrder]
  rw [show ((keySet a₁ a₂).orderIsoOfFin hcard) x = o x from rfl, hx]
  exact (keyEquiv a₁ a₂).symm_apply_apply (f x)

private lemma sj_zero_fiber_card {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj : 2 * j < n) :
    ((SJFinset n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0 ∧
      (p.1⁻¹ ⟨0, hn⟩ : ℕ) / 2 = j)).card =
      (SJFinset (2 * j) (m - 1)).card * (SJFinset (n - 1 - 2 * j) m).card := by
  let n₁ := 2 * j
  let n₂ := n - 1 - 2 * j
  let T := Unit ⊕ Fin n₁ ⊕ Fin n₂
  rw [← Finset.card_product]
  let merge : (Equiv.Perm (Fin n₁) × (Fin n₁ → Fin (m - 1))) ×
      (Equiv.Perm (Fin n₂) × (Fin n₂ → Fin m)) →
      Equiv.Perm (Fin n) × (Fin n → Fin m) := fun q =>
    let e := mergeOrder hj q.1.2 q.2.2
    ((posToT hj q.1.1 q.2.1).trans e.symm, fun x => valOfT hm q.1.2 q.2.2 (e x))
  refine (Finset.card_bij (fun q _ => merge q) ?_ ?_ ?_).symm
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_filter, SJFinset, Finset.mem_univ, true_and] at hq ⊢
    rcases hq with ⟨⟨hJn1, hmo1, hdes1⟩, ⟨hJn2, hmo2, hdes2⟩⟩
    let e := mergeOrder hj q.1.2 q.2.2
    have hkey_le : ∀ x y : Fin n, x ≤ y ↔ keyT q.1.2 q.2.2 (e x) ≤ keyT q.1.2 q.2.2 (e y) :=
      mergeOrder_le hj q.1.2 q.2.2
    have hkey_lt : ∀ x y : Fin n, x < y ↔ keyT q.1.2 q.2.2 (e x) < keyT q.1.2 q.2.2 (e y) :=
      mergeOrder_lt hj q.1.2 q.2.2
    have hinl_min : ∀ t : T, keyT q.1.2 q.2.2 (Sum.inl ()) ≤ keyT q.1.2 q.2.2 t := by
      intro t
      cases t with
      | inl _ => exact le_refl _
      | inr t' =>
        cases t' with
        | inl i₁ =>
          simp only [keyT, Prod.Lex.toLex_le_toLex]
          left; omega
        | inr i₂ =>
          simp only [keyT, Prod.Lex.toLex_le_toLex]
          by_cases hz : (q.2.2 i₂ : ℕ) = 0
          · right; refine ⟨hz.symm, ?_⟩
            left; omega
          · left; omega
    have he0 : e ⟨0, hn⟩ = Sum.inl () := by
      have h0_le : ⟨0, hn⟩ ≤ e.symm (Sum.inl ()) := Fin.le_def.mpr (Nat.zero_le _)
      have hk1 : keyT q.1.2 q.2.2 (e ⟨0, hn⟩) ≤ keyT q.1.2 q.2.2 (Sum.inl ()) := by
        have h1 := (hkey_le ⟨0, hn⟩ (e.symm (Sum.inl ()))).mp h0_le
        rwa [e.apply_symm_apply] at h1
      exact keyT_injective q.1.2 q.2.2 (le_antisymm hk1 (hinl_min (e ⟨0, hn⟩)))
    have hval_le : ∀ t₁ t₂ : T, keyT q.1.2 q.2.2 t₁ ≤ keyT q.1.2 q.2.2 t₂ →
        (valOfT hm q.1.2 q.2.2 t₁ : ℕ) ≤ (valOfT hm q.1.2 q.2.2 t₂ : ℕ) := by
      intro t₁ t₂ hle
      have h1 : ∀ t : T, (valOfT hm q.1.2 q.2.2 t : ℕ) = (ofLex (keyT q.1.2 q.2.2 t)).1 := by
        intro t
        cases t with
        | inl _ => rfl
        | inr t' => cases t' <;> rfl
      rw [h1 t₁, h1 t₂]
      rcases t₁ with _ | (i₁ | i₂) <;> rcases t₂ with _ | (i₁' | i₂') <;>
        simp only [keyT, ofLex_toLex, Prod.Lex.toLex_le_toLex] at hle ⊢ <;> try omega
    have hinv_eq : ∀ x : Fin n, ((posToT hj q.1.1 q.2.1).trans e.symm)⁻¹ x =
        (posToT hj q.1.1 q.2.1).symm (e x) := fun _ => rfl
    have hpos0 : (((posToT hj q.1.1 q.2.1).trans e.symm)⁻¹ ⟨0, hn⟩ : ℕ) = 2 * j := by
      rw [hinv_eq, he0]
      rfl
    have hfin1 : StrictMono (fun (i₁ : Fin n₁) => (e.symm (Sum.inr (Sum.inl i₁)) : ℕ)) := by
      intro i₁ i₁' hlt
      apply Fin.lt_def.mp
      rw [hkey_lt, e.apply_symm_apply, e.apply_symm_apply]
      simp only [keyT, Prod.Lex.toLex_lt_toLex]
      have hle := hmo1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨by omega, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; omega
    have hfin2 : StrictMono (fun (i₂ : Fin n₂) => (e.symm (Sum.inr (Sum.inr i₂)) : ℕ)) := by
      intro i₂ i₂' hlt
      apply Fin.lt_def.mp
      rw [hkey_lt, e.apply_symm_apply, e.apply_symm_apply]
      simp only [keyT, Prod.Lex.toLex_lt_toLex]
      have hle := hmo2 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨heq, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; exact hlt_a
    have hJn : IsJn ((posToT hj q.1.1 q.2.1).trans e.symm) := by
      refine isJn_of_split hn _ j hj hpos0 ?_ ?_
      · let f₁ : ℕ → ℕ := fun v =>
          if hv : v < n₁ then (e.symm (Sum.inr (Sum.inl ⟨v, hv⟩)) : ℕ) else 0
        have htake_eq : (((List.finRange n).map
            (fun (i : Fin n) => (((posToT hj q.1.1 q.2.1).trans e.symm) i : ℕ))).take (2 * j)) =
            ((List.finRange n₁).map (fun (k : Fin n₁) => (q.1.1 k : ℕ))).map f₁ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₁]; omega
          · intro k hk1 hk2
            simp only [List.length_take, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < 2 * j := by omega
            rw [List.getElem_take]
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Equiv.trans_apply,
              posToT, Equiv.coe_fn_mk, hk_lt, ↓reduceDIte, f₁]
            have hq_lt : (q.1.1 ⟨k, hk_lt⟩ : ℕ) < n₁ := (q.1.1 ⟨k, hk_lt⟩).isLt
            rw [dif_pos hq_lt]
        rw [htake_eq, isJacobiList_map_iff]
        · exact hJn1
        · intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (q.1.1 ka : ℕ) < n₁ := (q.1.1 ka).isLt
          have hb_lt : (q.1.1 kb : ℕ) < n₁ := (q.1.1 kb).isLt
          simp only [f₁, dif_pos ha_lt, dif_pos hb_lt]
          exact hfin1 (Fin.lt_def.mpr hab)
      · let f₂ : ℕ → ℕ := fun v =>
          if hv : v < n₂ then (e.symm (Sum.inr (Sum.inr ⟨v, hv⟩)) : ℕ) else 0
        have hdrop_eq : (((List.finRange n).map
            (fun (i : Fin n) => (((posToT hj q.1.1 q.2.1).trans e.symm) i : ℕ))).drop (2 * j + 1)) =
            ((List.finRange n₂).map (fun (k : Fin n₂) => (q.2.1 k : ℕ))).map f₂ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₂]; omega
          · intro k hk1 hk2
            simp only [List.length_drop, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < n - 1 - 2 * j := by omega
            rw [List.getElem_drop]
            have hn1 : ¬ (2 * j + 1 + k < 2 * j) := by omega
            have hn2 : ¬ (2 * j + 1 + k = 2 * j) := by omega
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Equiv.trans_apply,
              posToT, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte, f₂]
            have hidx : (⟨2 * j + 1 + k - (2 * j + 1), by omega⟩ : Fin n₂) = ⟨k, hk_lt⟩ := by
              ext; dsimp; omega
            rw [hidx, dif_pos (q.2.1 ⟨k, hk_lt⟩).isLt]
        rw [hdrop_eq, isJacobiList_map_iff]
        · exact hJn2
        · intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (q.2.1 ka : ℕ) < n₂ := (q.2.1 ka).isLt
          have hb_lt : (q.2.1 kb : ℕ) < n₂ := (q.2.1 kb).isLt
          simp only [f₂, dif_pos ha_lt, dif_pos hb_lt]
          exact hfin2 (Fin.lt_def.mpr hab)
    refine ⟨⟨hJn, ?_, ?_⟩, ?_, ?_⟩
    · intro x y hxy
      exact Fin.le_def.mpr (hval_le (e x) (e y) ((hkey_le x y).mp hxy))
    · intro x hx hlt
      let y : Fin n := ⟨(x : ℕ) + 1, hx⟩
      have hxy : x < y := Fin.lt_def.mpr (by dsimp [y]; omega)
      have hkey_xy : keyT q.1.2 q.2.2 (e x) < keyT q.1.2 q.2.2 (e y) := (hkey_lt x y).mp hxy
      have hle_a : valOfT hm q.1.2 q.2.2 (e x) ≤ valOfT hm q.1.2 q.2.2 (e y) :=
        Fin.le_def.mpr (hval_le (e x) (e y) (le_of_lt hkey_xy))
      refine lt_of_le_of_ne hle_a ?_
      intro heq_val
      change valOfT hm q.1.2 q.2.2 (e x) = valOfT hm q.1.2 q.2.2 (e y) at heq_val
      have hinv_lt : (posToT hj q.1.1 q.2.1).symm (e y) < (posToT hj q.1.1 q.2.1).symm (e x) := hlt
      cases hex : e x with
      | inl ux =>
        cases hey : e y with
        | inl uy =>
          rw [hex, hey] at hkey_xy
          exact lt_irrefl _ hkey_xy
        | inr ty =>
          cases ty with
          | inl i₁' =>
            have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
            rw [hex, hey] at hce
            simp [valOfT] at hce
          | inr i₂' =>
            rw [hex, hey] at hinv_lt
            have hv := Fin.lt_def.mp hinv_lt
            dsimp [posToT] at hv
            omega
      | inr tx =>
        cases tx with
        | inl i₁ =>
          cases hey : e y with
          | inl uy =>
            rw [hex, hey] at hkey_xy
            simp [keyT, Prod.Lex.toLex_lt_toLex] at hkey_xy
          | inr ty =>
            cases ty with
            | inl i₁' =>
              rw [hex, hey] at hkey_xy hinv_lt
              have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
              rw [hex, hey] at hce
              simp only [valOfT] at hce
              simp only [keyT, Prod.Lex.toLex_lt_toLex] at hkey_xy
              rcases hkey_xy with h1 | ⟨_, h2⟩
              · omega
              · rcases h2 with h2' | ⟨_, hi_lt⟩
                · omega
                · have hi_succ : (i₁' : ℕ) = (i₁ : ℕ) + 1 := by
                    by_contra hne
                    have hmid_lt : (i₁ : ℕ) + 1 < (i₁' : ℕ) := by omega
                    let i_mid : Fin n₁ := ⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩
                    have hle_mid1 := hmo1 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i₁ ≤ i_mid)
                    have hle_mid2 := hmo1 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i_mid ≤ i₁')
                    have hmid_eq : (q.1.2 i₁ : ℕ) = (q.1.2 i_mid : ℕ) := by
                      have : (q.1.2 i₁ : ℕ) ≤ (q.1.2 i_mid : ℕ) := hle_mid1
                      have : (q.1.2 i_mid : ℕ) ≤ (q.1.2 i₁' : ℕ) := hle_mid2
                      omega
                    have hk1 : keyT q.1.2 q.2.2 (e x) < keyT q.1.2 q.2.2 (Sum.inr (Sum.inl i_mid)) := by
                      rw [hex]
                      simp only [keyT, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨by omega, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    have hk2 : keyT q.1.2 q.2.2 (Sum.inr (Sum.inl i_mid)) < keyT q.1.2 q.2.2 (e y) := by
                      rw [hey]
                      simp only [keyT, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨by omega, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    rw [← e.apply_symm_apply (Sum.inr (Sum.inl i_mid))] at hk1 hk2
                    have h1v := Fin.lt_def.mp ((hkey_lt x _).mpr hk1)
                    have h2v := Fin.lt_def.mp ((hkey_lt _ y).mpr hk2)
                    dsimp [y] at h2v
                    omega
                  have hlt_inv1 : q.1.1⁻¹ ⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩ < q.1.1⁻¹ i₁ := by
                    have hidx_i : (⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩ : Fin n₁) = i₁' :=
                      Fin.ext hi_succ.symm
                    rw [hidx_i]
                    have hv := Fin.lt_def.mp hinv_lt
                    dsimp [posToT] at hv
                    exact Fin.lt_def.mpr hv
                  have hdes_i := hdes1 i₁ (by have := i₁'.isLt; omega) hlt_inv1
                  have hidx_i : (⟨(i₁ : ℕ) + 1, by have := i₁'.isLt; omega⟩ : Fin n₁) = i₁' :=
                    Fin.ext hi_succ.symm
                  rw [hidx_i] at hdes_i
                  have hdes_v := Fin.lt_def.mp hdes_i
                  omega
            | inr i₂' =>
              rw [hex, hey] at hinv_lt
              have hv := Fin.lt_def.mp hinv_lt
              dsimp [posToT] at hv
              have := (q.1.1.symm i₁).isLt
              omega
        | inr i₂ =>
          cases hey : e y with
          | inl uy =>
            rw [hex, hey] at hkey_xy
            simp [keyT, Prod.Lex.toLex_lt_toLex] at hkey_xy
          | inr ty =>
            cases ty with
            | inl i₁' =>
              rw [hex, hey] at hkey_xy
              simp only [keyT, Prod.Lex.toLex_lt_toLex] at hkey_xy
              have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
              rw [hex, hey] at hce
              simp only [valOfT] at hce
              rcases hkey_xy with h1 | ⟨_, h2⟩
              · omega
              · rcases h2 with h2' | ⟨_, _⟩ <;> omega
            | inr i₂' =>
              rw [hex, hey] at hkey_xy hinv_lt
              have hce := congrArg (fun (v : Fin m) => (v : ℕ)) heq_val
              rw [hex, hey] at hce
              simp only [valOfT] at hce
              simp only [keyT, Prod.Lex.toLex_lt_toLex] at hkey_xy
              rcases hkey_xy with h1 | ⟨_, h2⟩
              · exact absurd hce (ne_of_lt (Fin.lt_def.mpr h1))
              · rcases h2 with h2' | ⟨_, hi_lt⟩
                · omega
                · have hi_succ : (i₂' : ℕ) = (i₂ : ℕ) + 1 := by
                    by_contra hne
                    have hmid_lt : (i₂ : ℕ) + 1 < (i₂' : ℕ) := by omega
                    let i_mid : Fin n₂ := ⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩
                    have hle_mid1 := hmo2 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i₂ ≤ i_mid)
                    have hle_mid2 := hmo2 (Fin.le_def.mpr (by dsimp [i_mid]; omega) : i_mid ≤ i₂')
                    have hmid_eq : (q.2.2 i₂ : ℕ) = (q.2.2 i_mid : ℕ) := by
                      have : (q.2.2 i₂ : ℕ) ≤ (q.2.2 i_mid : ℕ) := hle_mid1
                      have : (q.2.2 i_mid : ℕ) ≤ (q.2.2 i₂' : ℕ) := hle_mid2
                      have : (q.2.2 i₂ : ℕ) = (q.2.2 i₂' : ℕ) := hce
                      omega
                    have hk1 : keyT q.1.2 q.2.2 (e x) < keyT q.1.2 q.2.2 (Sum.inr (Sum.inr i_mid)) := by
                      rw [hex]
                      simp only [keyT, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨hmid_eq, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    have hk2 : keyT q.1.2 q.2.2 (Sum.inr (Sum.inr i_mid)) < keyT q.1.2 q.2.2 (e y) := by
                      rw [hey]
                      simp only [keyT, Prod.Lex.toLex_lt_toLex]
                      right; refine ⟨by rw [← hmid_eq]; exact hce, ?_⟩
                      right; exact ⟨trivial, by dsimp [i_mid]; omega⟩
                    rw [← e.apply_symm_apply (Sum.inr (Sum.inr i_mid))] at hk1 hk2
                    have h1v := Fin.lt_def.mp ((hkey_lt x _).mpr hk1)
                    have h2v := Fin.lt_def.mp ((hkey_lt _ y).mpr hk2)
                    dsimp [y] at h2v
                    omega
                  have hlt_inv2 : q.2.1⁻¹ ⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩ < q.2.1⁻¹ i₂ := by
                    have hidx_i : (⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩ : Fin n₂) = i₂' :=
                      Fin.ext hi_succ.symm
                    rw [hidx_i]
                    have hv := Fin.lt_def.mp hinv_lt
                    dsimp [posToT] at hv
                    simp only [Equiv.Perm.inv_def] at hv ⊢
                    exact Fin.lt_def.mpr (by omega)
                  have hdes_i := hdes2 i₂ (by have := i₂'.isLt; omega) hlt_inv2
                  have hidx_i : (⟨(i₂ : ℕ) + 1, by have := i₂'.isLt; omega⟩ : Fin n₂) = i₂' :=
                    Fin.ext hi_succ.symm
                  rw [hidx_i] at hdes_i
                  exact lt_irrefl _ (lt_of_lt_of_eq hdes_i (Fin.ext hce.symm))
    · dsimp [merge]
      rw [he0]
      rfl
    · dsimp [merge]
      rw [he0]
      dsimp [posToT]
      omega
  · intro q₁ hq₁ q₂ hq₂ h
    simp only [Finset.mem_product, Finset.mem_filter, SJFinset, Finset.mem_univ, true_and] at hq₁ hq₂
    let e₁ := mergeOrder hj q₁.1.2 q₁.2.2
    let e₂ := mergeOrder hj q₂.1.2 q₂.2.2
    have hγ : ((posToT hj q₁.1.1 q₁.2.1).trans e₁.symm) =
        ((posToT hj q₂.1.1 q₂.2.1).trans e₂.symm) := by
      exact congrArg Prod.fst h
    have ha : (fun (x : Fin n) => valOfT hm q₁.1.2 q₁.2.2 (e₁ x)) =
        (fun (x : Fin n) => valOfT hm q₂.1.2 q₂.2.2 (e₂ x)) := by
      exact congrArg Prod.snd h
    let f₁ : Fin n₁ → Fin n := fun i₁ => e₁.symm (Sum.inr (Sum.inl i₁))
    let f₁' : Fin n₁ → Fin n := fun i₁ => e₂.symm (Sum.inr (Sum.inl i₁))
    have hf1_sm : StrictMono f₁ := by
      intro i₁ i₁' hlt
      rw [mergeOrder_lt hj q₁.1.2 q₁.2.2]
      change keyT q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inl i₁)))) <
        keyT q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inl i₁'))))
      rw [e₁.apply_symm_apply, e₁.apply_symm_apply]
      simp only [keyT, Prod.Lex.toLex_lt_toLex]
      have hle := hq₁.1.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨by omega, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; omega
    have hf1'_sm : StrictMono f₁' := by
      intro i₁ i₁' hlt
      rw [mergeOrder_lt hj q₂.1.2 q₂.2.2]
      change keyT q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inl i₁)))) <
        keyT q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inl i₁'))))
      rw [e₂.apply_symm_apply, e₂.apply_symm_apply]
      simp only [keyT, Prod.Lex.toLex_lt_toLex]
      have hle := hq₂.1.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨by omega, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; omega
    let S₁ : Finset (Fin n) := (Finset.univ : Finset (Fin n₁)).image f₁
    have hS1_eq : S₁ = (Finset.univ : Finset (Fin n₁)).image f₁' := by
      ext x
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i₁, rfl⟩
        let k := q₁.1.1.symm i₁
        have hk : (k : ℕ) < 2 * j := k.isLt
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, posToT, Equiv.coe_fn_mk, hk, ↓reduceDIte] at hγk
        have hk_eq : (⟨(k : ℕ), hk⟩ : Fin n₁) = k := rfl
        rw [hk_eq] at hγk
        dsimp [k] at hγk
        rw [Equiv.apply_symm_apply] at hγk
        exact ⟨q₂.1.1 ⟨(q₁.1.1.symm i₁).val, hk⟩, hγk.symm⟩
      · rintro ⟨i₁, rfl⟩
        let k := q₂.1.1.symm i₁
        have hk : (k : ℕ) < 2 * j := k.isLt
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, posToT, Equiv.coe_fn_mk, hk, ↓reduceDIte] at hγk
        have hk_eq : (⟨(k : ℕ), hk⟩ : Fin n₁) = k := rfl
        rw [hk_eq] at hγk
        dsimp [k] at hγk
        rw [Equiv.apply_symm_apply] at hγk
        exact ⟨q₁.1.1 ⟨(q₂.1.1.symm i₁).val, hk⟩, hγk⟩
    let o₁ : Fin n₁ ≃o S₁ := hf1_sm.orderIsoOfSurjective
      (fun i₁ => ⟨f₁ i₁, by simp [S₁]⟩)
      (by rintro ⟨x, hx⟩; simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₁, rfl⟩; exact ⟨i₁, rfl⟩)
    let o₁' : Fin n₁ ≃o S₁ := hf1'_sm.orderIsoOfSurjective
      (fun i₁ => ⟨f₁' i₁, by rw [hS1_eq]; simp⟩)
      (by rintro ⟨x, hx⟩; rw [hS1_eq] at hx; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₁, rfl⟩; exact ⟨i₁, rfl⟩)
    have ho1 : o₁ = o₁' := Subsingleton.elim o₁ o₁'
    have hf1_eq : ∀ i₁ : Fin n₁, f₁ i₁ = f₁' i₁ := fun i₁ => congrArg Subtype.val (congrArg (fun (o : Fin n₁ ≃o S₁) => o i₁) ho1)
    have hq11 : q₁.1.1 = q₂.1.1 := by
      ext k
      have hk : (k : ℕ) < 2 * j := k.isLt
      have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨k.val, by omega⟩) hγ
      simp only [Equiv.trans_apply, posToT, Equiv.coe_fn_mk, hk, ↓reduceDIte] at hγk
      change f₁ (q₁.1.1 k) = f₁' (q₂.1.1 k) at hγk
      rw [← hf1_eq (q₂.1.1 k)] at hγk
      exact Fin.val_eq_of_eq (hf1_sm.injective hγk)
    have hq12 : q₁.1.2 = q₂.1.2 := by
      funext i₁
      have hax := congrFun ha (f₁ i₁)
      have he1 : e₁ (f₁ i₁) = Sum.inr (Sum.inl i₁) := e₁.apply_symm_apply _
      have he2 : e₂ (f₁ i₁) = Sum.inr (Sum.inl i₁) := by rw [hf1_eq i₁]; exact e₂.apply_symm_apply _
      rw [he1, he2] at hax
      simp only [valOfT] at hax
      have hv := congrArg Fin.val hax
      dsimp at hv
      exact Fin.ext (by omega)
    let f₂ : Fin n₂ → Fin n := fun i₂ => e₁.symm (Sum.inr (Sum.inr i₂))
    let f₂' : Fin n₂ → Fin n := fun i₂ => e₂.symm (Sum.inr (Sum.inr i₂))
    have hf2_sm : StrictMono f₂ := by
      intro i₂ i₂' hlt
      rw [mergeOrder_lt hj q₁.1.2 q₁.2.2]
      change keyT q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inr i₂)))) <
        keyT q₁.1.2 q₁.2.2 (e₁ (e₁.symm (Sum.inr (Sum.inr i₂'))))
      rw [e₁.apply_symm_apply, e₁.apply_symm_apply]
      simp only [keyT, Prod.Lex.toLex_lt_toLex]
      have hle := hq₁.2.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨heq, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; exact hlt_a
    have hf2'_sm : StrictMono f₂' := by
      intro i₂ i₂' hlt
      rw [mergeOrder_lt hj q₂.1.2 q₂.2.2]
      change keyT q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inr i₂)))) <
        keyT q₂.1.2 q₂.2.2 (e₂ (e₂.symm (Sum.inr (Sum.inr i₂'))))
      rw [e₂.apply_symm_apply, e₂.apply_symm_apply]
      simp only [keyT, Prod.Lex.toLex_lt_toLex]
      have hle := hq₂.2.2.1 (le_of_lt hlt)
      rcases eq_or_lt_of_le (Fin.le_def.mp hle) with heq | hlt_a
      · right; refine ⟨heq, ?_⟩
        right; exact ⟨trivial, Fin.lt_def.mp hlt⟩
      · left; exact hlt_a
    let S₂ : Finset (Fin n) := (Finset.univ : Finset (Fin n₂)).image f₂
    have hS2_eq : S₂ = (Finset.univ : Finset (Fin n₂)).image f₂' := by
      ext x
      simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i₂, rfl⟩
        let k := q₁.2.1.symm i₂
        have hk := k.isLt
        have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
        have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨2 * j + 1 + k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, posToT, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte] at hγk
        have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin n₂) = k := by
          ext; dsimp; omega
        rw [hidx, Equiv.apply_symm_apply] at hγk
        exact ⟨q₂.2.1 k, hγk.symm⟩
      · rintro ⟨i₂, rfl⟩
        let k := q₂.2.1.symm i₂
        have hk := k.isLt
        have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
        have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
        have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨2 * j + 1 + k.val, by omega⟩) hγ
        simp only [Equiv.trans_apply, posToT, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte] at hγk
        have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin n₂) = k := by
          ext; dsimp; omega
        rw [hidx, Equiv.apply_symm_apply] at hγk
        exact ⟨q₁.2.1 k, hγk⟩
    let o₂ : Fin n₂ ≃o S₂ := hf2_sm.orderIsoOfSurjective
      (fun i₂ => ⟨f₂ i₂, by simp [S₂]⟩)
      (by rintro ⟨x, hx⟩; simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₂, rfl⟩; exact ⟨i₂, rfl⟩)
    let o₂' : Fin n₂ ≃o S₂ := hf2'_sm.orderIsoOfSurjective
      (fun i₂ => ⟨f₂' i₂, by rw [hS2_eq]; simp⟩)
      (by rintro ⟨x, hx⟩; rw [hS2_eq] at hx; simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx; rcases hx with ⟨i₂, rfl⟩; exact ⟨i₂, rfl⟩)
    have ho2 : o₂ = o₂' := Subsingleton.elim o₂ o₂'
    have hf2_eq : ∀ i₂ : Fin n₂, f₂ i₂ = f₂' i₂ := fun i₂ => congrArg Subtype.val (congrArg (fun (o : Fin n₂ ≃o S₂) => o i₂) ho2)
    have hq21 : q₁.2.1 = q₂.2.1 := by
      ext k
      have hk := k.isLt
      have hn1 : ¬ (2 * j + 1 + (k : ℕ) < 2 * j) := by omega
      have hn2 : ¬ (2 * j + 1 + (k : ℕ) = 2 * j) := by omega
      have hγk := congrArg (fun (σ : Equiv.Perm (Fin n)) => σ ⟨2 * j + 1 + k.val, by omega⟩) hγ
      simp only [Equiv.trans_apply, posToT, Equiv.coe_fn_mk, hn1, hn2, ↓reduceDIte] at hγk
      have hidx : (⟨2 * j + 1 + (k : ℕ) - (2 * j + 1), by omega⟩ : Fin n₂) = k := by
        ext; dsimp; omega
      rw [hidx] at hγk
      change f₂ (q₁.2.1 k) = f₂' (q₂.2.1 k) at hγk
      rw [← hf2_eq (q₂.2.1 k)] at hγk
      exact Fin.val_eq_of_eq (hf2_sm.injective hγk)
    have hq22 : q₁.2.2 = q₂.2.2 := by
      funext i₂
      have hax := congrFun ha (f₂ i₂)
      have he1 : e₁ (f₂ i₂) = Sum.inr (Sum.inr i₂) := e₁.apply_symm_apply _
      have he2 : e₂ (f₂ i₂) = Sum.inr (Sum.inr i₂) := by rw [hf2_eq i₂]; exact e₂.apply_symm_apply _
      rw [he1, he2] at hax
      simp only [valOfT] at hax
      exact hax
    ext1 <;> ext1
    · exact hq11
    · exact hq12
    · exact hq21
    · exact hq22
  · intro p hp
    simp only [Finset.mem_filter, SJFinset, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨⟨hJn, hmo, hdes⟩, ha0, hdiv⟩
    have hsplit := isJn_split hn p.1 hJn
    have hpos : (p.1⁻¹ ⟨0, hn⟩ : ℕ) = 2 * j := by
      rcases hsplit.1 with ⟨r, hr⟩
      omega
    let S₁ : Finset (Fin n) := (Finset.univ : Finset (Fin n₁)).image (fun k => p.1 ⟨k.val, by have := k.isLt; omega⟩)
    have hS1_card : S₁.card = n₁ := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro k₁ k₂ h
        have hv := congrArg Fin.val (p.1.injective h)
        exact Fin.ext hv
    let e₁ : Fin n₁ ≃o S₁ := S₁.orderIsoOfFin hS1_card
    let S₂ : Finset (Fin n) := (Finset.univ : Finset (Fin n₂)).image (fun k => p.1 ⟨2 * j + 1 + k.val, by have := k.isLt; omega⟩)
    have hS2_card : S₂.card = n₂ := by
      rw [Finset.card_image_of_injective]
      · exact Finset.card_fin _
      · intro k₁ k₂ h
        have hv := congrArg Fin.val (p.1.injective h)
        dsimp at hv
        exact Fin.ext (by omega)
    let e₂ : Fin n₂ ≃o S₂ := S₂.orderIsoOfFin hS2_card
    let γ₁ : Equiv.Perm (Fin n₁) :=
      { toFun := fun k => e₁.symm ⟨p.1 ⟨k.val, by have := k.isLt; omega⟩, by simp [S₁]⟩
        invFun := fun i₁ => ⟨(p.1⁻¹ (e₁ i₁).1 : ℕ), by
          have hmem := (e₁ i₁).2
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          rw [← hk, perm_inv_apply]
          exact k.isLt⟩
        left_inv := fun k => by
          simp only [OrderIso.apply_symm_apply]
          ext; dsimp; rw [Equiv.symm_apply_apply]
        right_inv := fun i₁ => by
          simp only [Fin.eta, perm_apply_inv, Subtype.coe_eta]
          exact e₁.symm_apply_apply i₁ }
    let γ₂ : Equiv.Perm (Fin n₂) :=
      { toFun := fun k => e₂.symm ⟨p.1 ⟨2 * j + 1 + k.val, by have := k.isLt; omega⟩, by simp [S₂]⟩
        invFun := fun i₂ => ⟨(p.1⁻¹ (e₂ i₂).1 : ℕ) - (2 * j + 1), by
          have hmem := (e₂ i₂).2
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          rw [← hk, perm_inv_apply]
          have := k.isLt
          dsimp
          omega⟩
        left_inv := fun k => by
          have hk := k.isLt
          simp only [OrderIso.apply_symm_apply]
          ext; dsimp; rw [Equiv.symm_apply_apply]; dsimp; omega
        right_inv := fun i₂ => by
          have hmem := (e₂ i₂).2
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨k, hk⟩
          have hinv_ge : 2 * j + 1 ≤ (p.1⁻¹ (e₂ i₂).1 : ℕ) := by
            rw [← hk, perm_inv_apply]; dsimp; omega
          have hidx : (⟨2 * j + 1 + ((p.1⁻¹ (e₂ i₂).1 : ℕ) - (2 * j + 1)), by have := (p.1⁻¹ (e₂ i₂).1).isLt; omega⟩ : Fin n) =
              p.1⁻¹ (e₂ i₂).1 := by
            apply Fin.ext; dsimp; exact Nat.add_sub_cancel' hinv_ge
          simp only [hidx, perm_apply_inv, Subtype.coe_eta, e₂.symm_apply_apply] }
    have ha_pos_S1 : ∀ (i₁ : Fin n₁), 0 < (p.2 (e₁ i₁).1 : ℕ) := by
      intro i₁
      by_contra hz
      have hz0 : (p.2 (e₁ i₁).1 : ℕ) = 0 := by omega
      have hmem := (e₁ i₁).2
      simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨k, hk⟩
      have hne0 : (e₁ i₁).1 ≠ ⟨0, hn⟩ := by
        intro heq
        have hinv := congrArg (fun x => p.1⁻¹ x) (hk.trans heq)
        rw [perm_inv_apply] at hinv
        have hv := congrArg Fin.val hinv
        rw [hpos] at hv
        have := k.isLt
        dsimp [n₁] at this hv
        omega
      have hlt0 : ⟨0, hn⟩ < (e₁ i₁).1 := Fin.lt_def.mpr (by
        have := Fin.val_ne_of_ne hne0
        dsimp at this ⊢
        omega)
      have heq0 : p.2 ⟨0, hn⟩ = p.2 (e₁ i₁).1 := Fin.ext (ha0.trans hz0.symm)
      have hinv_lt := sj_mono_inv hmo hdes hlt0 heq0
      have hinv_v := Fin.lt_def.mp hinv_lt
      rw [← hk, perm_inv_apply, hpos] at hinv_v
      have := k.isLt
      dsimp [n₁] at this hinv_v
      omega
    let a₁ : Fin n₁ → Fin (m - 1) := fun i₁ =>
      ⟨(p.2 (e₁ i₁).1 : ℕ) - 1, by have := (p.2 (e₁ i₁).1).isLt; have := ha_pos_S1 i₁; omega⟩
    let a₂ : Fin n₂ → Fin m := fun i₂ => p.2 (e₂ i₂).1
    have hq1_mem : (γ₁, a₁) ∈ SJFinset n₁ (m - 1) := by
      simp only [SJFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · let g₁ : ℕ → ℕ := fun v => if hv : v < n₁ then (e₁ ⟨v, hv⟩).1.val else 0
        have htake_eq : (((List.finRange n).map fun (i : Fin n) => (p.1 i : ℕ)).take (2 * j)) =
            ((List.finRange n₁).map fun (k : Fin n₁) => (γ₁ k : ℕ)).map g₁ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₁]; omega
          · intro k hk1 hk2
            simp only [List.length_take, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < n₁ := by dsimp [n₁]; omega
            rw [List.getElem_take]
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, g₁]
            have hγ_lt : (γ₁ ⟨k, hk_lt⟩ : ℕ) < n₁ := (γ₁ _).isLt
            rw [dif_pos hγ_lt]
            dsimp [γ₁]
            simp
        have hg1_sm : ∀ a ∈ (List.finRange n₁).map (fun (k : Fin n₁) => (γ₁ k : ℕ)),
            ∀ b ∈ (List.finRange n₁).map (fun (k : Fin n₁) => (γ₁ k : ℕ)),
            a < b → g₁ a < g₁ b := by
          intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (γ₁ ka : ℕ) < n₁ := (γ₁ ka).isLt
          have hb_lt : (γ₁ kb : ℕ) < n₁ := (γ₁ kb).isLt
          simp only [g₁, dif_pos ha_lt, dif_pos hb_lt]
          exact Fin.lt_def.mp (e₁.strictMono (Fin.lt_def.mpr hab))
        change IsJacobiList ((List.finRange n₁).map fun (k : Fin n₁) => (γ₁ k : ℕ))
        rw [← isJacobiList_map_iff g₁ _ hg1_sm, ← htake_eq, ← hpos]
        exact hsplit.2.1
      · intro i₁ i₁' hle
        exact Fin.le_def.mpr (Nat.sub_le_sub_right (hmo (e₁.monotone hle)) 1)
      · intro i₁ hi₁ hlt
        let i₁' : Fin n₁ := ⟨(i₁ : ℕ) + 1, hi₁⟩
        have hlt_e : (e₁ i₁).1 < (e₁ i₁').1 := e₁.strictMono (Fin.lt_def.mpr (by dsimp [i₁']; omega))
        have hlt_inv : p.1⁻¹ (e₁ i₁').1 < p.1⁻¹ (e₁ i₁).1 := by
          have hv := Fin.lt_def.mp hlt
          change (γ₁⁻¹ ⟨(i₁ : ℕ) + 1, hi₁⟩ : ℕ) < (γ₁⁻¹ i₁ : ℕ) at hv
          have hmem1 := (e₁ i₁).2
          have hmem2 := (e₁ i₁').2
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem1 hmem2
          rcases hmem1 with ⟨k₁, hk₁⟩
          rcases hmem2 with ⟨k₂, hk₂⟩
          change (p.1⁻¹ (e₁ i₁').1 : ℕ) < (p.1⁻¹ (e₁ i₁).1 : ℕ) at hv
          exact Fin.lt_def.mpr hv
        have hne_a : p.2 (e₁ i₁).1 ≠ p.2 (e₁ i₁').1 := by
          intro heq
          exact lt_asymm hlt_inv (sj_mono_inv hmo hdes hlt_e heq)
        have hle_a : p.2 (e₁ i₁).1 ≤ p.2 (e₁ i₁').1 := hmo (le_of_lt hlt_e)
        have hlt_a : (p.2 (e₁ i₁).1 : ℕ) < (p.2 (e₁ i₁').1 : ℕ) :=
          Fin.lt_def.mp (lt_of_le_of_ne hle_a hne_a)
        apply Fin.lt_def.mpr
        change (p.2 (e₁ i₁).1 : ℕ) - 1 < (p.2 (e₁ i₁').1 : ℕ) - 1
        have hp1 := ha_pos_S1 i₁
        have hp2 := ha_pos_S1 i₁'
        omega
    have hq2_mem : (γ₂, a₂) ∈ SJFinset n₂ m := by
      simp only [SJFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · let g₂ : ℕ → ℕ := fun v => if hv : v < n₂ then (e₂ ⟨v, hv⟩).1.val else 0
        have hdrop_eq : (((List.finRange n).map fun (i : Fin n) => (p.1 i : ℕ)).drop (2 * j + 1)) =
            ((List.finRange n₂).map fun (k : Fin n₂) => (γ₂ k : ℕ)).map g₂ := by
          refine List.ext_getElem ?_ ?_
          · simp [n₂]; omega
          · intro k hk1 hk2
            simp only [List.length_drop, List.length_map, List.length_finRange] at hk1
            have hk_lt : k < n₂ := by dsimp [n₂]; omega
            rw [List.getElem_drop]
            simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, g₂]
            have hγ_lt : (γ₂ ⟨k, hk_lt⟩ : ℕ) < n₂ := (γ₂ _).isLt
            rw [dif_pos hγ_lt]
            dsimp [γ₂]
            simp
        have hg2_sm : ∀ a ∈ (List.finRange n₂).map (fun (k : Fin n₂) => (γ₂ k : ℕ)),
            ∀ b ∈ (List.finRange n₂).map (fun (k : Fin n₂) => (γ₂ k : ℕ)),
            a < b → g₂ a < g₂ b := by
          intro a ha b hb hab
          simp only [List.mem_map, List.mem_finRange, true_and] at ha hb
          rcases ha with ⟨ka, rfl⟩
          rcases hb with ⟨kb, rfl⟩
          have ha_lt : (γ₂ ka : ℕ) < n₂ := (γ₂ ka).isLt
          have hb_lt : (γ₂ kb : ℕ) < n₂ := (γ₂ kb).isLt
          simp only [g₂, dif_pos ha_lt, dif_pos hb_lt]
          exact Fin.lt_def.mp (e₂.strictMono (Fin.lt_def.mpr hab))
        change IsJacobiList ((List.finRange n₂).map fun (k : Fin n₂) => (γ₂ k : ℕ))
        rw [← isJacobiList_map_iff g₂ _ hg2_sm, ← hdrop_eq, ← hpos]
        exact hsplit.2.2
      · intro i₂ i₂' hle
        exact hmo (e₂.monotone hle)
      · intro i₂ hi₂ hlt
        let i₂' : Fin n₂ := ⟨(i₂ : ℕ) + 1, hi₂⟩
        have hlt_e : (e₂ i₂).1 < (e₂ i₂').1 := e₂.strictMono (Fin.lt_def.mpr (by dsimp [i₂']; omega))
        have hlt_inv : p.1⁻¹ (e₂ i₂').1 < p.1⁻¹ (e₂ i₂).1 := by
          have hv := Fin.lt_def.mp hlt
          change (γ₂⁻¹ ⟨(i₂ : ℕ) + 1, hi₂⟩ : ℕ) < (γ₂⁻¹ i₂ : ℕ) at hv
          have hmem1 := (e₂ i₂).2
          have hmem2 := (e₂ i₂').2
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem1 hmem2
          rcases hmem1 with ⟨k₁, hk₁⟩
          rcases hmem2 with ⟨k₂, hk₂⟩
          have h1v : 2 * j + 1 ≤ (p.1⁻¹ (e₂ i₂).1 : ℕ) := by
            rw [← hk₁, perm_inv_apply]; dsimp; omega
          have h2v : 2 * j + 1 ≤ (p.1⁻¹ (e₂ i₂').1 : ℕ) := by
            rw [← hk₂, perm_inv_apply]; dsimp; omega
          change (p.1⁻¹ (e₂ i₂').1 : ℕ) - (2 * j + 1) < (p.1⁻¹ (e₂ i₂).1 : ℕ) - (2 * j + 1) at hv
          exact Fin.lt_def.mpr (by omega)
        have hne_a : p.2 (e₂ i₂).1 ≠ p.2 (e₂ i₂').1 := by
          intro heq
          exact lt_asymm hlt_inv (sj_mono_inv hmo hdes hlt_e heq)
        exact lt_of_le_of_ne (hmo (le_of_lt hlt_e)) hne_a
    refine ⟨((γ₁, a₁), (γ₂, a₂)), Finset.mem_product.mpr ⟨hq1_mem, hq2_mem⟩, ?_⟩
    let f : Fin n → T := fun x =>
      if h0 : (x : ℕ) = 0 then Sum.inl ()
      else if h1 : (p.1⁻¹ x : ℕ) < n₁ then
        Sum.inr (Sum.inl (e₁.symm ⟨x, by
          simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(p.1⁻¹ x : ℕ), h1⟩, by simp⟩⟩))
      else
        Sum.inr (Sum.inr (e₂.symm ⟨x, by
          have hx_ne : x ≠ ⟨0, hn⟩ := fun heq => h0 (congrArg Fin.val heq)
          have hinv_ne : (p.1⁻¹ x : ℕ) ≠ 2 * j := by
            intro heq
            have hinv_eq : p.1⁻¹ x = p.1⁻¹ ⟨0, hn⟩ := Fin.ext (heq.trans hpos.symm)
            exact hx_ne (p.1⁻¹.injective hinv_eq)
          have hx_lt := (p.1⁻¹ x).isLt
          dsimp [n₁] at h1
          simp only [Equiv.Perm.inv_def] at h1 hx_lt hinv_ne hpos ⊢
          simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨⟨(p.1.symm x : ℕ) - (2 * j + 1), by dsimp [n₂]; omega⟩, by
            have hidx : (⟨2 * j + 1 + ((p.1.symm x : ℕ) - (2 * j + 1)), by omega⟩ : Fin n) = p.1.symm x := by
              apply Fin.ext; dsimp; omega
            rw [hidx, Equiv.apply_symm_apply]⟩⟩))
    have hf_val : ∀ x : Fin n, valOfT hm a₁ a₂ (f x) = p.2 x := by
      intro x
      dsimp only [f]
      by_cases h0 : (x : ℕ) = 0
      · rw [dif_pos h0]
        have hx0 : x = ⟨0, hn⟩ := Fin.ext h0
        rw [hx0]
        exact Fin.ext ha0.symm
      · by_cases h1 : (p.1⁻¹ x : ℕ) < n₁
        · rw [dif_neg h0, dif_pos h1]
          simp only [valOfT, a₁, e₁.apply_symm_apply]
          have hp_pos : 0 < (p.2 x : ℕ) := by
            have hne := ha_pos_S1 (e₁.symm ⟨x, by
              simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨⟨(p.1⁻¹ x : ℕ), h1⟩, by simp⟩⟩)
            rwa [e₁.apply_symm_apply] at hne
          apply Fin.ext; dsimp; omega
        · rw [dif_neg h0, dif_neg h1]
          simp only [valOfT, a₂, e₂.apply_symm_apply]
    have hf_sm : ∀ x y : Fin n, x < y → keyT a₁ a₂ (f x) < keyT a₁ a₂ (f y) := by
      intro x y hxy
      have hcolor : ∀ z : Fin n, (ofLex (keyT a₁ a₂ (f z))).1 = (p.2 z : ℕ) := by
        intro z
        have h1 : ∀ t : T, (ofLex (keyT a₁ a₂ t)).1 = (valOfT hm a₁ a₂ t : ℕ) := by
          intro t; cases t with | inl _ => rfl | inr t' => cases t' <;> rfl
        rw [h1 (f z), hf_val z]
      have hle_a : (p.2 x : ℕ) ≤ (p.2 y : ℕ) := hmo (le_of_lt hxy)
      rcases eq_or_lt_of_le hle_a with heq_a | hlt_a
      · have hinv_lt := sj_mono_inv hmo hdes hxy (Fin.ext heq_a)
        have hinv_v := Fin.lt_def.mp hinv_lt
        dsimp only [f]
        by_cases hx0 : (x : ℕ) = 0
        · have hy0 : ¬ ((y : ℕ) = 0) := by
            have := Fin.lt_def.mp hxy; omega
          have hy1 : ¬ ((p.1⁻¹ y : ℕ) < n₁) := by
            have hx_eq : x = ⟨0, hn⟩ := Fin.ext hx0
            rw [hx_eq] at hinv_v
            rw [hpos] at hinv_v
            dsimp [n₁]
            simp only [Equiv.Perm.inv_def] at hinv_v ⊢
            omega
          rw [dif_pos hx0, dif_neg hy0, dif_neg hy1]
          simp only [keyT, Prod.Lex.toLex_lt_toLex]
          right; refine ⟨by have hx_eq : x = ⟨0, hn⟩ := Fin.ext hx0; simp only [a₂, e₂.apply_symm_apply]; rw [← heq_a, hx_eq, ha0], ?_⟩
          left; omega
        · have hy0 : ¬ ((y : ℕ) = 0) := by
            have := Fin.lt_def.mp hxy; omega
          rw [dif_neg hx0, dif_neg hy0]
          by_cases hx1 : (p.1⁻¹ x : ℕ) < n₁
          · rw [dif_pos hx1]
            by_cases hy1 : (p.1⁻¹ y : ℕ) < n₁
            · rw [dif_pos hy1]
              simp only [keyT, Prod.Lex.toLex_lt_toLex]
              right; refine ⟨?_, ?_⟩
              · have hcx := congrArg Fin.val (hf_val x)
                have hcy := congrArg Fin.val (hf_val y)
                dsimp only [f] at hcx hcy
                rw [dif_neg hx0, dif_pos hx1] at hcx
                rw [dif_neg hy0, dif_pos hy1] at hcy
                simp only [valOfT] at hcx hcy
                omega
              · right; refine ⟨trivial, ?_⟩
                exact Fin.lt_def.mp (e₁.symm.strictMono (Subtype.mk_lt_mk.mpr hxy))
            · rw [dif_neg hy1]
              simp only [keyT, Prod.Lex.toLex_lt_toLex]
              right; refine ⟨?_, ?_⟩
              · have hcx := congrArg Fin.val (hf_val x)
                have hcy := congrArg Fin.val (hf_val y)
                dsimp only [f] at hcx hcy
                rw [dif_neg hx0, dif_pos hx1] at hcx
                rw [dif_neg hy0, dif_neg hy1] at hcy
                simp only [valOfT] at hcx hcy
                omega
              · left; omega
          · have hy1 : ¬ ((p.1⁻¹ y : ℕ) < n₁) := by omega
            rw [dif_neg hx1, dif_neg hy1]
            simp only [keyT, Prod.Lex.toLex_lt_toLex]
            right; refine ⟨?_, ?_⟩
            · have hcx := congrArg Fin.val (hf_val x)
              have hcy := congrArg Fin.val (hf_val y)
              dsimp only [f] at hcx hcy
              rw [dif_neg hx0, dif_neg hx1] at hcx
              rw [dif_neg hy0, dif_neg hy1] at hcy
              simp only [valOfT] at hcx hcy
              omega
            · right; refine ⟨trivial, ?_⟩
              exact Fin.lt_def.mp (e₂.symm.strictMono (Subtype.mk_lt_mk.mpr hxy))
      · have hcx := hcolor x
        have hcy := hcolor y
        have h1 : ∀ t : T, (ofLex (keyT a₁ a₂ t)).1 = (valOfT hm a₁ a₂ t : ℕ) := by
          intro t; cases t with | inl _ => rfl | inr t' => cases t' <;> rfl
        rcases hfx' : f x with _ | (i₁ | i₂) <;> rcases hfy' : f y with _ | (i₁' | i₂') <;>
        · have hlt_1 : (ofLex (keyT a₁ a₂ (f x))).1 < (ofLex (keyT a₁ a₂ (f y))).1 := by
            rw [hcx, hcy]; exact hlt_a
          rw [hfx', hfy'] at hlt_1
          simp only [keyT, ofLex_toLex] at hlt_1 ⊢
          rw [Prod.Lex.toLex_lt_toLex]
          left; exact hlt_1
    have hf_surj : Function.Surjective f := by
      intro t
      cases t with
      | inl _ =>
        refine ⟨⟨0, hn⟩, ?_⟩
        simp [f]
      | inr t' =>
        cases t' with
        | inl i₁ =>
          let x := (e₁ i₁).1
          have hx0 : ¬ ((x : ℕ) = 0) := by
            intro h0
            have hx_eq : x = ⟨0, hn⟩ := Fin.ext h0
            have hmem := (e₁ i₁).2
            simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            have hinv := congrArg (fun z => p.1⁻¹ z) (hk.trans hx_eq)
            rw [perm_inv_apply] at hinv
            have hv := congrArg Fin.val hinv
            rw [hpos] at hv
            have := k.isLt
            dsimp [n₁] at this hv
            omega
          have hx1 : (p.1⁻¹ x : ℕ) < n₁ := by
            have hmem := (e₁ i₁).2
            simp only [S₁, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            dsimp [x]
            rw [← hk]
            simp only [Equiv.symm_apply_apply]
            exact k.isLt
          refine ⟨x, ?_⟩
          dsimp only [f]
          rw [dif_neg hx0, dif_pos hx1]
          simp [x]
        | inr i₂ =>
          let x := (e₂ i₂).1
          have hx0 : ¬ ((x : ℕ) = 0) := by
            intro h0
            have hx_eq : x = ⟨0, hn⟩ := Fin.ext h0
            have hmem := (e₂ i₂).2
            simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            have hinv := congrArg (fun z => p.1⁻¹ z) (hk.trans hx_eq)
            rw [perm_inv_apply] at hinv
            have hv := congrArg Fin.val hinv
            rw [hpos] at hv
            dsimp at hv
            omega
          have hx1 : ¬ ((p.1⁻¹ x : ℕ) < n₁) := by
            have hmem := (e₂ i₂).2
            simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with ⟨k, hk⟩
            dsimp [x]
            rw [← hk]
            simp only [Equiv.symm_apply_apply]
            dsimp [n₁]
            omega
          refine ⟨x, ?_⟩
          dsimp only [f]
          rw [dif_neg hx0, dif_neg hx1]
          simp [x]
    have he_eq : ∀ x : Fin n, mergeOrder hj a₁ a₂ x = f x :=
      mergeOrder_unique hj a₁ a₂ f hf_sm hf_surj
    dsimp [merge]
    ext1
    · apply Equiv.symm_bijective.injective
      refine Equiv.ext fun x => ?_
      change (posToT hj γ₁ γ₂).symm (mergeOrder hj a₁ a₂ x) = p.1⁻¹ x
      rw [he_eq x]
      dsimp only [f]
      by_cases hx0 : (x : ℕ) = 0
      · rw [dif_pos hx0]
        dsimp [posToT]
        have hx_eq : x = ⟨0, hn⟩ := Fin.ext hx0
        rw [hx_eq]
        exact Fin.ext hpos.symm
      · by_cases hx1 : (p.1⁻¹ x : ℕ) < n₁
        · rw [dif_neg hx0, dif_pos hx1]
          dsimp only [posToT, γ₁]
          simp
        · rw [dif_neg hx0, dif_neg hx1]
          dsimp only [posToT, γ₂]
          have hinv_ge : 2 * j + 1 ≤ (p.1⁻¹ x : ℕ) := by
            have hx_ne : x ≠ ⟨0, hn⟩ := fun heq => hx0 (congrArg Fin.val heq)
            have hinv_ne : (p.1⁻¹ x : ℕ) ≠ 2 * j := by
              intro heq
              exact hx_ne (p.1⁻¹.injective (Fin.ext (heq.trans hpos.symm)))
            dsimp only [n₁] at hx1
            omega
          have hidx : (⟨2 * j + 1 + ((p.1.symm x : ℕ) - (2 * j + 1)), by have := (p.1.symm x).isLt; omega⟩ : Fin n) =
              p.1.symm x := by
            simp only [Equiv.Perm.inv_def] at hinv_ge
            apply Fin.ext; dsimp only; omega
          simp only [Equiv.coe_fn_symm_mk, e₂.apply_symm_apply, hidx, Equiv.Perm.inv_def]
    · funext x
      dsimp
      rw [he_eq x, hf_val x]

lemma SJCard_oprec2 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (SJFinset n m).card = (SJFinset n (m - 1)).card +
      ∑ j ∈ Finset.range ((n + 1) / 2),
        (SJFinset (2 * j) (m - 1)).card * (SJFinset (n - 1 - 2 * j) m).card := by
  have hsplit : (SJFinset n m).card =
      ((SJFinset n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) ≠ 0)).card +
      ((SJFinset n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0)).card := by
    rw [add_comm]
    exact (Finset.card_filter_add_card_filter_not (s := SJFinset n m)
      (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0)).symm
  rw [hsplit, sj_no_zero_card n m hn hm]
  congr 1
  have hmaps : Set.MapsTo (fun p => (p.1⁻¹ ⟨0, hn⟩ : ℕ) / 2)
      (((SJFinset n m).filter (fun p => (p.2 ⟨0, hn⟩ : ℕ) = 0)) :
        Set (Equiv.Perm (Fin n) × (Fin n → Fin m)))
      ((Finset.range ((n + 1) / 2)) : Set ℕ) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, SJFinset, Finset.mem_univ, true_and,
      Finset.mem_range] at hp ⊢
    have hev := (isJn_split hn p.1 hp.1.1).1
    have hlt := (p.1⁻¹ ⟨0, hn⟩).isLt
    rcases hev with ⟨r, hr⟩
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hj
  have hj2 : 2 * j < n := by omega
  rw [← sj_zero_fiber_card hn hm hj2]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  tauto

lemma SJCard_eq_zigZag (n m : ℕ) : (SJFinset n m).card = zigZag n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    cases n with
    | zero =>
      rw [SJCard_zero_left, zigZag_zero_left]
    | succ n' =>
      induction m with
      | zero =>
        rw [SJCard_zero_right (Nat.succ_pos n'), zigZag_zero_right (Nat.succ_pos n')]
      | succ m' ihm =>
        rw [SJCard_oprec2 (Nat.succ_pos n') (Nat.succ_pos m'),
            zigZag_oprec2 (Nat.succ_pos m')]
        have hm_sub : m'.succ - 1 = m' := Nat.succ_sub_one m'
        have hn_sub : n'.succ - 1 = n' := Nat.succ_sub_one n'
        rw [hm_sub, hn_sub]
        simp only [Nat.succ_eq_add_one] at ihm ⊢
        rw [ihm]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        have hlt1 : 2 * j < n' + 1 := by omega
        have hlt2 : n' - 2 * j < n' + 1 := by omega
        rw [ih (2 * j) hlt1 m', ih (n' - 2 * j) hlt2 (m' + 1)]

theorem PJ_eq_zigZag (n m : ℕ) : PJ n m = zigZag n m := by
  rw [← SJCard_eq_PJ, SJCard_eq_zigZag]

end Part2ZigZag


namespace Part2PAlt

open OMA.S_arxiv_2510_22385
open scoped Classical

def IsZigZag {n m : ℕ} (g : Fin n → Fin m) : Prop :=
  ∀ (i : Fin n) (h : (i : ℕ) + 1 < n),
    if Even (i : ℕ) then g i ≤ g ⟨(i : ℕ) + 1, h⟩
    else g ⟨(i : ℕ) + 1, h⟩ ≤ g i

noncomputable def zigZagFinset (n m : ℕ) : Finset (Fin n → Fin m) :=
  (Finset.univ : Finset (Fin n → Fin m)).filter IsZigZag

noncomputable def zigZag (n m : ℕ) : ℕ :=
  (zigZagFinset n m).card

noncomputable def PAlt (n m : ℕ) : ℕ :=
  if n = 0 then 1
  else ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
    Nat.choose (m + n - 1 - permBigDes w⁻¹) n

/-! ### Tie-breaking encoding and sorting helpers -/

private def eps (i : ℕ) : ℕ :=
  if i = 0 then 0 else if Even i then i - 1 else i + 1

private lemma eps_involutive (i : ℕ) : eps (eps i) = i := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp [eps]
    | succ k =>
      simp only [eps, Nat.even_iff]
      split_ifs <;> omega
  · simp only [eps, Nat.even_iff]
    split_ifs <;> omega

private lemma eps_injective : Function.Injective eps := by
  intro i j h
  have := congrArg eps h
  simpa [eps_involutive] using this

private lemma eps_le_succ (i : ℕ) : eps i ≤ i + 1 := by
  simp only [eps, Nat.even_iff]
  split_ifs <;> omega

private lemma pred_le_eps (i : ℕ) : i - 1 ≤ eps i := by
  simp only [eps, Nat.even_iff]
  split_ifs <;> omega

private lemma eps_lt_succ_of_even {i : ℕ} (hi : Even i) : eps i < eps (i + 1) := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · cases k with
    | zero => simp [eps]
    | succ k =>
      simp [eps]
      omega
  · exact absurd hi (Nat.not_even_two_mul_add_one k)

private lemma eps_succ_lt_of_not_even {i : ℕ} (hi : ¬ Even i) : eps (i + 1) < eps i := by
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · exact absurd (even_two_mul k) hi
  · simp [eps, Nat.even_iff]

private lemma eps_lt_of_lt {i n : ℕ} (hi : i < n) : eps i < n + 2 := by
  have := eps_le_succ i
  omega

private def score {n m : ℕ} (g : Fin n → Fin m) (x : Fin n) : ℕ :=
  (g x : ℕ) * (n + 2) + eps (x : ℕ)

private lemma score_lt_iff {n m : ℕ} (g : Fin n → Fin m) (x y : Fin n) :
    score g x < score g y ↔
      (g x : ℕ) < (g y : ℕ) ∨ ((g x : ℕ) = (g y : ℕ) ∧ eps (x : ℕ) < eps (y : ℕ)) := by
  unfold score
  have hx : eps (x : ℕ) < n + 2 := eps_lt_of_lt x.isLt
  have hy : eps (y : ℕ) < n + 2 := eps_lt_of_lt y.isLt
  constructor
  · intro h
    by_cases hlt : (g x : ℕ) < (g y : ℕ)
    · exact Or.inl hlt
    · by_cases heq : (g x : ℕ) = (g y : ℕ)
      · rw [heq] at h
        exact Or.inr ⟨heq, by omega⟩
      · exfalso
        have hgt : (g y : ℕ) + 1 ≤ (g x : ℕ) := by omega
        have hmul : ((g y : ℕ) + 1) * (n + 2) ≤ (g x : ℕ) * (n + 2) :=
          Nat.mul_le_mul_right (n + 2) hgt
        linarith
  · rintro (hlt | ⟨heq, heps⟩)
    · have hle : (g x : ℕ) + 1 ≤ (g y : ℕ) := hlt
      have hmul : ((g x : ℕ) + 1) * (n + 2) ≤ (g y : ℕ) * (n + 2) :=
        Nat.mul_le_mul_right (n + 2) hle
      linarith
    · rw [heq]
      omega

private lemma score_injective {n m : ℕ} (g : Fin n → Fin m) :
    Function.Injective (score g) := by
  intro x y h
  have h1 : ¬ score g x < score g y := by omega
  have h2 : ¬ score g y < score g x := by omega
  rw [score_lt_iff] at h1 h2
  push Not at h1 h2
  have hg : (g x : ℕ) = (g y : ℕ) := by omega
  have heps : eps (x : ℕ) = eps (y : ℕ) := by
    have h1' := h1.2 hg
    have h2' := h2.2 hg.symm
    omega
  exact Fin.ext (eps_injective heps)

private lemma perm_eq_of_strictMono {n : ℕ} {f : Fin n → ℕ}
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : StrictMono (f ∘ σ₁)) (h₂ : StrictMono (f ∘ σ₂)) :
    σ₁ = σ₂ := by
  let τ : Equiv.Perm (Fin n) := σ₂⁻¹ * σ₁
  have hmono : Monotone ⇑τ := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 : f (σ₁ a) < f (σ₁ b) := h₁ hlt
      have h2 : f (σ₂ (τ a)) < f (σ₂ (τ b)) := by
        simpa [τ, Equiv.Perm.mul_apply] using h1
      exact le_of_lt (h₂.lt_iff_lt.mp h2)
  have hsort : Tuple.sort ⇑τ = 1 := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  rw [Tuple.sort_perm] at hsort
  have hτ : τ = 1 := by
    simpa using congrArg Inv.inv hsort
  calc
    σ₁ = σ₂ * (σ₂⁻¹ * σ₁) := by simp
    _ = σ₂ * τ := rfl
    _ = σ₂ := by simp [hτ]

/-! ### Stars-and-bars for non-decreasing sequences strict at big descents -/

private def bigDesSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin n)).filter fun i : Fin n =>
    ∃ h : (i : ℕ) + 1 < n, (σ ⟨(i : ℕ) + 1, h⟩ : ℕ) + 1 < (σ i : ℕ)

private lemma bigDesSet_card {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (bigDesSet σ).card = permBigDes σ := rfl

private lemma bigDesSet_subset_Iio {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    bigDesSet σ ⊆ Finset.Iio (Fin.last k) := by
  intro i hi
  simp only [bigDesSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases hi with ⟨h, _⟩
  simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_last]
  omega

private lemma permBigDes_le {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    permBigDes σ ≤ k := by
  rw [← bigDesSet_card]
  calc
    (bigDesSet σ).card ≤ (Finset.Iio (Fin.last k)).card :=
      Finset.card_le_card (bigDesSet_subset_Iio σ)
    _ = k := by simp

private noncomputable def nonBigDesBefore {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : ℕ :=
  ((Finset.Iio j).filter fun i => i ∉ bigDesSet σ).card

private lemma nonBigDesBefore_le_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    nonBigDesBefore σ j ≤ (j : ℕ) := by
  calc
    nonBigDesBefore σ j ≤ (Finset.Iio j).card := Finset.card_filter_le _ _
    _ = (j : ℕ) := Fin.card_Iio j

private lemma nonBigDesBefore_succ_of_mem {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {i : Fin k} (hi : i.castSucc ∈ bigDesSet σ) :
    nonBigDesBefore σ i.succ = nonBigDesBefore σ i.castSucc := by
  unfold nonBigDesBefore
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Iio, Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
  constructor
  · rintro ⟨hr, hrnot⟩
    refine ⟨?_, hrnot⟩
    by_contra hle
    have hreq : r = i.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
    subst hreq
    exact hrnot hi
  · rintro ⟨hr, hrnot⟩
    exact ⟨by omega, hrnot⟩

private lemma nonBigDesBefore_succ_of_not_mem {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {i : Fin k} (hi : i.castSucc ∉ bigDesSet σ) :
    nonBigDesBefore σ i.succ = nonBigDesBefore σ i.castSucc + 1 := by
  unfold nonBigDesBefore
  have hset :
      ((Finset.Iio i.succ).filter fun r => r ∉ bigDesSet σ) =
        insert i.castSucc ((Finset.Iio i.castSucc).filter fun r => r ∉ bigDesSet σ) := by
    ext r
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Iio, Fin.lt_def,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    constructor
    · rintro ⟨hr, hrnot⟩
      by_cases hlt : (r : ℕ) < (i : ℕ)
      · exact Or.inr ⟨hlt, hrnot⟩
      · exact Or.inl (by omega)
    · rintro (hr | ⟨hr, hrnot⟩)
      · refine ⟨by omega, ?_⟩
        have hreq : r = i.castSucc := Fin.ext (by simpa using hr)
        rwa [hreq]
      · exact ⟨by omega, hrnot⟩
  rw [hset, Finset.card_insert_of_notMem]
  simp

private lemma nonBigDesBefore_last {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    nonBigDesBefore σ (Fin.last k) + permBigDes σ = k := by
  unfold nonBigDesBefore
  rw [← bigDesSet_card]
  have hmem :
      ((Finset.Iio (Fin.last k)).filter fun i => ¬ (i ∉ bigDesSet σ)) = bigDesSet σ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Iio, not_not]
    exact ⟨fun h => h.2, fun hi => ⟨Finset.mem_Iio.mp (bigDesSet_subset_Iio σ hi), hi⟩⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.Iio (Fin.last k)) (fun i => i ∉ bigDesSet σ)
  rw [hmem, Fin.card_Iio, Fin.val_last] at hsum
  exact hsum

private lemma nonBigDesBefore_last_le {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (j : Fin (k + 1)) :
    nonBigDesBefore σ (Fin.last k) ≤ nonBigDesBefore σ j + (k - (j : ℕ)) := by
  unfold nonBigDesBefore
  have hsub :
      ((Finset.Iio (Fin.last k)).filter fun i => i ∉ bigDesSet σ) ⊆
        ((Finset.Iio j).filter fun i => i ∉ bigDesSet σ) ∪ Finset.Ico j (Fin.last k) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_union, Finset.mem_Ico] at hi ⊢
    by_cases hij : i < j
    · exact Or.inl ⟨hij, hi.2⟩
    · exact Or.inr ⟨le_of_not_gt hij, hi.1⟩
  have hico : (Finset.Ico j (Fin.last k)).card ≤ k - (j : ℕ) := by
    rw [← Nat.card_Ico (j : ℕ) k]
    refine Finset.card_le_card_of_injOn (fun i : Fin (k + 1) => (i : ℕ)) ?_ ?_
    · intro i hi
      simp only [Finset.coe_Ico, Set.mem_Ico, Fin.le_def, Fin.lt_def, Fin.val_last] at hi ⊢
      exact hi
    · intro a _ b _ hab
      exact Fin.ext hab
  calc
    ((Finset.Iio (Fin.last k)).filter fun i => i ∉ bigDesSet σ).card
      ≤ (((Finset.Iio j).filter fun i => i ∉ bigDesSet σ) ∪ Finset.Ico j (Fin.last k)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.Iio j).filter fun i => i ∉ bigDesSet σ).card +
          (Finset.Ico j (Fin.last k)).card :=
        Finset.card_union_le _ _
    _ ≤ ((Finset.Iio j).filter fun i => i ∉ bigDesSet σ).card + (k - (j : ℕ)) :=
        Nat.add_le_add_left hico _

private lemma fin_val_le_of_strictMono {n : ℕ} {c : Fin n → ℕ} (hc : StrictMono c) :
    ∀ j : Fin n, (j : ℕ) ≤ c j := by
  intro ⟨j, hj⟩
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 : j ≤ c ⟨j, Nat.lt_of_succ_lt hj⟩ := ih (Nat.lt_of_succ_lt hj)
    have h2 : c ⟨j, Nat.lt_of_succ_lt hj⟩ < c ⟨j + 1, hj⟩ :=
      hc (by simp [Fin.lt_def])
    dsimp
    omega

private lemma strictMono_add_diff_le {k : ℕ} {c : Fin (k + 1) → ℕ}
    (hc : StrictMono c) (j : Fin (k + 1)) :
    c j + (k - (j : ℕ)) ≤ c (Fin.last k) := by
  have hgen : ∀ d : ℕ, ∀ j : Fin (k + 1), k - (j : ℕ) = d →
      c j + d ≤ c (Fin.last k) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have hlast : j = Fin.last k := Fin.ext (by simp; omega)
      subst hlast
      simp
    | succ d ih =>
      intro j hj
      let j' : Fin (k + 1) := ⟨(j : ℕ) + 1, by omega⟩
      have hlt : j < j' := by simp [j', Fin.lt_def]
      have hc_step : c j < c j' := hc hlt
      have hrec : c j' + d ≤ c (Fin.last k) := ih j' (by simp [j']; omega)
      omega
  exact hgen (k - (j : ℕ)) j rfl

private def GoodA {n m : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin n → Fin m) : Prop :=
  Monotone a ∧
    ∀ (j : Fin n) (h : (j : ℕ) + 1 < n),
      (σ ⟨(j : ℕ) + 1, h⟩ : ℕ) + 1 < (σ j : ℕ) → a j < a ⟨(j : ℕ) + 1, h⟩

private noncomputable def goodAFinset (n m : ℕ) (σ : Equiv.Perm (Fin n)) :
    Finset (Fin n → Fin m) :=
  (Finset.univ : Finset (Fin n → Fin m)).filter (GoodA σ)

private lemma mem_bigDesSet_castSucc_iff {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (i : Fin k) :
    i.castSucc ∈ bigDesSet σ ↔ (σ i.succ : ℕ) + 1 < (σ i.castSucc : ℕ) := by
  simp only [bigDesSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hlt⟩
    have hsucc : (⟨(i.castSucc : ℕ) + 1, h⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    rwa [← hsucc]
  · intro hlt
    refine ⟨by simp, ?_⟩
    have hsucc : (⟨(i.castSucc : ℕ) + 1, by simp⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    rwa [hsucc]

private lemma goodA_iff_succ {k m : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (a : Fin (k + 1) → Fin m) :
    GoodA σ a ↔
      (∀ i : Fin k, a i.castSucc ≤ a i.succ) ∧
        (∀ i : Fin k, i.castSucc ∈ bigDesSet σ → a i.castSucc < a i.succ) := by
  constructor
  · rintro ⟨hmono, hstrict⟩
    refine ⟨Fin.monotone_iff_le_succ.mp hmono, ?_⟩
    intro i hi
    rw [mem_bigDesSet_castSucc_iff] at hi
    have hlt : (i.castSucc : ℕ) + 1 < k + 1 := by simp
    have hsucc : (⟨(i.castSucc : ℕ) + 1, hlt⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    have hs := hstrict i.castSucc hlt (by rwa [hsucc])
    rwa [hsucc] at hs
  · rintro ⟨hmono, hstrict⟩
    refine ⟨Fin.monotone_iff_le_succ.mpr hmono, ?_⟩
    intro j hj hbig
    let i : Fin k := ⟨(j : ℕ), by omega⟩
    have hcast : i.castSucc = j := Fin.ext rfl
    have hsucc : (⟨(j : ℕ) + 1, hj⟩ : Fin (k + 1)) = i.succ := Fin.ext rfl
    rw [hsucc, ← hcast]
    apply hstrict i
    rw [mem_bigDesSet_castSucc_iff, hcast, ← hsucc]
    exact hbig

private lemma card_goodAFinset (k m : ℕ) (hm : 1 ≤ m) (σ : Equiv.Perm (Fin (k + 1))) :
    (goodAFinset (k + 1) m σ).card =
      Nat.choose (m + (k + 1) - 1 - permBigDes σ) (k + 1) := by
  let M : ℕ := m + k - permBigDes σ
  have hM : m + (k + 1) - 1 - permBigDes σ = M := rfl
  rw [hM, ← Finset.card_range M, ← Finset.card_powersetCard (k + 1) (Finset.range M)]
  refine Finset.card_bij'
    (fun a _ => Finset.univ.image (fun j : Fin (k + 1) => (a j : ℕ) + nonBigDesBefore σ j))
    (fun s hs => fun j : Fin (k + 1) =>
      let hs_mem := Finset.mem_powersetCard.mp hs
      let c := ⇑(s.orderEmbOfFin hs_mem.2)
      ⟨c j - nonBigDesBefore σ j, by
        have hc_strict : StrictMono c := (s.orderEmbOfFin hs_mem.2).strictMono
        have hc_mem : c (Fin.last k) ∈ s := Finset.orderEmbOfFin_mem s hs_mem.2 (Fin.last k)
        have hc_lt : c (Fin.last k) < M := Finset.mem_range.mp (hs_mem.1 hc_mem)
        have h1 : nonBigDesBefore σ (Fin.last k) ≤ nonBigDesBefore σ j + (k - (j : ℕ)) :=
          nonBigDesBefore_last_le σ j
        have h2 : c j + (k - (j : ℕ)) ≤ c (Fin.last k) :=
          strictMono_add_diff_le hc_strict j
        have h3 : nonBigDesBefore σ (Fin.last k) + permBigDes σ = k :=
          nonBigDesBefore_last σ
        have h4 : permBigDes σ ≤ k := permBigDes_le σ
        have h5 : nonBigDesBefore σ j ≤ (j : ℕ) := nonBigDesBefore_le_val σ j
        have h6 : (j : ℕ) ≤ c j := fin_val_le_of_strictMono hc_strict j
        dsimp [M] at hc_lt
        omega⟩)
    ?_ ?_ ?_ ?_
  · intro a ha
    simp only [goodAFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [goodA_iff_succ] at ha
    let c : Fin (k + 1) → ℕ := fun j => (a j : ℕ) + nonBigDesBefore σ j
    have hc_strict : StrictMono c := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      dsimp [c]
      by_cases hi : i.castSucc ∈ bigDesSet σ
      · have hnb := nonBigDesBefore_succ_of_mem σ hi
        have halt := ha.2 i hi
        rw [Fin.lt_def] at halt
        omega
      · have hnb := nonBigDesBefore_succ_of_not_mem σ hi
        have hale := ha.1 i
        rw [Fin.le_def] at hale
        omega
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨j, _, rfl⟩
      rw [Finset.mem_range]
      have hle_last : c j ≤ c (Fin.last k) := hc_strict.monotone (Fin.le_last j)
      have hlast_val : (a (Fin.last k) : ℕ) < m := (a (Fin.last k)).isLt
      have hnb_last : nonBigDesBefore σ (Fin.last k) + permBigDes σ = k :=
        nonBigDesBefore_last σ
      have hbig_le : permBigDes σ ≤ k := permBigDes_le σ
      dsimp [c, M] at hle_last ⊢
      omega
    · rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
  · intro s hs
    simp only [goodAFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [goodA_iff_succ]
    have hs_mem := Finset.mem_powersetCard.mp hs
    let c := ⇑(s.orderEmbOfFin hs_mem.2)
    have hc_strict : StrictMono c := (s.orderEmbOfFin hs_mem.2).strictMono
    have hnb_le : ∀ j : Fin (k + 1), nonBigDesBefore σ j ≤ c j := by
      intro j
      exact le_trans (nonBigDesBefore_le_val σ j) (fin_val_le_of_strictMono hc_strict j)
    refine ⟨?_, ?_⟩
    · intro i
      rw [Fin.le_def]
      change c i.castSucc - nonBigDesBefore σ i.castSucc ≤ c i.succ - nonBigDesBefore σ i.succ
      have hclt : c i.castSucc < c i.succ := hc_strict Fin.castSucc_lt_succ
      have hle1 := hnb_le i.castSucc
      by_cases hi : i.castSucc ∈ bigDesSet σ
      · rw [nonBigDesBefore_succ_of_mem σ hi]
        omega
      · rw [nonBigDesBefore_succ_of_not_mem σ hi]
        omega
    · intro i hi
      rw [Fin.lt_def]
      change c i.castSucc - nonBigDesBefore σ i.castSucc < c i.succ - nonBigDesBefore σ i.succ
      have hclt : c i.castSucc < c i.succ := hc_strict Fin.castSucc_lt_succ
      have hle1 := hnb_le i.castSucc
      rw [nonBigDesBefore_succ_of_mem σ hi]
      omega
  · intro a ha
    simp only [goodAFinset, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [goodA_iff_succ] at ha
    let c : Fin (k + 1) → ℕ := fun j => (a j : ℕ) + nonBigDesBefore σ j
    have hc_strict : StrictMono c := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      dsimp [c]
      by_cases hi : i.castSucc ∈ bigDesSet σ
      · have hnb := nonBigDesBefore_succ_of_mem σ hi
        have halt := ha.2 i hi
        rw [Fin.lt_def] at halt
        omega
      · have hnb := nonBigDesBefore_succ_of_not_mem σ hi
        have hale := ha.1 i
        rw [Fin.le_def] at hale
        omega
    let s := Finset.univ.image c
    have hs_card : s.card = k + 1 := by
      rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]
    have h_emb : c = ⇑(s.orderEmbOfFin hs_card) :=
      Finset.orderEmbOfFin_unique hs_card (fun j => Finset.mem_image_of_mem c (Finset.mem_univ j))
        hc_strict
    ext j
    have hj_eq : (s.orderEmbOfFin hs_card) j = c j := by
      simpa using congrArg (fun f => f j) h_emb.symm
    change ((s.orderEmbOfFin hs_card) j - nonBigDesBefore σ j) = (a j : ℕ)
    rw [hj_eq]
    dsimp [c]
    omega
  · intro s hs
    have hs_mem := Finset.mem_powersetCard.mp hs
    let c := ⇑(s.orderEmbOfFin hs_mem.2)
    have hc_strict : StrictMono c := (s.orderEmbOfFin hs_mem.2).strictMono
    have hnb_le : ∀ j : Fin (k + 1), nonBigDesBefore σ j ≤ c j := fun j =>
      le_trans (nonBigDesBefore_le_val σ j) (fin_val_le_of_strictMono hc_strict j)
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hle := hnb_le j
      have heq : (c j - nonBigDesBefore σ j) + nonBigDesBefore σ j = c j := by omega
      change (c j - nonBigDesBefore σ j) + nonBigDesBefore σ j ∈ s
      rw [heq]
      exact Finset.orderEmbOfFin_mem s hs_mem.2 j
    · intro hx
      have hrange : x ∈ Set.range c := by
        rw [Finset.range_orderEmbOfFin s hs_mem.2]
        exact hx
      rcases hrange with ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      have hle := hnb_le j
      change (c j - nonBigDesBefore σ j) + nonBigDesBefore σ j = c j
      omega

/-! ### Bijection between (w, a) and zigZagFinset -/

private lemma zigZag_of_goodA {n m : ℕ} {w : Equiv.Perm (Fin n)} {a : Fin n → Fin m}
    (hw : IsAlt w) (ha : GoodA w⁻¹ a) : IsZigZag (a ∘ w) := by
  intro i h
  dsimp [Function.comp]
  have hlt := hw (i : ℕ) h
  have hi_eq : (⟨(i : ℕ), Nat.lt_of_succ_lt h⟩ : Fin n) = i := Fin.ext rfl
  rw [hi_eq] at hlt
  split_ifs with hev
  · rw [if_pos hev] at hlt
    exact ha.1 (le_of_lt hlt)
  · rw [if_neg hev] at hlt
    exact ha.1 (le_of_lt hlt)

private lemma isAlt_sort_inv {n m : ℕ} {g : Fin n → Fin m} (hg : IsZigZag g) :
    IsAlt (Tuple.sort (score g))⁻¹ := by
  let σ := Tuple.sort (score g)
  have hmono : Monotone (score g ∘ σ) := Tuple.monotone_sort (score g)
  have hstrict : StrictMono (score g ∘ σ) :=
    hmono.strictMono_of_injective ((score_injective g).comp σ.injective)
  have hlt_iff : ∀ x y : Fin n, σ⁻¹ x < σ⁻¹ y ↔ score g x < score g y := by
    intro x y
    have h := hstrict.lt_iff_lt (a := σ⁻¹ x) (b := σ⁻¹ y)
    simpa [Function.comp] using h.symm
  intro i h
  let x : Fin n := ⟨i, Nat.lt_of_succ_lt h⟩
  let y : Fin n := ⟨i + 1, h⟩
  have hz := hg x h
  change if Even i then σ⁻¹ x < σ⁻¹ y else σ⁻¹ y < σ⁻¹ x
  split_ifs with hev
  · rw [if_pos hev] at hz
    rw [hlt_iff, score_lt_iff]
    rw [Fin.le_def] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, eps_lt_succ_of_even hev⟩
  · rw [if_neg hev] at hz
    rw [hlt_iff, score_lt_iff]
    rw [Fin.le_def] at hz
    rcases lt_or_eq_of_le hz with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, eps_succ_lt_of_not_even hev⟩

private lemma goodA_sort {n m : ℕ} (g : Fin n → Fin m) :
    GoodA (Tuple.sort (score g)) (g ∘ Tuple.sort (score g)) := by
  let σ := Tuple.sort (score g)
  have hmono : Monotone (score g ∘ σ) := Tuple.monotone_sort (score g)
  have hstrict : StrictMono (score g ∘ σ) :=
    hmono.strictMono_of_injective ((score_injective g).comp σ.injective)
  refine ⟨?_, ?_⟩
  · intro j k hjk
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact le_rfl
    · have hs : score g (σ j) < score g (σ k) := hstrict hlt
      rw [score_lt_iff] at hs
      rw [Fin.le_def]
      rcases hs with hltg | ⟨heqg, _⟩
      · exact le_of_lt hltg
      · exact le_of_eq heqg
  · intro j h hbig
    let j' : Fin n := ⟨(j : ℕ) + 1, h⟩
    have hjlt : j < j' := by simp [j', Fin.lt_def]
    have hmono_jk : g (σ j) ≤ g (σ j') := by
      have hs : score g (σ j) < score g (σ j') := hstrict hjlt
      rw [score_lt_iff] at hs
      rw [Fin.le_def]
      rcases hs with hltg | ⟨heqg, _⟩
      · exact le_of_lt hltg
      · exact le_of_eq heqg
    rcases lt_or_eq_of_le hmono_jk with hltg | heqg
    · exact hltg
    · exfalso
      have hs : score g (σ j) < score g (σ j') := hstrict hjlt
      rw [score_lt_iff] at hs
      have hveq : (g (σ j) : ℕ) = (g (σ j') : ℕ) := congrArg Fin.val heqg
      have heps : eps (σ j : ℕ) < eps (σ j' : ℕ) := by
        rcases hs with hltg | ⟨_, heps⟩
        · omega
        · exact heps
      have h1 : (σ j : ℕ) - 1 ≤ eps (σ j : ℕ) := pred_le_eps (σ j : ℕ)
      have h2 : eps (σ j' : ℕ) ≤ (σ j' : ℕ) + 1 := eps_le_succ (σ j' : ℕ)
      change (σ j' : ℕ) + 1 < (σ j : ℕ) at hbig
      omega

private lemma strictMono_score_comp_inv {n m : ℕ} {w : Equiv.Perm (Fin n)} {a : Fin n → Fin m}
    (hw : IsAlt w) (ha : GoodA w⁻¹ a) :
    StrictMono (score (a ∘ w) ∘ ⇑w⁻¹) := by
  cases n with
  | zero =>
    intro x y hxy
    exact x.elim0
  | succ k =>
    rw [Fin.strictMono_iff_lt_succ]
    intro r
    dsimp [Function.comp]
    rw [score_lt_iff]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    have hale : a r.castSucc ≤ a r.succ := ha.1 (Fin.le_of_lt Fin.castSucc_lt_succ)
    rw [Fin.le_def] at hale
    rcases lt_or_eq_of_le hale with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      let u : Fin (k + 1) := w⁻¹ r.castSucc
      let v : Fin (k + 1) := w⁻¹ r.succ
      change eps (u : ℕ) < eps (v : ℕ)
      have huv_ne : (u : ℕ) ≠ (v : ℕ) := by
        intro hequv
        have : r.castSucc = r.succ := w⁻¹.injective (Fin.ext hequv)
        have hlt : r.castSucc < r.succ := Fin.castSucc_lt_succ
        rw [this] at hlt
        exact lt_irrefl _ hlt
      have hwuv : w u < w v := by
        simp [u, v]
      have hnot_big : ¬ ((v : ℕ) + 1 < (u : ℕ)) := by
        intro hbig
        have hlt_a : a r.castSucc < a r.succ := by
          have hlt_w : (r.castSucc : ℕ) + 1 < k + 1 := by simp
          have hsucc : (⟨(r.castSucc : ℕ) + 1, hlt_w⟩ : Fin (k + 1)) = r.succ := Fin.ext rfl
          have ha2 := ha.2 r.castSucc hlt_w (by rwa [hsucc])
          rwa [hsucc] at ha2
        rw [Fin.lt_def] at hlt_a
        omega
      by_cases hgap : (u : ℕ) + 2 ≤ (v : ℕ)
      · have h1 : eps (u : ℕ) ≤ (u : ℕ) + 1 := eps_le_succ (u : ℕ)
        have h2 : (v : ℕ) - 1 ≤ eps (v : ℕ) := pred_le_eps (v : ℕ)
        have hne : eps (u : ℕ) ≠ eps (v : ℕ) := fun h => huv_ne (eps_injective h)
        omega
      · by_cases huv_lt : (u : ℕ) < (v : ℕ)
        · have hv_eq : (v : ℕ) = (u : ℕ) + 1 := by omega
          have hu_lt : (u : ℕ) + 1 < k + 1 := by omega
          have halt := hw (u : ℕ) hu_lt
          have hu_eq : (⟨(u : ℕ), Nat.lt_of_succ_lt hu_lt⟩ : Fin (k + 1)) = u := Fin.ext rfl
          have hv_fin : (⟨(u : ℕ) + 1, hu_lt⟩ : Fin (k + 1)) = v := Fin.ext hv_eq.symm
          rw [hu_eq, hv_fin] at halt
          have hev : Even (u : ℕ) := by
            by_contra hnot
            rw [if_neg hnot] at halt
            exact lt_asymm hwuv halt
          rw [hv_eq]
          exact eps_lt_succ_of_even hev
        · have hu_eq : (u : ℕ) = (v : ℕ) + 1 := by omega
          have hv_lt : (v : ℕ) + 1 < k + 1 := by omega
          have halt := hw (v : ℕ) hv_lt
          have hv_eq' : (⟨(v : ℕ), Nat.lt_of_succ_lt hv_lt⟩ : Fin (k + 1)) = v := Fin.ext rfl
          have hu_fin : (⟨(v : ℕ) + 1, hv_lt⟩ : Fin (k + 1)) = u := Fin.ext hu_eq.symm
          rw [hv_eq', hu_fin] at halt
          have hnot_ev : ¬ Even (v : ℕ) := by
            intro hev
            rw [if_pos hev] at halt
            exact lt_asymm hwuv halt
          rw [hu_eq]
          exact eps_succ_lt_of_not_even hnot_ev

theorem PAlt_eq_zigZag (n m : ℕ) : PAlt n m = zigZag n m := by
  cases n with
  | zero =>
    simp only [PAlt, ↓reduceIte, zigZag, zigZagFinset]
    have huniv :
        ((Finset.univ : Finset (Fin 0 → Fin m)).filter IsZigZag) = Finset.univ := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro i
      exact i.elim0
    rw [huniv, Finset.card_univ]
    simp
  | succ k =>
    cases m with
    | zero =>
      simp only [PAlt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zigZag,
        zigZagFinset]
      have hlhs :
          ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter IsAlt,
            Nat.choose (0 + (k + 1) - 1 - permBigDes w⁻¹) (k + 1) = 0 := by
        apply Finset.sum_eq_zero
        intro w _
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hrhs : ((Finset.univ : Finset (Fin (k + 1) → Fin 0)).filter IsZigZag) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro g _
        exact (g ⟨0, Nat.succ_pos k⟩).elim0
      rw [hlhs, hrhs, Finset.card_empty]
    | succ m' =>
      have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
      simp only [PAlt, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zigZag]
      have hcard_sum :
          ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter IsAlt,
            Nat.choose ((m' + 1) + (k + 1) - 1 - permBigDes w⁻¹) (k + 1) =
          ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))).filter IsAlt,
            (goodAFinset (k + 1) (m' + 1) w⁻¹).card := by
        apply Finset.sum_congr rfl
        intro w _
        exact (card_goodAFinset k (m' + 1) hm w⁻¹).symm
      rw [hcard_sum, ← Finset.card_sigma]
      refine Finset.card_bij'
        (fun p _ => p.2 ∘ p.1)
        (fun g _ => ⟨(Tuple.sort (score g))⁻¹, g ∘ Tuple.sort (score g)⟩)
        ?_ ?_ ?_ ?_
      · rintro ⟨w, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          goodAFinset] at hp
        simp only [zigZagFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact zigZag_of_goodA hp.1 hp.2
      · intro g hg
        simp only [zigZagFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          goodAFinset, inv_inv]
        exact ⟨isAlt_sort_inv hg, goodA_sort g⟩
      · rintro ⟨w, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
          goodAFinset] at hp
        let σ₁ := Tuple.sort (score (a ∘ w))
        have h1 : StrictMono (score (a ∘ w) ∘ σ₁) :=
          (Tuple.monotone_sort (score (a ∘ w))).strictMono_of_injective
            ((score_injective (a ∘ w)).comp σ₁.injective)
        have h2 : StrictMono (score (a ∘ w) ∘ ⇑w⁻¹) :=
          strictMono_score_comp_inv hp.1 hp.2
        have hσ : σ₁ = w⁻¹ := perm_eq_of_strictMono h1 h2
        have hw : σ₁⁻¹ = w := by simp [hσ]
        have ha : (a ∘ w) ∘ σ₁ = a := by
          ext j
          simp [hσ]
        exact Sigma.ext hw (heq_of_eq ha)
      · intro g _
        ext x
        simp

private lemma sum_choose_split {γ : Type*} [Fintype γ]
    (S : Finset γ) (f : γ → ℕ) (n d : ℕ) (hd : d < n) (hb : ∀ x ∈ S, f x < n) :
    ∑ x ∈ S, Nat.choose (d + 1 + n - 1 - f x) n =
      (∑ k ∈ Finset.range d,
        (S.filter fun x => f x = k).card * Nat.choose (d + n - k) n) +
      (S.filter fun x => f x = d).card := by
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n)
    (g := f) (fun x hx => Finset.mem_range.mpr (hb x hx))]
  have hsplit : Finset.range n = Finset.range (d + 1) ∪ Finset.Ico (d + 1) n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_union]
  · have hzero : ∑ k ∈ Finset.Ico (d + 1) n,
        ∑ x ∈ S with f x = k, Nat.choose (d + 1 + n - 1 - f x) n = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      apply Finset.sum_eq_zero
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hx.2]
      exact Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, add_zero, Finset.sum_range_succ]
    have hdiag : ∑ x ∈ S with f x = d, Nat.choose (d + 1 + n - 1 - f x) n =
        (S.filter fun x => f x = d).card := by
      have h1 : ∀ x ∈ S.filter (fun x => f x = d),
          Nat.choose (d + 1 + n - 1 - f x) n = 1 := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [hx.2]
        have heq_n : d + 1 + n - 1 - d = n := by omega
        rw [heq_n, Nat.choose_self]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hdiag]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hconst : ∀ x ∈ S.filter (fun x => f x = k),
        Nat.choose (d + 1 + n - 1 - f x) n = Nat.choose (d + n - k) n := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [hx.2]
      congr 1
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  · rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
    omega

theorem poly_eq_of_choose_eq {α β : Type*} [Fintype α] [Fintype β]
    (S₁ : Finset α) (S₂ : Finset β) (f₁ : α → ℕ) (f₂ : β → ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hb1 : ∀ a ∈ S₁, f₁ a < n) (hb2 : ∀ b ∈ S₂, f₂ b < n)
    (heq : ∀ m : ℕ, 1 ≤ m →
      ∑ a ∈ S₁, Nat.choose (m + n - 1 - f₁ a) n =
      ∑ b ∈ S₂, Nat.choose (m + n - 1 - f₂ b) n) :
    ∑ a ∈ S₁, (Polynomial.X : Polynomial ℤ) ^ f₁ a =
    ∑ b ∈ S₂, (Polynomial.X : Polynomial ℤ) ^ f₂ b := by
  have hcard : ∀ d : ℕ, d < n →
      (S₁.filter fun a => f₁ a = d).card = (S₂.filter fun b => f₂ b = d).card := by
    intro d hd
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      have hm : 1 ≤ d + 1 := Nat.succ_pos d
      have hsum := heq (d + 1) hm
      rw [sum_choose_split S₁ f₁ n d hd hb1, sum_choose_split S₂ f₂ n d hd hb2] at hsum
      have hpref :
          ∑ k ∈ Finset.range d,
            (S₁.filter fun x => f₁ x = k).card * Nat.choose (d + n - k) n =
          ∑ k ∈ Finset.range d,
            (S₂.filter fun x => f₂ x = k).card * Nat.choose (d + n - k) n := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [ih k hk (by omega)]
      omega
  have _ := hn
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n)
    (g := f₁) (fun a ha => Finset.mem_range.mpr (hb1 a ha))]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n)
    (g := f₂) (fun b hb => Finset.mem_range.mpr (hb2 b hb))]
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.mem_range] at hd
  have hsum1 : ∑ a ∈ S₁ with f₁ a = d, (Polynomial.X : Polynomial ℤ) ^ f₁ a =
      (S₁.filter fun a => f₁ a = d).card • (Polynomial.X : Polynomial ℤ) ^ d := by
    rw [← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  have hsum2 : ∑ b ∈ S₂ with f₂ b = d, (Polynomial.X : Polynomial ℤ) ^ f₂ b =
      (S₂.filter fun b => f₂ b = d).card • (Polynomial.X : Polynomial ℤ) ^ d := by
    rw [← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(Finset.mem_filter.mp hb).2]
  rw [hsum1, hsum2, hcard d hd]

end Part2PAlt


namespace Part2Palin

open scoped Classical

noncomputable def descBinomPoly (k d : ℕ) : Polynomial ℚ :=
  (∏ j ∈ Finset.range k, (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ))) *
    Polynomial.C ((Nat.factorial k : ℚ)⁻¹)

lemma descBinomPoly_eval_nat {k d m : ℕ} (_hk : 1 ≤ k) (hd : d < k) (_hm : 1 ≤ m) :
    (descBinomPoly k d).eval (m : ℚ) = (Nat.choose (m + k - 1 - d) k : ℚ) := by
  dsimp only [descBinomPoly]
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
  have hprod : (∏ j ∈ Finset.range k,
      (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval (m : ℚ)) =
      (Nat.descFactorial (m + k - 1 - d) k : ℚ) := by
    have hterm : ∀ j ∈ Finset.range k,
        (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval (m : ℚ) =
          (((m + k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℚ) := by
      intro j _
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      push_cast
      have h1 : d ≤ k - 1 := Nat.le_pred_of_lt hd
      have h2 : (k - 1 - d : ℕ) = k - 1 - d := rfl
      have h3 : m + k - 1 - d = m + (k - 1 - d) := by omega
      rw [h3]
      push_cast [Nat.cast_add, Nat.cast_sub h1]
      ring
    rw [Finset.prod_congr rfl hterm]
    clear hterm
    set N := m + k - 1 - d
    by_cases hNk : N < k
    · have hdf : Nat.descFactorial N k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hNk
      have hzero : ∏ j ∈ Finset.range k, ((N : ℤ) - (j : ℤ) : ℚ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hNk) (by simp)
      rw [hdf, Nat.cast_zero, hzero]
    · have hle : k ≤ N := Nat.le_of_not_lt hNk
      have hprod_nat : (∏ j ∈ Finset.range k, ((N : ℤ) - (j : ℤ) : ℚ)) =
          ((∏ j ∈ Finset.range k, (N - j) : ℕ) : ℚ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≤ N := le_trans (le_of_lt (Finset.mem_range.mp hj)) hle
        rw [Nat.cast_sub hjk]
        norm_num
      rw [hprod_nat, Nat.descFactorial_eq_prod_range]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

lemma descBinomPoly_eval_zero {k d : ℕ} (_hk : 1 ≤ k) (hd : d < k) :
    (descBinomPoly k d).eval 0 = 0 := by
  dsimp only [descBinomPoly]
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  have hj : k - 1 - d ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have h0 : ∏ j ∈ Finset.range k,
      (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval 0 = 0 :=
    Finset.prod_eq_zero hj (by simp)
  rw [h0, zero_mul]

lemma descBinomPoly_eval_neg {k d m : ℕ} (_hk : 1 ≤ k) (hd : d < k) (_hm : 1 ≤ m) :
    (descBinomPoly k d).eval (-(m : ℚ)) = (-1 : ℚ) ^ k * (Nat.choose (m + d) k : ℚ) := by
  dsimp only [descBinomPoly]
  rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_C]
  have hterm : ∀ j ∈ Finset.range k,
      (Polynomial.X + Polynomial.C ((((k - 1 - d : ℕ) : ℤ) - (j : ℤ) : ℤ) : ℚ)).eval (-(m : ℚ)) =
        -(((m + d : ℕ) : ℤ) - ((k - 1 - j : ℕ) : ℤ) : ℚ) := by
    intro j hj
    have hjk : j ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    have hdk : d ≤ k - 1 := Nat.le_pred_of_lt hd
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    push_cast [Nat.cast_sub hjk, Nat.cast_sub hdk]
    ring
  rw [Finset.prod_congr rfl hterm]
  have hbij : (∏ j ∈ Finset.range k, (-(((m + d : ℕ) : ℤ) - ((k - 1 - j : ℕ) : ℤ) : ℚ))) =
      ∏ j ∈ Finset.range k, (-(((m + d : ℕ) : ℤ) - (j : ℤ) : ℚ)) := by
    refine Finset.prod_bij (fun j _ => k - 1 - j)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h => by
        have h1 := Finset.mem_range.mp hj₁
        have h2 := Finset.mem_range.mp hj₂
        omega)
      (fun j hj => ⟨k - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ => rfl)
  rw [hbij, Finset.prod_neg, Finset.card_range]
  have hprod : (∏ j ∈ Finset.range k, (((m + d : ℕ) : ℤ) - (j : ℤ) : ℚ)) =
      (Nat.descFactorial (m + d) k : ℚ) := by
    by_cases hmd : m + d < k
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hmd, Nat.cast_zero]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr hmd) (by simp)
    · have hle : k ≤ m + d := Nat.le_of_not_lt hmd
      have hpn : (∏ j ∈ Finset.range k, (((m + d : ℕ) : ℤ) - (j : ℤ) : ℚ)) =
          ((∏ j ∈ Finset.range k, (m + d - j) : ℕ) : ℚ) := by
        rw [Nat.cast_prod]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hjk : j ≤ m + d := le_trans (le_of_lt (Finset.mem_range.mp hj)) hle
        rw [Nat.cast_sub hjk]
        norm_num
      rw [hpn, Nat.descFactorial_eq_prod_range]
  rw [hprod, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

noncomputable def negVar (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-1 : ℚ) ^ n * PowerSeries.coeff n f

lemma coeff_negVar (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (negVar f) = (-1 : ℚ) ^ n * PowerSeries.coeff n f := by
  simp [negVar]

lemma negVar_negVar (f : PowerSeries ℚ) : negVar (negVar f) = f := by
  ext n
  rw [coeff_negVar, coeff_negVar, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

lemma negVar_X : negVar (PowerSeries.X : PowerSeries ℚ) = -PowerSeries.X := by
  ext n
  rw [coeff_negVar, map_neg]
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [PowerSeries.coeff_X, hn]

lemma negVar_sub (f g : PowerSeries ℚ) : negVar (f - g) = negVar f - negVar g := by
  ext n
  simp only [coeff_negVar, map_sub]
  ring

lemma negVar_add (f g : PowerSeries ℚ) : negVar (f + g) = negVar f + negVar g := by
  ext n
  simp only [coeff_negVar, map_add]
  ring

lemma eq_of_comm_inv {R : Type*} [CommMonoid R] {a u b : R} (hau : a * u = 1) (hub : u * b = 1) :
    a = b :=
  calc a = a * 1 := (mul_one a).symm
    _ = a * (u * b) := by rw [hub]
    _ = (a * u) * b := (mul_assoc a u b).symm
    _ = 1 * b := by rw [hau]
    _ = b := one_mul b

theorem palindromic_of_zigZag_eq_alt
    (zigZag : ℕ → ℕ → ℕ)
    (hz0 : ∀ m : ℕ, zigZag 0 m = 1)
    (hzm0 : ∀ n : ℕ, 1 ≤ n → zigZag n 0 = 0)
    (halt : ∀ {n m : ℕ}, 2 ≤ n → 1 ≤ m →
      (zigZag (n - 2) m : ℤ) =
        ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (zigZag k (m - 1) : ℤ) * (zigZag (n - 1 - k) m : ℤ))
    (c : ℕ → ℕ → ℕ)
    (hc_eval : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m →
      ∑ d ∈ Finset.range k, c k d * Nat.choose (m + k - 1 - d) k = zigZag k m)
    {n : ℕ} (hn : 2 ≤ n) :
    c n (n - 1) = 0 ∧ ∀ d : ℕ, d ≤ n - 2 → c n d = c n (n - 2 - d) := by
  let seq : ℕ → Polynomial ℚ := fun k =>
    if k = 0 then 1
    else ∑ d ∈ Finset.range k, Polynomial.C (c k d : ℚ) * descBinomPoly k d
  have hseq0 : ∀ x : ℚ, (seq 0).eval x = 1 := fun x => by simp [seq]
  have hseq_pos_nat : ∀ k m : ℕ, 1 ≤ k → 1 ≤ m → (seq k).eval (m : ℚ) = (zigZag k m : ℚ) := by
    intro k m hk hm
    dsimp only [seq]
    rw [if_neg (by omega), Polynomial.eval_finsetSum]
    have hterm : ∀ d ∈ Finset.range k,
        (Polynomial.C (c k d : ℚ) * descBinomPoly k d).eval (m : ℚ) =
          (c k d : ℚ) * (Nat.choose (m + k - 1 - d) k : ℚ) := by
      intro d hd
      rw [Polynomial.eval_mul, Polynomial.eval_C, descBinomPoly_eval_nat hk (Finset.mem_range.mp hd) hm]
    rw [Finset.sum_congr rfl hterm]
    have hnat := congrArg (Nat.cast (R := ℚ)) (hc_eval k m hk hm)
    push_cast at hnat
    exact hnat
  have hseq_nat : ∀ k m : ℕ, 1 ≤ m → (seq k).eval (m : ℚ) = (zigZag k m : ℚ) := by
    intro k m hm
    rcases eq_or_ne k 0 with rfl | hk
    · rw [hseq0, hz0 m, Nat.cast_one]
    · exact hseq_pos_nat k m (Nat.pos_of_ne_zero hk) hm
  have hseq_zero : ∀ k : ℕ, 1 ≤ k → (seq k).eval 0 = 0 := by
    intro k hk
    dsimp only [seq]
    rw [if_neg (by omega), Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Polynomial.eval_mul, descBinomPoly_eval_zero hk (Finset.mem_range.mp hd), mul_zero]
  have halt_poly : ∀ k : ℕ, 2 ≤ k →
      seq (k - 2) = ∑ j ∈ Finset.range k,
        Polynomial.C ((-1 : ℚ) ^ j) * (seq j).comp (Polynomial.X - 1) * seq (k - 1 - j) := by
    intro k hk
    apply Polynomial.eq_of_infinite_eval_eq
    let S : Set ℚ := Set.range fun m : ℕ => ((m + 1 : ℕ) : ℚ)
    have hS : S.Infinite := Set.infinite_range_of_injective fun a b h => by
      have := Nat.cast_injective (R := ℚ) h
      omega
    refine hS.mono fun x hx => ?_
    rcases hx with ⟨m, rfl⟩
    have hm1 : 1 ≤ m + 1 := by omega
    simp only [Set.mem_ofPred_eq]
    rw [Polynomial.eval_finsetSum]
    have hterm_rhs : ∀ j ∈ Finset.range k,
        (Polynomial.C ((-1 : ℚ) ^ j) * (seq j).comp (Polynomial.X - 1) * seq (k - 1 - j)).eval ((m + 1 : ℕ) : ℚ) =
          (-1 : ℚ) ^ j * (seq j).eval ((m + 1 : ℕ) - 1 : ℚ) * (seq (k - 1 - j)).eval ((m + 1 : ℕ) : ℚ) := by
      intro j _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [Finset.sum_congr rfl hterm_rhs, hseq_nat (k - 2) (m + 1) hm1]
    have hm_sub : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
    simp_rw [hm_sub, hseq_nat _ (m + 1) hm1]
    have hright : ∀ j ∈ Finset.range k,
        (-1 : ℚ) ^ j * (seq j).eval (m : ℚ) * (zigZag (k - 1 - j) (m + 1) : ℚ) =
          (-1 : ℚ) ^ j * (zigZag j m : ℚ) * (zigZag (k - 1 - j) (m + 1) : ℚ) := by
      intro j _
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Nat.cast_zero]
        rcases eq_or_ne j 0 with rfl | hj0
        · rw [hseq0, hz0 0, Nat.cast_one]
        · rw [hseq_zero j (Nat.pos_of_ne_zero hj0), hzm0 j (Nat.pos_of_ne_zero hj0), Nat.cast_zero]
      · rw [hseq_nat j m (Nat.pos_of_ne_zero hm0)]
    rw [Finset.sum_congr rfl hright]
    have hz := congrArg (Int.cast (R := ℚ)) (halt (n := k) (m := m + 1) hk hm1)
    push_cast at hz
    simpa using hz
  let F : ℚ → PowerSeries ℚ := fun x => PowerSeries.mk fun k => (seq k).eval x
  let Fn : ℚ → PowerSeries ℚ := fun x => negVar (F x)
  have hF0 : F 0 = 1 := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp [F, hseq0]
    · simp [F, hseq_zero k (Nat.pos_of_ne_zero hk), PowerSeries.coeff_one, hk]
  have hGF_inv : ∀ x : ℚ, (Fn (x - 1) - PowerSeries.X) * F x = 1 := by
    intro x
    ext k
    rcases k with _ | k
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub,
        PowerSeries.constantCoeff_X, sub_zero, map_one]
      have hc1 : PowerSeries.constantCoeff (Fn (x - 1)) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [Fn, coeff_negVar, F, hseq0]
      have hc2 : PowerSeries.constantCoeff (F x) = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        simp [F, hseq0]
      rw [hc1, hc2, mul_one]
    · rw [sub_mul, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b => PowerSeries.coeff a (Fn (x - 1)) * PowerSeries.coeff b (F x)) (k + 1)]
      rw [PowerSeries.coeff_succ_X_mul]
      have hterm : ∀ j ∈ Finset.range (k + 2),
          PowerSeries.coeff j (Fn (x - 1)) * PowerSeries.coeff (k + 1 - j) (F x) =
            (-1 : ℚ) ^ j * (seq j).eval (x - 1) * (seq (k + 1 - j)).eval x := by
        intro j _
        simp only [Fn, coeff_negVar, F, PowerSeries.coeff_mk, mul_assoc]
      have hsum_k := congrArg (Polynomial.eval x) (halt_poly (k + 2) (by omega))
      rw [Polynomial.eval_finsetSum] at hsum_k
      have hterm_k : ∀ j ∈ Finset.range (k + 2),
          (Polynomial.C ((-1 : ℚ) ^ j) * (seq j).comp (Polynomial.X - 1) * seq (k + 2 - 1 - j)).eval x =
            (-1 : ℚ) ^ j * (seq j).eval (x - 1) * (seq (k + 1 - j)).eval x := by
        intro j _
        have hsub_one : k + 2 - 1 = k + 1 := by omega
        rw [hsub_one]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
      rw [Finset.sum_congr rfl hterm_k, Nat.add_sub_cancel] at hsum_k
      rw [Finset.sum_congr rfl hterm, ← hsum_k]
      simp [F]
  have hsym : ∀ m : ℕ, Fn (-(m : ℚ) - 1) = F (m : ℚ) + PowerSeries.X := by
    intro m
    induction m with
    | zero =>
      have h1 := hGF_inv 0
      rw [zero_sub, hF0, mul_one] at h1
      calc Fn (-0 - 1) = Fn (-1) := by ring_nf
        _ = 1 + PowerSeries.X := eq_add_of_sub_eq h1
        _ = F 0 + PowerSeries.X := by rw [hF0]
    | succ m ih =>
      have hpos := hGF_inv ((m + 1 : ℕ) : ℚ)
      have hm_sub : ((m + 1 : ℕ) : ℚ) - 1 = (m : ℚ) := by push_cast; ring
      rw [hm_sub] at hpos
      have hneg := hGF_inv (-((m : ℚ) + 1))
      have hneg_sub : -((m : ℚ) + 1) - 1 = -((m + 1 : ℕ) : ℚ) - 1 := by push_cast; ring
      rw [hneg_sub] at hneg
      have hih_flip : F (-((m : ℚ) + 1)) = Fn (m : ℚ) - PowerSeries.X := by
        have h1 := congrArg negVar ih
        rw [show -(m : ℚ) - 1 = -((m : ℚ) + 1) by ring] at h1
        dsimp only [Fn] at h1 ⊢
        rw [negVar_negVar, negVar_add, negVar_X, ← sub_eq_add_neg] at h1
        exact h1
      rw [hih_flip] at hneg
      have hL : Fn (-((m + 1 : ℕ) : ℚ) - 1) - PowerSeries.X = F ((m + 1 : ℕ) : ℚ) :=
        eq_of_comm_inv hneg hpos
      exact eq_add_of_sub_eq hL
  have hpal_eval : ∀ m : ℕ, (-1 : ℚ) ^ n * (seq n).eval (-((m + 1 : ℕ) : ℚ)) =
      (seq n).eval (m : ℚ) := by
    intro m
    have hcoeff := congrArg (PowerSeries.coeff n) (hsym m)
    have hXn : PowerSeries.coeff n (PowerSeries.X : PowerSeries ℚ) = 0 := by
      simp [PowerSeries.coeff_X, show n ≠ 1 by omega]
    simp only [map_add, hXn, add_zero, Fn, coeff_negVar, F, PowerSeries.coeff_mk] at hcoeff
    have hpow_eq : -(m : ℚ) - 1 = -((m + 1 : ℕ) : ℚ) := by push_cast; ring
    rwa [hpow_eq] at hcoeff
  have hlast : c n (n - 1) = 0 := by
    have h0 := hpal_eval 0
    rw [zero_add, Nat.cast_one, Nat.cast_zero, hseq_zero n (by omega)] at h0
    have hleft : (-1 : ℚ) ^ n * (seq n).eval (-1 : ℚ) = (c n (n - 1) : ℚ) := by
      dsimp only [seq]
      rw [if_neg (by omega), Polynomial.eval_finsetSum]
      have hterm : ∀ d ∈ Finset.range n,
          (Polynomial.C (c n d : ℚ) * descBinomPoly n d).eval (-1 : ℚ) =
            (c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (1 + d) n : ℚ)) := by
        intro d hd
        rw [Polynomial.eval_mul, Polynomial.eval_C]
        conv_lhs =>
          rw [show (-1 : ℚ) = -((1 : ℕ) : ℚ) by norm_num,
            descBinomPoly_eval_neg (by omega) (Finset.mem_range.mp hd) le_rfl]
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      have hterm2 : ∀ d ∈ Finset.range n,
          (-1 : ℚ) ^ n * ((c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (1 + d) n : ℚ))) =
            if d = n - 1 then (c n (n - 1) : ℚ) else 0 := by
        intro d hd
        have hd_lt : d < n := Finset.mem_range.mp hd
        have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        by_cases hdn : d = n - 1
        · subst hdn
          have h1d : 1 + (n - 1) = n := by omega
          rw [if_pos rfl, h1d, Nat.choose_self, Nat.cast_one, mul_one]
          calc (-1 : ℚ) ^ n * ((c n (n - 1) : ℚ) * (-1 : ℚ) ^ n) =
                ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * (c n (n - 1) : ℚ) := by ring
            _ = (c n (n - 1) : ℚ) := by rw [hsq, one_mul]
        · rw [if_neg hdn]
          have hch0 : Nat.choose (1 + d) n = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hch0, Nat.cast_zero, mul_zero, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_range.mpr (by omega))]
    rw [hleft] at h0
    exact Nat.cast_injective h0
  refine ⟨hlast, ?_⟩
  have hsum_eq : ∀ m : ℕ, 1 ≤ m →
      ∑ d ∈ Finset.range (n - 1), c n d * Nat.choose (m + 1 + d) n =
        ∑ e ∈ Finset.range (n - 1), c n (n - 2 - e) * Nat.choose (m + 1 + e) n := by
    intro m hm
    have hm1 := hpal_eval m
    have hsplit_rng : Finset.range n = insert (n - 1) (Finset.range (n - 1)) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, Finset.range_add_one]
    have hL : (-1 : ℚ) ^ n * (seq n).eval (-((m + 1 : ℕ) : ℚ)) =
        ∑ d ∈ Finset.range (n - 1), (c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ) := by
      dsimp only [seq]
      rw [if_neg (by omega), Polynomial.eval_finsetSum]
      have hterm : ∀ d ∈ Finset.range n,
          (Polynomial.C (c n d : ℚ) * descBinomPoly n d).eval (-((m + 1 : ℕ) : ℚ)) =
            (c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (m + 1 + d) n : ℚ)) := by
        intro d hd
        rw [Polynomial.eval_mul, Polynomial.eval_C,
          descBinomPoly_eval_neg (by omega) (Finset.mem_range.mp hd) (by omega)]
      rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      have hterm2 : ∀ d ∈ Finset.range n,
          (-1 : ℚ) ^ n * ((c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (m + 1 + d) n : ℚ))) =
            (c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ) := by
        intro d _
        have hsq : (-1 : ℚ) ^ n * (-1 : ℚ) ^ n = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℚ) ^ n * ((c n d : ℚ) * ((-1 : ℚ) ^ n * (Nat.choose (m + 1 + d) n : ℚ))) =
              ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) * ((c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ)) := by ring
          _ = (c n d : ℚ) * (Nat.choose (m + 1 + d) n : ℚ) := by rw [hsq, one_mul]
      rw [Finset.sum_congr rfl hterm2, hsplit_rng, Finset.sum_insert Finset.notMem_range_self,
        hlast, Nat.cast_zero, zero_mul, zero_add]
    have hR : (seq n).eval (m : ℚ) =
        ∑ e ∈ Finset.range (n - 1), (c n (n - 2 - e) : ℚ) * (Nat.choose (m + 1 + e) n : ℚ) := by
      rw [hseq_pos_nat n m (by omega) hm]
      have hc := hc_eval n m (by omega) hm
      rw [hsplit_rng, Finset.sum_insert Finset.notMem_range_self, hlast, zero_mul, zero_add] at hc
      rw [← hc]
      push_cast
      refine Finset.sum_bij (fun d _ => n - 2 - d)
        (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
        (fun d₁ hd₁ d₂ hd₂ h => by
          have h1 := Finset.mem_range.mp hd₁
          have h2 := Finset.mem_range.mp hd₂
          omega)
        (fun e he => ⟨n - 2 - e, Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega),
          by have := Finset.mem_range.mp he; omega⟩)
        (fun d hd => by
          have hd1 := Finset.mem_range.mp hd
          have hidx : m + n - 1 - d = m + 1 + (n - 2 - d) := by omega
          have hidx2 : n - 2 - (n - 2 - d) = d := by omega
          rw [hidx]
          nth_rw 1 [← hidx2])
    rw [hL, hR] at hm1
    exact Nat.cast_injective (R := ℚ) (by push_cast; exact hm1)
  have hstrong : ∀ t : ℕ, t ≤ n - 2 → c n (n - 2 - t) = c n t := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      let k := n - 2 - t
      let m := t + 1
      have hm : 1 ≤ m := by omega
      have hk_lt : k < n - 1 := by omega
      have hs := hsum_eq m hm
      have hsplit : ∀ f : ℕ → ℕ,
          (∑ e ∈ Finset.range (n - 1), f e * Nat.choose (m + 1 + e) n) =
            (∑ e ∈ Finset.range k, f e * Nat.choose (m + 1 + e) n) +
              f k * Nat.choose (m + 1 + k) n +
              ∑ e ∈ Finset.Ico (k + 1) (n - 1), f e * Nat.choose (m + 1 + e) n := by
        intro f
        have hI1 : Finset.range (n - 1) = Finset.range (k + 1) ∪ Finset.Ico (k + 1) (n - 1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) (n - 1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
        rw [hI1, Finset.sum_union hdisj, Finset.sum_range_succ]
      rw [hsplit (fun e => c n e), hsplit (fun e => c n (n - 2 - e))] at hs
      have heq_above : (∑ e ∈ Finset.Ico (k + 1) (n - 1), c n e * Nat.choose (m + 1 + e) n) =
          ∑ e ∈ Finset.Ico (k + 1) (n - 1), c n (n - 2 - e) * Nat.choose (m + 1 + e) n := by
        refine Finset.sum_congr rfl fun e he => ?_
        have he1 := (Finset.mem_Ico.mp he).1
        have he2 : e < n - 1 := (Finset.mem_Ico.mp he).2
        have hk_def : k = n - 2 - t := rfl
        have he_rev : n - 2 - e < t := by omega
        have ih_e := ih (n - 2 - e) he_rev (by omega)
        have he_rev2 : n - 2 - (n - 2 - e) = e := by omega
        rw [he_rev2] at ih_e
        rw [ih_e]
      have hzero_below : ∀ f : ℕ → ℕ,
          ∑ e ∈ Finset.range k, f e * Nat.choose (m + 1 + e) n = 0 := by
        intro f
        refine Finset.sum_eq_zero fun e he => ?_
        have _hel : e < k := Finset.mem_range.mp he
        have hlt : m + 1 + e < n := by dsimp only [m, k] at *; omega
        rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
      have hmid : m + 1 + k = n := by dsimp only [m, k]; omega
      rw [hzero_below, hzero_below, zero_add, zero_add, heq_above, hmid, Nat.choose_self,
        mul_one, mul_one] at hs
      have hk_rev : n - 2 - k = t := by dsimp only [k]; omega
      rw [hk_rev] at hs
      exact Nat.add_right_cancel hs
  intro d hd
  have h1 := hstrong (n - 2 - d) (by omega)
  have h2 : n - 2 - (n - 2 - d) = d := by omega
  rwa [h2] at h1

lemma sum_pow_sub_eq_sum_pow_add_one
    {α : Type*} (S : Finset α) (f : α → ℕ) (n : ℕ) (_hn : 2 ≤ n)
    (hbd : ∀ a ∈ S, f a < n)
    (hlast : (S.filter fun a => f a = n - 1).card = 0)
    (hsym : ∀ d : ℕ, d ≤ n - 2 →
      (S.filter fun a => f a = d).card = (S.filter fun a => f a = n - 2 - d).card) :
    ∑ a ∈ S, (Polynomial.X : Polynomial ℤ) ^ (n - 1 - f a) =
      ∑ a ∈ S, (Polynomial.X : Polynomial ℤ) ^ (f a + 1) := by
  have hmaps : ∀ a ∈ S, f a ∈ Finset.range (n - 1) := by
    intro a ha
    have hlt := hbd a ha
    have hne : f a ≠ n - 1 := by
      intro heq
      have hpos : 0 < (S.filter fun x => f x = n - 1).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, heq⟩⟩
      omega
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun a => (Polynomial.X : Polynomial ℤ) ^ (n - 1 - f a)),
      ← Finset.sum_fiberwise_of_maps_to hmaps (fun a => (Polynomial.X : Polynomial ℤ) ^ (f a + 1))]
  have hL : (∑ d ∈ Finset.range (n - 1),
      ∑ a ∈ S.filter (fun a => f a = d), (Polynomial.X : Polynomial ℤ) ^ (n - 1 - f a)) =
      ∑ d ∈ Finset.range (n - 1),
        ((S.filter (fun a => f a = d)).card : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) ^ (n - 1 - d) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul]
  have hR : (∑ d ∈ Finset.range (n - 1),
      ∑ a ∈ S.filter (fun a => f a = d), (Polynomial.X : Polynomial ℤ) ^ (f a + 1)) =
      ∑ d ∈ Finset.range (n - 1),
        ((S.filter (fun a => f a = d)).card : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) ^ (d + 1) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hL, hR]
  refine Finset.sum_bij (fun d _ => n - 2 - d)
    (fun d hd => Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega))
    (fun d₁ hd₁ d₂ hd₂ h => by
      have h1 := Finset.mem_range.mp hd₁
      have h2 := Finset.mem_range.mp hd₂
      omega)
    (fun e he => ⟨n - 2 - e, Finset.mem_range.mpr (by have := Finset.mem_range.mp he; omega),
      by have := Finset.mem_range.mp he; omega⟩)
    (fun d hd => ?_)
  have hd1 := Finset.mem_range.mp hd
  rw [hsym d (by omega)]
  have hexp : n - 1 - d = (n - 2 - d) + 1 := by omega
  rw [hexp]

end Part2Palin


section Gluing

open scoped Classical
open OMA.S_arxiv_2510_22385

private lemma glue_permBigDes_lt {n : ℕ} (hn : 1 ≤ n) (w : Equiv.Perm (Fin n)) :
    permBigDes w < n := by
  have hsub : (Finset.univ : Finset (Fin n)).filter
      (fun (i : Fin n) => ∃ h : (i : ℕ) + 1 < n, (w ⟨(i : ℕ) + 1, h⟩ : ℕ) + 1 < (w i : ℕ)) ⊆
      (Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with ⟨h, _⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro heq
    have hv := congrArg Fin.val heq
    dsimp at hv
    omega
  have hle : permBigDes w ≤ ((Finset.univ : Finset (Fin n)).erase ⟨n - 1, by omega⟩).card :=
    Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hle
  omega

private lemma isJacobiList_zigzag_iff_alt :
    ∀ l : List ℕ, Part2ZigZag.IsJacobiList l ↔ Part2Alt.IsJacobiList l := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp [Part2ZigZag.IsJacobiList, Part2Alt.IsJacobiList]
    | cons x xs =>
      simp only [Part2ZigZag.IsJacobiList, Part2Alt.IsJacobiList]
      refine exists_congr fun p => ?_
      have hlen1 : ((x :: xs).take p.val).length < k := by
        simp [← hn]; have := p.isLt; simp at this; omega
      have hlen2 : ((x :: xs).drop (p.val + 1)).length < k := by
        simp [← hn]
      rw [ih _ hlen1 _ rfl, ih _ hlen2 _ rfl]

private lemma isJn_zigzag_iff_alt {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    Part2ZigZag.IsJn γ ↔ Part2Alt.IsJn γ :=
  isJacobiList_zigzag_iff_alt _

private noncomputable def cJ (k d : ℕ) : ℕ :=
  (((Finset.univ : Finset (Equiv.Perm (Fin k))).filter Part2ZigZag.IsJn).filter
    fun γ => permDes γ⁻¹ = d).card

private lemma cJ_eval (k m : ℕ) (hk : 1 ≤ k) (_hm : 1 ≤ m) :
    ∑ d ∈ Finset.range k, cJ k d * Nat.choose (m + k - 1 - d) k =
      Part2ZigZag.zigZag k m := by
  rw [← Part2ZigZag.PJ_eq_zigZag k m, Part2ZigZag.PJ, if_neg (by omega)]
  have hmaps : ∀ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))).filter Part2ZigZag.IsJn,
      permDes γ⁻¹ ∈ Finset.range k :=
    fun γ _ => Finset.mem_range.mpr (Part2ZigZag.permDes_lt hk γ⁻¹)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun γ => Nat.choose (m + k - 1 - permDes γ⁻¹) k)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hconst : ∀ γ ∈ ((Finset.univ : Finset (Equiv.Perm (Fin k))).filter Part2ZigZag.IsJn).filter
      (fun γ => permDes γ⁻¹ = d),
      Nat.choose (m + k - 1 - permDes γ⁻¹) k = Nat.choose (m + k - 1 - d) k := by
    intro γ hγ
    rw [(Finset.mem_filter.mp hγ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  rfl

private lemma tildeTreeInvEnum_eq_alt (n : ℕ) (hn : 2 ≤ n) :
    tildeTreeInvEnum n (-1) =
      ∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
        Polynomial.X ^ (permBigDes w⁻¹ + 1) := by
  rw [Part2Alt.tildeTreeInvEnum_eq_jacobi n (by omega)]
  have hS : (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2Alt.IsJn =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.IsJn := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isJn_zigzag_iff_alt]
  rw [hS]
  have hpal := Part2Palin.palindromic_of_zigZag_eq_alt
    Part2ZigZag.zigZag Part2ZigZag.zigZag_zero_left
    (fun k hk => Part2ZigZag.zigZag_zero_right hk)
    (fun {k m} hk hm => Part2ZigZag.zigZag_eq_alt hk hm)
    cJ cJ_eval hn
  have hsub := Part2Palin.sum_pow_sub_eq_sum_pow_add_one
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.IsJn)
    (fun γ => permDes γ⁻¹) n hn
    (fun γ _ => Part2ZigZag.permDes_lt (by omega) γ⁻¹)
    hpal.1 hpal.2
  rw [hsub]
  have hL : (∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.IsJn,
      (Polynomial.X : Polynomial ℤ) ^ (permDes γ⁻¹ + 1)) =
      (∑ γ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.IsJn,
        (Polynomial.X : Polynomial ℤ) ^ permDes γ⁻¹) * Polynomial.X := by
    simp only [pow_succ, Finset.sum_mul]
  have hR : (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
      (Polynomial.X : Polynomial ℤ) ^ (permBigDes w⁻¹ + 1)) =
      (∑ w ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt,
        (Polynomial.X : Polynomial ℤ) ^ permBigDes w⁻¹) * Polynomial.X := by
    simp only [pow_succ, Finset.sum_mul]
  rw [hL, hR]
  congr 1
  refine Part2PAlt.poly_eq_of_choose_eq
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter Part2ZigZag.IsJn)
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAlt)
    (fun γ => permDes γ⁻¹) (fun w => permBigDes w⁻¹) n (by omega)
    (fun γ _ => Part2ZigZag.permDes_lt (by omega) γ⁻¹)
    (fun w _ => glue_permBigDes_lt (by omega) w⁻¹)
    fun m hm => ?_
  have h1 := Part2ZigZag.PJ_eq_zigZag n m
  have h2 := Part2PAlt.PAlt_eq_zigZag n m
  rw [Part2ZigZag.PJ, if_neg (by omega)] at h1
  rw [Part2PAlt.PAlt, if_neg (by omega)] at h2
  have hz : Part2ZigZag.zigZag n m = Part2PAlt.zigZag n m := rfl
  omega

end Gluing

open OMA.S_arxiv_2510_22385 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_22385.main :=
  ⟨Part1Simsun.part1_simsun, tildeTreeInvEnum_eq_alt⟩

