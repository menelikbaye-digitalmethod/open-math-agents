import OMAStatements.S_mo_345080

namespace OMA.P_mo_345080

open OMA.S_mo_345080

section TreeBasics

open Classical

variable {V : Type*} {T : SimpleGraph V}

private lemma getElem_support_eq_getVert {a b : V} (w : T.Walk a b) {i : ℕ}
    (hi : i < w.support.length) :
    w.support[i]'hi = w.getVert i := by
  induction w generalizing i with
  | nil =>
    cases i with
    | zero => rfl
    | succ i' => simp at hi
  | @cons x y z hxy w' ih =>
    cases i with
    | zero => rfl
    | succ i' =>
      simp only [SimpleGraph.Walk.support_cons, List.getElem_cons_succ,
        SimpleGraph.Walk.getVert_cons_succ]
      exact ih (by simp only [SimpleGraph.Walk.support_cons, List.length_cons] at hi; omega)

private lemma idxOf_getElem_le {α : Type*} [DecidableEq α] (l : List α) {i : ℕ} (hi : i < l.length) :
    l.idxOf (l[i]'hi) ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i' =>
      simp only [List.getElem_cons_succ, List.idxOf_cons]
      cases h : (a == t[i']'(by simpa using hi))
      · simp only [cond_false]
        exact Nat.succ_le_succ (ih (by simpa using hi))
      · simp only [cond_true]
        exact Nat.zero_le _

private lemma idxOf_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · have hne : f x ≠ f a := fun heq => h (hf heq)
      have h1 : (x == a) = false := beq_false_of_ne h
      have h2 : (f x == f a) = false := beq_false_of_ne hne
      simp [h1, h2, ih]

private lemma getVert_concat_length {a b c : V} (p : T.Walk a b) (h : T.Adj b c) :
    (p.concat h).getVert p.length = b := by
  induction p with
  | nil => rfl
  | @cons x y z hxy p' ih =>
    simpa [SimpleGraph.Walk.concat_cons, SimpleGraph.Walk.getVert_cons_succ] using ih h

private noncomputable def treePath (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

private lemma treePath_isPath (hT : T.IsTree) (u v : V) : (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

private lemma treePath_unique (hT : T.IsTree) {u v : V} (p : T.Walk u v) (hp : p.IsPath) :
    p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

private noncomputable def treeDepth (hT : T.IsTree) (r v : V) : ℕ :=
  (treePath hT r v).length

private lemma treeDepth_self (hT : T.IsTree) (r : V) : treeDepth hT r r = 0 := by
  unfold treeDepth
  rw [← treePath_unique hT .nil SimpleGraph.Walk.IsPath.nil]
  rfl

private lemma treeDepth_adj (hT : T.IsTree) (r : V) {u v : V} (h : T.Adj u v) :
    treeDepth hT r v = treeDepth hT r u + 1 ∨ treeDepth hT r u = treeDepth hT r v + 1 := by
  by_cases hv : v ∈ (treePath hT r u).support
  · right
    have hp := treePath_isPath hT r u
    have htake : ((treePath hT r u).takeUntil v hv).IsPath := hp.takeUntil hv
    have hdrop : ((treePath hT r u).dropUntil v hv).IsPath := hp.dropUntil hv
    have heq1 : (treePath hT r u).takeUntil v hv = treePath hT r v :=
      treePath_unique hT _ htake
    have hedge : (SimpleGraph.Walk.cons h.symm .nil).IsPath := by
      simp [SimpleGraph.Walk.cons_isPath_iff, h.ne']
    have heq2 : (treePath hT r u).dropUntil v hv = SimpleGraph.Walk.cons h.symm .nil := by
      rw [treePath_unique hT _ hdrop, treePath_unique hT _ hedge]
    have hspec := SimpleGraph.Walk.take_spec (treePath hT r u) hv
    have hlen := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append, heq1, heq2] at hlen
    exact hlen.symm
  · left
    have hcat : ((treePath hT r u).concat h).IsPath :=
      (treePath_isPath hT r u).concat hv h
    have heq : (treePath hT r u).concat h = treePath hT r v :=
      treePath_unique hT _ hcat
    unfold treeDepth
    rw [← heq, SimpleGraph.Walk.length_concat]

private lemma not_mem_treePath_of_depth_lt (hT : T.IsTree) (r : V) {u v : V}
    (hlt : treeDepth hT r v < treeDepth hT r u) : u ∉ (treePath hT r v).support := by
  intro hu
  have htake := (treePath_isPath hT r v).takeUntil hu
  have heq := treePath_unique hT _ htake
  have hle : ((treePath hT r v).takeUntil u hu).length ≤ (treePath hT r v).length := by
    have hspec := SimpleGraph.Walk.take_spec (treePath hT r v) hu
    have hlen := congrArg SimpleGraph.Walk.length hspec
    rw [SimpleGraph.Walk.length_append] at hlen
    omega
  rw [heq] at hle
  exact absurd hle (not_le_of_gt hlt)

private lemma treePath_concat_of_depth_succ (hT : T.IsTree) (r : V) {u v : V}
    (h : T.Adj u v) (hd : treeDepth hT r u = treeDepth hT r v + 1) :
    (treePath hT r v).concat h.symm = treePath hT r u := by
  have hu : u ∉ (treePath hT r v).support :=
    not_mem_treePath_of_depth_lt hT r (by omega)
  exact treePath_unique hT _ ((treePath_isPath hT r v).concat hu h.symm)

private lemma parent_unique (hT : T.IsTree) (r : V) {u v₁ v₂ : V}
    (h₁ : T.Adj u v₁) (h₂ : T.Adj u v₂)
    (hd₁ : treeDepth hT r u = treeDepth hT r v₁ + 1)
    (hd₂ : treeDepth hT r u = treeDepth hT r v₂ + 1) : v₁ = v₂ := by
  have hp₁ := treePath_concat_of_depth_succ hT r h₁ hd₁
  have hp₂ := treePath_concat_of_depth_succ hT r h₂ hd₂
  have heq : (treePath hT r v₁).concat h₁.symm = (treePath hT r v₂).concat h₂.symm :=
    hp₁.trans hp₂.symm
  have hlen : (treePath hT r v₁).length = (treePath hT r v₂).length := by
    unfold treeDepth at hd₁ hd₂; omega
  have hgv := congrArg (fun p => p.getVert (treePath hT r v₁).length) heq
  rw [getVert_concat_length, hlen, getVert_concat_length] at hgv
  exact hgv

private lemma treeDepth_iso {W : Type*} {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (e : T₁ ≃g T₂) (r v : V) :
    treeDepth hT₂ (e r) (e v) = treeDepth hT₁ r v := by
  have hp : ((treePath hT₁ r v).map e.toHom).IsPath :=
    (treePath_isPath hT₁ r v).map e.injective
  have heq := treePath_unique hT₂ _ hp
  change (treePath hT₂ (e.toHom r) (e.toHom v)).length = (treePath hT₁ r v).length
  rw [← heq, SimpleGraph.Walk.length_map]

private lemma adj_mem_edges_of_mem_support (hT : T.IsTree) {a b u v : V}
    (w : T.Walk a b) (hu : u ∈ w.support) (hv : v ∈ w.support) (hadj : T.Adj u v) :
    s(u, v) ∈ w.edges := by
  let w₁ := w.dropUntil u hu
  by_cases hv₁ : v ∈ w₁.support
  · let w₂ := w₁.takeUntil v hv₁
    have hpath : (SimpleGraph.Walk.cons hadj .nil).IsPath := by
      simp [SimpleGraph.Walk.cons_isPath_iff, hadj.ne]
    have htp : w₂.toPath.1 = SimpleGraph.Walk.cons hadj .nil := by
      rw [treePath_unique hT w₂.toPath.1 w₂.toPath.2, treePath_unique hT _ hpath]
    have hmem : s(u, v) ∈ w₂.toPath.1.edges := by
      rw [htp]
      simp
    have hsub1 := SimpleGraph.Walk.edges_toPath_subset_edges w₂ hmem
    have hspec2 := SimpleGraph.Walk.take_spec w₁ hv₁
    have hsub2 : s(u, v) ∈ w₁.edges := by
      rw [← hspec2, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ hsub1
    have hspec1 := SimpleGraph.Walk.take_spec w hu
    rw [← hspec1, SimpleGraph.Walk.edges_append]
    exact List.mem_append_right _ hsub2
  · have hspec1 := SimpleGraph.Walk.take_spec w hu
    have hv₀ : v ∈ (w.takeUntil u hu).support := by
      rw [← hspec1, SimpleGraph.Walk.support_append] at hv
      rcases List.mem_append.mp hv with h | h
      · exact h
      · exact absurd (List.mem_of_mem_tail h) hv₁
    let w₂ := (w.takeUntil u hu).dropUntil v hv₀
    have hpath : (SimpleGraph.Walk.cons hadj.symm .nil).IsPath := by
      simp [SimpleGraph.Walk.cons_isPath_iff, hadj.ne']
    have htp : w₂.toPath.1 = SimpleGraph.Walk.cons hadj.symm .nil := by
      rw [treePath_unique hT w₂.toPath.1 w₂.toPath.2, treePath_unique hT _ hpath]
    have hmem : s(u, v) ∈ w₂.toPath.1.edges := by
      rw [htp]
      simp [Sym2.eq_swap]
    have hsub1 := SimpleGraph.Walk.edges_toPath_subset_edges w₂ hmem
    have hspec2 := SimpleGraph.Walk.take_spec (w.takeUntil u hu) hv₀
    have hsub2 : s(u, v) ∈ (w.takeUntil u hu).edges := by
      rw [← hspec2, SimpleGraph.Walk.edges_append]
      exact List.mem_append_right _ hsub1
    rw [← hspec1, SimpleGraph.Walk.edges_append]
    exact List.mem_append_left _ hsub2

private lemma exists_step_of_mem_edges {a b u v : V} (w : T.Walk a b) (h : s(u, v) ∈ w.edges) :
    ∃ j < w.length,
      (w.getVert j = u ∧ w.getVert (j + 1) = v) ∨ (w.getVert j = v ∧ w.getVert (j + 1) = u) := by
  induction w with
  | nil => simp at h
  | @cons x y z hxy w' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with hhead | htail
    · refine ⟨0, Nat.succ_pos _, ?_⟩
      simp only [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_cons_succ]
      rw [Sym2.eq_iff] at hhead
      rcases hhead with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rcases ih htail with ⟨j, hj, hstep⟩
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      simpa [SimpleGraph.Walk.getVert_cons_succ] using hstep

private lemma walk_take_getVert {a b : V} (w : T.Walk a b) (t : ℕ) (ht : t ≤ w.length) :
    ∃ w' : T.Walk a (w.getVert t), w'.length = t ∧ ∀ i ≤ t, w'.getVert i = w.getVert i := by
  induction w generalizing t with
  | nil =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    exact ⟨.nil, rfl, fun i hi => by have := Nat.eq_zero_of_le_zero hi; subst this; rfl⟩
  | @cons x y z hxy w' ih =>
    cases t with
    | zero =>
      exact ⟨.nil, rfl, fun i hi => by have := Nat.eq_zero_of_le_zero hi; subst this; rfl⟩
    | succ t' =>
      rcases ih t' (Nat.le_of_succ_le_succ ht) with ⟨p, hplen, hpgv⟩
      refine ⟨.cons hxy p, by simp [hplen], fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i' => simpa [SimpleGraph.Walk.getVert_cons_succ] using hpgv i' (Nat.le_of_succ_le_succ hi)

end TreeBasics

section Encoding

open Classical

private lemma orderIsoOfFin_val_congr {n k : ℕ} {S₁ S₂ : Finset (Fin n)}
    (h : S₁ = S₂) (h₁ : S₁.card = k) (h₂ : S₂.card = k) (j : Fin k) :
    (S₁.orderIsoOfFin h₁ j).val = (S₂.orderIsoOfFin h₂ j).val := by
  subst h; rfl

private def firstIdx {k d : ℕ} (X : TreeWalk k d) (v : Fin X.n.val) : ℕ :=
  X.walk.support.idxOf v

private lemma getVert_firstIdx {k d : ℕ} (X : TreeWalk k d) (v : Fin X.n.val) :
    X.walk.getVert (firstIdx X v) = v := by
  have hmem := X.support_surj v
  have hlt : firstIdx X v < X.walk.support.length := List.idxOf_lt_length_of_mem hmem
  rw [← getElem_support_eq_getVert X.walk hlt]
  exact List.getElem_idxOf hlt

private lemma firstIdx_le_length {k d : ℕ} (X : TreeWalk k d) (v : Fin X.n.val) :
    firstIdx X v ≤ 2 * k := by
  have hlt : firstIdx X v < X.walk.support.length := List.idxOf_lt_length_of_mem (X.support_surj v)
  rw [SimpleGraph.Walk.length_support, X.length_eq] at hlt
  omega

private lemma firstIdx_le_of_getVert {k d : ℕ} (X : TreeWalk k d) {i : ℕ} (hi : i ≤ 2 * k) :
    firstIdx X (X.walk.getVert i) ≤ i := by
  have hi' : i < X.walk.support.length := by
    rw [SimpleGraph.Walk.length_support, X.length_eq]; omega
  have heq : X.walk.support[i]'hi' = X.walk.getVert i :=
    getElem_support_eq_getVert X.walk hi'
  unfold firstIdx
  rw [← heq]
  exact idxOf_getElem_le X.walk.support hi'

private lemma firstIdx_injective {k d : ℕ} (X : TreeWalk k d) :
    Function.Injective (firstIdx X) := by
  intro u v h
  rw [← getVert_firstIdx X u, ← getVert_firstIdx X v, h]

private lemma firstIdx_iso {k d : ℕ} {X₁ X₂ : TreeWalk k d}
    (e : X₁.T ≃g X₂.T) (he : X₁.walk.support.map e = X₂.walk.support) (v : Fin X₁.n.val) :
    firstIdx X₂ (e v) = firstIdx X₁ v := by
  unfold firstIdx
  rw [← he]
  exact idxOf_map_of_injective e.injective _ _

private lemma getVert_iso {k d : ℕ} {X₁ X₂ : TreeWalk k d}
    (e : X₁.T ≃g X₂.T) (he : X₁.walk.support.map e = X₂.walk.support)
    {i : ℕ} (hi : i ≤ 2 * k) :
    e (X₁.walk.getVert i) = X₂.walk.getVert i := by
  have hi1 : i < X₁.walk.support.length := by
    rw [SimpleGraph.Walk.length_support, X₁.length_eq]; omega
  have hi2 : i < X₂.walk.support.length := by
    rw [SimpleGraph.Walk.length_support, X₂.length_eq]; omega
  rw [← getElem_support_eq_getVert X₁.walk hi1,
      ← getElem_support_eq_getVert X₂.walk hi2]
  have := congrArg (fun l => l[i]?) he
  rw [List.getElem?_eq_getElem (by simpa using hi1),
      List.getElem?_eq_getElem hi2, List.getElem_map] at this
  exact Option.some.inj this

private noncomputable def isDown {k d : ℕ} (X : TreeWalk k d) (i : Fin (2 * k)) : Bool :=
  decide (treeDepth X.isTree X.root (X.walk.getVert i.val) <
    treeDepth X.isTree X.root (X.walk.getVert (i.val + 1)))

private lemma depth_step_of_isDown_true {k d : ℕ} (X : TreeWalk k d) (i : Fin (2 * k))
    (h : isDown X i = true) :
    treeDepth X.isTree X.root (X.walk.getVert (i.val + 1)) =
      treeDepth X.isTree X.root (X.walk.getVert i.val) + 1 := by
  have hadj : X.T.Adj (X.walk.getVert i.val) (X.walk.getVert (i.val + 1)) :=
    X.walk.adj_getVert_succ (by rw [X.length_eq]; exact i.isLt)
  have hlt : treeDepth X.isTree X.root (X.walk.getVert i.val) <
      treeDepth X.isTree X.root (X.walk.getVert (i.val + 1)) := by
    simpa [isDown] using h
  rcases treeDepth_adj X.isTree X.root hadj with h1 | h2
  · exact h1
  · omega

private lemma depth_step_of_isDown_false {k d : ℕ} (X : TreeWalk k d) (i : Fin (2 * k))
    (h : isDown X i = false) :
    treeDepth X.isTree X.root (X.walk.getVert i.val) =
      treeDepth X.isTree X.root (X.walk.getVert (i.val + 1)) + 1 := by
  have hadj : X.T.Adj (X.walk.getVert i.val) (X.walk.getVert (i.val + 1)) :=
    X.walk.adj_getVert_succ (by rw [X.length_eq]; exact i.isLt)
  have hle : ¬ (treeDepth X.isTree X.root (X.walk.getVert i.val) <
      treeDepth X.isTree X.root (X.walk.getVert (i.val + 1))) := by
    simpa [isDown] using h
  rcases treeDepth_adj X.isTree X.root hadj with h1 | h2
  · omega
  · exact h2

private lemma isDown_count_eq {k d : ℕ} (X : TreeWalk k d) :
    (Finset.univ.filter (fun i : Fin (2 * k) => isDown X i = true)).card = k := by
  have hsum : ∀ m ≤ 2 * k,
      (treeDepth X.isTree X.root (X.walk.getVert m) : ℤ) =
        ∑ i : Fin (2 * k), if i.val < m then (if isDown X i = true then (1 : ℤ) else -1) else 0 := by
    intro m hm
    induction m with
    | zero =>
      simp [SimpleGraph.Walk.getVert_zero, treeDepth_self]
    | succ m' ih =>
      have hm' : m' < 2 * k := hm
      let i0 : Fin (2 * k) := ⟨m', hm'⟩
      have hstep : (treeDepth X.isTree X.root (X.walk.getVert (m' + 1)) : ℤ) =
          (treeDepth X.isTree X.root (X.walk.getVert m') : ℤ) +
            (if isDown X i0 = true then (1 : ℤ) else -1) := by
        cases hb : isDown X i0 with
        | true =>
          have h := depth_step_of_isDown_true X i0 hb
          simp only [i0] at h
          simp only [↓reduceIte]
          omega
        | false =>
          have h := depth_step_of_isDown_false X i0 hb
          simp only [i0] at h
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
      rw [hstep, ih (Nat.le_of_lt hm')]
      have hsingle : (if isDown X i0 = true then (1 : ℤ) else -1) =
          ∑ i : Fin (2 * k), if i = i0 then (if isDown X i = true then (1 : ℤ) else -1) else 0 := by
        rw [Finset.sum_ite_eq' Finset.univ i0]
        simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hlt : i.val < m'
      · have hlt1 : i.val < m' + 1 := Nat.lt_succ_of_lt hlt
        have hne : i ≠ i0 := fun h => by subst h; exact Nat.lt_irrefl _ hlt
        simp [hlt, hlt1, hne]
      · by_cases heq : i.val = m'
        · have hi0 : i = i0 := Fin.ext heq
          subst hi0
          simp [i0]
        · have hgt : ¬ i.val < m' + 1 := by omega
          have hne : i ≠ i0 := fun h => heq (by subst h; rfl)
          simp [hlt, hgt, hne]
  have h2k := hsum (2 * k) le_rfl
  have hgv_end : X.walk.getVert (2 * k) = X.root := by
    calc X.walk.getVert (2 * k) = X.walk.getVert X.walk.length :=
          congrArg X.walk.getVert X.length_eq.symm
      _ = X.root := SimpleGraph.Walk.getVert_length X.walk
  have hend : treeDepth X.isTree X.root (X.walk.getVert (2 * k)) = 0 := by
    rw [hgv_end, treeDepth_self]
  rw [hend] at h2k
  have hsimp : (∑ i : Fin (2 * k), if i.val < 2 * k then (if isDown X i = true then (1 : ℤ) else -1) else 0) =
      ∑ i : Fin (2 * k), if isDown X i = true then (1 : ℤ) else -1 :=
    Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [hsimp] at h2k
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg_one] at h2k
  have htot : (Finset.univ.filter (fun i : Fin (2 * k) => isDown X i = true)).card +
      (Finset.univ.filter (fun i : Fin (2 * k) => ¬ isDown X i = true)).card = 2 * k := by
    calc (Finset.univ.filter (fun i : Fin (2 * k) => isDown X i = true)).card +
          (Finset.univ.filter (fun i : Fin (2 * k) => ¬ isDown X i = true)).card
        = ∑ i : Fin (2 * k), ((if isDown X i = true then 1 else 0) +
            (if ¬ isDown X i = true then 1 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
          simp
      _ = ∑ _i : Fin (2 * k), 1 := Finset.sum_congr rfl fun i _ => by
          by_cases h : isDown X i = true <;> simp [h]
      _ = 2 * k := by simp
  omega

private lemma isDown_iso {k d : ℕ} {X₁ X₂ : TreeWalk k d}
    (e : X₁.T ≃g X₂.T) (he : X₁.walk.support.map e = X₂.walk.support) :
    isDown X₁ = isDown X₂ := by
  funext i
  unfold isDown
  have hroot : e X₁.root = X₂.root := by
    simpa [SimpleGraph.Walk.getVert_zero] using getVert_iso e he (Nat.zero_le _)
  have h1 := getVert_iso e he (Nat.le_of_lt i.isLt)
  have h2 := getVert_iso e he (Nat.succ_le_of_lt i.isLt)
  rw [← treeDepth_iso X₁.isTree X₂.isTree e X₁.root (X₁.walk.getVert i.val),
      ← treeDepth_iso X₁.isTree X₂.isTree e X₁.root (X₁.walk.getVert (i.val + 1)),
      hroot, h1, h2]

private noncomputable def neighborRank {k d : ℕ} (X : TreeWalk k d) (u v : Fin X.n.val) : ℕ :=
  ((X.T.neighborFinset u).filter (fun z => firstIdx X z < firstIdx X v)).card

private lemma neighborRank_lt_d {k d : ℕ} (X : TreeWalk k d) {u v : Fin X.n.val}
    (hadj : X.T.Adj u v) : neighborRank X u v < d := by
  have hss : (X.T.neighborFinset u).filter (fun z => firstIdx X z < firstIdx X v) ⊂
      X.T.neighborFinset u := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hv : v ∈ X.T.neighborFinset u := (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    rw [← heq, Finset.mem_filter] at hv
    exact Nat.lt_irrefl _ hv.2
  have hlt := Finset.card_lt_card hss
  have hcard : (X.T.neighborFinset u).card = (X.T.neighborSet u).ncard := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  exact lt_of_lt_of_le (by rw [← hcard]; exact hlt) (X.max_deg u)

private lemma neighborRank_iso {k d : ℕ} {X₁ X₂ : TreeWalk k d}
    (e : X₁.T ≃g X₂.T) (he : X₁.walk.support.map e = X₂.walk.support)
    (u v : Fin X₁.n.val) :
    neighborRank X₂ (e u) (e v) = neighborRank X₁ u v := by
  unfold neighborRank
  refine Finset.card_bij (fun z _ => e.symm z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz ⊢
    refine ⟨?_, ?_⟩
    · have hadj : X₂.T.Adj (e u) (e (e.symm z)) := by simpa using hz.1
      exact e.map_rel_iff.mp hadj
    · have h1 := firstIdx_iso e he (e.symm z)
      have h2 := firstIdx_iso e he v
      simp only [e.apply_symm_apply] at h1
      omega
  · intro z₁ _ z₂ _ h
    exact e.symm.injective h
  · intro z hz
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hz ⊢
    refine ⟨e z, ⟨by simpa [e.map_rel_iff] using hz.1, ?_⟩, e.symm_apply_apply z⟩
    rw [firstIdx_iso e he z, firstIdx_iso e he v]
    exact hz.2

private abbrev StepCode (k d : ℕ) :=
  {v : Fin (2 * k) → Bool // (Finset.univ.filter (fun i => v i = true)).card = k} ×
  (Fin k → Fin d)

private noncomputable def encodeWalk {k d : ℕ} (X : TreeWalk k d) : StepCode k d :=
  let v : {v : Fin (2 * k) → Bool // (Finset.univ.filter (fun i => v i = true)).card = k} :=
    ⟨isDown X, isDown_count_eq X⟩
  let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun i => isDown X i = true)
  let eS : Fin k ≃o S := (S.orderIsoOfFin (isDown_count_eq X))
  (v, fun j : Fin k =>
    let i : Fin (2 * k) := (eS j).val
    ⟨neighborRank X (X.walk.getVert i.val) (X.walk.getVert (i.val + 1)),
     neighborRank_lt_d X (X.walk.adj_getVert_succ (by rw [X.length_eq]; exact i.isLt))⟩)

private lemma encodeWalk_well_defined {k d : ℕ} {X₁ X₂ : TreeWalk k d}
    (h : TreeWalkEquiv X₁ X₂) : encodeWalk X₁ = encodeWalk X₂ := by
  rcases h with ⟨e, he⟩
  have hdown : isDown X₁ = isDown X₂ := isDown_iso e he
  unfold encodeWalk
  apply Prod.ext
  · exact Subtype.ext hdown
  · funext j
    ext
    have hS : Finset.univ.filter (fun i : Fin (2 * k) => isDown X₁ i = true) =
        Finset.univ.filter (fun i : Fin (2 * k) => isDown X₂ i = true) := by
      rw [hdown]
    have hidx := orderIsoOfFin_val_congr hS (isDown_count_eq X₁) (isDown_count_eq X₂) j
    dsimp only
    rw [hidx]
    set i := ((Finset.univ.filter (fun i : Fin (2 * k) => isDown X₂ i = true)).orderIsoOfFin
      (isDown_count_eq X₂) j).val
    have h1 := getVert_iso e he (Nat.le_of_lt i.isLt)
    have h2 := getVert_iso e he (Nat.succ_le_of_lt i.isLt)
    rw [← neighborRank_iso e he, h1, h2]

private lemma parent_at_first_visit {k d : ℕ} (X : TreeWalk k d) {t : ℕ} (ht : t ≤ 2 * k)
    (hne : X.walk.getVert t ≠ X.root) :
    let u := X.walk.getVert t
    let f := firstIdx X u
    0 < f ∧ f ≤ t ∧
    X.T.Adj u (X.walk.getVert (f - 1)) ∧
    treeDepth X.isTree X.root u = treeDepth X.isTree X.root (X.walk.getVert (f - 1)) + 1 := by
  intro u f
  have hf_le : f ≤ t := firstIdx_le_of_getVert X ht
  have hf_pos : 0 < f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    have hu : u = X.root := by
      rw [← getVert_firstIdx X u]
      change X.walk.getVert f = X.root
      rw [hf0, SimpleGraph.Walk.getVert_zero]
    exact hne hu
  have hf_lt : f - 1 < 2 * k := by omega
  have hadj_prev : X.T.Adj (X.walk.getVert (f - 1)) u := by
    have h := X.walk.adj_getVert_succ (i := f - 1) (by rw [X.length_eq]; exact hf_lt)
    rwa [Nat.sub_add_cancel hf_pos, getVert_firstIdx X u] at h
  have hdepth : treeDepth X.isTree X.root u =
      treeDepth X.isTree X.root (X.walk.getVert (f - 1)) + 1 := by
    rcases treeDepth_adj X.isTree X.root hadj_prev.symm with hdown | hup
    · exfalso
      rcases walk_take_getVert X.walk (f - 1) (by rw [X.length_eq]; omega) with ⟨p, hplen, hpgv⟩
      have hpath_eq := treePath_concat_of_depth_succ X.isTree X.root hadj_prev hdown
      have hu_in_path : u ∈ (treePath X.isTree X.root (X.walk.getVert (f - 1))).support := by
        rw [← hpath_eq, SimpleGraph.Walk.support_concat]
        exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
      have htp_eq : p.toPath.1 = treePath X.isTree X.root (X.walk.getVert (f - 1)) :=
        treePath_unique X.isTree p.toPath.1 p.toPath.2
      have hu_in_p : u ∈ p.support :=
        SimpleGraph.Walk.support_toPath_subset_support p (htp_eq ▸ hu_in_path)
      rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hu_in_p
      rcases hu_in_p with ⟨j, hjv, hjle⟩
      have hjle' : j ≤ f - 1 := hplen ▸ hjle
      rw [hpgv j hjle'] at hjv
      have hle_j : f ≤ j := by
        simpa [f, hjv] using firstIdx_le_of_getVert X (by omega : j ≤ 2 * k)
      omega
    · exact hup
  exact ⟨hf_pos, hf_le, hadj_prev.symm, hdepth⟩

private lemma neighbor_visited_iff_step {k d : ℕ} (X : TreeWalk k d) {t : ℕ} (ht : t ≤ 2 * k)
    (z : Fin X.n.val) :
    (z ∈ X.T.neighborFinset (X.walk.getVert t) ∧ firstIdx X z ≤ t) ↔
      ∃ j < t,
        (X.walk.getVert j = X.walk.getVert t ∧ X.walk.getVert (j + 1) = z) ∨
        (X.walk.getVert j = z ∧ X.walk.getVert (j + 1) = X.walk.getVert t) := by
  constructor
  · rintro ⟨hmem, hfz⟩
    have hadj : X.T.Adj (X.walk.getVert t) z := (SimpleGraph.mem_neighborFinset _ _ _).mp hmem
    rcases walk_take_getVert X.walk t (by rw [X.length_eq]; exact ht) with ⟨p, hplen, hpgv⟩
    have hu_in : X.walk.getVert t ∈ p.support := SimpleGraph.Walk.end_mem_support p
    have hz_in : z ∈ p.support := by
      rw [← getVert_firstIdx X z, ← hpgv (firstIdx X z) hfz]
      exact SimpleGraph.Walk.getVert_mem_support p _
    have hedge := adj_mem_edges_of_mem_support X.isTree p hu_in hz_in hadj
    rcases exists_step_of_mem_edges p hedge with ⟨j, hj, hstep⟩
    have hj' : j < t := hplen ▸ hj
    refine ⟨j, hj', ?_⟩
    rwa [hpgv j (Nat.le_of_lt hj'), hpgv (j + 1) hj'] at hstep
  · rintro ⟨j, hj, hstep⟩
    have hadj_step := X.walk.adj_getVert_succ (i := j) (by rw [X.length_eq]; omega)
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hadj_step
      refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_step, ?_⟩
      rw [← h2]
      exact le_trans (firstIdx_le_of_getVert X (by omega)) hj
    · rw [h1, h2] at hadj_step
      refine ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj_step.symm, ?_⟩
      rw [← h1]
      exact le_trans (firstIdx_le_of_getVert X (by omega)) (Nat.le_of_lt hj)

private lemma encodeWalk_injective_aux {k d : ℕ} {X₁ X₂ : TreeWalk k d}
    (henc : encodeWalk X₁ = encodeWalk X₂) :
    ∀ t ≤ 2 * k, ∀ i ≤ t, ∀ j ≤ t,
      X₁.walk.getVert i = X₁.walk.getVert j ↔ X₂.walk.getVert i = X₂.walk.getVert j := by
  have hdown : isDown X₁ = isDown X₂ := by
    have := congrArg (fun p => p.1.val) henc
    simpa [encodeWalk] using this
  have hrank : ∀ (i : Fin (2 * k)), isDown X₁ i = true →
      neighborRank X₁ (X₁.walk.getVert i.val) (X₁.walk.getVert (i.val + 1)) =
      neighborRank X₂ (X₂.walk.getVert i.val) (X₂.walk.getVert (i.val + 1)) := by
    intro i hi
    let S₁ := Finset.univ.filter (fun m : Fin (2 * k) => isDown X₁ m = true)
    let eS₁ := S₁.orderIsoOfFin (isDown_count_eq X₁)
    have himem : i ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    let j : Fin k := eS₁.symm ⟨i, himem⟩
    have hj1 : (eS₁ j).val = i := by simp [j]
    have h2 := congrArg (fun p => (p.2 j).val) henc
    simp only [encodeWalk] at h2
    have hS : Finset.univ.filter (fun m : Fin (2 * k) => isDown X₁ m = true) =
        Finset.univ.filter (fun m : Fin (2 * k) => isDown X₂ m = true) := by
      rw [hdown]
    have hidx : ((Finset.univ.filter (fun m : Fin (2 * k) => isDown X₂ m = true)).orderIsoOfFin
        (isDown_count_eq X₂) j).val = i := by
      rw [← orderIsoOfFin_val_congr hS (isDown_count_eq X₁) (isDown_count_eq X₂) j]
      exact hj1
    rw [hj1, hidx] at h2
    exact h2
  intro t ht
  induction t with
  | zero =>
    intro i hi j hj
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hi0; subst hj0; simp
  | succ t' ih =>
    have ih' := ih (Nat.le_of_lt ht)
    have hnew : ∀ i ≤ t',
        X₁.walk.getVert (t' + 1) = X₁.walk.getVert i ↔
        X₂.walk.getVert (t' + 1) = X₂.walk.getVert i := by
      let idx : Fin (2 * k) := ⟨t', ht⟩
      cases hdir : isDown X₁ idx with
      | false =>
        have hdir2 : isDown X₂ idx = false := by rw [← hdown]; exact hdir
        have hd1 := depth_step_of_isDown_false X₁ idx hdir
        have hd2 := depth_step_of_isDown_false X₂ idx hdir2
        have hne1 : X₁.walk.getVert t' ≠ X₁.root := by
          intro heq
          have : treeDepth X₁.isTree X₁.root (X₁.walk.getVert t') = 0 := by
            rw [heq, treeDepth_self]
          simp only [idx] at hd1; omega
        have hne2 : X₂.walk.getVert t' ≠ X₂.root := by
          intro heq
          have : treeDepth X₂.isTree X₂.root (X₂.walk.getVert t') = 0 := by
            rw [heq, treeDepth_self]
          simp only [idx] at hd2; omega
        have hp1 := parent_at_first_visit X₁ (Nat.le_of_lt ht) hne1
        have hp2 := parent_at_first_visit X₂ (Nat.le_of_lt ht) hne2
        have hfeq : firstIdx X₁ (X₁.walk.getVert t') = firstIdx X₂ (X₂.walk.getVert t') := by
          apply le_antisymm
          · have h1 := getVert_firstIdx X₂ (X₂.walk.getVert t')
            have h2 := (ih' (firstIdx X₂ (X₂.walk.getVert t')) hp2.2.1 t' le_rfl).mpr h1
            have h3 := firstIdx_le_of_getVert X₁ (by omega : firstIdx X₂ (X₂.walk.getVert t') ≤ 2 * k)
            rwa [h2] at h3
          · have h1 := getVert_firstIdx X₁ (X₁.walk.getVert t')
            have h2 := (ih' (firstIdx X₁ (X₁.walk.getVert t')) hp1.2.1 t' le_rfl).mp h1
            have h3 := firstIdx_le_of_getVert X₂ (by omega : firstIdx X₁ (X₁.walk.getVert t') ≤ 2 * k)
            rwa [h2] at h3
        have hadj1 := X₁.walk.adj_getVert_succ (i := t') (by rw [X₁.length_eq]; exact ht)
        have hadj2 := X₂.walk.adj_getVert_succ (i := t') (by rw [X₂.length_eq]; exact ht)
        have hv1 : X₁.walk.getVert (t' + 1) = X₁.walk.getVert (firstIdx X₁ (X₁.walk.getVert t') - 1) :=
          parent_unique X₁.isTree X₁.root hadj1 hp1.2.2.1 (by simpa [idx] using hd1) hp1.2.2.2
        have hv2 : X₂.walk.getVert (t' + 1) = X₂.walk.getVert (firstIdx X₂ (X₂.walk.getVert t') - 1) :=
          parent_unique X₂.isTree X₂.root hadj2 hp2.2.2.1 (by simpa [idx] using hd2) hp2.2.2.2
        intro i hi
        rw [hv1, hv2, hfeq]
        exact ih' _ (by omega) i hi
      | true =>
        have hr := hrank idx hdir
        simp only [idx] at hr
        let S₁ : Finset (Fin X₁.n.val) :=
          (X₁.T.neighborFinset (X₁.walk.getVert t')).filter (fun z => firstIdx X₁ z ≤ t')
        let S₂ : Finset (Fin X₂.n.val) :=
          (X₂.T.neighborFinset (X₂.walk.getVert t')).filter (fun z => firstIdx X₂ z ≤ t')
        have hfirst_eq : ∀ a ≤ t', firstIdx X₁ (X₁.walk.getVert a) = firstIdx X₂ (X₂.walk.getVert a) := by
          intro a ha
          have hf1 : firstIdx X₁ (X₁.walk.getVert a) ≤ a := firstIdx_le_of_getVert X₁ (by omega)
          have hf2 : firstIdx X₂ (X₂.walk.getVert a) ≤ a := firstIdx_le_of_getVert X₂ (by omega)
          apply le_antisymm
          · have h1 := getVert_firstIdx X₂ (X₂.walk.getVert a)
            have h2 := (ih' _ (by omega) a ha).mpr h1
            have h3 := firstIdx_le_of_getVert X₁ (by omega : firstIdx X₂ (X₂.walk.getVert a) ≤ 2 * k)
            rwa [h2] at h3
          · have h1 := getVert_firstIdx X₁ (X₁.walk.getVert a)
            have h2 := (ih' _ (by omega) a ha).mp h1
            have h3 := firstIdx_le_of_getVert X₂ (by omega : firstIdx X₁ (X₁.walk.getVert a) ≤ 2 * k)
            rwa [h2] at h3
        have hS_iff : ∀ a ≤ t', X₁.walk.getVert a ∈ S₁ ↔ X₂.walk.getVert a ∈ S₂ := by
          intro a ha
          simp only [S₁, S₂, Finset.mem_filter]
          rw [neighbor_visited_iff_step X₁ (Nat.le_of_lt ht),
              neighbor_visited_iff_step X₂ (Nat.le_of_lt ht)]
          constructor <;> rintro ⟨j, hj, hst⟩ <;> refine ⟨j, hj, ?_⟩
          · rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(ih' j (by omega) t' le_rfl).mp h1, (ih' (j + 1) hj a ha).mp h2⟩
            · exact Or.inr ⟨(ih' j (by omega) a ha).mp h1, (ih' (j + 1) hj t' le_rfl).mp h2⟩
          · rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨(ih' j (by omega) t' le_rfl).mpr h1, (ih' (j + 1) hj a ha).mpr h2⟩
            · exact Or.inr ⟨(ih' j (by omega) a ha).mpr h1, (ih' (j + 1) hj t' le_rfl).mpr h2⟩
        have hrank_S₁ : ∀ z ∈ S₁,
            neighborRank X₁ (X₁.walk.getVert t') z =
              (S₁.filter (fun w => firstIdx X₁ w < firstIdx X₁ z)).card := by
          intro z hz
          unfold neighborRank
          congr 1
          ext w
          simp only [S₁, Finset.mem_filter]
          have hfz : firstIdx X₁ z ≤ t' := (Finset.mem_filter.mp hz).2
          constructor
          · rintro ⟨hw, hlt⟩; exact ⟨⟨hw, by omega⟩, hlt⟩
          · rintro ⟨⟨hw, _⟩, hlt⟩; exact ⟨hw, hlt⟩
        have hrank_S₂ : ∀ z ∈ S₂,
            neighborRank X₂ (X₂.walk.getVert t') z =
              (S₂.filter (fun w => firstIdx X₂ w < firstIdx X₂ z)).card := by
          intro z hz
          unfold neighborRank
          congr 1
          ext w
          simp only [S₂, Finset.mem_filter]
          have hfz : firstIdx X₂ z ≤ t' := (Finset.mem_filter.mp hz).2
          constructor
          · rintro ⟨hw, hlt⟩; exact ⟨⟨hw, by omega⟩, hlt⟩
          · rintro ⟨⟨hw, _⟩, hlt⟩; exact ⟨hw, hlt⟩
        have hrank_eq_S : ∀ a ≤ t', X₁.walk.getVert a ∈ S₁ →
            neighborRank X₁ (X₁.walk.getVert t') (X₁.walk.getVert a) =
            neighborRank X₂ (X₂.walk.getVert t') (X₂.walk.getVert a) := by
          intro a ha hmem1
          have hmem2 : X₂.walk.getVert a ∈ S₂ := (hS_iff a ha).mp hmem1
          rw [hrank_S₁ _ hmem1, hrank_S₂ _ hmem2]
          refine Finset.card_bij (fun w _ => X₂.walk.getVert (firstIdx X₁ w)) ?_ ?_ ?_
          · intro w hw
            simp only [Finset.mem_filter] at hw ⊢
            have hfw : firstIdx X₁ w ≤ t' := (Finset.mem_filter.mp hw.1).2
            have hm1 : X₁.walk.getVert (firstIdx X₁ w) ∈ S₁ := by
              rw [getVert_firstIdx]; exact hw.1
            refine ⟨(hS_iff _ hfw).mp hm1, ?_⟩
            rw [← hfirst_eq _ hfw, getVert_firstIdx, ← hfirst_eq a ha]
            exact hw.2
          · intro w₁ hw₁ w₂ hw₂ hEq
            have hf1 : firstIdx X₁ w₁ ≤ t' := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1).2
            have hf2 : firstIdx X₁ w₂ ≤ t' := (Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1).2
            have := (ih' _ hf1 _ hf2).mpr hEq
            rwa [getVert_firstIdx, getVert_firstIdx] at this
          · intro w' hw'
            simp only [Finset.mem_filter] at hw' ⊢
            have hfw' : firstIdx X₂ w' ≤ t' := (Finset.mem_filter.mp hw'.1).2
            have hm2 : X₂.walk.getVert (firstIdx X₂ w') ∈ S₂ := by
              rw [getVert_firstIdx]; exact hw'.1
            refine ⟨X₁.walk.getVert (firstIdx X₂ w'), ⟨(hS_iff _ hfw').mpr hm2, ?_⟩, ?_⟩
            · rw [hfirst_eq _ hfw', getVert_firstIdx, hfirst_eq a ha]
              exact hw'.2
            · rw [hfirst_eq _ hfw', getVert_firstIdx, getVert_firstIdx]
        have hrank_inj1 : ∀ a b, a ∈ X₁.T.neighborFinset (X₁.walk.getVert t') →
            b ∈ X₁.T.neighborFinset (X₁.walk.getVert t') →
            neighborRank X₁ (X₁.walk.getVert t') a = neighborRank X₁ (X₁.walk.getVert t') b →
            a = b := by
          intro a b ha hb hEq
          by_contra hne
          have hfne : firstIdx X₁ a ≠ firstIdx X₁ b := fun h => hne (firstIdx_injective X₁ h)
          rcases lt_or_gt_of_ne hfne with hlt | hgt
          · have hss : (X₁.T.neighborFinset (X₁.walk.getVert t')).filter (fun z => firstIdx X₁ z < firstIdx X₁ a) ⊂
                (X₁.T.neighborFinset (X₁.walk.getVert t')).filter (fun z => firstIdx X₁ z < firstIdx X₁ b) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => by
                simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩, fun h => ?_⟩
              have ha' : a ∈ (X₁.T.neighborFinset (X₁.walk.getVert t')).filter (fun z => firstIdx X₁ z < firstIdx X₁ b) :=
                Finset.mem_filter.mpr ⟨ha, hlt⟩
              rw [← h, Finset.mem_filter] at ha'
              exact Nat.lt_irrefl _ ha'.2
            exact absurd hEq (ne_of_lt (Finset.card_lt_card hss))
          · have hss : (X₁.T.neighborFinset (X₁.walk.getVert t')).filter (fun z => firstIdx X₁ z < firstIdx X₁ b) ⊂
                (X₁.T.neighborFinset (X₁.walk.getVert t')).filter (fun z => firstIdx X₁ z < firstIdx X₁ a) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => by
                simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩, fun h => ?_⟩
              have hb' : b ∈ (X₁.T.neighborFinset (X₁.walk.getVert t')).filter (fun z => firstIdx X₁ z < firstIdx X₁ a) :=
                Finset.mem_filter.mpr ⟨hb, hgt⟩
              rw [← h, Finset.mem_filter] at hb'
              exact Nat.lt_irrefl _ hb'.2
            exact absurd hEq.symm (ne_of_lt (Finset.card_lt_card hss))
        have hrank_inj2 : ∀ a b, a ∈ X₂.T.neighborFinset (X₂.walk.getVert t') →
            b ∈ X₂.T.neighborFinset (X₂.walk.getVert t') →
            neighborRank X₂ (X₂.walk.getVert t') a = neighborRank X₂ (X₂.walk.getVert t') b →
            a = b := by
          intro a b ha hb hEq
          by_contra hne
          have hfne : firstIdx X₂ a ≠ firstIdx X₂ b := fun h => hne (firstIdx_injective X₂ h)
          rcases lt_or_gt_of_ne hfne with hlt | hgt
          · have hss : (X₂.T.neighborFinset (X₂.walk.getVert t')).filter (fun z => firstIdx X₂ z < firstIdx X₂ a) ⊂
                (X₂.T.neighborFinset (X₂.walk.getVert t')).filter (fun z => firstIdx X₂ z < firstIdx X₂ b) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => by
                simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hlt⟩, fun h => ?_⟩
              have ha' : a ∈ (X₂.T.neighborFinset (X₂.walk.getVert t')).filter (fun z => firstIdx X₂ z < firstIdx X₂ b) :=
                Finset.mem_filter.mpr ⟨ha, hlt⟩
              rw [← h, Finset.mem_filter] at ha'
              exact Nat.lt_irrefl _ ha'.2
            exact absurd hEq (ne_of_lt (Finset.card_lt_card hss))
          · have hss : (X₂.T.neighborFinset (X₂.walk.getVert t')).filter (fun z => firstIdx X₂ z < firstIdx X₂ b) ⊂
                (X₂.T.neighborFinset (X₂.walk.getVert t')).filter (fun z => firstIdx X₂ z < firstIdx X₂ a) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun z hz => by
                simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_trans hz.2 hgt⟩, fun h => ?_⟩
              have hb' : b ∈ (X₂.T.neighborFinset (X₂.walk.getVert t')).filter (fun z => firstIdx X₂ z < firstIdx X₂ a) :=
                Finset.mem_filter.mpr ⟨hb, hgt⟩
              rw [← h, Finset.mem_filter] at hb'
              exact Nat.lt_irrefl _ hb'.2
            exact absurd hEq.symm (ne_of_lt (Finset.card_lt_card hss))
        have hnb1 : X₁.walk.getVert (t' + 1) ∈ X₁.T.neighborFinset (X₁.walk.getVert t') :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (X₁.walk.adj_getVert_succ (i := t') (by rw [X₁.length_eq]; exact ht))
        have hnb2 : X₂.walk.getVert (t' + 1) ∈ X₂.T.neighborFinset (X₂.walk.getVert t') :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (X₂.walk.adj_getVert_succ (i := t') (by rw [X₂.length_eq]; exact ht))
        intro i hi
        constructor
        · intro heq1
          have hm1 : X₁.walk.getVert i ∈ S₁ := by
            refine Finset.mem_filter.mpr ⟨heq1 ▸ hnb1,
              le_trans (firstIdx_le_of_getVert X₁ (by omega : i ≤ 2 * k)) hi⟩
          have hm2 : X₂.walk.getVert i ∈ S₂ := (hS_iff i hi).mp hm1
          have hreq : neighborRank X₂ (X₂.walk.getVert t') (X₂.walk.getVert (t' + 1)) =
              neighborRank X₂ (X₂.walk.getVert t') (X₂.walk.getVert i) := by
            rw [← hr, heq1, hrank_eq_S i hi hm1]
          exact hrank_inj2 _ _ hnb2 (Finset.mem_filter.mp hm2).1 hreq
        · intro heq2
          have hm2 : X₂.walk.getVert i ∈ S₂ := by
            refine Finset.mem_filter.mpr ⟨heq2 ▸ hnb2,
              le_trans (firstIdx_le_of_getVert X₂ (by omega : i ≤ 2 * k)) hi⟩
          have hm1 : X₁.walk.getVert i ∈ S₁ := (hS_iff i hi).mpr hm2
          have hreq : neighborRank X₁ (X₁.walk.getVert t') (X₁.walk.getVert (t' + 1)) =
              neighborRank X₁ (X₁.walk.getVert t') (X₁.walk.getVert i) := by
            rw [hr, heq2, ← hrank_eq_S i hi hm1]
          exact hrank_inj1 _ _ hnb1 (Finset.mem_filter.mp hm1).1 hreq
    intro i hi j hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi' <;> rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · simp
    · exact hnew j (Nat.lt_succ_iff.mp hj')
    · rw [eq_comm, eq_comm (a := X₂.walk.getVert i)]
      exact hnew i (Nat.lt_succ_iff.mp hi')
    · exact ih' i (Nat.lt_succ_iff.mp hi') j (Nat.lt_succ_iff.mp hj')

private lemma encodeWalk_equiv_of_eq {k d : ℕ} {X₁ X₂ : TreeWalk k d}
    (henc : encodeWalk X₁ = encodeWalk X₂) : TreeWalkEquiv X₁ X₂ := by
  have hall := encodeWalk_injective_aux henc (2 * k) le_rfl
  let f : Fin X₁.n.val → Fin X₂.n.val := fun v => X₂.walk.getVert (firstIdx X₁ v)
  let g : Fin X₂.n.val → Fin X₁.n.val := fun v => X₁.walk.getVert (firstIdx X₂ v)
  have hf_getVert : ∀ i ≤ 2 * k, f (X₁.walk.getVert i) = X₂.walk.getVert i := by
    intro i hi
    dsimp [f]
    have hfi : firstIdx X₁ (X₁.walk.getVert i) ≤ 2 * k :=
      le_trans (firstIdx_le_of_getVert X₁ hi) hi
    exact (hall _ hfi i hi).mp (getVert_firstIdx X₁ _)
  have hg_getVert : ∀ i ≤ 2 * k, g (X₂.walk.getVert i) = X₁.walk.getVert i := by
    intro i hi
    dsimp [g]
    have hfi : firstIdx X₂ (X₂.walk.getVert i) ≤ 2 * k :=
      le_trans (firstIdx_le_of_getVert X₂ hi) hi
    exact (hall _ hfi i hi).mpr (getVert_firstIdx X₂ _)
  have hfg : Function.LeftInverse g f := by
    intro v
    have hfv := firstIdx_le_length X₁ v
    calc g (f v) = g (X₂.walk.getVert (firstIdx X₁ v)) := rfl
      _ = X₁.walk.getVert (firstIdx X₁ v) := hg_getVert _ hfv
      _ = v := getVert_firstIdx X₁ v
  have hgf : Function.RightInverse g f := by
    intro v
    have hfv := firstIdx_le_length X₂ v
    calc f (g v) = f (X₁.walk.getVert (firstIdx X₂ v)) := rfl
      _ = X₂.walk.getVert (firstIdx X₂ v) := hf_getVert _ hfv
      _ = v := getVert_firstIdx X₂ v
  let eEquiv : Fin X₁.n.val ≃ Fin X₂.n.val := ⟨f, g, hfg, hgf⟩
  have hmap_rel : ∀ {u v : Fin X₁.n.val}, X₂.T.Adj (eEquiv u) (eEquiv v) ↔ X₁.T.Adj u v := by
    intro u v
    constructor
    · intro hadj
      have hedge := adj_mem_edges_of_mem_support X₂.isTree X₂.walk
        (X₂.support_surj (eEquiv u)) (X₂.support_surj (eEquiv v)) hadj
      rcases exists_step_of_mem_edges X₂.walk hedge with ⟨j, hj, hst⟩
      have hj' : j < 2 * k := X₂.length_eq ▸ hj
      have hadj1 := X₁.walk.adj_getVert_succ (i := j) (by rw [X₁.length_eq]; exact hj')
      rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : X₁.walk.getVert j = u := by
          apply eEquiv.injective
          change f (X₁.walk.getVert j) = eEquiv u
          rw [hf_getVert j (Nat.le_of_lt hj'), h1]
        have hv : X₁.walk.getVert (j + 1) = v := by
          apply eEquiv.injective
          change f (X₁.walk.getVert (j + 1)) = eEquiv v
          rw [hf_getVert (j + 1) hj', h2]
        rwa [hu, hv] at hadj1
      · have hv : X₁.walk.getVert j = v := by
          apply eEquiv.injective
          change f (X₁.walk.getVert j) = eEquiv v
          rw [hf_getVert j (Nat.le_of_lt hj'), h1]
        have hu : X₁.walk.getVert (j + 1) = u := by
          apply eEquiv.injective
          change f (X₁.walk.getVert (j + 1)) = eEquiv u
          rw [hf_getVert (j + 1) hj', h2]
        rw [hv, hu] at hadj1
        exact hadj1.symm
    · intro hadj
      have hedge := adj_mem_edges_of_mem_support X₁.isTree X₁.walk
        (X₁.support_surj u) (X₁.support_surj v) hadj
      rcases exists_step_of_mem_edges X₁.walk hedge with ⟨j, hj, hst⟩
      have hj' : j < 2 * k := X₁.length_eq ▸ hj
      have hadj2 := X₂.walk.adj_getVert_succ (i := j) (by rw [X₂.length_eq]; exact hj')
      rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hu : X₂.walk.getVert j = eEquiv u := by
          rw [← hf_getVert j (Nat.le_of_lt hj'), h1]; rfl
        have hv : X₂.walk.getVert (j + 1) = eEquiv v := by
          rw [← hf_getVert (j + 1) hj', h2]; rfl
        rwa [hu, hv] at hadj2
      · have hv : X₂.walk.getVert j = eEquiv v := by
          rw [← hf_getVert j (Nat.le_of_lt hj'), h1]; rfl
        have hu : X₂.walk.getVert (j + 1) = eEquiv u := by
          rw [← hf_getVert (j + 1) hj', h2]; rfl
        rw [hv, hu] at hadj2
        exact hadj2.symm
  let iso : X₁.T ≃g X₂.T := ⟨eEquiv, hmap_rel⟩
  refine ⟨iso, ?_⟩
  apply List.ext_getElem
  · simp [SimpleGraph.Walk.length_support, X₁.length_eq, X₂.length_eq]
  · intro i hi1 hi2
    rw [List.getElem_map]
    have hi : i ≤ 2 * k := by
      rw [List.length_map, SimpleGraph.Walk.length_support, X₁.length_eq] at hi1
      omega
    have hi1' : i < X₁.walk.support.length := by
      rw [SimpleGraph.Walk.length_support, X₁.length_eq]; omega
    rw [getElem_support_eq_getVert X₁.walk hi1',
        getElem_support_eq_getVert X₂.walk hi2]
    exact hf_getVert i hi

private noncomputable def encodeQuot (k d : ℕ) :
    Quotient (treeWalkSetoid k d) → StepCode k d :=
  Quotient.lift encodeWalk (fun _ _ h => encodeWalk_well_defined h)

private lemma encodeQuot_injective (k d : ℕ) : Function.Injective (encodeQuot k d) := by
  intro q₁ q₂ h
  induction q₁ using Quotient.inductionOn with
  | h X₁ =>
    induction q₂ using Quotient.inductionOn with
    | h X₂ =>
      exact Quotient.sound (encodeWalk_equiv_of_eq h)

private lemma card_stepCode (k d : ℕ) :
    Nat.card (StepCode k d) = Nat.choose (2 * k) k * d ^ k := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  congr 1
  let e : {v : Fin (2 * k) → Bool // (Finset.univ.filter (fun i => v i = true)).card = k} ≃
      {s : Finset (Fin (2 * k)) // s.card = k} :=
    { toFun := fun v => ⟨Finset.univ.filter (fun i => v.1 i = true), v.2⟩
      invFun := fun s => ⟨fun i => decide (i ∈ s.1), by
        convert s.2 using 2
        ext i; simp⟩
      left_inv := fun v => by
        ext i; simp
      right_inv := fun s => by
        ext i; simp }
  rw [Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]

end Encoding

end OMA.P_mo_345080

theorem OMA.solution : type_of% @OMA.S_mo_345080.main := by
  intro k d
  have hinj := OMA.P_mo_345080.encodeQuot_injective k d
  have hfin : Finite (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) :=
    Finite.of_injective _ hinj
  have hcard1 : Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) ≤
      Nat.choose (2 * k) k * d ^ k := by
    rw [← OMA.P_mo_345080.card_stepCode k d]
    exact Nat.card_le_card_of_injective _ hinj
  have hchoose : Nat.choose (2 * k) k ≤ 4 ^ k := by
    have h1 : Nat.choose (2 * k) k ≤ 2 ^ (2 * k) := by
      have := Nat.sum_range_choose (2 * k)
      calc Nat.choose (2 * k) k
          ≤ ∑ i ∈ Finset.range (2 * k + 1), Nat.choose (2 * k) i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (2 * k) := this
    simpa [pow_mul] using h1
  have hcard2 : Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) ≤ (4 * d) ^ k := by
    calc Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d))
        ≤ Nat.choose (2 * k) k * d ^ k := hcard1
      _ ≤ 4 ^ k * d ^ k := Nat.mul_le_mul_right _ hchoose
      _ = (4 * d) ^ k := (Nat.mul_pow 4 d k).symm
  have hcard3 : (Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) : ℝ) ≤
      (4 * max (d : ℝ) (Real.log k)) ^ k := by
    have hle : ((Nat.card (Quotient (OMA.S_mo_345080.treeWalkSetoid k d)) : ℕ) : ℝ) ≤
        ((4 * d) ^ k : ℕ) := by exact_mod_cast hcard2
    refine le_trans hle ?_
    push_cast
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) k
  exact ⟨hfin, hcard1, hcard2, hcard3⟩
