import OMAStatements.S_mo_301586
/- References:
Anthony Genevois, Separating stars and large intersections of cycles, 2018, https://mathoverflow.net/questions/301586
-/

open SimpleGraph SimpleGraph.Walk

open private OMA.S_mo_301586.InducedCycle OMA.S_mo_301586.sharesThreeEdgePath from OMAStatements.S_mo_301586

namespace Mo301586

private abbrev InducedCycle := @OMA.S_mo_301586.InducedCycle
private abbrev sharesThreeEdgePath := @OMA.S_mo_301586.sharesThreeEdgePath

variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable {V : Type*} {H : SimpleGraph V} {a b : V}

private def ReachIn (H : SimpleGraph V) (S : Set V) (a b : V) : Prop :=
  ∃ (ha : a ∈ S) (hb : b ∈ S), (H.induce S).Reachable ⟨a, ha⟩ ⟨b, hb⟩

private lemma reachIn_refl {S : Set V} (ha : a ∈ S) : ReachIn H S a a :=
  ⟨ha, ha, .rfl⟩

private lemma reachIn_symm {S : Set V} (h : ReachIn H S a b) : ReachIn H S b a :=
  let ⟨ha, hb, hp⟩ := h
  ⟨hb, ha, hp.symm⟩

private lemma reachIn_trans {S : Set V} {c : V}
    (hab : ReachIn H S a b) (hbc : ReachIn H S b c) : ReachIn H S a c :=
  let ⟨ha, _, hp⟩ := hab
  let ⟨_, hc, hq⟩ := hbc
  ⟨ha, hc, hp.trans hq⟩

private lemma reachIn_adj {S : Set V} (ha : a ∈ S) (hb : b ∈ S) (h : H.Adj a b) :
    ReachIn H S a b := by
  have he : (H.induce S).Adj (⟨a,ha⟩ : S) ⟨b,hb⟩ := h
  exact ⟨ha,hb,⟨he.toWalk⟩⟩

-- A simple path with the possible exception of an edge joining its endpoints.
private structure Route (H : SimpleGraph V) (a b : V) where
  len : ℕ
  f : Fin (len + 1) ↪ V
  first : f 0 = a
  last : f (Fin.last len) = b
  adj_iff : ∀ i j, H.Adj (f i) (f j) ↔
    i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val = len ∨ j.val = 0 ∧ i.val = len) ∧ H.Adj a b

private def Route.interior (p : Route H a b) : Set V :=
  {v | ∃ i : Fin (p.len + 1), 0 < i.val ∧ i.val < p.len ∧ p.f i = v}

private lemma Route.interior_ne_first (p : Route H a b) {v : V} (h : v ∈ p.interior) :
    v ≠ a := by
  rintro rfl
  obtain ⟨i, hi, -, he⟩ := h
  have eq := p.f.injective (he.trans p.first.symm)
  simp [eq] at hi

private lemma Route.interior_ne_last (p : Route H a b) {v : V} (h : v ∈ p.interior) :
    v ≠ b := by
  rintro rfl
  obtain ⟨i, -, hi, he⟩ := h
  have eq := p.f.injective (he.trans p.last.symm)
  simp [eq] at hi

private lemma Route.ne_at_zero (p : Route H a b) (h : a ≠ b) : 0 < p.len := by
  by_contra! hp
  have he : (0 : Fin (p.len + 1)) = Fin.last p.len := Fin.ext (by simp; omega)
  exact h (p.first.symm.trans ((congrArg p.f he).trans p.last))


private lemma no_triangle (hg : (5 : ℕ∞) ≤ H.egirth)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hca : H.Adj c a) : False := by
  let p : H.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have h : p.IsCycle := by
    apply (cons_isCycle_iff ..).2
    simp [hab.ne, hab.ne.symm, hbc.ne, hca.ne, hca.ne.symm]
  have ht := hg.trans (egirth_le_length h)
  norm_num [p] at ht

private lemma no_square (hg : (5 : ℕ∞) ≤ H.egirth)
    (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let p : H.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have h : p.IsCycle := by
    apply (cons_isCycle_iff ..).2
    simp [hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, hac, hac.symm, hbd]
  have ht := hg.trans (egirth_le_length h)
  norm_num [p] at ht

private lemma cyc_adj (k : ℕ) (i j : Fin (k + 2)) :
    (cycleGraph (k + 2)).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        i.val = 0 ∧ j.val + 1 = k + 2 ∨ j.val = 0 ∧ i.val + 1 = k + 2 := by
  rw [cycleGraph_adj]
  have h (a b : Fin (k + 2)) :
      a - b = 1 ↔ b.val + 1 = a.val ∨ a.val = 0 ∧ b.val + 1 = k + 2 := by
    rw [sub_eq_iff_eq_add]
    have hmod : (1 + b.val) % (k + 2) = if b.val + 1 = k + 2 then 0 else b.val + 1 := by
      split
      · rename_i eq
        rw [show 1 + b.val = k + 2 by omega, Nat.mod_self]
      · rw [Nat.add_comm 1]
        apply Nat.mod_eq_of_lt
        have := b.isLt
        omega
    rw [Fin.ext_iff, Fin.val_add]
    have h1 : (1 : Fin (k + 2)).val = 1 := by simp
    rw [h1, hmod]
    split <;> omega
  rw [h, h]
  tauto


variable {n : ℕ} {G : SimpleGraph (Fin n)}
variable {V : Type*} {H : SimpleGraph V} {a b : V}

private lemma reachIn_mono {S T : Set V} (hst : S ⊆ T) (h : ReachIn H S a b) :
    ReachIn H T a b := by
  obtain ⟨ha, hb, ⟨p⟩⟩ := h
  let f : H.induce S →g H.induce T :=
    ⟨fun x => ⟨x.val, hst x.property⟩, fun {_ _} h => h⟩
  exact ⟨hst ha, hst hb, ⟨p.map f⟩⟩

private lemma shortest_step {x y : V} (w : H.Walk x y) (hw : w.length = H.dist x y)
    {i j : ℕ} (hi : i < j) (hj : j ≤ w.length) (h : H.Adj (w.getVert i) (w.getVert j)) :
    i + 1 = j := by
  have hshort := H.dist_le (((w.take i).append (h.toWalk)).append (w.drop j))
  simp only [length_append, take_length, Adj.toWalk, length_cons, length_nil, drop_length] at hshort
  omega

-- A shortest walk in the induced subgraph gives a chordless path.
private lemma route_of_reachIn {S : Set V} (hr : ReachIn H S a b) :
    ∃ p : Route H a b, ∀ i, p.f i ∈ S := by
  obtain ⟨ha, hb, hp⟩ := hr
  obtain ⟨w, hw⟩ := hp.exists_walk_length_eq_dist
  have hi := (w.isPath_of_length_eq_dist hw).getVert_injOn
  refine ⟨⟨w.length, ⟨fun i => (w.getVert i.val).val, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact Fin.ext (hi (show i.val ≤ w.length by omega) (show j.val ≤ w.length by omega)
      (Subtype.ext hij))
  · exact congrArg Subtype.val w.getVert_zero
  · exact congrArg Subtype.val w.getVert_length
  · intro i j
    change (H.induce S).Adj (w.getVert i.val) (w.getVert j.val) ↔ _
    constructor
    · intro e
      rcases lt_trichotomy i.val j.val with h | h | h
      · exact Or.inl (shortest_step w hw h (by omega) e)
      · exact False.elim (e.ne (congrArg w.getVert h))
      · exact Or.inr (Or.inl (shortest_step w hw h (by omega) e.symm))
    · intro e
      rcases e with e | e | ⟨e, hab⟩
      · rw [← e]
        exact w.adj_getVert_succ (by omega)
      · rw [← e]
        exact (w.adj_getVert_succ (by omega)).symm
      · rcases e with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩
        · simpa [e₁,e₂] using
            (show (H.induce S).Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab)
        · simpa [e₁,e₂] using
            (show (H.induce S).Adj ⟨b,hb⟩ ⟨a,ha⟩ from hab.symm)
  · intro i
    exact (w.getVert i.val).property

private def cutEdge (H : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ ¬ (x = a ∧ y = b ∨ x = b ∧ y = a)
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, fun he => h.2 (by tauto)⟩⟩
  loopless := ⟨by intro x h; exact h.1.ne rfl⟩

private def Route.uncut (p : Route (cutEdge H a b) a b) : Route H a b where
  len := p.len
  f := p.f
  first := p.first
  last := p.last
  adj_iff i j := by
    have posA (k : Fin (p.len+1)) (h : p.f k = a) : k.val = 0 :=
      congrArg Fin.val (p.f.injective (h.trans p.first.symm))
    have posB (k : Fin (p.len+1)) (h : p.f k = b) : k.val = p.len :=
      congrArg Fin.val (p.f.injective (h.trans p.last.symm))
    constructor
    · intro h
      by_cases he : p.f i = a ∧ p.f j = b ∨ p.f i = b ∧ p.f j = a
      · rcases he with ⟨hi,hj⟩ | ⟨hi,hj⟩
        · exact Or.inr (Or.inr ⟨Or.inl ⟨posA i hi, posB j hj⟩, by simpa only [hi,hj] using h⟩)
        · exact Or.inr (Or.inr ⟨Or.inr ⟨posA j hj, posB i hi⟩, by simpa only [hi,hj] using h.symm⟩)
      · rcases (p.adj_iff i j).mp ⟨h,he⟩ with h | h | ⟨_,h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact False.elim (h.2 (Or.inl ⟨rfl,rfl⟩))
    · rintro (h | h | ⟨h,hab⟩)
      · exact ((p.adj_iff i j).mpr (Or.inl h)).1
      · exact ((p.adj_iff i j).mpr (Or.inr (Or.inl h))).1
      · rcases h with ⟨hi,hj⟩ | ⟨hj,hi⟩
        · rw [show i = 0 from Fin.ext hi, show j = Fin.last p.len from Fin.ext hj,
              p.first, p.last]
          exact hab
        · rw [show j = 0 from Fin.ext hj, show i = Fin.last p.len from Fin.ext hi,
              p.first, p.last]
          exact hab.symm

private lemma Route.mem_range_iff (p : Route H a b) (x : V) :
    x ∈ Set.range p.f ↔ x = a ∨ x = b ∨ x ∈ p.interior := by
  constructor
  · rintro ⟨i,rfl⟩
    by_cases h : i.val = 0
    · rw [show i = 0 from Fin.ext h]
      exact Or.inl p.first
    · by_cases h' : i.val = p.len
      · rw [show i = Fin.last p.len from Fin.ext h']
        exact Or.inr (Or.inl p.last)
      · exact Or.inr (Or.inr ⟨i, by omega, by omega, rfl⟩)
  · rintro (rfl | rfl | ⟨i, _, _, hi⟩)
    · exact ⟨0,p.first⟩
    · exact ⟨Fin.last p.len,p.last⟩
    · exact ⟨i,hi⟩

private lemma Route.walkBetween (p : Route H a b) {S : Set V}
    {j k : Fin (p.len+1)} (hjk : j.val ≤ k.val)
    (hS : ∀ i : Fin (p.len+1), j.val ≤ i.val → i.val ≤ k.val → p.f i ∈ S) :
    ReachIn H S (p.f j) (p.f k) := by
  induction j using Fin.reverseInduction with
  | last =>
    have he : k = Fin.last p.len := Fin.ext (by simp at hjk ⊢; omega)
    subst k
    exact reachIn_refl (hS _ le_rfl le_rfl)
  | cast i ih =>
    by_cases he : i.castSucc = k
    · subst k
      exact reachIn_refl (hS _ le_rfl le_rfl)
    · have hlt : i.val < k.val := by
        have hn : i.val ≠ k.val := fun e => he (Fin.ext e)
        exact lt_of_le_of_ne hjk hn
      apply reachIn_trans (b := p.f i.succ)
      · exact reachIn_adj (hS _ le_rfl hjk) (hS _ (by simp) hlt)
          ((p.adj_iff _ _).2 (Or.inl rfl))
      · exact ih hlt (fun z hz hk => hS z (by simp at hz ⊢; omega) hk)

private lemma Route.reaches (p : Route H a b) {S : Set V}
    (hS : ∀ i, p.f i ∈ S) : ReachIn H S a b := by
  simpa only [p.first, p.last] using p.walkBetween (j := 0) (k := Fin.last p.len)
    (by simp) (fun i _ _ => hS i)

private lemma cyc_adj_of_ge {m : ℕ} (hm : 2 ≤ m) (i j : Fin m) :
    (cycleGraph m).Adj i j ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
        i.val = 0 ∧ j.val + 1 = m ∨ j.val = 0 ∧ i.val + 1 = m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 2 := ⟨m - 2, by omega⟩
  exact cyc_adj k i j

private lemma Route.adj_ends_of_len_one (p : Route H a b) (hp : p.len = 1) : H.Adj a b := by
  have he : H.Adj (p.f 0) (p.f (Fin.last p.len)) :=
    (p.adj_iff _ _).2 (Or.inl (by simpa using hp.symm))
  simpa only [p.first,p.last] using he

private lemma Route.interior_of_index (p : Route H a b) (i : Fin (p.len+1))
    (hip : 0 < i.val) (hil : i.val < p.len) : p.f i ∈ p.interior :=
  ⟨i,hip,hil,rfl⟩

-- Read one path forward and the other backward to obtain the cyclic order.
private lemma cycle_of_routes {a b : Fin n} (p q : Route G a b)
    (hp : 0 < p.len) (hq : 0 < q.len) (hlen : 3 ≤ p.len + q.len)
    (hends : G.Adj a b → p.len = 1 ∨ q.len = 1)
    (hd : Disjoint p.interior q.interior)
    (hc : ∀ x ∈ p.interior, ∀ y ∈ q.interior, ¬ G.Adj x y) :
    ∃ C : InducedCycle G, C.val = Set.range p.f ∪ Set.range q.f := by
  let m := p.len + q.len
  let f (i : Fin m) : Fin n :=
    if h : i.val ≤ p.len then p.f ⟨i.val,by omega⟩ else
      q.f ⟨m - i.val, by dsimp [m] at *; omega⟩
  have fP (i : Fin m) (h : i.val ≤ p.len) : f i = p.f ⟨i.val, by omega⟩ := dif_pos h
  have fQ (i : Fin m) (h : p.len < i.val) :
      f i = q.f ⟨m - i.val, by dsimp [m] at *; omega⟩ := dif_neg (not_le_of_gt h)
  have mq (i : Fin m) (h : p.len < i.val) : f i ∈ q.interior := by
    have hit := i.isLt
    exact ⟨⟨m - i.val, by dsimp [m] at *; omega⟩, by change 0 < m - i.val; omega,
      by change m - i.val < q.len; dsimp [m] at *; omega, (fQ i h).symm⟩
  have fzero (i : Fin m) (h : i.val = 0) : f i = a := by
    rw [fP i (by omega), show (⟨i.val, by omega⟩ : Fin (p.len+1)) = 0 from Fin.ext h, p.first]
  have flast (i : Fin m) (h : i.val = p.len) : f i = b := by
    rw [fP i (by omega), show (⟨i.val, by omega⟩ : Fin (p.len+1)) = Fin.last p.len from Fin.ext h,
      p.last]
  have fne (i j : Fin m) (hi : i.val ≤ p.len) (hj : p.len < j.val) : f i ≠ f j := by
    have hj' := mq j hj
    by_cases h : i.val = 0
    · rw [fzero i h]
      exact (q.interior_ne_first hj').symm
    by_cases h' : i.val = p.len
    · rw [flast i h']
      exact (q.interior_ne_last hj').symm
    intro he
    have hfi : f i ∈ p.interior := ⟨⟨i.val,by omega⟩, by change 0 < i.val; omega,
      by change i.val < p.len; omega, (fP i hi).symm⟩
    exact Set.disjoint_left.mp hd hfi (he.symm ▸ hj')
  have hf : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val ≤ p.len <;> by_cases hj : j.val ≤ p.len
    · rw [fP i hi, fP j hj] at hij
      exact Fin.ext (congrArg (fun z : Fin (p.len+1) => z.val) (p.f.injective hij))
    · exact False.elim (fne i j hi (by omega) hij)
    · exact False.elim (fne j i hj (by omega) hij.symm)
    · rw [fQ i (by omega), fQ j (by omega)] at hij
      have hv := congrArg Fin.val (q.f.injective hij)
      simp only [Fin.val_mk] at hv
      exact Fin.ext (by omega)
  have fadj (i j : Fin m) (hij : i.val < j.val) :
      G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ i.val = 0 ∧ j.val + 1 = m := by
    by_cases hj : j.val ≤ p.len
    · rw [fP i (by omega), fP j hj, p.adj_iff]
      simp only [Fin.val_mk]
      constructor
      · rintro (e | e | ⟨e, hab⟩)
        · exact Or.inl e
        · omega
        · rcases hends hab with hl | hl <;> dsimp [m] at * <;> omega
      · rintro (e | ⟨hi,e⟩)
        · exact Or.inl e
        · have hq' : q.len = 1 := by dsimp [m] at e; omega
          refine Or.inr (Or.inr ⟨Or.inl ⟨hi, ?_⟩, q.adj_ends_of_len_one hq'⟩)
          dsimp [m] at e
          omega
    · by_cases hi : i.val ≤ p.len
      · by_cases e : i.val = 0
        · have hmj := j.isLt
          have he := q.adj_iff 0 ⟨m - j.val, by dsimp [m] at *; omega⟩
          rw [q.first] at he
          rw [fzero i e, fQ j (by omega), he]
          simp only [Fin.val_zero, Fin.val_mk]
          dsimp [m] at *
          omega
        by_cases e' : i.val = p.len
        · have hmj := j.isLt
          have he := q.adj_iff (Fin.last q.len) ⟨m - j.val, by dsimp [m] at *; omega⟩
          rw [q.last] at he
          rw [flast i e', fQ j (by omega), he]
          simp only [Fin.val_last, Fin.val_mk]
          dsimp [m] at *
          omega
        have hfi : f i ∈ p.interior := ⟨⟨i.val,by omega⟩, by change 0 < i.val; omega,
      by change i.val < p.len; omega, (fP i hi).symm⟩
        have hnot := hc _ hfi _ (mq j (by omega))
        simp only [hnot, false_iff]
        omega
      · rw [fQ i (by omega), fQ j (by omega), q.adj_iff]
        have hmi := i.isLt
        have hmj := j.isLt
        simp only [Fin.val_mk]
        dsimp [m] at *
        omega
  have hm : 2 ≤ m := by dsimp [m]; omega
  let e : cycleGraph m ≃g G.induce (Set.range f) :=
    ⟨Equiv.ofInjective f hf, fun {i j} => by
      change G.Adj (f i) (f j) ↔ (cycleGraph m).Adj i j
      rcases lt_trichotomy i.val j.val with h | h | h
      · rw [fadj i j h, cyc_adj_of_ge hm]
        have h' := i.isLt
        have h'' := j.isLt
        omega
      · have he : i = j := Fin.ext h
        subst j
        exact iff_of_false (fun h => h.ne rfl) (fun h => h.ne rfl)
      · rw [G.adj_comm, fadj j i h, cyc_adj_of_ge hm]
        have h' := i.isLt
        have h'' := j.isLt
        omega⟩
  refine ⟨⟨Set.range f, m, hlen, ⟨e⟩⟩, ?_⟩
  ext x
  change (∃ i : Fin m, f i = x) ↔ (∃ i, p.f i = x) ∨ (∃ j, q.f j = x)
  constructor
  · rintro ⟨i,rfl⟩
    by_cases hi : i.val ≤ p.len
    · exact Or.inl ⟨_, (fP i hi).symm⟩
    · exact Or.inr ⟨_, (fQ i (by omega)).symm⟩
  · rintro (⟨i,rfl⟩ | ⟨j,rfl⟩)
    · let k : Fin m := ⟨i.val, by dsimp [m]; omega⟩
      exact ⟨k, fP k (by change i.val ≤ p.len; omega)⟩
    · by_cases hj : j.val = 0
      · have hj' : j = 0 := Fin.ext hj
        subst j
        exact ⟨⟨0, by dsimp [m]; omega⟩, (fzero _ rfl).trans q.first.symm⟩
      by_cases hj' : j.val = q.len
      · have hj'' : j = Fin.last q.len := Fin.ext hj'
        subst j
        exact ⟨⟨p.len, by dsimp [m]; omega⟩, (flast _ rfl).trans q.last.symm⟩
      let k : Fin m := ⟨m - j.val, by omega⟩
      have hk : p.len < k.val := by dsimp [k,m]; omega
      rw [← show (⟨m-k.val, by dsimp [m] at *; omega⟩ : Fin (q.len+1)) = j from
        Fin.ext (by dsimp [k,m]; omega)]
      exact ⟨k, fQ k hk⟩

private lemma cycle_rotate (k : ℕ) (i : Fin (k+3)) :
    ∃ r : cycleGraph (k+3) ≃g cycleGraph (k+3), ∀ j, r j = i + j := by
  refine ⟨⟨⟨(i + ·), (· - i), ?_, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro j
    change i + j - i = j
    abel
  · intro j
    change i + (j-i) = j
    abel
  · intro j l
    change (cycleGraph (k+3)).Adj (i+j) (i+l) ↔ _
    simp only [show k + 3 = (k+1) + 2 by rfl, cycleGraph_adj]
    rw [show i+j-(i+l) = j-l by abel, show i+l-(i+j) = l-j by abel]

private lemma cycle_reflect (k : ℕ) (i : Fin (k+3)) :
    ∃ r : cycleGraph (k+3) ≃g cycleGraph (k+3), ∀ j, r j = i - j := by
  refine ⟨⟨⟨(i - ·), (i - ·), ?_, ?_⟩, ?_⟩, fun _ => rfl⟩
  · intro j
    change i - (i-j) = j
    abel
  · intro j
    change i - (i-j) = j
    abel
  · intro j l
    change (cycleGraph (k+3)).Adj (i-j) (i-l) ↔ _
    simp only [show k + 3 = (k+1) + 2 by rfl, cycleGraph_adj]
    rw [show i-j-(i-l) = l-j by abel, show i-l-(i-j) = j-l by abel, or_comm]

private lemma cycle_base (C : InducedCycle G) :
    ∃ k : ℕ, Nonempty (cycleGraph (k+3) ≃g G.induce C.val) := by
  obtain ⟨m, hm, e⟩ := C.property
  exact ⟨m-3, by rwa [show m-3+3=m by omega]⟩

private lemma cycle_index_of_edge (C : InducedCycle G) {x y : Fin n}
    (hx : x ∈ C.val) (hy : y ∈ C.val) (hxy : G.Adj x y) :
    ∃ (k : ℕ) (e : cycleGraph (k+3) ≃g G.induce C.val),
      (e 0).val = x ∧ (e (Fin.last (k+2))).val = y := by
  obtain ⟨k, ⟨e⟩⟩ := cycle_base C
  let i := e.symm ⟨x,hx⟩
  let j := e.symm ⟨y,hy⟩
  have hi : e i = ⟨x,hx⟩ := RelIso.apply_symm_apply e _
  have hj : e j = ⟨y,hy⟩ := RelIso.apply_symm_apply e _
  have he : (cycleGraph (k+3)).Adj i j := by
    rw [← e.map_adj_iff, hi, hj]
    exact hxy
  have hlast : (Fin.last (k+2) : Fin (k+3)) + 1 = 0 := by
    apply Fin.ext
    have h1 : (1 : Fin (k+3)).val = 1 := by simp
    simp only [Fin.val_add, Fin.val_last, h1, Fin.val_zero, Nat.mod_self]
  change (cycleGraph ((k+1)+2)).Adj i j at he
  rcases cycleGraph_adj.mp he with h | h
  · obtain ⟨r,hr⟩ := cycle_rotate k i
    have h' : i + Fin.last (k+2) = j := by
      have he' := (sub_eq_iff_eq_add.mp h)
      calc
        i + Fin.last (k+2) = (1+j) + Fin.last (k+2) := congrArg (· + Fin.last (k+2)) he'
        _ = j + (Fin.last (k+2) + 1) := by abel
        _ = j := by rw [hlast, add_zero]
    exact ⟨k, RelIso.trans r e, by simpa [hr, hi], by simpa [hr, h', hj]⟩
  · obtain ⟨r,hr⟩ := cycle_reflect k i
    have h' : i - Fin.last (k+2) = j := by
      have he' := (sub_eq_iff_eq_add.mp h)
      calc
        i - Fin.last (k+2) = (1+i) - (Fin.last (k+2) + 1) := by abel
        _ = j := by rw [hlast, sub_zero, he']
    exact ⟨k, RelIso.trans r e, by simpa [hr, hi], by simpa [hr, h', hj]⟩

private def route_of_cycle_prefix {S : Set (Fin n)} {m : ℕ} (hm : 2 ≤ m)
    (e : cycleGraph m ≃g G.induce S) (l : ℕ) (hl : l < m) :
    Route G (e ⟨0, by omega⟩).val (e ⟨l,hl⟩).val where
  len := l
  f := ⟨fun i => (e ⟨i.val, by omega⟩).val, by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin m => z.val) (e.injective (Subtype.ext h)))⟩
  first := rfl
  last := rfl
  adj_iff i j := by
    change (G.induce S).Adj (e ⟨i.val, by omega⟩) (e ⟨j.val, by omega⟩) ↔ _
    rw [e.map_adj_iff, cyc_adj_of_ge hm]
    simp only [Fin.val_mk]
    constructor
    · rintro (h | h | ⟨h₀, hm'⟩ | ⟨h₀, hm'⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have h₁ : j.val = l := by omega
        refine Or.inr (Or.inr ⟨Or.inl ⟨h₀,h₁⟩, ?_⟩)
        change (G.induce S).Adj (e _) (e _)
        rw [e.map_adj_iff, cyc_adj_of_ge hm]
        exact Or.inr (Or.inr (Or.inl ⟨rfl,by change l+1=m; omega⟩))
      · have h₁ : i.val = l := by omega
        refine Or.inr (Or.inr ⟨Or.inr ⟨h₀,h₁⟩, ?_⟩)
        change (G.induce S).Adj (e _) (e _)
        rw [e.map_adj_iff, cyc_adj_of_ge hm]
        exact Or.inr (Or.inr (Or.inl ⟨rfl,by change l+1=m; omega⟩))
    · rintro (h | h | ⟨h, he⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · rcases h with ⟨hi,hj⟩ | ⟨hj,hi⟩
        · have h' : (G.induce S).Adj (e ⟨0,by omega⟩) (e ⟨l,hl⟩) := he
          rw [e.map_adj_iff, cyc_adj_of_ge hm] at h'
          simpa only [hi,hj] using h'
        · have h' : (G.induce S).Adj (e ⟨l,hl⟩) (e ⟨0,by omega⟩) := he.symm
          rw [e.map_adj_iff, cyc_adj_of_ge hm] at h'
          simpa only [hi,hj] using h'

private lemma cycle_route_edge (C : InducedCycle G) {x y : Fin n}
    (hx : x ∈ C.val) (hy : y ∈ C.val) (hxy : G.Adj x y) :
    ∃ p : Route G x y, 2 ≤ p.len ∧ C.val = Set.range p.f := by
  obtain ⟨k,e,he,he'⟩ := cycle_index_of_edge C hx hy hxy
  let p := route_of_cycle_prefix (by omega : 2 ≤ k+3) e (k+2) (by omega)
  have hs : C.val = Set.range p.f := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
      exact ⟨i, congrArg Subtype.val hi⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  refine ⟨he ▸ he' ▸ p, ?_⟩
  cases he
  cases he'
  exact ⟨by change 2 ≤ k+2; omega, hs⟩

-- Removing the middle vertex of a specified two-edge path opens the cycle into its other path.
private lemma cycle_route_triple (C : InducedCycle G) {x u y : Fin n}
    (hx : x ∈ C.val) (hu : u ∈ C.val) (hy : y ∈ C.val)
    (hxu : G.Adj x u) (huy : G.Adj u y) (hxy : x ≠ y) :
    ∃ p : Route G x y, 1 ≤ p.len ∧ C.val = insert u (Set.range p.f) ∧
      ∀ z ∈ p.interior, z ≠ u ∧ ¬ G.Adj u z := by
  obtain ⟨k,e,hex,heu⟩ := cycle_index_of_edge C hx hu hxu
  obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
  have hAdj : (cycleGraph (k+3)).Adj (Fin.last (k+2)) j := by
    rw [← e.map_adj_iff, hj]
    change G.Adj (e (Fin.last (k+2))).val y
    rwa [heu]
  have hne : j.val ≠ 0 := by
    intro h
    have h' : j = 0 := Fin.ext h
    exact hxy (hex.symm.trans (h' ▸ congrArg Subtype.val hj))
  have hj' : j.val = k+1 := by
    rw [cyc_adj_of_ge (by omega : 2 ≤ k+3)] at hAdj
    simp only [Fin.val_last] at hAdj
    omega
  have hey : (e (⟨k+1,by omega⟩ : Fin (k+3))).val = y := by
    have h : (⟨k+1,by omega⟩ : Fin (k+3)) = j := Fin.ext hj'.symm
    exact h ▸ congrArg Subtype.val hj
  let p := route_of_cycle_prefix (by omega : 2 ≤ k+3) e (k+1) (by omega)
  have hs : C.val = insert u (Set.range p.f) := by
    ext z
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := e.surjective ⟨z,hz⟩
      have hiBound := i.isLt
      by_cases h : i.val = k+2
      · have heq : i = Fin.last (k+2) := Fin.ext h
        exact Or.inl ((congrArg Subtype.val hi).symm.trans (heq ▸ heu))
      · exact Or.inr ⟨⟨i.val,by change i.val < k+2; omega⟩, congrArg Subtype.val hi⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · rw [← heu]
        exact (e (Fin.last (k+2))).property
      · have hBound : i.val < k+2 := i.isLt
        exact (e ⟨i.val,by omega⟩).property
  have hinside : ∀ z ∈ p.interior, z ≠ u ∧ ¬ G.Adj u z := by
    rintro z ⟨i,hi,hil,rfl⟩
    have hilt : i.val < k+1 := hil
    let i' : Fin (k+3) := ⟨i.val,by omega⟩
    have he : p.f i = (e i').val := rfl
    rw [he, ← heu]
    constructor
    · intro h'
      have hidx := e.injective (Subtype.ext h')
      have hval := congrArg Fin.val hidx
      change i.val = k+2 at hval
      omega
    · intro h'
      have h'' : (G.induce C.val).Adj (e (Fin.last (k+2))) (e i') := h'
      rw [e.map_adj_iff, cyc_adj_of_ge (by omega : 2 ≤ k+3)] at h''
      change ((k+2)+1 = i.val ∨ i.val+1 = k+2 ∨ k+2=0 ∧ i.val+1=k+3 ∨
        i.val=0 ∧ k+2+1=k+3) at h''
      omega
  refine ⟨hex ▸ hey ▸ p, ?_⟩
  cases hex
  cases hey
  exact ⟨by change 1 ≤ k+1; omega, hs, hinside⟩

private def Route.one (hab : H.Adj a b) : Route H a b where
  len := 1
  f := ⟨![a,b], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [hab.ne,hab.ne.symm]⟩
  first := rfl
  last := rfl
  adj_iff i j := by
    change H.Adj ((![a,b] : Fin 2 → V) i) ((![a,b] : Fin 2 → V) j) ↔ _
    fin_cases i <;> fin_cases j <;> simp [hab,hab.symm]

private def Route.two {u : V} (hau : H.Adj a u) (hub : H.Adj u b) (hab : a ≠ b) :
    Route H a b where
  len := 2
  f := ⟨![a,u,b], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [hau.ne, hau.ne.symm, hub.ne, hub.ne.symm,
      hab,hab.symm]⟩
  first := rfl
  last := rfl
  adj_iff i j := by
    change H.Adj ((![a,u,b] : Fin 3 → V) i) ((![a,u,b] : Fin 3 → V) j) ↔ _
    fin_cases i <;> fin_cases j <;> simp [hau,hub,hau.symm,hub.symm,H.adj_comm b a]

private lemma Route.two_interior {u : V} (hau : H.Adj a u) (hub : H.Adj u b) (hab : a ≠ b) :
    (Route.two hau hub hab).interior = {u} := by
  ext x
  constructor
  · rintro ⟨i,hi,hj,he⟩
    have eq : i = 1 := Fin.ext (by change i.val = 1; change i.val < 2 at hj; omega)
    subst i
    exact he.symm
  · rintro (rfl : x = u)
    exact ⟨1,by change 0 < 1; omega,by change 1 < 2; omega,rfl⟩

private lemma Route.adj_first_iff (p : Route H a b) {i : Fin (p.len+1)}
    (h0 : 0 < i.val) (hl : i.val < p.len) : H.Adj a (p.f i) ↔ i.val = 1 := by
  have h := p.adj_iff 0 i
  rw [p.first] at h
  rw [h]
  simp only [Fin.val_zero]
  omega

private lemma Route.adj_last_iff (p : Route H a b) {i : Fin (p.len+1)}
    (h0 : 0 < i.val) (hl : i.val < p.len) : H.Adj (p.f i) b ↔ i.val+1 = p.len := by
  have h := p.adj_iff i (Fin.last p.len)
  rw [p.last] at h
  rw [h]
  simp only [Fin.val_last]
  omega

private lemma Route.internal_adjacent (p : Route H a b) {i j : Fin (p.len+1)}
    (h : i.val + 1 = j.val) : H.Adj (p.f i) (p.f j) := (p.adj_iff i j).2 (Or.inl h)

private def Route.nearFirst (p : Route H a b) (hp : 1 < p.len) : Fin (p.len+1) :=
  ⟨1,by omega⟩

private def Route.nearLast (p : Route H a b) (hp : 1 < p.len) : Fin (p.len+1) :=
  ⟨p.len-1,by omega⟩

private lemma Route.L_adj (p : Route H a b) (hp : 1 < p.len) :
    H.Adj a (p.f (p.nearFirst hp)) :=
  (p.adj_first_iff (by change 0 < 1; omega) (by change 1 < p.len; omega)).2 rfl

private lemma Route.R_adj (p : Route H a b) (hp : 1 < p.len) :
    H.Adj (p.f (p.nearLast hp)) b :=
  (p.adj_last_iff (by change 0 < p.len-1; omega) (by change p.len-1 < p.len; omega)).2
    (by change p.len-1+1=p.len; omega)

private lemma Route.L_mem (p : Route H a b) (hp : 1 < p.len) :
    p.f (p.nearFirst hp) ∈ p.interior :=
  ⟨_, by change 0 < 1; omega, by change 1 < p.len; omega, rfl⟩

private lemma Route.R_mem (p : Route H a b) (hp : 1 < p.len) :
    p.f (p.nearLast hp) ∈ p.interior :=
  ⟨_, by change 0 < p.len-1; omega, by change p.len-1 < p.len; omega, rfl⟩

private lemma Route.len_ge_three {u : V} (p : Route H a b) (hg : (5 : ℕ∞) ≤ H.egirth)
    (hau : H.Adj a u) (hub : H.Adj u b) (hab : a ≠ b)
    (havoid : ∀ z ∈ p.interior, z ≠ u) : 3 ≤ p.len := by
  have hpos := p.ne_at_zero hab
  by_contra! h
  have hcases : p.len = 1 ∨ p.len = 2 := by omega
  rcases hcases with he | he
  · exact no_triangle hg hau hub (p.adj_ends_of_len_one he).symm
  · have hp : 1 < p.len := by omega
    have hi : p.f (p.nearFirst hp) ≠ u := havoid _ (p.L_mem hp)
    have heq : p.nearFirst hp = p.nearLast hp := Fin.ext (by change 1 = p.len-1; omega)
    have hr := p.R_adj hp
    rw [← heq] at hr
    exact no_square hg hau hub hr.symm (p.L_adj hp).symm hab hi.symm

private lemma cycle_of_triple_route {a u b : Fin n} (hg : (5 : ℕ∞) ≤ G.egirth)
    (hau : G.Adj a u) (hub : G.Adj u b) (hab : a ≠ b) (p : Route G a b)
    (havoid : ∀ z ∈ p.interior, z ≠ u ∧ ¬ G.Adj u z) :
    ∃ C : InducedCycle G, C.val = insert u (Set.range p.f) := by
  let q := Route.two hau hub hab
  have hq : q.interior = {u} := Route.two_interior hau hub hab
  obtain ⟨C,hC⟩ := cycle_of_routes p q (p.ne_at_zero hab) (by change 0 < 2; omega)
    (by change 3 ≤ p.len+2; have := p.ne_at_zero hab; omega)
    (fun h => (no_triangle hg hau hub h.symm).elim)
    (by rw [hq]; exact Set.disjoint_left.mpr (fun z hz hu => (havoid z hz).1 hu))
    (by rw [hq]; rintro x hx _ rfl h; exact (havoid x hx).2 h.symm)
  refine ⟨C, ?_⟩
  rw [hC]
  ext z
  simp only [Set.mem_union, q.mem_range_iff z, hq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have ha : z = a → z ∈ Set.range p.f := fun h => (p.mem_range_iff z).2 (Or.inl h)
  have hb : z = b → z ∈ Set.range p.f := fun h => (p.mem_range_iff z).2 (Or.inr (Or.inl h))
  tauto

private abbrev CycleChain (C D : InducedCycle G) :=
  Relation.ReflTransGen (sharesThreeEdgePath (G := G)) C D

private lemma CycleChain.flip {C D : InducedCycle G} (h : CycleChain C D) : CycleChain D C := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨p,hm,ha⟩ := h
    exact (.single ⟨p, fun i => ⟨(hm i).2,(hm i).1⟩,ha⟩ : CycleChain _ _).trans ih

private lemma chain_of_four {C D : InducedCycle G} {a b c d : Fin n}
    (hg : (5 : ℕ∞) ≤ G.egirth) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hac : a ≠ c) (hbd : b ≠ d)
    (ha : a ∈ C.val ∩ D.val) (hb : b ∈ C.val ∩ D.val)
    (hc : c ∈ C.val ∩ D.val) (hd : d ∈ C.val ∩ D.val) : CycleChain C D := by
  have had : a ≠ d := by
    rintro rfl
    exact no_triangle hg hab hbc hcd
  let p : Fin 4 ↪ Fin n := ⟨![a,b,c,d], by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp_all [hab.ne,hab.ne.symm,hbc.ne,hbc.ne.symm,hcd.ne,hcd.ne.symm,
        hac,hac.symm,hbd,hbd.symm,had,had.symm]⟩
  refine .single ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd

private lemma chain_of_route {C D : InducedCycle G} {a b : Fin n} (p : Route G a b)
    (hg : (5 : ℕ∞) ≤ G.egirth) (hlen : 3 ≤ p.len)
    (hm : Set.range p.f ⊆ C.val ∩ D.val) : CycleChain C D := by
  let i0 : Fin (p.len+1) := ⟨0,by omega⟩
  let i1 : Fin (p.len+1) := ⟨1,by omega⟩
  let i2 : Fin (p.len+1) := ⟨2,by omega⟩
  let i3 : Fin (p.len+1) := ⟨3,by omega⟩
  exact chain_of_four hg (p.internal_adjacent (i := i0) (j := i1) rfl)
    (p.internal_adjacent (i := i1) (j := i2) rfl) (p.internal_adjacent (i := i2) (j := i3) rfl)
    (fun e => (by decide : 0 ≠ (2:ℕ)) (congrArg Fin.val (p.f.injective e)))
    (fun e => (by decide : 1 ≠ (3:ℕ)) (congrArg Fin.val (p.f.injective e)))
    (hm ⟨i0,rfl⟩) (hm ⟨i1,rfl⟩) (hm ⟨i2,rfl⟩) (hm ⟨i3,rfl⟩)

private lemma common_left {C D : InducedCycle G} {a u b x : Fin n}
    (hg : (5 : ℕ∞) ≤ G.egirth) (hau : G.Adj a u) (hub : G.Adj u b)
    (hab : a ≠ b) (hax : G.Adj a x) (hxu : x ≠ u)
    (ha : a ∈ C.val ∩ D.val) (hu : u ∈ C.val ∩ D.val)
    (hb : b ∈ C.val ∩ D.val) (hx : x ∈ C.val ∩ D.val) : CycleChain C D :=
  chain_of_four hg hax.symm hau hub hxu hab hx ha hu hb

private lemma common_right {C D : InducedCycle G} {a u b x : Fin n}
    (hg : (5 : ℕ∞) ≤ G.egirth) (hau : G.Adj a u) (hub : G.Adj u b)
    (hab : a ≠ b) (hxb : G.Adj x b) (hxu : x ≠ u)
    (ha : a ∈ C.val ∩ D.val) (hu : u ∈ C.val ∩ D.val)
    (hb : b ∈ C.val ∩ D.val) (hx : x ∈ C.val ∩ D.val) : CycleChain C D :=
  chain_of_four hg hau hub hxb.symm hab hxu.symm ha hu hb hx

-- A contact between a prefix and a suffix gives a new cycle with the prescribed first and last edges.
private lemma recombine_routes {a u b : Fin n} (hg : (5 : ℕ∞) ≤ G.egirth)
    (hau : G.Adj a u) (hub : G.Adj u b) (hab : a ≠ b)
    (p q : Route G a b) (hp : 3 ≤ p.len) (hq : 3 ≤ q.len)
    (pa : ∀ z ∈ p.interior, z ≠ u ∧ ¬ G.Adj u z)
    (qa : ∀ z ∈ q.interior, z ≠ u ∧ ¬ G.Adj u z)
    {i : Fin (p.len+1)} {j : Fin (q.len+1)}
    (hi : 0 < i.val) (hil : i.val+1 < p.len) (hj : 1 < j.val) (hjl : j.val < q.len)
    (ht : p.f i = q.f j ∨ G.Adj (p.f i) (q.f j)) :
    ∃ R : InducedCycle G, a ∈ R.val ∧ u ∈ R.val ∧ b ∈ R.val ∧
      p.f (p.nearFirst (by omega)) ∈ R.val ∧ q.f (q.nearLast (by omega)) ∈ R.val := by
  let S₁ : Set (Fin n) := { z | ∃ k : Fin (p.len+1), 0 < k.val ∧ k.val ≤ i.val ∧ p.f k = z }
  let S₂ : Set (Fin n) := { z | ∃ k : Fin (q.len+1), j.val ≤ k.val ∧ k.val < q.len ∧ q.f k = z }
  let S := {a,b} ∪ (S₁ ∪ S₂)
  have hPi : p.f i ∈ S := Or.inr (Or.inl ⟨i,hi,le_rfl,rfl⟩)
  have hQj : q.f j ∈ S := Or.inr (Or.inr ⟨j,le_rfl,hjl,rfl⟩)
  have h₁ : ReachIn G S a (p.f i) := by
    have h := p.walkBetween (j := 0) (k := i) (by simp) (S := S) (by
      intro k _ hk
      by_cases h : k.val = 0
      · have h' : k = 0 := Fin.ext h
        subst k
        exact Or.inl (Or.inl p.first)
      · exact Or.inr (Or.inl ⟨k,by omega,hk,rfl⟩))
    simpa only [p.first] using h
  have h₂ : ReachIn G S (q.f j) b := by
    have h := q.walkBetween (j := j) (k := Fin.last q.len) (by simp; omega) (S := S) (by
      intro k hk hk'
      by_cases h : k.val = q.len
      · have h' : k = Fin.last q.len := Fin.ext h
        subst k
        exact Or.inl (Or.inr (show q.f (Fin.last q.len) = b from q.last))
      · exact Or.inr (Or.inr ⟨k,hk,by simp at hk'; omega,rfl⟩))
    simpa only [q.last] using h
  have hm : ReachIn G S (p.f i) (q.f j) := by
    rcases ht with e | e
    · exact e ▸ reachIn_refl hPi
    · exact reachIn_adj hPi hQj e
  obtain ⟨r,hr⟩ := route_of_reachIn (reachIn_trans h₁ (reachIn_trans hm h₂))
  have hri (z : Fin n) (hz : z ∈ r.interior) : z ∈ S₁ ∨ z ∈ S₂ := by
    have hz' := hz
    obtain ⟨k,hk,hkl,e⟩ := hz'
    rcases hr k with he | h
    · exfalso
      change r.f k = a ∨ r.f k ∈ ({b} : Set (Fin n)) at he
      exact he.elim (fun he => r.interior_ne_first hz (e.symm.trans he))
        (fun he => r.interior_ne_last hz (e.symm.trans he))
    · exact e ▸ h
  have havoid (z : Fin n) (hz : z ∈ r.interior) : z ≠ u ∧ ¬ G.Adj u z := by
    rcases hri z hz with ⟨k,hk,hkl,rfl⟩ | ⟨k,hk,hkl,rfl⟩
    · exact pa _ (p.interior_of_index k hk (by omega))
    · exact qa _ (q.interior_of_index k (by omega) hkl)
  have hrl := r.len_ge_three hg hau hub hab (fun z hz => (havoid z hz).1)
  obtain ⟨R,hR⟩ := cycle_of_triple_route hg hau hub hab r havoid
  have hleft : r.f (r.nearFirst (by omega)) = p.f (p.nearFirst (by omega)) := by
    let x := r.f (r.nearFirst (by omega))
    have he : G.Adj a x := r.L_adj (by omega)
    rcases hri x (r.L_mem (by omega)) with ⟨k,hk,hki,hkx⟩ | ⟨k,hk,hki,hkx⟩
    · have hkv := (p.adj_first_iff hk (by omega)).1 (hkx ▸ he)
      exact hkx.symm.trans (congrArg p.f (Fin.ext hkv))
    · have hkv := (q.adj_first_iff (by omega) hki).1 (hkx ▸ he)
      omega
  have hright : r.f (r.nearLast (by omega)) = q.f (q.nearLast (by omega)) := by
    let x := r.f (r.nearLast (by omega))
    have he : G.Adj x b := r.R_adj (by omega)
    rcases hri x (r.R_mem (by omega)) with ⟨k,hk,hki,hkx⟩ | ⟨k,hk,hki,hkx⟩
    · have hkv := (p.adj_last_iff hk (by omega)).1 (hkx ▸ he)
      omega
    · have hkv := (q.adj_last_iff (by omega) hki).1 (hkx ▸ he)
      exact hkx.symm.trans (congrArg q.f (Fin.ext (by change k.val=q.len-1; omega)))
  exact ⟨R, hR ▸ Or.inr ⟨0,r.first⟩, hR ▸ Or.inl rfl,
    hR ▸ Or.inr ⟨Fin.last r.len,r.last⟩, hR ▸ Or.inr ⟨_,hleft⟩, hR ▸ Or.inr ⟨_,hright⟩⟩

-- Two cycles through a fixed two-edge path can be linked using shared three-edge paths.
private lemma chain_of_triple {C D : InducedCycle G} {a u b : Fin n}
    (hg : (5 : ℕ∞) ≤ G.egirth) (hau : G.Adj a u) (hub : G.Adj u b) (hab : a ≠ b)
    (ha : a ∈ C.val ∩ D.val) (hu : u ∈ C.val ∩ D.val) (hb : b ∈ C.val ∩ D.val) :
    CycleChain C D := by
  obtain ⟨p,_,hC,pa⟩ := cycle_route_triple C ha.1 hu.1 hb.1 hau hub hab
  obtain ⟨q,_,hD,qa⟩ := cycle_route_triple D ha.2 hu.2 hb.2 hau hub hab
  have hp := p.len_ge_three hg hau hub hab (fun z hz => (pa z hz).1)
  have hq := q.len_ge_three hg hau hub hab (fun z hz => (qa z hz).1)
  let LP := p.f (p.nearFirst (by omega))
  let RP := p.f (p.nearLast (by omega))
  let LQ := q.f (q.nearFirst (by omega))
  let RQ := q.f (q.nearLast (by omega))
  have pC : Set.range p.f ⊆ C.val := by rw [hC]; exact Set.subset_insert _ _
  have qD : Set.range q.f ⊆ D.val := by rw [hD]; exact Set.subset_insert _ _
  have hLP : LP ∈ C.val := pC ⟨_,rfl⟩
  have hRP : RP ∈ C.val := pC ⟨_,rfl⟩
  have hLQ : LQ ∈ D.val := qD ⟨_,rfl⟩
  have hRQ : RQ ∈ D.val := qD ⟨_,rfl⟩
  have nLP : LP ≠ u := (pa _ (p.L_mem (by omega))).1
  have nRP : RP ≠ u := (pa _ (p.R_mem (by omega))).1
  have nLQ : LQ ≠ u := (qa _ (q.L_mem (by omega))).1
  have nRQ : RQ ≠ u := (qa _ (q.R_mem (by omega))).1
  by_cases hL : LP = LQ
  · exact common_left hg hau hub hab (p.L_adj (by omega)) nLP ha hu hb ⟨hLP,hL.symm ▸ hLQ⟩
  by_cases hR : RP = RQ
  · exact common_right hg hau hub hab (p.R_adj (by omega)) nRP ha hu hb ⟨hRP,hR.symm ▸ hRQ⟩
  have hbridge {i : Fin (p.len+1)} {j : Fin (q.len+1)}
      (hi : 0 < i.val) (hil : i.val < p.len) (hj : 0 < j.val) (hjl : j.val < q.len)
      (ht : p.f i = q.f j ∨ G.Adj (p.f i) (q.f j)) : CycleChain C D := by
    by_cases h : i.val+1 < p.len ∧ 1 < j.val
    · obtain ⟨R,ha',hu',hb',hL',hR'⟩ :=
        recombine_routes hg hau hub hab p q hp hq pa qa hi h.1 h.2 hjl ht
      exact (common_left hg hau hub hab (p.L_adj (by omega)) nLP
          ⟨ha.1,ha'⟩ ⟨hu.1,hu'⟩ ⟨hb.1,hb'⟩ ⟨hLP,hL'⟩).trans
        (common_right hg hau hub hab (q.R_adj (by omega)) nRQ
          ⟨ha',ha.2⟩ ⟨hu',hu.2⟩ ⟨hb',hb.2⟩ ⟨hR',hRQ⟩)
    by_cases h' : j.val+1 < q.len ∧ 1 < i.val
    · obtain ⟨R,ha',hu',hb',hL',hR'⟩ :=
        recombine_routes hg hau hub hab q p hq hp qa pa hj h'.1 h'.2 hil
          (ht.elim (fun e => Or.inl e.symm) (fun e => Or.inr e.symm))
      exact (common_right hg hau hub hab (p.R_adj (by omega)) nRP
          ⟨ha.1,ha'⟩ ⟨hu.1,hu'⟩ ⟨hb.1,hb'⟩ ⟨hRP,hR'⟩).trans
        (common_left hg hau hub hab (q.L_adj (by omega)) nLQ
          ⟨ha',ha.2⟩ ⟨hu',hu.2⟩ ⟨hb',hb.2⟩ ⟨hL',hLQ⟩)
    have he : (i.val = 1 ∧ j.val = 1) ∨
        (i.val+1 = p.len ∧ j.val+1 = q.len) := by omega
    rcases he with ⟨hi',hj'⟩ | ⟨hi',hj'⟩
    · have ei : i = p.nearFirst (by omega) := Fin.ext hi'
      have ej : j = q.nearFirst (by omega) := Fin.ext hj'
      rw [ei,ej] at ht
      exact False.elim (ht.elim hL (fun he =>
        no_triangle hg (p.L_adj (by omega)) he (q.L_adj (by omega)).symm))
    · have ei : i = p.nearLast (by omega) := Fin.ext (by change i.val = p.len-1; omega)
      have ej : j = q.nearLast (by omega) := Fin.ext (by change j.val = q.len-1; omega)
      rw [ei,ej] at ht
      exact False.elim (ht.elim hR (fun he =>
        no_triangle hg (p.R_adj (by omega)).symm he (q.R_adj (by omega))))
  by_contra hn
  have hc (x : Fin n) (hx : x ∈ p.interior) (y : Fin n) (hy : y ∈ q.interior) :
      x ≠ y ∧ ¬G.Adj x y := by
    obtain ⟨i,hi,hil,rfl⟩ := hx
    obtain ⟨j,hj,hjl,rfl⟩ := hy
    exact ⟨fun e => hn (hbridge hi hil hj hjl (Or.inl e)),
      fun e => hn (hbridge hi hil hj hjl (Or.inr e))⟩
  obtain ⟨R,hR⟩ := cycle_of_routes p q (by omega) (by omega) (by omega)
    (fun h => (no_triangle hg hau hub h.symm).elim)
    (Set.disjoint_left.mpr (fun x hx hy => (hc x hx x hy).1 rfl))
    (fun x hx y hy => (hc x hx y hy).2)
  have hCR : CycleChain C R :=
    chain_of_route p hg hp (fun x hx => ⟨pC hx,hR ▸ Or.inl hx⟩)
  have hDR : CycleChain D R :=
    chain_of_route q hg hq (fun x hx => ⟨qD hx,hR ▸ Or.inr hx⟩)
  exact hn (hCR.trans hDR.flip)

private def Outside (H : SimpleGraph V) (v : V) : Set V :=
  {w | w ≠ v ∧ ¬ H.Adj v w}

-- The ports at one end of an edge are the neighbors other than its opposite end.
private def Port (H : SimpleGraph V) (u v : V) : Set V :=
  {x | H.Adj u x ∧ x ≠ v}

private def Middle (H : SimpleGraph V) (u v : V) : Set V :=
  Outside H u ∩ Outside H v

private lemma port_outside {u v x : V} (hg : (5 : ℕ∞) ≤ H.egirth)
    (huv : H.Adj u v) (hx : x ∈ Port H u v) : x ∈ Outside H v :=
  ⟨hx.2, fun h => no_triangle hg huv h hx.1.symm⟩

private lemma outside_cases {u v x : V} (huv : H.Adj u v) (hx : x ∈ Outside H u) :
    x ∈ Middle H u v ∨ x ∈ Port H v u := by
  by_cases h : H.Adj v x
  · exact Or.inr ⟨h,hx.1⟩
  · exact Or.inl ⟨hx, fun e => hx.2 (e.symm ▸ huv), h⟩

private lemma reachIn_transfer {K : SimpleGraph V} {S T : Set V} (hst : S ⊆ T)
    (hk : ∀ x ∈ S, ∀ y ∈ S, H.Adj x y → K.Adj x y)
    (h : ReachIn H S a b) : ReachIn K T a b := by
  obtain ⟨ha,hb,⟨w⟩⟩ := h
  let f : H.induce S →g K.induce T :=
    ⟨fun x => ⟨x.val,hst x.property⟩, fun {x y} hxy => hk _ x.property _ y.property hxy⟩
  exact ⟨hst ha,hst hb,⟨w.map f⟩⟩

private lemma walk_next {u v : V} (w : H.Walk u v) (hne : u ≠ v) :
    ∃ z, H.Adj u z := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨_,h⟩

private lemma reachIn_exit {S X : Set V} (hr : ReachIn H S a b)
    (ha : a ∈ X) (hb : b ∉ X) :
    ∃ x, ReachIn H X a x ∧ ∃ y ∈ S, y ∉ X ∧ H.Adj x y := by
  obtain ⟨has,hbs,⟨w⟩⟩ := hr
  have go {u v : S} (p : (H.induce S).Walk u v) (hu : u.val ∈ X) (hv : v.val ∉ X) :
      ∃ x, ReachIn H X u.val x ∧ ∃ y ∈ S, y ∉ X ∧ H.Adj x y := by
    induction p with
    | nil => exact (hv hu).elim
    | @cons u z v h p ih =>
      by_cases hz : z.val ∈ X
      · obtain ⟨x,hx,rest⟩ := ih hz hv
        exact ⟨x, reachIn_trans (reachIn_adj hu hz h) hx, rest⟩
      · exact ⟨u.val,reachIn_refl hu,z.val,z.property,hz,h⟩
  exact go w ha hb

private lemma middle_attaches {u v x a₀ : V} (huv : H.Adj u v)
    (hs : (H.induce (Outside H v)).Preconnected)
    (hx : x ∈ Middle H u v) (ha₀ : a₀ ∈ Outside H v)
    (hpa₀ : a₀ ∈ Port H u v) :
    ∃ a ∈ Port H u v, ∃ y, ReachIn H (Middle H u v) x y ∧ H.Adj a y := by
  obtain ⟨z,hz,w,hw,hn,he⟩ :=
    reachIn_exit (⟨hx.2,ha₀,hs ⟨x,hx.2⟩ ⟨a₀,ha₀⟩⟩ : ReachIn H (Outside H v) x a₀)
      hx (fun h => h.1.2 hpa₀.1)
  rcases outside_cases huv.symm hw with hm | hp
  · exact (hn ⟨hm.2,hm.1⟩).elim
  · exact ⟨w,hp,z,hz,he.symm⟩

private lemma port_adj_middle {u v b x : V} (hg : (5 : ℕ∞) ≤ H.egirth) (huv : H.Adj u v)
    (hs : (H.induce (Outside H u)).Preconnected)
    (hb : b ∈ Port H v u) (hx : x ∈ Middle H u v) :
    ∃ z ∈ Middle H u v, H.Adj b z := by
  have hbo := port_outside hg huv.symm hb
  have hn : (⟨b,hbo⟩ : Outside H u) ≠ ⟨x,hx.1⟩ := by
    intro e
    have he : b = x := congrArg Subtype.val e
    exact hx.2.2 (he ▸ hb.1)
  obtain ⟨w⟩ := hs ⟨b,hbo⟩ ⟨x,hx.1⟩
  obtain ⟨z,h⟩ := walk_next w hn
  rcases outside_cases huv z.property with hz | hz
  · exact ⟨z.val,hz,h⟩
  · exact (no_triangle hg hb.1 h hz.1.symm).elim

private lemma cycle_of_edge_route {u v : Fin n} (huv : G.Adj u v) (p : Route G u v)
    (hp : 2 ≤ p.len) :
    ∃ C : InducedCycle G, C.val = Set.range p.f := by
  let q := Route.one huv
  have hq : q.interior = ∅ := by
    ext x
    constructor
    · rintro ⟨i,hi,hj,_⟩
      change i.val < 1 at hj
      omega
    · simp
  obtain ⟨C,hC⟩ := cycle_of_routes p q (by omega) (by change 0 < 1; omega)
    (by change 3 ≤ p.len+1; omega) (fun _ => Or.inr rfl)
    (by rw [hq]; simp) (by rw [hq]; simp)
  refine ⟨C,?_⟩
  rw [hC]
  apply Set.union_eq_left.mpr
  intro x hx
  rw [q.mem_range_iff x, hq] at hx
  exact (p.mem_range_iff x).2 (hx.elim Or.inl (fun h =>
    h.elim (fun h => Or.inr (Or.inl h)) (fun h => h.elim)))

private def ThroughEdge (C : InducedCycle G) (u v a b : Fin n) : Prop :=
  u ∈ C.val ∧ v ∈ C.val ∧ a ∈ C.val ∧ b ∈ C.val

-- Ports attached to the same component outside both stars give a cycle through the edge.
private lemma cycle_through_ports {u v a b y z : Fin n} (hg : (5 : ℕ∞) ≤ G.egirth)
    (huv : G.Adj u v) (ha : a ∈ Port G u v) (hb : b ∈ Port G v u)
    (hr : ReachIn G (Middle G u v) y z)
    (hay : G.Adj a y) (hbz : G.Adj b z) :
    ∃ C : InducedCycle G, ThroughEdge C u v a b := by
  let X := Middle G u v
  let S : Set (Fin n) := ({u,v} : Set (Fin n)) ∪ {a,b} ∪ X
  let K := cutEdge G u v
  have insU : u ∈ S := Or.inl (Or.inl (by simp))
  have insV : v ∈ S := Or.inl (Or.inl (by simp))
  have insA : a ∈ S := Or.inl (Or.inr (by simp))
  have insB : b ∈ S := Or.inl (Or.inr (by simp))
  obtain ⟨hy,hz,hw⟩ := hr
  have ha' : G.Adj u a := ha.1
  have hb' : G.Adj v b := hb.1
  have hA : a ∈ Outside G v := port_outside hg huv ha
  have hB : b ∈ Outside G u := port_outside hg huv.symm hb
  have h₁ : K.Adj u a := ⟨ha', by
    rintro (⟨_,e⟩ | ⟨e,_⟩)
    · exact ha.2 e
    · exact huv.ne e⟩
  have h₂ : K.Adj a y := ⟨hay, by
    rintro (⟨_,e⟩ | ⟨_,e⟩)
    · exact hy.2.1 e
    · exact hy.1.1 e⟩
  have h₃ : K.Adj z b := ⟨hbz.symm, by
    rintro (⟨e,_⟩ | ⟨e,_⟩)
    · exact hz.1.1 e
    · exact hz.2.1 e⟩
  have h₄ : K.Adj b v := ⟨hb'.symm, by
    rintro (⟨e,_⟩ | ⟨_,e⟩)
    · exact hb.2 e
    · exact huv.ne e.symm⟩
  have hmid : ReachIn K S y z :=
    reachIn_transfer (fun _ h => Or.inr h) (fun x hx w hw he =>
      ⟨he, by
        rintro (⟨e,_⟩ | ⟨e,_⟩)
        · exact hx.1.1 e
        · exact hx.2.1 e⟩) ⟨hy,hz,hw⟩
  have hroute := reachIn_trans (reachIn_adj insU insA h₁)
    (reachIn_trans (reachIn_adj insA (Or.inr hy) h₂)
      (reachIn_trans hmid (reachIn_trans (reachIn_adj (Or.inr hz) insB h₃)
        (reachIn_adj insB insV h₄))))
  obtain ⟨p,hps⟩ := route_of_reachIn hroute
  have hp₂ : 1 < p.len := by
    have hpos := p.ne_at_zero huv.ne
    by_contra! hn
    have he : K.Adj u v := p.adj_ends_of_len_one (by omega)
    exact he.2 (Or.inl ⟨rfl,rfl⟩)
  have nearA : p.f (p.nearFirst hp₂) = a := by
    let x := p.f (p.nearFirst hp₂)
    have hi := p.L_adj hp₂
    have hS : x ∈ S := hps _
    change (x ∈ ({u,v} : Set (Fin n)) ∨ x ∈ ({a,b} : Set (Fin n))) ∨ x ∈ X at hS
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hS
    change K.Adj u x at hi
    rcases hS with ((e | e) | (e | e)) | h
    · rw [e] at hi
      exact (hi.1.ne rfl).elim
    · rw [e] at hi
      exact (hi.2 (Or.inl ⟨rfl,rfl⟩)).elim
    · exact e
    · rw [e] at hi
      exact (hB.2 hi.1).elim
    · exact (h.1.2 hi.1).elim
  have nearB : p.f (p.nearLast hp₂) = b := by
    let x := p.f (p.nearLast hp₂)
    have hi := p.R_adj hp₂
    have hS : x ∈ S := hps _
    change (x ∈ ({u,v} : Set (Fin n)) ∨ x ∈ ({a,b} : Set (Fin n))) ∨ x ∈ X at hS
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hS
    change K.Adj x v at hi
    rcases hS with ((e | e) | (e | e)) | h
    · rw [e] at hi
      exact (hi.2 (Or.inl ⟨rfl,rfl⟩)).elim
    · rw [e] at hi
      exact (hi.1.ne rfl).elim
    · rw [e] at hi
      exact (hA.2 hi.1.symm).elim
    · exact e
    · exact (h.2.2 hi.1.symm).elim
  obtain ⟨C,hC⟩ := cycle_of_edge_route huv p.uncut (by change 2 ≤ p.len; omega)
  refine ⟨C,?_⟩
  unfold ThroughEdge
  rw [hC]
  exact ⟨⟨0,p.first⟩,⟨Fin.last _,p.last⟩,⟨_,nearA⟩,⟨_,nearB⟩⟩

private lemma chain_same_left_port {u v a b d : Fin n} {C D : InducedCycle G}
    (hg : (5 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (ha : a ∈ Port G u v)
    (hc : ThroughEdge C u v a b) (hd : ThroughEdge D u v a d) : CycleChain C D :=
  chain_of_triple hg ha.1.symm huv ha.2 ⟨hc.2.2.1,hd.2.2.1⟩ ⟨hc.1,hd.1⟩ ⟨hc.2.1,hd.2.1⟩

private lemma chain_same_right_port {u v a b c : Fin n} {C D : InducedCycle G}
    (hg : (5 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v) (hb : b ∈ Port G v u)
    (hc : ThroughEdge C u v a b) (hd : ThroughEdge D u v c b) : CycleChain C D :=
  chain_of_triple hg huv hb.1 hb.2.symm ⟨hc.1,hd.1⟩ ⟨hc.2.1,hd.2.1⟩ ⟨hc.2.2.2,hd.2.2.2⟩

-- A vertex outside the first star is assigned cycles through the edge, via its port or its component.
private def EdgeLabel (u v x : Fin n) (C : InducedCycle G) : Prop :=
  (x ∈ Port G v u ∧ u ∈ C.val ∧ v ∈ C.val ∧ x ∈ C.val) ∨
  ∃ a ∈ Port G u v, ∃ b ∈ Port G v u, ∃ y z,
    ReachIn G (Middle G u v) x y ∧ ReachIn G (Middle G u v) x z ∧
      G.Adj a y ∧ G.Adj b z ∧ ThroughEdge C u v a b

private lemma edgeLabel_exists {u v a₀ b₀ x₀ x : Fin n}
    (hg : (5 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v)
    (hs : ∀ v, (G.induce (Outside G v)).Preconnected) (ha₀ : a₀ ∈ Port G u v)
    (hb₀ : b₀ ∈ Port G v u) (hx₀ : x₀ ∈ Middle G u v) (hx : x ∈ Outside G u) :
    ∃ C : InducedCycle G, EdgeLabel u v x C := by
  rcases outside_cases huv hx with hx | hx
  · obtain ⟨a,ha,y,hy,hay⟩ := middle_attaches huv (hs v)
      hx (port_outside hg huv ha₀) ha₀
    obtain ⟨b,hb,z,hz,hbz⟩ := middle_attaches huv.symm (hs u)
      (⟨hx.2,hx.1⟩ : x ∈ Middle G v u) (port_outside hg huv.symm hb₀) hb₀
    have hz' : ReachIn G (Middle G u v) x z :=
      reachIn_mono (fun _ h => ⟨h.2,h.1⟩) hz
    obtain ⟨C,hC⟩ := cycle_through_ports hg huv ha hb
      (reachIn_trans (reachIn_symm hy) hz') hay hbz
    exact ⟨C,Or.inr ⟨a,ha,b,hb,y,z,hy,hz',hay,hbz,hC⟩⟩
  · obtain ⟨z,hz,he⟩ := port_adj_middle hg huv (hs u) hx hx₀
    obtain ⟨a,ha,y,hy,hay⟩ := middle_attaches huv (hs v)
      hz (port_outside hg huv ha₀) ha₀
    obtain ⟨C,hC⟩ := cycle_through_ports hg huv ha hx (reachIn_symm hy) hay he
    exact ⟨C,Or.inl ⟨hx,hC.1,hC.2.1,hC.2.2.2⟩⟩

-- The assigned cycles stay in the same class across each edge outside the first star.
private lemma edgeLabel_step {u v x y : Fin n} {C D : InducedCycle G}
    (hg : (5 : ℕ∞) ≤ G.egirth) (huv : G.Adj u v)
    (hxy : x = y ∨ G.Adj x y)
    (hc : EdgeLabel u v x C) (hd : EdgeLabel u v y D) : CycleChain C D := by
  have mix {x y : Fin n} {C D : InducedCycle G}
      (hx : x ∈ Port G v u) (hc : u ∈ C.val ∧ v ∈ C.val ∧ x ∈ C.val)
      (hxy : x = y ∨ G.Adj x y)
      (hd : ∃ a ∈ Port G u v, ∃ b ∈ Port G v u, ∃ z w,
        ReachIn G (Middle G u v) y z ∧ ReachIn G (Middle G u v) y w ∧
          G.Adj a z ∧ G.Adj b w ∧ ThroughEdge D u v a b) : CycleChain C D := by
    obtain ⟨a,ha,b,hb,z,w,hz,_,haz,_,hD⟩ := hd
    rcases hxy with rfl | he
    · exact (hz.1.2.2 hx.1).elim
    · obtain ⟨E,hE⟩ := cycle_through_ports hg huv ha hx (reachIn_symm hz) haz he
      exact (chain_of_triple hg huv hx.1 hx.2.symm
        ⟨hc.1,hE.1⟩ ⟨hc.2.1,hE.2.1⟩ ⟨hc.2.2,hE.2.2.2⟩).trans
        (chain_same_left_port hg huv ha hE hD)
  rcases hc with ⟨hx,hC⟩ | hC <;> rcases hd with ⟨hy,hD⟩ | hD
  · rcases hxy with rfl | he
    · exact chain_of_triple hg huv hx.1 hx.2.symm
        ⟨hC.1,hD.1⟩ ⟨hC.2.1,hD.2.1⟩ ⟨hC.2.2,hD.2.2⟩
    · exact (no_triangle hg hx.1 he hy.1.symm).elim
  · exact mix hx hC hxy hD
  · exact (mix hy hD (hxy.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)) hC).flip
  · obtain ⟨a,ha,b,hb,z,w,hz,_,haz,_,hC⟩ := hC
    obtain ⟨c,hc,d,hd,s,t,_,ht,_,hdt,hD⟩ := hD
    have hr : ReachIn G (Middle G u v) x y := by
      rcases hxy with rfl | he
      · exact reachIn_refl hz.1
      · exact reachIn_adj hz.1 ht.1 he
    obtain ⟨E,hE⟩ := cycle_through_ports hg huv ha hd
      (reachIn_trans (reachIn_symm hz) (reachIn_trans hr ht)) haz hdt
    exact (chain_same_left_port hg huv ha hC hE).trans
      (chain_same_right_port hg huv hd hE hD)

private lemma cycle_ports {C : InducedCycle G} {u v : Fin n}
    (huv : G.Adj u v) (hu : u ∈ C.val) (hv : v ∈ C.val) :
    ∃ a ∈ Port G u v, ∃ b ∈ Port G v u, ThroughEdge C u v a b := by
  obtain ⟨p,hp,hC⟩ := cycle_route_edge C hu hv huv
  refine ⟨p.f (p.nearFirst (by omega)),⟨p.L_adj (by omega),
      p.interior_ne_last (p.L_mem (by omega))⟩,
    p.f (p.nearLast (by omega)),⟨(p.R_adj (by omega)).symm,
      p.interior_ne_first (p.R_mem (by omega))⟩,hu,hv,?_,?_⟩
  · rw [hC]
    exact ⟨_,rfl⟩
  · rw [hC]
    exact ⟨_,rfl⟩

-- Walk outside the first star to link the cycles through the fixed edge.
private lemma chain_of_edge {u v : Fin n} {C D : InducedCycle G}
    (hg : (5 : ℕ∞) ≤ G.egirth) (hs : ∀ v, (G.induce (Outside G v)).Preconnected)
    (huv : G.Adj u v) (hu : u ∈ C.val ∩ D.val) (hv : v ∈ C.val ∩ D.val) :
    CycleChain C D := by
  classical
  obtain ⟨a,ha,b,hb,hC⟩ := cycle_ports huv hu.1 hv.1
  obtain ⟨c,hc,d,hd,hD⟩ := cycle_ports huv hu.2 hv.2
  by_cases he : b = d
  · subst d
    exact chain_same_right_port hg huv hb hC hD
  let b' : Outside G u := ⟨b,port_outside hg huv.symm hb⟩
  let d' : Outside G u := ⟨d,port_outside hg huv.symm hd⟩
  obtain ⟨w⟩ := hs u b' d'
  have hne : b' ≠ d' := fun e => he (congrArg Subtype.val e)
  obtain ⟨z,hz⟩ := walk_next w hne
  have hzm : z.val ∈ Middle G u v := by
    rcases outside_cases huv z.property with h | h
    · exact h
    · exact (no_triangle hg hb.1 hz h.1.symm).elim
  have allLabels (x : Outside G u) : ∃ E : InducedCycle G, EdgeLabel u v x.val E :=
    edgeLabel_exists hg huv hs ha hb hzm x.property
  choose F hF using allLabels
  have go {x y : Outside G u} (p : (G.induce (Outside G u)).Walk x y) :
      CycleChain (F x) (F y) := by
    induction p with
    | nil => exact .refl
    | @cons x j y h p ih =>
      exact (edgeLabel_step hg huv (Or.inr h) (hF x) (hF j)).trans ih
  have hCb : EdgeLabel u v b C := Or.inl ⟨hb,hC.1,hC.2.1,hC.2.2.2⟩
  have hDd : EdgeLabel u v d D := Or.inl ⟨hd,hD.1,hD.2.1,hD.2.2.2⟩
  exact (edgeLabel_step hg huv (Or.inl rfl) hCb (hF b')).trans
    ((go w).trans (edgeLabel_step hg huv (Or.inl rfl) (hF d') hDd))

private lemma cycle_nonempty (C : InducedCycle G) : C.val.Nonempty := by
  obtain ⟨k,⟨e⟩⟩ := cycle_base C
  exact ⟨(e 0).val,(e 0).property⟩

private lemma cycle_alt_neighbor (C : InducedCycle G) {v : Fin n}
    (hv : v ∈ C.val) (x : Fin n) : ∃ y ∈ C.val, G.Adj v y ∧ y ≠ x := by
  obtain ⟨k,⟨e⟩⟩ := cycle_base C
  let i := e.symm ⟨v,hv⟩
  obtain ⟨r,hr⟩ := cycle_rotate k i
  let f : cycleGraph (k+3) ≃g G.induce C.val := RelIso.trans r e
  have h0 : (f 0).val = v := by simp [f,hr,i]
  let a : Fin (k+3) := ⟨1,by omega⟩
  let b : Fin (k+3) := Fin.last (k+2)
  have haa : (cycleGraph (k+3)).Adj 0 a :=
    (cyc_adj_of_ge (by omega : 2 ≤ k+3) 0 a).2 (Or.inl rfl)
  have hbb : (cycleGraph (k+3)).Adj 0 b :=
    (cyc_adj_of_ge (by omega : 2 ≤ k+3) 0 b).2 (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  have ha : G.Adj v (f a).val := by
    have h := f.map_adj_iff.mpr haa
    change G.Adj (f 0).val (f a).val at h
    simpa only [h0] using h
  have hb : G.Adj v (f b).val := by
    have h := f.map_adj_iff.mpr hbb
    change G.Adj (f 0).val (f b).val at h
    simpa only [h0] using h
  by_cases he : (f a).val = x
  · refine ⟨_,(f b).property,hb,?_⟩
    intro he'
    have heq := congrArg Fin.val (f.injective (Subtype.ext (he.trans he'.symm)))
    change 1 = k+2 at heq
    omega
  · exact ⟨_,(f a).property,ha,he⟩

private lemma cycle_outside (C : InducedCycle G) (hg : (5 : ℕ∞) ≤ G.egirth)
    (v : Fin n) : ∃ x ∈ C.val, x ∈ Outside G v := by
  by_cases h : v ∈ C.val
  · obtain ⟨a,ha,hva,_⟩ := cycle_alt_neighbor C h v
    obtain ⟨x,hx,hax,hxv⟩ := cycle_alt_neighbor C ha v
    exact ⟨x,hx,hxv,fun hvx => no_triangle hg hva hax hvx.symm⟩
  · obtain ⟨a,ha⟩ := cycle_nonempty C
    obtain ⟨b,hb,hab,_⟩ := cycle_alt_neighbor C ha a
    by_cases h' : G.Adj v a
    · exact ⟨b,hb,fun e => h (e ▸ hb),fun hvb => no_triangle hg h' hab hvb.symm⟩
    · exact ⟨a,ha,fun e => h (e ▸ ha),h'⟩

private lemma reachIn_ambient {S : Set V} (hr : ReachIn H S a b) : H.Reachable a b := by
  obtain ⟨ha,hb,⟨w⟩⟩ := hr
  let f : H.induce S →g H := ⟨Subtype.val, fun {_ _} h => h⟩
  exact ⟨w.map f⟩

private lemma graph_preconnected (C : InducedCycle G) (hg : (5 : ℕ∞) ≤ G.egirth)
    (hs : ∀ v, (G.induce (Outside G v)).Preconnected) : G.Preconnected := by
  obtain ⟨r,hr⟩ := cycle_nonempty C
  obtain ⟨t,ht,hto⟩ := cycle_outside C hg r
  obtain ⟨k,⟨e⟩⟩ := cycle_base C
  have pc : (G.induce C.val).Preconnected :=
    e.preconnected_iff.1 (cycleGraph_connected (n := k+2)).preconnected
  have hrt : G.Reachable r t := reachIn_ambient ⟨hr,ht,pc ⟨r,hr⟩ ⟨t,ht⟩⟩
  have go (x : Fin n) : G.Reachable r x := by
    by_cases he : x = r
    · subst x
      exact .rfl
    by_cases hx : G.Adj r x
    · exact ⟨hx.toWalk⟩
    have hxo : x ∈ Outside G r := ⟨he,hx⟩
    exact hrt.trans (reachIn_ambient ⟨hto,hxo,hs r ⟨t,hto⟩ ⟨x,hxo⟩⟩)
  intro a b
  exact (go a).symm.trans (go b)

private lemma reach_preserves {P : V → Prop}
    (he : ∀ x y, H.Adj x y → P x → P y) (hr : H.Reachable a b) (ha : P a) : P b := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact ha
  | cons h _ ih => exact ih (he _ _ h ha)

private lemma alternate_neighbors (C : InducedCycle G) (hg : (5 : ℕ∞) ≤ G.egirth)
    (hs : ∀ v, (G.induce (Outside G v)).Preconnected) {a v : Fin n} (hav : G.Adj a v) :
    ∃ w, G.Adj a w ∧ w ≠ v := by
  by_contra! ha
  have haC : a ∉ C.val := by
    intro h
    obtain ⟨w,_,hw,hwv⟩ := cycle_alt_neighbor C h v
    exact hwv (ha w hw)
  have hv' : ∃ w, G.Adj v w ∧ w ≠ a := by
    by_contra! hv
    have hvC : v ∉ C.val := by
      intro h
      obtain ⟨w,_,hw,hwa⟩ := cycle_alt_neighbor C h a
      exact hwa (hv w hw)
    obtain ⟨z,hz⟩ := cycle_nonempty C
    have hinv : ∀ x y, G.Adj x y → x = a ∨ x = v → y = a ∨ y = v := by
      intro x y he hx
      rcases hx with rfl | rfl
      · exact Or.inr (ha y he)
      · exact Or.inl (hv y he)
    rcases reach_preserves hinv (graph_preconnected C hg hs a z) (Or.inl rfl) with e | e
    · exact haC (e ▸ hz)
    · exact hvC (e ▸ hz)
  obtain ⟨w,hvw,hwa⟩ := hv'
  have hao : a ∈ Outside G w :=
    ⟨hwa.symm, fun he => hvw.ne (ha w he.symm).symm⟩
  obtain ⟨z,hz,hzo⟩ := cycle_outside C hg w
  have hinv : ∀ x y : Outside G w, (G.induce (Outside G w)).Adj x y →
      x.val = a → y.val = a := by
    intro x y he hx
    have h : G.Adj a y.val := by simpa only [hx] using (show G.Adj x.val y.val from he)
    have hv := ha y.val h
    exact (y.property.2 (hv.symm ▸ hvw.symm)).elim
  have e := reach_preserves hinv (hs w ⟨a,hao⟩ ⟨z,hzo⟩) rfl
  exact haC (e ▸ hz)

private lemma exists_cycle_triple {a u b : Fin n} (hg : (5 : ℕ∞) ≤ G.egirth)
    (hs : (G.induce (Outside G u)).Preconnected)
    (hau : G.Adj a u) (hub : G.Adj u b) (hab : a ≠ b)
    (ha : ∃ x, G.Adj a x ∧ x ≠ u) (hb : ∃ y, G.Adj b y ∧ y ≠ u) :
    ∃ C : InducedCycle G, a ∈ C.val ∧ u ∈ C.val ∧ b ∈ C.val := by
  obtain ⟨x,hax,hxu⟩ := ha
  obtain ⟨y,hby,hyu⟩ := hb
  let S := ({a,b} : Set (Fin n)) ∪ Outside G u
  have hx : x ∈ Outside G u := ⟨hxu,fun h => no_triangle hg hau h hax.symm⟩
  have hy : y ∈ Outside G u := ⟨hyu,fun h => no_triangle hg hub hby h.symm⟩
  have hxy : ReachIn G S x y :=
    reachIn_mono (fun _ h => Or.inr h) ⟨hx,hy,hs ⟨x,hx⟩ ⟨y,hy⟩⟩
  have har : a ∈ S := Or.inl (by simp)
  have hbr : b ∈ S := Or.inl (by simp)
  obtain ⟨p,hp⟩ := route_of_reachIn (reachIn_trans (reachIn_adj har (Or.inr hx) hax)
    (reachIn_trans hxy (reachIn_adj (Or.inr hy) hbr hby.symm)))
  have hi (z : Fin n) (hz : z ∈ p.interior) : z ∈ Outside G u := by
    have hm : z ∈ S := by obtain ⟨i,_,_,e⟩ := hz; exact e ▸ hp i
    rcases hm with he | he
    · rcases (show z = a ∨ z = b from he) with he | he
      · exact (p.interior_ne_first hz he).elim
      · exact (p.interior_ne_last hz he).elim
    · exact he
  obtain ⟨C,hC⟩ := cycle_of_triple_route hg hau hub hab p hi
  exact ⟨C,hC ▸ Or.inr ⟨0,p.first⟩,hC ▸ Or.inl rfl,
    hC ▸ Or.inr ⟨Fin.last p.len,p.last⟩⟩

-- Produce a cycle through each two-edge path, then follow a walk between the given cycles.
private lemma all_cycles_link (hg : (5 : ℕ∞) ≤ G.egirth)
    (hs : ∀ v, (G.induce (Outside G v)).Preconnected) (C D : InducedCycle G) :
    CycleChain C D := by
  have alt {a v : Fin n} (h : G.Adj a v) := alternate_neighbors C hg hs h
  have triple {a u b : Fin n} (hau : G.Adj a u) (hub : G.Adj u b) (hab : a ≠ b) :=
    exists_cycle_triple hg (hs u) hau hub hab (alt hau) (alt hub.symm)
  have at_vertex {u : Fin n} (E F : InducedCycle G) (he : u ∈ E.val) (hf : u ∈ F.val) :
      CycleChain E F := by
    obtain ⟨a,ha,hua,_⟩ := cycle_alt_neighbor E he u
    obtain ⟨b,hb,hub,_⟩ := cycle_alt_neighbor F hf u
    by_cases hab : a = b
    · subst b
      exact chain_of_edge hg hs hua ⟨he,hf⟩ ⟨ha,hb⟩
    · obtain ⟨P,hpa,hpu,hpb⟩ := triple hua.symm hub hab
      exact (chain_of_edge hg hs hua ⟨he,hpu⟩ ⟨ha,hpa⟩).trans
        (chain_of_edge hg hs hub ⟨hpu,hf⟩ ⟨hpb,hb⟩)
  have along_walk {a b : Fin n} (w : G.Walk a b) :
      ∀ E F : InducedCycle G, a ∈ E.val → b ∈ F.val → CycleChain E F := by
    induction w with
    | nil => exact at_vertex
    | @cons a u b hau w ih =>
      intro E F hae hbf
      obtain ⟨v,huv,hva⟩ := alt hau.symm
      obtain ⟨P,hpa,hpu,_⟩ := triple hau huv hva.symm
      exact (at_vertex E P hae hpa).trans (ih P F hpu hbf)
  obtain ⟨a,ha⟩ := cycle_nonempty C
  obtain ⟨b,hb⟩ := cycle_nonempty D
  obtain ⟨w⟩ := graph_preconnected C hg hs a b
  exact along_walk w C D ha hb

end Mo301586

theorem OMA.solution : type_of% @OMA.S_mo_301586.main := by
  intro n G hg hs C D
  exact Mo301586.all_cycles_link hg hs C D

