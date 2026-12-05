import OMAStatements.S_oeis_a378312

namespace LadderCut
open OMA.S_oeis_a378312 SimpleGraph

abbrev Col (m : ℕ) := Fin (m + 3)
abbrev Vert (m : ℕ) := Col m × Bool

variable {m : ℕ}
def next (i : Col m) : Col m :=
  if h : i.val + 1 < m + 3 then ⟨i.val+1,h⟩ else 0

lemma next_ne (i : Col m) : next i ≠ i := by
  intro h
  have e := congrArg Fin.val h
  unfold next at e
  split at e <;> simp only [Fin.val_zero] at e <;> omega

lemma next_two_ne (i : Col m) : next (next i) ≠ i := by
  intro h
  have e := congrArg Fin.val h
  unfold next at e
  split at e <;> split at e <;> simp_all only [Fin.val_zero] <;> omega

-- The flag at the destination column records whether this rail step changes rows.
def step (g : Col m → Bool) (x : Vert m) : Vert m :=
  (next x.1, if g (next x.1) then !x.2 else x.2)

def rung (x y : Vert m) := x.1 = y.1 ∧ x.2 ≠ y.2

def ladder (g : Col m → Bool) : SimpleGraph (Vert m) where
  Adj x y := rung x y ∨ step g x = y ∨ step g y = x
  symm := ⟨by
    intro x y h
    rcases h with ⟨a,b⟩ | h | h
    · exact Or.inl ⟨a.symm,b.symm⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨fun x h => by
    rcases h with h | h | h
    · exact h.2 rfl
    all_goals exact next_ne x.1 (congrArg Prod.fst h)⟩

abbrev plain (m : ℕ) : Col m → Bool := fun _ => false
def twist (k : Col m) : Col m → Bool := fun i => decide (i = k)

def rungs (S : Set (Vert m)) : Set (Col m) := {i | (i,false) ∈ S ∧ (i,true) ∈ S}
def starts (g : Col m → Bool) (S : Set (Vert m)) : Set (Vert m) :=
  {x | x ∈ S ∧ step g x ∈ S}

-- Orient each rung from false to true and each rail edge towards the next column.
def edgeLabel (g : Col m → Bool) (S : Set (Vert m)) :
    (rungs S ⊕ starts g S) → (ladder g |>.induce S).edgeSet
  | .inl i => ⟨s((⟨(i.val,false),i.property.1⟩ : S), ⟨(i.val,true),i.property.2⟩),
      Or.inl ⟨rfl,Bool.false_ne_true⟩⟩
  | .inr x => ⟨s((⟨x.val,x.property.1⟩ : S), ⟨step g x.val,x.property.2⟩),
      Or.inr (Or.inl rfl)⟩

lemma edgeLabel_inj (g : Col m → Bool) (S : Set (Vert m)) :
    Function.Injective (edgeLabel g S) := by
  intro a b h
  have e := congrArg Subtype.val h
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp only [edgeLabel, Sym2.eq_iff, Subtype.mk.injEq, Prod.mk.injEq] at e
      congr 1
      apply Subtype.ext
      tauto
    | inr y =>
      simp only [edgeLabel, Sym2.eq_iff, Subtype.mk.injEq] at e
      rcases e with ⟨h₁,h₂⟩ | ⟨h₂,h₁⟩ <;>
        have a := congrArg Prod.fst h₁ <;> have b := congrArg Prod.fst h₂ <;>
        exact (next_ne y.val.1 (b.symm.trans a)).elim
  | inr x =>
    cases b with
    | inl j =>
      simp only [edgeLabel, Sym2.eq_iff, Subtype.mk.injEq] at e
      rcases e with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
        exact (next_ne x.val.1 ((congrArg Prod.fst h₂).trans (congrArg Prod.fst h₁).symm)).elim
    | inr y =>
      simp only [edgeLabel, Sym2.eq_iff, Subtype.mk.injEq] at e
      rcases e with ⟨h,_⟩ | ⟨h₁,h₂⟩
      · exact congrArg Sum.inr (Subtype.ext h)
      · exact (next_two_ne x.val.1 ((congrArg next (congrArg Prod.fst h₂)).trans
          (congrArg Prod.fst h₁).symm)).elim

lemma edgeLabel_surj (g : Col m → Bool) (S : Set (Vert m)) :
    Function.Surjective (edgeLabel g S) := by
  rintro ⟨e,he⟩
  induction e using Sym2.inductionOn with
  | _ x y =>
    change rung x.val y.val ∨ step g x.val = y.val ∨ step g y.val = x.val at he
    rcases he with hr | hf | hb
    · obtain ⟨⟨i,a⟩,hx⟩ := x
      obtain ⟨⟨j,b⟩,hy⟩ := y
      obtain ⟨heq, hab⟩ := hr
      change i = j at heq
      subst j
      cases a <;> cases b
      · exact (hab rfl).elim
      · exact ⟨.inl ⟨i,hx,hy⟩,rfl⟩
      · exact ⟨.inl ⟨i,hy,hx⟩,Subtype.ext (Sym2.eq_swap ..)⟩
      · exact (hab rfl).elim
    · refine ⟨.inr ⟨x.val,x.property,hf ▸ y.property⟩,Subtype.ext ?_⟩
      exact Sym2.eq_iff.mpr (Or.inl ⟨rfl,Subtype.ext hf⟩)
    · refine ⟨.inr ⟨y.val,y.property,hb ▸ x.property⟩,Subtype.ext ?_⟩
      exact Sym2.eq_iff.mpr (Or.inr ⟨rfl,Subtype.ext hb⟩)

lemma edge_count (g : Col m → Bool) (S : Set (Vert m)) :
    Nat.card ((ladder g).induce S).edgeSet = (rungs S).ncard + (starts g S).ncard := by
  rw [← Nat.card_congr (Equiv.ofBijective (edgeLabel g S) ⟨edgeLabel_inj g S,edgeLabel_surj g S⟩),
    Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq]

def side {V : Type*} (G : SimpleGraph V) (S : Set V) :=
  (G.induce S).Connected ∧ ¬(G.induce S).IsAcyclic
def good {V : Type*} (G : SimpleGraph V) (S : Set V) := side G S ∧ side G Sᶜ

lemma side_iff [Finite V] (G : SimpleGraph V) (S : Set V) :
    side G S ↔ (G.induce S).Connected ∧ S.ncard ≤ Nat.card (G.induce S).edgeSet := by
  have hc := @isTree_iff_connected_and_card S (G.induce S) _
  rw [isTree_iff, Nat.card_coe_set_eq] at hc
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,?_⟩
    have hh := h.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_coe_set_eq] at hh
    have hn : Nat.card (G.induce S).edgeSet + 1 ≠ S.ncard := fun he => h' (hc.mpr ⟨h,he⟩).2
    omega
  · rintro ⟨h,hle⟩
    exact ⟨h, fun ha => by have he : Nat.card (G.induce S).edgeSet + 1 = S.ncard := (hc.mp ⟨h,ha⟩).2; omega⟩

def monos (S : Set (Vert m)) : Set (Col m) := {i | (i,false) ∈ S ↔ (i,true) ∈ S}

lemma mono_mem {S : Set (Vert m)} {k : Col m} (h : k ∈ monos S) (a b : Bool) :
    (k,a) ∈ S ↔ (k,b) ∈ S := by
  cases a <;> cases b
  exacts [Iff.rfl,h,Iff.symm h,Iff.rfl]

lemma step_mem {S : Set (Vert m)} {k : Col m} (h : k ∈ monos S) (x : Vert m) :
    step (twist k) x ∈ S ↔ step (plain m) x ∈ S := by
  by_cases e : next x.1 = k
  · simpa [step,twist,e] using mono_mem h (!x.2) x.2
  · simp [step,twist,e,plain]

lemma simulate {V : Type*} {G H : SimpleGraph V}
    (sim : ∀ x y, G.Adj x y → H.Reachable x y) (hc : G.Connected) : H.Connected := by
  let := hc.nonempty
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := hc x y
  induction p with
  | nil => rfl
  | cons h _ ih => exact (sim _ _ h).trans ih

lemma same_col_reach {S : Set (Vert m)} (g : Col m → Bool) (x y : S)
    (h : x.val.1 = y.val.1) : ((ladder g).induce S).Reachable x y := by
  by_cases e : x.val.2 = y.val.2
  · have hxy : x = y := Subtype.ext (Prod.ext h e)
    subst y
    rfl
  · apply Adj.reachable
    exact Or.inl ⟨h,e⟩

-- A changed rail edge can be traversed by taking the new edge and then crossing its destination rung.
lemma compare_connected (g h : Col m → Bool) (S : Set (Vert m))
    (hm : ∀ x, step g x ∈ S → step h x ∈ S) :
    ((ladder g).induce S).Connected → ((ladder h).induce S).Connected := by
  have rail (x y : S) (e : step g x.val = y.val) : ((ladder h).induce S).Reachable x y := by
    let z : S := ⟨step h x.val,hm _ (e ▸ y.property)⟩
    have a : ((ladder h).induce S).Adj x z := Or.inr (Or.inl rfl)
    have he := congrArg Prod.fst e
    exact a.reachable.trans (same_col_reach h z y he)
  apply simulate
  intro x y hxy
  rcases hxy with hxy | hxy | hxy
  · exact same_col_reach h x y hxy.1
  · exact rail x y hxy
  · exact (rail y x hxy).symm

lemma same_side {S : Set (Vert m)} {k : Col m} (h : k ∈ monos S) :
    side (ladder (twist k)) S ↔ side (ladder (plain m)) S := by
  have he : starts (twist k) S = starts (plain m) S := by
    ext x
    exact and_congr_right fun _ => step_mem h x
  rw [side_iff, side_iff, edge_count, edge_count, he]
  exact and_congr_left fun _ => ⟨compare_connected _ _ S (fun x => (step_mem h x).mp),
    compare_connected _ _ S (fun x => (step_mem h x).mpr)⟩

lemma same_good {S : Set (Vert m)} {k : Col m} (h : k ∈ monos S) :
    good (ladder (twist k)) S ↔ good (ladder (plain m)) S :=
  and_congr (same_side h) (same_side (S := Sᶜ) (k := k) (not_congr h))

lemma side_preimage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set W) : side G (e ⁻¹' S) ↔ side H S := by
  let f : (G.induce (e ⁻¹' S)) ≃g H.induce S :=
    { toEquiv := { toFun := fun x => ⟨e x.val,x.property⟩
                   invFun := fun x => ⟨e.symm x.val, by change e (e.symm _) ∈ S; simp [x.property]⟩
                   left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
                   right_inv := fun x => Subtype.ext (e.apply_symm_apply _) }
      map_rel_iff' := e.map_rel_iff }
  exact and_congr f.connected_iff (not_congr f.isAcyclic_iff)

lemma good_preimage {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set W) : good G (e ⁻¹' S) ↔ good H S :=
  and_congr (side_preimage e S) (side_preimage e Sᶜ)

-- Exchanging the two rows in columns below k moves the twist from column zero to k.
def flip (k : Col m) (x : Vert m) : Vert m :=
  (x.1, if x.1 < k then !x.2 else x.2)

lemma flip_flip (k : Col m) (x : Vert m) : flip k (flip k x) = x := by
  simp [flip]
  split <;> simp_all

lemma flip_rung (k : Col m) (x y : Vert m) : rung (flip k x) (flip k y) ↔ rung x y := by
  simp only [rung,flip]
  apply and_congr_right
  intro e
  rw [e]
  split <;> simp

lemma flip_step (k : Col m) (x : Vert m) :
    step (twist k) (flip k x) = flip k (step (twist 0) x) := by
  obtain ⟨i,b⟩ := x
  simp only [flip,step,twist,decide_eq_true_eq]
  congr 1
  unfold next
  split <;> simp only [Fin.lt_def, Fin.ext_iff,Fin.val_zero]
  all_goals split_ifs <;> first | rfl | (simp <;> omega)

def flipIso (k : Col m) : ladder (twist (0 : Col m)) ≃g ladder (twist k) where
  toEquiv := { toFun := flip k, invFun := flip k, left_inv := flip_flip k, right_inv := flip_flip k }
  map_rel_iff' := by
    intro x y
    change (rung (flip k x) (flip k y) ∨ step _ (flip k x) = flip k y ∨ step _ (flip k y) = flip k x) ↔ _
    have inj : Function.Injective (flip k) := Function.LeftInverse.injective (flip_flip k)
    rw [flip_rung, flip_step, flip_step, inj.eq_iff, inj.eq_iff]
    rfl

lemma monos_flip (S : Set (Vert m)) (k : Col m) : monos (flip k ⁻¹' S) = monos S := by
  ext i
  change (flip k (i,false) ∈ S ↔ flip k (i,true) ∈ S) ↔ _
  by_cases h : i < k
  · simpa [flip,monos,h] using (iff_comm (a := (i,true) ∈ S) (b := (i,false) ∈ S))
  · simp [flip,monos,h]

-- The choice depends only on the set of monochromatic columns, which the exchange preserves.
noncomputable def pivot (S : Set (Vert m)) : Col m := by
  classical
  exact if h : (monos S).Nonempty then h.choose else 0

noncomputable def switchSet (S : Set (Vert m)) := flip (pivot S) ⁻¹' S

lemma switch_pivot (S : Set (Vert m)) : pivot (switchSet S) = pivot S := by
  unfold pivot
  rw [show monos (switchSet S) = monos S from monos_flip ..]

lemma switch_twice (S : Set (Vert m)) : switchSet (switchSet S) = S := by
  change flip (pivot (switchSet S)) ⁻¹' (flip (pivot S) ⁻¹' S) = S
  rw [switch_pivot]
  ext x
  exact iff_of_eq (congrArg (· ∈ S) (flip_flip _ _))

lemma switch_good (S : Set (Vert m)) (h : (monos S).Nonempty) :
    good (ladder (twist (0 : Col m))) (switchSet S) ↔ good (ladder (plain m)) S := by
  have hp : pivot S ∈ monos S := by simp [pivot,h,h.choose_spec]
  exact (good_preimage (flipIso (pivot S)) S).trans (same_good hp)

lemma col_ind (P : Col m → Prop) (base : P 0)
    (succ : ∀ i, next i ≠ 0 → P i → P (next i)) (i : Col m) : P i := by
  obtain ⟨j,hj⟩ := i
  induction j with
  | zero => exact base
  | succ j ih =>
    let i : Col m := ⟨j, by omega⟩
    have e : next i = ⟨j+1,hj⟩ := dif_pos hj
    rw [← e]
    exact succ i (by rw [e]; intro he; have := congrArg Fin.val he; simp at this) (ih i.isLt)

lemma no_rungs {S : Set (Vert m)} (h : ¬(monos S).Nonempty) : rungs S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro i hi
  exact h ⟨i,iff_of_true hi.1 hi.2⟩

lemma no_monos_compl {S : Set (Vert m)} (h : ¬(monos S).Nonempty) : ¬(monos Sᶜ).Nonempty := by
  rintro ⟨i,hi⟩
  exact h ⟨i,not_iff_not.mp hi⟩

-- With no internal rungs, a connected side containing a cycle needs a rail edge from every vertex.
lemma closed_side {S : Set (Vert m)} {g : Col m → Bool} (h : ¬(monos S).Nonempty)
    (hs : side (ladder g) S) {x : Vert m} (hx : x ∈ S) : step g x ∈ S := by
  have hh := (side_iff _ _ |>.mp hs).2
  rw [edge_count,no_rungs h,Set.ncard_empty,zero_add] at hh
  have he := Set.eq_of_subset_of_ncard_le (s := starts g S) (t := S) (fun _ hy => hy.1) hh
  have hhx : x ∈ starts g S := by rw [he]; exact hx
  exact hhx.2

lemma member_step {S : Set (Vert m)} {g : Col m → Bool} (h : ¬(monos S).Nonempty)
    (hs : good (ladder g) S) (x : Vert m) : step g x ∈ S ↔ x ∈ S :=
  ⟨fun hx => by
    by_contra he
    exact closed_side (no_monos_compl h) hs.2 (x := x) he hx,
    closed_side h hs.1⟩

lemma constant_rows {S : Set (Vert m)} {g : Col m → Bool}
    (hg : ∀ i, i ≠ 0 → g i = false)
    (h : ¬(monos S).Nonempty) (hs : good (ladder g) S) (i : Col m) (b : Bool) :
    (i,b) ∈ S ↔ (0,b) ∈ S := by
  apply col_ind (fun i => (i,b) ∈ S ↔ (0,b) ∈ S) Iff.rfl _ i
  intro j hj ih
  exact (by simpa [step,hg _ hj] using member_step h hs (j,b) : (next j,b) ∈ S ↔ (j,b) ∈ S).trans ih

lemma twisted_has_mono {S : Set (Vert m)} (hs : good (ladder (twist (0 : Col m))) S) :
    (monos S).Nonempty := by
  by_contra h
  let j : Col m := ⟨m+2, by omega⟩
  have e : next j = 0 := dif_neg (by dsimp [j]; omega)
  have hc := constant_rows (g := twist (0 : Col m)) (by intro i hi; simp [twist,hi]) h hs j false
  have hh := member_step h hs (j,false)
  have ht : (0,true) ∈ S ↔ (j,false) ∈ S := by simpa [step,twist,e] using hh
  exact h ⟨0,(ht.trans hc).symm⟩

def row (m : ℕ) (b : Bool) : Set (Vert m) := {x | x.2 = b}

lemma row_compl (b : Bool) : (row m b)ᶜ = row m (!b) := by
  ext ⟨i,c⟩
  cases b <;> cases c <;> simp [row]

lemma row_side (b : Bool) : side (ladder (plain m)) (row m b) := by
  let atCol (i : Col m) : row m b := ⟨(i,b),rfl⟩
  have ha (i : Col m) : ((ladder (plain m)).induce (row m b)).Adj (atCol i) (atCol (next i)) :=
    Or.inr (Or.inl rfl)
  have hr (i : Col m) : ((ladder (plain m)).induce (row m b)).Reachable (atCol 0) (atCol i) :=
    col_ind (fun j => ((ladder (plain m)).induce (row m b)).Reachable (atCol 0) (atCol j))
      (Reachable.refl _) (fun j _ ih => ih.trans (ha j).reachable) i
  apply (side_iff _ _).mpr
  constructor
  · apply (connected_iff_exists_forall_reachable _).mpr
    refine ⟨atCol 0,?_⟩
    rintro ⟨⟨i,c⟩,hc⟩
    change c = b at hc
    subst c
    exact hr i
  · have he : starts (plain m) (row m b) = row m b := by ext x; exact and_self_iff
    rw [edge_count,he]
    omega

lemma row_good (b : Bool) : good (ladder (plain m)) (row m b) := by
  exact ⟨row_side b,row_compl b ▸ row_side (!b)⟩

lemma row_no_mono (b : Bool) : ¬(monos (row m b)).Nonempty := by
  rintro ⟨i,hi⟩
  change (false = b ↔ true = b) at hi
  cases b <;> simp at hi

lemma plain_only_rows {S : Set (Vert m)} (h : ¬(monos S).Nonempty) (hs : good (ladder (plain m)) S) :
    S = row m false ∨ S = row m true := by
  have hc := constant_rows (g := plain m) (fun _ _ => rfl) h hs
  have hn : ¬((0,false) ∈ S ↔ (0,true) ∈ S) := fun e => h ⟨0,e⟩
  by_cases hf : (0,false) ∈ S
  · have ht : (0,true) ∉ S := fun ht => hn (iff_of_true hf ht)
    left
    ext ⟨i,b⟩
    rw [hc]
    cases b <;> simp [row,hf,ht]
  · have ht : (0,true) ∈ S := by by_contra he; exact hn (iff_of_false hf he)
    right
    ext ⟨i,b⟩
    rw [hc]
    cases b <;> simp [row,hf,ht]

def mate (x : Vert m) : Vert m := (x.1,!x.2)

lemma rung_mate (x y : Vert m) : rung x y ↔ mate x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  cases a <;> cases b <;> simp [rung,mate]

-- The two rows give the first and second blocks of consecutive residues modulo twice the length.
def mobCoord (m : ℕ) : Vert m ≃ ZMod (2*(m+3)) :=
  ((Equiv.refl (Col m)).prodCongr finTwoEquiv.symm).trans
    ((Equiv.prodComm (Col m) (Fin 2)).trans finProdFinEquiv)

lemma mob_val (x : Vert m) :
    (mobCoord m x).val = x.1.val + (if x.2 then m+3 else 0) := by
  obtain ⟨i,b⟩ := x
  cases b
  · change i.val + (m+3)*0 = i.val + 0
    simp
  · change i.val + (m+3)*1 = i.val + (m+3)
    simp

lemma zadd_val {N : ℕ} [NeZero N] (a b : ZMod N) :
    (a+b).val = if a.val + b.val < N then a.val + b.val else a.val + b.val - N := by
  split
  · exact ZMod.val_add_of_lt ‹_›
  · exact ZMod.val_add_of_le (by omega)

lemma mob_mate (x : Vert m) :
    mobCoord m (mate x) = mobCoord m x + ((m+3 : ℕ) : ZMod (2*(m+3))) := by
  apply ZMod.val_injective
  rw [mob_val,zadd_val,mob_val,ZMod.val_natCast_of_lt (by omega)]
  obtain ⟨i,b⟩ := x
  cases b <;> simp only [mate,Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true]
    <;> split <;> omega

lemma mob_step (x : Vert m) :
    mobCoord m (step (twist 0) x) = mobCoord m x + 1 := by
  apply ZMod.val_injective
  rw [mob_val,zadd_val,mob_val,ZMod.val_one'' (by omega)]
  obtain ⟨i,b⟩ := x
  simp only [step,twist,decide_eq_true_eq]
  unfold next
  split
  · rename_i h
    have e : (⟨i.val+1,h⟩ : Col m) ≠ 0 := by intro he; have := congrArg Fin.val he; simp at this
    simp only [e,if_false]
    cases b <;> simp <;> (try split) <;> omega
  · simp only [ite_true,Fin.val_zero]
    cases b <;> simp <;> (try split) <;> omega

def mobIso (m : ℕ) : ladder (twist (0 : Col m)) ≃g moebius (m+3) where
  toEquiv := mobCoord m
  map_rel_iff' := by
    intro x y
    change (moebius _).Adj (mobCoord m x) (mobCoord m y) ↔
      rung x y ∨ step (twist 0) x = y ∨ step (twist 0) y = x
    simp only [moebius, fromRel_adj, ← mob_step, ← mob_mate, (mobCoord m).injective.eq_iff]
    have rs : rung x y ↔ rung y x := and_congr eq_comm ne_comm
    have nx : step (twist 0) x ≠ x := fun e => next_ne x.1 (congrArg Prod.fst e)
    have nr : ¬rung x x := fun h => h.2 rfl
    simp only [ne_eq, (mobCoord m).injective.eq_iff,
      eq_comm (a := y) (b := mate x), eq_comm (a := x) (b := mate y), ← rung_mate]
    grind

lemma next_add (i : Col m) : next i = i + 1 := by
  apply Fin.ext
  rw [Fin.val_add_eq_ite]
  have hone : (1 : Col m).val = 1 := rfl
  unfold next
  rw [hone]
  split <;> split <;> simp_all only [Fin.val_zero] <;> omega

def prismCoord (m : ℕ) : Vert m ≃ ZMod (m+3) × Fin 2 :=
  (Equiv.refl (Col m)).prodCongr finTwoEquiv.symm

def prismIso (m : ℕ) : ladder (plain m) ≃g prism (m+3) where
  toEquiv := prismCoord m
  map_rel_iff' := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    change (prism (m+3)).Adj ((i : ZMod (m+3)),finTwoEquiv.symm a) (j,finTwoEquiv.symm b) ↔
      rung (i,a) (j,b) ∨ step (plain m) (i,a) = (j,b) ∨ step (plain m) (j,b) = (i,a)
    simp only [prism,fromRel_adj,ne_eq,Prod.mk.injEq,finTwoEquiv.symm.injective.eq_iff,
      rung,step,plain,Bool.false_eq_true,if_false]
    rw [Prod.ext_iff]
    simp only [finTwoEquiv.symm.injective.eq_iff]
    change (¬(i = j ∧ a = b)) ∧ ((b = a ∧ j = i+1 ∨ j = i ∧ b ≠ a) ∨
      (a = b ∧ i = j+1 ∨ i = j ∧ a ≠ b)) ↔
      (i = j ∧ a ≠ b) ∨ (next i = j ∧ a = b) ∨ (next j = i ∧ b = a)
    rw [←next_add,←next_add]
    have := next_ne i
    grind

def cuts {V : Type*} (G : SimpleGraph V) : Set (Set V) := {S | good G S}

lemma cuts_count {V : Type*} (G : SimpleGraph V) : cyclicCutCount G = (cuts G).ncard / 2 := by
  unfold cyclicCutCount
  congr 2
  ext S
  change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _) ∧ _ ∧ _
  tauto

lemma iso_count {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (cuts H).ncard = (cuts G).ncard := by
  have inv (S : Set V) : e ⁻¹' (e.symm ⁻¹' S) = S := by ext x; simp
  have inv' (S : Set W) : e.symm ⁻¹' (e ⁻¹' S) = S := by ext x; simp
  apply Set.ncard_congr (fun S _ => e ⁻¹' S)
  · exact fun S h => (good_preimage e S).mpr h
  · intro S T _ _ he
    rw [← inv' S,← inv' T,he]
  · intro S h
    exact ⟨e.symm ⁻¹' S,(good_preimage e.symm S).mpr h,inv S⟩

def matched (m : ℕ) : Set (Set (Vert m)) :=
  {S | good (ladder (plain m)) S ∧ (monos S).Nonempty}

lemma matched_count (m : ℕ) :
    (matched m).ncard = (cuts (ladder (twist (0 : Col m)))).ncard := by
  apply Set.ncard_congr (fun S _ => switchSet S)
  · intro S h
    exact (switch_good S h.2).mpr h.1
  · intro S T _ _ he
    rw [← switch_twice S,← switch_twice T,he]
  · intro S h
    have hm : (monos (switchSet S)).Nonempty := by
      rw [show monos (switchSet S) = monos S from monos_flip ..]
      exact twisted_has_mono h
    refine ⟨switchSet S,⟨(switch_good _ hm).mp ?_,hm⟩, switch_twice S⟩
    rwa [switch_twice]

lemma plain_count (m : ℕ) :
    (cuts (ladder (plain m))).ncard = (matched m).ncard + 2 := by
  have he : cuts (ladder (plain m)) = matched m ∪ {row m false,row m true} := by
    ext S
    change good _ S ↔ (_ ∧ _) ∨ S = row m false ∨ S = row m true
    constructor
    · intro h
      by_cases hm : (monos S).Nonempty
      · exact Or.inl ⟨h,hm⟩
      · exact Or.inr (plain_only_rows hm h)
    · rintro (⟨h,_⟩ | rfl | rfl)
      exacts [h,row_good _,row_good _]
  have hd : Disjoint (matched m) {row m false,row m true} := by
    apply Set.disjoint_left.mpr
    intro S h e
    rcases e with he | he
    · exact row_no_mono false (he ▸ h.2)
    · have eq : S = row m true := he
      exact row_no_mono true (eq ▸ h.2)
  have hn : row m false ≠ row m true := by
    intro e
    have hh : ((0 : Col m),false) ∈ row m true := e ▸ (show ((0 : Col m),false) ∈ row m false from rfl)
    exact Bool.false_ne_true hh
  rw [he,Set.ncard_union_eq hd,Set.ncard_pair hn]

lemma result (m : ℕ) : cyclicCutCount (moebius (m+3)) = cyclicCutCount (prism (m+3)) - 1 := by
  rw [cuts_count,cuts_count,iso_count (mobIso m),iso_count (prismIso m),plain_count,matched_count]
  omega

end LadderCut

theorem OMA.solution : type_of% @OMA.S_oeis_a378312.main := by
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  exact LadderCut.result m
