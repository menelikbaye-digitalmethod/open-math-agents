import OMAStatements.S_oeis_a273821

/-!
Read each permutation from right to left and insert successive new minima.
For 123 avoidance, the allowed slots are the increasing initial segment.
Only its first two slots preserve 132 avoidance among all entries inserted
so far. Track that initial run of choices by a second power-series variable.
-/

open scoped List
namespace OMA.TopPatterns
open OMA.S_oeis_a273821
private abbrev IsPerm (n : ℕ) (l : List ℕ) := l.Perm (List.range n)

private lemma perm_size {n : ℕ} {l : List ℕ} (h : IsPerm n l) : l.length=n := by
  simpa using h.length_eq

private lemma perm_mem {n : ℕ} {l : List ℕ} (h : IsPerm n l) {x : ℕ} :
    x ∈ l ↔ x < n := h.mem_iff.trans List.mem_range

private lemma perm_of_bounds {n : ℕ} {l : List ℕ} (nd : l.Nodup) (hl : l.length=n)
    (hh : ∀ x ∈ l, x < n) : IsPerm n l := by
  classical
  have hs : l.toFinset ⊆ Finset.range n := by
    simpa [Finset.subset_iff] using hh
  have eq : l.toFinset = Finset.range n := by
    apply Finset.eq_of_subset_of_card_le hs
    simp [List.toFinset_card_of_nodup nd,hl]
  apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
  intro x
  simpa using show x ∈ l.toFinset ↔ x ∈ Finset.range n by rw [eq]

private def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => (σ i).val

private lemma perm_word_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (permWord σ) := by
  apply perm_of_bounds
  · rw [permWord,List.ofFn_eq_map]
    exact (List.nodup_finRange _).map (fun a b h => σ.injective (Fin.val_injective h))
  · simp [permWord]
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact (σ i).isLt

private lemma perm_word_injective (n : ℕ) : Function.Injective (@permWord n) := by
  intro a b h
  have e := List.ofFn_injective h
  ext i
  exact congrFun e i

private lemma perm_word_exists {n : ℕ} {l : List ℕ} (hl : IsPerm n l) :
    ∃ σ : Equiv.Perm (Fin n), permWord σ=l := by
  classical
  have len := perm_size hl
  let idx (i : Fin n) : Fin l.length := Fin.cast len.symm i
  let f (i : Fin n) : Fin n :=
    ⟨l.get (idx i),(perm_mem hl).mp (List.get_mem _ _)⟩
  have inject : Function.Injective f := by
    intro i j eq
    have h := (hl.nodup_iff.mpr List.nodup_range).get_inj_iff.mp (congrArg Fin.val eq :
      l.get (idx i)=l.get (idx j))
    exact Fin.val_injective (congrArg (fun x : Fin l.length => x.val) h)
  let σ := Equiv.ofBijective f inject.bijective_of_finite
  refine ⟨σ,?_⟩
  apply List.ext_getElem
  · simp [permWord,len]
  · intro i hi hj
    simp only [permWord,List.getElem_ofFn]
    rfl

private lemma triple_indices {n : ℕ} (f : Fin n → ℕ) (a b c : ℕ) :
    [a,b,c] <+ List.ofFn f ↔ ∃ i j k : Fin n, i<j ∧ j<k ∧
      f i=a ∧ f j=b ∧ f k=c := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  constructor
  · rintro ⟨m,eq⟩
    let cast (i : Fin (List.ofFn f).length) : Fin n :=
      ⟨i.val, by simpa only [List.length_ofFn] using i.isLt⟩
    exact ⟨cast (m 0),cast (m 1),cast (m 2),m.strictMono (show (0 : Fin 3) < 1 by decide),
      m.strictMono (show (1 : Fin 3) < 2 by decide),by simpa [cast] using (eq 0).symm,
      by simpa [cast] using (eq 1).symm,by simpa [cast] using (eq 2).symm⟩
  · rintro ⟨i,j,k,hij,hjk,hi,hj,hk⟩
    let v : Fin 3 → Fin n := ![i,j,k]
    have hv : StrictMono v := Fin.strictMono_iff_lt_succ.mpr (by
      intro a
      fin_cases a
      · exact hij
      · exact hjk)
    let cast : Fin n → Fin (List.ofFn f).length := Fin.cast (by simp)
    have strict : StrictMono (cast ∘ v) :=
      (Fin.cast_strictMono _).comp hv
    refine ⟨OrderEmbedding.ofStrictMono (cast ∘ v) strict,?_⟩
    intro a
    fin_cases a
    · simpa [cast,v] using hi.symm
    · simpa [cast,v] using hj.symm
    · simpa [cast,v] using hk.symm

private def Dec3 (w : List ℕ) : Prop :=
  ∀ a b c, [a,b,c] <+ w → ¬ (c < b ∧ b < a)

private def Rev132 (w : List ℕ) : Prop :=
  ∀ a b c, [a,b,c] <+ w → ¬ (c < a ∧ a < b)

private def Ins (w : List ℕ) (r : ℕ) : List ℕ :=
  (w.take r).map Nat.succ ++ 0 :: (w.drop r).map Nat.succ

private def Label (w : List ℕ) (d : ℕ) : Prop :=
  d ≤ w.length ∧ ∀ r, r ≤ w.length → ((w.take r).Pairwise (·<·) ↔ r ≤ d)

private def next (d r : ℕ) : ℕ := if r=0 then d+1 else r

private lemma sub_pivot {α : Type*} {s p q : List α} {a : α} :
    s <+ p ++ a :: q ↔ s <+ p ++ q ∨
      ∃ u v, s = u++a::v ∧ u <+ p ∧ v <+ q := by
  constructor
  · intro h
    obtain ⟨u,v,rfl,hu,hv⟩ := List.sublist_append_iff.mp h
    rcases List.sublist_cons_iff.mp hv with hv | ⟨v',rfl,hv'⟩
    · exact Or.inl (hu.append hv)
    · exact Or.inr ⟨u,v',rfl,hu,hv'⟩
  · rintro (h | ⟨u,v,rfl,hu,hv⟩)
    · exact h.trans ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q)))
    · exact hu.append (List.Sublist.cons_cons _ hv)

private lemma sub_zero {p q : List ℕ} {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) :
    [a,b,c] <+ p ++ 0 :: q ↔ [a,b,c] <+ p ++ q ∨ (c=0 ∧ [a,b] <+ p) := by
  rw [sub_pivot]
  constructor
  · rintro (h | ⟨u,v,e,hu,hv⟩)
    · exact Or.inl h
    · right
      rcases u with _|⟨x,u⟩
      · simp at e
        omega
      rcases u with _|⟨y,u⟩
      · simp at e
        omega
      rcases u with _|⟨z,u⟩
      · simp at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        exact ⟨rfl,hu⟩
      · have h := congrArg List.length e
        simp at h
  · rintro (h | ⟨rfl,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨[a,b],[],rfl,h,List.nil_sublist _⟩

private lemma lift_triple {w : List ℕ} {a b c : ℕ}
    (h : [a,b,c] <+ w.map Nat.succ) :
    ∃ x y z, [x,y,z] <+ w ∧ a=x+1 ∧ b=y+1 ∧ c=z+1 := by
  obtain ⟨l,hl,eq⟩ := List.sublist_map_iff.mp h
  rcases l with _|⟨x,l⟩
  · simp at eq
  rcases l with _|⟨y,l⟩
  · simp at eq
  rcases l with _|⟨z,l⟩
  · simp at eq
  simp only [List.map_cons,List.cons.injEq,List.nil_eq,List.map_eq_nil_iff] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact ⟨x,y,z,hl,rfl,rfl,rfl⟩

private lemma dec_map (w : List ℕ) : Dec3 (w.map Nat.succ) ↔ Dec3 w := by
  constructor
  · intro h a b c hs hb
    exact h _ _ _ (hs.map Nat.succ) (by omega)
  · intro h a b c hs hb
    obtain ⟨x,y,z,hz,rfl,rfl,rfl⟩ := lift_triple hs
    exact h _ _ _ hz (by omega)

private lemma rev_map (w : List ℕ) : Rev132 (w.map Nat.succ) ↔ Rev132 w := by
  constructor
  · intro h a b c hs hb
    exact h _ _ _ (hs.map Nat.succ) (by omega)
  · intro h a b c hs hb
    obtain ⟨x,y,z,hz,rfl,rfl,rfl⟩ := lift_triple hs
    exact h _ _ _ hz (by omega)

private lemma ins_take_drop (w : List ℕ) (r : ℕ) :
    (w.take r).map Nat.succ ++ (w.drop r).map Nat.succ = w.map Nat.succ := by
  rw [←List.map_append,List.take_append_drop]

private lemma dec_ins {w : List ℕ} (dn : w.Nodup) (r : ℕ) :
    Dec3 (Ins w r) ↔ Dec3 w ∧ (w.take r).Pairwise (·<·) := by
  have nd := dn.sublist (List.take_sublist r w)
  constructor
  · intro h
    refine ⟨(dec_map _).mp (fun a b c hs hb => h a b c ?_ hb),?_⟩
    · rw [Ins,sub_pivot]
      exact Or.inl ((ins_take_drop w r).symm ▸ hs)
    · apply List.pairwise_iff_forall_sublist.mpr
      intro a b hs
      have ne : a ≠ b := List.pairwise_iff_forall_sublist.mp nd hs
      by_contra! ord
      have rel : (0 : ℕ) < b+1 ∧ b+1 < a+1 := by omega
      apply h (a+1) (b+1) 0 _ rel
      apply (sub_zero (by omega) (by omega)).mpr
      exact Or.inr ⟨rfl,hs.map Nat.succ⟩
  · rintro ⟨h,hp⟩ a b c hs hb
    rcases (sub_zero (by omega) (by omega)).mp hs with hs | ⟨_,hs⟩
    · rw [ins_take_drop] at hs
      exact (dec_map _).mpr h _ _ _ hs hb
    · obtain ⟨l,hl,e⟩ := List.sublist_map_iff.mp hs
      have hp' : ((w.take r).map Nat.succ).Pairwise (·<·) :=
        hp.map _ (fun _ _ h => Nat.succ_lt_succ h)
      have h' := List.pairwise_iff_forall_sublist.mp hp' hs
      omega

private lemma rev_ins {w : List ℕ} {r : ℕ} (hr : r ≤ w.length)
    (hi : (w.take r).Pairwise (·<·)) :
    Rev132 (Ins w r) ↔ Rev132 w ∧ r ≤ 1 := by
  constructor
  · intro h
    refine ⟨(rev_map _).mp (fun a b c hs hb => h a b c ?_ hb),?_⟩
    · rw [Ins,sub_pivot]
      exact Or.inl ((ins_take_drop w r).symm ▸ hs)
    · by_contra! bad
      have len : (w.take r).length=r := by simp [hr]
      generalize e : w.take r = p at len hi
      rcases p with _|⟨a,_|⟨b,p⟩⟩
      · simp at len; omega
      · simp at len; omega
      have pair : [a,b] <+ a::b::p := (List.prefix_append _ p).sublist
      have lt := List.pairwise_iff_forall_sublist.mp hi pair
      apply h (a+1) (b+1) 0
      · apply (sub_zero (by omega) (by omega)).mpr
        exact Or.inr ⟨rfl,e ▸ pair.map Nat.succ⟩
      · omega
  · rintro ⟨h,hs⟩ a b c sub hb
    rcases (sub_zero (by omega) (by omega)).mp sub with ht | ⟨_,ht⟩
    · rw [ins_take_drop] at ht
      exact (rev_map _).mpr h _ _ _ ht hb
    · have len := ht.length_le
      simp [hr] at len
      omega

private lemma ins_length (w : List ℕ) (r : ℕ) : (Ins w r).length = w.length+1 := by
  have h := congrArg List.length (List.take_append_drop r w)
  simp only [List.length_append] at h
  simp only [Ins,List.length_append,List.length_map,List.length_cons]
  omega

private lemma label_nil : Label [] 0 := by
  refine ⟨by simp,?_⟩
  intro r hr
  simp at hr
  simp [hr]

private lemma label_ins {w : List ℕ} {d r : ℕ} (h : Label w d) (hr : r≤d) :
    Label (Ins w r) (next d r) := by
  have hd := h.1
  have hw := hr.trans hd
  constructor
  · rw [ins_length]
    unfold next
    split <;> omega
  · intro i hi
    rw [ins_length] at hi
    by_cases e : r=0
    · subst r
      simp only [next,Ins,List.take_zero,List.map_nil,List.nil_append,List.drop_zero]
      cases i with
      | zero => simp
      | succ i =>
        rw [List.take_succ_cons,List.pairwise_cons,←List.map_take]
        simp only [List.mem_map,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,
          Nat.zero_lt_succ,List.pairwise_map,Nat.succ_lt_succ_iff]
        simpa using h.2 i (by omega)
    · rw [next,if_neg e]
      have tp : ((w.take r).map Nat.succ).length=r := by simp [hw]
      have inc : ((w.take r).map Nat.succ).Pairwise (·<·) :=
        ((h.2 r hw).mpr hr).map _ (fun _ _ hb => Nat.succ_lt_succ hb)
      constructor
      · intro hi'
        by_contra! hir
        have pre : (w.take r).map Nat.succ ++ [0] <+: (Ins w r).take i := by
          have hpre : (w.take r).map Nat.succ ++ [0] <+: Ins w r := by
            exact ⟨(w.drop r).map Nat.succ,by simp [Ins]⟩
          obtain ⟨s,hs⟩ := hpre
          have hlen : ((w.take r).map Nat.succ ++ [0]).length=r+1 := by simp only [List.length_append,List.length_singleton,tp]
          have eq : (Ins w r).take (r+1) = (w.take r).map Nat.succ ++ [0] := by
            rw [←hs,←hlen,List.take_left]
          rw [←eq]
          exact List.take_prefix_take_left (by omega)
        have bad : ((w.take r).map Nat.succ ++ [0]).Pairwise (·<·) :=
          hi'.sublist pre.sublist
        rw [List.pairwise_append] at bad
        have hne : (w.take r).map Nat.succ ≠ [] := by
          intro z
          rw [z] at tp
          simp at tp
          omega
        obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil ((w.take r).map Nat.succ) hne
        have := bad.2.2 a ha 0 (by simp)
        omega
      · intro hir
        rw [Ins,List.take_append_of_le_length (hir.trans_eq tp.symm)]
        exact inc.sublist (List.take_sublist _ _)

private lemma ins_zero_index {w : List ℕ} {r : ℕ} (h : r≤w.length) :
    (Ins w r).idxOf 0 = r := by
  rw [Ins,List.idxOf_append_of_notMem (by rw [List.mem_map]; simp),List.idxOf_cons_self]
  simp [h]

private lemma ins_filter (w : List ℕ) (r : ℕ) :
    (Ins w r).filter (fun a => decide (0<a)) = w.map Nat.succ := by
  have h (l : List ℕ) : (l.map Nat.succ).filter (fun a => decide (0<a)) = l.map Nat.succ := by
    apply List.filter_eq_self.mpr
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    simp
  simpa only [Ins,List.filter_append,List.filter_cons,Nat.lt_irrefl,decide_false,Bool.false_eq_true,if_false,h]
    using ins_take_drop w r

private lemma ins_inj {w v : List ℕ} {r s : ℕ} (hr : r≤w.length) (hs : s≤v.length)
    (eq : Ins w r = Ins v s) : w=v ∧ r=s := by
  constructor
  · apply (List.map_injective_iff.mpr Nat.succ_injective)
    rw [←ins_filter w r,←ins_filter v s,eq]
  · rw [←ins_zero_index hr,←ins_zero_index hs,eq]

private lemma ins_perm {n : ℕ} {w : List ℕ} (hp : IsPerm n w) (r : ℕ) :
    IsPerm (n+1) (Ins w r) := by
  have hperm : (Ins w r).Perm (0::w.map Nat.succ) := by
    simpa only [Ins,ins_take_drop] using
      (List.perm_middle : ((w.take r).map Nat.succ ++ 0 :: (w.drop r).map Nat.succ).Perm
        (0 :: ((w.take r).map Nat.succ ++ (w.drop r).map Nat.succ)))
  apply hperm.trans
  apply perm_of_bounds
  · have hn := hp.nodup_iff.mpr List.nodup_range
    exact List.nodup_cons.mpr ⟨by simp,hn.map Nat.succ_injective⟩
  · simp [perm_size hp]
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      have := (perm_mem hp).mp ha
      omega

private lemma split_min {n : ℕ} {w : List ℕ} (hp : IsPerm (n+1) w) :
    ∃ v r, IsPerm n v ∧ r≤v.length ∧ w=Ins v r := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ((perm_mem hp).mpr (by omega : 0 < n+1))
  have hn := hp.nodup_iff.mpr List.nodup_range
  have p0 : 0 ∉ p := fun h => List.disjoint_of_nodup_append hn h (by simp)
  have q0 : 0 ∉ q := (List.nodup_cons.mp hn.of_append_right).1
  let v := (p++q).map Nat.pred
  have back : v.map Nat.succ = p++q := by
    unfold v
    rw [List.map_map]
    conv_rhs => rw [←List.map_id (p++q)]
    apply List.map_congr_left
    intro a ha
    have e : a ≠ 0 := by
      intro e
      subst a
      exact (List.mem_append.mp ha).elim p0 q0
    exact Nat.succ_pred_eq_of_ne_zero e
  have vlen : v.length=n := by
    have e := perm_size hp
    simp [v] at *
    omega
  refine ⟨v,p.length,?_,by simp [v],?_⟩
  · refine perm_of_bounds ?_ vlen ?_
    · exact List.Nodup.of_map _ (back.symm ▸
        hn.sublist ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q))))
    · intro a ha
      have hm : a.succ ∈ p++q := back ▸ List.mem_map_of_mem ha
      have hm' : a.succ ∈ p++0::q :=
        ((List.Sublist.refl p).append (List.Sublist.cons _ (List.Sublist.refl q))).subset hm
      have := (perm_mem hp).mp hm'
      omega
  · simp only [Ins,List.map_take,List.map_drop,back,List.take_left,List.drop_left]

private def traces : ℕ → ℕ → Finset (List ℕ)
  | _, 0 => {[]}
  | d, m+1 => (Finset.range (d+1)).biUnion
      fun r => (traces (next d r) m).image (List.cons r)

private lemma trace_cons {d m r : ℕ} {t : List ℕ} :
    r::t ∈ traces d (m+1) ↔ r≤d ∧ t ∈ traces (next d r) m := by
  simp [traces]

private lemma trace_length {d m : ℕ} {t : List ℕ} (h : t∈traces d m) : t.length=m := by
  induction m generalizing d t with
  | zero => simp [traces] at h; simp [h]
  | succ m ih =>
    cases t with
    | nil => simp [traces] at h
    | cons r t =>
      simp only [List.length_cons,ih (trace_cons.mp h).2]

private def finalLabel (d : ℕ) (t : List ℕ) : ℕ := t.foldl next d

private def play (w : List ℕ) (t : List ℕ) : List ℕ := t.foldl Ins w

private lemma trace_snoc {d m r : ℕ} (t : List ℕ) :
    t++[r] ∈ traces d (m+1) ↔ t∈traces d m ∧ r≤finalLabel d t := by
  induction t generalizing m d with
  | nil =>
    cases m with
    | zero => simp [traces,finalLabel]
    | succ m =>
      simp only [List.nil_append,trace_cons]
      simp [traces]
  | cons a t ih =>
    cases m with
    | zero => simp [traces]
    | succ m =>
      simpa only [List.cons_append,trace_cons,List.foldl_cons,finalLabel,and_assoc] using
        and_congr_right (a := a≤d) (fun _ => ih (d := next d a) (m := m))

private lemma trace_play {n d m : ℕ} {w t : List ℕ} (hp : IsPerm n w) (ha : Dec3 w)
    (hd : Label w d) (ht : t∈traces d m) :
    IsPerm (n+m) (play w t) ∧ Dec3 (play w t) ∧ Label (play w t) (finalLabel d t) := by
  induction m generalizing n d w t with
  | zero => simp [traces] at ht; subst t; exact ⟨hp,ha,hd⟩
  | succ m ih =>
    cases t with
    | nil => simp [traces] at ht
    | cons r t =>
      obtain ⟨hr,ht⟩ := trace_cons.mp ht
      have hw := hr.trans hd.1
      have hInc := (hd.2 r hw).mpr hr
      have hDec := (dec_ins (hp.nodup_iff.mpr List.nodup_range) r).mpr ⟨ha,hInc⟩
      simpa only [play,finalLabel,List.foldl_cons,Nat.succ_add,Nat.add_succ] using
        ih (ins_perm hp r) hDec (label_ins hd hr) ht

private lemma empty_dec : Dec3 [] := by intro a b c h; simp at h

private lemma root_play {m : ℕ} {t : List ℕ} (ht : t∈traces 0 m) :
    IsPerm m (play [] t) ∧ Dec3 (play [] t) ∧ Label (play [] t) (finalLabel 0 t) :=
  by simpa only [Nat.zero_add] using trace_play (n := 0) List.Perm.nil empty_dec label_nil ht

private lemma root_surj {n : ℕ} {w : List ℕ} (hp : IsPerm n w) (ha : Dec3 w) :
    ∃ t ∈ traces 0 n, play [] t=w := by
  induction n generalizing w with
  | zero =>
    have e : w=[] := List.length_eq_zero_iff.mp (perm_size hp)
    exact ⟨[],by simp [traces],e.symm⟩
  | succ n ih =>
    obtain ⟨v,r,hv,hr,rfl⟩ := split_min hp
    obtain ⟨hDec,hInc⟩ := (dec_ins (hv.nodup_iff.mpr List.nodup_range) r).mp ha
    obtain ⟨t,ht,rfl⟩ := ih hv hDec
    have lb := (root_play ht).2.2
    have h := (lb.2 r hr).mp hInc
    exact ⟨t++[r],(trace_snoc t).mpr ⟨ht,h⟩,by simp [play,List.foldl_append]⟩

private lemma root_inj {n : ℕ} {t u : List ℕ} (ht : t∈traces 0 n) (hu : u∈traces 0 n)
    (eq : play [] t = play [] u) : t=u := by
  induction n generalizing t u with
  | zero => simp [traces] at ht hu; rw [ht,hu]
  | succ n ih =>
    induction t using List.reverseRecOn with
    | nil => have h := trace_length ht; simp at h
    | append_singleton t r _ =>
      induction u using List.reverseRecOn with
      | nil => have h := trace_length hu; simp at h
      | append_singleton u s _ =>
        have ⟨ht',hr⟩ := (trace_snoc t).mp ht
        have ⟨hu',hs⟩ := (trace_snoc u).mp hu
        have htLab := (root_play ht').2.2
        have huLab := (root_play hu').2.2
        simp only [play,List.foldl_append,List.foldl_cons,List.foldl_nil] at eq
        have ⟨ev,er⟩ := ins_inj (hr.trans htLab.1) (hs.trans huLab.1) eq
        rw [ih ht' hu' ev,er]

private def mark : List ℕ → ℕ
  | [] => 0
  | r::t => if r≤1 then 1 + mark t else 0

private lemma mark_le (t : List ℕ) : mark t ≤ t.length := by
  induction t with
  | nil => rfl
  | cons r t ih => simp only [mark,List.length_cons]; split <;> omega

private lemma mark_snoc (t : List ℕ) (r : ℕ) :
    mark (t++[r]) = if mark t=t.length ∧ r≤1 then t.length+1 else mark t := by
  induction t with
  | nil => simp [mark]
  | cons s t ih =>
    by_cases e : s≤1
    · simp only [List.cons_append,mark,if_pos e,List.length_cons,ih]
      split <;> split <;> omega
    · simp [mark,e]

private def top (n k : ℕ) (w : List ℕ) : Prop :=
  Rev132 (w.filter (fun a => decide (n-k≤a)))

private lemma top_ins_old {n k : ℕ} (hk : k≤n) (w : List ℕ) (r : ℕ) :
    top (n+1) k (Ins w r) ↔ top n k w := by
  have h0 : ¬ n+1-k≤0 := by omega
  have he : (fun a : ℕ => decide (n+1-k ≤ a.succ)) =
      (fun a : ℕ => decide (n-k ≤ a)) := by
    funext a
    congr 1
    exact propext (by omega)
  unfold top
  have eq : (Ins w r).filter (fun a => decide (n+1-k≤a)) =
      (w.filter (fun a => decide (n-k≤a))).map Nat.succ := by
    simp only [Ins,List.filter_append,List.filter_cons,decide_eq_false h0,Bool.false_eq_true,if_false]
    rw [List.filter_map,List.filter_map,Function.comp_def,he,←List.map_append,
      ←List.filter_append,List.take_append_drop]
  rw [eq,rev_map]

private lemma top_all (n : ℕ) (w : List ℕ) : top n n w ↔ Rev132 w := by
  simp [top]

private lemma trace_top {n : ℕ} {t : List ℕ} (ht : t∈traces 0 n) {k : ℕ} (hk : k≤n) :
    top n k (play [] t) ↔ k≤ mark t := by
  induction n generalizing t k with
  | zero => simp [traces] at ht; subst t; have : k=0 := by omega
            simp [this,top,Rev132,play,mark]
  | succ n ih =>
    induction t using List.reverseRecOn with
    | nil => have h := trace_length ht; simp at h
    | append_singleton t r _ =>
      have ⟨ht',hr⟩ := (trace_snoc t).mp ht
      have hl : t.length=n := trace_length ht'
      have hb := (root_play ht').2.2
      have hi := (hb.2 r (hr.trans hb.1)).mpr hr
      have hm := mark_le t
      have hplay : play [] (t++[r]) = Ins (play [] t) r := by simp [play,List.foldl_append]
      rw [hplay,mark_snoc,hl]
      by_cases hkn : k≤n
      · rw [top_ins_old hkn,ih ht' hkn]
        split <;> omega
      · have e : k=n+1 := by omega
        subst k
        rw [top_all,rev_ins (hr.trans hb.1) hi,←top_all n,ih ht' (by omega : n≤n)]
        split <;> omega

private def reversed {n : ℕ} (σ : Equiv.Perm (Fin n)) : List ℕ := (permWord σ).reverse

private lemma reversed_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsPerm n (reversed σ) :=
  (List.reverse_perm (permWord σ)).trans (perm_word_perm σ)

private lemma reversed_inj {n : ℕ} : Function.Injective (@reversed n) :=
  List.reverse_injective.comp (perm_word_injective n)

private lemma reversed_surj {n : ℕ} {w : List ℕ} (hw : IsPerm n w) :
    ∃ σ : Equiv.Perm (Fin n), reversed σ = w := by
  obtain ⟨σ,hσ⟩ := perm_word_exists ((List.reverse_perm w).trans hw)
  exact ⟨σ,by simp [reversed,hσ]⟩

private lemma reverse_triple {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b c : ℕ) :
    [a,b,c] <+ reversed σ ↔ ∃ i j k : Fin n, i<j ∧ j<k ∧
      (σ i).val=c ∧ (σ j).val=b ∧ (σ k).val=a := by
  rw [← triple_indices (fun i => (σ i).val) c b a]
  have eq : ([c,b,a] : List ℕ).reverse = [a,b,c] := rfl
  rw [←eq,reversed,List.reverse_sublist]
  rfl

private lemma dec_reversed {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Dec3 (reversed σ) ↔ avoids123 σ := by
  constructor
  · intro h i j k hi hj bad
    exact h _ _ _ ((reverse_triple σ _ _ _).mpr ⟨i,j,k,hi,hj,rfl,rfl,rfl⟩) bad
  · intro h a b c sub bad
    obtain ⟨i,j,k,hi,hj,ei,ej,ek⟩ := (reverse_triple σ _ _ _).mp sub
    apply h i j k hi hj
    change (σ i).val < (σ j).val ∧ (σ j).val < (σ k).val
    rwa [ei,ej,ek]

private lemma triple_filtered {a b c : ℕ} {f : ℕ → Bool} {w : List ℕ} :
    [a,b,c] <+ w.filter f ↔ [a,b,c] <+ w ∧ f a=true ∧ f b=true ∧ f c=true := by
  constructor
  · intro h
    have ha : a ∈ w.filter f := h.subset (by simp)
    have hb : b ∈ w.filter f := h.subset (by simp)
    have hc : c ∈ w.filter f := h.subset (by simp)
    exact ⟨h.trans List.filter_sublist,(List.mem_filter.mp ha).2,
      (List.mem_filter.mp hb).2,(List.mem_filter.mp hc).2⟩
  · rintro ⟨h,ha,hb,hc⟩
    simpa [ha,hb,hc] using h.filter f

private lemma top_reversed {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    top n k (reversed σ) ↔ topAvoids132 σ k := by
  constructor
  · intro h i j l hb
    obtain ⟨hi,hj,h1,h2,h3,h4,h5⟩ := hb
    apply h _ _ _ _ ⟨h4,h5⟩
    apply triple_filtered.mpr
    exact ⟨(reverse_triple σ _ _ _).mpr ⟨i,j,l,hi,hj,rfl,rfl,rfl⟩,
      decide_eq_true h3,decide_eq_true h2,decide_eq_true h1⟩
  · intro h a b c sub bad
    obtain ⟨sub,ha,hb,hc⟩ := triple_filtered.mp sub
    obtain ⟨i,j,l,hi,hj,ei,ej,el⟩ := (reverse_triple σ _ _ _).mp sub
    apply h i j l
    refine ⟨hi,hj,?_,?_,?_,?_,?_⟩
    · rw [ei]; exact of_decide_eq_true hc
    · rw [ej]; exact of_decide_eq_true hb
    · rw [el]; exact of_decide_eq_true ha
    · change (σ i).val < (σ l).val
      rw [ei,el]; exact bad.1
    · change (σ l).val < (σ j).val
      rw [el,ej]; exact bad.2

private lemma trace_kmax {n : ℕ} {t : List ℕ} {σ : Equiv.Perm (Fin n)} (ht : t∈traces 0 n)
    (hw : reversed σ = play [] t) : kmax σ = mark t := by
  have ht' (j : ℕ) (hj : j≤n) : topAvoids132 σ j ↔ j≤ mark t := by
    rw [←top_reversed,hw,trace_top ht hj]
  have hb : mark t≤n := (mark_le t).trans (trace_length ht).le
  unfold kmax
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    obtain ⟨hj,ha⟩ := Finset.mem_filter.mp hj
    exact (ht' _ (by simpa using hj)).mp ha
  · apply Finset.le_sup (f := id)
    exact Finset.mem_filter.mpr ⟨by simpa using hb,(ht' _ hb).mpr le_rfl⟩

open PowerSeries

private abbrev Poly := Polynomial ℚ
private abbrev PS := PowerSeries Poly
private noncomputable def y : PS := PowerSeries.C Polynomial.X
private noncomputable def z : PS := X * y

private lemma split_sum {R : Type*} [AddCommMonoid R] (d m : ℕ) (f : List ℕ → R) :
    ∑ t ∈ traces d (m+1), f t =
      ∑ r ∈ Finset.range (d+1), ∑ t ∈ traces (next d r) m, f (r::t) := by
  rw [traces,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)
  · intro r _ s _ hn
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hw
    exact hn (List.cons.inj h).1.symm

private noncomputable def E (d : ℕ) : PS :=
  PowerSeries.mk fun m => ∑ _ ∈ traces d m, (1 : Poly)

private noncomputable def D (d : ℕ) : PS :=
  PowerSeries.mk fun m => ∑ t ∈ traces d m, ((Polynomial.X : Poly)^mark t - 1)

private lemma all_step (d : ℕ) :
    E d = 1 + X * ∑ r ∈ Finset.range (d+1), E (next d r) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [E,traces,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [map_add,PowerSeries.coeff_one,if_neg n.succ_ne_zero,zero_add,
      PowerSeries.coeff_succ_X_mul,E,PowerSeries.coeff_mk,map_sum]
    simpa using split_sum d n (fun _ => (1 : Poly))

private lemma cat_eq : (1 : PS) + X * Cat^2 = Cat := by
  let cast : ℕ →+* Poly := Nat.castRingHom Poly
  have e : Cat = PowerSeries.map cast PowerSeries.catalanSeries := by
    apply PowerSeries.ext
    intro n
    simp [Cat,PowerSeries.coeff_map,cast]
  simpa only [e,map_add,map_one,map_mul,map_pow,PowerSeries.map_X,add_comm,mul_comm]
    using congrArg (PowerSeries.map cast) PowerSeries.catalanSeries_sq_mul_X_add_one

private lemma child_pow_sum (d : ℕ) :
    (∑ r ∈ Finset.range (d+1), (Cat : PS)^(next d r+1)) =
      ∑ r ∈ Finset.range (d+1), (Cat : PS)^(r+2) := by
  rw [Finset.sum_range_succ' (fun r => (Cat : PS)^(next d r+1)),Finset.sum_range_succ]
  simp [next,Nat.add_assoc]

private lemma cat_step (d : ℕ) :
    Cat^(d+1) = 1 + X * ∑ r ∈ Finset.range (d+1), (Cat : PS)^(next d r+1) := by
  rw [child_pow_sum]
  induction d with
  | zero => simpa using cat_eq.symm
  | succ d ih =>
    rw [Finset.sum_range_succ,mul_add,←add_assoc,←ih]
    calc
      Cat^(d+1+1) = Cat^(d+1)*Cat := pow_succ _ _
      _ = Cat^(d+1)*(1+X*Cat^2) := congrArg (Cat^(d+1)*·) cat_eq.symm
      _ = Cat^(d+1)+X*Cat^(d+1+2) := by rw [pow_add Cat (d+1) 2]; ring

private lemma cat_counts (d : ℕ) : E d = Cat^(d+1) := by
  apply PowerSeries.ext
  intro n
  induction n generalizing d with
  | zero =>
    rw [all_step d,cat_step d]
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n ih =>
    rw [all_step d,cat_step d]
    simp only [map_add,PowerSeries.coeff_succ_X_mul,map_sum]
    exact congrArg ((PowerSeries.coeff (n+1)) (1 : PS) + ·) (Finset.sum_congr rfl fun _ _ => ih _)

private noncomputable def W (r : ℕ) (t : List ℕ) : Poly :=
  (Polynomial.X : Poly)^mark (r::t) - 1

private lemma W_good {r : ℕ} (h : r≤1) (t : List ℕ) :
    W r t = Polynomial.X * ((Polynomial.X : Poly)^mark t - 1) + (Polynomial.X - 1) := by
  simp only [W, mark, if_pos h,pow_add,pow_one]
  ring

private lemma W_bad {r : ℕ} (h : ¬r≤1) (t : List ℕ) : W r t = 0 := by
  simp [W,mark,h]

private lemma d_step (d : ℕ) :
    D (d+1) = z*(D (d+2)+D 1)+(z-X)*(E (d+2)+E 1) := by
  apply PowerSeries.ext
  intro n
  have z_eq (f : PS) : z*f = X*(y*f) := by simp [z,mul_assoc]
  have diff_eq (f : PS) : (z-X)*f = X*((y-1)*f) := by
    simp [z, mul_sub, mul_assoc,sub_mul]
  have diff_eq' (f : PS) : (z-X)*f = X*(y*f)-X*f := by
    rw [diff_eq,sub_mul,one_mul,mul_sub]
  rw [z_eq,diff_eq']
  cases n with
  | zero => simp [D,traces,mark,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp only [map_add,map_sub,PowerSeries.coeff_succ_X_mul,y,PowerSeries.coeff_C_mul,
      D,E,PowerSeries.coeff_mk]
    rw [split_sum (d+1) n (fun t => ((Polynomial.X : Poly)^mark t - 1))]
    change (∑ r ∈ Finset.range (d+2), ∑ t ∈ traces (next (d+1) r) n, W r t) = _
    rw [Finset.sum_range_succ',Finset.sum_range_succ']
    simp only [next,eq_self,if_true,Nat.succ_ne_zero,if_false]
    have big : (∑ j ∈ Finset.range d, ∑ t ∈ traces (j+1+1) n,
        W (j+1+1) t) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact Finset.sum_eq_zero (fun t _ => W_bad (by omega) t)
    -- Only the two rightmost slots contribute to the difference.
    rw [big,zero_add]
    simp only [W_good (r := 1) (by decide),W_good (r := 0) (by decide),Finset.sum_add_distrib,
      Finset.sum_sub_distrib,←Finset.mul_sum,show 0+1=1 by decide]
    have sc (a : ℕ) :
        (∑ _ ∈ traces a n, (Polynomial.X : Poly)) =
          Polynomial.X * ∑ _ ∈ traces a n, (1 : Poly) := by
      rw [Finset.mul_sum]
      simp only [mul_one]
    rw [sc 1,sc (d+2)]
    ring

private lemma root_trace (n : ℕ) :
    traces 0 (n+1) = (traces 1 n).image (List.cons 0) := by
  ext t
  cases t with
  | nil => simp [traces]
  | cons r t =>
    simp only [trace_cons,Finset.mem_image,List.cons.injEq,Nat.le_zero]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨t,by simpa [next] using h,rfl,rfl⟩
    · rintro ⟨u,hu,rfl,rfl⟩
      exact ⟨rfl,by simpa [next] using hu⟩

private lemma root_mark_pos {n : ℕ} {t : List ℕ} (ht : t ∈ traces 0 (n+1)) : 0 < mark t := by
  rw [root_trace] at ht
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
  simp [mark]

private lemma card_fiber (n k : ℕ) :
    ((traces 0 n).filter fun t => mark t = k).card = T n k := by
  classical
  symm
  unfold T
  let go (σ : Equiv.Perm (Fin n)) (ha : avoids123 σ) :=
    Classical.choose (root_surj (reversed_perm σ) ((dec_reversed σ).mpr ha))
  have go_spec (σ : Equiv.Perm (Fin n)) (ha : avoids123 σ) :
      go σ ha ∈ traces 0 n ∧ play [] (go σ ha) = reversed σ :=
    Classical.choose_spec (root_surj (reversed_perm σ) ((dec_reversed σ).mpr ha))
  apply Finset.card_bij (fun σ h => go σ (Finset.mem_filter.mp h).2.1)
  · intro σ hm
    have spec := go_spec σ (Finset.mem_filter.mp hm).2.1
    apply Finset.mem_filter.mpr
    exact ⟨spec.1,(trace_kmax spec.1 spec.2.symm).symm.trans
      (Finset.mem_filter.mp hm).2.2⟩
  · intro σ hσ τ hτ e
    apply reversed_inj
    rw [←(go_spec σ (Finset.mem_filter.mp hσ).2.1).2,
      ←(go_spec τ (Finset.mem_filter.mp hτ).2.1).2,e]
  · intro t hm
    have ht := (Finset.mem_filter.mp hm).1
    obtain ⟨σ,spec⟩ := reversed_surj (root_play ht).1
    have ha : avoids123 σ := (dec_reversed σ).mp (spec.symm ▸ (root_play ht).2.1)
    have hσ := (trace_kmax ht spec).trans (Finset.mem_filter.mp hm).2
    have hm' : σ ∈ (Finset.univ.filter fun p => avoids123 p ∧ kmax p=k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hσ⟩
    refine ⟨σ,hm',?_⟩
    exact root_inj (go_spec σ ha).1 ht ((go_spec σ ha).2.trans spec)

private lemma F_coeff (n : ℕ) :
    (PowerSeries.coeff (n+1)) F = ∑ t ∈ traces 0 (n+1), (Polynomial.X : Poly)^mark t := by
  rw [F,PowerSeries.coeff_mk,if_neg (by omega : n+1≠0)]
  rw [←Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 (n+1)) (g := mark)
    (fun t ht => Finset.mem_Icc.mpr ⟨root_mark_pos ht,by simpa [trace_length ht] using mark_le t⟩)]
  apply Finset.sum_congr rfl
  intro k _
  rw [←card_fiber]
  trans ∑ t ∈ (traces 0 (n+1)).filter (fun t => mark t=k), (Polynomial.X : Poly)^k
  · simp
  · exact Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.mp ht).2])

private lemma F_series : F = z*(D 1+E 1) := by
  have e : z*(D 1+E 1) = X*(y*(D 1+E 1)) := by simp [z,mul_assoc]
  rw [e]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [F,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [F_coeff,root_trace,Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
    simp only [PowerSeries.coeff_succ_X_mul,y,PowerSeries.coeff_C_mul,map_add,D,E,PowerSeries.coeff_mk,
      mark,if_pos (by decide : 0≤1),pow_add,pow_one]
    rw [←Finset.sum_add_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => by ring)

private noncomputable def K : PS := (1-2*z)*(1-z*Cat)
private noncomputable def U (d : ℕ) : PS := (z-X)*(Cat^(d+3)*(1-2*z)+Cat^2)

private lemma U_step (d : ℕ) :
    U d = z*(U (d+1)+U 0)+K*(z-X)*(Cat^(d+3)+Cat^2) := by
  unfold U K
  rw [show d+1+3=d+3+1 by omega,pow_succ]
  norm_num
  ring

private lemma cleared_D (d : ℕ) : K * D (d+1) = U d := by
  let H (d : ℕ) := K*D (d+1)-U d
  have step (d : ℕ) : H d = z*(H (d+1)+H 0) := by
    change K*D (d+1)-U d = z*((K*D (d+2)-U (d+1))+(K*D 1-U 0))
    conv_lhs => rw [d_step d,U_step d,cat_counts (d+2),cat_counts 1]
    ring
  have zero (n d : ℕ) : (PowerSeries.coeff n) (H d)=0 := by
    induction n generalizing d with
    | zero =>
      rw [step d,show z*(H (d+1)+H 0)=X*(y*(H (d+1)+H 0)) by simp [z,mul_assoc]]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ n ih =>
      rw [step d,show z*(H (d+1)+H 0)=X*(y*(H (d+1)+H 0)) by simp [z,mul_assoc]]
      simp [PowerSeries.coeff_succ_X_mul,y,PowerSeries.coeff_C_mul,ih]
  exact sub_eq_zero.mp (PowerSeries.ext (fun n => by simpa only [map_zero] using zero n d))

private lemma first_cleared : K*(F-(Cat-1)) = (z-X)*(1-z)*Cat^2 := by
  rw [F_series,cat_counts 1,show Cat-1=X*Cat^2 by linear_combination -cat_eq]
  have e : K*(z*(D 1+Cat^2)-X*Cat^2) = z*(K*D 1)+K*(z-X)*Cat^2 := by ring
  rw [e,cleared_D 0,U,K]
  norm_num
  ring

private lemma result :
    (F-(Cat-1))*((1-2*z)*(1-y+X*y^2)) =
      (1-y)*(1-z)*(1-(1-z)*Cat) := by
  have cat_ne : (Cat : PS) ≠ 0 := by
    intro h
    have e := congrArg (PowerSeries.coeff 0) h
    simp [Cat] at e
  have a : (Cat-y)*(1-z*Cat) = Cat*(1-y+X*y^2) := by
    unfold z
    linear_combination -y * cat_eq
  have b : 1-(1-z)*Cat = X*Cat*(y-Cat) := by
    unfold z
    linear_combination cat_eq
  apply mul_left_cancel₀ cat_ne
  calc
    Cat * ((F-(Cat-1))*((1-2*z)*(1-y+X*y^2))) =
      (Cat-y)*(K*(F-(Cat-1))) := by
        unfold K
        linear_combination -(F-(Cat-1))*(1-2*z)*a
    _ = Cat*((1-y)*(1-z)*(1-(1-z)*Cat)) := by rw [first_cleared,b]; unfold z; ring

end OMA.TopPatterns

open OMA.TopPatterns in
theorem OMA.solution : type_of% @OMA.S_oeis_a273821.main := by
  simpa only [z,y,mul_assoc] using result
