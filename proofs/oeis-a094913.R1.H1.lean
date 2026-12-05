import OMAReductions.R_oeis_a094913_R1

/-!
A directed de Bruijn graph has a vertex for every word of length `k` and
an edge for every word of length `k + 1`. The latter's prefix and suffix
are its endpoints. An Euler trail in order `k - 1` yields a path through
all vertices in order `k`. A trail with unused edges can be extended by
one edge, rotating it first if it is closed and its endpoint is exhausted.
The resulting word contains all length-`k` factors and has distinct
length-`k + 1` windows. This attains the upper bound at every factor length.

The de Bruijn construction is from Flaxman, Harrow and Sorkin,
“Strings with Maximally Many Distinct Subsequences and Substrings,”
The Electronic Journal of Combinatorics 11 (2004), R8, Theorem 8.
-/

namespace OMA.OptimalBinaryFactors

open scoped Classical

section DirectedTrails

variable {V G : Type*} (src dst : G → V)

/-- A path is specified by its edges, which distinguish parallel edges and loops. -/
def Walk (s t : V) : List G → Prop
  | [] => s=t
  | e::es => src e=s ∧ Walk (dst e) t es

lemma walk_append {s t : V} {l r : List G} :
    Walk src dst s t (l ++ r) ↔ ∃ m, Walk src dst s m l ∧ Walk src dst m t r := by
  induction l generalizing s with
  | nil => simp [Walk]
  | cons e es ih =>
    simp only [List.cons_append, Walk,ih]
    constructor
    · rintro ⟨he,m,h₁,h₂⟩
      exact ⟨m,⟨he,h₁⟩,h₂⟩
    · rintro ⟨m,⟨he,h₁⟩,h₂⟩
      exact ⟨he,m,h₁,h₂⟩

def visits (s : V) (l : List G) (v : V) : Prop :=
  v = s ∨ ∃ e ∈ l, dst e=v

lemma walk_end_visited {s t : V} {l : List G} (h : Walk src dst s t l) :
    visits dst s l t := by
  induction l generalizing s with
  | nil => exact Or.inl (Eq.symm h)
  | cons e es ih =>
    have h' := ih h.2
    rcases h' with eq | ⟨f,hf,eq⟩
    · exact Or.inr ⟨e,by simp,eq.symm⟩
    · exact Or.inr ⟨f,by simp [hf],eq⟩

lemma walk_used_sources {s t : V} {l : List G} (hl : Walk src dst s t l)
    {e : G} (he : e ∈ l) : visits dst s l (src e) := by
  induction l generalizing s with
  | nil => simp at he
  | cons f fs ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl hl.1
    · rcases ih hl.2 he with h|⟨g,hg,eq⟩
      · exact Or.inr ⟨f,by simp,h.symm⟩
      · exact Or.inr ⟨g,by simp [hg],eq⟩

lemma walk_rotate {s v : V} {l : List G}
    (h : Walk src dst s s l) (hv : visits dst s l v) (nd : l.Nodup) :
    ∃ l', Walk src dst v v l' ∧ l'.Nodup ∧ l'.Perm l ∧
      ∀ w, visits dst s l w → visits dst v l' w := by
  rcases hv with rfl | ⟨e,he,rfl⟩
  · exact ⟨l,h,nd,.refl _,fun _ h => h⟩
  · obtain ⟨p,q,rfl⟩ := List.append_of_mem he
    have h' : Walk src dst s s ((p ++ [e]) ++ q) := by simpa [List.append_assoc] using h
    obtain ⟨m,hm,hr⟩ := (walk_append src dst).mp h'
    have eq : dst e=m := by
      obtain ⟨_,_,h⟩ := (walk_append src dst).mp hm
      exact h.2
    subst m
    let l' := q ++ (p ++ [e])
    have hw : Walk src dst (dst e) (dst e) l' := (walk_append src dst).mpr ⟨s,hr,hm⟩
    have pp : l'.Perm (p ++ e :: q) := by
      simpa [l',List.append_assoc] using List.perm_append_comm (l₁ := q) (l₂ := p ++ [e])
    refine ⟨l',hw,pp.nodup_iff.mpr nd,pp, ?_⟩
    rintro w (rfl|⟨f,hf,eq⟩)
    · exact walk_end_visited src dst hr |>.elim Or.inl (fun ⟨f,hf,eq⟩ =>
        Or.inr ⟨f,List.mem_append_left _ hf,eq⟩)
    · exact Or.inr ⟨f,pp.mem_iff.mpr hf,eq⟩

variable [Fintype G]

open Classical in
noncomputable def usedAt (endpt : G → V) (l : List G) (v : V) : ℕ :=
  (l.toFinset.filter (endpt · = v)).card

open Classical in
noncomputable def degree (endpt : G → V) (v : V) : ℕ :=
  ((Finset.univ : Finset G).filter (endpt · = v)).card

omit [Fintype G] in
lemma used_cons (endpt : G → V) {l : List G} {e : G} (hn : e ∉ l) (v : V) :
    usedAt endpt (e :: l) v = usedAt endpt l v + if endpt e=v then 1 else 0 := by
  classical
  simp only [usedAt,List.toFinset_cons,Finset.filter_insert]
  have he : e ∉ l.toFinset.filter (endpt · = v) := by simp [hn]
  by_cases hv : endpt e=v
  · simp [hv,Finset.card_insert_of_notMem he]
  · simp [hv]

omit [Fintype G] in
lemma flow {s t : V} {l : List G} (h : Walk src dst s t l) (nd : l.Nodup) (v : V) :
    usedAt src l v + (if t=v then 1 else 0) =
      usedAt dst l v + (if s=v then 1 else 0) := by
  classical
  induction l generalizing s with
  | nil =>
    have e : s=t := h
    rw [e]
    simp [usedAt]
  | cons e es ih =>
    have nds := List.nodup_cons.mp nd
    have he := ih h.2 nds.2
    rw [used_cons _ nds.1,used_cons _ nds.1,h.1]
    omega

lemma used_le_degree (endpt : G → V) (l : List G) (v : V) :
    usedAt endpt l v ≤ degree endpt v := by
  classical
  apply Finset.card_le_card
  exact Finset.filter_subset_filter _ (Finset.subset_univ _)

lemma exists_unused_out (l : List G) (v : V)
    (h : usedAt src l v < degree src v) : ∃ e, src e=v ∧ e ∉ l := by
  classical
  by_contra! nh
  have hle : degree src v ≤ usedAt src l v := by
    apply Finset.card_le_card
    intro e he
    have hv := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (nh _ hv),hv⟩
  omega

omit [Fintype G] in
lemma visited_closed {s t : V} {l r : List G} (h : Walk src dst s t r)
    (hs : visits dst s l s)
    (next : ∀ e, visits dst s l (src e) → visits dst s l (dst e)) :
    visits dst s l t := by
  have follow {p : V} (hr : Walk src dst p t r) (hp : visits dst s l p) :
      visits dst s l t := by
    clear h
    induction r generalizing p with
    | nil =>
      have e : p=t := hr
      exact e ▸ hp
    | cons e es ih => exact ih hr.2 (next e (hr.1.symm ▸ hp))
  exact follow h hs

lemma extend_trail
    (regular : ∀ v, degree src v = degree dst v)
    (connected : ∀ s t, ∃ l, Walk src dst s t l)
    {s t : V} {l : List G} (walk : Walk src dst s t l) (nd : l.Nodup)
    (short : l.length < Fintype.card G) :
    ∃ s' t' l', Walk src dst s' t' l' ∧ l'.Nodup ∧ l'.length=l.length+1 ∧
      ∀ v, visits dst s l v → visits dst s' l' v := by
  classical
  have append_edge {s t : V} {l : List G} (h : Walk src dst s t l) (nd : l.Nodup)
      {e : G} (hs : src e=t) (he : e ∉ l) :
      Walk src dst s (dst e) (l++[e]) ∧ (l++[e]).Nodup ∧
        ∀ v, visits dst s l v → visits dst s (l++[e]) v := by
    refine ⟨(walk_append src dst).mpr ⟨t,h,hs,rfl⟩,by
      simpa [List.nodup_append,nd] using (fun x hx eq => he (eq ▸ hx) : ∀ x ∈ l, ¬x=e), ?_⟩
    rintro v (rfl|⟨f,hf,eq⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨f,List.mem_append_left _ hf,eq⟩
  by_cases hov : ∃ e, src e=t ∧ e ∉ l
  · obtain ⟨e,hs,he⟩ := hov
    obtain ⟨hw,hn,hvisit⟩ := append_edge walk nd hs he
    exact ⟨s,dst e,l++[e],hw,hn,by simp,hvisit⟩
  · have same : s=t := by
      by_contra hn
      have eq := flow src dst walk nd t
      have hlt : usedAt src l t < degree src t := by
        have hbd := used_le_degree dst l t
        rw [regular]
        simp [hn] at eq
        omega
      exact hov (exists_unused_out src l t hlt)
    subst t
    have available : ∃ e, visits dst s l (src e) ∧ e ∉ l := by
      by_contra! no
      have allVisited (v : V) : visits dst s l v := by
        obtain ⟨r,hr⟩ := connected s v
        apply visited_closed src dst hr (Or.inl rfl)
        intro e he
        exact Or.inr ⟨e,no e he,rfl⟩
      have eq : l.toFinset = Finset.univ := by
        ext e
        simp [no e (allVisited (src e))]
      have := congrArg Finset.card eq
      rw [List.toFinset_card_of_nodup nd,Finset.card_univ] at this
      omega
    obtain ⟨e,hvisit,he⟩ := available
    obtain ⟨r,hr,hnd,perm,hrvisit⟩ := walk_rotate src dst walk hvisit nd
    obtain ⟨hw,hn,hvisit'⟩ := append_edge hr hnd rfl (fun h => he (perm.mem_iff.mp h))
    refine ⟨src e,dst e,r++[e],hw,hn,?_,fun _ h => hvisit' _ (hrvisit _ h)⟩
    simp [perm.length_eq]

lemma extend_to
    (regular : ∀ v, degree src v = degree dst v)
    (connected : ∀ s t, ∃ l, Walk src dst s t l)
    {s t : V} {l : List G} (walk : Walk src dst s t l) (nd : l.Nodup)
    (d : ℕ) (short : l.length+d ≤ Fintype.card G) :
    ∃ s' t' l', Walk src dst s' t' l' ∧ l'.Nodup ∧ l'.length=l.length+d ∧
      ∀ v, visits dst s l v → visits dst s' l' v := by
  induction d with
  | zero => exact ⟨s,t,l,walk,nd,by simp,fun _ h => h⟩
  | succ d ih =>
    obtain ⟨s',t',l',hw,hn,hlen,hh⟩ := ih (by omega)
    obtain ⟨s'',t'',l'',hw',hn',hlen',hh'⟩ := extend_trail src dst regular connected hw hn (by omega)
    exact ⟨s'',t'',l'',hw',hn',by omega,fun _ h => hh' _ (hh _ h)⟩

end DirectedTrails


/-- The vertices of the order-k graph are length-k words, and its edges are
length-(k+1) words with prefix and suffix as the incidence endpoints. -/
abbrev Word (k : ℕ) := {w : List Bool // w.length = k}

noncomputable def wordEquiv (k : ℕ) : (Fin k → Bool) ≃ Word k where
  toFun f := ⟨List.ofFn f, by simp⟩
  invFun w := fun i => w.1.get ⟨i, by rw [w.2]; exact i.isLt⟩
  left_inv f := by funext i; simp
  right_inv w := by
    apply Subtype.ext
    apply List.ext_get (by simp [w.2])
    intro n h₁ h₂
    simp

noncomputable instance (k : ℕ) : Fintype (Word k) :=
  Fintype.ofEquiv _ (wordEquiv k)

instance (k : ℕ) : Inhabited (Word k) := ⟨⟨List.replicate k false,by simp⟩⟩

lemma card_word (k : ℕ) : Fintype.card (Word k) = 2^k := by
  simpa using (Fintype.card_congr (wordEquiv k)).symm

def edgePrefix {k : ℕ} (w : Word (k+1)) : Word k :=
  ⟨w.1.take k, by simp [w.2]⟩

def suffix {k : ℕ} (w : Word (k+1)) : Word k :=
  ⟨w.1.tail, by simp [w.2]⟩

def snoc {k : ℕ} (u : Word k) (b : Bool) : Word (k+1) :=
  ⟨u.1 ++ [b], by simp [u.2]⟩

def prepend {k : ℕ} (b : Bool) (u : Word k) : Word (k+1) :=
  ⟨b :: u.1, by simp [u.2]⟩

lemma prefix_snoc {k : ℕ} (u : Word k) (b : Bool) : edgePrefix (snoc u b) = u := by
  apply Subtype.ext
  change (u.1 ++ [b]).take k = u.1
  simpa only [u.2] using (List.take_left (l₁ := u.1) (l₂ := [b]))

lemma suffix_prepend {k : ℕ} (u : Word k) (b : Bool) : suffix (prepend b u) = u := rfl

lemma word_snoc {k : ℕ} (w : Word (k+1)) :
    w = snoc (edgePrefix w) (w.1.getLastD false) := by
  apply Subtype.ext
  have hlen := w.2
  -- The decomposition supplied by the last element is unique.
  have hn : w.1 ≠ [] := by
    intro he
    simp [he] at hlen
  have h : w.1.dropLast ++ [w.1.getLastD false] = w.1 := by
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast hn]
    exact List.dropLast_append_getLast hn
  change w.1 = w.1.take k ++ [w.1.getLastD false]
  have drop : w.1.dropLast = w.1.take k := by rw [List.dropLast_eq_take,hlen]; simp
  rw [←drop]
  exact h.symm

lemma word_prepend {k : ℕ} (w : Word (k+1)) :
    w = prepend (w.1.headD false) (suffix w) := by
  apply Subtype.ext
  change w.1 = w.1.headD false :: w.1.tail
  cases h : w.1 with
  | nil => have := w.2; simp [h] at this
  | cons b u => rfl

lemma snoc_bit {k : ℕ} (u : Word k) (b : Bool) :
    (snoc u b).1.getLastD false = b := by simp [snoc,List.getLastD_eq_getLast?]

lemma prepend_bit {k : ℕ} (u : Word k) (b : Bool) :
    (prepend b u).1.headD false = b := rfl

lemma balanced (k : ℕ) (u : Word k) : degree (@edgePrefix k) u = degree (@suffix k) u := by
  classical
  have left : degree (@edgePrefix k) u = (Finset.univ : Finset Bool).card := by
    symm
    unfold degree
    apply Finset.card_bij (fun b _ => snoc u b)
    · intro b _
      simp [prefix_snoc]
    · intro b _ c _ h
      simpa only [snoc_bit] using congrArg (fun w : Word (k+1) => w.1.getLastD false) h
    · intro w hw
      refine ⟨w.1.getLastD false,Finset.mem_univ _,?_⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hw
      rw [←hw]
      exact (word_snoc w).symm
  have right : degree (@suffix k) u = (Finset.univ : Finset Bool).card := by
    symm
    unfold degree
    apply Finset.card_bij (fun b _ => prepend b u)
    · intro b _
      simp [suffix_prepend]
    · intro b _ c _ h
      simpa only [prepend_bit] using congrArg (fun w : Word (k+1) => w.1.headD false) h
    · intro w hw
      refine ⟨w.1.headD false,Finset.mem_univ _,?_⟩
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hw
      rw [←hw]
      exact (word_prepend w).symm
  exact left.trans right.symm

lemma reachable (k : ℕ) (u v : Word k) : ∃ walk, Walk (@edgePrefix k) (@suffix k) u v walk := by
  have feed (u : Word k) (l : List Bool) :
      ∃ v : Word k, (∃ walk, Walk (@edgePrefix k) (@suffix k) u v walk) ∧
        v.1 = (u.1 ++ l).drop l.length := by
    induction l generalizing u with
    | nil => exact ⟨u,⟨[],rfl⟩,by simp⟩
    | cons b l ih =>
      let e := snoc u b
      obtain ⟨v,⟨es,hw⟩,eq⟩ := ih (suffix e)
      refine ⟨v,⟨e::es,prefix_snoc u b,hw⟩,?_⟩
      rw [eq]
      change ((u.1++[b]).tail++l).drop l.length = _
      rw [←List.tail_append_of_ne_nil (by simp : u.1++[b] ≠ []), List.drop_tail,List.append_assoc]
      rfl
  obtain ⟨w,hw,eq⟩ := feed u v.1
  have e : w=v := by
    apply Subtype.ext
    rw [eq]
    simpa only [u.2,v.2] using (List.drop_append_length (l₁ := u.1) (l₂ := v.1))
  exact e ▸ hw

lemma euler (k : ℕ) :
    ∃ s t : Word k, ∃ es : List (Word (k+1)),
      Walk (@edgePrefix k) (@suffix k) s t es ∧ es.Nodup ∧ ∀ e, e ∈ es := by
  classical
  let u : Word k := default
  obtain ⟨s,t,es,hw,nd,hlen,_⟩ := extend_to (@edgePrefix k) (@suffix k) (balanced k) (reachable k)
    (s := u) (t := u) (l := []) rfl List.nodup_nil (Fintype.card (Word (k+1))) (by simp)
  refine ⟨s,t,es,hw,nd,?_⟩
  have he : es.toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [List.toFinset_card_of_nodup nd,Finset.card_univ]
    simpa using hlen.ge
  intro e
  exact List.mem_toFinset.mp (by rw [he]; simp)



lemma source_target_of_overlap {k : ℕ} {e f : Word (k+1)} (eq : suffix e = edgePrefix f) :
    suffix (snoc e (f.1.getLastD false)) = f := by
  apply Subtype.ext
  change (e.1 ++ [f.1.getLastD false]).tail = f.1
  have he : e.1 ≠ [] := by
    intro h
    have hh := e.2
    simp [h] at hh
  rw [List.tail_append_of_ne_nil he]
  have h := congrArg Subtype.val eq
  change e.1.tail = f.1.take k at h
  rw [h]
  exact (congrArg Subtype.val (word_snoc f)).symm

lemma linePath {k : ℕ} {e : Word (k+1)} {es : List (Word (k+1))} {t : Word k}
    (walk : Walk (@edgePrefix k) (@suffix k) (suffix e) t es) (nd : (e::es).Nodup) :
    ∃ last route, Walk (@edgePrefix (k+1)) (@suffix (k+1)) e last route ∧
      route.Nodup ∧ route.length = es.length ∧
      (∀ v ∈ e::es, visits (@suffix (k+1)) e route v) ∧
      ∀ f ∈ route, edgePrefix f ∈ e::es := by
  induction es generalizing e with
  | nil =>
    exact ⟨e,[],rfl,List.nodup_nil,rfl,by simp [visits,eq_comm],by simp⟩
  | cons f fs ih =>
    obtain ⟨last,route,hr,hnd,hsize,hv,hs⟩ := ih walk.2 (List.nodup_cons.mp nd).2
    let edge := snoc e (f.1.getLastD false)
    have he : edgePrefix edge=e := prefix_snoc e _
    have hf : suffix edge=f := source_target_of_overlap walk.1.symm
    have hwalk : Walk (@edgePrefix (k+1)) (@suffix (k+1)) e last (edge::route) := by
      exact ⟨he,hf.symm ▸ hr⟩
    have noDup : (edge::route).Nodup := List.nodup_cons.mpr ⟨fun hm =>
      (List.nodup_cons.mp nd).1 (he ▸ hs edge hm), hnd⟩
    refine ⟨last,edge::route,hwalk,noDup,by simp [hsize],?_,?_⟩
    · intro v hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact Or.inl rfl
      · rcases hv _ hm with h | ⟨g,hg,eq⟩
        · exact Or.inr ⟨edge,by simp,hf.trans h.symm⟩
        · exact Or.inr ⟨g,by simp [hg],eq⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · simp [he]
      · exact List.mem_cons_of_mem _ (hs g hg)

lemma hamilton (k : ℕ) :
    ∃ s t : Word k, ∃ es : List (Word (k+1)),
      Walk (@edgePrefix k) (@suffix k) s t es ∧ es.Nodup ∧
      es.length = 2^k-1 ∧ ∀ v, visits (@suffix k) s es v := by
  classical
  cases k with
  | zero =>
    let v : Word 0 := ⟨[],rfl⟩
    refine ⟨v,v,[],rfl,List.nodup_nil,by simp,fun w => Or.inl ?_⟩
    apply Subtype.ext
    simpa [v] using w.2
  | succ k =>
    obtain ⟨s,t,l,hl,nd,all⟩ := euler k
    have eq : l.toFinset = Finset.univ := by
      ext e
      simp [all]
    have hlen : l.length=2^(k+1) := by
      simpa [List.toFinset_card_of_nodup nd,card_word] using congrArg Finset.card eq
    cases l with
    | nil => simp at all
    | cons e es =>
      obtain ⟨last,route,hr,hnd,hsize,hv,_⟩ := linePath hl.2 nd
      exact ⟨e,last,route,hr,hnd,by simp only [List.length_cons] at hlen; omega,fun v => hv v (all v)⟩

lemma exact_trail (k m : ℕ) (lower : 2^k-1 ≤ m) (upper : m ≤ 2^(k+1)) :
    ∃ s t : Word k, ∃ es : List (Word (k+1)),
      Walk (@edgePrefix k) (@suffix k) s t es ∧ es.Nodup ∧
      es.length = m ∧ ∀ v, visits (@suffix k) s es v := by
  obtain ⟨s,t,l,hw,hn,hlen,hv⟩ := hamilton k
  obtain ⟨s',t',l',hw',hn',hlen',hv'⟩ := extend_to (@edgePrefix k) (@suffix k)
    (balanced k) (reachable k) hw hn (m-l.length) (by rw [card_word]; omega)
  exact ⟨s',t',l',hw',hn',by omega,fun v => hv' _ (hv v)⟩

def lastBit {k : ℕ} (e : Word (k+1)) : Bool := e.1.getLastD false

def linearWord {k : ℕ} (s : Word k) (es : List (Word (k+1))) : List Bool :=
  s.1 ++ es.map lastBit

lemma linearWord_len {k : ℕ} (s : Word k) (es : List (Word (k+1))) :
    (linearWord s es).length = k+es.length := by simp [linearWord,s.2]

lemma linearWord_step {k : ℕ} {s : Word k} {e : Word (k+1)} {es : List (Word (k+1))}
    (h : edgePrefix e=s) : linearWord s (e::es) = e.1 ++ es.map lastBit := by
  calc
    _ = (snoc s (lastBit e)).1 ++ es.map lastBit := by simp [linearWord,snoc]
    _ = _ := by
      rw [←h]
      exact congrArg (fun w : Word (k+1) => w.1 ++ es.map lastBit) (word_snoc e).symm

lemma linearWord_tail {k : ℕ} {s : Word k} {e : Word (k+1)} {es : List (Word (k+1))}
    (h : edgePrefix e=s) : (linearWord s (e::es)).tail = linearWord (suffix e) es := by
  rw [linearWord_step h, List.tail_append_of_ne_nil]
  · rfl
  · intro h
    have he := e.2
    simp [h] at he

lemma trail_edges {k : ℕ} {s t : Word k} {es : List (Word (k+1))}
    (hw : Walk (@edgePrefix k) (@suffix k) s t es) (i : Fin es.length) :
    ((linearWord s es).drop i.val).take (k+1) = (es.get i).1 := by
  induction es generalizing s with
  | nil => exact Fin.elim0 i
  | cons e es ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,List.drop_zero,List.get_cons_zero]
      rw [linearWord_step hw.1]
      simpa only [e.2] using (List.take_left (l₁ := e.1) (l₂ := es.map lastBit))
    | succ j =>
      rw [Fin.val_succ,←List.drop_tail,linearWord_tail hw.1]
      exact ih hw.2 j

lemma trail_visits {k : ℕ} {s t : Word k} {es : List (Word (k+1))}
    (hw : Walk (@edgePrefix k) (@suffix k) s t es) {v : Word k}
    (hv : visits (@suffix k) s es v) : v.1 <:+: linearWord s es := by
  induction es generalizing s with
  | nil =>
    have : v=s := by simpa [visits] using hv
    simp [this,linearWord]
  | cons e es ih =>
    rcases hv with rfl | ⟨f,hf,eq⟩
    · exact (List.prefix_append _ _).isInfix
    · have hv' : visits (@suffix k) (suffix e) es v := by
        rcases List.mem_cons.mp hf with rfl | hf
        · exact Or.inl eq.symm
        · exact Or.inr ⟨f,hf,eq⟩
      have hi := ih hw.2 hv'
      rw [←linearWord_tail hw.1] at hi
      exact hi.trans (List.tail_suffix _).isInfix



private def factorsAt (w : List Bool) (l : ℕ) : Finset (List Bool) :=
  (Finset.range (w.length-l+1)).image fun i => (w.drop i).take l

private lemma mem_factorsAt {w : List Bool} {l : ℕ} (hl : l ≤ w.length) {v : List Bool} :
    v ∈ factorsAt w l ↔ v.length=l ∧ v <:+: w := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    have hib := Finset.mem_range.mp hi
    exact ⟨by simp; omega,
      (List.take_prefix l (w.drop i)).isInfix.trans (List.drop_suffix i w).isInfix⟩
  · rintro ⟨h,hi⟩
    obtain ⟨i,hbound,he⟩ := OMA.A094913aux.infix_eq_take_drop hi
    rw [h] at hbound he
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),he.symm⟩

private lemma total_card (w : List Bool) :
    Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: w} =
      ∑ l ∈ Finset.Icc 1 w.length, (factorsAt w l).card := by
  let all := (Finset.Icc 1 w.length).biUnion (factorsAt w)
  have he : {v : List Bool | v ≠ [] ∧ v <:+: w} = (all : Set (List Bool)) := by
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, all,Finset.mem_biUnion,Finset.mem_Icc]
    constructor
    · rintro ⟨hv,hi⟩
      exact ⟨v.length,⟨List.length_pos_iff.mpr hv,hi.length_le⟩,
        (mem_factorsAt hi.length_le).mpr ⟨rfl,hi⟩⟩
    · rintro ⟨l,⟨hl₁,hl₂⟩,h⟩
      obtain ⟨e,hh⟩ := (mem_factorsAt hl₂).mp h
      exact ⟨List.length_pos_iff.mp (by omega),hh⟩
  rw [he,Set.ncard_coe_finset]
  apply Finset.card_biUnion
  intro x hx y hy hxy
  apply Finset.disjoint_left.mpr
  intro v hvx hvy
  have h₁ := ((mem_factorsAt (Finset.mem_Icc.mp hx).2).mp hvx).1
  have h₂ := ((mem_factorsAt (Finset.mem_Icc.mp hy).2).mp hvy).1
  exact hxy (h₁.symm.trans h₂)

private lemma small_factors {k l : ℕ} {s t : Word k} {es : List (Word (k+1))}
    (hw : Walk (@edgePrefix k) (@suffix k) s t es)
    (hv : ∀ v, visits (@suffix k) s es v) (hl : l ≤ k) :
    2^l ≤ (factorsAt (linearWord s es) l).card := by
  classical
  have hlen : l ≤ (linearWord s es).length := by rw [linearWord_len]; omega
  let pool := (Finset.univ : Finset (Word l)).image Subtype.val
  have hc : pool.card = 2^l := by
    unfold pool
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ,card_word]
  rw [←hc]
  apply Finset.card_le_card
  intro v hm
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hm
  let a : Word k := ⟨u.1 ++ List.replicate (k-l) false, by simp [u.2,Nat.add_sub_of_le hl]⟩
  have hi := trail_visits hw (hv a)
  exact (mem_factorsAt hlen).mpr ⟨u.2,(List.prefix_append _ _).isInfix.trans hi⟩

private lemma long_factors {k l : ℕ} {s t : Word k} {es : List (Word (k+1))}
    (hw : Walk (@edgePrefix k) (@suffix k) s t es) (hn : es.Nodup)
    (h : k < l) (hl : l ≤ (linearWord s es).length) :
    (linearWord s es).length-l+1 ≤ (factorsAt (linearWord s es) l).card := by
  unfold factorsAt
  rw [Finset.card_image_of_injOn,Finset.card_range]
  intro i hi j hj eq
  have hil := Finset.mem_range.mp hi
  have hjl := Finset.mem_range.mp hj
  rw [linearWord_len] at hil hjl hl
  have it : i < es.length := by omega
  have jt : j < es.length := by omega
  have eq' := congrArg (List.take (k+1)) eq
  rw [List.take_take,List.take_take,Nat.min_eq_left (by omega : k+1 ≤ l)] at eq'
  rw [trail_edges hw ⟨i,it⟩,trail_edges hw ⟨j,jt⟩] at eq'
  exact congrArg Fin.val (hn.get_inj_iff.mp (Subtype.ext eq'))

private lemma choose_order (n : ℕ) : ∃ k : ℕ, k ≤ n ∧ 2^k-1 ≤ n-k ∧ n-k ≤ 2^(k+1) := by
  let P (k : ℕ) := n+1 < 2^(k+1)+(k+1)
  have nonempty : ∃ k, P k := ⟨n,by dsimp [P]; have := pow_pos (by decide : 0 < (2:ℕ)) (n+1); omega⟩
  let k := Nat.find nonempty
  have up : P k := Nat.find_spec nonempty
  have low : 2^k+k ≤ n+1 := by
    cases h : k with
    | zero => simp
    | succ j =>
      have no := Nat.find_min nonempty (show j < Nat.find nonempty by change j<k; omega)
      exact Nat.le_of_not_gt no
  have powPos := pow_pos (by decide : 0 < (2:ℕ)) k
  refine ⟨k,by omega,by omega,?_⟩
  dsimp [P] at up
  omega

theorem optimal (n : ℕ) : ∃ u : Fin n → Bool,
    (∑ l ∈ Finset.Icc 1 n, min (2^l) (n-l+1)) ≤
      Set.ncard {v : List Bool | v ≠ [] ∧ v <:+: List.ofFn u} := by
  obtain ⟨k,hk,lower,upper⟩ := choose_order n
  obtain ⟨s,t,es,hw,hn,hlen,hv⟩ := exact_trail k (n-k) lower upper
  have hW : (linearWord s es).length = n := by
    rw [linearWord_len,hlen]
    omega
  let word : Word n := ⟨linearWord s es,hW⟩
  obtain ⟨u,hu⟩ := (wordEquiv n).surjective word
  refine ⟨u,?_⟩
  have he : List.ofFn u = linearWord s es := congrArg Subtype.val hu
  rw [he,total_card,hW]
  apply Finset.sum_le_sum
  intro l hl
  by_cases h : l ≤ k
  · exact (min_le_left _ _).trans (small_factors hw hv h)
  · rw [←hW]
    exact (min_le_right _ _).trans (long_factors hw hn (by omega) (by rw [hW]; exact (Finset.mem_Icc.mp hl).2))

end OMA.OptimalBinaryFactors

theorem OMA.solution : OMA.R_oeis_a094913_R1.H1 :=
  OMA.OptimalBinaryFactors.optimal
