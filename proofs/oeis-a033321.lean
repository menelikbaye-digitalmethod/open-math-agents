import OMAStatements.S_oeis_a033321

/-!
To insert the next maximum into a sortable word, inspect the gaps before
its first premature pop. A gap is valid when it is an ascent or when every
entry of the prefix is greater than every entry of the suffix. The first gap
is always valid. If a word has `a` ascent gaps and `s` other valid gaps after
that first gap, its children have labels `(a,s+1)`, `(i,0)` for `1 ≤ i ≤ a`,
and `(a+1,j)` for `1 ≤ j ≤ s`.

The weighted rule specializes at two formal series made from the Catalan
generating function. The resulting identity gives the binomial transform
of the Fine numbers, proving Defant and Zheng's Conjecture 5.1.
-/
namespace OMA.Sorting231
open OMA.S_oeis_a033321
open scoped List

private abbrev Word := List ℕ

private def step (x : ℕ) (s : Word) : Word × Word :=
  match s with
  | y :: z :: ss => if z < x ∧ x < y then ([y], x :: z :: ss) else ([], x :: s)
  | _ => ([], x :: s)

private def trace (w s : Word) : Word × Word :=
  match w with
  | [] => ([], s)
  | x :: xs =>
    let r := step x s
    let t := trace xs r.2
    (r.1 ++ t.1, t.2)

private lemma trace_cons (x : ℕ) (w s : Word) :
    trace (x::w) s = ((step x s).1 ++ (trace w (step x s).2).1,
       (trace w (step x s).2).2) := rfl

private lemma sc_eq (w s : Word) : sort231 w s = (trace w s).1 ++ (trace w s).2 := by
  induction w generalizing s with
  | nil => rw [sort231.eq_def]; rfl
  | cons x xs ih =>
    rw [sort231.eq_def,trace_cons]
    cases s with
    | nil => simpa [step] using ih [x]
    | cons y s =>
      cases s with
      | nil => simpa [step] using ih [x,y]
      | cons z s =>
        by_cases h : z < x ∧ x < y
        · simp only [step,if_pos h,List.singleton_append]
          cases s with
          | nil => rw [sort231.eq_3 _ _ _ (by simp),ih]; rfl
          | cons q s => rw [sort231.eq_2,if_neg (by omega),ih]; rfl
        · simp only [step,if_neg h,List.nil_append,ih]

private lemma trace_append (u v s : Word) :
    trace (u++v) s = ((trace u s).1 ++ (trace v (trace u s).2).1,
                         (trace v (trace u s).2).2) := by
  induction u generalizing s with
  | nil => simp [trace]
  | cons x u ih => simp [trace_cons,ih,List.append_assoc]

private lemma step_perm (x : ℕ) (s : Word) :
    (step x s).1 ++ (step x s).2 ~ x::s := by
  obtain _ | ⟨y,_ | ⟨z,s⟩⟩ := s
  · simp [step]
  · simp [step]
  · by_cases h : z < x ∧ x < y
    · simpa [step,h] using (List.Perm.swap x y (z::s))
    · simp [step,h]

private lemma trace_perm (u s : Word) : (trace u s).1 ++ (trace u s).2 ~ u++s := by
  induction u generalizing s with
  | nil => simp [trace]
  | cons x u ih =>
    rw [trace_cons,List.append_assoc]
    apply (List.Perm.append_left _ (ih (step x s).2)).trans
    calc
      (step x s).1 ++ (u ++ (step x s).2) ~ u ++ ((step x s).1 ++ (step x s).2) := by
        simp only [← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      _ ~ u ++ x::s := List.Perm.append_left _ (step_perm x s)
      _ ~ x::u++s := List.perm_middle

private lemma sc_perm (u s : Word) : sort231 u s ~ u++s := by rw [sc_eq]; exact trace_perm u s

private lemma step_tail (x : ℕ) (s : Word) : s.tail ⊆ (step x s).2.tail := by
  obtain _ | ⟨y,_ | ⟨z,s⟩⟩ := s
  · simp [step]
  · simp [step]
  · intro a ha
    by_cases h : z < x ∧ x < y <;> simp [step,h,List.mem_cons] at ha ⊢ <;> tauto

private lemma trace_tail (u s : Word) : s.tail ⊆ (trace u s).2.tail := by
  induction u generalizing s with
  | nil => simp [trace]
  | cons x u ih =>
    rw [trace_cons]
    exact fun _ ha => ih (step x s).2 (step_tail x s ha)

private lemma step_witness {x : ℕ} {s : Word} {e : ℕ} (he : e ∈ (step x s).1) :
    ∃ z ∈ (step x s).2.tail, z < e := by
  obtain _ | ⟨y,_ | ⟨z,s⟩⟩ := s
  · simp [step] at he
  · simp [step] at he
  · by_cases h : z < x ∧ x < y
    · have hy : e=y := by simpa [step,h] using he
      exact ⟨z,by simp [step,h],by omega⟩
    · simp [step,h] at he

private lemma trace_witness {u s : Word} {e : ℕ} (he : e ∈ (trace u s).1) :
    ∃ z ∈ (trace u s).2.tail, z < e := by
  induction u generalizing s with
  | nil => simp [trace] at he
  | cons x u ih =>
    rw [trace_cons] at he ⊢
    rcases List.mem_append.mp he with h|h
    · obtain ⟨z,hz,hze⟩ := step_witness h
      exact ⟨z,trace_tail _ _ hz,hze⟩
    · exact ih h

private def Quiet (u : Word) : Prop := (trace u []).1 = []

private lemma trace_empty {u s : Word} (e : (trace u s).1=[]) : (trace u s).2 = u.reverse++s := by
  induction u generalizing s with
  | nil => simp [trace]
  | cons x u ih =>
    obtain ⟨e1,e2⟩ := List.append_eq_nil_iff.mp (show (step x s).1 ++ (trace u (step x s).2).1=[] from e)
    have hstep : (step x s).2=x::s := by
      obtain _ | ⟨y,_ | ⟨z,s⟩⟩ := s
      · rfl
      · rfl
      · by_cases h : z < x ∧ x < y <;> simp [step,h] at e1 ⊢
    rw [trace_cons,ih e2,hstep]; simp [List.append_assoc]

private lemma quiet_prefix {u v : Word} (h : Quiet (u++v)) : Quiet u :=
  (List.append_eq_nil_iff.mp (show (trace u []).1 ++ (trace v (trace u []).2).1 = [] by
    simpa only [Quiet,trace_append] using h)).1

private def Before (u v : Word) : Prop := ∀ x ∈ u, ∀ y ∈ v, x < y

private lemma step_inert (x : ℕ) (s r : Word)
    (h : s=[] → ∀ y ∈ r, x < y) (hb : ∀ y ∈ r.head?, x < y) :
    step x (s++r) = ((step x s).1,(step x s).2++r) := by
  obtain _ | ⟨a,_ | ⟨b,s⟩⟩ := s
  · obtain _ | ⟨a,_ | ⟨b,r⟩⟩ := r
    · rfl
    · rfl
    · have hn : ¬ (b < x ∧ x < a) := by have := h rfl b (by simp); omega
      simp [step,hn]
  · cases r with
    | nil => rfl
    | cons b r =>
      have hn : ¬ (b < x ∧ x < a) := by have := hb b (by simp); omega
      simp [step,hn]
  · simp [step]; split <;> rfl

private lemma step_nonempty (x : ℕ) (s : Word) : (step x s).2 ≠ [] := by
  obtain _ | ⟨y,_ | ⟨z,s⟩⟩ := s <;> simp [step] <;> split <;> simp

private lemma trace_inert (u s r : Word) (h : s=[] → Before u r)
    (hb : ∀ x ∈ u, ∀ y ∈ r.head?, x < y) :
    trace u (s++r) = ((trace u s).1,(trace u s).2++r) := by
  induction u generalizing s with
  | nil => simp [trace]
  | cons x u ih =>
    rw [trace_cons,trace_cons,step_inert _ _ _ (fun h' y hy => h h' x (by simp) y hy)
      (fun y hy => hb x (by simp) y hy)]
    simp only
    rw [ih (step x s).2 (fun hs => False.elim (step_nonempty _ _ hs))
      (fun x hx => hb x (by simp [hx]))]

private lemma trace_separated (u r : Word) (h : Before u r) :
    trace u r = ((trace u []).1,(trace u []).2++r) := by
  simpa only [List.nil_append] using trace_inert u [] r (fun _ => h)
    (fun x hx y hy => h x hx y (List.mem_of_mem_head? hy))

private lemma sort21_perm (u s : Word) : sort21 u s ~ u++s := by
  induction u, s using sort21.induct with
  | case1 => simp [sort21.eq_1]
  | case2 x xs y s ih h =>
    rw [sort21.eq_2,if_pos ih]
    apply (List.Perm.cons _ h).trans
    exact (List.perm_middle (a:=y) (l₁:=x::xs) (l₂:=s)).symm
  | case3 x xs y s ih h =>
    rw [sort21.eq_2,if_neg ih]
    exact h.trans List.perm_middle
  | case4 x xs ih =>
    rw [sort21.eq_3,List.append_nil]
    exact ih.trans (by simpa using (List.perm_middle (a:=x) (l₁:=xs) (l₂:=[])))

private lemma sort21_inert (u s : Word) (m : ℕ) (h : ∀ x ∈ u, x < m) :
    sort21 u (s++[m]) = sort21 u s ++ [m] := by
  induction u, s using sort21.induct with
  | case1 => simp [sort21.eq_1]
  | case2 x xs y s hy ih =>
    rw [List.cons_append,sort21.eq_2,if_pos hy,sort21.eq_2 x xs y s,if_pos hy,
      ih h,List.cons_append]
  | case3 x xs y s hy ih =>
    rw [List.cons_append,sort21.eq_2,if_neg hy,sort21.eq_2 x xs y s,if_neg hy]
    exact ih (fun x hx => h x (by simp [hx]))
  | case4 x xs ih =>
    have hm : ¬ m < x := by have := h x (by simp); omega
    rw [List.nil_append,sort21.eq_2,if_neg hm,sort21.eq_3 x xs]
    exact ih (fun x hx => h x (by simp [hx]))

private lemma sort21_start (u : Word) (m : ℕ) : sort21 (m::u) [] = sort21 u [m] := by rw [sort21.eq_3]

private lemma sort21_join (u s : Word) (v : Word)
    (hu : ∀ x ∈ u, ∀ y ∈ v.head?, x < y) (hs : ∀ x ∈ s, ∀ y ∈ v.head?, x < y) :
    sort21 (u++v) s = sort21 u s ++ sort21 v [] := by
  induction u, s using sort21.induct with
  | case1 s =>
    rw [List.nil_append, sort21.eq_1]
    induction s with
    | nil => simp
    | cons x s ih =>
      cases v with
      | nil => simp [sort21.eq_1]
      | cons y ys =>
        have hxy := hs x (by simp) y (by simp)
        rw [sort21.eq_2 y ys x s,if_pos hxy,List.cons_append,
          ih (fun x hx => hs x (by simp [hx]))]
  | case2 x xs y s hy ih =>
    simp only [List.cons_append] at ih ⊢
    rw [sort21.eq_2,if_pos hy,sort21.eq_2 x xs y s,if_pos hy,
      ih hu (fun x hx => hs x (by simp [hx]))]; rfl
  | case3 x xs y s hy ih =>
    rw [List.cons_append,sort21.eq_2,if_neg hy,sort21.eq_2 x xs y s,if_neg hy]
    apply ih (fun x hx => hu x (by simp [hx]))
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hu _ (by simp)
    · exact hs _ hz
  | case4 x xs ih =>
    rw [List.cons_append,sort21.eq_3,sort21.eq_3 x xs]
    apply ih (fun x hx => hu x (by simp [hx]))
    simpa using hu x (by simp)

private lemma sort21_separation (u s : Word) (v : Word) (hu : Before u v) (hs : Before s v) :
    sort21 (u++v) s = sort21 u s ++ sort21 v [] :=
  sort21_join u s v (fun x hx y hy => hu x hx y (List.mem_of_mem_head? hy))
    (fun x hx y hy => hs x hx y (List.mem_of_mem_head? hy))

private def SortedByStack (u : Word) : Prop := (sort21 u []).Pairwise (·<·)

private lemma good_insert_max (u v : Word) (m : ℕ) (hu : ∀ x ∈ u, x < m) (hv : ∀ x ∈ v, x < m) :
    SortedByStack (u++m::v) ↔ SortedByStack (u++v) ∧ Before u v := by
  have eq : sort21 (u++m::v) [] = sort21 u [] ++ sort21 v [] ++ [m] := by
    have e := sort21_inert v [] m hv
    rw [List.nil_append] at e
    rw [sort21_join u [] (m::v) (by simpa using hu) (by simp),sort21_start,e,List.append_assoc]
  have eu (x : ℕ) : x ∈ sort21 u [] ↔ x ∈ u := by simpa using (sort21_perm u []).mem_iff (a:=x)
  have ev (x : ℕ) : x ∈ sort21 v [] ↔ x ∈ v := by simpa using (sort21_perm v []).mem_iff (a:=x)
  have sep : SortedByStack (u++m::v) ↔ SortedByStack u ∧ SortedByStack v ∧ Before u v := by
    unfold SortedByStack Before
    simp only [eq,List.pairwise_append,List.pairwise_singleton,List.mem_singleton,
      List.mem_append,forall_eq,eu,ev,true_and,or_imp,forall_and]
    constructor
    · tauto
    · intro h
      have a : ∀ x ∈ u, x < m := hu
      have b : ∀ x ∈ v, x < m := hv
      tauto
  rw [sep]
  constructor
  · rintro ⟨hl,hr,hsep⟩
    have eq' := sort21_separation u [] v hsep (by simp [Before])
    refine ⟨?_,hsep⟩
    unfold SortedByStack
    rw [eq',List.pairwise_append]
    exact ⟨hl,hr,fun x hx y hy => hsep x ((eu x).mp hx) y ((ev y).mp hy)⟩
  · rintro ⟨hg,hsep⟩
    have eq' := sort21_separation u [] v hsep (by simp [Before])
    unfold SortedByStack at hg
    rw [eq',List.pairwise_append] at hg
    exact ⟨hg.1,hg.2.1,hsep⟩

private def Good (w : Word) : Prop := SortedByStack (sort231 w [])

private def Asc (u v : Word) : Prop := ∃ a ∈ u.getLast?, ∃ b ∈ v.head?, a < b

private lemma trace_head (u : Word) (a : ℕ) (s : Word) : (trace (u++[a]) s).2.head? = some a := by
  rw [trace_append,trace_cons]
  obtain _ | ⟨y,_ | ⟨z,r⟩⟩ := (trace u s).2
  · rfl
  · rfl
  · simp only [step]; split <;> rfl

private lemma trace_lt (u s : Word) (m : ℕ) (h : ∀ x ∈ u++s, x < m) :
    ∀ x ∈ (trace u s).1 ++ (trace u s).2, x < m :=
  fun x hx => h x ((trace_perm u s).mem_iff.mp hx)

private lemma step_big (m : ℕ) (s : Word) (h : ∀ x ∈ s, x < m) :
    step m s = ([],m::s) := by
  obtain _ | ⟨y,_ | ⟨z,r⟩⟩ := s
  · rfl
  · rfl
  · have hh : ¬ (z < m ∧ m < y) := by have := h y (by simp); omega
    simp [step,hh]

private lemma step_rise (a b : ℕ) (s : Word) (h : a ≤ b) : step b (a::s) = ([],b::a::s) := by
  cases s with
  | nil => rfl
  | cons z r => simp [step,show ¬(z < b ∧ b < a) by omega]

private lemma trace_keepMax (v s : Word) (m : ℕ) (hs : ∀ x ∈ s, x < m)
    (hv : ∀ x ∈ v, x < m) (h : ∀ a ∈ s.head?, ∀ b ∈ v.head?, b ≤ a) :
    trace (m::v) s = ((trace v []).1,(trace v []).2++m::s) := by
  rw [trace_cons,step_big _ _ hs]
  change trace v (m::s) = _
  cases v with
  | nil => rfl
  | cons b v =>
    have e : step b (m::s) = ([],b::m::s) := by
      cases s with
      | nil => rfl
      | cons a s =>
        have hb := h a (by simp) b (by simp)
        simp [step,show ¬ (a < b ∧ b < m) by omega]
    rw [trace_cons,e,trace_cons]
    change trace v (b::m::s) = ((trace v [b]).1,(trace v [b]).2 ++ m::s)
    exact trace_inert v [b] (m::s) (by simp) (by simpa using fun x hx => hv x (by simp [hx]))

private lemma quiet_of_before {u s r : Word}
    (h : Before (trace u s).1 r) (hr : (trace u s).2.tail ⊆ r) : (trace u s).1=[] := by
  cases e : (trace u s).1 with
  | nil => rfl
  | cons x xs =>
    have hx : x ∈ (trace u s).1 := by simp [e]
    obtain ⟨z,hz,hzx⟩ := trace_witness hx
    have hxz := h x hx z (hr hz)
    omega

private lemma asc_snoc (u v : Word) (a : ℕ) : Asc (u++[a]) v ↔ ∃ b ∈ v.head?, a < b := by
  simp [Asc]

private lemma good_keep {u v : Word} {m : ℕ} (hu : ∀ x ∈ u, x < m) (hv : ∀ x ∈ v, x < m)
    (hn : ¬ Asc u v) :
    Good (u++m::v) ↔ Good (u++v) ∧ Quiet u ∧ Before v u := by
  have ht : ∀ x ∈ (trace u []).1 ++ (trace u []).2, x < m := trace_lt u [] m (by simpa using hu)
  have hhead : ∀ a ∈ (trace u []).2.head?, ∀ b ∈ v.head?, b ≤ a := by
    induction u using List.reverseRecOn with
    | nil => simp [trace]
    | append_singleton p a _ =>
      rw [trace_head]
      intro y hy z hz
      have hya : a=y := by simpa using hy
      have hza : ¬ a < z := fun h => hn ((asc_snoc p v a).mpr ⟨z,hz,h⟩)
      omega
  have ef : sort231 (u++m::v) [] = ((trace u []).1 ++ sort231 v []) ++ m::(trace u []).2 := by
    rw [sc_eq,trace_append,trace_keepMax _ _ _ (fun x hx => ht x (List.mem_append_right _ hx)) hv hhead,
      sc_eq]
    simp [List.append_assoc]
  have enon (hq : Quiet u) (hs : Before v u) :
      sort231 (u++v) [] = sort231 v [] ++ (trace u []).2 := by
    have eqq := trace_empty (show (trace u []).1=[] from hq)
    have sep : Before v (trace u []).2 := by simpa [eqq,Before] using hs
    rw [sc_eq,trace_append,trace_separated _ _ sep,sc_eq]
    simp [Quiet] at hq
    simp [hq,List.append_assoc]
  have hu' : ∀ x ∈ (trace u []).1 ++ sort231 v [], x < m := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact ht x (List.mem_append_left _ h)
    · exact hv x (by simpa using (sc_perm v []).mem_iff.mp h)
  unfold Good
  rw [ef,good_insert_max _ _ _ hu' (fun x hx => ht x (List.mem_append_right _ hx))]
  constructor
  · rintro ⟨hg,hsep⟩
    have hq : Quiet u := quiet_of_before (fun x hx => hsep x (List.mem_append_left _ hx))
      (fun x hx => List.mem_of_mem_tail hx)
    have eq' := trace_empty (show (trace u []).1=[] from hq)
    have hs : Before v u := by
      intro x hx y hy
      apply hsep x (List.mem_append_right _ ((sc_perm v []).mem_iff.mpr (by simpa using hx))) y
      simpa [eq'] using hy
    rw [enon hq hs]
    have hd : (trace u []).1=[] := hq
    exact ⟨by simpa [hd] using hg,hq,hs⟩
  · rintro ⟨hg,hq,hs⟩
    rw [enon hq hs] at hg
    have eq' := trace_empty (show (trace u []).1=[] from hq)
    have hd : (trace u []).1=[] := hq
    rw [hd,List.nil_append]
    refine ⟨hg,?_⟩
    intro x hx y hy
    exact hs x (by simpa using (sc_perm v []).mem_iff.mp hx) y (by simpa [eq'] using hy)

private lemma good_pop (p v : Word) (a b m : ℕ) (hu : ∀ x ∈ p++[a], x < m)
    (hv : ∀ x ∈ b::v, x < m) (hab : a < b) :
    Good ((p++[a])++m::b::v) ↔ Good ((p++[a])++b::v) ∧ Quiet (p++[a]) := by
  let u := p++[a]
  cases e : trace u []
  rename_i D s
  obtain _ | ⟨y,r⟩ := s
  · have h := trace_head p a []
    simp [u,e] at h
  have eya : y=a := by have h := trace_head p a []; simpa [u,e] using h
  subst y
  have hl : ∀ x ∈ a::r, x < m := by
    have h := trace_lt u [] m (by simpa [u] using hu)
    rw [e] at h
    exact fun x hx => h x (List.mem_append_right _ hx)
  have epop : step b (m::a::r) = ([m],b::a::r) := by
    have hb := hv b (by simp)
    simp [step,hab,hb]
  have erise : step b (a::r)=([],b::a::r) := step_rise a b r hab.le
  let W := sort231 v (b::a::r)
  have eold : sort231 (u++b::v) [] = D++W := by
    rw [sc_eq,trace_append,e,trace_cons,erise]
    simp [W,sc_eq,List.append_assoc]
  have enew : sort231 (u++m::b::v) [] = D++m::W := by
    rw [sc_eq,trace_append,e,trace_cons,step_big _ _ hl,trace_cons,epop]
    simp [W,sc_eq,List.append_assoc]
  have hD : ∀ x ∈ D, x < m := by
    have h := trace_lt u [] m (by simpa [u] using hu)
    rw [e] at h
    exact fun x hx => h x (List.mem_append_left _ hx)
  have hW : ∀ x ∈ W, x < m := by
    intro x hx
    rcases List.mem_append.mp ((sc_perm v _).mem_iff.mp hx) with hx|hx
    · exact hv x (by simp [hx])
    · exact (List.mem_cons.mp hx).elim (fun hm => hm.symm ▸ hv b (by simp)) (hl x)
  change Good (u++m::b::v) ↔ Good (u++b::v) ∧ Quiet u
  unfold Good Quiet
  rw [eold,enew,good_insert_max _ _ _ hD hW,e]
  constructor
  · rintro ⟨hg,hb⟩
    refine ⟨hg,?_⟩
    have he := quiet_of_before (u:=u) (s:=[]) (r:=W) (by simpa [e] using hb) (by
      rw [e]
      intro x hx
      exact (sc_perm v _).mem_iff.mpr (List.mem_append_right _ (by simp [List.mem_of_mem_tail hx])))
    simpa [e] using he
  · rintro ⟨hg,hd⟩
    exact ⟨hg,by simpa [show D=[] from hd,Before]⟩

private lemma good_site (u v : Word) (m : ℕ) (hu : ∀ x ∈ u, x < m) (hv : ∀ x ∈ v, x < m) :
    Good (u++m::v) ↔ Good (u++v) ∧ Quiet u ∧ (Asc u v ∨ Before v u) := by
  by_cases h : Asc u v
  · suffices e : Good (u++m::v) ↔ Good (u++v) ∧ Quiet u by simpa [h]
    induction u using List.reverseRecOn with
    | nil => simp [Asc] at h
    | append_singleton p a _ =>
      cases v with
      | nil => simp [Asc] at h
      | cons b v => exact good_pop p v a b m hu hv (by simpa [asc_snoc] using h)
  · simpa [h] using good_keep hu hv h

private instance quietDec (u : Word) : Decidable (Quiet u) := by unfold Quiet; infer_instance
private instance ascDec (u v : Word) : Decidable (Asc u v) := by unfold Asc; infer_instance
private instance beforeDec (u v : Word) : Decidable (Before u v) := by unfold Before; infer_instance

-- The first slot is always available. The labels record only the other slots.
private def tag (p s : Word) : Option Bool :=
  if p=[] ∨ ¬ Quiet p then none
  else if Asc p s then some true else if Before s p then some false else none

private def afterLabels (p : Word) : Word → List Bool
  | [] => (tag p []).toList
  | x::xs => (tag p (x::xs)).toList ++ afterLabels (p++[x]) xs

private def beforeLabels (p : Word) (u : Word) (v : Word) : List Bool :=
  match u with
  | [] => []
  | x::xs => (tag p (x::(xs++v))).toList ++ beforeLabels (p++[x]) xs v

private abbrev labels (w : Word) := afterLabels [] w

private lemma labels_split (p u v : Word) :
    afterLabels p (u++v) = beforeLabels p u v ++ afterLabels (p++u) v := by
  induction u generalizing p with
  | nil => simp [beforeLabels]
  | cons x xs ih => simp [afterLabels,beforeLabels,ih,List.append_assoc]

private lemma before_new (p u v : Word) (m : ℕ) (hm : ∀ x ∈ p++u, x < m) :
    beforeLabels p u (m::v) = (beforeLabels p u v).filter id := by
  induction u generalizing p with
  | nil => simp [beforeLabels]
  | cons a u ih =>
    have hh : ∀ x ∈ (p++[a])++u, x < m := by simpa [List.append_assoc] using hm
    simp only [beforeLabels,List.filter_append,ih _ hh]
    congr 1
    by_cases hp : p=[] ∨ ¬ Quiet p
    · simp [tag,hp]
    · have hne : p≠[] := fun h => hp (Or.inl h)
      have hn : ¬ Before (a::(u++m::v)) p := by
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil p hne
        intro hb
        have hmx : m < x := hb m (by simp) x hx
        have hxm := hm x (List.mem_append_left _ hx)
        omega
      have e : Asc p (a::(u++m::v)) ↔ Asc p (a::(u++v)) := by simp [Asc]
      simp only [tag,if_neg hp,e,if_neg hn]
      split
      · rfl
      · split <;> rfl

private lemma after_same (p p' s : Word)
    (h : ∀ u v, s=u++v → tag (p++u) v = tag (p'++u) v) :
    afterLabels p s = afterLabels p' s := by
  induction s generalizing p p' with
  | nil => simpa [afterLabels] using congrArg Option.toList (h [] [] rfl)
  | cons x xs ih =>
    have e := h [] (x::xs) rfl
    simp only [List.append_nil] at e
    simp only [afterLabels,e]
    congr 1
    apply ih
    intro u v huv
    simpa [List.append_assoc] using h (x::u) v (by simp [huv])

private lemma after_noisy (p s : Word) (hn : ¬ Quiet p) : afterLabels p s = [] := by
  induction s generalizing p with
  | nil => simp [afterLabels,tag,hn]
  | cons x xs ih =>
    have h : ¬ Quiet (p++[x]) := fun e => hn (quiet_prefix e)
    simp [afterLabels,tag,hn,ih _ h]

private lemma tag_new (p s : Word) (m : ℕ) (hp : Quiet p) (hm : ∀ x ∈ p, x < m) :
    (tag p (m::s)).toList = if p=[] then [] else [true] := by
  by_cases hn : p=[]
  · simp [hn,tag]
  · obtain ⟨a,p',e⟩ : ∃ a p', p=p'++[a] := ⟨p.getLast hn,p.dropLast,(List.dropLast_append_getLast hn).symm⟩
    have ha := hm a (by simp [e])
    have he : Asc p (m::s) := by simp [e,asc_snoc,ha]
    simp [tag,hn,hp,he]

private lemma skew_no_asc {p s : Word} (h : Before s p) : ¬ Asc p s := by
  rintro ⟨a,ha,b,hb,hab⟩
  have hba := h b (List.mem_of_mem_head? hb) a (List.mem_of_mem_getLast? ha)
  omega

private lemma quiet_after_skew (p u : Word) (m : ℕ) (hp : Quiet p) (hu : Before u p)
    (hmp : ∀ x ∈ p, x < m) (hmu : ∀ x ∈ u, x < m) :
    Quiet ((p++[m])++u) ↔ Quiet (p++u) := by
  have eqs := trace_empty (show (trace p []).1=[] from hp)
  have ht : Before u (trace p []).2 := by simpa [Before,eqs] using hu
  have hb : ∀ a ∈ (trace p []).2.head?, ∀ b ∈ u.head?, b ≤ a :=
    fun a ha b hb => (ht b (List.mem_of_mem_head? hb) a (List.mem_of_mem_head? ha)).le
  have hs : ∀ x ∈ (trace p []).2, x < m := by simpa [eqs] using hmp
  rw [List.append_assoc]
  change Quiet (p++m::u) ↔ Quiet (p++u)
  simp only [Quiet,trace_append,trace_keepMax u _ m hs hmu hb,trace_separated _ _ ht]

private lemma before_snoc_insert {p u v : Word} {m : ℕ} (hv : ∀ x ∈ v, x < m) :
    Before v ((p++[m])++u) ↔ Before v (p++u) := by
  simp [Before,List.mem_append,or_imp,forall_and]
  tauto

private lemma asc_skew_snoc {p u v : Word} {m : ℕ} (hvp : Before v p)
    (hmv : ∀ x ∈ v, x < m) : Asc ((p++[m])++u) v ↔ Asc (p++u) v := by
  induction u using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil]
    have hn1 := skew_no_asc hvp
    have hn2 : ¬ Asc (p++[m]) v := by
      rw [asc_snoc]
      rintro ⟨b,hb,hm⟩
      exact (hmv b (List.mem_of_mem_head? hb)).not_gt hm
    simp [hn1,hn2]
  | append_singleton p' a _ => simp [←List.append_assoc,asc_snoc]

private lemma skew_tags {p u v : Word} {m : ℕ} (hp : Quiet p) (hs : Before (u++v) p)
    (hmp : ∀ x ∈ p, x < m) (hmuv : ∀ x ∈ u++v, x < m) (hn : p++u≠[]) :
    tag ((p++[m])++u) v = tag (p++u) v := by
  have hu : Before u p := fun x hx => hs x (List.mem_append_left _ hx)
  have hv : Before v p := fun x hx => hs x (List.mem_append_right _ hx)
  have hmv : ∀ x ∈ v, x < m := fun x hx => hmuv x (List.mem_append_right _ hx)
  have hmu : ∀ x ∈ u, x < m := fun x hx => hmuv x (List.mem_append_left _ hx)
  have hmne : (p++[m])++u≠[] := by simp
  simp only [tag,hn,hmne,false_or,quiet_after_skew p u m hp hu hmp hmu,
    asc_skew_snoc hv hmv,before_snoc_insert hmv]

private lemma skew_after {p v : Word} {m : ℕ} (hp : Quiet p) (hn : p≠[])
    (hs : Before v p) (hmp : ∀ x ∈ p, x < m) (hmv : ∀ x ∈ v, x < m) :
    afterLabels (p++[m]) v = afterLabels p v := by
  apply after_same
  rintro u s rfl
  exact skew_tags hp hs hmp hmv (by simp [hn])

private lemma labels_front (v : Word) (m : ℕ) (hm : ∀ x ∈ v, x < m) :
    labels (m::v) = false :: labels v := by
  change afterLabels [m] v = _
  cases v with
  | nil => simp [afterLabels,tag,Quiet,trace,step,Asc,Before]
  | cons x xs =>
    have hs : Before (x::xs) [m] := by simpa [Before] using hm
    have hq : Quiet [m] := rfl
    have hn : ¬ Asc [m] (x::xs) := skew_no_asc hs
    simp only [afterLabels,List.nil_append,tag, List.cons_ne_nil, not_true_eq_false, false_or,
      hq, hn, hs, if_pos, Option.toList_some, List.singleton_append, or_true]
    have e : afterLabels ([m]++[x]) xs = afterLabels [x] xs := by
      apply after_same
      rintro u s rfl
      have ht : Before ([x]++u++s) ([] : Word) := by simp [Before]
      have hmu : ∀ a ∈ ([x]++u)++s, a < m := by simpa [List.append_assoc] using hm
      exact skew_tags (p:=[]) rfl ht (by simp) hmu (by simp)
    simpa [afterLabels,tag,hq,hn,hs] using e

private lemma labels_skew (p s : Word) (m : ℕ) (hp : Quiet p) (hn : p≠[]) (hs : Before s p)
    (hmp : ∀ x ∈ p, x < m) (hms : ∀ x ∈ s, x < m) :
    labels (p++m::s) = (beforeLabels [] p s).filter id ++ true::afterLabels p s := by
  unfold labels
  rw [labels_split,before_new [] _ _ _ (by simpa using hmp),List.nil_append,afterLabels,
    tag_new _ _ _ hp hmp,if_neg hn,
    skew_after hp hn hs hmp hms]
  rfl

private lemma before_join (q p u v : Word) :
    beforeLabels q (p++u) v = beforeLabels q p (u++v) ++ beforeLabels (q++p) u v := by
  induction p generalizing q with
  | nil => simp [beforeLabels]
  | cons x xs ih => simp [beforeLabels,ih,List.append_assoc]

private lemma before_snoc (p s : Word) (x : ℕ) :
    beforeLabels [] (p++[x]) s = beforeLabels [] p (x::s) ++ (tag p (x::s)).toList := by
  rw [before_join]
  simp [beforeLabels]

private lemma trace_snoc_rise (p : Word) (a b m : ℕ) (ha : p.getLast? = some a)
    (hm : ∀ x ∈ p, x < m) (hab : a < b) (hbm : b < m) :
    ¬ Quiet ((p++[m])++[b]) := by
  have hh : (trace p []).2.head? = some a := by
    induction p using List.reverseRecOn with
    | nil => simp at ha
    | append_singleton p' a' _ =>
      rw [trace_head]; simpa using ha
  have hst : ∀ x ∈ (trace p []).2, x < m := fun x hx =>
    trace_lt p [] m (by simpa using hm) x (List.mem_append_right _ hx)
  cases e : (trace p []).2
  case nil => rw [e] at hh; simp at hh
  case cons y s =>
    have hy : y=a := by simpa [e] using hh
    subst y
    have ep : step b (m::a::s) = ([m],b::a::s) := by simp [step,hab,hbm]
    rw [List.append_assoc]
    change ¬ Quiet (p++[m,b])
    have hb := step_big m (a::s) (by simpa [e] using hst)
    simp [Quiet,trace_append,hb,trace,e,ep]

private lemma after_noisy_max (p v : Word) (m : ℕ) (hA : Asc p v)
    (hmp : ∀ x ∈ p, x < m) (hmv : ∀ x ∈ v, x < m) : afterLabels (p++[m]) v=[] := by
  cases v with
  | nil => simp [Asc] at hA
  | cons b v =>
    obtain ⟨a,ha,c,hc,hac⟩ := hA
    have hb : b=c := by simpa using hc
    subst c
    have hbm := hmv b (by simp)
    have hn := trace_snoc_rise p a b m ha hmp hac hbm
    have hs : ¬ Before (b::v) (p++[m]) := by
      intro h
      exact hac.not_gt (h b (by simp) a (List.mem_append_left _ (List.mem_of_mem_getLast? ha)))
    have hAn : ¬ Asc (p++[m]) (b::v) := by simp [asc_snoc,not_lt_of_ge hbm.le]
    have h := after_noisy _ v hn
    simpa [afterLabels,tag,hs,hAn,List.append_assoc] using h

private lemma labels_rise (p s : Word) (m : ℕ) (hq : Quiet p) (ha : Asc p s)
    (hmp : ∀ x ∈ p, x < m) (hms : ∀ x ∈ s, x < m) :
    labels (p++m::s) = (beforeLabels [] p s).filter id ++ [true] := by
  have hp : p≠[] := by rintro rfl; simp [Asc] at ha
  unfold labels
  rw [labels_split,before_new [] _ _ _ (by simpa using hmp),List.nil_append,afterLabels,
    tag_new _ _ _ hq hmp,if_neg hp,after_noisy_max p s m ha hmp hms]
  rfl

private instance goodDec (w : Word) : Decidable (Good w) := by
  unfold Good SortedByStack
  infer_instance

private def gapWords (m : ℕ) (p : Word) (s : Word) : List Word :=
  (p++m::s) :: match s with
  | [] => []
  | a::as => gapWords m (p++[a]) as

private lemma gapWords_eq (m : ℕ) (p s : Word) :
    gapWords m p s = (List.permutations'Aux m s).map (p++·) := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => simp [gapWords,List.permutations'Aux,ih,List.map_map,List.append_assoc,Function.comp_def]

private lemma mem_gaps (m : ℕ) (p s w : Word) :
    w ∈ gapWords m p s → ∃ q r, p++s=q++r ∧ w=q++m::r := by
  induction s generalizing p with
  | nil => simp [gapWords]; intro e; exact ⟨p,[],by simp,e⟩
  | cons x s ih =>
    simp only [gapWords,List.mem_cons]
    rintro (e | h)
    · exact ⟨p,x::s,rfl,e⟩
    · obtain ⟨q,r,h1,h2⟩ := ih (p++[x]) h
      exact ⟨q,r,by simpa [List.append_assoc] using h1,h2⟩

private def isGood (w : Word) : Bool := decide (Good w)

private def level (n : ℕ) : List Word := (List.range n).reverse.permutations'.filter isGood

private lemma level_mem {n : ℕ} {w : Word} : w ∈ level n ↔ (w ~ List.range n) ∧ Good w := by
  simp only [level,List.mem_filter,List.mem_permutations',isGood,decide_eq_true_eq]
  exact and_congr_left' ⟨fun h => h.trans (List.reverse_perm _),fun h => h.trans (List.reverse_perm _).symm⟩

private lemma level_nodup (n : ℕ) : (level n).Nodup := by
  apply List.Nodup.filter
  apply (List.permutations_perm_permutations' _).nodup_iff.mp
  exact List.nodup_permutations _ (List.nodup_reverse.mpr List.nodup_range)

private lemma level_succ (n : ℕ) :
    level (n+1) = (level n).flatMap (fun w => (gapWords n [] w).filter isGood) := by
  simp only [level,List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.permutations',List.filter_flatMap]
  simp only [gapWords_eq,List.nil_append,List.map_id']
  set L := (List.range n).reverse.permutations'
  have drop_bad : ∀ w∈L, ¬ Good w → (List.permutations'Aux n w).filter isGood = [] := by
    intro w hw hg
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    obtain ⟨haw,hag⟩ := List.mem_filter.mp ha
    have hab : a ∈ gapWords n [] w := by simpa [gapWords_eq] using haw
    obtain ⟨q,r,e,e'⟩ := mem_gaps n [] w a hab
    have hlt : ∀ x ∈ q++r, x < n := by
      intro x hx
      rw [←e,List.nil_append] at hx
      exact List.mem_range.mp (List.mem_reverse.mp ((List.mem_permutations'.mp hw).mem_iff.mp hx))
    have ga : Good (q++n::r) := by simpa [e',isGood] using hag
    have pb := (good_site q r n (fun x hx => hlt x (List.mem_append_left _ hx))
      (fun x hx => hlt x (List.mem_append_right _ hx))).mp ga
    exact hg (by simpa [←e] using pb.1)
  clear_value L
  induction L with
  | nil => rfl
  | cons w L ih =>
    have hlt := ih (fun v hv => drop_bad v (List.mem_cons_of_mem _ hv))
    by_cases hg : Good w
    · simp [isGood,hg,hlt]
    · simp [isGood,hg,hlt,drop_bad w (by simp) hg]

section Weights
variable {R : Type*} [CommRing R]

private def wt (u v : R) (w : Word) : R :=
    u^((labels w).count true)*v^((labels w).count false)

private def geo (u : R) (n : ℕ) : R := ∑ i ∈ Finset.range n, u^(i+1)

private lemma geo_zero (u : R) : geo u 0=0 := by simp [geo]

private lemma geo_succ (u : R) (n : ℕ) : geo u (n+1)=geo u n+u^(n+1) := by
  simp [geo,Finset.sum_range_succ]

private lemma geo_succ' (u : R) (n : ℕ) : geo u (n+1)=u+u*geo u n := by
  rw [geo,Finset.sum_range_succ',pow_one,add_comm,geo,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by rw [pow_succ'])

private lemma geom_telescopes (u : R) (n : ℕ) : (1-u)*geo u n = u*(1-u^n) := by
  induction n with
  | zero => simp [geo_zero]
  | succ n ih => rw [geo_succ,mul_add,ih,pow_succ u n]; ring

private def later (u v : R) (k : ℕ) (l : List Bool) : R :=
  u^k*geo u (l.count true)+u^(k+l.count true+1)*geo v (l.count false)

private lemma later_true (u v : R) (k : ℕ) (l : List Bool) :
    later u v k (true::l)=u^(k+1)+later u v (k+1) l := by
  simp [later,geo_succ',pow_succ,show k+(l.count true+1)+1=(k+1)+l.count true+1 by omega]
  ring

private lemma later_false (u v : R) (k : ℕ) (l : List Bool) :
    later u v k (false::l)=u^(k+l.count true+1)*v^(l.count false+1)+later u v k l := by
  simp [later,geo_succ,mul_add,add_assoc,add_comm,add_left_comm]

private lemma false_filtered (l : List Bool) : (l.filter id).count false=0 := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [ih]

private lemma tag_ok {p s : Word} (hn : p≠[]) :
    match tag p s with
    | none => ¬(Quiet p ∧ (Asc p s ∨ Before s p))
    | some true => Quiet p ∧ Asc p s
    | some false => Quiet p ∧ Before s p := by
  by_cases hq : Quiet p <;> by_cases ha : Asc p s <;> by_cases hs : Before s p <;>
    simp [tag,hn,hq,ha,hs]

private lemma weight_head (u v : R) (p s : Word) (m : ℕ) (hn : p≠[])
    (hm : ∀ x ∈ p++s, x < m) (hg : Good (p++s)) (l : List Bool)
    (el : afterLabels p s=(tag p s).toList++l) :
    (([p++m::s].filter isGood).map (wt u v)).sum +
      later u v ((beforeLabels [] p s).count true+((tag p s).toList).count true) l =
      later u v ((beforeLabels [] p s).count true) ((tag p s).toList++l) := by
  have hp : ∀ x ∈ p, x < m := fun x hx => hm x (List.mem_append_left _ hx)
  have hs : ∀ x ∈ s, x < m := fun x hx => hm x (List.mem_append_right _ hx)
  have ho := tag_ok (s:=s) hn
  cases ht : tag p s with
  | none =>
    rw [ht] at ho
    have no : ¬ Good (p++m::s) := fun h => ho ((good_site p s m hp hs).mp h).2
    simp [isGood,no]
  | some b =>
    cases b
    · rw [ht] at ho
      have yes : Good (p++m::s) := (good_site p s m hp hs).mpr ⟨hg,ho.1,Or.inr ho.2⟩
      have e := labels_skew p s m ho.1 hn ho.2 hp hs
      rw [ht] at el
      simp at el ⊢
      rw [later_false]
      simp [isGood,yes,wt,e,el,List.count_append,
        List.count_filter (p:=id) (a:=true) rfl,false_filtered]
      ring
    · rw [ht] at ho
      have yes : Good (p++m::s) := (good_site p s m hp hs).mpr ⟨hg,ho.1,Or.inl ho.2⟩
      simp only [Option.toList_some,List.singleton_append,List.count_singleton,beq_self_eq_true,if_true]
      rw [later_true]
      simp [isGood,yes,wt,labels_rise p s m ho.1 ho.2 hp hs,List.count_append,
        List.count_filter (p:=id) (a:=true) rfl,false_filtered]

private lemma gap_weight (u v : R) (p s : Word) (m : ℕ) (hn : p≠[])
    (hm : ∀ x ∈ p++s, x < m) (hg : Good (p++s)) :
    (((gapWords m p s).filter isGood).map (wt u v)).sum =
      later u v ((beforeLabels [] p s).count true) (afterLabels p s) := by
  induction s generalizing p with
  | nil =>
    have h := weight_head u v p [] m hn hm hg [] (by simp [afterLabels])
    simpa [gapWords,afterLabels,later,geo_zero] using h
  | cons x xs ih =>
    have he : (p++[x])++xs=p++x::xs := by simp [List.append_assoc]
    have ht := ih (p++[x]) (by simp) (he ▸ hm) (he ▸ hg)
    rw [before_snoc,List.count_append] at ht
    have hw := weight_head u v p (x::xs) m hn hm hg (afterLabels (p++[x]) xs) rfl
    change ((([p++m::x::xs]++gapWords m (p++[x]) xs).filter isGood).map (wt u v)).sum = _
    rw [List.filter_append,List.map_append,List.sum_append,ht,afterLabels]
    exact hw

private lemma parent_weight (u v : R) (w : Word) (m : ℕ)
    (hm : ∀ x ∈ w, x < m) (hg : Good w) :
    (((gapWords m [] w).filter isGood).map (wt u v)).sum =
      v * wt u v w + later u v 0 (labels w) := by
  have go : Good (m::w) := (good_site [] w m (by simp) hm).mpr (by simpa [Quiet,trace,Before] using hg)
  have head : wt u v (m::w) = v * wt u v w := by
    simp [wt,labels_front _ _ hm,pow_succ]
    ring
  cases w with
  | nil => simp [gapWords,isGood,go,head,later,geo_zero,afterLabels,tag]
  | cons a w =>
    have eq : labels (a::w) = afterLabels [a] w := rfl
    have hs := gap_weight u v [a] w m (by simp) hm hg
    have he : beforeLabels [] [a] w = [] := rfl
    rw [he] at hs
    simp only [gapWords,List.nil_append,List.filter_cons,isGood,decide_eq_true go,if_true,List.map_cons,List.sum_cons,head]
    rw [hs,eq]
    rfl

private lemma weighted_mul (u v : R) (w : Word) (m : ℕ)
    (hm : ∀ x ∈ w, x < m) (hg : Good w) :
    (1-u)*(1-v)*(((gapWords m [] w).filter isGood).map (wt u v)).sum =
      ((1-u)*(1-v)*v-(1-u)*u*v)*wt u v w + u*(1-v) +
        u*((1-u)*v-(1-v))*u^((labels w).count true) := by
  rw [parent_weight u v w m hm hg,later,wt]
  simp only [pow_zero,one_mul]
  linear_combination
    (1-v)*geom_telescopes u ((labels w).count true) +
    (1-u)*u^((labels w).count true+1)*geom_telescopes v ((labels w).count false)

end Weights

open PowerSeries

private abbrev PS := PowerSeries ℤ

private noncomputable def cat : PS := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

private lemma cat_coeff (n : ℕ) : coeff n cat = (catalan n : ℤ) := by simp [cat,coeff_map]
private lemma cat_const : constantCoeff cat=1 := by simp [← coeff_zero_eq_constantCoeff_apply,cat_coeff]
private lemma cat_eq : cat^2*X+1=cat := by
  simpa only [cat,map_add,map_mul,map_pow,map_one,map_X] using
    congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one

private noncomputable def g : PS := (invOneSubPow ℤ 1).val
private noncomputable def y : PS := X*g
private lemma g_eq : (1-X)*g=1 := by
  simpa only [g,pow_one,invOneSubPow_inv_eq_one_sub_pow] using (invOneSubPow ℤ 1).inv_val
private lemma y_eq : (1-X)*y=X := by unfold y; linear_combination X*g_eq
private lemma g_pow (n : ℕ) : g^(n+1) = PowerSeries.mk (fun k => ((n+k).choose n : ℤ)) := by
  rw [← invOneSubPow_val_succ_eq_mk_add_choose]
  unfold g
  simp only [invOneSubPow_eq_inv_one_sub_pow,pow_one,Units.val_pow_eq_pow_val]

private lemma y_sub : HasSubst y := HasSubst.of_constantCoeff_zero' (by simp [y])
private noncomputable def subY : PS →ₐ[ℤ] PS := substAlgHom y_sub
private lemma subY_X : subY X=y := substAlgHom_X y_sub

private noncomputable def v : PS := subY cat
private noncomputable def d : PS := y*v
private noncomputable def u : PS := 1+d

private lemma v_eq : v^2*y+1=v := by
  simpa only [v,map_add,map_mul,map_pow,map_one,subY_X] using congrArg subY cat_eq
private lemma v_inv : v*(1-d)=1 := by unfold d; linear_combination -v_eq
private lemma d_eq : (1-X)*d=X*v := by unfold d; linear_combination v*y_eq

private lemma v_ne_one : 1-v≠0 := by
  intro h
  have hv : v=1 := (sub_eq_zero.mp h).symm
  have hy : y=0 := by simpa [hv] using v_eq
  have hx : (X:PS)=0 := by simpa [hy] using y_eq.symm
  exact X_ne_zero hx

private lemma kernel_relation : (1-v)*(1-X*v)+X*u*v=0 := by
  have h : 1-v = -d*v := by linear_combination -v_inv
  rw [h]
  unfold u
  linear_combination (-v)*d_eq+(-X*v)*v_inv

private lemma stop_weight (w : Word) (m : ℕ) (hm : ∀ x ∈ w, x < m) (hg : Good w) :
    X*(1-u)*(((gapWords m [] w).filter isGood).map (wt u v)).sum =
    (1-u)*wt u v w+X*u := by
  have hv : (1-u)*v=1-v := by unfold u; linear_combination v_inv
  have h := weighted_mul u v w m hm hg
  simp only [hv,sub_self,mul_zero,zero_mul,add_zero] at h
  apply mul_left_cancel₀ v_ne_one
  linear_combination X*h-((1-u)*wt u v w)*kernel_relation

private noncomputable def W (n : ℕ) : PS := ((level n).map (wt u v)).sum

private lemma level_empty : level 0=[[]] := by
  have hg : Good [] := by simp [Good,SortedByStack,sort231.eq_1,sort21.eq_1]
  simp [level,isGood,hg,List.permutations']

private lemma W_zero : W 0=1 := by simp [W,level_empty,wt,afterLabels,tag]

private lemma sum_flat {α β : Type*} (l : List α) (f : α → List β) (g : β → PS) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l <;> simp [*]

private lemma W_succ (n : ℕ) : X*(1-u)*W (n+1)=(1-u)*W n+X*u*((level n).length:PS) := by
  rw [W,level_succ,sum_flat,←List.sum_map_mul_left]
  have h : ((level n).map fun w => X*(1-u)*(((gapWords n [] w).filter isGood).map (wt u v)).sum) =
      (level n).map fun w => (1-u)*wt u v w+X*u := by
    apply List.map_congr_left
    intro w hw
    have hp := level_mem.mp hw
    exact stop_weight w n (fun x hx => List.mem_range.mp (hp.1.mem_iff.mp hx)) hp.2
  rw [h,List.sum_map_add,List.sum_map_mul_left]
  congr 1
  have e : ((level n).map (fun _ => X*u)).sum = (level n).length • (X*u) := by simp [List.map_const']
  rw [e,nsmul_eq_mul,mul_comm]

private noncomputable def initialCount (N : ℕ) : PS :=
    ∑ n ∈ Finset.range N, C ((level n).length : ℤ)*X^n

private noncomputable def A : PS := PowerSeries.mk (fun n => ((level n).length : ℤ))

private lemma trunc_eq (N : ℕ) :
    (1-u)*X^N*W N = (1-u) + X*u*initialCount N := by
  induction N with
  | zero => simp [W_zero,initialCount]
  | succ N ih =>
    rw [show initialCount (N+1)= initialCount N+C ((level N).length:ℤ)*X^N by
      simp only [initialCount,Finset.sum_range_succ]]
    simp only [pow_succ,map_natCast]
    linear_combination X^N * W_succ N + ih

private lemma initial_coeff (N i : ℕ) (h : i < N) : coeff i (initialCount N)=coeff i A := by
  classical
  rw [initialCount,map_sum]
  simp only [coeff_C_mul_X_pow,A,coeff_mk]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp [h]

private lemma coeff_mul_eq (n : ℕ) (f g h : PS) (he : ∀ i ≤ n, coeff i g=coeff i h) :
    coeff n (f*g)=coeff n (f*h) := by
  simp only [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i _
  rw [he _ (Nat.sub_le ..)]

private lemma A_eq : X*u*A=d := by
  have e : (1-u)+X*u*A=0 := by
    ext i
    have er := congrArg (coeff i) (trunc_eq (i+1))
    rw [show (1-u)*X^(i+1)*W (i+1)=X^(i+1)*((1-u)*W (i+1)) by ring,
      coeff_X_pow_mul',if_neg (by omega),map_add,
      coeff_mul_eq i _ _ _ (fun j hj => initial_coeff _ _ (by omega))] at er
    simpa only [map_add,map_zero] using er.symm
  unfold u at e ⊢
  linear_combination e

private noncomputable def fineSeries : PS :=
  cat * invOfUnit (1+X*cat) (1:ℤˣ)

private lemma fine_factor : (1+X*cat)*fineSeries=cat := by
  unfold fineSeries
  have e := mul_invOfUnit (1+X*cat) (1:ℤˣ) (by simp)
  linear_combination cat*e

private lemma fine_gf : (2+X)*fineSeries=cat+1 := by
  have hne : (1+X*cat : PS) ≠ 0 := by
    intro h
    have e := congrArg (constantCoeff : PS →+* ℤ) h
    simp at e
  apply mul_left_cancel₀ hne
  linear_combination (2+X)*fine_factor-cat_eq

private lemma cat_step (n : ℕ) : catalan n ≤ catalan (n+1) := by
  rw [catalan_succ']
  have h := Finset.single_le_sum (f := fun p : ℕ × ℕ => catalan p.1*catalan p.2)
    (fun _ _ => Nat.zero_le _) (show (0,n) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)
  simpa using h

private lemma fine_small (n : ℕ) : fine n ≤ catalan n := by
  cases n with
  | zero => simp [fine]
  | succ n => rw [fine]; omega

private lemma fine_coeff (n : ℕ) : coeff n fineSeries=(fine n : ℤ) := by
  induction n with
  | zero => simp [fine,fineSeries,coeff_zero_eq_constantCoeff_apply,cat_const,constantCoeff_invOfUnit]
  | succ n ih =>
    have h := congrArg (coeff (n+1)) fine_gf
    rw [add_mul,map_add,map_add,coeff_succ_X_mul,cat_coeff,coeff_one,if_neg (by omega),add_zero,ih] at h
    have e : (2:PS)=PowerSeries.C (2:ℤ) := by simp
    rw [e,coeff_C_mul] at h
    have le := (fine_small n).trans (cat_step n)
    rw [fine]
    omega

private lemma B_relation : X*u*(g*(subY fineSeries))=d := by
  have h := congrArg subY fine_factor
  rw [map_mul,map_add,map_one,map_mul,subY_X] at h
  change (1+d)*subY fineSeries = v at h
  unfold u
  calc
    X*(1+d)*(g*subY fineSeries) = (X*g)*((1+d)*subY fineSeries) := by ring
    _ = d := by rw [h]; rfl

private lemma weight_A : A = g*(subY fineSeries) := by
  have hn : u≠0 := by
    intro h
    have t := congrArg (constantCoeff : PS →+* ℤ) h
    simp [u,d,y] at t
  exact mul_left_cancel₀ (mul_ne_zero X_ne_zero hn) (A_eq.trans B_relation.symm)

private noncomputable def firstTerms (f : PS) (N : ℕ) : PS :=
    ∑ i ∈ Finset.range N, C (coeff i f)*X^i

private lemma firstTerms_coeff (f : PS) {N i : ℕ} (h : i < N) :
    coeff i (firstTerms f N)=coeff i f := by
  rw [firstTerms,map_sum]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp [h]

private lemma subst_congr_low (f h : PS) (n : ℕ) (he : ∀ i ≤ n, coeff i f=coeff i h) :
    coeff n (subY f) = coeff n (subY h) := by
  rw [subY,coe_substAlgHom,coeff_subst' y_sub,coeff_subst' y_sub]
  apply finsum_congr
  intro i
  by_cases hi : i ≤ n
  · rw [he i hi]
  · simp [y,mul_pow,coeff_X_pow_mul',hi]

private lemma subst_first (f : PS) (N : ℕ) : subY (firstTerms f N) =
      ∑ i ∈ Finset.range N, C (coeff i f)*y^i := by
  simp only [firstTerms,map_sum,map_mul,map_pow,subY_X]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  exact subY.commutes (coeff i f)

private lemma binom_transform (n : ℕ) : coeff n (g*(subY fineSeries))=(a n : ℤ) := by
  rw [coeff_mul_eq n g _ (subY (firstTerms fineSeries (n+1)))
    (fun i hi => subst_congr_low _ _ _ (fun j hj => (firstTerms_coeff _ (by omega)).symm)),
    subst_first,Finset.mul_sum,map_sum]
  have e (i : ℕ) : g*(C (fine i:ℤ)*y^i) = C (fine i:ℤ)*(X^i*g^(i+1)) := by
    unfold y
    rw [mul_pow,pow_succ g]
    ring
  simp only [e,coeff_C_mul,coeff_X_pow_mul',g_pow,coeff_mk,fine_coeff,a,Nat.cast_sum,Nat.cast_mul]
  rw [← Finset.sum_range_reflect (fun i => (fine i : ℤ) *
      if i ≤ n then (((i+(n-i)).choose i):ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤ n := by simpa using Finset.mem_range.mp hi
  rw [show n+1-1-i=n-i by omega,if_pos (Nat.sub_le _ _),
    show n-i+(n-(n-i))=n by omega,Nat.choose_symm hi',mul_comm]

private lemma level_count (n : ℕ) : (level n).length = a n := by
  have e := congrArg (coeff n) weight_A
  simpa [A,binom_transform] using e

private def word {n : ℕ} (σ : Equiv.Perm (Fin n)) : Word := List.ofFn (fun i => (σ i : ℕ))

private lemma word_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : word σ ~ List.range n := by
  apply (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr
  · intro x
    simp only [word,List.mem_ofFn,List.mem_range]
    constructor
    · rintro ⟨i,rfl⟩; exact (σ i).isLt
    · intro h
      use σ.symm ⟨x,h⟩
      simp
  · exact List.nodup_ofFn.mpr (fun _ _ h => σ.injective (Fin.ext h))

private lemma words_surj {n : ℕ} {w : Word} (hw : w ~ List.range n) : ∃ σ : Equiv.Perm (Fin n), word σ=w := by
  have hl : w.length=n := by simpa using hw.length_eq
  subst n
  let f : Fin w.length → Fin w.length := fun i =>
    ⟨w[i],List.mem_range.mp (hw.mem_iff.mp (List.getElem_mem i.isLt))⟩
  have e : List.ofFn (fun i => (f i : ℕ))=w := List.ofFn_getElem
  have hd : (List.ofFn (fun i => (f i : ℕ))).Nodup := by rw [e]; exact hw.nodup_iff.mpr List.nodup_range
  have hfi : Function.Injective f := fun _ _ h => (List.nodup_ofFn.mp hd) (congrArg Fin.val h)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfi),e⟩

private lemma sorting_good {n : ℕ} {w : Word} (hw : w ~ List.range n) :
    sort21 (sort231 w []) [] = List.range n ↔ Good w := by
  constructor
  · intro h
    unfold Good SortedByStack
    rw [h]
    exact List.pairwise_lt_range
  · intro h
    have hp : sort21 (sort231 w []) [] ~ List.range n := by
      simpa only [List.append_nil] using ((sort21_perm _ []).trans (by
        simpa only [List.append_nil] using (sc_perm w []).trans (by simpa using hw)))
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => by omega) h List.pairwise_lt_range hp

private theorem exact_count (n : ℕ) : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
       sort21 (sort231 (List.ofFn fun i => (σ i : ℕ)) []) [] = List.range n).card = a n := by
  rw [←level_count n,←List.toFinset_card_of_nodup (level_nodup n)]
  apply Finset.card_bij (fun σ _ => word σ)
  · intro σ h
    have hq := (Finset.mem_filter.mp h).2
    exact List.mem_toFinset.mpr (level_mem.mpr ⟨word_perm σ,(sorting_good (word_perm σ)).mp hq⟩)
  · intro σ _ τ _ h
    apply Equiv.Perm.ext
    intro i
    exact Fin.ext (congrFun (List.ofFn_inj.mp h) i)
  · intro w hw
    obtain ⟨hp,hg⟩ := level_mem.mp (List.mem_toFinset.mp hw)
    obtain ⟨σ,rfl⟩ := words_surj hp
    refine ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sorting_good (word_perm σ)).mpr hg⟩,rfl⟩

end OMA.Sorting231

open OMA.Sorting231 in
/-- Enumeration of permutations sortable by the two stacks. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a033321.main := exact_count
