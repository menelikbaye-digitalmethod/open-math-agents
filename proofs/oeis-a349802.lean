import OMAStatements.S_oeis_a349802

namespace WordFactorization

/-
The lexicographic lemmas through wittSuffixLyndon_append are adapted from
Meta Platforms, Inc. and affiliates, MathlibExt/Algebra/Lie/WittMultigradedDimension.lean,
commit 64e9ac499f3a322085b1f664ebe1154dbd624281 of facebookresearch/atlas-lean.
Copyright (c) Meta Platforms, Inc. and affiliates. Apache License, Version 2.0.
-/
def RotationLyndon {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ i : ℕ, 0 < i → i < w.length → w < w.rotate i

theorem wittAppend_left_lt_iff {α : Type*} [LinearOrder α]
    (s a b : List α) : s ++ a < s ++ b ↔ a < b := by
  induction s with
  | nil => simp
  | cons x s ih =>
      change List.Lex (· < ·) (x :: (s ++ a)) (x :: (s ++ b)) ↔ a < b
      rw [List.lex_cons_iff]
      exact ih

theorem wittAppend_right_lt_of_length_eq {α : Type*} [LinearOrder α]
    {a b : List α} (h : a < b) (hlen : a.length = b.length) (c : List α) :
    a ++ c < b ++ c := by
  change List.Lex (· < ·) a b at h
  change List.Lex (· < ·) (a ++ c) (b ++ c)
  induction h with
  | nil => simp at hlen
  | rel hab => exact .rel hab
  | cons h ih => exact .cons (ih (Nat.succ.inj hlen))

theorem wittAppend_lt_of_lt_of_not_prefix {α : Type*} [LinearOrder α]
    {a b : List α} (h : a < b) (hp : ¬a <+: b) (c : List α) : a ++ c < b := by
  change List.Lex (· < ·) a b at h
  change List.Lex (· < ·) (a ++ c) b
  induction h with
  | @nil x l => exact (hp ⟨x :: l, rfl⟩).elim
  | rel hab => exact .rel hab
  | @cons x l₁ l₂ h ih =>
      apply List.Lex.cons
      apply ih
      intro hpre
      obtain ⟨t, ht⟩ := hpre
      exact hp ⟨t, by simp [ht]⟩

theorem wittLe_append_self {α : Type*} [LinearOrder α] (a c : List α) :
    a ≤ a ++ c := by
  cases c with
  | nil => simp
  | cons x c =>
      apply le_of_lt
      change List.Lex (· < ·) a (a ++ x :: c)
      induction a with
      | nil => exact .nil
      | cons y a ih => exact .cons ih

theorem wittAppend_lt_right_imp_left_lt {α : Type*} [LinearOrder α]
    {a b : List α} (h : a ++ b < b) : a < b := by
  by_contra hab
  have hba : b ≤ a := le_of_not_gt hab
  rcases hba.eq_or_lt with hba | hba
  · subst b
    exact (not_lt_of_ge (wittLe_append_self a a)) h
  · by_cases hp : b <+: a
    · obtain ⟨t, ht⟩ := hp
      have hbpre : b <+: a ++ b := by
        exact ⟨t ++ b, by simpa [List.append_assoc] using congr_arg (fun z => z ++ b) ht⟩
      obtain ⟨z, hz⟩ := hbpre
      have hble : b ≤ a ++ b := by rw [← hz]; exact wittLe_append_self b z
      exact (not_lt_of_ge hble) h
    · have hlt : b ++ b < a := wittAppend_lt_of_lt_of_not_prefix hba hp b
      have hcycle : b ++ b < b :=
        (hlt.trans_le (wittLe_append_self a b)).trans h
      exact (not_lt_of_ge (wittLe_append_self b b)) hcycle

def WittSuffixLyndon {α : Type*} [LinearOrder α] (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u v, u ≠ [] → v ≠ [] → w = u ++ v → w < v

theorem wittLyndon_iff_suffix {α : Type*} [LinearOrder α] (w : List α) :
    RotationLyndon w ↔ WittSuffixLyndon w := by
  constructor
  · rintro ⟨hwne, hrot⟩
    refine ⟨hwne, ?_⟩
    intro u v hune hvne hw
    subst w
    have hu0 : 0 < u.length := List.length_pos_of_ne_nil hune
    have hv0 : 0 < v.length := List.length_pos_of_ne_nil hvne
    have hlen : u.length < (u ++ v).length := by
      rw [List.length_append]
      exact Nat.lt_add_of_pos_right hv0
    have h₁ := hrot u.length hu0 hlen
    rw [List.rotate_append_length_eq] at h₁
    by_contra huv
    have hvw : v < u ++ v := lt_of_le_of_ne (le_of_not_gt huv) (by
      intro h
      have := congr_arg List.length h
      simp only [List.length_append] at this
      omega)
    by_cases hp : v <+: u ++ v
    · obtain ⟨t, ht⟩ := hp
      have htlen : t.length = u.length := by
        have := congr_arg List.length ht
        simp at this ⊢
        omega
      have htu : t < u := by
        rw [← ht, wittAppend_left_lt_iff] at h₁
        exact h₁
      have htuv : t ++ v < u ++ v := wittAppend_right_lt_of_length_eq htu htlen v
      have h₂ := hrot v.length hv0 (by simp; omega)
      rw [← ht, List.rotate_append_length_eq] at h₂
      rw [← ht] at htuv
      exact lt_asymm h₂ htuv
    · have hvrot : v ++ u < u ++ v := wittAppend_lt_of_lt_of_not_prefix hvw hp u
      exact lt_asymm h₁ hvrot
  · rintro ⟨hwne, hsuffix⟩
    refine ⟨hwne, ?_⟩
    intro k hk0 hk
    let u := w.take k
    let v := w.drop k
    have hune : u ≠ [] := by
      apply List.ne_nil_of_length_pos
      simp [u]
      omega
    have hvne : v ≠ [] := by
      apply List.ne_nil_of_length_pos
      simp [v]
      omega
    have hw : w = u ++ v := (List.take_append_drop k w).symm
    have hwv : w < v := hsuffix u v hune hvne hw
    rw [List.rotate_eq_drop_append_take hk.le]
    change w < v ++ u
    change List.Lex (· < ·) w (v ++ u)
    exact List.Lex.append_right (· < ·) u hwv

theorem wittSuffixLyndon_singleton {α : Type*} [LinearOrder α] (a : α) :
    WittSuffixLyndon [a] := by
  refine ⟨by simp, ?_⟩
  intro u v hu hv h
  have hu0 := List.length_pos_of_ne_nil hu
  have hv0 := List.length_pos_of_ne_nil hv
  have := congr_arg List.length h
  simp only [List.length_cons, List.length_nil, List.length_append] at this
  omega

theorem wittAppend_lt_right_of_lyndon_lt {α : Type*} [LinearOrder α]
    {u v : List α} (hu : u ≠ []) (hv : WittSuffixLyndon v) (huv : u < v) :
    u ++ v < v := by
  by_cases hp : u <+: v
  · obtain ⟨t, ht⟩ := hp
    have htne : t ≠ [] := by
      intro ht0
      subst t
      simp only [List.append_nil] at ht
      subst v
      exact lt_irrefl u huv
    have hvt : v < t := hv.2 u t hu htne ht.symm
    rw [← ht, wittAppend_left_lt_iff]
    rw [← ht] at hvt
    exact hvt
  · exact wittAppend_lt_of_lt_of_not_prefix huv hp v

theorem wittSuffixLyndon_append {α : Type*} [LinearOrder α]
    {u v : List α} (hu : WittSuffixLyndon u) (hv : WittSuffixLyndon v) (huv : u < v) :
    WittSuffixLyndon (u ++ v) := by
  have huv_v : u ++ v < v := wittAppend_lt_right_of_lyndon_lt hu.1 hv huv
  refine ⟨by simp [hu.1], ?_⟩
  intro a s hane hsne heq
  rcases List.append_eq_append_iff.mp heq with h | h
  · obtain ⟨x, ha, hvx⟩ := h
    by_cases hx : x = []
    · subst x
      simp only [List.nil_append] at hvx
      subst s
      exact huv_v
    · exact huv_v.trans (hv.2 x s hx hsne hvx)
  · obtain ⟨x, hua, hsx⟩ := h
    by_cases hx : x = []
    · subst x
      simp only [List.nil_append] at hsx
      subst s
      exact huv_v
    · have hux : u < x := hu.2 a x hane hx hua
      have hnpre : ¬u <+: x := by
        intro hp
        obtain ⟨z, hz⟩ := hp
        have hlen₁ := congr_arg List.length hua
        have hlen₂ := congr_arg List.length hz
        simp only [List.length_append] at hlen₁ hlen₂
        have ha0 := List.length_pos_of_ne_nil hane
        omega
      have hlt : u ++ v < x := wittAppend_lt_of_lt_of_not_prefix hux hnpre v
      have hlt' : u ++ v < x ++ v := by
        change List.Lex (· < ·) (u ++ v) (x ++ v)
        exact List.Lex.append_right (· < ·) v hlt
      simpa [hsx] using hlt'


end WordFactorization

namespace WordFactorization

variable {α : Type*} [LinearOrder α]

def Normal (fs : List (List α)) : Prop :=
  (∀ u ∈ fs, WittSuffixLyndon u) ∧ fs.Pairwise (· ≥ ·)

theorem insert_normal {u : List α} (hu : WittSuffixLyndon u)
    (fs : List (List α)) (hs : Normal fs) :
    ∃ gs, Normal gs ∧ gs.flatten = u ++ fs.flatten := by
  induction fs generalizing u with
  | nil => exact ⟨[u], by simpa [Normal] using hu, by simp⟩
  | cons v vs ih =>
    obtain ⟨hL,hP⟩ := hs
    have hv : WittSuffixLyndon v := hL v (by simp)
    have hp := List.pairwise_cons.mp hP
    have ht : Normal vs := ⟨fun b hb => hL b (by simp [hb]), hp.2⟩
    by_cases huv : u < v
    · obtain ⟨gs, hg, he⟩ := ih (wittSuffixLyndon_append hu hv huv) ht
      exact ⟨gs, hg, by simpa [List.append_assoc] using he⟩
    · refine ⟨u :: v :: vs, ⟨?_, List.pairwise_cons.mpr ⟨?_,hP⟩⟩, rfl⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hu
        · exact hL b hb
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact le_of_not_gt huv
        · exact (hp.1 b hb).trans (le_of_not_gt huv)

theorem exists_normal (w : List α) : ∃ fs, Normal fs ∧ fs.flatten = w := by
  induction w with
  | nil => exact ⟨[], by simp [Normal], rfl⟩
  | cons a w ih =>
    obtain ⟨fs, hn, rfl⟩ := ih
    exact insert_normal (wittSuffixLyndon_singleton a) fs hn

theorem le_suffix_flatten (fs : List (List α)) (l : List α)
    (hl : ∀ u ∈ fs, l ≤ u ∧ WittSuffixLyndon u)
    (p t : List α) (ht : t ≠ []) (he : fs.flatten = p ++ t) : l ≤ t := by
  induction fs generalizing p t with
  | nil =>
    have := congrArg List.length he
    simp at this
    have := List.length_pos_of_ne_nil ht
    omega
  | cons u us ih =>
    change u ++ us.flatten = p ++ t at he
    rcases List.append_eq_append_iff.mp he with h | h
    · obtain ⟨r,hr,hrest⟩ := h
      exact ih (fun v hv => hl v (by simp [hv])) r t ht hrest
    · obtain ⟨r,hur,htr⟩ := h
      by_cases hr : r = []
      · subst r
        simp at htr
        exact ih (fun v hv => hl v (by simp [hv])) [] t ht (by simpa using htr.symm)
      · have hlu := hl u (by simp)
        have hur' : u ≤ r := by
          by_cases hp : p = []
          · simpa [hp] using le_of_eq hur
          · exact (hlu.2.2 p r hp hr hur).le
        rw [htr]
        exact (hlu.1.trans hur').trans (wittLe_append_self r _)

theorem last_minimum (fs : List (List α)) (u : List α) (hn : Normal (fs ++ [u]))
    {p t : List α} (ht : t ≠ []) (he : (fs ++ [u]).flatten = p ++ t) : u ≤ t := by
  apply le_suffix_flatten (fs ++ [u]) u _ p t ht he
  intro x hx
  refine ⟨?_,hn.1 x hx⟩
  rcases List.mem_append.mp hx with h | h
  · exact (List.pairwise_append.mp hn.2).2.2 x h u (by simp)
  · simpa using le_of_eq (List.mem_singleton.mp h).symm

theorem normal_injective (xs ys : List (List α)) (hx : Normal xs) (hy : Normal ys)
    (h : xs.flatten = ys.flatten) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hyne := (hy.1 y (by simp)).1
      simp [hyne] at h
  | append_singleton xs x ih =>
    have hxne := (hx.1 x (by simp)).1
    induction ys using List.reverseRecOn with
    | nil => simp [hxne] at h
    | append_singleton ys y _ =>
      have hyne := (hy.1 y (by simp)).1
      have hxy := last_minimum xs x hx hyne (by simpa using h)
      have hyx := last_minimum ys y hy hxne (by simpa using h.symm)
      obtain rfl := le_antisymm hxy hyx
      have he : xs.flatten = ys.flatten := by simpa using h
      have nhx : Normal xs := ⟨fun v hv => hx.1 v (by simp [hv]),
        (List.pairwise_append.mp hx.2).1⟩
      have nhy : Normal ys := ⟨fun v hv => hy.1 v (by simp [hv]),
        (List.pairwise_append.mp hy.2).1⟩
      exact congrArg (· ++ [x]) (ih ys nhx nhy he)

end WordFactorization

namespace WordFactorization

def zeros (n : ℕ) : List Bool := List.replicate n false

def pack : List ℕ → ℕ → List Bool
  | [], t => zeros t
  | r :: rs, t => zeros r ++ true :: pack rs t

def prependZero : List ℕ × ℕ → List ℕ × ℕ
  | ([], t) => ([], t+1)
  | (r :: rs, t) => ((r+1) :: rs, t)

def parse : List Bool → List ℕ × ℕ
  | [] => ([],0)
  | true :: w => let (rs,t) := parse w; (0 :: rs,t)
  | false :: w => prependZero (parse w)

theorem zeros_succ (n : ℕ) : zeros (n+1) = false :: zeros n := List.replicate_succ

theorem parse_zeros (n : ℕ) : parse (zeros n) = ([],n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [zeros_succ,parse,ih,prependZero]

theorem parse_block (r : ℕ) (w : List Bool) :
    parse (zeros r ++ true :: w) = (r :: (parse w).1,(parse w).2) := by
  induction r with
  | zero => simp [zeros,parse]
  | succ r ih => simp [zeros_succ,parse,ih,prependZero]

theorem parse_pack (rs : List ℕ) (t : ℕ) : parse (pack rs t) = (rs,t) := by
  induction rs with
  | nil => exact parse_zeros t
  | cons r rs ih => simp [pack,parse_block,ih]

theorem pack_parse (w : List Bool) : pack (parse w).1 (parse w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    obtain ⟨rs,t,h⟩ : ∃ rs t, parse w = (rs,t) := ⟨_,_,rfl⟩
    cases b <;> cases rs <;> simp [parse,h,prependZero,pack,zeros] at ih ⊢ <;>
      simp_all [List.replicate_succ]

theorem pack_append (rs ss : List ℕ) (t : ℕ) :
    pack (rs ++ ss) t = pack rs 0 ++ pack ss t := by
  induction rs with
  | nil => simp [pack,zeros]
  | cons r rs ih => simp [pack,ih,List.append_assoc]

theorem pack_length (rs : List ℕ) (t : ℕ) :
    (pack rs t).length = (rs.map Nat.succ).sum + t := by
  induction rs with
  | nil => simp [pack,zeros]
  | cons r rs ih => simp [pack,zeros,ih]; omega

theorem initial_pack (r : ℕ) (rs : List ℕ) (t : ℕ) :
    ((pack (r::rs) t).takeWhile (fun b => !b)).length = r := by
  induction r with
  | zero => simp [pack,zeros]
  | succ r ih => simpa [pack,zeros_succ] using congrArg Nat.succ ih

theorem deeper_lt {a b : ℕ} (h : a < b) (s t : List Bool) :
    zeros b ++ true :: t < zeros a ++ true :: s := by
  induction a generalizing b with
  | zero =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact List.Lex.rel (show false < true by decide)
  | succ a ih =>
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact List.Lex.cons (ih (by omega : a < b))

theorem singleton_min {w : List Bool} (hw : w ≠ []) : [false] ≤ w := by
  obtain ⟨b,s,rfl⟩ := List.exists_cons_of_ne_nil hw
  cases b
  · exact wittLe_append_self [false] s
  · exact (show [false] < true :: s from List.Lex.rel (by decide : false < true)).le

theorem pack_succ_tail (rs : List ℕ) (t : ℕ) :
    pack rs (t+1) = pack rs t ++ [false] := by
  induction rs with
  | nil => simp [pack,zeros,List.replicate_succ']
  | cons r rs ih => simpa [pack,List.append_assoc] using congrArg (zeros r ++ true :: ·) ih

theorem lyndon_blocks {w : List Bool} (h : WittSuffixLyndon w) :
    w = [false] ∨ ∃ r rs, w = pack (r :: rs) 0 ∧ ∀ a ∈ rs, a ≤ r := by
  obtain ⟨rs,t,he⟩ : ∃ rs t, parse w = (rs,t) := ⟨_,_,rfl⟩
  have hw := pack_parse w
  rw [he] at hw
  change pack rs t = w at hw
  by_cases ht : t = 0
  · subst t
    cases rs with
    | nil => exact (h.1 (by simpa [pack,zeros] using hw.symm)).elim
    | cons r rs =>
      right
      refine ⟨r,rs,hw.symm,?_⟩
      intro a ha
      obtain ⟨u,v,rfl⟩ := List.append_of_mem ha
      by_contra har
      have had : r < a := by omega
      have hsplit : w = pack (r :: u) 0 ++ pack (a :: v) 0 := by
        rw [← pack_append]
        exact hw.symm
      have hs := h.2 (pack (r::u) 0) (pack (a::v) 0) (by simp [pack]) (by simp [pack]) hsplit
      rw [← hw] at hs
      exact lt_asymm hs (deeper_lt had _ _)
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    have hend : w = pack rs t ++ [false] := hw.symm.trans (pack_succ_tail rs t)
    by_cases hp : pack rs t = []
    · exact Or.inl (by simpa [hp] using hend)
    · exact ((not_lt_of_ge (singleton_min h.1))
        (h.2 (pack rs t) [false] hp (by simp) hend)).elim

end WordFactorization

namespace WordFactorization

def CodeOK (k : ℕ) (rs : List ℕ) (t : ℕ) : Prop :=
  (rs = [] ∨ ∃ s, rs = k :: s ∧ ∀ a ∈ s, a ≤ k) ∧ (t = 0 ∨ k = 1)

def codeSet (k n : ℕ) : Set (List ℕ × ℕ) :=
  {p | CodeOK k p.1 p.2 ∧ (p.1.map Nat.succ).sum + p.2 = n}
def compSet (m n : ℕ) : Set (List ℕ) :=
  {c | c.sum = n ∧ ∀ i ∈ c, 0 < i ∧ i ≤ m}

end WordFactorization

namespace WordFactorization
open OMA.S_oeis_a349802

def enc (p : ℕ × List ℕ) := pack (p.1 :: p.2) 0
def grouped (ps : List (ℕ × List ℕ)) (t : ℕ) : List (List Bool) :=
  ps.map enc ++ List.replicate t [false]
def groupRuns (ps : List (ℕ × List ℕ)) : List ℕ := ps.flatMap fun p => p.1 :: p.2

theorem group_flat (ps : List (ℕ × List ℕ)) (t : ℕ) :
    (grouped ps t).flatten = pack (groupRuns ps) t := by
  induction ps with
  | nil => simp [grouped,groupRuns,pack,zeros]
  | cons p ps ih =>
    change enc p ++ (grouped ps t).flatten = pack ((p.1 :: p.2) ++ groupRuns ps) t
    rw [ih,pack_append]
    rfl

theorem enc_ne_small (p : ℕ × List ℕ) : enc p ≠ [false] := by
  intro h
  have he := congrArg parse h
  simp [enc,parse_pack,parse,prependZero] at he

theorem view_of_normal (fs : List (List Bool)) (hn : Normal fs) :
    ∃ ps t, fs = grouped ps t ∧ (∀ p ∈ ps, ∀ a ∈ p.2, a ≤ p.1) ∧
      ps.Pairwise (fun p q => p.1 ≤ q.1) := by
  induction fs with
  | nil => exact ⟨[],0,rfl,by simp,by simp⟩
  | cons x xs ih =>
    have hP := List.pairwise_cons.mp hn.2
    have ht : Normal xs := ⟨fun v hv => hn.1 v (by simp [hv]), hP.2⟩
    obtain ⟨ps,t,he,hb,hp⟩ := ih ht
    obtain hsmall | ⟨r,rs,hx,hb'⟩ := lyndon_blocks (hn.1 x (by simp))
    · subst x
      have hem : ps = [] := by
        cases ps with
        | nil => rfl
        | cons p ps =>
          have hmem : enc p ∈ xs := by simp [he,grouped]
          exact (enc_ne_small p (le_antisymm (hP.1 (enc p) hmem)
            (singleton_min ((ht.1 (enc p) hmem).1)))).elim
      subst ps
      exact ⟨[],t+1,by simp [he,grouped,List.replicate_succ],by simp,by simp⟩
    · refine ⟨(r,rs)::ps,t,?_,?_,List.pairwise_cons.mpr ⟨?_,hp⟩⟩
      · simp [hx,he,grouped,enc]
      · intro p hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hb'
        · exact hb p hm
      · intro p hm
        by_contra h
        have hlt : p.1 < r := by simpa using lt_of_not_ge h
        have hmem : enc p ∈ xs := he ▸ List.mem_append_left _ (List.mem_map.mpr ⟨p,hm,rfl⟩)
        have hle := hP.1 (enc p) hmem
        rw [hx] at hle
        exact (not_lt_of_ge hle) (deeper_lt hlt _ _)

theorem columns_iff_code (fs : List (List Bool)) (hn : Normal fs) (k : ℕ) :
    (∀ w ∈ fs, inColumn k w) ↔ CodeOK k (parse fs.flatten).1 (parse fs.flatten).2 := by
  obtain ⟨ps,t,rfl,hbound,hord⟩ := view_of_normal fs hn
  rw [group_flat,parse_pack]
  change (∀ w ∈ grouped ps t, inColumn k w) ↔ CodeOK k (groupRuns ps) t
  have hl (w : List Bool) (hw : w ∈ grouped ps t) :
      inColumn k w ↔ (w.takeWhile (fun b => !b)).length = k := by
    have hr := (wittLyndon_iff_suffix w).mpr (hn.1 w hw)
    exact ⟨fun h => h.2.1, fun h => ⟨hr.1,h,hr.2⟩⟩
  have hehead (p : ℕ × List ℕ) : ((enc p).takeWhile (fun b => !b)).length = p.1 :=
    initial_pack _ _ _
  have aux : (∀ w ∈ grouped ps t, inColumn k w) ↔
      (∀ p ∈ ps, p.1 = k) ∧ (t = 0 ∨ k = 1) := by
    constructor
    · intro h
      constructor
      · intro p hp
        have hm : enc p ∈ grouped ps t := List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
        exact (hehead p).symm.trans ((hl _ hm).mp (h _ hm))
      · by_cases hzero : t = 0
        · exact Or.inl hzero
        · have hm : [false] ∈ grouped ps t := by simp [grouped,hzero]
          exact Or.inr (by simpa using ((hl _ hm).mp (h _ hm)).symm)
    · rintro ⟨h,ht⟩ w hw
      apply (hl w hw).mpr
      rcases List.mem_append.mp hw with hm | hm
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
        exact (hehead p).trans (h p hp)
      · obtain ⟨htne,rfl⟩ := List.mem_replicate.mp hm
        exact (ht.resolve_left htne).symm
  rw [aux]
  unfold CodeOK
  apply and_congr_left
  intro ht
  cases ps with
  | nil => simp [groupRuns]
  | cons p ps =>
    change (∀ q ∈ p :: ps, q.1 = k) ↔
      (p.1 :: (p.2 ++ groupRuns ps) = [] ∨ ∃ s, p.1 :: (p.2 ++ groupRuns ps) = k :: s ∧ ∀ a ∈ s, a ≤ k)
    simp only [List.cons_ne_nil, false_or]
    constructor
    · intro h
      have hp := h p (by simp)
      refine ⟨p.2 ++ groupRuns ps,congrArg (· :: _) hp,?_⟩
      intro x hx
      rcases List.mem_append.mp hx with hs | hs
      · simpa [← hp] using hbound p (by simp) x hs
      · obtain ⟨q,hq,hx⟩ := List.mem_flatMap.mp hs
        have hk := h q (by simp [hq])
        rcases List.mem_cons.mp hx with rfl | hs
        · exact hk.le
        · simpa [← hk] using hbound q (by simp [hq]) x hs
    · rintro ⟨s,hsplit,h⟩ q hq
      obtain ⟨hp,rfl⟩ := List.cons.inj hsplit
      rcases List.mem_cons.mp hq with rfl | hs
      · exact hp
      · have hle := (List.pairwise_cons.mp hord).1 q hs
        have hm : q.1 ∈ p.2 ++ groupRuns ps :=
          List.mem_append_right _ (List.mem_flatMap.mpr ⟨q,hs,by simp⟩)
        exact le_antisymm (h q.1 hm) (hp ▸ hle)

end WordFactorization

namespace WordFactorization
open OMA.S_oeis_a349802

def columnSet (k n : ℕ) : Set (Multiset (List Bool)) :=
  {s | (s.map List.length).sum = n ∧ ∀ w ∈ s, inColumn k w}
theorem sorted_len (s : Multiset (List Bool)) :
    (s.sort (· ≥ ·)).flatten.length = (s.map List.length).sum := by
  rw [List.length_flatten]
  have e := congrArg (fun z : Multiset (List Bool) => (z.map List.length).sum)
    (Multiset.sort_eq s (· ≥ ·))
  simpa only [Multiset.map_coe,Multiset.sum_coe] using e

def canonCode {k n : ℕ} (s : columnSet k n) : codeSet k n := by
  let fs := s.val.sort (· ≥ ·)
  have hc : ∀ w ∈ fs, inColumn k w := fun w hw => s.2.2 w ((Multiset.mem_sort (· ≥ ·)).mp hw)
  have hn : Normal fs := ⟨fun w hw => (wittLyndon_iff_suffix _).1
    ⟨(hc w hw).1,(hc w hw).2.2⟩, Multiset.pairwise_sort ..⟩
  refine ⟨parse fs.flatten, (columns_iff_code fs hn k).mp hc, ?_⟩
  rw [← pack_length, pack_parse]
  exact (sorted_len s.val).trans s.2.1

theorem canonCode_bijective (k n : ℕ) : Function.Bijective (@canonCode k n) := by
  constructor
  · intro s t he
    let f := fun z : columnSet k n => z.val.sort (· ≥ ·)
    have hn (z : columnSet k n) : Normal (f z) := by
      refine ⟨?_,Multiset.pairwise_sort ..⟩
      intro w hw
      have h := z.2.2 w ((Multiset.mem_sort (· ≥ ·)).mp hw)
      exact (wittLyndon_iff_suffix _).1 ⟨h.1,h.2.2⟩
    have hc := congrArg Subtype.val he
    change parse (f s).flatten = parse (f t).flatten at hc
    have hflat := congrArg (fun z : List ℕ × ℕ => pack z.1 z.2) hc
    simp only [pack_parse] at hflat
    have hlist := normal_injective _ _ (hn s) (hn t) hflat
    apply Subtype.ext
    simpa [f] using congrArg (fun xs : List (List Bool) => (xs  : Multiset (List Bool))) hlist
  · rintro ⟨⟨rs,t⟩,hc,hn⟩
    obtain ⟨fs,hfs,hflat⟩ := exists_normal (pack rs t)
    have he : parse fs.flatten = (rs,t) := by rw [hflat,parse_pack]
    have hcc := (columns_iff_code fs hfs k).2 (by rwa [he])
    have sort_self : ((fs  : Multiset (List Bool)).sort (· ≥ ·)) = fs := by
      rw [Multiset.coe_sort]
      apply List.mergeSort_of_pairwise
      simpa using hfs.2
    have hlen : ((fs  : Multiset (List Bool)).map List.length).sum = n := by
      rw [← sorted_len,sort_self,hflat,pack_length]
      exact hn
    refine ⟨⟨(fs  : Multiset (List Bool)),hlen,?m⟩,?_⟩
    case m => simpa using hcc
    apply Subtype.ext
    change parse (((fs  : Multiset (List Bool)).sort (· ≥ ·)).flatten) = (rs,t)
    rwa [sort_self]

theorem euler_count_codes (k n : ℕ) : eulerCoeff k n = (codeSet k n).ncard :=
  Set.ncard_congr' (Equiv.ofBijective canonCode (canonCode_bijective k n))

end WordFactorization

namespace WordFactorization
open OMA.S_oeis_a349802

def emit (p : List ℕ × ℕ) := List.replicate p.2 1 ++ p.1.map Nat.succ
def splitOnes : List ℕ → List ℕ × ℕ
  | [] => ([],0)
  | a :: cs => if a = 1 then ((splitOnes cs).1,(splitOnes cs).2+1)
      else ((a :: cs).map Nat.pred,0)

theorem succ_pred_list {cs : List ℕ} (h : ∀ i ∈ cs, 0 < i) :
    (cs.map Nat.pred).map Nat.succ = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    simp [ih (fun i hi => h i (by simp [hi]))]
    omega

theorem emit_sum (p : List ℕ × ℕ) : (emit p).sum = (p.1.map Nat.succ).sum + p.2 := by
  simp [emit,Nat.add_comm]

theorem split_emit {rs : List ℕ} {t : ℕ} (h : CodeOK 1 rs t) :
    splitOnes (emit (rs,t)) = (rs,t) := by
  obtain ⟨h,_⟩ := h
  induction t with
  | zero =>
    rcases h with rfl | ⟨s,rfl,_⟩
    · rfl
    · simp [emit,splitOnes,Function.comp_def]
  | succ t ih =>
    change splitOnes (1 :: emit (rs,t)) = (rs,t+1)
    simp [splitOnes,ih]

theorem emit_split (cs : List ℕ) (h : ∀ i ∈ cs, 0 < i ∧ i ≤ 2) :
    emit (splitOnes cs) = cs ∧ CodeOK 1 (splitOnes cs).1 (splitOnes cs).2 := by
  induction cs with
  | nil => exact ⟨rfl,Or.inl rfl,Or.inr rfl⟩
  | cons c cs ih =>
    obtain ⟨he,hc⟩ := ih (fun i hi => h i (by simp [hi]))
    by_cases hc1 : c = 1
    · subst c
      simp only [splitOnes,if_true]
      refine ⟨?_,hc.1,Or.inr rfl⟩
      exact congrArg (1 :: ·) he
    · have hc2 : c = 2 := by have := h c (by simp); omega
      subst c
      simp only [splitOnes,show ¬(2 : ℕ) = 1 by decide,if_false]
      constructor
      · simpa [emit] using succ_pred_list (cs := 2::cs) (fun i hi => (h i hi).1)
      · refine ⟨Or.inr ⟨cs.map Nat.pred,rfl,?_⟩,Or.inr rfl⟩
        intro y hy
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
        have := h i (by simp [hi])
        change i - 1 ≤ 1
        omega

def oneEquiv (n : ℕ) : codeSet 1 n ≃ compSet 2 n where
  toFun p := ⟨emit p.val, (emit_sum _).trans p.2.2, by
    intro a ha
    rcases List.mem_append.mp ha with hr | hm
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hr
      decide
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
      refine ⟨Nat.succ_pos _,?_⟩
      rcases p.2.1.1 with he | ⟨s,he,hs⟩
      · simp [he] at hr
      · rw [he] at hr
        rcases List.mem_cons.mp hr with rfl | hr
        · decide
        · have := hs r hr; omega⟩
  invFun c := ⟨splitOnes c.val, (emit_split _ c.2.2).2, by
    rw [← emit_sum,(emit_split _ c.2.2).1,c.2.1]⟩
  left_inv p := Subtype.ext (split_emit p.2.1)
  right_inv c := Subtype.ext (emit_split _ c.2.2).1

theorem zero_codes (k : ℕ) : codeSet k 0 = {([],0)} := by
  ext p
  rcases p with ⟨rs,t⟩
  constructor
  · rintro ⟨_,h⟩
    change (rs.map Nat.succ).sum + t = 0 at h
    cases rs with
    | nil => simpa using h
    | cons r rs => simp at h
  · intro h
    obtain ⟨rfl,rfl⟩ : rs = [] ∧ t = 0 := by simpa using h
    exact ⟨⟨Or.inl rfl,Or.inl rfl⟩,rfl⟩

theorem no_codes {k n : ℕ} (hk : k ≠ 1) (hn : 0 < n) (hnk : n ≤ k) :
    codeSet k n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨rs,t⟩ ⟨⟨hr,ht⟩,hsize⟩
  have hz : t = 0 := ht.resolve_right hk
  subst t
  rcases hr with rfl | ⟨s,rfl,_⟩ <;> simp at hsize <;> omega

def manyEquiv (k n : ℕ) (hk : k ≠ 1) (hn : k < n) :
    codeSet k n ≃ compSet (k+1) (n-(k+1)) where
  toFun p := ⟨p.val.1.tail.map Nat.succ, by
    obtain ⟨⟨rs,t⟩,⟨hr,ht⟩,hs⟩ := p
    change (rs.tail.map Nat.succ).sum = n-(k+1)
    change rs = [] ∨ ∃ s, rs = k :: s ∧ ∀ a ∈ s, a ≤ k at hr
    change (rs.map Nat.succ).sum + t = n at hs
    obtain rfl : t = 0 := ht.resolve_right hk
    rcases hr with rfl | ⟨s,rfl,hb⟩
    · simp at hs; omega
    · change (s.map Nat.succ).sum = n-(k+1)
      change Nat.succ k + (s.map Nat.succ).sum + 0 = n at hs
      omega, by
    obtain ⟨⟨rs,t⟩,⟨hr,ht⟩,hs⟩ := p
    change ∀ i ∈ rs.tail.map Nat.succ, 0 < i ∧ i ≤ k+1
    change rs = [] ∨ ∃ s, rs = k :: s ∧ ∀ a ∈ s, a ≤ k at hr
    rcases hr with rfl | ⟨s,rfl,hb⟩
    · simp
    · intro i hi
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact ⟨Nat.succ_pos _,Nat.succ_le_succ (hb a ha)⟩⟩
  invFun c := ⟨(k :: c.val.map Nat.pred,0),⟨Or.inr ⟨_,rfl,by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := c.2.2 j hj
    change j - 1 ≤ k
    omega⟩, Or.inl rfl⟩, by
      change k.succ + ((c.val.map Nat.pred).map Nat.succ).sum + 0 = n
      rw [succ_pred_list (fun i hi => (c.2.2 i hi).1),c.2.1]
      omega⟩
  left_inv p := by
    obtain ⟨⟨rs,t⟩,⟨hr,ht⟩,hs⟩ := p
    apply Subtype.ext
    change (k :: (rs.tail.map Nat.succ).map Nat.pred,0) = (rs,t)
    change rs = [] ∨ ∃ s, rs = k :: s ∧ ∀ a ∈ s, a ≤ k at hr
    change (rs.map Nat.succ).sum + t = n at hs
    obtain rfl : t = 0 := ht.resolve_right hk
    rcases hr with rfl | ⟨s,rfl,hb⟩
    · simp at hs; omega
    · simp [Function.comp_def]
  right_inv c := Subtype.ext (succ_pred_list (fun i hi => (c.2.2 i hi).1))

end WordFactorization

open WordFactorization OMA.S_oeis_a349802

theorem OMA.solution : type_of% @OMA.S_oeis_a349802.main := by
  intro k hk n
  rw [euler_count_codes]
  by_cases hk1 : k = 1
  · subst k
    rw [if_pos rfl]
    exact Set.ncard_congr' (oneEquiv n)
  rw [if_neg hk1]
  by_cases hn : n = 0
  · subst n
    simp [zero_codes]
  rw [if_neg hn]
  by_cases hnk : n ≤ k
  · rw [if_pos hnk,no_codes hk1 (by omega) hnk,Set.ncard_empty]
  rw [if_neg hnk]
  exact Set.ncard_congr' (manyEquiv k n hk1 (by omega))
