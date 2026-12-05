import OMAStatements.S_arxiv_2407_17784
open Nat List

-- Problem: is every graph 1-11-representable? (Futorny, Kitaev, Pyatkin, arXiv:2407.17784,
-- repeating the question of Cheon, Kim, Kim, Kitaev, Mojallal, Sun.)
--
-- Answer: yes. The construction follows Z. Hefty, P. Horn, C. Muir, k-11-representations of
-- graphs, revisited, Proc. Edinburgh Math. Soc. 69 (2026), Theorem 2.2, written out globally.
-- Number the vertices 0, ..., n-1. The word is a concatenation of permutations of the vertices:
-- * first the identity order 0 1 ... n-1;
-- * then, for t = 1, ..., n-1 and a = 0, ..., t-1 in this order, the permutation listing
--   t-1, ..., 1, 0 in decreasing order with t inserted just before a, followed by the vertices
--   t+1, ..., n-1 in increasing order; when a and t are not adjacent this is followed by the
--   same order with t just after a, and again t just before a.
-- The restriction of a concatenation of permutations to a pair a < t is a sequence of blocks
-- a t or t a, and every change of block order makes one defect. Before step (t, a) every block
-- is a t, from step (t, a) on every block is t a, and step (t, a) itself gives one change for
-- an edge and three changes for a non-edge.

namespace OMA.P_arxiv_2407_17784

open OMA.S_arxiv_2407_17784
open scoped List

lemma defects_nil {V : Type} [DecidableEq V] : defects ([] : List V) = 0 := by
  simp [defects]

lemma defects_single {V : Type} [DecidableEq V] (x : V) : defects [x] = 0 := by
  simp [defects]

lemma defects_cc {V : Type} [DecidableEq V] (x y : V) (l : List V) :
    defects (x :: y :: l) = defects (y :: l) + (if x = y then 1 else 0) := by
  simp [defects, countP_cons]

lemma defects_map {V W : Type} [DecidableEq V] [DecidableEq W] (f : V → W) :
    ∀ l : List V, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → defects (l.map f) = defects l
  | [], _ => by simp [defects]
  | [x], _ => by simp [defects]
  | x :: y :: l, hf => by
    have ih := defects_map f (y :: l) (fun a ha b hb => hf a (by simp_all) b (by simp_all))
    simp only [map_cons] at ih ⊢
    rw [defects_cc, defects_cc, ih]
    have : f x = f y ↔ x = y := ⟨hf x (by simp) y (by simp), fun h => h ▸ rfl⟩
    simp [this]

lemma dA (a t : ℕ) (hat : a ≠ t) (r : List ℕ) :
    ∀ p : ℕ, defects (a :: t :: ((replicate p [a, t]).flatten ++ t :: r)) =
      1 + defects (t :: r)
  | 0 => by
    simp only [replicate_zero, flatten_nil, nil_append]
    rw [defects_cc, defects_cc]; simp [hat]; omega
  | p + 1 => by
    have ih := dA a t hat r p
    simp only [replicate_succ, flatten_cons, cons_append, nil_append]
    rw [defects_cc, defects_cc, ih]; simp [hat, Ne.symm hat]

lemma dB (a t : ℕ) (hat : a ≠ t) :
    ∀ q : ℕ, defects (t :: a :: (replicate q [t, a]).flatten) = 0
  | 0 => by simp [defects, Ne.symm hat]
  | q + 1 => by
    have ih := dB a t hat q
    simp only [replicate_succ, flatten_cons, cons_append, nil_append]
    rw [defects_cc, defects_cc, ih]; simp [hat, Ne.symm hat]

lemma blocks (a t : ℕ) (hat : a ≠ t) (A B : List (List ℕ)) (hA0 : A ≠ [])
    (hA : ∀ b ∈ A, b = [a, t]) (hB : ∀ b ∈ B, b = [t, a]) :
    defects (A ++ [[t, a]] ++ B).flatten = 1 ∧
      defects (A ++ [[t, a], [a, t], [t, a]] ++ B).flatten = 3 := by
  obtain ⟨p, hp⟩ : ∃ p, A.length = p + 1 := by
    cases A with
    | nil => exact absurd rfl hA0
    | cons _ l => exact ⟨l.length, rfl⟩
  have eA : A = replicate (p + 1) [a, t] := eq_replicate_iff.2 ⟨hp, hA⟩
  have eB : B = replicate B.length [t, a] := eq_replicate_iff.2 ⟨rfl, hB⟩
  rw [eA, eB]
  simp only [replicate_succ, flatten_append, flatten_cons,
    cons_append, nil_append, append_assoc]
  constructor
  · rw [dA a t hat _ p, dB a t hat]
  · rw [dA a t hat _ p, defects_cc, defects_cc, defects_cc, defects_cc, dB a t hat]
    simp [hat, Ne.symm hat]

/-! ### The construction -/

def fut (n t : ℕ) : List ℕ := range' (t + 1) (n - 1 - t)

def befPre (t a : ℕ) : List ℕ :=
  (range' (a + 1) (t - 1 - a)).reverse ++ t :: (range (a + 1)).reverse

def aftPre (t a : ℕ) : List ℕ :=
  (range' a (t - a)).reverse ++ t :: (range a).reverse

def bef (n t a : ℕ) : List ℕ := befPre t a ++ fut n t

def aft (n t a : ℕ) : List ℕ := aftPre t a ++ fut n t

open Classical in
noncomputable def stp (n : ℕ) (R : ℕ → ℕ → Prop) (t a : ℕ) : List (List ℕ) :=
  if R t a then [bef n t a] else [bef n t a, aft n t a, bef n t a]

noncomputable def stage (n : ℕ) (R : ℕ → ℕ → Prop) (t : ℕ) : List (List ℕ) :=
  (range t).flatMap (stp n R t)

noncomputable def perms (n : ℕ) (R : ℕ → ℕ → Prop) : List (List ℕ) :=
  range n :: (range n).flatMap (stage n R)

lemma mem_stp {n : ℕ} {R : ℕ → ℕ → Prop} {t a : ℕ} {P : List ℕ} (h : P ∈ stp n R t a) :
    P = bef n t a ∨ P = aft n t a := by
  unfold stp at h
  split_ifs at h <;> simp at h <;> tauto

lemma mem_befPre {t a z : ℕ} (h : a < t) : z ∈ befPre t a ↔ z ≤ t := by
  simp only [befPre, mem_append, mem_cons, mem_reverse, mem_range'_1,
    mem_range]; omega

lemma mem_aftPre {t a z : ℕ} (h : a < t) : z ∈ aftPre t a ↔ z ≤ t := by
  simp only [aftPre, mem_append, mem_cons, mem_reverse, mem_range'_1,
    mem_range]; omega

lemma mem_fut {n t z : ℕ} : z ∈ fut n t ↔ t < z ∧ z < n := by
  simp only [fut, mem_range'_1]; omega

lemma nd' (s m : ℕ) : (range' s m).Nodup := nodup_range' 1

lemma nodup_bef (n t a : ℕ) (h : a < t) : (bef n t a).Nodup := by
  simp only [bef, befPre, fut, nodup_append, nodup_cons, nodup_reverse,
    nd', nodup_range, mem_append, mem_cons, mem_reverse,
    mem_range'_1, mem_range]
  refine ⟨⟨trivial, ⟨by omega, trivial⟩, ?_⟩, trivial, ?_⟩ <;> intros <;> omega

lemma nodup_aft (n t a : ℕ) (h : a < t) : (aft n t a).Nodup := by
  simp only [aft, aftPre, fut, nodup_append, nodup_cons, nodup_reverse,
    nd', nodup_range, mem_append, mem_cons, mem_reverse,
    mem_range'_1, mem_range]
  refine ⟨⟨trivial, ⟨by omega, trivial⟩, ?_⟩, trivial, ?_⟩ <;> intros <;> omega


/-! ### Order of a pair inside one permutation -/

lemma pw_sub {r : ℕ → ℕ → Prop} : ∀ {l : List ℕ}, l.Pairwise r → ∀ {x y : ℕ}, x ∈ l → y ∈ l →
    x ≠ y → ¬ r y x → [x, y] <+ l
  | [], _, _, _, hx, _, _, _ => by simp at hx
  | c :: l, hl, x, y, hx, hy, hxy, hnr => by
    rw [pairwise_cons] at hl
    by_cases hxc : x = c
    · subst hxc
      have hy' : y ∈ l := by
        rcases mem_cons.1 hy with h | h
        · exact absurd h.symm hxy
        · exact h
      exact List.Sublist.cons_cons _ (singleton_sublist.2 hy')
    · have hx' : x ∈ l := by
        rcases mem_cons.1 hx with h | h
        · exact absurd h hxc
        · exact h
      have hy' : y ∈ l := by
        rcases mem_cons.1 hy with h | h
        · subst h; exact absurd (hl.1 x hx') hnr
        · exact h
      exact List.Sublist.cons _ (pw_sub hl.2 hx' hy' hxy hnr)

lemma app_sub {x y : ℕ} {L1 L2 : List ℕ} (hx : x ∈ L1) (hy : y ∈ L2) : [x, y] <+ L1 ++ L2 :=
  (singleton_sublist.2 hx).append (singleton_sublist.2 hy)

lemma pw_lt (s m : ℕ) : (range' s m).Pairwise (· < ·) := by
  rw [pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [getElem_range']
  omega

lemma pw_gt (s m : ℕ) : (range' s m).reverse.Pairwise (· > ·) := by
  rw [pairwise_reverse]; exact pw_lt s m

lemma pw_gt0 (m : ℕ) : (range m).reverse.Pairwise (· > ·) := by
  rw [range_eq_range']; exact pw_gt 0 m

lemma filt (L : List ℕ) (hL : L.Nodup) (x y : ℕ) (hxy : x ≠ y) (h : [x, y] <+ L) :
    L.filter (fun z => z = x ∨ z = y) = [x, y] := by
  have h1 : [x, y] <+ L.filter (fun z => z = x ∨ z = y) := by
    have := h.filter (fun z => decide (z = x ∨ z = y))
    simpa using this
  have h2 : (L.filter (fun z => z = x ∨ z = y)).length ≤ [x, y].length := by
    apply List.Subperm.length_le
    apply subperm_of_subset (hL.filter _)
    intro z hz
    simp only [mem_filter, decide_eq_true_eq] at hz
    rcases hz.2 with h | h <;> simp [h]
  exact (h1.eq_of_length_le h2).symm

lemma filt' (L : List ℕ) (hL : L.Nodup) (x y : ℕ) (hxy : x ≠ y) (h : [y, x] <+ L) :
    L.filter (fun z => z = x ∨ z = y) = [y, x] := by
  rw [← filt L hL y x (Ne.symm hxy) h]
  exact filter_congr (fun z _ => by simp [or_comm])

lemma range_split {m N : ℕ} (h : m < N) :
    range N = range m ++ m :: range' (m + 1) (N - 1 - m) := by
  rw [range_eq_range', range_eq_range']
  have e : N = m + (N - 1 - m + 1) := by omega
  conv_lhs => rw [e]
  rw [← range'_append_1, range'_succ]
  simp

/-! ### Relative order of a pair `a < t` in each permutation -/

section pair

variable {n a t : ℕ} (hat : a < t) (htn : t < n)
include hat htn

lemma s0 : [a, t] <+ range n := by
  rw [range_eq_range']
  exact pw_sub (pw_lt 0 n) (by simp [mem_range'_1]; omega) (by simp [mem_range'_1]; omega)
    (by omega) (by omega)

lemma s1 {s a' : ℕ} (hs : s < t) (ha' : a' < s) :
    [a, t] <+ bef n s a' ∧ [a, t] <+ aft n s a' := by
  have ht : t ∈ fut n s := mem_fut.2 ⟨hs, htn⟩
  by_cases has : a ≤ s
  · exact ⟨app_sub ((mem_befPre ha').2 has) ht, app_sub ((mem_aftPre ha').2 has) ht⟩
  · have ha : a ∈ fut n s := mem_fut.2 ⟨by omega, by omega⟩
    have := pw_sub (pw_lt (s + 1) (n - 1 - s)) ha ht (by omega) (by omega)
    exact ⟨this.trans (sublist_append_right _ _), this.trans (sublist_append_right _ _)⟩

lemma s2 {a' : ℕ} (ha' : a' < a) : [a, t] <+ bef n t a' ∧ [a, t] <+ aft n t a' := by
  constructor
  · refine (?_ : [a, t] <+ befPre t a').trans (sublist_append_left _ _)
    exact app_sub (by simp [mem_range'_1]; omega) (mem_cons_self)
  · refine (?_ : [a, t] <+ aftPre t a').trans (sublist_append_left _ _)
    exact app_sub (by simp [mem_range'_1]; omega) (mem_cons_self)

lemma s3 : [t, a] <+ bef n t a ∧ [a, t] <+ aft n t a := by
  constructor
  · refine (?_ : [t, a] <+ befPre t a).trans (sublist_append_left _ _)
    refine List.Sublist.trans ?_ (sublist_append_right _ _)
    exact List.Sublist.cons_cons _ (singleton_sublist.2 (by simp))
  · refine (?_ : [a, t] <+ aftPre t a).trans (sublist_append_left _ _)
    exact app_sub (by simp [mem_range'_1]; omega) (mem_cons_self)

lemma s4 {a' : ℕ} (ha' : a < a') (ha't : a' < t) :
    [t, a] <+ bef n t a' ∧ [t, a] <+ aft n t a' := by
  constructor
  · refine (?_ : [t, a] <+ befPre t a').trans (sublist_append_left _ _)
    refine List.Sublist.trans ?_ (sublist_append_right _ _)
    exact List.Sublist.cons_cons _ (singleton_sublist.2 (by simp; omega))
  · refine (?_ : [t, a] <+ aftPre t a').trans (sublist_append_left _ _)
    refine List.Sublist.trans ?_ (sublist_append_right _ _)
    exact List.Sublist.cons_cons _ (singleton_sublist.2 (by simp; omega))

lemma s5 {s a' : ℕ} (hs : t < s) (ha' : a' < s) :
    [t, a] <+ bef n s a' ∧ [t, a] <+ aft n s a' := by
  constructor
  · refine (?_ : [t, a] <+ befPre s a').trans (sublist_append_left _ _)
    have hpw : ((range' (a' + 1) (s - 1 - a')).reverse ++ (range (a' + 1)).reverse).Pairwise
        (· > ·) := by
      rw [pairwise_append]
      refine ⟨pw_gt _ _, pw_gt0 _, ?_⟩
      intro x hx y hy
      simp [mem_range'_1] at hx hy; omega
    have := pw_sub hpw (x := t) (y := a) (by simp [mem_range'_1]; omega)
      (by simp [mem_range'_1]; omega) (by omega) (by omega)
    exact this.trans (List.Sublist.append_left (sublist_cons_self _ _) _)
  · refine (?_ : [t, a] <+ aftPre s a').trans (sublist_append_left _ _)
    have hpw : ((range' a' (s - a')).reverse ++ (range a').reverse).Pairwise
        (· > ·) := by
      rw [pairwise_append]
      refine ⟨pw_gt _ _, pw_gt0 _, ?_⟩
      intro x hx y hy
      simp [mem_range'_1] at hx hy; omega
    have := pw_sub hpw (x := t) (y := a) (by simp [mem_range'_1]; omega)
      (by simp [mem_range'_1]; omega) (by omega) (by omega)
    exact this.trans (List.Sublist.append_left (sublist_cons_self _ _) _)

end pair

/-! ### The word -/

noncomputable def word (n : ℕ) (R : ℕ → ℕ → Prop) : List ℕ := (perms n R).flatten

lemma word_lt (n : ℕ) (R : ℕ → ℕ → Prop) : ∀ z ∈ word n R, z < n := by
  intro z hz
  simp only [word, perms, flatten_cons, mem_append, mem_flatten,
    mem_flatMap, stage, mem_range] at hz
  rcases hz with hz | ⟨P, ⟨s, hs, a', ha', hP⟩, hz⟩
  · exact hz
  · rcases mem_stp hP with rfl | rfl
    · rcases mem_append.1 hz with h | h
      · have := (mem_befPre ha').1 h; omega
      · exact (mem_fut.1 h).2
    · rcases mem_append.1 hz with h | h
      · have := (mem_aftPre ha').1 h; omega
      · exact (mem_fut.1 h).2

lemma mem_word (n : ℕ) (R : ℕ → ℕ → Prop) (i : ℕ) (hi : i < n) : i ∈ word n R := by
  simp only [word, perms, flatten_cons, mem_append]
  exact Or.inl (mem_range.2 hi)

lemma core (n : ℕ) (R : ℕ → ℕ → Prop) (a t : ℕ) (hat : a < t) (htn : t < n) :
    (R t a ↔ defects ((word n R).filter (fun z => z = a ∨ z = t)) ≤ 1) := by
  set f : List ℕ → List ℕ := fun P => P.filter (fun z => z = a ∨ z = t) with hf
  have hdec : perms n R = (range n :: ((range t).flatMap (stage n R) ++
      (range a).flatMap (stp n R t))) ++ stp n R t a ++
      ((range' (a + 1) (t - 1 - a)).flatMap (stp n R t) ++
        (range' (t + 1) (n - 1 - t)).flatMap (stage n R)) := by
    simp only [perms]
    rw [range_split htn, flatMap_append, flatMap_cons]
    simp only [stage]
    rw [range_split hat, flatMap_append, flatMap_cons]
    simp [append_assoc]
  have hw : (word n R).filter (fun z => z = a ∨ z = t) = ((perms n R).map f).flatten := by
    simp only [word, filter_flatten, hf]
  rw [hw, hdec, map_append, map_append]
  have hne : a ≠ t := by omega
  have hA : ∀ b ∈ (range n :: ((range t).flatMap (stage n R) ++
      (range a).flatMap (stp n R t))).map f, b = [a, t] := by
    intro b hb
    simp only [map_cons, mem_cons, mem_map, mem_append, mem_flatMap,
      mem_range, stage] at hb
    rcases hb with rfl | ⟨P, hP, rfl⟩
    · exact filt _ nodup_range a t hne (s0 hat htn)
    · rcases hP with ⟨s, hs, a', ha', hP⟩ | ⟨a', ha', hP⟩
      · rcases mem_stp hP with rfl | rfl
        · exact filt _ (nodup_bef _ _ _ ha') a t hne (s1 hat htn hs ha').1
        · exact filt _ (nodup_aft _ _ _ ha') a t hne (s1 hat htn hs ha').2
      · rcases mem_stp hP with rfl | rfl
        · exact filt _ (nodup_bef _ _ _ (by omega)) a t hne (s2 hat htn ha').1
        · exact filt _ (nodup_aft _ _ _ (by omega)) a t hne (s2 hat htn ha').2
  have hB : ∀ b ∈ ((range' (a + 1) (t - 1 - a)).flatMap (stp n R t) ++
        (range' (t + 1) (n - 1 - t)).flatMap (stage n R)).map f, b = [t, a] := by
    intro b hb
    simp only [mem_map, mem_append, mem_flatMap, mem_range'_1,
      mem_range, stage] at hb
    rcases hb with ⟨P, hP, rfl⟩
    rcases hP with ⟨a', ha', hP⟩ | ⟨s, hs, a', ha', hP⟩
    · rcases mem_stp hP with rfl | rfl
      · exact filt' _ (nodup_bef _ _ _ (by omega)) a t hne (s4 hat htn (by omega) (by omega)).1
      · exact filt' _ (nodup_aft _ _ _ (by omega)) a t hne (s4 hat htn (by omega) (by omega)).2
    · rcases mem_stp hP with rfl | rfl
      · exact filt' _ (nodup_bef _ _ _ ha') a t hne (s5 hat htn (by omega) ha').1
      · exact filt' _ (nodup_aft _ _ _ ha') a t hne (s5 hat htn (by omega) ha').2
  have hb := filt' _ (nodup_bef n t a hat) a t hne (s3 hat htn).1
  have ha := filt _ (nodup_aft n t a hat) a t hne (s3 hat htn).2
  have key := blocks a t hne _ _ (by simp) hA hB
  by_cases hR : R t a
  · have hS : (stp n R t a).map f = [[t, a]] := by
      simp only [stp, hR, if_true, map_cons, map_nil, hf]; rw [hb]
    rw [hS, key.1]; simp [hR]
  · have hS : (stp n R t a).map f = [[t, a], [a, t], [t, a]] := by
      simp only [stp, hR, if_false, map_cons, map_nil, hf]; rw [hb, ha]
    rw [hS, key.2]; simp [hR]

/-! ### Transport to an arbitrary finite vertex type -/

theorem main' : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    IsK11Representable 1 G := by
  intro V _ _ G
  set n := Fintype.card V with hn_def
  let e := Fintype.equivFin V
  by_cases hn : n = 0
  · refine ⟨[], fun v => ?_, fun u v _ => ?_⟩
    · exact absurd (Fintype.card_pos_iff.2 ⟨v⟩) (by omega)
    · exact absurd (Fintype.card_pos_iff.2 ⟨v⟩) (by omega)
  have hn' : 0 < n := pos_of_ne_zero hn
  let f : ℕ → V := fun z => e.symm ⟨z % n, mod_lt z hn'⟩
  let R : ℕ → ℕ → Prop := fun i j =>
    ∃ hi : i < n, ∃ hj : j < n, G.Adj (e.symm ⟨i, hi⟩) (e.symm ⟨j, hj⟩)
  have hf : ∀ z, z < n → ∀ v, (f z = v ↔ z = (e v).val) := by
    intro z hz v
    simp only [f, mod_eq_of_lt hz]
    constructor
    · intro h; rw [← h]; simp
    · intro h
      have : (⟨z, hz⟩ : Fin n) = e v := Fin.ext h
      rw [this]; simp
  refine ⟨(word n R).map f, fun v => ?_, fun u v huv => ?_⟩
  · rw [mem_map]
    exact ⟨(e v).val, mem_word n R _ (e v).isLt, (hf _ (e v).isLt v).2 rfl⟩
  · set i := (e u).val with hi_def
    set j := (e v).val with hj_def
    have hij : i ≠ j := fun h => huv (e.injective (Fin.ext h))
    have hr : restrict ((word n R).map f) u v =
        ((word n R).filter (fun z => z = i ∨ z = j)).map f := by
      unfold restrict
      rw [filter_map]
      congr 1
      apply filter_congr
      intro z hz
      have hz' := word_lt n R z hz
      simp [Function.comp, hf z hz' u, hf z hz' v, hi_def, hj_def]
    have hd : defects (restrict ((word n R).map f) u v) =
        defects ((word n R).filter (fun z => z = i ∨ z = j)) := by
      rw [hr]
      apply defects_map
      intro x hx y hy hxy
      have hx' := word_lt n R x (mem_of_mem_filter hx)
      have hy' := word_lt n R y (mem_of_mem_filter hy)
      have h1 := (hf x hx' (f y)).1 hxy
      have h2 := (hf y hy' (f y)).1 rfl
      omega
    rw [hd]
    have hRe : ∀ a b : V, R (e a).val (e b).val ↔ G.Adj a b := by
      intro a b
      simp only [R, Fin.eta, Equiv.symm_apply_apply]
      exact ⟨fun h => h.2.2, fun h => ⟨(e a).isLt, (e b).isLt, h⟩⟩
    rcases lt_or_gt_of_ne hij with h | h
    · rw [← core n R i j h (e v).isLt, hRe]
      exact G.adj_comm u v
    · have hc : (word n R).filter (fun z => z = i ∨ z = j) =
          (word n R).filter (fun z => z = j ∨ z = i) :=
        filter_congr (fun z _ => by simp [or_comm])
      rw [hc, ← core n R j i h (e u).isLt, hRe]

end OMA.P_arxiv_2407_17784

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_17784.main := OMA.P_arxiv_2407_17784.main'
