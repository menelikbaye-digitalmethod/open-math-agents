import OMAStatements.S_arxiv_2306_08065
import Mathlib

/-!
Every list splits uniquely into maximal strictly decreasing rs, and its descents are exactly the
adjacent pairs inside its rs, so the descent tops and bottoms depend only on the set of rs.
The bijection rearranges the rs: a `231`-avoider has the last entries of its rs increasing, and
sorting its rs by first entry gives a `312`-avoider with the same rs; a `312`-avoider has the
first entries of its rs increasing, and sorting its rs by last entry gives back a
`231`-avoider. An occurrence of the forbidden pattern after sorting is turned into an occurrence
of the other pattern in the original list, using two rs and their first or last entries.
-/

open OMA.S_arxiv_2306_08065 List

namespace Arxiv230608065

/-- First entry of a list. -/
def hd : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

/-- Last entry of a list. -/
def lD : List ℕ → ℕ
  | [] => 0
  | [a] => a
  | _ :: b :: t => lD (b :: t)

/-- A run: a nonempty strictly decreasing list. -/
def Run (R : List ℕ) : Prop := R ≠ [] ∧ R.Pairwise (· > ·)

/-- Consecutive rs meet in a non-descent. -/
def Jn : List (List ℕ) → Prop
  | R :: S :: rest => lD R ≤ hd S ∧ Jn (S :: rest)
  | _ => True

/-- One step of the decomposition into maximal decreasing rs. -/
def step (a : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[a]]
  | [] :: rest => [a] :: [] :: rest
  | (b :: S) :: rest => if b < a then (a :: b :: S) :: rest else [a] :: (b :: S) :: rest

/-- The maximal decreasing rs of a list. -/
def rs : List ℕ → List (List ℕ)
  | [] => []
  | a :: l => step a (rs l)

lemma hd_mem {R : List ℕ} (h : R ≠ []) : hd R ∈ R := by
  cases R with
  | nil => exact absurd rfl h
  | cons a t => simp [hd]

lemma lastD_mem : ∀ {R : List ℕ}, R ≠ [] → lD R ∈ R
  | [], h => absurd rfl h
  | [a], _ => by simp [lD]
  | a :: b :: t, _ => by
    have := lastD_mem (R := b :: t) (by simp)
    simp only [lD] at this ⊢
    exact mem_cons_of_mem a this

lemma le_hd {R : List ℕ} (hR : R.Pairwise (· > ·)) {x : ℕ} (hx : x ∈ R) : x ≤ hd R := by
  cases R with
  | nil => simp at hx
  | cons a t =>
    simp only [hd]
    rcases mem_cons.1 hx with rfl | h
    · exact le_rfl
    · exact le_of_lt ((pairwise_cons.1 hR).1 x h)

lemma lastD_le : ∀ {R : List ℕ}, R.Pairwise (· > ·) → ∀ {x : ℕ}, x ∈ R → lD R ≤ x
  | [], _, _, hx => by simp at hx
  | [a], _, x, hx => by simp [lD] at hx ⊢; omega
  | a :: b :: t, hR, x, hx => by
    have ih : ∀ {y : ℕ}, y ∈ b :: t → lD (b :: t) ≤ y := fun hy => lastD_le (pairwise_cons.1 hR).2 hy
    simp only [lD]
    rcases mem_cons.1 hx with rfl | h
    · have h1 : lD (b :: t) ≤ b := ih (by simp)
      have h2 : b < x := (pairwise_cons.1 hR).1 b (by simp)
      omega
    · exact ih h

lemma sub_hd {R : List ℕ} {x : ℕ} (hx : x ∈ R) (hne : x ≠ hd R) : [hd R, x] <+ R := by
  cases R with
  | nil => simp at hx
  | cons a t =>
    simp only [hd] at hne ⊢
    rcases mem_cons.1 hx with rfl | h
    · exact absurd rfl hne
    · exact Sublist.cons_cons a (singleton_sublist.2 h)

lemma sub_lastD : ∀ {R : List ℕ} {x : ℕ}, x ∈ R → x ≠ lD R → [x, lD R] <+ R
  | [], _, hx, _ => by simp at hx
  | [a], x, hx, hne => by simp [lD] at hx hne; exact absurd hx hne
  | a :: b :: t, x, hx, hne => by
    simp only [lD] at hne ⊢
    rcases mem_cons.1 hx with rfl | h
    · exact Sublist.cons_cons x (singleton_sublist.2 (lastD_mem (by simp)))
    · exact Sublist.cons a (sub_lastD h hne)

lemma lastD_le_hd {R : List ℕ} (hR : Run R) : lD R ≤ hd R :=
  le_hd hR.2 (lastD_mem hR.1)

/-- The rs of a list are rs, they meet in non-descents, and they concatenate to the list. -/
lemma runs_spec : ∀ l : List ℕ,
    (∀ R ∈ rs l, Run R) ∧ Jn (rs l) ∧ (rs l).flatten = l
  | [] => by simp [rs, Jn]
  | a :: l => by
    obtain ⟨h1, h2, h3⟩ := runs_spec l
    simp only [rs]
    generalize rs l = L at h1 h2 h3
    match L, h1, h2, h3 with
    | [], _, _, h3 =>
      simp at h3
      subst h3
      refine ⟨?_, ?_, ?_⟩
      · intro R hR
        simp [step] at hR
        subst hR
        exact ⟨by simp, by simp⟩
      · simp [step, Jn]
      · simp [step]
    | [] :: rest, h1, _, _ =>
      exact absurd rfl (h1 [] (by simp)).1
    | (b :: S) :: rest, h1, h2, h3 =>
      have hb : Run (b :: S) := h1 _ (by simp)
      simp only [step]
      split_ifs with hba
      · refine ⟨?_, ?_, ?_⟩
        · intro R hR
          rcases mem_cons.1 hR with rfl | hR
          · refine ⟨by simp, ?_⟩
            refine pairwise_cons.2 ⟨?_, hb.2⟩
            intro y hy
            rcases mem_cons.1 hy with rfl | hy
            · exact hba
            · exact lt_trans ((pairwise_cons.1 hb.2).1 y hy) hba
          · exact h1 R (mem_cons_of_mem _ hR)
        · cases rest with
          | nil => simp [Jn]
          | cons U rest => simpa [Jn, lD] using h2
        · simp at h3 ⊢
          exact h3
      · refine ⟨?_, ?_, ?_⟩
        · intro R hR
          rcases mem_cons.1 hR with rfl | hR
          · exact ⟨by simp, by simp⟩
          · exact h1 R hR
        · refine ⟨?_, h2⟩
          simp only [lD, hd]
          omega
        · simp at h3 ⊢
          exact h3

/-- The decomposition into rs is unique. -/
lemma runs_append (rest : List (List ℕ)) (hrest : rs rest.flatten = rest)
    (hne : ∀ S ∈ rest, S ≠ []) :
    ∀ R : List ℕ, Run R → Jn (R :: rest) → rs (R ++ rest.flatten) = R :: rest
  | [], hR, _ => absurd rfl hR.1
  | [a], _, hJ => by
    simp only [singleton_append, rs, hrest]
    match rest, hne, hJ with
    | [], _, _ => simp [step]
    | [] :: _, hne, _ => exact absurd rfl (hne [] (by simp))
    | (b :: S) :: rest', _, hJ =>
      simp only [Jn, lD, hd] at hJ
      simp only [step]
      rw [if_neg (by omega)]
  | a :: b :: t, hR, hJ => by
    have hR' : Run (b :: t) := ⟨by simp, (pairwise_cons.1 hR.2).2⟩
    have hJ' : Jn ((b :: t) :: rest) := by
      cases rest with
      | nil => simp [Jn]
      | cons U rest => simpa [Jn, lD] using hJ
    have ih := runs_append rest hrest hne (b :: t) hR' hJ'
    have hba : b < a := (pairwise_cons.1 hR.2).1 b (by simp)
    rw [cons_append, rs, ih]
    simp only [step]
    rw [if_pos hba]

lemma runs_flatten : ∀ L : List (List ℕ), (∀ R ∈ L, Run R) → Jn L → rs L.flatten = L
  | [], _, _ => by simp [rs]
  | R :: rest, hR, hJ => by
    have hJ' : Jn rest := by
      cases rest with
      | nil => simp [Jn]
      | cons U rest => exact hJ.2
    have ih := runs_flatten rest (fun S hS => hR S (mem_cons_of_mem _ hS)) hJ'
    rw [flatten_cons]
    exact runs_append rest ih (fun S hS => (hR S (mem_cons_of_mem _ hS)).1) R
      (hR R (by simp)) hJ

/-- A descent of `l`, as an adjacent pair. -/
def Desc (l : List ℕ) (x y : ℕ) : Prop := IsInfix [x, y] l ∧ y < x

lemma pair_prefix_iff {x y a : ℕ} {l : List ℕ} :
    [x, y] <+: a :: l ↔ x = a ∧ l.head? = some y := by
  cases l with
  | nil => simp
  | cons b t => simp [cons_prefix_cons, eq_comm]

/-- The descents of a list are exactly the adjacent pairs inside its rs. -/
lemma desc_runs : ∀ (l : List ℕ) (x y : ℕ), Desc l x y ↔ ∃ R ∈ rs l, [x, y] <:+: R
  | [], x, y => by
    simp [Desc, rs]
  | a :: l, x, y => by
    have ih := desc_runs l x y
    obtain ⟨h1, _, h3⟩ := runs_spec l
    have hD : Desc (a :: l) x y ↔ ((x = a ∧ l.head? = some y) ∧ y < x) ∨ Desc l x y := by
      simp only [Desc, infix_cons_iff, pair_prefix_iff]
      constructor
      · rintro ⟨h | h, hlt⟩
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hlt⟩
      · rintro (⟨h, hlt⟩ | ⟨h, hlt⟩)
        · exact ⟨Or.inl h, hlt⟩
        · exact ⟨Or.inr h, hlt⟩
    rw [hD, ih]
    simp only [rs]
    generalize rs l = L at h1 h3
    match L, h1, h3 with
    | [], _, h3 =>
      simp at h3
      subst h3
      simp [step]
      intro h
      have := h.length_le
      simp at this
    | [] :: rest, h1, _ => exact absurd rfl (h1 [] (by simp)).1
    | (b :: S) :: rest, h1, h3 =>
      have hl : l.head? = some b := by rw [← h3]; simp
      simp only [hl, Option.some.injEq, step]
      split_ifs with hba
      · constructor
        · rintro (⟨⟨rfl, rfl⟩, _⟩ | ⟨R, hR, h⟩)
          · exact ⟨_, mem_cons_self .., infix_cons_iff.2 (Or.inl (pair_prefix_iff.2 ⟨rfl, rfl⟩))⟩
          · rcases mem_cons.1 hR with rfl | hR
            · exact ⟨_, mem_cons_self .., infix_cons h⟩
            · exact ⟨R, mem_cons_of_mem _ hR, h⟩
        · rintro ⟨R, hR, h⟩
          rcases mem_cons.1 hR with rfl | hR
          · rcases infix_cons_iff.1 h with h | h
            · obtain ⟨rfl, h'⟩ := pair_prefix_iff.1 h
              simp at h'
              exact Or.inl ⟨⟨rfl, h'⟩, by omega⟩
            · exact Or.inr ⟨_, mem_cons_self .., h⟩
          · exact Or.inr ⟨R, mem_cons_of_mem _ hR, h⟩
      · constructor
        · rintro (⟨⟨rfl, rfl⟩, h⟩ | ⟨R, hR, h⟩)
          · exact absurd h hba
          · exact ⟨R, mem_cons_of_mem _ hR, h⟩
        · rintro ⟨R, hR, h⟩
          rcases mem_cons.1 hR with rfl | hR
          · have := h.length_le
            simp at this
          · exact Or.inr ⟨R, hR, h⟩


/-- Decreasing rs: all members of a list of lists are rs. -/
def Runs (L : List (List ℕ)) : Prop := ∀ R ∈ L, Run R

lemma split3 {x y z : ℕ} {l1 l2 : List ℕ} (h : [x, y, z] = l1 ++ l2) :
    (l1 = [] ∧ l2 = [x, y, z]) ∨ (l1 = [x] ∧ l2 = [y, z]) ∨ (l1 = [x, y] ∧ l2 = [z]) ∨
      (l1 = [x, y, z] ∧ l2 = []) := by
  rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l1⟩⟩⟩⟩ <;> simp_all

lemma split2 {x y : ℕ} {l1 l2 : List ℕ} (h : [x, y] = l1 ++ l2) :
    (l1 = [] ∧ l2 = [x, y]) ∨ (l1 = [x] ∧ l2 = [y]) ∨ (l1 = [x, y] ∧ l2 = []) := by
  rcases l1 with _ | ⟨a, _ | ⟨b, _ | ⟨c, l1⟩⟩⟩ <;> simp_all

lemma sub3_cons {x y z : ℕ} {R : List ℕ} {L : List (List ℕ)}
    (h : [x, y, z] <+ (R :: L).flatten) :
    [x, y, z] <+ L.flatten ∨ (x ∈ R ∧ [y, z] <+ L.flatten) ∨ ([x, y] <+ R ∧ z ∈ L.flatten) ∨
      [x, y, z] <+ R := by
  rw [flatten_cons, sublist_append_iff] at h
  obtain ⟨l1, l2, heq, h1, h2⟩ := h
  rcases split3 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨singleton_sublist.1 h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, singleton_sublist.1 h2⟩))
  · exact Or.inr (Or.inr (Or.inr h1))

lemma sub2_cons {x y : ℕ} {R : List ℕ} {L : List (List ℕ)}
    (h : [x, y] <+ (R :: L).flatten) :
    [x, y] <+ L.flatten ∨ (x ∈ R ∧ y ∈ L.flatten) ∨ [x, y] <+ R := by
  rw [flatten_cons, sublist_append_iff] at h
  obtain ⟨l1, l2, heq, h1, h2⟩ := h
  rcases split2 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h2
  · exact Or.inr (Or.inl ⟨singleton_sublist.1 h1, singleton_sublist.1 h2⟩)
  · exact Or.inr (Or.inr h1)

lemma pair_cons_of_mem {α : Type*} {R S : α} {L : List α} (h : S ∈ L) : [R, S] <+ R :: L :=
  Sublist.cons_cons R (singleton_sublist.2 h)

/-- A pair inside the concatenation lies in one run or in two rs in this order. -/
lemma sub2_flatten {x y : ℕ} : ∀ {L : List (List ℕ)}, [x, y] <+ L.flatten →
    (∃ Q ∈ L, [x, y] <+ Q) ∨ (∃ Q U, [Q, U] <+ L ∧ x ∈ Q ∧ y ∈ U)
  | [], h => by simp at h
  | R :: L, h => by
    rcases sub2_cons h with h | ⟨hx, hy⟩ | h
    · rcases sub2_flatten h with ⟨Q, hQ, h⟩ | ⟨Q, U, hQU, hx, hy⟩
      · exact Or.inl ⟨Q, mem_cons_of_mem _ hQ, h⟩
      · exact Or.inr ⟨Q, U, hQU.cons R, hx, hy⟩
    · obtain ⟨U, hU, hyU⟩ := mem_flatten.1 hy
      exact Or.inr ⟨R, U, pair_cons_of_mem hU, hx, hyU⟩
    · exact Or.inl ⟨R, mem_cons_self .., h⟩

lemma not_sub_lt {R : List ℕ} (hR : R.Pairwise (· > ·)) {x y : ℕ} (h : [x, y] <+ R)
    (hxy : x < y) : False := by
  have := pairwise_iff_forall_sublist.1 hR h
  omega

lemma sub_tail3 {x y z : ℕ} {R : List ℕ} (h : [x, y, z] <+ R) : [y, z] <+ R :=
  (sublist_cons_self x [y, z]).trans h

lemma sub_init3 {x y z : ℕ} {R : List ℕ} (h : [x, y, z] <+ R) : [x, y] <+ R :=
  (Sublist.cons_cons x (Sublist.cons_cons y (nil_sublist [z]))).trans h

/-- Extracting a `312` occurrence `c, a, b` (`a < b < c`) from a concatenation of rs. -/
lemma extract312 {c a b : ℕ} (hab : a < b) : ∀ {L : List (List ℕ)}, Runs L →
    [c, a, b] <+ L.flatten →
    ∃ Q S, [Q, S] <+ L ∧ a ∈ Q ∧ b ∈ S ∧ (c ∈ Q ∨ ∃ P, [P, Q] <+ L ∧ c ∈ P)
  | [], _, h => by simp at h
  | R :: L, hL, h => by
    have hL' : Runs L := fun S hS => hL S (mem_cons_of_mem _ hS)
    have hR := (hL R (mem_cons_self ..)).2
    rcases sub3_cons h with h | ⟨hc, h⟩ | ⟨h, hb⟩ | h
    · obtain ⟨Q, S, hQS, ha, hb, hc⟩ := extract312 hab hL' h
      refine ⟨Q, S, hQS.cons R, ha, hb, ?_⟩
      rcases hc with hc | ⟨P, hPQ, hc⟩
      · exact Or.inl hc
      · exact Or.inr ⟨P, hPQ.cons R, hc⟩
    · rcases sub2_flatten h with ⟨Q, hQ, h⟩ | ⟨Q, U, hQU, ha, hb⟩
      · exact (not_sub_lt (hL' Q hQ).2 h hab).elim
      · exact ⟨Q, U, hQU.cons R, ha, hb, Or.inr ⟨R, pair_cons_of_mem (hQU.subset (by simp)), hc⟩⟩
    · obtain ⟨U, hU, hbU⟩ := mem_flatten.1 hb
      exact ⟨R, U, pair_cons_of_mem hU, h.subset (by simp), hbU, Or.inl (h.subset (by simp))⟩
    · exact (not_sub_lt hR (sub_tail3 h) hab).elim

/-- Extracting a `231` occurrence `x, y, z` (`x < y`) from a concatenation of rs. -/
lemma extract231 {x y z : ℕ} (hxy : x < y) : ∀ {L : List (List ℕ)}, Runs L →
    [x, y, z] <+ L.flatten →
    ∃ S Q, [S, Q] <+ L ∧ x ∈ S ∧ y ∈ Q ∧ (z ∈ Q ∨ ∃ U, [Q, U] <+ L ∧ z ∈ U)
  | [], _, h => by simp at h
  | R :: L, hL, h => by
    have hL' : Runs L := fun S hS => hL S (mem_cons_of_mem _ hS)
    have hR := (hL R (mem_cons_self ..)).2
    rcases sub3_cons h with h | ⟨hx, h⟩ | ⟨h, _⟩ | h
    · obtain ⟨S, Q, hSQ, hx, hy, hz⟩ := extract231 hxy hL' h
      refine ⟨S, Q, hSQ.cons R, hx, hy, ?_⟩
      rcases hz with hz | ⟨U, hQU, hz⟩
      · exact Or.inl hz
      · exact Or.inr ⟨U, hQU.cons R, hz⟩
    · rcases sub2_flatten h with ⟨Q, hQ, h⟩ | ⟨Q, U, hQU, hy, hz⟩
      · exact ⟨R, Q, pair_cons_of_mem hQ, hx, h.subset (by simp), Or.inl (h.subset (by simp))⟩
      · exact ⟨R, Q, pair_cons_of_mem (hQU.subset (by simp)), hx, hy, Or.inr ⟨U, hQU.cons R, hz⟩⟩
    · exact (not_sub_lt hR h hxy).elim
    · exact (not_sub_lt hR (sub_init3 h) hxy).elim

lemma flatten_pair_sub {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) :
    Q ++ S <+ L.flatten := by
  have := h.flatten
  simpa using this

/-- Building an occurrence from one entry of a run and two entries of a later run. -/
lemma build_1_2 {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) {x y z : ℕ} (hx : x ∈ Q)
    (hyz : [y, z] <+ S) : [x, y, z] <+ L.flatten := by
  have : [x] ++ [y, z] <+ Q ++ S := (singleton_sublist.2 hx).append hyz
  exact this.trans (flatten_pair_sub h)

/-- Building an occurrence from two entries of a run and one entry of a later run. -/
lemma build_2_1 {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) {x y z : ℕ}
    (hxy : [x, y] <+ Q) (hz : z ∈ S) : [x, y, z] <+ L.flatten := by
  have : [x, y] ++ [z] <+ Q ++ S := hxy.append (singleton_sublist.2 hz)
  exact this.trans (flatten_pair_sub h)

/-- Entries of two different rs of a list without repetitions are different. -/
lemma ne_of_pair {Q S : List ℕ} {L : List (List ℕ)} (h : [Q, S] <+ L) (hnd : L.flatten.Nodup)
    {u v : ℕ} (hu : u ∈ Q) (hv : v ∈ S) : u ≠ v := by
  have := (nodup_append.1 ((flatten_pair_sub h).nodup hnd)).2.2
  exact this u hu v hv

lemma pair_or {α : Type*} {Q S : α} : ∀ {L : List α}, Q ∈ L → S ∈ L →
    Q = S ∨ [Q, S] <+ L ∨ [S, Q] <+ L
  | [], hQ, _ => by simp at hQ
  | R :: L, hQ, hS => by
    rcases mem_cons.1 hQ with rfl | hQ <;> rcases mem_cons.1 hS with rfl | hS
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (pair_cons_of_mem (by assumption)))
    · exact Or.inr (Or.inr (pair_cons_of_mem (by assumption)))
    · rcases pair_or hQ hS with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (h.cons R))
      · exact Or.inr (Or.inr (h.cons R))

/-- Two lists that are permutations of each other and both sorted for an asymmetric relation
are equal. -/
lemma eq_of_perm_pairwise {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → ¬ r b a) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise r → l₂.Pairwise r → l₁ = l₂
  | [], l₂, hp, _, _ => (nil_perm.1 hp).symm
  | a :: t₁, [], hp, _, _ => by simpa using hp.length_eq
  | a :: t₁, b :: t₂, hp, h1, h2 => by
    have hab : a = b := by
      by_contra hne
      have hb : b ∈ t₁ := by
        have : b ∈ a :: t₁ := hp.symm.subset (mem_cons_self ..)
        rcases mem_cons.1 this with h | h
        · exact absurd h.symm hne
        · exact h
      have ha : a ∈ t₂ := by
        have : a ∈ b :: t₂ := hp.subset (mem_cons_self ..)
        rcases mem_cons.1 this with h | h
        · exact absurd h hne
        · exact h
      exact hr a b ((pairwise_cons.1 h1).1 b hb) ((pairwise_cons.1 h2).1 a ha)
    subst hab
    rw [eq_of_perm_pairwise hr (Perm.cons_inv hp) (pairwise_cons.1 h1).2
      (pairwise_cons.1 h2).2]

lemma junc_of_pairwise : ∀ {L : List (List ℕ)}, L.Pairwise (fun R S => lD R ≤ hd S) → Jn L
  | [], _ => by simp [Jn]
  | [_], _ => by simp [Jn]
  | R :: S :: rest, h => ⟨(pairwise_cons.1 h).1 S (mem_cons_self ..),
      junc_of_pairwise (pairwise_cons.1 h).2⟩

/-- Sorting rs by their first entry. -/
def sH (L : List (List ℕ)) : List (List ℕ) := L.mergeSort (fun R S => decide (hd R ≤ hd S))

/-- Sorting rs by their last entry. -/
def sT (L : List (List ℕ)) : List (List ℕ) :=
  L.mergeSort (fun R S => decide (lD R ≤ lD S))

lemma sortH_pairwise (L : List (List ℕ)) : (sH L).Pairwise (fun R S => hd R ≤ hd S) := by
  have := pairwise_mergeSort (le := fun R S => decide (hd R ≤ hd S))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  simpa [sH] using this

lemma sortT_pairwise (L : List (List ℕ)) :
    (sT L).Pairwise (fun R S => lD R ≤ lD S) := by
  have := pairwise_mergeSort (le := fun R S => decide (lD R ≤ lD S))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L
  simpa [sT] using this

/-- Rearranging the rs of a list so that their first entries increase. -/
def F (l : List ℕ) : List ℕ := (sH (rs l)).flatten

/-- Rearranging the rs of a list so that their last entries increase. -/
def G (l : List ℕ) : List ℕ := (sT (rs l)).flatten

lemma runs_F (l : List ℕ) : rs (F l) = sH (rs l) := by
  obtain ⟨h1, _, _⟩ := runs_spec l
  have hp : (sH (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sH (rs l)) := fun R hR => h1 R (hp.subset hR)
  refine runs_flatten _ hR (junc_of_pairwise ?_)
  exact (sortH_pairwise _).imp_of_mem (fun hR' _ h => le_trans (lastD_le_hd (hR _ hR')) h)

lemma runs_G (l : List ℕ) : rs (G l) = sT (rs l) := by
  obtain ⟨h1, _, _⟩ := runs_spec l
  have hp : (sT (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sT (rs l)) := fun R hR => h1 R (hp.subset hR)
  refine runs_flatten _ hR (junc_of_pairwise ?_)
  exact (sortT_pairwise _).imp_of_mem (fun _ hS' h => le_trans h (lastD_le_hd (hR _ hS')))

lemma F_perm (l : List ℕ) : (F l).Perm l := by
  have := (mergeSort_perm (rs l) (fun R S => decide (hd R ≤ hd S))).flatten
  rw [(runs_spec l).2.2] at this
  exact this

lemma G_perm (l : List ℕ) : (G l).Perm l := by
  have := (mergeSort_perm (rs l) (fun R S => decide (lD R ≤ lD S))).flatten
  rw [(runs_spec l).2.2] at this
  exact this

lemma desc_perm {l l' : List ℕ} (h : (rs l').Perm (rs l)) (x y : ℕ) :
    Desc l' x y ↔ Desc l x y := by
  rw [desc_runs, desc_runs]
  exact ⟨fun ⟨R, hR, h'⟩ => ⟨R, h.subset hR, h'⟩, fun ⟨R, hR, h'⟩ => ⟨R, h.symm.subset hR, h'⟩⟩

lemma tops_eq {l l' : List ℕ} (h : (rs l').Perm (rs l)) :
    descentTops l' = descentTops l := by
  ext x
  exact exists_congr (fun y => desc_perm h x y)

lemma bottoms_eq {l l' : List ℕ} (h : (rs l').Perm (rs l)) :
    descentBottoms l' = descentBottoms l := by
  ext y
  exact exists_congr (fun x => desc_perm h x y)

lemma flatten_sub_cons (R : List ℕ) (L : List (List ℕ)) : L.flatten <+ (R :: L).flatten := by
  rw [flatten_cons]
  exact sublist_append_right R _

/-- In a `231`-avoider the last entries of the rs increase. -/
lemma tails_sorted : ∀ {L : List (List ℕ)}, Runs L → Jn L → L.flatten.Nodup →
    ¬ Contains231 L.flatten → L.Pairwise (fun R S => lD R < lD S)
  | [], _, _, _, _ => by simp
  | [_], _, _, _, _ => by simp
  | R :: S :: rest, hL, hJ, hnd, hav => by
    have hsub := flatten_sub_cons R (S :: rest)
    have ih := tails_sorted (L := S :: rest) (fun U hU => hL U (mem_cons_of_mem _ hU)) hJ.2
      (hnd.sublist hsub) (fun ⟨a, b, c, h, h1, h2⟩ => hav ⟨a, b, c, h.trans hsub, h1, h2⟩)
    have hRun := hL R (mem_cons_self ..)
    have hSun := hL S (mem_cons_of_mem _ (mem_cons_self ..))
    have hpair : [R, S] <+ R :: S :: rest := pair_cons_of_mem (mem_cons_self ..)
    have hRS : lD R < lD S := by
      by_contra hle
      rw [not_lt] at hle
      have hj : lD R ≤ hd S := hJ.1
      have hne1 : lD R ≠ hd S := ne_of_pair hpair hnd (lastD_mem hRun.1) (hd_mem hSun.1)
      have hne2 : lD R ≠ lD S := ne_of_pair hpair hnd (lastD_mem hRun.1) (lastD_mem hSun.1)
      exact hav ⟨lD R, hd S, lD S, build_1_2 hpair (lastD_mem hRun.1)
        (sub_hd (lastD_mem hSun.1) (by omega)), by omega, by omega⟩
    refine pairwise_cons.2 ⟨fun U hU => ?_, ih⟩
    rcases mem_cons.1 hU with rfl | hU
    · exact hRS
    · exact lt_trans hRS ((pairwise_cons.1 ih).1 U hU)

/-- In a `312`-avoider the first entries of the rs increase. -/
lemma heads_sorted : ∀ {L : List (List ℕ)}, Runs L → Jn L → L.flatten.Nodup →
    ¬ Contains312 L.flatten → L.Pairwise (fun R S => hd R < hd S)
  | [], _, _, _, _ => by simp
  | [_], _, _, _, _ => by simp
  | R :: S :: rest, hL, hJ, hnd, hav => by
    have hsub := flatten_sub_cons R (S :: rest)
    have ih := heads_sorted (L := S :: rest) (fun U hU => hL U (mem_cons_of_mem _ hU)) hJ.2
      (hnd.sublist hsub) (fun ⟨a, b, c, h, h1, h2⟩ => hav ⟨a, b, c, h.trans hsub, h1, h2⟩)
    have hRun := hL R (mem_cons_self ..)
    have hSun := hL S (mem_cons_of_mem _ (mem_cons_self ..))
    have hpair : [R, S] <+ R :: S :: rest := pair_cons_of_mem (mem_cons_self ..)
    have hRS : hd R < hd S := by
      by_contra hle
      rw [not_lt] at hle
      have hj : lD R ≤ hd S := hJ.1
      have hne1 : lD R ≠ hd S := ne_of_pair hpair hnd (lastD_mem hRun.1) (hd_mem hSun.1)
      have hne2 : hd R ≠ hd S := ne_of_pair hpair hnd (hd_mem hRun.1) (hd_mem hSun.1)
      exact hav ⟨hd R, lD R, hd S, build_2_1 hpair
        (sub_lastD (hd_mem hRun.1) (by omega)) (hd_mem hSun.1), by omega, by omega⟩
    refine pairwise_cons.2 ⟨fun U hU => ?_, ih⟩
    rcases mem_cons.1 hU with rfl | hU
    · exact hRS
    · exact lt_trans hRS ((pairwise_cons.1 ih).1 U hU)

lemma nodup_of_perm {L M : List (List ℕ)} (h : M.Perm L) (hnd : L.flatten.Nodup) :
    M.flatten.Nodup :=
  h.flatten.nodup_iff.2 hnd

/-- Rearranging the rs of a `231`-avoider by first entries gives a `312`-avoider. -/
lemma F_avoid {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains231 l) : ¬ Contains312 (F l) := by
  rintro ⟨p, q, r, hsub, hqr, hrp⟩
  obtain ⟨h1, _, hl⟩ := runs_spec l
  have hp : (sH (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sH (rs l)) := fun R hR => h1 R (hp.subset hR)
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hnd' := nodup_of_perm hp hnd0
  obtain ⟨Q, S, hQS, hq, hr, hc⟩ := extract312 hqr hR hsub
  have hsorted := sortH_pairwise (rs l)
  have hQ' : Q ∈ sH (rs l) := hQS.subset (by simp)
  have hS' : S ∈ sH (rs l) := hQS.subset (by simp)
  have hQrun := hR Q hQ'
  have hSrun := hR S hS'
  have hle : hd Q ≤ hd S := pairwise_iff_forall_sublist.1 hsorted hQS
  have hne : hd Q ≠ hd S := ne_of_pair hQS hnd' (hd_mem hQrun.1) (hd_mem hSrun.1)
  have hpQ : p ≤ hd Q := by
    rcases hc with hc | ⟨P, hPQ, hc⟩
    · exact le_hd hQrun.2 hc
    · have hPrun := hR P (hPQ.subset (by simp))
      exact le_trans (le_hd hPrun.2 hc) (pairwise_iff_forall_sublist.1 hsorted hPQ)
  have hqQ : lD Q ≤ q := lastD_le hQrun.2 hq
  apply hav
  rw [← hl]
  rcases pair_or (hp.subset hQ') (hp.subset hS') with heq | h | h
  · exact absurd (congrArg hd heq) hne
  · exact ⟨hd Q, hd S, r, build_1_2 h (hd_mem hQrun.1) (sub_hd hr (by omega)), by omega,
      by omega⟩
  · exact ⟨r, hd Q, lD Q, build_1_2 h hr (sub_hd (lastD_mem hQrun.1) (by omega)), by omega,
      by omega⟩

/-- Rearranging the rs of a `312`-avoider by last entries gives a `231`-avoider. -/
lemma G_avoid {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains312 l) : ¬ Contains231 (G l) := by
  rintro ⟨x, y, z, hsub, hzx, hxy⟩
  obtain ⟨h1, _, hl⟩ := runs_spec l
  have hp : (sT (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hR : Runs (sT (rs l)) := fun R hR => h1 R (hp.subset hR)
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hnd' := nodup_of_perm hp hnd0
  obtain ⟨S, Q, hSQ, hx, hy, hz⟩ := extract231 hxy hR hsub
  have hsorted := sortT_pairwise (rs l)
  have hS' : S ∈ sT (rs l) := hSQ.subset (by simp)
  have hQ' : Q ∈ sT (rs l) := hSQ.subset (by simp)
  have hQrun := hR Q hQ'
  have hSrun := hR S hS'
  have hle : lD S ≤ lD Q := pairwise_iff_forall_sublist.1 hsorted hSQ
  have hne : lD S ≠ lD Q := ne_of_pair hSQ hnd' (lastD_mem hSrun.1) (lastD_mem hQrun.1)
  have hQz : lD Q ≤ z := by
    rcases hz with hz | ⟨U, hQU, hz⟩
    · exact lastD_le hQrun.2 hz
    · have hUrun := hR U (hQU.subset (by simp))
      exact le_trans (pairwise_iff_forall_sublist.1 hsorted hQU) (lastD_le hUrun.2 hz)
  apply hav
  rw [← hl]
  rcases pair_or (hp.subset hS') (hp.subset hQ') with heq | h | h
  · exact absurd (congrArg lD heq) hne
  · exact ⟨x, lD S, lD Q, build_2_1 h (sub_lastD hx (by omega)) (lastD_mem hQrun.1),
      by omega, by omega⟩
  · exact ⟨y, lD Q, x, build_2_1 h (sub_lastD hy (by omega)) hx, by omega, by omega⟩

lemma strict_of_sorted {key : List ℕ → ℕ} {M : List (List ℕ)} (hnd : M.flatten.Nodup)
    (hR : Runs M) (hmem : ∀ R, Run R → key R ∈ R)
    (h : M.Pairwise (fun R S => key R ≤ key S)) : M.Pairwise (fun R S => key R < key S) := by
  rw [pairwise_iff_forall_sublist] at h ⊢
  intro R S hRS
  have h1 := h hRS
  have h2 := ne_of_pair hRS hnd (hmem R (hR R (hRS.subset (by simp))))
    (hmem S (hR S (hRS.subset (by simp))))
  omega

/-- Sorting back by last entries recovers a `231`-avoider. -/
lemma GF {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains231 l) : G (F l) = l := by
  obtain ⟨h1, hJ, hl⟩ := runs_spec l
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hp1 : (sH (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hp2 : (sT (sH (rs l))).Perm (sH (rs l)) := mergeSort_perm _ _
  have hp := hp2.trans hp1
  have hR : Runs (sT (sH (rs l))) := fun R hR => h1 R (hp.subset hR)
  have hA := tails_sorted h1 hJ hnd0 (by rw [hl]; exact hav)
  have hB := strict_of_sorted (nodup_of_perm hp hnd0) hR (fun R hR => lastD_mem hR.1)
    (sortT_pairwise _)
  have heq := eq_of_perm_pairwise (r := fun R S => lD R < lD S)
    (fun a b h h' => by omega) hp hB hA
  rw [G, runs_F, heq, hl]

/-- Sorting back by first entries recovers a `312`-avoider. -/
lemma FG {l : List ℕ} (hnd : l.Nodup) (hav : ¬ Contains312 l) : F (G l) = l := by
  obtain ⟨h1, hJ, hl⟩ := runs_spec l
  have hnd0 : (rs l).flatten.Nodup := by rw [hl]; exact hnd
  have hp1 : (sT (rs l)).Perm (rs l) := mergeSort_perm _ _
  have hp2 : (sH (sT (rs l))).Perm (sT (rs l)) := mergeSort_perm _ _
  have hp := hp2.trans hp1
  have hR : Runs (sH (sT (rs l))) := fun R hR => h1 R (hp.subset hR)
  have hA := heads_sorted h1 hJ hnd0 (by rw [hl]; exact hav)
  have hB := strict_of_sorted (nodup_of_perm hp hnd0) hR (fun R hR => hd_mem hR.1)
    (sortH_pairwise _)
  have heq := eq_of_perm_pairwise (r := fun R S => hd R < hd S)
    (fun a b h h' => by omega) hp hB hA
  rw [F, runs_G, heq, hl]

theorem main_thm (n : ℕ) (T B : Set ℕ) :
    {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains231 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard =
      {l : List ℕ | l.Perm (range' 1 n) ∧ ¬ Contains312 l ∧
        descentTops l = T ∧ descentBottoms l = B}.ncard := by
  have hr : (range' 1 n).Nodup := nodup_range'
  apply Set.ncard_congr (fun l _ => F l)
  · rintro l ⟨hperm, hav, hT, hB⟩
    have hnd : l.Nodup := hperm.nodup_iff.2 hr
    have hp : (rs (F l)).Perm (rs l) := by rw [runs_F]; exact mergeSort_perm _ _
    exact ⟨(F_perm l).trans hperm, F_avoid hnd hav, (tops_eq hp).trans hT,
      (bottoms_eq hp).trans hB⟩
  · rintro a b ⟨ha, hav, -, -⟩ ⟨hb, hbv, -, -⟩ hab
    rw [← GF (ha.nodup_iff.2 hr) hav, ← GF (hb.nodup_iff.2 hr) hbv]
    exact congrArg G hab
  · rintro σ ⟨hperm, hav, hT, hB⟩
    have hnd : σ.Nodup := hperm.nodup_iff.2 hr
    have hp : (rs (G σ)).Perm (rs σ) := by rw [runs_G]; exact mergeSort_perm _ _
    exact ⟨G σ, ⟨(G_perm σ).trans hperm, G_avoid hnd hav, (tops_eq hp).trans hT,
      (bottoms_eq hp).trans hB⟩, FG hnd hav⟩

end Arxiv230608065

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_08065.main :=
  Arxiv230608065.main_thm
