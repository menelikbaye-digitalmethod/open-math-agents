import OMAStatements.S_oeis_a308750
import Mathlib

/-!
# Proof of OEIS A308750 (Burstein–Jones Conjecture)

We prove that for every `n : ℕ`, the number of Dumont permutations of the first kind of length `2n`
avoiding `2143` equals the number avoiding `3421`.

Following the block-decomposition bijection of Zhang and Zhao (arXiv:2610.30975), we construct a
bijection `θ : S_m(3412) ≃ S_m(3421)` that exchanges the descent-top set and ascent-top set.
Rather than appealing to West's Wilf-equivalence `|S_m(3412)| = |S_m(3421)|` for surjectivity, we
characterize every intermediate class by an explicit two-threshold element-wise invariant
`InvGen k_cd k_asc` and factor each step `i` into two explicit mutual-inverse bijections:
  1. The involution `E_i : InvGen (i+1) (i+1) ≃ InvGen i (i+1)` acting on the block `A_0` of `i`,
     which swaps `i` between the descent-top and ascent-top sets while preserving all other elements.
  2. The block-reordering pair `S_i / V_i : InvGen i (i+1) ≃ InvGen i i`, where `S_i` sorts the
     blocks `A_1, ..., A_k` in increasing order and `V_i` puts the `c` largest blocks first in
     decreasing order (before the first `(> i)`-ascent) and the remaining `k - c` smallest blocks
     in increasing order, preserving both top sets for all elements.

Composing `θ` with permutation reversal yields a descent-top-set-preserving bijection between
`S_m(2143)` and `S_m(3421)`, whose restriction to Dumont permutations of the first kind proves
A308750.
-/

namespace OMA_A308750

open OMA.S_oeis_a308750

/-! ## Section 1: Element-wise order `Before`, `InvGen`, `Dtop`, and `Atop` on `List ℕ` -/

def Before (l : List ℕ) (x y : ℕ) : Prop :=
  ∃ (p q : ℕ) (hp : p < l.length) (hq : q < l.length), p < q ∧ l[p] = x ∧ l[q] = y

lemma Before.mem_left {l : List ℕ} {x y : ℕ} (h : Before l x y) : x ∈ l := by
  rcases h with ⟨p, _, hp, _, _, rfl, _⟩
  exact List.getElem_mem hp

lemma Before.mem_right {l : List ℕ} {x y : ℕ} (h : Before l x y) : y ∈ l := by
  rcases h with ⟨_, q, _, hq, _, _, rfl⟩
  exact List.getElem_mem hq

lemma getElem_eq_iff_of_nodup {l : List ℕ} (hl : l.Nodup) {p q : ℕ}
    (hp : p < l.length) (hq : q < l.length) : l[p] = l[q] ↔ p = q := by
  constructor
  · intro h
    have hinj := List.nodup_iff_injective_getElem.mp hl
    have := hinj (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h
    simpa using this
  · rintro rfl; rfl

lemma Before.ne {l : List ℕ} (hl : l.Nodup) {x y : ℕ} (h : Before l x y) : x ≠ y := by
  rcases h with ⟨p, q, hp, hq, hpq, rfl, rfl⟩
  intro heq
  have := (getElem_eq_iff_of_nodup hl hp hq).mp heq
  omega

lemma Before.irrefl {l : List ℕ} (hl : l.Nodup) (x : ℕ) : ¬ Before l x x :=
  fun h => h.ne hl rfl

lemma Before.not_singleton {z x y : ℕ} (h : Before [z] x y) : False := by
  rcases h with ⟨p, q, hp, hq, hpq, _, _⟩; simp at hp hq; omega

lemma Before.asymm {l : List ℕ} (hl : l.Nodup) {x y : ℕ}
    (h1 : Before l x y) (h2 : Before l y x) : False := by
  rcases h1 with ⟨p1, q1, hp1, hq1, hlt1, hx1, hy1⟩
  rcases h2 with ⟨p2, q2, hp2, hq2, hlt2, hy2, hx2⟩
  have e1 := (getElem_eq_iff_of_nodup hl hp1 hq2).mp (hx1.trans hx2.symm)
  have e2 := (getElem_eq_iff_of_nodup hl hq1 hp2).mp (hy1.trans hy2.symm)
  omega

lemma Before.trans {l : List ℕ} (hl : l.Nodup) {x y z : ℕ}
    (h1 : Before l x y) (h2 : Before l y z) : Before l x z := by
  rcases h1 with ⟨p1, q1, hp1, hq1, hlt1, hx, hy1⟩
  rcases h2 with ⟨p2, q2, hp2, hq2, hlt2, hy2, hz⟩
  have eq := (getElem_eq_iff_of_nodup hl hq1 hp2).mp (hy1.trans hy2.symm)
  exact ⟨p1, q2, hp1, hq2, by omega, hx, hz⟩

lemma Before.total {l : List ℕ} {x y : ℕ} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    Before l x y ∨ Before l y x := by
  rw [List.mem_iff_getElem] at hx hy
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  rcases lt_trichotomy p q with h | rfl | h
  · exact Or.inl ⟨p, q, hp, hq, h, rfl, rfl⟩
  · exact (hne rfl).elim
  · exact Or.inr ⟨q, p, hq, hp, h, rfl, rfl⟩

lemma before_append_iff {l₁ l₂ : List ℕ} (_hnd : (l₁ ++ l₂).Nodup) {x y : ℕ} :
    Before (l₁ ++ l₂) x y ↔ Before l₁ x y ∨ Before l₂ x y ∨ (x ∈ l₁ ∧ y ∈ l₂) := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hx, hy⟩
    rw [List.length_append] at hp hq
    by_cases hp1 : p < l₁.length
    · by_cases hq1 : q < l₁.length
      · left
        refine ⟨p, q, hp1, hq1, hpq, ?_, ?_⟩
        · simpa [List.getElem_append_left hp1] using hx
        · simpa [List.getElem_append_left hq1] using hy
      · right; right
        have hq2 : q - l₁.length < l₂.length := by omega
        constructor
        · rw [← hx, List.getElem_append_left hp1]; exact List.getElem_mem hp1
        · rw [← hy, List.getElem_append_right (by omega)]; exact List.getElem_mem hq2
    · right; left
      have hp2 : p - l₁.length < l₂.length := by omega
      have hq2 : q - l₁.length < l₂.length := by omega
      have hgep : l₁.length ≤ p := by omega
      have hgeq : l₁.length ≤ q := by omega
      refine ⟨p - l₁.length, q - l₁.length, hp2, hq2, by omega, ?_, ?_⟩
      · rw [List.getElem_append_right hgep] at hx; exact hx
      · rw [List.getElem_append_right hgeq] at hy; exact hy
  · rintro (⟨p, q, hp, hq, hpq, hx, hy⟩ | ⟨p, q, hp, hq, hpq, hx, hy⟩ | ⟨hx, hy⟩)
    · refine ⟨p, q, by simp; omega, by simp; omega, hpq, ?_, ?_⟩
      · simp [List.getElem_append_left hp, hx]
      · simp [List.getElem_append_left hq, hy]
    · refine ⟨l₁.length + p, l₁.length + q, by simp; omega, by simp; omega, by omega, ?_, ?_⟩
      · simp [List.getElem_append_right (Nat.le_add_right _ _), hx]
      · simp [List.getElem_append_right (Nat.le_add_right _ _), hy]
    · rw [List.mem_iff_getElem] at hx hy
      rcases hx with ⟨p, hp, rfl⟩
      rcases hy with ⟨q, hq, rfl⟩
      refine ⟨p, l₁.length + q, by simp; omega, by simp; omega, by omega, ?_, ?_⟩
      · simp [List.getElem_append_left hp]
      · simp [List.getElem_append_right (Nat.le_add_right _ _)]

lemma before_append_left {l₁ l₂ : List ℕ} {x y : ℕ} (h : Before l₁ x y) :
    Before (l₁ ++ l₂) x y := by
  rcases h with ⟨p, q, hp, hq, hpq, hx, hy⟩
  exact ⟨p, q, by simp; omega, by simp; omega, hpq,
    by simp [List.getElem_append_left hp, hx],
    by simp [List.getElem_append_left hq, hy]⟩

lemma before_append_right {l₁ l₂ : List ℕ} {x y : ℕ} (h : Before l₂ x y) :
    Before (l₁ ++ l₂) x y := by
  rcases h with ⟨p, q, hp, hq, hpq, hx, hy⟩
  exact ⟨l₁.length + p, l₁.length + q, by simp; omega, by simp; omega, by omega,
    by simp [List.getElem_append_right (Nat.le_add_right _ _), hx],
    by simp [List.getElem_append_right (Nat.le_add_right _ _), hy]⟩

lemma before_append_cross {l₁ l₂ : List ℕ} {x y : ℕ} (hx : x ∈ l₁) (hy : y ∈ l₂) :
    Before (l₁ ++ l₂) x y := by
  rw [List.mem_iff_getElem] at hx hy
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  exact ⟨p, l₁.length + q, by simp; omega, by simp; omega, by omega,
    by simp [List.getElem_append_left hp],
    by simp [List.getElem_append_right (Nat.le_add_right _ _)]⟩

lemma before_reverse_iff {l : List ℕ} {x y : ℕ} :
    Before l.reverse x y ↔ Before l y x := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, hx, hy⟩
    rw [List.length_reverse] at hp hq
    refine ⟨l.length - 1 - q, l.length - 1 - p, by omega, by omega, by omega, ?_, ?_⟩
    · simpa [List.getElem_reverse] using hy
    · simpa [List.getElem_reverse] using hx
  · rintro ⟨p, q, hp, hq, hpq, hy, hx⟩
    refine ⟨l.length - 1 - q, l.length - 1 - p, by simp; omega, by simp; omega, by omega, ?_, ?_⟩
    · simp only [List.getElem_reverse]
      have heq : l.length - 1 - (l.length - 1 - q) = q := by omega
      simpa [heq] using hx
    · simp only [List.getElem_reverse]
      have heq : l.length - 1 - (l.length - 1 - p) = p := by omega
      simpa [heq] using hy

lemma pairwise_iff_before {l : List ℕ} {R : ℕ → ℕ → Prop} :
    l.Pairwise R ↔ ∀ x y, Before l x y → R x y := by
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h x y ⟨p, q, hp, hq, hpq, hx, hy⟩
    rw [← hx, ← hy]
    exact h p q hp hq hpq
  · intro h p q hp hq hpq
    exact h l[p] l[q] ⟨p, q, hp, hq, hpq, rfl, rfl⟩

def HasBigAscBefore (k : ℕ) (l : List ℕ) (c : ℕ) : Prop :=
  ∃ u v, Before l u v ∧ Before l v c ∧ k ≤ u ∧ u < v

def Separated (l : List ℕ) (a c d : ℕ) : Prop :=
  ∃ w, Before l c w ∧ Before l w d ∧ a < w

def InvGen (k_cd k_asc : ℕ) (l : List ℕ) : Prop :=
  ∀ a b c d,
    Before l a b → Before l b c → Before l c d →
    a < b → c < a → d < a →
    (c < d ↔ (k_cd ≤ c ∨ k_cd ≤ d) ∨ (Separated l a c d ∧ HasBigAscBefore k_asc l c))

def Dtop (l : List ℕ) (x : ℕ) : Prop :=
  ∃ (p : ℕ) (hp : p + 1 < l.length), l[p] = x ∧ l[p + 1] < l[p]

def Atop (l : List ℕ) (x : ℕ) : Prop :=
  ∃ (p : ℕ) (hp : p + 1 < l.length), l[p + 1] = x ∧ l[p] < l[p + 1]

lemma dtop_reverse_iff {l : List ℕ} {x : ℕ} : Dtop l.reverse x ↔ Atop l x := by
  constructor
  · rintro ⟨p, hp, hx, hlt⟩
    rw [List.length_reverse] at hp
    have hq : l.length - 2 - p + 1 < l.length := by omega
    have heq1 : l[l.length - 2 - p + 1]'hq = l[l.length - 1 - p]'(by omega) := by
      congr 1; omega
    have heq2 : l[l.length - 2 - p]'(by omega) = l[l.length - 1 - (p + 1)]'(by omega) := by
      congr 1; omega
    refine ⟨l.length - 2 - p, hq, ?_, ?_⟩
    · rw [heq1]; simpa [List.getElem_reverse] using hx
    · rw [heq1, heq2]; simpa [List.getElem_reverse] using hlt
  · rintro ⟨p, hp, hx, hlt⟩
    have hq : l.length - 2 - p + 1 < l.reverse.length := by simp; omega
    have heq1 : l.reverse[l.length - 2 - p]'(by omega) = l[p + 1]'hp := by
      rw [List.getElem_reverse]; congr 1; omega
    have heq2 : l.reverse[l.length - 2 - p + 1]'hq = l[p]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    refine ⟨l.length - 2 - p, hq, ?_, ?_⟩
    · rw [heq1]; exact hx
    · rw [heq1, heq2]; exact hlt

lemma atop_reverse_iff {l : List ℕ} {x : ℕ} : Atop l.reverse x ↔ Dtop l x := by
  simpa using (dtop_reverse_iff (l := l.reverse) (x := x)).symm

/-! ## Section 2: Block decomposition `Decomp i`, existence, uniqueness, and location order -/

structure Decomp (i : ℕ) where
  P : List ℕ
  L : List ℕ
  R : List ℕ
  B0 : List ℕ
  pairs : List (List ℕ × List ℕ)

def Decomp.A0 {i : ℕ} (d : Decomp i) : List ℕ := d.L ++ [i] ++ d.R

def Decomp.tailList {i : ℕ} (d : Decomp i) : List ℕ :=
  d.pairs.flatMap fun ab => ab.1 ++ ab.2

def Decomp.toList {i : ℕ} (d : Decomp i) : List ℕ :=
  d.P ++ d.A0 ++ d.B0 ++ d.tailList

structure Decomp.Valid {i : ℕ} (d : Decomp i) : Prop where
  hP : d.P = [] ∨ ∃ p, d.P.getLast? = some p ∧ i < p
  hL : ∀ x ∈ d.L, x < i
  hR : ∀ x ∈ d.R, x < i
  hB0_empty : d.B0 = [] → d.pairs = []
  hB0_gt : ∀ x ∈ d.B0, i < x
  hpairs_A_ne : ∀ ab ∈ d.pairs, ab.1 ≠ []
  hpairs_A_lt : ∀ ab ∈ d.pairs, ∀ x ∈ ab.1, x < i
  hpairs_B_gt : ∀ ab ∈ d.pairs, ∀ x ∈ ab.2, i < x
  hpairs_B_ne : ∀ (t : ℕ) (ht : t + 1 < d.pairs.length), (d.pairs[t]).2 ≠ []

/-- Split a list starting with `≤ i` (if nonempty) into alternating `(≤ i)` and `(> i)` blocks. -/
def splitPairs (i : ℕ) : List ℕ → List (List ℕ × List ℕ)
  | [] => []
  | a :: rest =>
    let a1 := (a :: rest).takeWhile (fun x => decide (x ≤ i))
    let r1 := (a :: rest).dropWhile (fun x => decide (x ≤ i))
    let b1 := r1.takeWhile (fun x => decide (i < x))
    let r2 := r1.dropWhile (fun x => decide (i < x))
    (a1, b1) :: splitPairs i r2
termination_by l => l.length
decreasing_by
  change r2.length < (a :: rest).length
  have h1 : a1.length + r1.length = (a :: rest).length := by
    have h := congrArg List.length
      (List.takeWhile_append_dropWhile (p := fun x => decide (x ≤ i)) (l := a :: rest))
    rw [List.length_append] at h
    exact h
  have h2 : b1.length + r2.length = r1.length := by
    have h := congrArg List.length
      (List.takeWhile_append_dropWhile (p := fun x => decide (i < x)) (l := r1))
    rw [List.length_append] at h
    exact h
  by_cases ha : a ≤ i
  · have hpos : 0 < a1.length := by simp [a1, ha]
    omega
  · have hgt : i < a := by omega
    have hr1 : r1 = a :: rest := by simp [r1, ha]
    have hpos : 0 < b1.length := by simp [b1, hr1, hgt]
    omega

lemma splitPairs_flatMap (i : ℕ) (l : List ℕ) :
    ((splitPairs i l).flatMap fun ab => ab.1 ++ ab.2) = l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [splitPairs]
    | cons a rest =>
      rw [splitPairs, List.flatMap_cons]
      set a1 := (a :: rest).takeWhile (fun x => decide (x ≤ i))
      set r1 := (a :: rest).dropWhile (fun x => decide (x ≤ i))
      set b1 := r1.takeWhile (fun x => decide (i < x))
      set r2 := r1.dropWhile (fun x => decide (i < x))
      have h1 : a1 ++ r1 = a :: rest := List.takeWhile_append_dropWhile
      have h2 : b1 ++ r2 = r1 := List.takeWhile_append_dropWhile
      have hlen1 : a1.length + r1.length = rest.length + 1 := by
        have h := congrArg List.length h1
        simpa [List.length_append] using h
      have hlen2 : b1.length + r2.length = r1.length := by
        have h := congrArg List.length h2
        simpa [List.length_append] using h
      have hlt : r2.length < n := by
        rw [← hn]; simp only [List.length_cons]
        by_cases ha : a ≤ i
        · have : 0 < a1.length := by simp [a1, ha]
          omega
        · have hgt : i < a := by omega
          have hr1 : r1 = a :: rest := by simp [r1, ha]
          have : 0 < b1.length := by simp [b1, hr1, hgt]
          omega
      rw [ih r2.length hlt r2 rfl, List.append_assoc, h2, h1]

lemma head_dropWhile_false {p : ℕ → Bool} {l : List ℕ} {a : ℕ} {rest : List ℕ}
    (h : l.dropWhile p = a :: rest) : p a = false := by
  have hne : l.dropWhile p ≠ [] := by simp [h]
  have := List.head_dropWhile_not p hne
  simpa [h] using this

lemma splitPairs_props (i : ℕ) (l : List ℕ) (hhead : ∀ a rest, l = a :: rest → a ≤ i) :
    (∀ ab ∈ splitPairs i l, ab.1 ≠ [] ∧ (∀ x ∈ ab.1, x ≤ i) ∧ (∀ x ∈ ab.2, i < x)) ∧
    (∀ (t : ℕ) (ht : t + 1 < (splitPairs i l).length), ((splitPairs i l)[t]).2 ≠ []) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp [splitPairs]
    | cons a rest =>
      have ha : a ≤ i := hhead a rest rfl
      set a1 := (a :: rest).takeWhile (fun x => decide (x ≤ i))
      set r1 := (a :: rest).dropWhile (fun x => decide (x ≤ i))
      set b1 := r1.takeWhile (fun x => decide (i < x))
      set r2 := r1.dropWhile (fun x => decide (i < x))
      have ha1_ne : a1 ≠ [] := by simp [a1, ha]
      have ha1_le : ∀ x ∈ a1, x ≤ i := fun x hx => by
        simpa using List.mem_takeWhile_imp hx
      have hb1_gt : ∀ x ∈ b1, i < x := fun x hx => by
        simpa using List.mem_takeWhile_imp hx
      have hr2_head : ∀ b rest', r2 = b :: rest' → b ≤ i := by
        intro b rest' hcons
        have hf := head_dropWhile_false hcons
        simp only [decide_eq_false_iff_not] at hf
        omega
      have h1 : a1 ++ r1 = a :: rest := List.takeWhile_append_dropWhile
      have h2 : b1 ++ r2 = r1 := List.takeWhile_append_dropWhile
      have hlen1 : a1.length + r1.length = rest.length + 1 := by
        have h := congrArg List.length h1
        simpa [List.length_append] using h
      have hlen2 : b1.length + r2.length = r1.length := by
        have h := congrArg List.length h2
        simpa [List.length_append] using h
      have hlt : r2.length < n := by
        rw [← hn]; simp only [List.length_cons]
        have : 0 < a1.length := List.length_pos_of_ne_nil ha1_ne
        omega
      have ih' := ih r2.length hlt r2 hr2_head rfl
      have hb1_ne_of_r2 : r2 ≠ [] → b1 ≠ [] := by
        intro hne
        cases hr1 : r1 with
        | nil => simp [r2, hr1] at hne
        | cons c rest' =>
          have hf := head_dropWhile_false hr1
          simp only [decide_eq_false_iff_not] at hf
          have hgt : i < c := by omega
          simp [b1, hr1, hgt]
      have hsp : splitPairs i (a :: rest) = (a1, b1) :: splitPairs i r2 := by
        rw [splitPairs]
      simp only [hsp]
      constructor
      · intro ab hab
        simp only [List.mem_cons] at hab
        rcases hab with rfl | hab
        · exact ⟨ha1_ne, ha1_le, hb1_gt⟩
        · exact ih'.1 ab hab
      · intro t ht
        cases t with
        | zero =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at ht
          have hne : r2 ≠ [] := by intro heq; simp [heq, splitPairs] at ht
          simpa using hb1_ne_of_r2 hne
        | succ t' =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at ht
          simpa using ih'.2 t' ht

lemma decomp_exists {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    ∃ d : Decomp i, d.Valid ∧ d.toList = l := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hi
  have hi_not_pre : i ∉ pre := fun h => (List.nodup_append.mp hnd).2.2 i h i (by simp) rfl
  have hi_not_suf : i ∉ suf := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  set Lr := pre.reverse.takeWhile (fun x => decide (x ≤ i))
  set Pr := pre.reverse.dropWhile (fun x => decide (x ≤ i))
  set P := Pr.reverse
  set L := Lr.reverse
  have hPL : P ++ L = pre := by
    have h : Lr ++ Pr = pre.reverse := List.takeWhile_append_dropWhile
    have hrev := congrArg List.reverse h
    simpa [P, L, List.reverse_append] using hrev
  have hL_lt : ∀ x ∈ L, x < i := by
    intro x hx
    have hx_pre : x ∈ pre := by rw [← hPL]; exact List.mem_append_right _ hx
    have hne : x ≠ i := fun h => hi_not_pre (h ▸ hx_pre)
    have hmem : x ∈ Lr := by simpa [L] using hx
    have hle : x ≤ i := by simpa using List.mem_takeWhile_imp hmem
    omega
  have hP_last : P = [] ∨ ∃ p, P.getLast? = some p ∧ i < p := by
    cases hPr : Pr with
    | nil => left; simp [P, hPr]
    | cons p rest =>
      right
      have hf := head_dropWhile_false hPr
      simp only [decide_eq_false_iff_not] at hf
      refine ⟨p, ?_, by omega⟩
      simp [P, hPr]
  set R := suf.takeWhile (fun x => decide (x ≤ i))
  set rest1 := suf.dropWhile (fun x => decide (x ≤ i))
  set B0 := rest1.takeWhile (fun x => decide (i < x))
  set tail := rest1.dropWhile (fun x => decide (i < x))
  have hR_app : R ++ rest1 = suf := List.takeWhile_append_dropWhile
  have hB_app : B0 ++ tail = rest1 := List.takeWhile_append_dropWhile
  have hR_lt : ∀ x ∈ R, x < i := by
    intro x hx
    have hx_suf : x ∈ suf := by rw [← hR_app]; exact List.mem_append_left _ hx
    have hne : x ≠ i := fun h => hi_not_suf (h ▸ hx_suf)
    have hle : x ≤ i := by simpa using List.mem_takeWhile_imp hx
    omega
  have hB0_gt : ∀ x ∈ B0, i < x := fun x hx => by
    simpa using List.mem_takeWhile_imp hx
  have htail_head : ∀ a rest, tail = a :: rest → a ≤ i := by
    intro a rest hcons
    have hf := head_dropWhile_false hcons
    simp only [decide_eq_false_iff_not] at hf
    omega
  have hB0_empty : B0 = [] → tail = [] := by
    intro hB0e
    cases hr1 : rest1 with
    | nil => simp [tail, hr1]
    | cons c rest =>
      have hf := head_dropWhile_false hr1
      simp only [decide_eq_false_iff_not] at hf
      have hgt : i < c := by omega
      have hne : B0 ≠ [] := by simp [B0, hr1, hgt]
      exact (hne hB0e).elim
  have hp := splitPairs_props i tail htail_head
  refine ⟨⟨P, L, R, B0, splitPairs i tail⟩, ?_, ?_⟩
  · refine ⟨hP_last, hL_lt, hR_lt, ?_, hB0_gt, ?_, ?_, ?_, hp.2⟩
    · intro hB0e; simp [hB0_empty hB0e, splitPairs]
    · intro ab hab; exact (hp.1 ab hab).1
    · intro ab hab x hx
      have hle := (hp.1 ab hab).2.1 x hx
      have hx_tail : x ∈ tail := by
        rw [← splitPairs_flatMap i tail]
        exact List.mem_flatMap.mpr ⟨ab, hab, List.mem_append_left _ hx⟩
      have hx_suf : x ∈ suf := by
        rw [← hR_app, ← hB_app]
        exact List.mem_append_right _ (List.mem_append_right _ hx_tail)
      have hne : x ≠ i := fun h => hi_not_suf (h ▸ hx_suf)
      omega
    · intro ab hab; exact (hp.1 ab hab).2.2
  · simp only [Decomp.toList, Decomp.A0, Decomp.tailList, splitPairs_flatMap]
    calc P ++ (L ++ [i] ++ R) ++ B0 ++ tail
        = (P ++ L) ++ (i :: (R ++ (B0 ++ tail))) := by simp [List.append_assoc]
      _ = pre ++ i :: suf := by rw [hPL, hB_app, hR_app]

/-- Two lists split by a predicate `(≤ i)` vs `(> i)` agree if their maximal prefixes agree. -/
lemma split_pred_eq {p : ℕ → Prop} {a1 b1 a2 b2 : List ℕ}
    (heq : a1 ++ b1 = a2 ++ b2)
    (ha1 : ∀ x ∈ a1, p x) (ha2 : ∀ x ∈ a2, p x)
    (hb1 : ∀ x rest, b1 = x :: rest → ¬ p x)
    (hb2 : ∀ x rest, b2 = x :: rest → ¬ p x) :
    a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact ⟨rfl, heq⟩
    | cons y ys =>
      simp only [List.nil_append, List.cons_append] at heq
      exact (hb1 y (ys ++ b2) heq (ha2 y (by simp))).elim
  | cons x xs ih =>
    cases a2 with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      exact (hb2 x (xs ++ b1) heq.symm (ha1 x (by simp))).elim
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      have ⟨h1, h2⟩ := ih htail (fun z hz => ha1 z (by simp [hz])) (fun z hz => ha2 z (by simp [hz]))
      exact ⟨congrArg (x :: ·) h1, h2⟩

lemma pairs_unique {i : ℕ} :
    ∀ (ps1 ps2 : List (List ℕ × List ℕ)),
      (ps1.flatMap fun ab => ab.1 ++ ab.2) = (ps2.flatMap fun ab => ab.1 ++ ab.2) →
      (∀ ab ∈ ps1, ab.1 ≠ [] ∧ (∀ x ∈ ab.1, x < i) ∧ (∀ x ∈ ab.2, i < x)) →
      (∀ (t : ℕ) (ht : t + 1 < ps1.length), (ps1[t]).2 ≠ []) →
      (∀ ab ∈ ps2, ab.1 ≠ [] ∧ (∀ x ∈ ab.1, x < i) ∧ (∀ x ∈ ab.2, i < x)) →
      (∀ (t : ℕ) (ht : t + 1 < ps2.length), (ps2[t]).2 ≠ []) →
      ps1 = ps2
  | [], [], _, _, _, _, _ => rfl
  | [], (a, b) :: rest, heq, _, _, h2, _ => by
    have hne := (h2 (a, b) (by simp)).1
    simp only [List.flatMap_nil, List.flatMap_cons] at heq
    have : a = [] := by
      cases a with
      | nil => rfl
      | cons _ _ => simp at heq
    exact (hne this).elim
  | (a, b) :: rest, [], heq, h1, _, _, _ => by
    have hne := (h1 (a, b) (by simp)).1
    simp only [List.flatMap_nil, List.flatMap_cons] at heq
    have : a = [] := by
      cases a with
      | nil => rfl
      | cons _ _ => simp at heq
    exact (hne this).elim
  | (a1, b1) :: r1, (a2, b2) :: r2, heq, h1, hb1, h2, hb2 => by
    simp only [List.flatMap_cons, List.append_assoc] at heq
    have head_gt1 : ∀ x rest, b1 ++ r1.flatMap (fun ab => ab.1 ++ ab.2) = x :: rest → ¬ (x < i) := by
      intro x rest hcons
      cases hb1_e : b1 with
      | nil =>
        cases r1 with
        | nil => simp [hb1_e] at hcons
        | cons _ _ =>
          have := hb1 0 (by simp)
          simp [hb1_e] at this
      | cons y ys =>
        rw [hb1_e, List.cons_append, List.cons.injEq] at hcons
        have hy := (h1 (a1, b1) (by simp)).2.2 y (by simp [hb1_e])
        omega
    have head_gt2 : ∀ x rest, b2 ++ r2.flatMap (fun ab => ab.1 ++ ab.2) = x :: rest → ¬ (x < i) := by
      intro x rest hcons
      cases hb2_e : b2 with
      | nil =>
        cases r2 with
        | nil => simp [hb2_e] at hcons
        | cons _ _ =>
          have := hb2 0 (by simp)
          simp [hb2_e] at this
      | cons y ys =>
        rw [hb2_e, List.cons_append, List.cons.injEq] at hcons
        have hy := (h2 (a2, b2) (by simp)).2.2 y (by simp [hb2_e])
        omega
    have ⟨ha_eq, hrest1⟩ := split_pred_eq (p := (· < i)) heq
      (h1 (a1, b1) (by simp)).2.1 (h2 (a2, b2) (by simp)).2.1 head_gt1 head_gt2
    have head_lt1 : ∀ x rest, r1.flatMap (fun ab => ab.1 ++ ab.2) = x :: rest → ¬ (i < x) := by
      intro x rest hcons
      cases r1 with
      | nil => simp at hcons
      | cons p1 ps1' =>
        simp only [List.flatMap_cons] at hcons
        cases ha : p1.1 with
        | nil => exact ((h1 p1 (by simp)).1 ha).elim
        | cons y ys =>
          rw [ha, List.append_assoc, List.cons_append, List.cons.injEq] at hcons
          have hy := (h1 p1 (by simp)).2.1 y (by simp [ha])
          omega
    have head_lt2 : ∀ x rest, r2.flatMap (fun ab => ab.1 ++ ab.2) = x :: rest → ¬ (i < x) := by
      intro x rest hcons
      cases r2 with
      | nil => simp at hcons
      | cons p2 ps2' =>
        simp only [List.flatMap_cons] at hcons
        cases ha : p2.1 with
        | nil => exact ((h2 p2 (by simp)).1 ha).elim
        | cons y ys =>
          rw [ha, List.append_assoc, List.cons_append, List.cons.injEq] at hcons
          have hy := (h2 p2 (by simp)).2.1 y (by simp [ha])
          omega
    have ⟨hb_eq, hrest2⟩ := split_pred_eq (p := (i < ·)) hrest1
      (h1 (a1, b1) (by simp)).2.2 (h2 (a2, b2) (by simp)).2.2 head_lt1 head_lt2
    have hr_eq := pairs_unique r1 r2 hrest2
      (fun ab hab => h1 ab (by simp [hab]))
      (fun t ht => by simpa using hb1 (t + 1) (by simp; omega))
      (fun ab hab => h2 ab (by simp [hab]))
      (fun t ht => by simpa using hb2 (t + 1) (by simp; omega))
    subst ha_eq hb_eq hr_eq
    rfl

lemma decomp_unique {i : ℕ} {d1 d2 : Decomp i} (hv1 : d1.Valid) (hv2 : d2.Valid)
    (heq : d1.toList = d2.toList) (hnd : d1.toList.Nodup) : d1 = d2 := by
  -- Split around the unique occurrence of `i`
  have hi_not_pre1 : i ∉ d1.P ++ d1.L := by
    have h1 : d1.toList = (d1.P ++ d1.L) ++ i :: (d1.R ++ d1.B0 ++ d1.tailList) := by
      simp [Decomp.toList, Decomp.A0, List.append_assoc]
    rw [h1] at hnd
    intro hm
    exact (List.nodup_append.mp hnd).2.2 i hm i (by simp) rfl
  have hi_not_pre2 : i ∉ d2.P ++ d2.L := by
    have h2 : d2.toList = (d2.P ++ d2.L) ++ i :: (d2.R ++ d2.B0 ++ d2.tailList) := by
      simp [Decomp.toList, Decomp.A0, List.append_assoc]
    rw [heq, h2] at hnd
    intro hm
    exact (List.nodup_append.mp hnd).2.2 i hm i (by simp) rfl
  have hsplit : (d1.P ++ d1.L) ++ i :: (d1.R ++ d1.B0 ++ d1.tailList) =
      (d2.P ++ d2.L) ++ i :: (d2.R ++ d2.B0 ++ d2.tailList) := by
    simpa [Decomp.toList, Decomp.A0, List.append_assoc] using heq
  have ⟨hpre_eq, hsuf_eq⟩ := split_pred_eq (p := (· ≠ i)) hsplit
    (fun x hx hxi => hi_not_pre1 (hxi ▸ hx))
    (fun x hx hxi => hi_not_pre2 (hxi ▸ hx))
    (fun x _ hc => by simp only [List.cons.injEq] at hc; exact not_not.mpr hc.1.symm)
    (fun x _ hc => by simp only [List.cons.injEq] at hc; exact not_not.mpr hc.1.symm)
  simp only [List.cons.injEq, true_and] at hsuf_eq
  -- Reverse `P ++ L` to get `L.reverse ++ P.reverse` and split by `(< i)`
  have hrev_eq : d1.L.reverse ++ d1.P.reverse = d2.L.reverse ++ d2.P.reverse := by
    have := congrArg List.reverse hpre_eq
    simpa [List.reverse_append] using this
  have hPr_head : ∀ (d : Decomp i), d.Valid → ∀ x rest, d.P.reverse = x :: rest → ¬ (x < i) := by
    intro d hv x rest hc
    rcases hv.hP with hPe | ⟨p, hp, hgt⟩
    · simp [hPe] at hc
    · have : d.P.reverse.head? = some p := by simpa [List.head?_reverse] using hp
      rw [hc] at this
      simp only [List.head?_cons, Option.some.injEq] at this
      omega
  have ⟨hLr_eq, hPr_eq⟩ := split_pred_eq (p := (· < i)) hrev_eq
    (fun x hx => hv1.hL x (by simpa using hx))
    (fun x hx => hv2.hL x (by simpa using hx))
    (hPr_head d1 hv1) (hPr_head d2 hv2)
  have hL_eq : d1.L = d2.L := by simpa using congrArg List.reverse hLr_eq
  have hP_eq : d1.P = d2.P := by simpa using congrArg List.reverse hPr_eq
  -- Split `R ++ (B0 ++ tailList)` by `(< i)`
  have hsuf_eq' : d1.R ++ (d1.B0 ++ d1.tailList) = d2.R ++ (d2.B0 ++ d2.tailList) := by
    simpa [List.append_assoc] using hsuf_eq
  have hBtail_head : ∀ (d : Decomp i), d.Valid → ∀ x rest, d.B0 ++ d.tailList = x :: rest → ¬ (x < i) := by
    intro d hv x rest hc
    cases hB0 : d.B0 with
    | nil =>
      have hp := hv.hB0_empty hB0
      simp [hB0, Decomp.tailList, hp] at hc
    | cons y ys =>
      rw [hB0, List.cons_append, List.cons.injEq] at hc
      have := hv.hB0_gt y (by simp [hB0])
      omega
  have ⟨hR_eq, hBt_eq⟩ := split_pred_eq (p := (· < i)) hsuf_eq'
    hv1.hR hv2.hR (hBtail_head d1 hv1) (hBtail_head d2 hv2)
  -- Split `B0 ++ tailList` by `(i < ·)`
  have htail_head : ∀ (d : Decomp i), d.Valid → ∀ x rest, d.tailList = x :: rest → ¬ (i < x) := by
    intro d hv x rest hc
    cases hp : d.pairs with
    | nil => simp [Decomp.tailList, hp] at hc
    | cons ab restp =>
      simp only [Decomp.tailList, hp, List.flatMap_cons] at hc
      cases ha : ab.1 with
      | nil => exact (hv.hpairs_A_ne ab (by simp [hp]) ha).elim
      | cons y ys =>
        rw [ha, List.append_assoc, List.cons_append, List.cons.injEq] at hc
        have := hv.hpairs_A_lt ab (by simp [hp]) y (by simp [ha])
        omega
  have ⟨hB0_eq, htail_eq⟩ := split_pred_eq (p := (i < ·)) hBt_eq
    hv1.hB0_gt hv2.hB0_gt (htail_head d1 hv1) (htail_head d2 hv2)
  have hpairs_eq := pairs_unique d1.pairs d2.pairs htail_eq
    (fun ab hab => ⟨hv1.hpairs_A_ne ab hab, hv1.hpairs_A_lt ab hab, hv1.hpairs_B_gt ab hab⟩)
    hv1.hpairs_B_ne
    (fun ab hab => ⟨hv2.hpairs_A_ne ab hab, hv2.hpairs_A_lt ab hab, hv2.hpairs_B_gt ab hab⟩)
    hv2.hpairs_B_ne
  cases d1; cases d2
  simp only at hP_eq hL_eq hR_eq hB0_eq hpairs_eq
  subst hP_eq hL_eq hR_eq hB0_eq hpairs_eq
  rfl

/-! ## Section 3: The involution `applyE` on `Decomp i` -/

lemma Decomp.toList_eq_parts {i : ℕ} (d : Decomp i) :
    d.toList = d.P ++ d.L ++ [i] ++ d.R ++ (d.B0 ++ d.tailList) := by
  simp [Decomp.toList, Decomp.A0, List.append_assoc]

lemma Decomp.Valid.P_last_sep {i : ℕ} {d : Decomp i} (hv : d.Valid)
    {x y : ℕ} (hx : x ∈ d.P) (hxlt : x < i)
    (hy : y ∈ d.A0 ++ d.B0 ++ d.tailList) :
    ∃ p ∈ d.P, i < p ∧ Before d.toList x p ∧ Before d.toList p y := by
  rcases hv.hP with hPe | ⟨p, hp, hpgt⟩
  · simp [hPe] at hx
  · have hp_mem : p ∈ d.P := List.mem_of_getLast? hp
    have hP_split : d.P = d.P.dropLast ++ [p] := by
      have hne : d.P ≠ [] := by intro h; simp [h] at hp
      have hlast : d.P.getLast hne = p := by
        rw [List.getLast?_eq_some_getLast hne] at hp
        exact Option.some.inj hp
      simpa [hlast] using (List.dropLast_append_getLast hne).symm
    have hx_drop : x ∈ d.P.dropLast := by
      rw [hP_split, List.mem_append, List.mem_singleton] at hx
      rcases hx with h | rfl
      · exact h
      · omega
    have hxp : Before d.P x p := by
      rw [hP_split]
      exact before_append_cross hx_drop (by simp)
    have hto : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
      simp [Decomp.toList, List.append_assoc]
    refine ⟨p, hp_mem, hpgt, ?_, ?_⟩
    · rw [hto]; exact before_append_left hxp
    · rw [hto]; exact before_append_cross hp_mem hy

lemma Decomp.Valid.B0_nonempty_of_tail {i : ℕ} {d : Decomp i} (hv : d.Valid)
    {x : ℕ} (hx : x ∈ d.tailList) : d.B0 ≠ [] := by
  intro hB0
  have hp := hv.hB0_empty hB0
  simp [Decomp.tailList, hp] at hx

lemma Decomp.Valid.mem_B0_or_tail {i : ℕ} {d : Decomp i} (hv : d.Valid)
    {x : ℕ} (hx : x ∈ d.B0 ++ d.tailList) (hxlt : x < i) : x ∈ d.tailList := by
  rw [List.mem_append] at hx
  rcases hx with hB | hT
  · have := hv.hB0_gt x hB; omega
  · exact hT

lemma Decomp.Valid.mem_tail_of_B0_ne {i : ℕ} {d : Decomp i} (hv : d.Valid)
    {x y : ℕ} (hx : x ∈ d.P ++ d.A0) (hy : y ∈ d.tailList) :
    ∃ b ∈ d.B0, i < b ∧ Before d.toList x b ∧ Before d.toList b y := by
  have hne := hv.B0_nonempty_of_tail hy
  obtain ⟨b, bs, hB0⟩ := List.exists_cons_of_ne_nil hne
  have hb : b ∈ d.B0 := by simp [hB0]
  refine ⟨b, hb, hv.hB0_gt b hb, ?_, ?_⟩
  · have h1 : d.toList = ((d.P ++ d.A0) ++ d.B0) ++ d.tailList := by
      simp [Decomp.toList, List.append_assoc]
    rw [h1]; exact before_append_left (before_append_cross hx hb)
  · have h1 : d.toList = (d.P ++ d.A0 ++ d.B0) ++ d.tailList := by
      simp [Decomp.toList, List.append_assoc]
    rw [h1]; exact before_append_cross (List.mem_append_right _ hb) hy

def Decomp.applyE {i : ℕ} (d : Decomp i) : Decomp i :=
  if d.L ≠ [] ∧ d.R = [] then { d with L := [], R := d.L }
  else if d.L = [] ∧ d.R ≠ [] then { d with L := d.R, R := [] }
  else d

lemma Decomp.applyE_valid {i : ℕ} {d : Decomp i} (hv : d.Valid) : d.applyE.Valid := by
  unfold Decomp.applyE
  split_ifs with h1 h2
  · exact ⟨hv.hP, by simp, hv.hL, hv.hB0_empty, hv.hB0_gt, hv.hpairs_A_ne, hv.hpairs_A_lt,
      hv.hpairs_B_gt, hv.hpairs_B_ne⟩
  · exact ⟨hv.hP, hv.hR, by simp, hv.hB0_empty, hv.hB0_gt, hv.hpairs_A_ne, hv.hpairs_A_lt,
      hv.hpairs_B_gt, hv.hpairs_B_ne⟩
  · exact hv

lemma Decomp.applyE_involutive {i : ℕ} (d : Decomp i) : d.applyE.applyE = d := by
  cases d with
  | mk P L R B0 pairs =>
    cases L <;> cases R <;> simp [Decomp.applyE]

lemma Decomp.applyE_toList_perm {i : ℕ} (d : Decomp i) : d.applyE.toList.Perm d.toList := by
  unfold Decomp.applyE
  split_ifs with h1 h2
  · rcases h1 with ⟨_, hR⟩
    simp only [Decomp.toList, Decomp.A0, hR, List.append_nil, List.nil_append]
    exact ((List.Perm.refl d.P).append (List.perm_append_comm)).append (List.Perm.refl _) |>.append (List.Perm.refl _)
  · rcases h2 with ⟨hL, _⟩
    simp only [Decomp.toList, Decomp.A0, hL, List.append_nil, List.nil_append]
    exact ((List.Perm.refl d.P).append (List.perm_append_comm)).append (List.Perm.refl _) |>.append (List.Perm.refl _)
  · exact List.Perm.refl _

lemma Decomp.applyE_toList_nodup {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup) :
    d.applyE.toList.Nodup :=
  d.applyE_toList_perm.nodup_iff.mpr hnd

lemma before_move_singleton {u v w : List ℕ} {i x y : ℕ}
    (hnd : (u ++ v ++ [i] ++ w).Nodup) (hx : x ≠ i) (hy : y ≠ i) :
    Before (u ++ [i] ++ v ++ w) x y ↔ Before (u ++ v ++ [i] ++ w) x y := by
  have hperm : (u ++ [i] ++ v ++ w).Perm (u ++ v ++ [i] ++ w) := by
    have h1 : ([i] ++ v).Perm (v ++ [i]) := List.perm_append_comm
    simpa [List.append_assoc] using ((List.Perm.refl u).append h1).append (List.Perm.refl w)
  have hnd' : (u ++ [i] ++ v ++ w).Nodup := hperm.nodup_iff.mpr hnd
  have h1 : u ++ [i] ++ v ++ w = (u ++ [i]) ++ (v ++ w) := by simp [List.append_assoc]
  have h2 : u ++ v ++ [i] ++ w = u ++ (v ++ ([i] ++ w)) := by simp [List.append_assoc]
  have hnd1' : ((u ++ [i]) ++ (v ++ w)).Nodup := by rwa [← h1]
  have hnd2' : (u ++ (v ++ ([i] ++ w))).Nodup := by rwa [← h2]
  have hnd_ui : (u ++ [i]).Nodup := (List.nodup_append.mp hnd1').1
  have hnd_vw : (v ++ w).Nodup := (List.nodup_append.mp hnd1').2.1
  have hnd_viw : (v ++ ([i] ++ w)).Nodup := (List.nodup_append.mp hnd2').2.1
  have hnd_iw : ([i] ++ w).Nodup := (List.nodup_append.mp hnd_viw).2.1
  rw [h1, h2, before_append_iff hnd1', before_append_iff hnd2',
      before_append_iff hnd_ui, before_append_iff hnd_vw,
      before_append_iff hnd_viw, before_append_iff hnd_iw]
  have hbi : ¬ Before [i] x y := by
    rintro ⟨p, q, hp, hq, hpq, _, _⟩; simp at hp hq; omega
  simp only [List.mem_append, List.mem_singleton, hx, hy, or_false, false_or, and_false,
    false_and, hbi]

lemma Decomp.before_applyE_of_ne {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup)
    {x y : ℕ} (hx : x ≠ i) (hy : y ≠ i) :
    Before d.applyE.toList x y ↔ Before d.toList x y := by
  unfold Decomp.applyE
  split_ifs with h1 h2
  · rcases h1 with ⟨_, hR⟩
    have hA : d.toList = d.P ++ d.L ++ [i] ++ (d.B0 ++ d.tailList) := by
      simp [Decomp.toList, Decomp.A0, hR, List.append_assoc]
    have hB : ({ d with L := [], R := d.L } : Decomp i).toList =
        d.P ++ [i] ++ d.L ++ (d.B0 ++ d.tailList) := by
      simp [Decomp.toList, Decomp.A0, Decomp.tailList, List.append_assoc]
    rw [hA] at hnd
    rw [hA, hB]
    exact before_move_singleton hnd hx hy
  · rcases h2 with ⟨hL, _⟩
    have hA : d.toList = d.P ++ [i] ++ d.R ++ (d.B0 ++ d.tailList) := by
      simp [Decomp.toList, Decomp.A0, hL, List.append_assoc]
    have hB : ({ d with L := d.R, R := [] } : Decomp i).toList =
        d.P ++ d.R ++ [i] ++ (d.B0 ++ d.tailList) := by
      simp [Decomp.toList, Decomp.A0, Decomp.tailList, List.append_assoc]
    have hndB : (d.P ++ d.R ++ [i] ++ (d.B0 ++ d.tailList)).Nodup := by
      have hperm : (d.P ++ d.R ++ [i] ++ (d.B0 ++ d.tailList)).Perm
          (d.P ++ [i] ++ d.R ++ (d.B0 ++ d.tailList)) := by
        simpa [List.append_assoc] using
          ((List.Perm.refl d.P).append (List.perm_append_comm (l₁ := d.R) (l₂ := [i]))).append
            (List.Perm.refl (d.B0 ++ d.tailList))
      rw [hA] at hnd
      exact hperm.nodup_iff.mpr hnd
    rw [hA, hB]
    exact (before_move_singleton hndB hx hy).symm
  · rfl

lemma Decomp.before_i_iff_of_not_LR {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup) {x : ℕ}
    (hx : x ∉ d.L ++ d.R) :
    (Before d.applyE.toList x i ↔ Before d.toList x i) ∧
    (Before d.applyE.toList i x ↔ Before d.toList i x) := by
  have hndE := d.applyE_toList_nodup hnd
  have hne_LR : ∀ d' : Decomp i, d'.P = d.P → d'.B0 = d.B0 → d'.pairs = d.pairs →
      (d'.L ++ d'.R).Perm (d.L ++ d.R) → d'.toList.Nodup →
      (Before d'.toList x i ↔ x ∈ d.P) ∧ (Before d'.toList i x ↔ x ∈ d.B0 ++ d.tailList) := by
    intro d' hP hB hp hLR hnd'
    have hx' : x ∉ d'.L ++ d'.R := fun h => hx (hLR.mem_iff.mp h)
    have htail : d'.tailList = d.tailList := by simp [Decomp.tailList, hp]
    have hsplit : d'.toList = (d.P ++ d'.L) ++ [i] ++ (d'.R ++ (d.B0 ++ d.tailList)) := by
      simp [Decomp.toList, Decomp.A0, hP, hB, htail, List.append_assoc]
    have hnd1 : ((d.P ++ d'.L) ++ [i]).Nodup := by
      rw [hsplit] at hnd'; exact (List.nodup_append.mp hnd').1
    have hi_not_L : i ∉ d.P ++ d'.L := fun hm =>
      (List.nodup_append.mp hnd1).2.2 i hm i (by simp) rfl
    have hi_not_R : i ∉ d'.R ++ (d.B0 ++ d.tailList) := fun hm => by
      rw [hsplit] at hnd'
      exact (List.nodup_append.mp hnd').2.2 i (by simp) i hm rfl
    have hbi : ¬ Before [i] x i := by rintro ⟨p, q, hp, hq, hpq, _, _⟩; simp at hp hq; omega
    have hbi' : ¬ Before [i] i x := by rintro ⟨p, q, hp, hq, hpq, _, _⟩; simp at hp hq; omega
    constructor
    · rw [hsplit, before_append_iff (by simpa [hsplit] using hnd'), before_append_iff hnd1]
      have h1 : ¬ Before (d.P ++ d'.L) x i := fun h => hi_not_L h.mem_right
      have h2 : ¬ Before (d'.R ++ (d.B0 ++ d.tailList)) x i := fun h => hi_not_R h.mem_right
      constructor
      · rintro ((hPL | hbi0 | ⟨hxPL, _⟩) | hR | ⟨_, hiR⟩)
        · exact (h1 hPL).elim
        · exact (hbi hbi0).elim
        · rw [List.mem_append] at hxPL
          rcases hxPL with h | h
          · exact h
          · exact (hx' (List.mem_append_left _ h)).elim
        · exact (h2 hR).elim
        · exact (hi_not_R hiR).elim
      · intro hxP
        exact Or.inl (Or.inr (Or.inr ⟨List.mem_append_left _ hxP, by simp⟩))
    · rw [hsplit, before_append_iff (by simpa [hsplit] using hnd'), before_append_iff hnd1]
      have h1 : ¬ Before (d.P ++ d'.L) i x := fun h => hi_not_L h.mem_left
      have h2 : ¬ Before (d'.R ++ (d.B0 ++ d.tailList)) i x := fun h => hi_not_R h.mem_left
      constructor
      · rintro ((hPL | hbi0 | ⟨hiPL, _⟩) | hR | ⟨_, hxR⟩)
        · exact (h1 hPL).elim
        · exact (hbi' hbi0).elim
        · exact (hi_not_L hiPL).elim
        · exact (h2 hR).elim
        · rw [List.mem_append] at hxR
          rcases hxR with h | h
          · exact (hx' (List.mem_append_right _ h)).elim
          · exact h
      · intro hxB
        exact Or.inr (Or.inr ⟨by simp, List.mem_append_right _ hxB⟩)
  have hd0 := hne_LR d rfl rfl rfl (List.Perm.refl _) hnd
  have hdE : (Before d.applyE.toList x i ↔ x ∈ d.P) ∧
      (Before d.applyE.toList i x ↔ x ∈ d.B0 ++ d.tailList) := by
    apply hne_LR d.applyE
    · unfold Decomp.applyE; split_ifs <;> rfl
    · unfold Decomp.applyE; split_ifs <;> rfl
    · unfold Decomp.applyE; split_ifs <;> rfl
    · unfold Decomp.applyE; split_ifs with h1 h2
      · simp [h1.2]
      · simp [h2.1]
      · exact List.Perm.refl _
    · exact hndE
  exact ⟨hdE.1.trans hd0.1.symm, hdE.2.trans hd0.2.symm⟩

lemma Decomp.hasBigAscBefore_applyE {i : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) (c : ℕ) :
    HasBigAscBefore (i + 1) d.applyE.toList c ↔ HasBigAscBefore (i + 1) d.toList c := by
  constructor <;> rintro ⟨u, v, huv, hvc, hu, hlt⟩
  · have hui : u ≠ i := by omega
    have hvi : v ≠ i := by omega
    have hv_not_LR : v ∉ d.L ++ d.R := by
      intro hm; rw [List.mem_append] at hm
      rcases hm with h | h
      · have := hv.hL v h; omega
      · have := hv.hR v h; omega
    refine ⟨u, v, (d.before_applyE_of_ne hnd hui hvi).mp huv, ?_, hu, hlt⟩
    by_cases hci : c = i
    · subst hci; exact (d.before_i_iff_of_not_LR hnd hv_not_LR).1.mp hvc
    · exact (d.before_applyE_of_ne hnd hvi hci).mp hvc
  · have hui : u ≠ i := by omega
    have hvi : v ≠ i := by omega
    have hv_not_LR : v ∉ d.L ++ d.R := by
      intro hm; rw [List.mem_append] at hm
      rcases hm with h | h
      · have := hv.hL v h; omega
      · have := hv.hR v h; omega
    refine ⟨u, v, (d.before_applyE_of_ne hnd hui hvi).mpr huv, ?_, hu, hlt⟩
    by_cases hci : c = i
    · subst hci; exact (d.before_i_iff_of_not_LR hnd hv_not_LR).1.mpr hvc
    · exact (d.before_applyE_of_ne hnd hvi hci).mpr hvc

lemma Decomp.separated_applyE_of_ne {i : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) {a c y : ℕ} (hc : c ≠ i) (hy : y ≠ i) (hca : c < a) (hya : y < a) :
    Separated d.applyE.toList a c y ↔ Separated d.toList a c y := by
  have hndE := d.applyE_toList_nodup hnd
  have hvE := d.applyE_valid hv
  have dir : ∀ (d1 : Decomp i), d1.Valid → d1.toList.Nodup →
      Separated d1.toList a c y → Separated d1.applyE.toList a c y := by
    intro d1 hv1 hnd1 ⟨w, hcw, hwy, haw⟩
    by_cases hwi : w = i
    · subst w
      have hci : c < i := by omega
      have hyi : y < i := by omega
      unfold Decomp.applyE
      split_ifs with h1 h2
      · -- L ≠ [], R = []: d1 = P ++ L ++ [i] ++ (B0 ++ tail), y ∈ B0 ++ tail, so y ∈ tail, B0 separates!
        have hy_bt : y ∈ d1.B0 ++ d1.tailList := by
          have hsplit : d1.toList = (d1.P ++ d1.L ++ [i]) ++ (d1.B0 ++ d1.tailList) := by
            simp [Decomp.toList, Decomp.A0, h1.2, List.append_assoc]
          rw [hsplit, before_append_iff (by simpa [hsplit] using hnd1)] at hwy
          rcases hwy with hpre | hpost | ⟨_, hpost⟩
          · exfalso
            have hndp : (d1.P ++ d1.L ++ [i]).Nodup := by
              rw [hsplit] at hnd1; exact (List.nodup_append.mp hnd1).1
            rw [before_append_iff hndp] at hpre
            rcases hpre with hPL | hi1 | ⟨_, hyi1⟩
            · have hi_not : i ∉ d1.P ++ d1.L := fun hm =>
                (List.nodup_append.mp hndp).2.2 i hm i (by simp) rfl
              exact hi_not hPL.mem_left
            · exact hi1.not_singleton
            · simp only [List.mem_singleton] at hyi1; exact hy hyi1
          · exfalso
            have hi_not : i ∉ d1.B0 ++ d1.tailList := fun hm => by
              rw [hsplit] at hnd1
              exact (List.nodup_append.mp hnd1).2.2 i (by simp) i hm rfl
            exact hi_not hpost.mem_left
          · exact hpost
        have hy_tail : y ∈ d1.tailList := hv1.mem_B0_or_tail hy_bt hyi
        have hc_pre : c ∈ d1.P ++ d1.A0 := by
          have hsplit : d1.toList = (d1.P ++ d1.L ++ [i]) ++ (d1.B0 ++ d1.tailList) := by
            simp [Decomp.toList, Decomp.A0, h1.2, List.append_assoc]
          rw [hsplit, before_append_iff (by simpa [hsplit] using hnd1)] at hcw
          rcases hcw with hpre | hpost | ⟨_, hi_post⟩
          · have : c ∈ d1.P ++ d1.L ++ [i] := hpre.mem_left
            simpa [Decomp.A0, h1.2, List.append_assoc] using this
          · exfalso
            have hi_not : i ∉ d1.B0 ++ d1.tailList := fun hm => by
              rw [hsplit] at hnd1
              exact (List.nodup_append.mp hnd1).2.2 i (by simp) i hm rfl
            exact hi_not hpost.mem_right
          · exfalso
            have hi_not : i ∉ d1.B0 ++ d1.tailList := fun hm => by
              rw [hsplit] at hnd1
              exact (List.nodup_append.mp hnd1).2.2 i (by simp) i hm rfl
            exact hi_not hi_post
        obtain ⟨b, _, hbgt, hcb, hby⟩ := hv1.mem_tail_of_B0_ne hc_pre hy_tail
        have hbi : b ≠ i := by omega
        refine ⟨b, ?_, ?_, by omega⟩
        · have := (d1.before_applyE_of_ne hnd1 hc hbi).mpr hcb
          simpa [Decomp.applyE, h1] using this
        · have := (d1.before_applyE_of_ne hnd1 hbi hy).mpr hby
          simpa [Decomp.applyE, h1] using this
      · -- L = [], R ≠ []: d1 = P ++ [i] ++ R ++ (B0 ++ tail), c ∈ P, P.getLast separates!
        have hc_P : c ∈ d1.P := by
          have hsplit : d1.toList = d1.P ++ ([i] ++ d1.R ++ d1.B0 ++ d1.tailList) := by
            simp [Decomp.toList, Decomp.A0, h2.1, List.append_assoc]
          rw [hsplit, before_append_iff (by simpa [hsplit] using hnd1)] at hcw
          rcases hcw with hP | hrest | ⟨hP, _⟩
          · exfalso
            have hi_not : i ∉ d1.P := fun hm => by
              rw [hsplit] at hnd1
              exact (List.nodup_append.mp hnd1).2.2 i hm i (by simp) rfl
            exact hi_not hP.mem_right
          · exfalso
            have hndR : ([i] ++ (d1.R ++ d1.B0 ++ d1.tailList)).Nodup := by
              rw [hsplit] at hnd1
              simpa [List.append_assoc] using (List.nodup_append.mp hnd1).2.1
            have hrest' : Before ([i] ++ (d1.R ++ d1.B0 ++ d1.tailList)) c i := by
              simpa [List.append_assoc] using hrest
            rw [before_append_iff hndR] at hrest'
            rcases hrest' with h1' | h2' | ⟨hc1, _⟩
            · exact h1'.not_singleton
            · have hi_not : i ∉ d1.R ++ d1.B0 ++ d1.tailList := fun hm =>
                (List.nodup_append.mp hndR).2.2 i (by simp) i hm rfl
              exact hi_not h2'.mem_right
            · simp only [List.mem_singleton] at hc1; exact hc hc1
          · exact hP
        have hy_after : y ∈ d1.A0 ++ d1.B0 ++ d1.tailList := by
          have hsplit : d1.toList = d1.P ++ (d1.A0 ++ d1.B0 ++ d1.tailList) := by
            simp [Decomp.toList, List.append_assoc]
          rw [hsplit, before_append_iff (by simpa [hsplit] using hnd1)] at hwy
          rcases hwy with hP | hA | ⟨_, hA⟩
          · exfalso
            have hi_not : i ∉ d1.P := fun hm => by
              rw [hsplit] at hnd1
              exact (List.nodup_append.mp hnd1).2.2 i hm i (by simp [Decomp.A0]) rfl
            exact hi_not hP.mem_left
          · exact hA.mem_right
          · exact hA
        obtain ⟨p, _, hpgt, hcp, hpy⟩ := hv1.P_last_sep hc_P hci hy_after
        have hpi : p ≠ i := by omega
        refine ⟨p, ?_, ?_, by omega⟩
        · have := (d1.before_applyE_of_ne hnd1 hc hpi).mpr hcp
          simpa [Decomp.applyE, h1, h2] using this
        · have := (d1.before_applyE_of_ne hnd1 hpi hy).mpr hpy
          simpa [Decomp.applyE, h1, h2] using this
      · exact ⟨i, hcw, hwy, haw⟩
    · exact ⟨w, (d1.before_applyE_of_ne hnd1 hc hwi).mpr hcw,
        (d1.before_applyE_of_ne hnd1 hwi hy).mpr hwy, haw⟩
  constructor
  · intro h
    have := dir d.applyE hvE hndE h
    rwa [d.applyE_involutive] at this
  · exact dir d hv hnd

/-- Helper: in `d.toList`, if `b = i` and `a < i, c < i`, we can replace `b` with some `b' > i`
between `a` and `c`, EXCEPT when `L ≠ [] ∧ R ≠ []` (where `applyE = id`). -/
lemma Decomp.Valid.replace_b_eq_i {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hLR : d.L = [] ∨ d.R = []) {a c : ℕ} (hab : Before d.toList a i) (hbc : Before d.toList i c)
    (ha : a < i) (hc : c < i) :
    ∃ b', i < b' ∧ Before d.toList a b' ∧ Before d.toList b' c := by
  rcases hLR with hL | hR
  · -- L = []: a ∈ P, c ∈ R ++ B0 ++ tail, so P.getLast works!
    have haP : a ∈ d.P := by
      have hsplit : d.toList = d.P ++ ([i] ++ (d.R ++ d.B0 ++ d.tailList)) := by
        simp [Decomp.toList, Decomp.A0, hL, List.append_assoc]
      rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at hab
      rcases hab with hP | hrest | ⟨hP, _⟩
      · exfalso
        have hi_not : i ∉ d.P := fun hm => by
          rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).2.2 i hm i (by simp) rfl
        exact hi_not hP.mem_right
      · exfalso
        have hndR : ([i] ++ (d.R ++ d.B0 ++ d.tailList)).Nodup := by
          rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).2.1
        rw [before_append_iff hndR] at hrest
        rcases hrest with h1 | h2 | ⟨ha1, _⟩
        · exact h1.not_singleton
        · have hi_not : i ∉ d.R ++ d.B0 ++ d.tailList := fun hm =>
            (List.nodup_append.mp hndR).2.2 i (by simp) i hm rfl
          exact hi_not h2.mem_right
        · simp only [List.mem_singleton] at ha1; omega
      · exact hP
    have hc_after : c ∈ d.A0 ++ d.B0 ++ d.tailList := by
      have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
        simp [Decomp.toList, List.append_assoc]
      rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at hbc
      rcases hbc with hP | hA | ⟨_, hA⟩
      · exfalso
        have hi_not : i ∉ d.P := fun hm => by
          rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).2.2 i hm i (by simp [Decomp.A0]) rfl
        exact hi_not hP.mem_left
      · exact hA.mem_right
      · exact hA
    obtain ⟨p, _, hpgt, hap, hpc⟩ := hv.P_last_sep haP ha hc_after
    exact ⟨p, hpgt, hap, hpc⟩
  · -- R = []: a ∈ P ++ L, c ∈ B0 ++ tail ⇒ c ∈ tail, so B0 works!
    have ha_pre : a ∈ d.P ++ d.A0 := by
      have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
        simp [Decomp.toList, List.append_assoc]
      rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at hab
      rcases hab with h1 | h2 | ⟨h1, _⟩
      · exact h1.mem_left
      · exfalso
        have hi_not : i ∉ d.B0 ++ d.tailList := fun hm => by
          rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).2.2 i (by simp [Decomp.A0]) i hm rfl
        exact hi_not h2.mem_right
      · exact h1
    have hc_bt : c ∈ d.B0 ++ d.tailList := by
      have hsplit : d.toList = (d.P ++ d.L ++ [i]) ++ (d.B0 ++ d.tailList) := by
        simp [Decomp.toList, Decomp.A0, hR, List.append_assoc]
      rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at hbc
      rcases hbc with hpre | hpost | ⟨_, hpost⟩
      · exfalso
        have hndp : (d.P ++ d.L ++ [i]).Nodup := by
          rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).1
        rw [before_append_iff hndp] at hpre
        rcases hpre with hPL | hi1 | ⟨_, hci1⟩
        · have hi_not : i ∉ d.P ++ d.L := fun hm =>
            (List.nodup_append.mp hndp).2.2 i hm i (by simp) rfl
          exact hi_not hPL.mem_left
        · exact hi1.not_singleton
        · simp only [List.mem_singleton] at hci1; omega
      · exact hpost.mem_right
      · exact hpost
    have hc_tail := hv.mem_B0_or_tail hc_bt hc
    obtain ⟨b, _, hbgt, hab', hbc'⟩ := hv.mem_tail_of_B0_ne ha_pre hc_tail
    exact ⟨b, hbgt, hab', hbc'⟩

lemma Decomp.invGen_applyE_fwd {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hinv : InvGen (i + 1) (i + 1) d.toList) :
    InvGen i (i + 1) d.applyE.toList := by
  have hvE := d.applyE_valid hv
  have hndE := d.applyE_toList_nodup hnd
  intro a b c y hab hbc hcy hlt_ab hca hya
  by_cases hci : c = i
  · subst c
    have hb_not_LR : b ∉ d.L ++ d.R := by
      intro hm; rw [List.mem_append] at hm
      rcases hm with h | h
      · have := hv.hL b h; omega
      · have := hv.hR b h; omega
    have hab_d : Before d.toList a b := (d.before_applyE_of_ne hnd (by omega) (by omega)).mp hab
    have hbi_d : Before d.toList b i := (d.before_i_iff_of_not_LR hnd hb_not_LR).1.mp hbc
    have hL_empty : d.L = [] := by
      by_contra hLne
      obtain ⟨x, xs, hL⟩ := List.exists_cons_of_ne_nil hLne
      have hxL : x ∈ d.L := by simp [hL]
      have hxlt : x < i := hv.hL x hxL
      have hbx_d : Before d.toList b x := by
        have hbP : b ∈ d.P := by
          have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
            simp [Decomp.toList, List.append_assoc]
          have hbi' := hbi_d
          rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at hbi'
          rcases hbi' with hP | hA | ⟨hP, _⟩
          · exact hP.mem_left
          · exfalso
            have hA' : Before ((d.L ++ [i]) ++ (d.R ++ d.B0 ++ d.tailList)) b i := by
              simpa [Decomp.A0, List.append_assoc] using hA
            have hndA : ((d.L ++ [i]) ++ (d.R ++ d.B0 ++ d.tailList)).Nodup := by
              rw [hsplit] at hnd
              simpa [Decomp.A0, List.append_assoc] using (List.nodup_append.mp hnd).2.1
            rw [before_append_iff hndA] at hA'
            rcases hA' with hLi | hRbt | ⟨_, hiRbt⟩
            · have hbLi : b ∈ d.L ++ [i] := hLi.mem_left
              rw [List.mem_append, List.mem_singleton] at hbLi
              rcases hbLi with h | rfl
              · have := hv.hL b h; omega
              · omega
            · exact (List.nodup_append.mp hndA).2.2 i (by simp) i hRbt.mem_right rfl
            · exact (List.nodup_append.mp hndA).2.2 i (by simp) i hiRbt rfl
          · exact hP
        have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
          simp [Decomp.toList, List.append_assoc]
        rw [hsplit]; exact before_append_cross hbP (by simp [Decomp.A0, hxL])
      have hxi_d : Before d.toList x i := by
        have hsplit : d.toList = d.P ++ ((d.L ++ [i]) ++ (d.R ++ d.B0 ++ d.tailList)) := by
          simp [Decomp.toList, Decomp.A0, List.append_assoc]
        rw [hsplit]; exact before_append_right (before_append_left (before_append_cross hxL (by simp)))
      have hnotsep : ¬ Separated d.toList a x i := by
        rintro ⟨w, hxw, hwi, haw⟩
        have hwlt : w < i := by
          have hsplit : d.toList = (d.P ++ d.L) ++ ([i] ++ (d.R ++ d.B0 ++ d.tailList)) := by
            simp [Decomp.toList, Decomp.A0, List.append_assoc]
          have hw_PL : w ∈ d.P ++ d.L := by
            have hne_wi := hwi.ne hnd
            rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at hwi
            rcases hwi with hPL | hR | ⟨hPL, _⟩
            · exact hPL.mem_left
            · exfalso
              have hndR : ([i] ++ (d.R ++ d.B0 ++ d.tailList)).Nodup := by
                rw [hsplit] at hnd; exact (List.nodup_append.mp hnd).2.1
              rw [before_append_iff hndR] at hR
              rcases hR with h1 | h2 | ⟨hw1, _⟩
              · exact h1.not_singleton
              · exact (List.nodup_append.mp hndR).2.2 i (by simp) i h2.mem_right rfl
              · simp only [List.mem_singleton] at hw1; exact (hne_wi hw1).elim
            · exact hPL
          have hnotP : w ∉ d.P := fun hwP => by
            have hsplit2 : d.toList = d.P ++ (d.L ++ [i] ++ d.R ++ d.B0 ++ d.tailList) := by
              simp [Decomp.toList, Decomp.A0, List.append_assoc]
            have hwx : Before d.toList w x := by
              rw [hsplit2]; exact before_append_cross hwP (by simp [hxL])
            exact hxw.asymm hnd hwx
          rw [List.mem_append] at hw_PL
          rcases hw_PL with hP | hL'
          · exact (hnotP hP).elim
          · exact hv.hL w hL'
        omega
      have hiff := hinv a b x i hab_d hbx_d hxi_d hlt_ab (by omega) hca
      simp [hnotsep] at hiff
      omega
    have hR'_empty : d.applyE.R = [] := by
      unfold Decomp.applyE; simp [hL_empty]
      split_ifs with hR
      · exact hR
      · rfl
    have hy_bt : y ∈ d.B0 ++ d.tailList := by
      have hne_iy := hcy.ne hndE
      have hB0' : d.applyE.B0 = d.B0 := by unfold Decomp.applyE; split_ifs <;> rfl
      have htl' : d.applyE.tailList = d.tailList := by
        unfold Decomp.tailList Decomp.applyE; split_ifs <;> rfl
      have hsplit : d.applyE.toList = (d.applyE.P ++ d.applyE.L ++ [i]) ++ (d.B0 ++ d.tailList) := by
        simp [Decomp.toList, Decomp.A0, hR'_empty, hB0', htl', List.append_assoc]
      rw [hsplit, before_append_iff (by simpa [hsplit] using hndE)] at hcy
      rcases hcy with hpre | hpost | ⟨_, hpost⟩
      · exfalso
        have hndp : (d.applyE.P ++ d.applyE.L ++ [i]).Nodup := by
          rw [hsplit] at hndE; exact (List.nodup_append.mp hndE).1
        rw [before_append_iff hndp] at hpre
        rcases hpre with hPL | hi1 | ⟨_, hyi1⟩
        · exact (List.nodup_append.mp hndp).2.2 i hPL.mem_left i (by simp) rfl
        · exact hi1.not_singleton
        · simp only [List.mem_singleton] at hyi1
          exact hne_iy hyi1.symm
      · exact hpost.mem_right
      · exact hpost
    have hiy : i < y := by
      by_contra hyle
      have hylt : y < i := by
        have hne : i ≠ y := hcy.ne hndE
        omega
      have hy_tail := hv.mem_B0_or_tail hy_bt hylt
      have hi_pre : i ∈ d.P ++ d.A0 := by simp [Decomp.A0]
      obtain ⟨w, _, hwgt, hiw_d, hwy_d⟩ := hv.mem_tail_of_B0_ne hi_pre hy_tail
      have hiy_d : Before d.toList i y := hiw_d.trans hnd hwy_d
      by_cases hwa : a < w
      · have hsep : Separated d.toList a i y := ⟨w, hiw_d, hwy_d, hwa⟩
        have hba : HasBigAscBefore (i + 1) d.toList i := ⟨a, b, hab_d, hbi_d, by omega, hlt_ab⟩
        have hiff := hinv a b i y hab_d hbi_d hiy_d hlt_ab hca hya
        have : i < y := hiff.mpr (Or.inr ⟨hsep, hba⟩)
        omega
      · have hwa_lt : w < a := by
          have hne : a ≠ w := (hab_d.trans hnd (hbi_d.trans hnd hiw_d)).ne hnd
          omega
        have hbw_d : Before d.toList b w := hbi_d.trans hnd hiw_d
        have hiff := hinv a b w y hab_d hbw_d hwy_d hlt_ab hwa_lt hya
        have : w < y := hiff.mpr (Or.inl (Or.inl (by omega)))
        omega
    exact iff_of_true hiy (Or.inl (Or.inl le_rfl))
  · by_cases hyi : y = i
    · subst y
      have hci_lt : c < i := by
        by_contra hcle
        have hc_not_LR : c ∉ d.L ++ d.R := by
          intro hm; rw [List.mem_append] at hm
          rcases hm with h | h
          · have := hv.hL c h; omega
          · have := hv.hR c h; omega
        have hab_d : Before d.toList a b := (d.before_applyE_of_ne hnd (by omega) (by omega)).mp hab
        have hbc_d : Before d.toList b c := (d.before_applyE_of_ne hnd (by omega) hci).mp hbc
        have hci_d : Before d.toList c i := (d.before_i_iff_of_not_LR hnd hc_not_LR).1.mp hcy
        have hiff := hinv a b c i hab_d hbc_d hci_d hlt_ab hca hya
        have : c < i := hiff.mpr (Or.inl (Or.inl (by omega)))
        omega
      exact iff_of_true hci_lt (Or.inl (Or.inr le_rfl))
    · by_cases hbi : b = i
      · subst b
        by_cases hLR : d.applyE.L = [] ∨ d.applyE.R = []
        · obtain ⟨b', hb'gt, hab', hb'c⟩ := hvE.replace_b_eq_i hndE hLR hab hbc hlt_ab (by omega)
          have hb'ne : b' ≠ i := by omega
          have hane : a ≠ i := by omega
          have hab_d := (d.before_applyE_of_ne hnd hane hb'ne).mp hab'
          have hbc_d := (d.before_applyE_of_ne hnd hb'ne hci).mp hb'c
          have hcy_d := (d.before_applyE_of_ne hnd hci hyi).mp hcy
          have hiff := hinv a b' c y hab_d hbc_d hcy_d (by omega) hca hya
          rw [hiff, d.separated_applyE_of_ne hv hnd hci hyi hca hya,
              d.hasBigAscBefore_applyE hv hnd c]
          have hcd : (i + 1 ≤ c ∨ i + 1 ≤ y) ↔ (i ≤ c ∨ i ≤ y) := by omega
          rw [hcd]
        · have heq : d.applyE = d := by
            unfold Decomp.applyE at hLR ⊢
            split_ifs with h1 h2
            · simp [h1] at hLR
            · simp [h2] at hLR
            · rfl
          rw [heq] at hab hbc hcy ⊢
          have hiff := hinv a i c y hab hbc hcy hlt_ab hca hya
          have hcd : (i + 1 ≤ c ∨ i + 1 ≤ y) ↔ (i ≤ c ∨ i ≤ y) := by omega
          rw [hiff, hcd]
      · have hab_d : Before d.toList a b := by
          by_cases hai : a = i
          · subst a
            have hb_not_LR : b ∉ d.L ++ d.R := by
              intro hm; rw [List.mem_append] at hm
              rcases hm with h | h
              · have := hv.hL b h; omega
              · have := hv.hR b h; omega
            exact (d.before_i_iff_of_not_LR hnd hb_not_LR).2.mp hab
          · exact (d.before_applyE_of_ne hnd hai hbi).mp hab
        have hbc_d := (d.before_applyE_of_ne hnd hbi hci).mp hbc
        have hcy_d := (d.before_applyE_of_ne hnd hci hyi).mp hcy
        have hiff := hinv a b c y hab_d hbc_d hcy_d hlt_ab hca hya
        rw [hiff, d.separated_applyE_of_ne hv hnd hci hyi hca hya,
            d.hasBigAscBefore_applyE hv hnd c]
        have hcd : (i + 1 ≤ c ∨ i + 1 ≤ y) ↔ (i ≤ c ∨ i ≤ y) := by omega
        rw [hcd]

lemma Decomp.invGen_applyE_bwd {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hinv : InvGen i (i + 1) d.toList) :
    InvGen (i + 1) (i + 1) d.applyE.toList := by
  have hvE := d.applyE_valid hv
  have hndE := d.applyE_toList_nodup hnd
  intro a b c y hab hbc hcy hlt_ab hca hya
  by_cases hci : c = i
  · subst c
    have hb_not_LR : b ∉ d.L ++ d.R := by
      intro hm; rw [List.mem_append] at hm
      rcases hm with h | h
      · have := hv.hL b h; omega
      · have := hv.hR b h; omega
    have hab_d : Before d.toList a b := (d.before_applyE_of_ne hnd (by omega) (by omega)).mp hab
    have hbi_d : Before d.toList b i := (d.before_i_iff_of_not_LR hnd hb_not_LR).1.mp hbc
    have hR_empty : d.R = [] := by
      by_contra hRne
      obtain ⟨z, zs, hR⟩ := List.exists_cons_of_ne_nil hRne
      have hzR : z ∈ d.R := by simp [hR]
      have hzlt : z < i := hv.hR z hzR
      have hiz_d : Before d.toList i z := by
        have hsplit : d.toList = (d.P ++ d.L) ++ (([i] ++ d.R) ++ (d.B0 ++ d.tailList)) := by
          simp [Decomp.toList, Decomp.A0, List.append_assoc]
        rw [hsplit]; exact before_append_right (before_append_left (before_append_cross (by simp) hzR))
      have hiff := hinv a b i z hab_d hbi_d hiz_d hlt_ab hca (by omega)
      have : i < z := hiff.mpr (Or.inl (Or.inl le_rfl))
      omega
    have hL'_empty : d.applyE.L = [] := by
      unfold Decomp.applyE; simp [hR_empty]
      split_ifs with hL
      · exact hL
      · rfl
    have hB0' : d.applyE.B0 = d.B0 := by unfold Decomp.applyE; split_ifs <;> rfl
    have htl' : d.applyE.tailList = d.tailList := by
      unfold Decomp.tailList Decomp.applyE; split_ifs <;> rfl
    have hy_mem : y ∈ d.applyE.R ++ (d.B0 ++ d.tailList) := by
      have hne_iy := hcy.ne hndE
      have hsplit : d.applyE.toList = (d.applyE.P ++ [i]) ++ (d.applyE.R ++ (d.B0 ++ d.tailList)) := by
        simp [Decomp.toList, Decomp.A0, hL'_empty, hB0', htl', List.append_assoc]
      rw [hsplit, before_append_iff (by simpa [hsplit] using hndE)] at hcy
      rcases hcy with hpre | hpost | ⟨_, hpost⟩
      · exfalso
        have hndp : (d.applyE.P ++ [i]).Nodup := by
          rw [hsplit] at hndE; exact (List.nodup_append.mp hndE).1
        rw [before_append_iff hndp] at hpre
        rcases hpre with hP | hi1 | ⟨_, hyi1⟩
        · exact (List.nodup_append.mp hndp).2.2 i hP.mem_left i (by simp) rfl
        · exact hi1.not_singleton
        · simp only [List.mem_singleton] at hyi1
          exact hne_iy hyi1.symm
      · exact hpost.mem_right
      · exact hpost
    rw [List.mem_append] at hy_mem
    rcases hy_mem with hyR' | hybt
    · have hylt : y < i := hvE.hR y hyR'
      have hnotsep : ¬ Separated d.applyE.toList a i y := by
        rintro ⟨w, hiw, hwy, haw⟩
        have hne_iw := hiw.ne hndE
        have hsplit : d.applyE.toList = (d.applyE.P ++ [i]) ++ (d.applyE.R ++ (d.B0 ++ d.tailList)) := by
          simp [Decomp.toList, Decomp.A0, hL'_empty, hB0', htl', List.append_assoc]
        have hw_post : w ∈ d.applyE.R ++ (d.B0 ++ d.tailList) := by
          rw [hsplit, before_append_iff (by simpa [hsplit] using hndE)] at hiw
          rcases hiw with hpre | hpost | ⟨_, hpost⟩
          · exfalso
            have hndp : (d.applyE.P ++ [i]).Nodup := by
              rw [hsplit] at hndE; exact (List.nodup_append.mp hndE).1
            rw [before_append_iff hndp] at hpre
            rcases hpre with hP | hi1 | ⟨_, hwi1⟩
            · exact (List.nodup_append.mp hndp).2.2 i hP.mem_left i (by simp) rfl
            · exact hi1.not_singleton
            · simp only [List.mem_singleton] at hwi1; exact hne_iw hwi1.symm
          · exact hpost.mem_right
          · exact hpost
        rw [List.mem_append] at hw_post
        rcases hw_post with hwR' | hwbt
        · have := hvE.hR w hwR'; omega
        · have hyw : Before d.applyE.toList y w := by
            rw [hsplit]; exact before_append_right (before_append_cross hyR' hwbt)
          exact hwy.asymm hndE hyw
      have h1 : ¬ (i < y) := by omega
      simp [h1, hnotsep]
    · have hiy_d : Before d.toList i y := by
        have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
          simp [Decomp.toList, List.append_assoc]
        rw [hsplit]; exact before_append_cross (by simp [Decomp.A0]) hybt
      have hiff := hinv a b i y hab_d hbi_d hiy_d hlt_ab hca hya
      have hiy : i < y := hiff.mpr (Or.inl (Or.inl le_rfl))
      exact iff_of_true hiy (Or.inl (Or.inr (by omega)))
  · by_cases hyi : y = i
    · subst y
      have hb_not_LR : b ∉ d.L ++ d.R := by
        intro hm; rw [List.mem_append] at hm
        rcases hm with h | h
        · have := hv.hL b h; omega
        · have := hv.hR b h; omega
      have hab_d : Before d.toList a b := (d.before_applyE_of_ne hnd (by omega) (by omega)).mp hab
      have hbc_d : Before d.toList b c := (d.before_applyE_of_ne hnd (by omega) hci).mp hbc
      have hbi_d : Before d.toList b i := (d.before_i_iff_of_not_LR hnd hb_not_LR).1.mp (hbc.trans hndE hcy)
      have hR_empty : d.R = [] := by
        by_contra hRne
        obtain ⟨z, zs, hR⟩ := List.exists_cons_of_ne_nil hRne
        have hzR : z ∈ d.R := by simp [hR]
        have hzlt : z < i := hv.hR z hzR
        have hiz_d : Before d.toList i z := by
          have hsplit : d.toList = (d.P ++ d.L) ++ (([i] ++ d.R) ++ (d.B0 ++ d.tailList)) := by
            simp [Decomp.toList, Decomp.A0, List.append_assoc]
          rw [hsplit]; exact before_append_right (before_append_left (before_append_cross (by simp) hzR))
        have hiff := hinv a b i z hab_d hbi_d hiz_d hlt_ab hya (by omega)
        have : i < z := hiff.mpr (Or.inl (Or.inl le_rfl))
        omega
      have hL'_empty : d.applyE.L = [] := by
        unfold Decomp.applyE; simp [hR_empty]
        split_ifs with hL
        · exact hL
        · rfl
      have hcP : c ∈ d.applyE.P := by
        have hsplit : d.applyE.toList = d.applyE.P ++ ([i] ++ (d.applyE.R ++ d.applyE.B0 ++ d.applyE.tailList)) := by
          simp [Decomp.toList, Decomp.A0, hL'_empty, List.append_assoc]
        rw [hsplit, before_append_iff (by simpa [hsplit] using hndE)] at hcy
        rcases hcy with hP | hrest | ⟨hP, _⟩
        · exact hP.mem_left
        · exfalso
          have hndR : ([i] ++ (d.applyE.R ++ d.applyE.B0 ++ d.applyE.tailList)).Nodup := by
            rw [hsplit] at hndE; exact (List.nodup_append.mp hndE).2.1
          rw [before_append_iff hndR] at hrest
          rcases hrest with h1 | h2 | ⟨hc1, _⟩
          · exact h1.not_singleton
          · exact (List.nodup_append.mp hndR).2.2 i (by simp) i h2.mem_right rfl
          · simp only [List.mem_singleton] at hc1; exact hci hc1
        · exact hP
      have hcP_d : c ∈ d.P := by
        have hP' : d.applyE.P = d.P := by unfold Decomp.applyE; split_ifs <;> rfl
        rwa [hP'] at hcP
      have hci_d : Before d.toList c i := by
        have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
          simp [Decomp.toList, List.append_assoc]
        rw [hsplit]; exact before_append_cross hcP_d (by simp [Decomp.A0])
      have hci_lt : c < i := by
        have hiff := hinv a b c i hab_d hbc_d hci_d hlt_ab hca hya
        exact hiff.mpr (Or.inl (Or.inr le_rfl))
      obtain ⟨p, hpP, hpgt, hcpE, hpiE⟩ := hvE.P_last_sep (y := i) hcP hci_lt (by simp [Decomp.A0])
      have hpa : a < p := by
        by_contra hple
        have hpi_ne : p ≠ i := by omega
        have hbp_d : Before d.toList b p := (d.before_applyE_of_ne hnd (by omega) hpi_ne).mp (hbc.trans hndE hcpE)
        have hpi_d : Before d.toList p i := by
          have hP' : d.applyE.P = d.P := by unfold Decomp.applyE; split_ifs <;> rfl
          have hpP_d : p ∈ d.P := hP' ▸ hpP
          have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
            simp [Decomp.toList, List.append_assoc]
          rw [hsplit]; exact before_append_cross hpP_d (by simp [Decomp.A0])
        have hne : a ≠ p := (hab_d.trans hnd hbp_d).ne hnd
        have hplt : p < a := by omega
        have hiff := hinv a b p i hab_d hbp_d hpi_d hlt_ab hplt hya
        have : p < i := hiff.mpr (Or.inl (Or.inr le_rfl))
        omega
      have hsep : Separated d.applyE.toList a c i := ⟨p, hcpE, hpiE, hpa⟩
      have hba : HasBigAscBefore (i + 1) d.applyE.toList c := ⟨a, b, hab, hbc, by omega, hlt_ab⟩
      exact iff_of_true hci_lt (Or.inr ⟨hsep, hba⟩)
    · by_cases hbi : b = i
      · subst b
        by_cases hLR : d.applyE.L = [] ∨ d.applyE.R = []
        · obtain ⟨b', hb'gt, hab', hb'c⟩ := hvE.replace_b_eq_i hndE hLR hab hbc hlt_ab (by omega)
          have hb'ne : b' ≠ i := by omega
          have hane : a ≠ i := by omega
          have hab_d := (d.before_applyE_of_ne hnd hane hb'ne).mp hab'
          have hbc_d := (d.before_applyE_of_ne hnd hb'ne hci).mp hb'c
          have hcy_d := (d.before_applyE_of_ne hnd hci hyi).mp hcy
          have hiff := hinv a b' c y hab_d hbc_d hcy_d (by omega) hca hya
          rw [hiff, d.separated_applyE_of_ne hv hnd hci hyi hca hya,
              d.hasBigAscBefore_applyE hv hnd c]
          have hcd : (i ≤ c ∨ i ≤ y) ↔ (i + 1 ≤ c ∨ i + 1 ≤ y) := by omega
          rw [hcd]
        · have heq : d.applyE = d := by
            unfold Decomp.applyE at hLR ⊢
            split_ifs with h1 h2
            · simp [h1] at hLR
            · simp [h2] at hLR
            · rfl
          rw [heq] at hab hbc hcy ⊢
          have hiff := hinv a i c y hab hbc hcy hlt_ab hca hya
          have hcd : (i ≤ c ∨ i ≤ y) ↔ (i + 1 ≤ c ∨ i + 1 ≤ y) := by omega
          rw [hiff, hcd]
      · have hab_d : Before d.toList a b := by
          by_cases hai : a = i
          · subst a
            have hb_not_LR : b ∉ d.L ++ d.R := by
              intro hm; rw [List.mem_append] at hm
              rcases hm with h | h
              · have := hv.hL b h; omega
              · have := hv.hR b h; omega
            exact (d.before_i_iff_of_not_LR hnd hb_not_LR).2.mp hab
          · exact (d.before_applyE_of_ne hnd hai hbi).mp hab
        have hbc_d := (d.before_applyE_of_ne hnd hbi hci).mp hbc
        have hcy_d := (d.before_applyE_of_ne hnd hci hyi).mp hcy
        have hiff := hinv a b c y hab_d hbc_d hcy_d hlt_ab hca hya
        rw [hiff, d.separated_applyE_of_ne hv hnd hci hyi hca hya,
            d.hasBigAscBefore_applyE hv hnd c]
        have hcd : (i ≤ c ∨ i ≤ y) ↔ (i + 1 ≤ c ∨ i + 1 ≤ y) := by omega
        rw [hcd]

/-! ## Section 4: Block reordering `applyS` and `applyV` on `Decomp i` -/

def BlockLt (A B : List ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ B, x < y

def blockKey (A : List ℕ) : ℕ := A.headD 0

def Decomp.As {i : ℕ} (d : Decomp i) : List (List ℕ) := d.pairs.map Prod.fst

def Decomp.Bs {i : ℕ} (d : Decomp i) : List (List ℕ) := d.pairs.map Prod.snd

def Decomp.withAs {i : ℕ} (d : Decomp i) (As' : List (List ℕ)) : Decomp i :=
  { d with pairs := As'.zip d.Bs }

lemma flatMap_zip_perm : ∀ (As Bs : List (List ℕ)), As.length = Bs.length →
    ((As.zip Bs).flatMap fun ab => ab.1 ++ ab.2).Perm (As.flatten ++ Bs.flatten)
  | [], [], _ => List.Perm.refl _
  | a :: As, b :: Bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.zip_cons_cons, List.flatMap_cons, List.flatten_cons]
    have ih := flatMap_zip_perm As Bs h
    have h1 := (List.Perm.refl (a ++ b)).append ih
    have h2 : ((a ++ b) ++ (As.flatten ++ Bs.flatten)).Perm ((a ++ As.flatten) ++ (b ++ Bs.flatten)) := by
      have hcomm : (b ++ As.flatten).Perm (As.flatten ++ b) := List.perm_append_comm
      simpa [List.append_assoc] using
        (List.Perm.refl a).append (hcomm.append (List.Perm.refl Bs.flatten))
    exact h1.trans h2

lemma pairs_eq_zip_As_Bs {i : ℕ} (d : Decomp i) : d.pairs = d.As.zip d.Bs := by
  unfold Decomp.As Decomp.Bs
  have h : ∀ ps : List (List ℕ × List ℕ), ps = (ps.map Prod.fst).zip (ps.map Prod.snd) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons ab rest ih =>
      rcases ab with ⟨a, b⟩
      simp only [List.map_cons, List.zip_cons_cons]
      exact congrArg ((a, b) :: ·) ih
  exact h d.pairs

lemma Decomp.withAs_valid {i : ℕ} {d : Decomp i} (hv : d.Valid) {As' : List (List ℕ)}
    (hperm : As'.Perm d.As) : (d.withAs As').Valid := by
  have hlen : As'.length = d.Bs.length := by
    rw [hperm.length_eq]; simp [Decomp.As, Decomp.Bs]
  refine ⟨hv.hP, hv.hL, hv.hR, ?_, hv.hB0_gt, ?_, ?_, ?_, ?_⟩
  · intro hB0
    have hp := hv.hB0_empty hB0
    have hBs : d.Bs = [] := by simp [Decomp.Bs, hp]
    simp [Decomp.withAs, hBs]
  · intro ab hab
    have hmem1 : ab.1 ∈ As' := (List.of_mem_zip hab).1
    have hmemA : ab.1 ∈ d.As := hperm.mem_iff.mp hmem1
    rw [Decomp.As, List.mem_map] at hmemA
    rcases hmemA with ⟨p, hp, hpeq⟩
    rw [← hpeq]; exact hv.hpairs_A_ne p hp
  · intro ab hab x hx
    have hmem1 : ab.1 ∈ As' := (List.of_mem_zip hab).1
    have hmemA : ab.1 ∈ d.As := hperm.mem_iff.mp hmem1
    rw [Decomp.As, List.mem_map] at hmemA
    rcases hmemA with ⟨p, hp, hpeq⟩
    rw [← hpeq] at hx; exact hv.hpairs_A_lt p hp x hx
  · intro ab hab x hx
    have hmem2 : ab.2 ∈ d.Bs := (List.of_mem_zip hab).2
    rw [Decomp.Bs, List.mem_map] at hmem2
    rcases hmem2 with ⟨p, hp, hpeq⟩
    rw [← hpeq] at hx; exact hv.hpairs_B_gt p hp x hx
  · intro t ht
    simp only [Decomp.withAs, List.length_zip, hlen, min_self] at ht
    have ht' : t + 1 < d.pairs.length := by simpa [Decomp.Bs] using ht
    have hlt1 : t < As'.length := by omega
    have hlt2 : t < d.Bs.length := by omega
    simp only [Decomp.withAs, List.getElem_zip]
    simpa [Decomp.Bs] using hv.hpairs_B_ne t ht'

lemma Decomp.withAs_toList_perm {i : ℕ} {d : Decomp i} {As' : List (List ℕ)}
    (hperm : As'.Perm d.As) : (d.withAs As').toList.Perm d.toList := by
  have hlen1 : As'.length = d.Bs.length := by
    rw [hperm.length_eq]; simp [Decomp.As, Decomp.Bs]
  have hlen2 : d.As.length = d.Bs.length := by simp [Decomp.As, Decomp.Bs]
  have htail : (d.withAs As').tailList.Perm d.tailList := by
    unfold Decomp.tailList Decomp.withAs
    have h1 := flatMap_zip_perm As' d.Bs hlen1
    have h2 := flatMap_zip_perm d.As d.Bs hlen2
    rw [← pairs_eq_zip_As_Bs d] at h2
    exact h1.trans ((hperm.flatten.append (List.Perm.refl _)).trans h2.symm)
  unfold Decomp.toList Decomp.withAs Decomp.A0
  exact (List.Perm.refl _).append htail

lemma Decomp.withAs_toList_nodup {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup)
    {As' : List (List ℕ)} (hperm : As'.Perm d.As) : (d.withAs As').toList.Nodup :=
  (d.withAs_toList_perm hperm).nodup_iff.mpr hnd

lemma Decomp.withAs_As {i : ℕ} (d : Decomp i) {As' : List (List ℕ)}
    (hlen : As'.length = d.pairs.length) : (d.withAs As').As = As' := by
  simp only [Decomp.As, Decomp.withAs]
  rw [List.map_fst_zip]
  simp [Decomp.Bs, hlen]

lemma Decomp.withAs_Bs {i : ℕ} (d : Decomp i) {As' : List (List ℕ)}
    (hlen : As'.length = d.pairs.length) : (d.withAs As').Bs = d.Bs := by
  simp only [Decomp.Bs, Decomp.withAs]
  rw [List.map_snd_zip]
  simp [hlen]

lemma Decomp.withAs_withAs {i : ℕ} (d : Decomp i) {As1 As2 : List (List ℕ)}
    (hlen : As1.length = d.pairs.length) :
    (d.withAs As1).withAs As2 = d.withAs As2 := by
  have hB := d.withAs_Bs hlen
  change Decomp.mk d.P d.L d.R d.B0 (As2.zip (d.withAs As1).Bs) = d.withAs As2
  rw [hB]; rfl

lemma Decomp.withAs_self {i : ℕ} (d : Decomp i) : d.withAs d.As = d := by
  have h := pairs_eq_zip_As_Bs d
  cases d with
  | mk P L R B0 pairs =>
    simp only [Decomp.withAs]
    exact congrArg (Decomp.mk P L R B0) h.symm

/-! ### Slot membership and ordering inside `Decomp.tailList` -/

lemma flatMap_split_at (ps : List (List ℕ × List ℕ)) (t : ℕ) (ht : t < ps.length) :
    (ps.flatMap fun ab => ab.1 ++ ab.2) =
      ((ps.take t).flatMap fun ab => ab.1 ++ ab.2) ++
      (ps[t].1 ++ ps[t].2) ++
      ((ps.drop (t + 1)).flatMap fun ab => ab.1 ++ ab.2) := by
  have hps : ps = ps.take t ++ ps[t] :: ps.drop (t + 1) := by
    have h1 := List.take_append_drop t ps
    rw [List.drop_eq_getElem_cons ht] at h1
    exact h1.symm
  conv_lhs => rw [hps]
  rw [List.flatMap_append, List.flatMap_cons]
  simp only [List.append_assoc]

lemma mem_tailList_slots {i : ℕ} {d : Decomp i} {x : ℕ} :
    x ∈ d.tailList ↔ ∃ (t : ℕ) (ht : t < d.pairs.length), x ∈ (d.pairs[t]).1 ∨ x ∈ (d.pairs[t]).2 := by
  simp only [Decomp.tailList, List.mem_flatMap, List.mem_append]
  constructor
  · rintro ⟨ab, hab, hmem⟩
    rw [List.mem_iff_getElem] at hab
    rcases hab with ⟨t, ht, rfl⟩
    exact ⟨t, ht, hmem⟩
  · rintro ⟨t, ht, hmem⟩
    exact ⟨d.pairs[t], List.getElem_mem ht, hmem⟩

lemma Decomp.Valid.mem_tailList_lt_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) {x : ℕ} :
    (x ∈ d.tailList ∧ x < i) ↔ ∃ (t : ℕ) (ht : t < d.pairs.length), x ∈ (d.pairs[t]).1 := by
  constructor
  · rintro ⟨hx, hxlt⟩
    obtain ⟨t, ht, hA | hB⟩ := mem_tailList_slots.mp hx
    · exact ⟨t, ht, hA⟩
    · have := hv.hpairs_B_gt d.pairs[t] (List.getElem_mem ht) x hB; omega
  · rintro ⟨t, ht, hxA⟩
    exact ⟨mem_tailList_slots.mpr ⟨t, ht, Or.inl hxA⟩,
      hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) x hxA⟩

lemma Decomp.Valid.mem_tailList_gt_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) {x : ℕ} :
    (x ∈ d.tailList ∧ i < x) ↔ ∃ (t : ℕ) (ht : t < d.pairs.length), x ∈ (d.pairs[t]).2 := by
  constructor
  · rintro ⟨hx, hxgt⟩
    obtain ⟨t, ht, hA | hB⟩ := mem_tailList_slots.mp hx
    · have := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) x hA; omega
    · exact ⟨t, ht, hB⟩
  · rintro ⟨t, ht, hxB⟩
    exact ⟨mem_tailList_slots.mpr ⟨t, ht, Or.inr hxB⟩,
      hv.hpairs_B_gt d.pairs[t] (List.getElem_mem ht) x hxB⟩

lemma before_tailList_of_slot_lt {i : ℕ} {d : Decomp i} {s t : ℕ}
    (hs : s < d.pairs.length) (ht : t < d.pairs.length) (hst : s < t)
    {x y : ℕ} (hx : x ∈ (d.pairs[s]).1 ∨ x ∈ (d.pairs[s]).2)
    (hy : y ∈ (d.pairs[t]).1 ∨ y ∈ (d.pairs[t]).2) :
    Before d.tailList x y := by
  unfold Decomp.tailList
  rw [flatMap_split_at d.pairs s hs]
  have hx' : x ∈ (d.pairs[s]).1 ++ (d.pairs[s]).2 := List.mem_append.mpr hx
  have hy' : y ∈ (d.pairs.drop (s + 1)).flatMap (fun ab => ab.1 ++ ab.2) := by
    rw [List.mem_flatMap]
    have ht' : t - (s + 1) < (d.pairs.drop (s + 1)).length := by simp; omega
    refine ⟨(d.pairs.drop (s + 1))[t - (s + 1)], List.getElem_mem ht', ?_⟩
    have hget : (d.pairs.drop (s + 1))[t - (s + 1)] = d.pairs[t] := by
      simp only [List.getElem_drop]; congr 1; omega
    rw [hget]
    exact List.mem_append.mpr hy
  exact before_append_cross (List.mem_append_right _ hx') hy'

lemma before_tailList_A_B_same {i : ℕ} {d : Decomp i} {t : ℕ} (ht : t < d.pairs.length)
    {x y : ℕ} (hx : x ∈ (d.pairs[t]).1) (hy : y ∈ (d.pairs[t]).2) :
    Before d.tailList x y := by
  unfold Decomp.tailList
  rw [flatMap_split_at d.pairs t ht]
  exact before_append_left (before_append_right (before_append_cross hx hy))

lemma before_tailList_same_A_iff {i : ℕ} {d : Decomp i} (hnd : d.tailList.Nodup)
    {t : ℕ} (ht : t < d.pairs.length) {x y : ℕ}
    (hx : x ∈ (d.pairs[t]).1) (hy : y ∈ (d.pairs[t]).1) :
    Before d.tailList x y ↔ Before (d.pairs[t]).1 x y := by
  have hsplit := flatMap_split_at d.pairs t ht
  constructor
  · intro h
    by_cases heq : x = y
    · subst heq; exact (h.irrefl hnd).elim
    · rcases Before.total hx hy heq with h1 | h2
      · exact h1
      · exfalso
        have h2' : Before d.tailList y x := by
          unfold Decomp.tailList; rw [hsplit]
          exact before_append_left (before_append_right (before_append_left h2))
        exact h.asymm hnd h2'
  · intro h
    unfold Decomp.tailList; rw [hsplit]
    exact before_append_left (before_append_right (before_append_left h))

lemma before_tailList_same_B_iff {i : ℕ} {d : Decomp i} (hnd : d.tailList.Nodup)
    {t : ℕ} (ht : t < d.pairs.length) {x y : ℕ}
    (hx : x ∈ (d.pairs[t]).2) (hy : y ∈ (d.pairs[t]).2) :
    Before d.tailList x y ↔ Before (d.pairs[t]).2 x y := by
  have hsplit := flatMap_split_at d.pairs t ht
  constructor
  · intro h
    by_cases heq : x = y
    · subst heq; exact (h.irrefl hnd).elim
    · rcases Before.total hx hy heq with h1 | h2
      · exact h1
      · exfalso
        have h2' : Before d.tailList y x := by
          unfold Decomp.tailList; rw [hsplit]
          exact before_append_left (before_append_right (before_append_right h2))
        exact h.asymm hnd h2'
  · intro h
    unfold Decomp.tailList; rw [hsplit]
    exact before_append_left (before_append_right (before_append_right h))

lemma Decomp.toList_nodup_tail {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup) : d.tailList.Nodup := by
  unfold Decomp.toList at hnd
  exact (List.nodup_append.mp hnd).2.1

lemma Decomp.before_toList_tail_iff {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup)
    {x y : ℕ} (hx : x ∈ d.tailList) (_hy : y ∈ d.tailList) :
    Before d.toList x y ↔ Before d.tailList x y := by
  have hdisj : ∀ z ∈ d.P ++ d.A0 ++ d.B0, z ∉ d.tailList := fun z hz ht =>
    (List.nodup_append.mp hnd).2.2 z hz z ht rfl
  unfold Decomp.toList
  rw [before_append_iff hnd]
  constructor
  · rintro (h1 | h2 | ⟨h1, _⟩)
    · exact (hdisj x h1.mem_left hx).elim
    · exact h2
    · exact (hdisj x h1 hx).elim
  · exact fun h => Or.inr (Or.inl h)

lemma Decomp.before_toList_pre_iff {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup)
    {x y : ℕ} (hx : x ∈ d.P ++ d.A0 ++ d.B0) (hy : y ∈ d.P ++ d.A0 ++ d.B0) :
    Before d.toList x y ↔ Before (d.P ++ d.A0 ++ d.B0) x y := by
  have hdisj : ∀ z ∈ d.P ++ d.A0 ++ d.B0, z ∉ d.tailList := fun z hz ht =>
    (List.nodup_append.mp hnd).2.2 z hz z ht rfl
  unfold Decomp.toList
  rw [before_append_iff hnd]
  constructor
  · rintro (h1 | h2 | ⟨_, h2⟩)
    · exact h1
    · exact (hdisj x hx h2.mem_left).elim
    · exact (hdisj y hy h2).elim
  · exact Or.inl

lemma Decomp.before_toList_pre_tail {i : ℕ} {d : Decomp i}
    {x y : ℕ} (hx : x ∈ d.P ++ d.A0 ++ d.B0) (hy : y ∈ d.tailList) :
    Before d.toList x y :=
  before_append_cross hx hy

lemma Decomp.not_before_toList_tail_pre {i : ℕ} {d : Decomp i} (hnd : d.toList.Nodup)
    {x y : ℕ} (hx : x ∈ d.tailList) (hy : y ∈ d.P ++ d.A0 ++ d.B0) :
    ¬ Before d.toList x y :=
  fun h => h.asymm hnd (d.before_toList_pre_tail hy hx)

/-- Any element `≥ i` lies in `P ++ A0 ++ B0` or in some `B`-block `(d.pairs[t]).2`.
Hence its relative order with any other element `≥ i` is UNCHANGED by `withAs`! -/
lemma Decomp.before_withAs_of_ge {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    {As' : List (List ℕ)} (hperm : As'.Perm d.As)
    {x y : ℕ} (hx : i ≤ x) (hy : i ≤ y) :
    Before (d.withAs As').toList x y ↔ Before d.toList x y := by
  set d' := d.withAs As'
  have hv' := d.withAs_valid hv hperm
  have hnd' := d.withAs_toList_nodup hnd hperm
  have hlen : As'.length = d.pairs.length := by rw [hperm.length_eq]; simp [Decomp.As]
  have hplen : d'.pairs.length = d.pairs.length := by
    simp [d', Decomp.withAs, Decomp.Bs, hlen]
  have hB_eq : ∀ (t : ℕ) (ht : t < d.pairs.length), (d'.pairs[t]'(by omega)).2 = (d.pairs[t]).2 := by
    intro t ht
    simp [d', Decomp.withAs, Decomp.Bs]
  have hpre_eq : d'.P ++ d'.A0 ++ d'.B0 = d.P ++ d.A0 ++ d.B0 := rfl
  have htail_ge : ∀ z, i ≤ z → (z ∈ d'.tailList ↔ z ∈ d.tailList) := by
    intro z hz
    constructor <;> intro hzt
    · obtain ⟨t, ht, hA | hB⟩ := mem_tailList_slots.mp hzt
      · have := hv'.hpairs_A_lt d'.pairs[t] (List.getElem_mem ht) z hA; omega
      · rw [hB_eq t (by omega)] at hB
        exact mem_tailList_slots.mpr ⟨t, by omega, Or.inr hB⟩
    · obtain ⟨t, ht, hA | hB⟩ := mem_tailList_slots.mp hzt
      · have := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) z hA; omega
      · rw [← hB_eq t ht] at hB
        exact mem_tailList_slots.mpr ⟨t, by omega, Or.inr hB⟩
  have htail_ord : ∀ (d1 d2 : Decomp i), d1.Valid → d2.Valid →
      d1.toList.Nodup → d2.toList.Nodup →
      d1.P ++ d1.A0 ++ d1.B0 = d2.P ++ d2.A0 ++ d2.B0 →
      (∀ (t : ℕ) (ht1 : t < d1.pairs.length) (ht2 : t < d2.pairs.length),
        (d1.pairs[t]).2 = (d2.pairs[t]).2) →
      d1.pairs.length = d2.pairs.length →
      Before d1.toList x y → Before d2.toList x y := by
    intro d1 d2 hv1 hv2 hnd1 hnd2 hpe hBe hle hxy
    have hdisj1 : ∀ z ∈ d1.P ++ d1.A0 ++ d1.B0, z ∉ d1.tailList := fun z hz ht =>
      (List.nodup_append.mp hnd1).2.2 z hz z ht rfl
    have hmemx := hxy.mem_left
    have hmemy := hxy.mem_right
    unfold Decomp.toList at hmemx hmemy
    rw [List.mem_append] at hmemx hmemy
    rcases hmemx with hx1 | hx2 <;> rcases hmemy with hy1 | hy2
    · rw [d1.before_toList_pre_iff hnd1 hx1 hy1] at hxy
      rw [hpe] at hx1 hy1 hxy
      exact (d2.before_toList_pre_iff hnd2 hx1 hy1).mpr hxy
    · obtain ⟨t, ht, hA | hB⟩ := mem_tailList_slots.mp hy2
      · have := hv1.hpairs_A_lt d1.pairs[t] (List.getElem_mem ht) y hA; omega
      · rw [hpe] at hx1
        have hy2' : y ∈ d2.tailList := mem_tailList_slots.mpr ⟨t, by omega, Or.inr (hBe t ht (by omega) ▸ hB)⟩
        exact d2.before_toList_pre_tail hx1 hy2'
    · exact (d1.not_before_toList_tail_pre hnd1 hx2 hy1 hxy).elim
    · rw [d1.before_toList_tail_iff hnd1 hx2 hy2] at hxy
      obtain ⟨s, hs, hAs | hBs⟩ := mem_tailList_slots.mp hx2
      · have := hv1.hpairs_A_lt d1.pairs[s] (List.getElem_mem hs) x hAs; omega
      obtain ⟨t, ht, hAt | hBt⟩ := mem_tailList_slots.mp hy2
      · have := hv1.hpairs_A_lt d1.pairs[t] (List.getElem_mem ht) y hAt; omega
      have hx2' : x ∈ d2.tailList := mem_tailList_slots.mpr ⟨s, by omega, Or.inr (hBe s hs (by omega) ▸ hBs)⟩
      have hy2' : y ∈ d2.tailList := mem_tailList_slots.mpr ⟨t, by omega, Or.inr (hBe t ht (by omega) ▸ hBt)⟩
      rw [d2.before_toList_tail_iff hnd2 hx2' hy2']
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact before_tailList_of_slot_lt (by omega) (by omega) hst
          (Or.inr (hBe s hs (by omega) ▸ hBs)) (Or.inr (hBe t ht (by omega) ▸ hBt))
      · rw [before_tailList_same_B_iff (d1.toList_nodup_tail hnd1) hs hBs hBt] at hxy
        rw [before_tailList_same_B_iff (d2.toList_nodup_tail hnd2) (by omega)
          (hBe s hs (by omega) ▸ hBs) (hBe s hs (by omega) ▸ hBt)]
        rwa [← hBe s hs (by omega)]
      · exfalso
        exact hxy.asymm (d1.toList_nodup_tail hnd1)
          (before_tailList_of_slot_lt ht hs hts (Or.inr hBt) (Or.inr hBs))
  constructor
  · exact htail_ord d' d hv' hv hnd' hnd hpre_eq (fun t _ ht => hB_eq t ht) hplen
  · exact htail_ord d d' hv hv' hnd hnd' hpre_eq.symm (fun t ht _ => (hB_eq t ht).symm) hplen.symm

/-! ### `bigPrefix`, `hasAscBeforeSlot`, and `cutoff` -/

def Decomp.bigPrefix {i : ℕ} (d : Decomp i) (t : ℕ) : List ℕ :=
  (d.P ++ d.B0 ++ (d.Bs.take t).flatten).filter (fun x => decide (i < x))

def Decomp.hasAscBeforeSlot {i : ℕ} (d : Decomp i) (t : ℕ) : Prop :=
  ¬ (d.bigPrefix t).Pairwise (· > ·)

def Decomp.cutoff {i : ℕ} (d : Decomp i) : ℕ :=
  ((List.range d.pairs.length).takeWhile (fun t => decide ((d.bigPrefix t).Pairwise (· > ·)))).length

lemma Decomp.bigPrefix_withAs {i : ℕ} (d : Decomp i) {As' : List (List ℕ)}
    (hlen : As'.length = d.pairs.length) (t : ℕ) :
    (d.withAs As').bigPrefix t = d.bigPrefix t := by
  unfold Decomp.bigPrefix
  rw [d.withAs_Bs hlen]
  rfl

lemma Decomp.cutoff_withAs {i : ℕ} (d : Decomp i) {As' : List (List ℕ)}
    (hlen : As'.length = d.pairs.length) :
    (d.withAs As').cutoff = d.cutoff := by
  have hplen : (d.withAs As').pairs.length = d.pairs.length := by
    simp [Decomp.withAs, Decomp.Bs, hlen]
  have hfn : (fun t => decide (((d.withAs As').bigPrefix t).Pairwise (· > ·))) =
      (fun t => decide ((d.bigPrefix t).Pairwise (· > ·))) :=
    funext fun t => by rw [d.bigPrefix_withAs hlen t]
  simp only [Decomp.cutoff, hplen, hfn]

lemma Decomp.bigPrefix_isPrefix {i : ℕ} (d : Decomp i) {s t : ℕ} (hst : s ≤ t) :
    (d.bigPrefix s) <+: (d.bigPrefix t) := by
  unfold Decomp.bigPrefix
  have htake : d.Bs.take s <+: d.Bs.take t := by
    refine ⟨(d.Bs.take t).drop s, ?_⟩
    have h1 : (d.Bs.take t).take s = d.Bs.take s := by
      rw [List.take_take, Nat.min_eq_left hst]
    simpa [h1] using List.take_append_drop s (d.Bs.take t)
  rcases htake with ⟨rest, hrest⟩
  have hflat : (d.Bs.take t).flatten = (d.Bs.take s).flatten ++ rest.flatten := by
    rw [← hrest, List.flatten_append]
  rw [hflat]
  simp only [List.filter_append, ← List.append_assoc]
  exact List.prefix_append _ _

lemma Decomp.hasAscBeforeSlot_mono {i : ℕ} (d : Decomp i) {s t : ℕ} (hst : s ≤ t)
    (hs : d.hasAscBeforeSlot s) : d.hasAscBeforeSlot t := by
  intro ht
  exact hs (ht.sublist (d.bigPrefix_isPrefix hst).sublist)

lemma Decomp.cutoff_le {i : ℕ} (d : Decomp i) : d.cutoff ≤ d.pairs.length := by
  unfold Decomp.cutoff
  exact (List.takeWhile_prefix _).length_le.trans (by simp)

lemma Decomp.hasAscBeforeSlot_iff_cutoff_le {i : ℕ} (d : Decomp i) {t : ℕ}
    (ht : t < d.pairs.length) : d.hasAscBeforeSlot t ↔ d.cutoff ≤ t := by
  set p : ℕ → Bool := fun s => decide ((d.bigPrefix s).Pairwise (· > ·))
  have hmono : ∀ a b, a ≤ b → p b = true → p a = true := by
    intro a b hab hb
    simp only [p, decide_eq_true_eq] at hb ⊢
    exact hb.sublist (d.bigPrefix_isPrefix hab).sublist
  have htake_len : ∀ (n : ℕ),
      ((List.range n).takeWhile p).length ≤ n ∧
      (∀ k < ((List.range n).takeWhile p).length, p k = true) ∧
      (∀ k, ((List.range n).takeWhile p).length ≤ k → k < n → p k = false) := by
    intro n
    have hlen : ((List.range n).takeWhile p).length ≤ n :=
      (List.takeWhile_prefix _).length_le.trans (by simp)
    refine ⟨hlen, ?_, ?_⟩
    · intro k hk
      have hmem : ((List.range n).takeWhile p)[k]'hk ∈ (List.range n).takeWhile p :=
        List.getElem_mem hk
      have hget : ((List.range n).takeWhile p)[k]'hk = k := by
        have hpre : (List.range n).takeWhile p <+: List.range n := List.takeWhile_prefix _
        rcases hpre with ⟨rest, hrest⟩
        have h := congrArg (fun l => l[k]?) hrest
        have hk' : k < (List.range n).length := by simp; omega
        rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk,
            List.getElem?_eq_getElem hk', List.getElem_range] at h
        exact Option.some.inj h
      rw [← hget]
      exact List.mem_takeWhile_imp hmem
    · intro k hk hkn
      set c := ((List.range n).takeWhile p).length
      have hc_lt : c < n := by omega
      have hdrop_ne : (List.range n).dropWhile p ≠ [] := by
        intro he
        have happ := congrArg List.length (List.takeWhile_append_dropWhile (p := p) (l := List.range n))
        simp only [he, List.append_nil, List.length_range] at happ
        omega
      have hhead_false := List.head_dropWhile_not p hdrop_ne
      have hhead_eq : ((List.range n).dropWhile p).head hdrop_ne = c := by
        have happ := List.takeWhile_append_dropWhile (p := p) (l := List.range n)
        have h := congrArg (fun l => l[c]?) happ
        have hc' : c < (List.range n).length := by simp; omega
        rw [List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_eq_getElem hc', List.getElem_range] at h
        have hpos : 0 < ((List.range n).dropWhile p).length := List.length_pos_of_ne_nil hdrop_ne
        rw [List.getElem?_eq_getElem hpos] at h
        rw [List.head_eq_getElem_zero]
        exact Option.some.inj h
      rw [hhead_eq] at hhead_false
      cases hpk : p k with
      | false => rfl
      | true =>
        have := hmono c k hk hpk
        rw [this] at hhead_false
        cases hhead_false
  have H := htake_len d.pairs.length
  constructor
  · intro hasc
    by_contra hlt
    have hlt' : t < d.cutoff := by omega
    have htrue := H.2.1 t hlt'
    simp only [p, decide_eq_true_eq] at htrue
    exact hasc htrue
  · intro hle hpw
    have hfalse := H.2.2 t hle ht
    simp only [p, decide_eq_false_iff_not] at hfalse
    exact hfalse hpw

lemma before_filter_gt_iff {l : List ℕ} {i u v : ℕ} (hu : i < u) (hv : i < v) :
    Before (l.filter (fun x => decide (i < x))) u v ↔ Before l u v := by
  induction l with
  | nil => simp [Before]
  | cons a rest ih =>
    simp only [List.filter_cons]
    by_cases ha : i < a
    · simp only [ha, decide_true, ↓reduceIte]
      constructor
      · rintro ⟨p, q, hp, hq, hpq, hpu, hqv⟩
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            simp only [List.getElem_cons_zero] at hpu
            simp only [List.getElem_cons_succ] at hqv
            have hvmem : v ∈ rest := by
              have : v ∈ rest.filter (fun x => decide (i < x)) := hqv ▸ List.getElem_mem (by simp at hq; omega)
              exact (List.mem_filter.mp this).1
            rw [← hpu]; exact before_append_cross (l₁ := [a]) (l₂ := rest) (by simp) hvmem
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            have hsub : Before (rest.filter (fun x => decide (i < x))) u v :=
              ⟨p', q', by simp at hp; omega, by simp at hq; omega, by omega, hpu, hqv⟩
            exact before_append_right (l₁ := [a]) (ih.mp hsub)
      · rintro ⟨p, q, hp, hq, hpq, hpu, hqv⟩
        cases p with
        | zero =>
          cases q with
          | zero => omega
          | succ q' =>
            simp only [List.getElem_cons_zero] at hpu
            simp only [List.getElem_cons_succ] at hqv
            have hvmem : v ∈ rest.filter (fun x => decide (i < x)) :=
              List.mem_filter.mpr ⟨hqv ▸ List.getElem_mem (by simp at hq; omega), by simp [hv]⟩
            rw [← hpu]; exact before_append_cross (l₁ := [a]) (by simp) hvmem
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            have hsub : Before rest u v :=
              ⟨p', q', by simp at hp; omega, by simp at hq; omega, by omega, hpu, hqv⟩
            exact before_append_right (l₁ := [a]) (ih.mpr hsub)
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hau : a ≠ u := by omega
      have hav : a ≠ v := by omega
      rw [ih]
      constructor
      · exact before_append_right (l₁ := [a])
      · rintro ⟨p, q, hp, hq, hpq, hpu, hqv⟩
        cases p with
        | zero => simp at hpu; exact (hau hpu).elim
        | succ p' =>
          cases q with
          | zero => omega
          | succ q' =>
            exact ⟨p', q', by simp at hp; omega, by simp at hq; omega, by omega, hpu, hqv⟩

lemma Decomp.hasBigAscBefore_slot_iff {i : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) {t : ℕ} (ht : t < d.pairs.length) {c : ℕ} (hc : c ∈ (d.pairs[t]).1) :
    HasBigAscBefore (i + 1) d.toList c ↔ d.hasAscBeforeSlot t := by
  -- The elements > i strictly before c ∈ A_t in d.toList are EXACTLY d.bigPrefix t!
  have hpre_split : d.toList = (d.P ++ d.A0 ++ d.B0 ++ ((d.pairs.take t).flatMap fun ab => ab.1 ++ ab.2)) ++
      ((d.pairs[t]).1 ++ (d.pairs[t]).2 ++ ((d.pairs.drop (t + 1)).flatMap fun ab => ab.1 ++ ab.2)) := by
    unfold Decomp.toList Decomp.tailList
    rw [flatMap_split_at d.pairs t ht]
    simp [List.append_assoc]
  have hfilter_eq : (d.P ++ d.A0 ++ d.B0 ++ ((d.pairs.take t).flatMap fun ab => ab.1 ++ ab.2)).filter
      (fun x => decide (i < x)) = d.bigPrefix t := by
    unfold Decomp.bigPrefix
    have hA0f : d.A0.filter (fun x => decide (i < x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [Decomp.A0, List.mem_append, List.mem_singleton] at hx
      simp only [decide_eq_true_eq, not_lt]
      rcases hx with (h | rfl) | h
      · exact Nat.le_of_lt (hv.hL x h)
      · exact le_rfl
      · exact Nat.le_of_lt (hv.hR x h)
    have htakef : ((d.pairs.take t).flatMap fun ab => ab.1 ++ ab.2).filter (fun x => decide (i < x)) =
        ((d.Bs.take t).flatten).filter (fun x => decide (i < x)) := by
      have hsub : ∀ ps : List (List ℕ × List ℕ),
          (∀ ab ∈ ps, ∀ x ∈ ab.1, x < i) →
          (ps.flatMap fun ab => ab.1 ++ ab.2).filter (fun x => decide (i < x)) =
          ((ps.map Prod.snd).flatten).filter (fun x => decide (i < x)) := by
        intro ps hps
        induction ps with
        | nil => simp
        | cons ab rest ih =>
          simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, List.filter_append]
          have hab : ab.1.filter (fun x => decide (i < x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            have := hps ab (by simp) x hx
            simp only [decide_eq_true_eq]; omega
          rw [hab, List.nil_append, ih (fun p hp => hps p (by simp [hp]))]
      have hBs_take : d.Bs.take t = (d.pairs.take t).map Prod.snd := by
        simp [Decomp.Bs, List.map_take]
      rw [hBs_take]
      exact hsub (d.pairs.take t) (fun ab hab => hv.hpairs_A_lt ab (List.mem_of_mem_take hab))
    simp only [List.filter_append, hA0f, List.append_nil, htakef]
  have hmem_gt_before : ∀ v, i < v →
      (Before d.toList v c ↔ v ∈ d.P ++ d.A0 ++ d.B0 ++ ((d.pairs.take t).flatMap fun ab => ab.1 ++ ab.2)) := by
    intro v hvgt
    set pre := d.P ++ d.A0 ++ d.B0 ++ ((d.pairs.take t).flatMap fun ab => ab.1 ++ ab.2)
    set suf := (d.pairs[t]).1 ++ (d.pairs[t]).2 ++ ((d.pairs.drop (t + 1)).flatMap fun ab => ab.1 ++ ab.2)
    have hnd_s : (pre ++ suf).Nodup := hpre_split ▸ hnd
    have hc_suf : c ∈ suf := List.mem_append_left _ (List.mem_append_left _ hc)
    have hc_not_pre : c ∉ pre := fun hm =>
      (List.nodup_append.mp hnd_s).2.2 c hm c hc_suf rfl
    constructor
    · intro hvc
      rw [hpre_split, before_append_iff hnd_s] at hvc
      rcases hvc with h1 | h2 | ⟨hvpre, _⟩
      · exact (hc_not_pre h1.mem_right).elim
      · exfalso
        -- v > i cannot be before c ∈ A_t inside suf = A_t ++ (B_t ++ drop)!
        have hsuf' : suf = (d.pairs[t]).1 ++ ((d.pairs[t]).2 ++ ((d.pairs.drop (t + 1)).flatMap fun ab => ab.1 ++ ab.2)) := by
          simp [suf, List.append_assoc]
        have hnd_suf : suf.Nodup := (List.nodup_append.mp hnd_s).2.1
        rw [hsuf', before_append_iff (by rwa [← hsuf'])] at h2
        rcases h2 with hA | hB | ⟨hvA, _⟩
        · have := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) v hA.mem_left; omega
        · have hc_not_B : c ∉ (d.pairs[t]).2 ++ ((d.pairs.drop (t + 1)).flatMap fun ab => ab.1 ++ ab.2) := by
            rw [hsuf'] at hnd_suf
            intro hm; exact (List.nodup_append.mp hnd_suf).2.2 c hc c hm rfl
          exact hc_not_B hB.mem_right
        · have := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) v hvA; omega
      · exact hvpre
    · intro hvpre
      rw [hpre_split]; exact before_append_cross hvpre hc_suf
  constructor
  · rintro ⟨u, v, huv, hvc, hu, hlt⟩
    have hugt : i < u := by omega
    have hvgt : i < v := by omega
    have hvpre := (hmem_gt_before v hvgt).mp hvc
    have hupre := (hmem_gt_before u hugt).mp (huv.trans hnd hvc)
    set pre := d.P ++ d.A0 ++ d.B0 ++ ((d.pairs.take t).flatMap fun ab => ab.1 ++ ab.2)
    have hnd_s : (pre ++ ((d.pairs[t]).1 ++ (d.pairs[t]).2 ++
        ((d.pairs.drop (t + 1)).flatMap fun ab => ab.1 ++ ab.2))).Nodup := hpre_split ▸ hnd
    have huv_pre : Before pre u v := by
      rw [hpre_split, before_append_iff hnd_s] at huv
      rcases huv with h1 | h2 | ⟨_, hv2⟩
      · exact h1
      · exfalso; exact (List.nodup_append.mp hnd_s).2.2 u hupre u h2.mem_left rfl
      · exfalso; exact (List.nodup_append.mp hnd_s).2.2 v hvpre v hv2 rfl
    have huv_f : Before (d.bigPrefix t) u v := by
      rw [← hfilter_eq, before_filter_gt_iff hugt hvgt]
      exact huv_pre
    intro hpw
    have := pairwise_iff_before.mp hpw u v huv_f
    omega
  · intro hasc
    rw [Decomp.hasAscBeforeSlot, pairwise_iff_before] at hasc
    push Not at hasc
    obtain ⟨u, v, huv_f, hle⟩ := hasc
    have hu_mem : u ∈ d.bigPrefix t := huv_f.mem_left
    have hv_mem : v ∈ d.bigPrefix t := huv_f.mem_right
    have hugt : i < u := by
      unfold Decomp.bigPrefix at hu_mem
      simpa using (List.mem_filter.mp hu_mem).2
    have hvgt : i < v := by
      unfold Decomp.bigPrefix at hv_mem
      simpa using (List.mem_filter.mp hv_mem).2
    rw [← hfilter_eq, before_filter_gt_iff hugt hvgt] at huv_f
    set pre := d.P ++ d.A0 ++ d.B0 ++ ((d.pairs.take t).flatMap fun ab => ab.1 ++ ab.2)
    have hnd_pre : pre.Nodup := by
      have hnd_s : (pre ++ ((d.pairs[t]).1 ++ (d.pairs[t]).2 ++
          ((d.pairs.drop (t + 1)).flatMap fun ab => ab.1 ++ ab.2))).Nodup := hpre_split ▸ hnd
      exact (List.nodup_append.mp hnd_s).1
    have hne : u ≠ v := huv_f.ne hnd_pre
    have huv : Before d.toList u v := by
      rw [hpre_split]; exact before_append_left huv_f
    have hvc : Before d.toList v c := (hmem_gt_before v hvgt).mpr huv_f.mem_right
    exact ⟨u, v, huv, hvc, by omega, by omega⟩

lemma Decomp.hasBigAscBefore_i_of_slot {i : ℕ} {d : Decomp i} (hv : d.Valid)
    {t : ℕ} (ht : t < d.pairs.length) {c : ℕ} (hc : c ∈ (d.pairs[t]).1) :
    HasBigAscBefore i d.toList c := by
  have hc_tail : c ∈ d.tailList := mem_tailList_slots.mpr ⟨t, ht, Or.inl hc⟩
  obtain ⟨b, _, hbgt, hib, hbc⟩ := hv.mem_tail_of_B0_ne (x := i) (by simp [Decomp.A0]) hc_tail
  exact ⟨i, b, hib, hbc, le_rfl, hbgt⟩

lemma Decomp.hasBigAscBefore_pre_eq {i : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) {c : ℕ} (hc : c ∈ d.P ++ d.A0) :
    HasBigAscBefore i d.toList c ↔ HasBigAscBefore (i + 1) d.toList c := by
  constructor
  · rintro ⟨u, v, huv, hvc, hu, hlt⟩
    have hui : u ≠ i := by
      intro hui; subst u
      -- u = i ∈ A0, v > i, Before d.toList i v ∧ Before d.toList v c with c ∈ P ++ A0: impossible!
      have hv_post : v ∈ d.B0 ++ d.tailList := by
        have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
          simp [Decomp.toList, List.append_assoc]
        rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at huv
        rcases huv with h1 | h2 | ⟨_, h2⟩
        · exfalso
          -- v ∈ P ++ A0 with Before (P ++ A0) i v: so v ∈ R, hence v < i, contradicting i < v!
          have h1' : Before (d.P ++ d.L ++ [i] ++ d.R) i v := by
            simpa [Decomp.A0, List.append_assoc] using h1
          have hnd1 : ((d.P ++ d.L ++ [i]) ++ d.R).Nodup := by
            rw [hsplit] at hnd
            simpa [Decomp.A0, List.append_assoc] using (List.nodup_append.mp hnd).1
          rw [before_append_iff hnd1] at h1'
          rcases h1' with hPLi | hR | ⟨_, hvR⟩
          · have hnd2 : ((d.P ++ d.L) ++ [i]).Nodup := (List.nodup_append.mp hnd1).1
            rw [before_append_iff hnd2] at hPLi
            rcases hPLi with hPL | hi1 | ⟨hiPL, _⟩
            · exact (List.nodup_append.mp hnd2).2.2 i hPL.mem_left i (by simp) rfl
            · exact hi1.not_singleton
            · exact (List.nodup_append.mp hnd2).2.2 i hiPL i (by simp) rfl
          · have := hv.hR v hR.mem_right; omega
          · have := hv.hR v hvR; omega
        · exact h2.mem_right
        · exact h2
      have hcv : Before d.toList c v := by
        have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
          simp [Decomp.toList, List.append_assoc]
        rw [hsplit]; exact before_append_cross hc hv_post
      exact hvc.asymm hnd hcv
    exact ⟨u, v, huv, hvc, by omega, hlt⟩
  · rintro ⟨u, v, huv, hvc, hu, hlt⟩
    exact ⟨u, v, huv, hvc, by omega, hlt⟩

/-! ### Deducing block structure from `InvGen` -/

lemma Decomp.blocks_decreasing_of_invGen {i k_asc : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) (hinv : InvGen i k_asc d.toList)
    (t : ℕ) (ht : t < d.pairs.length) : (d.pairs[t]).1.Pairwise (· > ·) := by
  rw [pairwise_iff_before]
  intro c y hcy_A
  have hcA : c ∈ (d.pairs[t]).1 := hcy_A.mem_left
  have hyA : y ∈ (d.pairs[t]).1 := hcy_A.mem_right
  have hclt : c < i := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) c hcA
  have hylt : y < i := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) y hyA
  have hc_tail : c ∈ d.tailList := mem_tailList_slots.mpr ⟨t, ht, Or.inl hcA⟩
  have hy_tail : y ∈ d.tailList := mem_tailList_slots.mpr ⟨t, ht, Or.inl hyA⟩
  obtain ⟨b, _, hbgt, hib, hbc⟩ := hv.mem_tail_of_B0_ne (x := i) (by simp [Decomp.A0]) hc_tail
  have hcy : Before d.toList c y :=
    (d.before_toList_tail_iff hnd hc_tail hy_tail).mpr
      ((before_tailList_same_A_iff (d.toList_nodup_tail hnd) ht hcA hyA).mpr hcy_A)
  have hnotsep : ¬ Separated d.toList i c y := by
    rintro ⟨w, hcw, hwy, hiw⟩
    have hw_tail : w ∈ d.tailList := by
      have hsplit : d.toList = (d.P ++ d.A0 ++ d.B0) ++ d.tailList := rfl
      by_contra hnot
      have hw_pre : w ∈ d.P ++ d.A0 ++ d.B0 := by
        have hm := hcw.mem_right
        rw [hsplit, List.mem_append] at hm
        exact hm.resolve_right hnot
      exact d.not_before_toList_tail_pre hnd hc_tail hw_pre hcw
    obtain ⟨s, hs, hAw | hBw⟩ := mem_tailList_slots.mp hw_tail
    · have := hv.hpairs_A_lt d.pairs[s] (List.getElem_mem hs) w hAw; omega
    · rw [d.before_toList_tail_iff hnd hc_tail hw_tail] at hcw
      rw [d.before_toList_tail_iff hnd hw_tail hy_tail] at hwy
      rcases lt_trichotomy s t with hst | rfl | hts
      · exact hcw.asymm (d.toList_nodup_tail hnd)
          (before_tailList_of_slot_lt hs ht hst (Or.inr hBw) (Or.inl hcA))
      · exact hwy.asymm (d.toList_nodup_tail hnd)
          (before_tailList_A_B_same ht hyA hBw)
      · exact hwy.asymm (d.toList_nodup_tail hnd)
          (before_tailList_of_slot_lt ht hs hts (Or.inl hyA) (Or.inr hBw))
  have hiff := hinv i b c y hib hbc hcy hbgt hclt hylt
  have hnotlt : ¬ (c < y) := by
    intro hlt
    rcases hiff.mp hlt with (h1 | h2) | ⟨hsep, _⟩
    · omega
    · omega
    · exact hnotsep hsep
  have hne : c ≠ y := hcy.ne hnd
  omega

lemma Decomp.blocks_order_of_invGen_hi {i : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) (hinv : InvGen i (i + 1) d.toList)
    {s t : ℕ} (hs : s < d.pairs.length) (ht : t < d.pairs.length) (hst : s < t) :
    (d.cutoff ≤ s → BlockLt (d.pairs[s]).1 (d.pairs[t]).1) ∧
    (s < d.cutoff → BlockLt (d.pairs[t]).1 (d.pairs[s]).1) := by
  have hsep_ab : ∀ x ∈ (d.pairs[s]).1, ∀ y ∈ (d.pairs[t]).1,
      ∃ b, i < b ∧ Before d.toList i b ∧ Before d.toList b x ∧ Before d.toList x y ∧
      Separated d.toList i x y := by
    intro x hx y hy
    have hx_t : x ∈ d.tailList := mem_tailList_slots.mpr ⟨s, hs, Or.inl hx⟩
    have hy_t : y ∈ d.tailList := mem_tailList_slots.mpr ⟨t, ht, Or.inl hy⟩
    obtain ⟨b, _, hbgt, hib, hbx⟩ := hv.mem_tail_of_B0_ne (x := i) (by simp [Decomp.A0]) hx_t
    have hxy : Before d.toList x y :=
      (d.before_toList_tail_iff hnd hx_t hy_t).mpr
        (before_tailList_of_slot_lt hs ht hst (Or.inl hx) (Or.inl hy))
    have hBs_ne : (d.pairs[s]).2 ≠ [] := hv.hpairs_B_ne s (by omega)
    obtain ⟨w, ws, hBs⟩ := List.exists_cons_of_ne_nil hBs_ne
    have hwB : w ∈ (d.pairs[s]).2 := by simp [hBs]
    have hwgt : i < w := hv.hpairs_B_gt d.pairs[s] (List.getElem_mem hs) w hwB
    have hw_t : w ∈ d.tailList := mem_tailList_slots.mpr ⟨s, hs, Or.inr hwB⟩
    have hxw : Before d.toList x w :=
      (d.before_toList_tail_iff hnd hx_t hw_t).mpr (before_tailList_A_B_same hs hx hwB)
    have hwy : Before d.toList w y :=
      (d.before_toList_tail_iff hnd hw_t hy_t).mpr
        (before_tailList_of_slot_lt hs ht hst (Or.inr hwB) (Or.inl hy))
    exact ⟨b, hbgt, hib, hbx, hxy, ⟨w, hxw, hwy, hwgt⟩⟩
  constructor
  · intro hge x hx y hy
    obtain ⟨b, hbgt, hib, hbx, hxy, hsep⟩ := hsep_ab x hx y hy
    have hxlt := hv.hpairs_A_lt d.pairs[s] (List.getElem_mem hs) x hx
    have hylt := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) y hy
    have hasc : HasBigAscBefore (i + 1) d.toList x :=
      (d.hasBigAscBefore_slot_iff hv hnd hs hx).mpr ((d.hasAscBeforeSlot_iff_cutoff_le hs).mpr hge)
    exact (hinv i b x y hib hbx hxy hbgt hxlt hylt).mpr (Or.inr ⟨hsep, hasc⟩)
  · intro hlt y hy x hx
    obtain ⟨b, hbgt, hib, hbx, hxy, _⟩ := hsep_ab x hx y hy
    have hxlt := hv.hpairs_A_lt d.pairs[s] (List.getElem_mem hs) x hx
    have hylt := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) y hy
    have hnoasc : ¬ HasBigAscBefore (i + 1) d.toList x := by
      rw [d.hasBigAscBefore_slot_iff hv hnd hs hx, d.hasAscBeforeSlot_iff_cutoff_le hs]
      omega
    have hnotlt : ¬ (x < y) := by
      intro hxy_lt
      rcases (hinv i b x y hib hbx hxy hbgt hxlt hylt).mp hxy_lt with (h1 | h2) | ⟨_, ha⟩
      · omega
      · omega
      · exact hnoasc ha
    have hne : x ≠ y := hxy.ne hnd
    omega

lemma Decomp.blocks_order_of_invGen_lo {i : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) (hinv : InvGen i i d.toList)
    {s t : ℕ} (hs : s < d.pairs.length) (ht : t < d.pairs.length) (hst : s < t) :
    BlockLt (d.pairs[s]).1 (d.pairs[t]).1 := by
  intro x hx y hy
  have hxlt := hv.hpairs_A_lt d.pairs[s] (List.getElem_mem hs) x hx
  have hylt := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht) y hy
  have hx_t : x ∈ d.tailList := mem_tailList_slots.mpr ⟨s, hs, Or.inl hx⟩
  have hy_t : y ∈ d.tailList := mem_tailList_slots.mpr ⟨t, ht, Or.inl hy⟩
  obtain ⟨b, _, hbgt, hib, hbx⟩ := hv.mem_tail_of_B0_ne (x := i) (by simp [Decomp.A0]) hx_t
  have hxy : Before d.toList x y :=
    (d.before_toList_tail_iff hnd hx_t hy_t).mpr
      (before_tailList_of_slot_lt hs ht hst (Or.inl hx) (Or.inl hy))
  have hBs_ne : (d.pairs[s]).2 ≠ [] := hv.hpairs_B_ne s (by omega)
  obtain ⟨w, ws, hBs⟩ := List.exists_cons_of_ne_nil hBs_ne
  have hwB : w ∈ (d.pairs[s]).2 := by simp [hBs]
  have hwgt : i < w := hv.hpairs_B_gt d.pairs[s] (List.getElem_mem hs) w hwB
  have hw_t : w ∈ d.tailList := mem_tailList_slots.mpr ⟨s, hs, Or.inr hwB⟩
  have hxw : Before d.toList x w :=
    (d.before_toList_tail_iff hnd hx_t hw_t).mpr (before_tailList_A_B_same hs hx hwB)
  have hwy : Before d.toList w y :=
    (d.before_toList_tail_iff hnd hw_t hy_t).mpr
      (before_tailList_of_slot_lt hs ht hst (Or.inr hwB) (Or.inl hy))
  have hsep : Separated d.toList i x y := ⟨w, hxw, hwy, hwgt⟩
  have hasc : HasBigAscBefore i d.toList x := d.hasBigAscBefore_i_of_slot hv hs hx
  exact (hinv i b x y hib hbx hxy hbgt hxlt hylt).mpr (Or.inr ⟨hsep, hasc⟩)

/-! ### Definitions of `applyS` and `applyV`, and mutual inverse proofs -/

def Decomp.applyS {i : ℕ} (d : Decomp i) : Decomp i :=
  d.withAs (d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B)))

def Decomp.applyV {i : ℕ} (d : Decomp i) : Decomp i :=
  let As' := d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B))
  let c := d.cutoff
  d.withAs ((As'.drop (As'.length - c)).reverse ++ As'.take (As'.length - c))

lemma blockKey_lt_of_blockLt {A B : List ℕ} (hA : A ≠ []) (hB : B ≠ []) (h : BlockLt A B) :
    blockKey A < blockKey B := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil hA
  obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_ne_nil hB
  exact h a (by simp) b (by simp)

lemma pairwise_blockLt_unique {L1 L2 : List (List ℕ)} (hperm : L1.Perm L2)
    (hne : ∀ A ∈ L1, A ≠ []) (h1 : L1.Pairwise BlockLt) (h2 : L2.Pairwise BlockLt) :
    L1 = L2 := by
  have hkey_inj : ∀ A ∈ L1, ∀ B ∈ L1, blockKey A = blockKey B → A = B := by
    intro A hA B hB hkeq
    by_contra hneAB
    have hdisj : BlockLt A B ∨ BlockLt B A := by
      rw [List.mem_iff_getElem] at hA hB
      rcases hA with ⟨p, hp, rfl⟩
      rcases hB with ⟨q, hq, rfl⟩
      rcases lt_trichotomy p q with h | rfl | h
      · exact Or.inl (List.pairwise_iff_getElem.mp h1 p q hp hq h)
      · exact (hneAB rfl).elim
      · exact Or.inr (List.pairwise_iff_getElem.mp h1 q p hq hp h)
    rcases hdisj with hAB | hBA
    · have := blockKey_lt_of_blockLt (hne A hA) (hne B hB) hAB; omega
    · have := blockKey_lt_of_blockLt (hne B hB) (hne A hA) hBA; omega
  have h1' : L1.Pairwise (fun A B => blockKey A ≤ blockKey B) :=
    h1.imp_of_mem fun {A B} hA hB h => Nat.le_of_lt (blockKey_lt_of_blockLt (hne A hA) (hne B hB) h)
  have h2' : L2.Pairwise (fun A B => blockKey A ≤ blockKey B) :=
    h2.imp_of_mem fun {A B} hA hB h =>
      Nat.le_of_lt (blockKey_lt_of_blockLt (hne A (hperm.mem_iff.mpr hA)) (hne B (hperm.mem_iff.mpr hB)) h)
  exact hperm.eq_of_pairwise
    (fun {A B} hA hB hAB hBA => hkey_inj A hA B (hperm.mem_iff.mpr hB) (le_antisymm hAB hBA))
    h1' h2'

lemma mergeSort_eq_of_perm_pairwise_blockLt {L1 L2 : List (List ℕ)} (hperm : L1.Perm L2)
    (hne : ∀ A ∈ L2, A ≠ []) (h2 : L2.Pairwise BlockLt) :
    L1.mergeSort (fun A B => decide (blockKey A ≤ blockKey B)) = L2 := by
  set S := L1.mergeSort (fun A B => decide (blockKey A ≤ blockKey B))
  have hS_perm : S.Perm L2 := (List.mergeSort_perm L1 _).trans hperm
  have hS_pw_le : S.Pairwise (fun A B => blockKey A ≤ blockKey B) := by
    have h := List.pairwise_mergeSort (le := fun A B => decide (blockKey A ≤ blockKey B))
      (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) L1
    exact h.imp fun hab => by simpa using hab
  have hkey_inj : ∀ A ∈ L2, ∀ B ∈ L2, blockKey A = blockKey B → A = B := by
    intro A hA B hB hkeq
    by_contra hneAB
    rw [List.mem_iff_getElem] at hA hB
    rcases hA with ⟨p, hp, rfl⟩
    rcases hB with ⟨q, hq, rfl⟩
    rcases lt_trichotomy p q with h | rfl | h
    · have := blockKey_lt_of_blockLt (hne _ (List.getElem_mem hp)) (hne _ (List.getElem_mem hq))
        (List.pairwise_iff_getElem.mp h2 p q hp hq h); omega
    · exact hneAB rfl
    · have := blockKey_lt_of_blockLt (hne _ (List.getElem_mem hq)) (hne _ (List.getElem_mem hp))
        (List.pairwise_iff_getElem.mp h2 q p hq hp h); omega
  have h2_le : L2.Pairwise (fun A B => blockKey A ≤ blockKey B) :=
    h2.imp_of_mem fun {A B} hA hB h => Nat.le_of_lt (blockKey_lt_of_blockLt (hne A hA) (hne B hB) h)
  exact hS_perm.eq_of_pairwise
    (fun {A B} hA hB hAB hBA =>
      hkey_inj A (hS_perm.mem_iff.mp hA) B hB (le_antisymm hAB hBA))
    hS_pw_le h2_le

lemma Decomp.sorted_of_invGen_hi {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hinv : InvGen i (i + 1) d.toList) :
    let sorted := d.As.drop d.cutoff ++ (d.As.take d.cutoff).reverse
    sorted.Perm d.As ∧ sorted.Pairwise BlockLt ∧
    d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B)) = sorted := by
  set c := d.cutoff
  set sorted := d.As.drop c ++ (d.As.take c).reverse
  have hperm : sorted.Perm d.As := by
    have h1 : (d.As.take c).reverse.Perm (d.As.take c) := List.reverse_perm _
    have h2 : (d.As.drop c ++ d.As.take c).Perm (d.As.take c ++ d.As.drop c) := List.perm_append_comm
    simpa [List.take_append_drop] using ((List.Perm.refl _).append h1).trans h2
  have hpw : sorted.Pairwise BlockLt := by
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [List.length_drop, Decomp.As, List.length_map] at hp hq
      simp only [List.getElem_drop, Decomp.As, List.getElem_map]
      exact (d.blocks_order_of_invGen_hi hv hnd hinv (by omega) (by omega) (by omega)).1 (by omega)
    · rw [List.pairwise_reverse, List.pairwise_iff_getElem]
      intro p q hp hq hpq
      simp only [List.length_take, Decomp.As, List.length_map] at hp hq
      simp only [List.getElem_take, Decomp.As, List.getElem_map]
      exact (d.blocks_order_of_invGen_hi hv hnd hinv (by omega) (by omega) hpq).2 (by omega)
    · intro A hA B hB
      rw [List.mem_iff_getElem] at hA
      rcases hA with ⟨p, hp, rfl⟩
      rw [List.mem_reverse, List.mem_iff_getElem] at hB
      rcases hB with ⟨q, hq, rfl⟩
      simp only [List.length_drop, Decomp.As, List.length_map] at hp
      simp only [List.length_take, Decomp.As, List.length_map] at hq
      simp only [List.getElem_drop, List.getElem_take, Decomp.As, List.getElem_map]
      exact (d.blocks_order_of_invGen_hi hv hnd hinv (by omega) (by omega) (by omega)).2 (by omega)
  have hne : ∀ A ∈ sorted, A ≠ [] := fun A hA => by
    have hmem := hperm.mem_iff.mp hA
    rw [Decomp.As, List.mem_map] at hmem
    rcases hmem with ⟨p, hp, rfl⟩
    exact hv.hpairs_A_ne p hp
  have hms := mergeSort_eq_of_perm_pairwise_blockLt hperm.symm hne hpw
  exact ⟨hperm, hpw, hms⟩

lemma Decomp.applyV_applyS {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hinv : InvGen i (i + 1) d.toList) :
    d.applyS.applyV = d := by
  obtain ⟨hperm, hpw, hms⟩ := d.sorted_of_invGen_hi hv hnd hinv
  have hlenS : (d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B))).length = d.pairs.length := by
    rw [(List.mergeSort_perm _ _).length_eq]; simp [Decomp.As]
  have hS_As : d.applyS.As = d.As.drop d.cutoff ++ (d.As.take d.cutoff).reverse := by
    unfold Decomp.applyS
    rw [d.withAs_As hlenS, hms]
  have hS_cut : d.applyS.cutoff = d.cutoff := d.cutoff_withAs hlenS
  have hne : ∀ A ∈ d.applyS.As, A ≠ [] := fun A hA => by
    rw [hS_As] at hA
    have hm := hperm.mem_iff.mp hA
    rw [Decomp.As, List.mem_map] at hm
    rcases hm with ⟨p, hp, rfl⟩; exact hv.hpairs_A_ne p hp
  have hS_ms : d.applyS.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B)) = d.applyS.As :=
    mergeSort_eq_of_perm_pairwise_blockLt (List.Perm.refl _) hne (hS_As ▸ hpw)
  unfold Decomp.applyV
  dsimp only
  rw [hS_ms, hS_cut, hS_As]
  have hcle : d.cutoff ≤ d.As.length := by simpa [Decomp.As] using d.cutoff_le
  have hlen_drop : (d.As.drop d.cutoff).length = d.As.length - d.cutoff := List.length_drop
  have hlen_tot : (d.As.drop d.cutoff ++ (d.As.take d.cutoff).reverse).length = d.As.length := by
    simp; omega
  have hdrop : (d.As.drop d.cutoff ++ (d.As.take d.cutoff).reverse).drop
      ((d.As.drop d.cutoff ++ (d.As.take d.cutoff).reverse).length - d.cutoff) =
      (d.As.take d.cutoff).reverse := by
    rw [hlen_tot, List.drop_append]
    simp [hlen_drop]; omega
  have htake : (d.As.drop d.cutoff ++ (d.As.take d.cutoff).reverse).take
      ((d.As.drop d.cutoff ++ (d.As.take d.cutoff).reverse).length - d.cutoff) =
      d.As.drop d.cutoff := by
    rw [hlen_tot, List.take_append_of_le_length (by omega)]
    simp [hlen_drop]
  rw [hdrop, htake, List.reverse_reverse, List.take_append_drop]
  unfold Decomp.applyS
  rw [d.withAs_withAs hlenS, d.withAs_self]

lemma Decomp.applyS_applyV {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hinv : InvGen i i d.toList) :
    d.applyV.applyS = d := by
  have hpw : d.As.Pairwise BlockLt := by
    rw [List.pairwise_iff_getElem]
    intro s t hs ht hst
    simp only [Decomp.As, List.length_map] at hs ht
    simp only [Decomp.As, List.getElem_map]
    exact d.blocks_order_of_invGen_lo hv hnd hinv hs ht hst
  have hne : ∀ A ∈ d.As, A ≠ [] := fun A hA => by
    rw [Decomp.As, List.mem_map] at hA
    rcases hA with ⟨p, hp, rfl⟩; exact hv.hpairs_A_ne p hp
  have hms : d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B)) = d.As :=
    mergeSort_eq_of_perm_pairwise_blockLt (List.Perm.refl _) hne hpw
  set rearr := (d.As.drop (d.As.length - d.cutoff)).reverse ++ d.As.take (d.As.length - d.cutoff)
  have hperm_r : rearr.Perm d.As := by
    have h1 : (d.As.drop (d.As.length - d.cutoff)).reverse.Perm (d.As.drop (d.As.length - d.cutoff)) :=
      List.reverse_perm _
    have h2 : (d.As.drop (d.As.length - d.cutoff) ++ d.As.take (d.As.length - d.cutoff)).Perm
        (d.As.take (d.As.length - d.cutoff) ++ d.As.drop (d.As.length - d.cutoff)) := List.perm_append_comm
    simpa [rearr, List.take_append_drop] using (h1.append (List.Perm.refl _)).trans h2
  have hlen_r : rearr.length = d.pairs.length := by rw [hperm_r.length_eq]; simp [Decomp.As]
  have hV_eq : d.applyV = d.withAs rearr := by simp [Decomp.applyV, hms, rearr]
  unfold Decomp.applyS
  rw [hV_eq, d.withAs_As hlen_r, d.withAs_withAs hlen_r]
  rw [mergeSort_eq_of_perm_pairwise_blockLt hperm_r hne hpw, d.withAs_self]

/-! ### Unified `InvGen` preservation theorem for `withAs` (covering both `applyS` and `applyV`) -/

lemma Decomp.invGen_withAs {i k_old k_new : ℕ} {d : Decomp i} (hv : d.Valid)
    (hnd : d.toList.Nodup) (hinv : InvGen i k_old d.toList)
    (hk_old : k_old = i ∨ k_old = i + 1) (hk_new : k_new = i ∨ k_new = i + 1)
    {As' : List (List ℕ)} (hperm : As'.Perm d.As)
    (hord : ∀ (t1 t2 : ℕ) (h1 : t1 < As'.length) (h2 : t2 < As'.length), t1 < t2 →
      ((k_new = i ∨ d.cutoff ≤ t1) → BlockLt As'[t1] As'[t2]) ∧
      ((k_new = i + 1 ∧ t1 < d.cutoff) → BlockLt As'[t2] As'[t1])) :
    InvGen i k_new (d.withAs As').toList := by
  set d' := d.withAs As'
  have hv' : d'.Valid := d.withAs_valid hv hperm
  have hnd' : d'.toList.Nodup := d.withAs_toList_nodup hnd hperm
  have hlen : As'.length = d.pairs.length := by rw [hperm.length_eq]; simp [Decomp.As]
  have hplen : d'.pairs.length = d.pairs.length := by simp [d', Decomp.withAs, Decomp.Bs, hlen]
  have hA'_get : ∀ (t : ℕ) (ht : t < d'.pairs.length), (d'.pairs[t]).1 = As'[t]'(by omega) := by
    intro t ht; simp [d', Decomp.withAs]
  have hB'_get : ∀ (t : ℕ) (ht : t < d'.pairs.length), (d'.pairs[t]).2 = (d.pairs[t]'(by omega)).2 := by
    intro t ht; simp [d', Decomp.withAs, Decomp.Bs]
  have hdec : ∀ (t : ℕ) (ht : t < d'.pairs.length), (d'.pairs[t]).1.Pairwise (· > ·) := by
    intro t ht
    rw [hA'_get t ht]
    have hmem : As'[t]'(by omega) ∈ d.As := hperm.mem_iff.mp (List.getElem_mem (by omega))
    rw [Decomp.As, List.mem_map] at hmem
    rcases hmem with ⟨p, hp, hpeq⟩
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨s, hs, rfl⟩
    rw [← hpeq]
    exact d.blocks_decreasing_of_invGen hv hnd hinv s hs
  -- Helper: any element < i in d'.toList lies in P ++ A0 or in tailList (and same for d)
  have hlt_split : ∀ (d1 : Decomp i), d1.Valid → ∀ x ∈ d1.toList, x < i →
      x ∈ d1.P ++ d1.A0 ∨ x ∈ d1.tailList := by
    intro d1 hv1 x hx hxlt
    unfold Decomp.toList at hx
    rw [List.mem_append, List.mem_append] at hx
    rcases hx with (hPA | hB0) | hT
    · exact Or.inl hPA
    · have := hv1.hB0_gt x hB0; omega
    · exact Or.inr hT
  -- Helper: no element < i can occur in d.tailList if there is a, b ∈ P ++ A0 with i < a < b
  -- More generally: if Before d a b with i < a < b, and Before d b c with i ≤ c, then no y < i has Before d c y!
  have hno_drop : ∀ a b c y, i < a → a < b → i ≤ c → c < a → y < i →
      Before d.toList a b → Before d.toList b c → Before d.toList c y → False := by
    intro a b c y hia hab hic hca hyi hab_d hbc_d hcy_d
    have := (hinv a b c y hab_d hbc_d hcy_d hab hca (by omega)).mpr (Or.inl (Or.inl hic))
    omega
  -- Helper: for c ∈ P ++ A0, Before d' x y with x, y ∈ P ++ A0 agrees with d
  have hPA_eq : d'.P ++ d'.A0 = d.P ++ d.A0 := rfl
  have hPAB_eq : d'.P ++ d'.A0 ++ d'.B0 = d.P ++ d.A0 ++ d.B0 := rfl
  have hbefore_PA_iff : ∀ x y, x ∈ d.P ++ d.A0 → y ∈ d.P ++ d.A0 →
      (Before d'.toList x y ↔ Before d.toList x y) := by
    intro x y hx hy
    have hx' : x ∈ d'.P ++ d'.A0 ++ d'.B0 := List.mem_append_left _ hx
    have hy' : y ∈ d'.P ++ d'.A0 ++ d'.B0 := List.mem_append_left _ hy
    rw [d'.before_toList_pre_iff hnd' hx' hy', d.before_toList_pre_iff hnd
      (List.mem_append_left _ hx) (List.mem_append_left _ hy), hPAB_eq]
  have hmem_PA_of_before : ∀ (d1 : Decomp i), d1.toList.Nodup → ∀ x y,
      Before d1.toList x y → y ∈ d1.P ++ d1.A0 → x ∈ d1.P ++ d1.A0 := by
    intro d1 hnd1 x y hxy hy
    have hsplit : d1.toList = (d1.P ++ d1.A0) ++ (d1.B0 ++ d1.tailList) := by
      simp [Decomp.toList, List.append_assoc]
    rw [hsplit, before_append_iff (by simpa [hsplit] using hnd1)] at hxy
    rcases hxy with h1 | h2 | ⟨_, hy2⟩
    · exact h1.mem_left
    · exfalso; rw [hsplit] at hnd1
      exact (List.nodup_append.mp hnd1).2.2 y hy y h2.mem_right rfl
    · exfalso; rw [hsplit] at hnd1
      exact (List.nodup_append.mp hnd1).2.2 y hy y hy2 rfl
  intro a b c y hab hbc hcy hlt_ab hca hya
  by_cases hcd_ge : i ≤ c ∨ i ≤ y
  · -- Case 1: i ≤ c ∨ i ≤ y (so a > i, b > a > i). Need to prove c < y!
    have hia : i < a := by omega
    have hib : i < b := by omega
    have hab_d : Before d.toList a b := (d.before_withAs_of_ge hv hnd hperm (by omega) (by omega)).mp hab
    have hcy_lt : c < y := by
      rcases hcd_ge with hic | hiy
      · by_cases hiy2 : i ≤ y
        · have hbc_d := (d.before_withAs_of_ge hv hnd hperm (by omega) hic).mp hbc
          have hcy_d := (d.before_withAs_of_ge hv hnd hperm hic hiy2).mp hcy
          exact (hinv a b c y hab_d hbc_d hcy_d hlt_ab hca hya).mpr (Or.inl (Or.inl hic))
        · exfalso
          have hyi : y < i := by omega
          have hbc_d := (d.before_withAs_of_ge hv hnd hperm (by omega) hic).mp hbc
          rcases hlt_split d' hv' y hcy.mem_right hyi with hyPA | hyT
          · have hcPA : c ∈ d'.P ++ d'.A0 := hmem_PA_of_before d' hnd' c y hcy hyPA
            have hcy_d : Before d.toList c y := (hbefore_PA_iff c y hcPA hyPA).mp hcy
            exact hno_drop a b c y hia hlt_ab hic hca hyi hab_d hbc_d hcy_d
          · obtain ⟨t, ht, hyA⟩ := (hv'.mem_tailList_lt_iff).mp ⟨hyT, hyi⟩
            -- Pick ANY y0 ∈ (d.pairs[t]).1!
            have ht_d : t < d.pairs.length := by omega
            have hne0 := hv.hpairs_A_ne d.pairs[t] (List.getElem_mem ht_d)
            obtain ⟨y0, ys0, hAt0⟩ := List.exists_cons_of_ne_nil hne0
            have hy0A : y0 ∈ (d.pairs[t]).1 := by simp [hAt0]
            have hy0i : y0 < i := hv.hpairs_A_lt d.pairs[t] (List.getElem_mem ht_d) y0 hy0A
            have hy0T : y0 ∈ d.tailList := mem_tailList_slots.mpr ⟨t, ht_d, Or.inl hy0A⟩
            have hcy0_d : Before d.toList c y0 := by
              have hcmem := hcy.mem_left
              unfold Decomp.toList at hcmem
              rw [List.mem_append] at hcmem
              rcases hcmem with hcPAB | hcT
              · exact d.before_toList_pre_tail hcPAB hy0T
              · obtain ⟨s, hs, hAc | hBc⟩ := mem_tailList_slots.mp hcT
                · have := hv'.hpairs_A_lt d'.pairs[s] (List.getElem_mem hs) c hAc; omega
                · have hst : s < t := by
                    rw [d'.before_toList_tail_iff hnd' hcT hyT] at hcy
                    by_contra hge
                    rcases lt_or_eq_of_le (not_lt.mp hge) with hts | hts_eq
                    · exact hcy.asymm (d'.toList_nodup_tail hnd')
                        (before_tailList_of_slot_lt ht hs hts (Or.inl hyA) (Or.inr hBc))
                    · subst s
                      exact hcy.asymm (d'.toList_nodup_tail hnd')
                        (before_tailList_A_B_same ht hyA hBc)
                  have hcB_d : c ∈ (d.pairs[s]'(by omega)).2 := (hB'_get s hs) ▸ hBc
                  have hcT_d : c ∈ d.tailList := mem_tailList_slots.mpr ⟨s, by omega, Or.inr hcB_d⟩
                  exact (d.before_toList_tail_iff hnd hcT_d hy0T).mpr
                    (before_tailList_of_slot_lt (by omega) ht_d hst (Or.inr hcB_d) (Or.inl hy0A))
            exact hno_drop a b c y0 hia hlt_ab hic hca hy0i hab_d hbc_d hcy0_d
      · by_cases hic : i ≤ c
        · have hbc_d := (d.before_withAs_of_ge hv hnd hperm (by omega) hic).mp hbc
          have hcy_d := (d.before_withAs_of_ge hv hnd hperm hic hiy).mp hcy
          exact (hinv a b c y hab_d hbc_d hcy_d hlt_ab hca hya).mpr (Or.inl (Or.inl hic))
        · omega
    exact iff_of_true hcy_lt (Or.inl hcd_ge)
  · -- Case 2: c < i ∧ y < i!
    have hci : c < i := by omega
    have hyi : y < i := by omega
    have hnot_cd : ¬ (i ≤ c ∨ i ≤ y) := by omega
    simp only [hnot_cd, false_or]
    rcases hlt_split d' hv' c hcy.mem_left hci with hcPA | hcT
    · -- c ∈ P ++ A0! Hence a, b ∈ P ++ A0 too!
      have hbPA : b ∈ d'.P ++ d'.A0 := hmem_PA_of_before d' hnd' b c hbc hcPA
      have haPA : a ∈ d'.P ++ d'.A0 := hmem_PA_of_before d' hnd' a b hab hbPA
      have hcPA_d : c ∈ d.P ++ d.A0 := hcPA
      have hbPA_d : b ∈ d.P ++ d.A0 := hbPA
      have haPA_d : a ∈ d.P ++ d.A0 := haPA
      have hab_d : Before d.toList a b := (hbefore_PA_iff a b haPA_d hbPA_d).mp hab
      have hbc_d : Before d.toList b c := (hbefore_PA_iff b c hbPA_d hcPA_d).mp hbc
      -- HasBigAscBefore is invariant before c ∈ P ++ A0 for BOTH i and i + 1!
      have hasc_iff : HasBigAscBefore k_new d'.toList c ↔ HasBigAscBefore k_old d.toList c := by
        have hstep1 : HasBigAscBefore k_new d'.toList c ↔ HasBigAscBefore (i + 1) d'.toList c := by
          rcases hk_new with hkn | hkn
          · subst k_new; exact d'.hasBigAscBefore_pre_eq hv' hnd' hcPA
          · subst k_new; rfl
        have hstep2 : HasBigAscBefore k_old d.toList c ↔ HasBigAscBefore (i + 1) d.toList c := by
          rcases hk_old with hko | hko
          · subst k_old; exact d.hasBigAscBefore_pre_eq hv hnd hcPA_d
          · subst k_old; rfl
        rw [hstep1, hstep2]
        constructor <;> rintro ⟨u, v, huv, hvc, hu, hlt⟩
        · have hvPA := hmem_PA_of_before d' hnd' v c hvc hcPA
          have huPA := hmem_PA_of_before d' hnd' u v huv hvPA
          exact ⟨u, v, (hbefore_PA_iff u v huPA hvPA).mp huv,
            (hbefore_PA_iff v c hvPA hcPA_d).mp hvc, hu, hlt⟩
        · have hvPA := hmem_PA_of_before d hnd v c hvc hcPA_d
          have huPA := hmem_PA_of_before d hnd u v huv hvPA
          exact ⟨u, v, (hbefore_PA_iff u v huPA hvPA).mpr huv,
            (hbefore_PA_iff v c hvPA hcPA_d).mpr hvc, hu, hlt⟩
      rcases hlt_split d' hv' y hcy.mem_right hyi with hyPA | hyT
      · -- Subcase 2a: y ∈ P ++ A0 too!
        have hyPA_d : y ∈ d.P ++ d.A0 := hyPA
        have hcy_d : Before d.toList c y := (hbefore_PA_iff c y hcPA_d hyPA_d).mp hcy
        have hsep_iff : Separated d'.toList a c y ↔ Separated d.toList a c y := by
          constructor <;> rintro ⟨w, hcw, hwy, haw⟩
          · have hwPA := hmem_PA_of_before d' hnd' w y hwy hyPA
            exact ⟨w, (hbefore_PA_iff c w hcPA_d hwPA).mp hcw,
              (hbefore_PA_iff w y hwPA hyPA_d).mp hwy, haw⟩
          · have hwPA := hmem_PA_of_before d hnd w y hwy hyPA_d
            exact ⟨w, (hbefore_PA_iff c w hcPA_d hwPA).mpr hcw,
              (hbefore_PA_iff w y hwPA hyPA_d).mpr hwy, haw⟩
        have hiff := hinv a b c y hab_d hbc_d hcy_d hlt_ab hca hya
        simp only [hnot_cd, false_or] at hiff
        rw [hiff, hsep_iff, hasc_iff]
      · -- Subcase 2b: c ∈ P ++ A0, y ∈ d'.tailList (hence y ∈ d.tailList too!)
        have hyT_d : y ∈ d.tailList := by
          obtain ⟨t, ht, hyA⟩ := (hv'.mem_tailList_lt_iff).mp ⟨hyT, hyi⟩
          rw [hA'_get t ht] at hyA
          have hm : As'[t]'(by omega) ∈ d.As := hperm.mem_iff.mp (List.getElem_mem (by omega))
          rw [Decomp.As, List.mem_map] at hm
          rcases hm with ⟨p, hp, hpeq⟩
          rw [List.mem_iff_getElem] at hp
          rcases hp with ⟨s, hs, rfl⟩
          rw [← hpeq] at hyA
          exact mem_tailList_slots.mpr ⟨s, hs, Or.inl hyA⟩
        -- Show a < i (cannot have i ≤ a, since i = a ⇒ b ∈ P++A0 > i impossible after i, and i < a ⇒ no_drop on (a, b, i, y)!)
        have hai : a < i := by
          by_contra hge
          have hia_cases : a = i ∨ i < a := by omega
          rcases hia_cases with haeq | hia
          · subst a
            -- a = i, b ∈ P ++ A0, Before d i b, i < b: so b ∈ R ⇒ b < i, contradiction!
            have hbi : Before (d.P ++ d.A0) i b := by
              have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
                simp [Decomp.toList, List.append_assoc]
              have h1 := hab_d
              rw [hsplit, before_append_iff (by simpa [hsplit] using hnd)] at h1
              rcases h1 with h | h | ⟨_, hb2⟩
              · exact h
              · exfalso; rw [hsplit] at hnd
                exact (List.nodup_append.mp hnd).2.2 b hbPA_d b h.mem_right rfl
              · exfalso; rw [hsplit] at hnd
                exact (List.nodup_append.mp hnd).2.2 b hbPA_d b hb2 rfl
            have hbi' : Before ((d.P ++ d.L ++ [i]) ++ d.R) i b := by
              simpa [Decomp.A0, List.append_assoc] using hbi
            have hnd1 : ((d.P ++ d.L ++ [i]) ++ d.R).Nodup := by
              have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
                simp [Decomp.toList, List.append_assoc]
              rw [hsplit] at hnd
              simpa [Decomp.A0, List.append_assoc] using (List.nodup_append.mp hnd).1
            rw [before_append_iff hnd1] at hbi'
            rcases hbi' with hPLi | hR | ⟨_, hbR⟩
            · have hnd2 : ((d.P ++ d.L) ++ [i]).Nodup := (List.nodup_append.mp hnd1).1
              rw [before_append_iff hnd2] at hPLi
              rcases hPLi with hPL | hi1 | ⟨hiPL, _⟩
              · exact (List.nodup_append.mp hnd2).2.2 i hPL.mem_left i (by simp) rfl
              · exact hi1.not_singleton
              · exact (List.nodup_append.mp hnd2).2.2 i hiPL i (by simp) rfl
            · have := hv.hR b hR.mem_right; omega
            · have := hv.hR b hbR; omega
          · -- i < a < b, b ∈ P ++ A0, so b ∈ P (as b > i), hence Before d b i ∧ Before d i y!
            have hbP : b ∈ d.P := by
              have hbPA' : b ∈ d.P ++ (d.L ++ [i] ++ d.R) := by simpa [Decomp.A0] using hbPA_d
              rw [List.mem_append] at hbPA'
              rcases hbPA' with hP | hA0
              · exact hP
              · exfalso
                simp only [List.mem_append, List.mem_singleton] at hA0
                rcases hA0 with (h | rfl) | h
                · have := hv.hL b h; omega
                · omega
                · have := hv.hR b h; omega
            have hbi_d : Before d.toList b i := by
              have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
                simp [Decomp.toList, List.append_assoc]
              rw [hsplit]; exact before_append_cross hbP (by simp [Decomp.A0])
            have hiy_d : Before d.toList i y :=
              d.before_toList_pre_tail (by simp [Decomp.A0]) hyT_d
            exact hno_drop a b i y hia hlt_ab le_rfl hia hyi hab_d hbi_d hiy_d
        -- Since a < i, B0 separates c and y in BOTH d' and d!
        have hcy_d : Before d.toList c y :=
          d.before_toList_pre_tail (List.mem_append_left _ hcPA_d) hyT_d
        obtain ⟨b0, _, hb0gt, hcb0, hb0y⟩ := hv.mem_tail_of_B0_ne hcPA_d hyT_d
        obtain ⟨b0', _, hb0'gt, hcb0', hb0'y⟩ := hv'.mem_tail_of_B0_ne hcPA hyT
        have hsep_d : Separated d.toList a c y := ⟨b0, hcb0, hb0y, by omega⟩
        have hsep_d' : Separated d'.toList a c y := ⟨b0', hcb0', hb0'y, by omega⟩
        have hiff := hinv a b c y hab_d hbc_d hcy_d hlt_ab hca hya
        simp only [hnot_cd, false_or, hsep_d, hsep_d', true_and] at hiff ⊢
        rw [hiff, hasc_iff]
    · -- Subcase 2c: c ∈ d'.tailList! Then y ∈ d'.tailList too!
      have hyT : y ∈ d'.tailList := by
        rcases hlt_split d' hv' y hcy.mem_right hyi with hyPA | hyT
        · exact (d'.not_before_toList_tail_pre hnd' hcT (List.mem_append_left _ hyPA) hcy).elim
        · exact hyT
      obtain ⟨t1, ht1, hcA⟩ := (hv'.mem_tailList_lt_iff).mp ⟨hcT, hci⟩
      obtain ⟨t2, ht2, hyA⟩ := (hv'.mem_tailList_lt_iff).mp ⟨hyT, hyi⟩
      have hle12 : t1 ≤ t2 := by
        by_contra hgt
        have hlt21 : t2 < t1 := by omega
        rw [d'.before_toList_tail_iff hnd' hcT hyT] at hcy
        exact hcy.asymm (d'.toList_nodup_tail hnd')
          (before_tailList_of_slot_lt ht2 ht1 hlt21 (Or.inl hyA) (Or.inl hcA))
      rcases eq_or_lt_of_le hle12 with hteq | hlt12
      · subst t2
        -- Same block t1 = t2: block is decreasing ⇒ ¬ (c < y), and ¬ Separated!
        have hcy_A : Before (d'.pairs[t1]).1 c y := by
          rw [d'.before_toList_tail_iff hnd' hcT hyT] at hcy
          exact (before_tailList_same_A_iff (d'.toList_nodup_tail hnd') ht1 hcA hyA).mp hcy
        have hgt_cy : y < c := pairwise_iff_before.mp (hdec t1 ht1) c y hcy_A
        have hnotsep : ¬ Separated d'.toList a c y := by
          rintro ⟨w, hcw, hwy, haw⟩
          have hwT : w ∈ d'.tailList := by
            by_contra hnot
            have hwPAB : w ∈ d'.P ++ d'.A0 ++ d'.B0 := by
              have hm := hcw.mem_right
              unfold Decomp.toList at hm
              exact (List.mem_append.mp hm).resolve_right hnot
            exact d'.not_before_toList_tail_pre hnd' hcT hwPAB hcw
          rw [d'.before_toList_tail_iff hnd' hcT hwT] at hcw
          rw [d'.before_toList_tail_iff hnd' hwT hyT] at hwy
          obtain ⟨s, hs, hAw | hBw⟩ := mem_tailList_slots.mp hwT
          · rcases lt_trichotomy s t1 with hlt | hst | hgt
            · exact hcw.asymm (d'.toList_nodup_tail hnd')
                (before_tailList_of_slot_lt hs ht1 hlt (Or.inl hAw) (Or.inl hcA))
            · subst s
              have hcw_A := (before_tailList_same_A_iff (d'.toList_nodup_tail hnd') ht1 hcA hAw).mp hcw
              have : w < c := pairwise_iff_before.mp (hdec t1 ht1) c w hcw_A
              omega
            · exact hwy.asymm (d'.toList_nodup_tail hnd')
                (before_tailList_of_slot_lt ht1 hs hgt (Or.inl hyA) (Or.inl hAw))
          · rcases lt_trichotomy s t1 with hlt | hst | hgt
            · exact hcw.asymm (d'.toList_nodup_tail hnd')
                (before_tailList_of_slot_lt hs ht1 hlt (Or.inr hBw) (Or.inl hcA))
            · subst s
              exact hwy.asymm (d'.toList_nodup_tail hnd')
                (before_tailList_A_B_same ht1 hyA hBw)
            · exact hwy.asymm (d'.toList_nodup_tail hnd')
                (before_tailList_of_slot_lt ht1 hs hgt (Or.inl hyA) (Or.inr hBw))
        have hnotlt : ¬ (c < y) := by omega
        simp [hnotlt, hnotsep]
      · -- Different blocks t1 < t2! First prove Separated d'.toList a c y ALWAYS holds!
        have hB_ne : (d'.pairs[t1]).2 ≠ [] := hv'.hpairs_B_ne t1 (by omega)
        obtain ⟨w, ws, hBt1⟩ := List.exists_cons_of_ne_nil hB_ne
        have hwB : w ∈ (d'.pairs[t1]).2 := by simp [hBt1]
        have hwgt : i < w := hv'.hpairs_B_gt d'.pairs[t1] (List.getElem_mem ht1) w hwB
        have hwT : w ∈ d'.tailList := mem_tailList_slots.mpr ⟨t1, ht1, Or.inr hwB⟩
        have hcw : Before d'.toList c w :=
          (d'.before_toList_tail_iff hnd' hcT hwT).mpr (before_tailList_A_B_same ht1 hcA hwB)
        have hwy : Before d'.toList w y :=
          (d'.before_toList_tail_iff hnd' hwT hyT).mpr
            (before_tailList_of_slot_lt ht1 ht2 hlt12 (Or.inr hwB) (Or.inl hyA))
        have hwa : a < w := by
          by_cases hia : i < a
          · by_contra hle
            have hne : a ≠ w := (hab.trans hnd' (hbc.trans hnd' hcw)).ne hnd'
            have hwa_lt : w < a := by omega
            have hab_d := (d.before_withAs_of_ge hv hnd hperm (by omega) (by omega)).mp hab
            have hbw_d := (d.before_withAs_of_ge hv hnd hperm (by omega) (by omega)).mp (hbc.trans hnd' hcw)
            -- Pick y0 ∈ (d.pairs[t2]).1!
            have ht2_d : t2 < d.pairs.length := by omega
            obtain ⟨y0, ys0, hAt2⟩ := List.exists_cons_of_ne_nil (hv.hpairs_A_ne d.pairs[t2] (List.getElem_mem ht2_d))
            have hy0A : y0 ∈ (d.pairs[t2]).1 := by simp [hAt2]
            have hy0i : y0 < i := hv.hpairs_A_lt d.pairs[t2] (List.getElem_mem ht2_d) y0 hy0A
            have hy0T : y0 ∈ d.tailList := mem_tailList_slots.mpr ⟨t2, ht2_d, Or.inl hy0A⟩
            have hwB_d : w ∈ (d.pairs[t1]'(by omega)).2 := (hB'_get t1 ht1) ▸ hwB
            have hwT_d : w ∈ d.tailList := mem_tailList_slots.mpr ⟨t1, by omega, Or.inr hwB_d⟩
            have hwy0_d : Before d.toList w y0 :=
              (d.before_toList_tail_iff hnd hwT_d hy0T).mpr
                (before_tailList_of_slot_lt (by omega) ht2_d hlt12 (Or.inr hwB_d) (Or.inl hy0A))
            exact hno_drop a b w y0 hia hlt_ab (by omega) hwa_lt hy0i hab_d hbw_d hwy0_d
          · omega
        have hsep : Separated d'.toList a c y := ⟨w, hcw, hwy, hwa⟩
        simp only [hsep, true_and]
        have hord12 := hord t1 t2 (by omega) (by omega) hlt12
        rw [hA'_get t1 ht1] at hcA
        rw [hA'_get t2 ht2] at hyA
        rcases hk_new with hkn | hkn
        · subst k_new
          have hasc : HasBigAscBefore i d'.toList c :=
            d'.hasBigAscBefore_i_of_slot hv' ht1 (by rw [hA'_get t1 ht1]; exact hcA)
          exact iff_of_true (hord12.1 (Or.inl rfl) c hcA y hyA) hasc
        · subst k_new
          have hasc_iff : HasBigAscBefore (i + 1) d'.toList c ↔ d.cutoff ≤ t1 := by
            rw [d'.hasBigAscBefore_slot_iff hv' hnd' ht1 (by rw [hA'_get t1 ht1]; exact hcA),
                d'.hasAscBeforeSlot_iff_cutoff_le ht1, d.cutoff_withAs hlen]
          rw [hasc_iff]
          by_cases hcut : d.cutoff ≤ t1
          · exact iff_of_true (hord12.1 (Or.inr hcut) c hcA y hyA) hcut
          · have hlt_cut : t1 < d.cutoff := by omega
            have hyc : y < c := hord12.2 ⟨rfl, hlt_cut⟩ y hyA c hcA
            exact iff_of_false (by omega) hcut

lemma Decomp.invGen_applyS {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hinv : InvGen i (i + 1) d.toList) :
    InvGen i i d.applyS.toList := by
  obtain ⟨hperm, hpw, hms⟩ := d.sorted_of_invGen_hi hv hnd hinv
  unfold Decomp.applyS
  rw [hms]
  refine d.invGen_withAs hv hnd hinv (Or.inr rfl) (Or.inl rfl) hperm ?_
  intro t1 t2 h1 h2 hlt
  refine ⟨fun _ => List.pairwise_iff_getElem.mp hpw t1 t2 h1 h2 hlt, fun h => ?_⟩
  omega

lemma Decomp.invGen_applyV {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hinv : InvGen i i d.toList) :
    InvGen i (i + 1) d.applyV.toList := by
  have hpw : d.As.Pairwise BlockLt := by
    rw [List.pairwise_iff_getElem]
    intro s t hs ht hst
    simp only [Decomp.As, List.length_map] at hs ht
    simp only [Decomp.As, List.getElem_map]
    exact d.blocks_order_of_invGen_lo hv hnd hinv hs ht hst
  have hne : ∀ A ∈ d.As, A ≠ [] := fun A hA => by
    rw [Decomp.As, List.mem_map] at hA
    rcases hA with ⟨p, hp, rfl⟩; exact hv.hpairs_A_ne p hp
  have hms : d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B)) = d.As :=
    mergeSort_eq_of_perm_pairwise_blockLt (List.Perm.refl _) hne hpw
  set c := d.cutoff
  set m := d.As.length - c
  set rearr := (d.As.drop m).reverse ++ d.As.take m
  have hcle : c ≤ d.As.length := by simpa [Decomp.As] using d.cutoff_le
  have hperm_r : rearr.Perm d.As := by
    have h1 : (d.As.drop m).reverse.Perm (d.As.drop m) := List.reverse_perm _
    have h2 : (d.As.drop m ++ d.As.take m).Perm (d.As.take m ++ d.As.drop m) := List.perm_append_comm
    simpa [rearr, List.take_append_drop] using (h1.append (List.Perm.refl _)).trans h2
  have hV_eq : d.applyV = d.withAs rearr := by simp [Decomp.applyV, hms, rearr, c, m]
  rw [hV_eq]
  refine d.invGen_withAs hv hnd hinv (Or.inl rfl) (Or.inr rfl) hperm_r ?_
  have hlen_left : (d.As.drop m).reverse.length = c := by simp [m]; omega
  intro t1 t2 h1 h2 hlt
  have hlen_r : rearr.length = d.As.length := hperm_r.length_eq
  constructor
  · rintro (himp | hge)
    · omega
    · have ht1 : (d.As.drop m).reverse.length ≤ t1 := by omega
      have ht2 : (d.As.drop m).reverse.length ≤ t2 := by omega
      simp only [rearr, List.getElem_append_right ht1, List.getElem_append_right ht2,
        List.getElem_take, hlen_left]
      exact List.pairwise_iff_getElem.mp hpw (t1 - c) (t2 - c) (by omega) (by omega) (by omega)
  · rintro ⟨_, hlt_c⟩
    have ht1 : t1 < (d.As.drop m).reverse.length := by omega
    have hget1 : rearr[t1]'h1 = d.As[d.As.length - 1 - t1]'(by omega) := by
      simp only [rearr, List.getElem_append_left ht1, List.getElem_reverse, List.getElem_drop,
        List.length_drop]
      congr 1; omega
    rw [hget1]
    by_cases ht2 : t2 < (d.As.drop m).reverse.length
    · have hget2 : rearr[t2]'h2 = d.As[d.As.length - 1 - t2]'(by omega) := by
        simp only [rearr, List.getElem_append_left ht2, List.getElem_reverse, List.getElem_drop,
          List.length_drop]
        congr 1; omega
      rw [hget2]
      exact List.pairwise_iff_getElem.mp hpw (d.As.length - 1 - t2) (d.As.length - 1 - t1)
        (by omega) (by omega) (by omega)
    · have ht2' : (d.As.drop m).reverse.length ≤ t2 := by omega
      have hget2 : rearr[t2]'h2 = d.As[t2 - c]'(by omega) := by
        simp only [rearr, List.getElem_append_right ht2', List.getElem_take, hlen_left]
      rw [hget2]
      exact List.pairwise_iff_getElem.mp hpw (t2 - c) (d.As.length - 1 - t1)
        (by omega) (by omega) (by omega)

/-! ## Section 5: `Dtop`/`Atop` preservation and lifted step bijections -/

lemma dtop_nil (x : ℕ) : ¬ Dtop [] x := by
  rintro ⟨p, hp, _⟩; simp at hp

lemma atop_nil (x : ℕ) : ¬ Atop [] x := by
  rintro ⟨p, hp, _⟩; simp at hp

lemma dtop_singleton (a x : ℕ) : ¬ Dtop [a] x := by
  rintro ⟨p, hp, _⟩; simp at hp

lemma atop_singleton (a x : ℕ) : ¬ Atop [a] x := by
  rintro ⟨p, hp, _⟩; simp at hp

lemma dtop_mem {l : List ℕ} {x : ℕ} (h : Dtop l x) : x ∈ l := by
  rcases h with ⟨p, hp, rfl, _⟩
  exact List.getElem_mem (by omega)

lemma atop_mem {l : List ℕ} {x : ℕ} (h : Atop l x) : x ∈ l := by
  rcases h with ⟨p, hp, rfl, _⟩
  exact List.getElem_mem hp

lemma mem_of_head?_eq_some {l : List ℕ} {x : ℕ} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a t => simp at h; subst h; simp

lemma mem_of_getLast?_eq_some {l : List ℕ} {x : ℕ} (h : l.getLast? = some x) : x ∈ l := by
  have hne : l ≠ [] := by intro he; simp [he] at h
  rw [List.getLast?_eq_some_getLast hne] at h
  injection h with h'
  rw [← h']
  exact List.getLast_mem hne

lemma dtop_append_iff {l₁ l₂ : List ℕ} {x : ℕ} :
    Dtop (l₁ ++ l₂) x ↔
      Dtop l₁ x ∨ Dtop l₂ x ∨ (l₁.getLast? = some x ∧ ∃ y, l₂.head? = some y ∧ y < x) := by
  constructor
  · rintro ⟨p, hp, hx, hlt⟩
    rw [List.length_append] at hp
    by_cases h1 : p + 1 < l₁.length
    · left
      refine ⟨p, h1, ?_, ?_⟩
      · simpa [List.getElem_append_left (by omega : p < l₁.length)] using hx
      · simpa [List.getElem_append_left (by omega : p < l₁.length),
               List.getElem_append_left h1] using hlt
    · by_cases h2 : p + 1 = l₁.length
      · right; right
        have hne1 : l₁ ≠ [] := by intro he; simp [he] at h2
        have hne2 : l₂ ≠ [] := by intro he; simp [he] at hp; omega
        have hp1 : p < l₁.length := by omega
        have hx' : l₁[p]'hp1 = x := by simpa [List.getElem_append_left hp1] using hx
        have hlt' : l₂[0]'(by omega) < l₁[p]'hp1 := by
          have hsub : p + 1 - l₁.length = 0 := by omega
          simpa [List.getElem_append_left hp1, List.getElem_append_right (by omega : l₁.length ≤ p + 1),
                 hsub] using hlt
        refine ⟨?_, l₂[0]'(by omega), ?_, by omega⟩
        · rw [List.getLast?_eq_some_getLast hne1, List.getLast_eq_getElem]
          congr 1; convert hx' using 2; omega
        · cases l₂ with
          | nil => exact (hne2 rfl).elim
          | cons b bs => simp
      · right; left
        have hge : l₁.length ≤ p := by omega
        have hq : (p - l₁.length) + 1 < l₂.length := by omega
        have hsub : p + 1 - l₁.length = (p - l₁.length) + 1 := by omega
        refine ⟨p - l₁.length, hq, ?_, ?_⟩
        · simpa [List.getElem_append_right hge] using hx
        · simpa [List.getElem_append_right hge,
                 List.getElem_append_right (by omega : l₁.length ≤ p + 1), hsub] using hlt
  · rintro (⟨p, hp, hx, hlt⟩ | ⟨q, hq, hx, hlt⟩ | ⟨hlast, y, hhead, hyx⟩)
    · refine ⟨p, by rw [List.length_append]; omega, ?_, ?_⟩
      · simpa [List.getElem_append_left (by omega : p < l₁.length)] using hx
      · simpa [List.getElem_append_left (by omega : p < l₁.length),
               List.getElem_append_left hp] using hlt
    · refine ⟨l₁.length + q, by rw [List.length_append]; omega, ?_, ?_⟩
      · simpa [List.getElem_append_right (by omega : l₁.length ≤ l₁.length + q)] using hx
      · have hsub1 : l₁.length + q - l₁.length = q := by omega
        have hsub2 : l₁.length + q + 1 - l₁.length = q + 1 := by omega
        simpa [List.getElem_append_right (by omega : l₁.length ≤ l₁.length + q),
               List.getElem_append_right (by omega : l₁.length ≤ l₁.length + q + 1),
               hsub1, hsub2] using hlt
    · have hne1 : l₁ ≠ [] := by intro he; simp [he] at hlast
      cases l₂ with
      | nil => simp at hhead
      | cons b bs =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        have hpos1 : 0 < l₁.length := List.length_pos_of_ne_nil hne1
        have hlast_eq : l₁[l₁.length - 1]'(by omega) = x := by
          rw [List.getLast?_eq_some_getLast hne1, List.getLast_eq_getElem] at hlast
          injection hlast
        have hidx : l₁.length - 1 + 1 = l₁.length := by omega
        refine ⟨l₁.length - 1, by simp; omega, ?_, ?_⟩
        · simpa [List.getElem_append_left (by omega : l₁.length - 1 < l₁.length)] using hlast_eq
        · rw [List.getElem_append_left (by omega : l₁.length - 1 < l₁.length),
              List.getElem_append_right (by omega : l₁.length ≤ l₁.length - 1 + 1)]
          simp [hidx, hlast_eq, hyx]

lemma atop_append_iff {l₁ l₂ : List ℕ} {x : ℕ} :
    Atop (l₁ ++ l₂) x ↔
      Atop l₁ x ∨ Atop l₂ x ∨ (l₂.head? = some x ∧ ∃ y, l₁.getLast? = some y ∧ y < x) := by
  rw [← dtop_reverse_iff, List.reverse_append, dtop_append_iff,
      dtop_reverse_iff, dtop_reverse_iff, List.getLast?_reverse, List.head?_reverse]
  tauto

lemma Decomp.Valid.Q_head_gt {i : ℕ} {d : Decomp i} (hv : d.Valid) :
    (d.B0 ++ d.tailList) = [] ∨ ∃ q, (d.B0 ++ d.tailList).head? = some q ∧ i < q := by
  cases hB0 : d.B0 with
  | nil =>
    left
    have hp := hv.hB0_empty hB0
    simp [Decomp.tailList, hp]
  | cons b bs =>
    right
    refine ⟨b, by simp, hv.hB0_gt b (by simp [hB0])⟩

lemma Decomp.Valid.Q_head_eq_B0 {i : ℕ} {d : Decomp i} (hv : d.Valid) :
    (d.B0 ++ d.tailList).head? = d.B0.head? := by
  cases hB0 : d.B0 with
  | nil =>
    have hp := hv.hB0_empty hB0
    simp [Decomp.tailList, hp]
  | cons b bs => simp

lemma Decomp.A0_ne_nil {i : ℕ} (d : Decomp i) : d.A0 ≠ [] := by
  simp [Decomp.A0]

lemma Decomp.Valid.A0_le {i : ℕ} {d : Decomp i} (hv : d.Valid) {a : ℕ} (ha : a ∈ d.A0) : a ≤ i := by
  simp only [Decomp.A0, List.mem_append, List.mem_singleton] at ha
  rcases ha with (h | rfl) | h
  · exact Nat.le_of_lt (hv.hL a h)
  · exact le_rfl
  · exact Nat.le_of_lt (hv.hR a h)

lemma Decomp.dtop_A0_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Dtop d.A0 x ↔ Dtop d.L x ∨ Dtop d.R x ∨ (x = i ∧ d.R ≠ []) := by
  unfold Decomp.A0
  rw [dtop_append_iff, dtop_append_iff]
  have hLi : ¬ ((d.L.getLast? = some x) ∧ ∃ y, [i].head? = some y ∧ y < x) := by
    rintro ⟨hl, y, hh, hyx⟩
    simp at hh; subst hh
    have := hv.hL x (mem_of_getLast?_eq_some hl); omega
  have hlast : (d.L ++ [i]).getLast? = some i := by simp
  have hR_iff : (∃ y, d.R.head? = some y ∧ y < i) ↔ d.R ≠ [] := by
    cases hR : d.R with
    | nil => simp
    | cons r rs =>
      simp only [List.head?_cons, Option.some.injEq, ne_eq, reduceCtorEq,
        not_false_eq_true, iff_true]
      exact ⟨r, rfl, hv.hR r (by simp [hR])⟩
  simp only [dtop_singleton, hLi, hlast, Option.some.injEq, or_false]
  constructor
  · rintro (hL | hR | ⟨hix, hy⟩)
    · exact Or.inl hL
    · exact Or.inr (Or.inl hR)
    · subst hix; exact Or.inr (Or.inr ⟨rfl, hR_iff.mp hy⟩)
  · rintro (hL | hR | ⟨rfl, hne⟩)
    · exact Or.inl hL
    · exact Or.inr (Or.inl hR)
    · exact Or.inr (Or.inr ⟨rfl, hR_iff.mpr hne⟩)

lemma Decomp.atop_A0_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Atop d.A0 x ↔ Atop d.L x ∨ Atop d.R x ∨ (x = i ∧ d.L ≠ []) := by
  unfold Decomp.A0
  rw [atop_append_iff, atop_append_iff]
  have hlast : (d.L ++ [i]).getLast? = some i := by simp
  have hiR : ¬ (d.R.head? = some x ∧ ∃ y, (d.L ++ [i]).getLast? = some y ∧ y < x) := by
    rintro ⟨hh, y, hl, hyx⟩
    rw [hlast] at hl; simp at hl; subst hl
    have := hv.hR x (mem_of_head?_eq_some hh); omega
  have hL_iff : (∃ y, d.L.getLast? = some y ∧ y < i) ↔ d.L ≠ [] := by
    cases hL : d.L with
    | nil => simp
    | cons l ls =>
      have hne : l :: ls ≠ [] := List.cons_ne_nil _ _
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, iff_true]
      refine ⟨(l :: ls).getLast hne, List.getLast?_eq_some_getLast hne,
        hv.hL _ (by rw [hL]; exact List.getLast_mem hne)⟩
  simp only [atop_singleton, hiR, List.head?_cons, Option.some.injEq, false_or, or_false]
  constructor
  · rintro ((hL | ⟨rfl, hy⟩) | hR)
    · exact Or.inl hL
    · exact Or.inr (Or.inr ⟨rfl, hL_iff.mp hy⟩)
    · exact Or.inr (Or.inl hR)
  · rintro (hL | hR | ⟨rfl, hne⟩)
    · exact Or.inl (Or.inl hL)
    · exact Or.inr hR
    · exact Or.inl (Or.inr ⟨rfl, hL_iff.mpr hne⟩)

lemma Decomp.dtop_toList_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Dtop d.toList x ↔
      Dtop d.P x ∨ Dtop d.L x ∨ Dtop d.R x ∨ (x = i ∧ d.R ≠ []) ∨
      Dtop (d.B0 ++ d.tailList) x ∨ d.P.getLast? = some x := by
  have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
    simp [Decomp.toList, List.append_assoc]
  rw [hsplit, dtop_append_iff, dtop_append_iff]
  have hPA_Q : ¬ ((d.P ++ d.A0).getLast? = some x ∧ ∃ y, (d.B0 ++ d.tailList).head? = some y ∧ y < x) := by
    rintro ⟨hl, y, hh, hyx⟩
    rw [List.getLast?_append_of_ne_nil _ d.A0_ne_nil] at hl
    have hxle : x ≤ i := hv.A0_le (mem_of_getLast?_eq_some hl)
    rcases hv.Q_head_gt with hQ | ⟨q, hq, hqi⟩
    · simp [hQ] at hh
    · rw [hq] at hh; simp at hh; subst hh; omega
  have hP_A0 : (d.P.getLast? = some x ∧ ∃ y, d.A0.head? = some y ∧ y < x) ↔ d.P.getLast? = some x := by
    constructor
    · exact And.left
    · intro hlast
      refine ⟨hlast, ?_⟩
      obtain ⟨a, as, hA0⟩ := List.exists_cons_of_ne_nil d.A0_ne_nil
      have hale : a ≤ i := hv.A0_le (by simp [hA0])
      rcases hv.hP with hPn | ⟨p, hp, hpi⟩
      · simp [hPn] at hlast
      · rw [hp] at hlast; simp at hlast; subst hlast
        exact ⟨a, by simp [hA0], by omega⟩
  rw [d.dtop_A0_iff hv]
  simp only [hPA_Q, hP_A0, or_false]
  tauto

lemma Decomp.atop_toList_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Atop d.toList x ↔
      Atop d.P x ∨ Atop d.L x ∨ Atop d.R x ∨ (x = i ∧ d.L ≠ []) ∨
      Atop (d.B0 ++ d.tailList) x ∨ d.B0.head? = some x := by
  have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
    simp [Decomp.toList, List.append_assoc]
  rw [hsplit, atop_append_iff, atop_append_iff]
  have hP_A0 : ¬ (d.A0.head? = some x ∧ ∃ y, d.P.getLast? = some y ∧ y < x) := by
    rintro ⟨hh, y, hl, hyx⟩
    have hxle : x ≤ i := hv.A0_le (mem_of_head?_eq_some hh)
    rcases hv.hP with hPn | ⟨p, hp, hpi⟩
    · simp [hPn] at hl
    · rw [hp] at hl; simp at hl; subst hl; omega
  have hPA_Q : ((d.B0 ++ d.tailList).head? = some x ∧ ∃ y, (d.P ++ d.A0).getLast? = some y ∧ y < x) ↔
      d.B0.head? = some x := by
    rw [hv.Q_head_eq_B0]
    constructor
    · exact And.left
    · intro hhead
      refine ⟨hhead, ?_⟩
      have hne : d.A0 ≠ [] := d.A0_ne_nil
      refine ⟨d.A0.getLast hne, ?_, ?_⟩
      · rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_eq_some_getLast hne]
      · have hle : d.A0.getLast hne ≤ i := hv.A0_le (List.getLast_mem hne)
        have hgt : i < x := hv.hB0_gt x (mem_of_head?_eq_some hhead)
        omega
  rw [d.atop_A0_iff hv]
  simp only [hP_A0, hPA_Q, or_false]
  tauto

lemma Decomp.dtop_applyE_of_ne {i : ℕ} {d : Decomp i} (hv : d.Valid) {x : ℕ} (hne : x ≠ i) :
    Dtop d.applyE.toList x ↔ Dtop d.toList x := by
  rw [d.applyE.dtop_toList_iff (d.applyE_valid hv), d.dtop_toList_iff hv]
  unfold Decomp.applyE
  split_ifs with h1 h2
  · rcases h1 with ⟨_, hR⟩
    simp only [hR, hne, false_and, dtop_nil, false_or]
    tauto
  · rcases h2 with ⟨hL, _⟩
    simp only [hL, hne, false_and, dtop_nil, false_or]
    tauto
  · rfl

lemma Decomp.atop_applyE_of_ne {i : ℕ} {d : Decomp i} (hv : d.Valid) {x : ℕ} (hne : x ≠ i) :
    Atop d.applyE.toList x ↔ Atop d.toList x := by
  rw [d.applyE.atop_toList_iff (d.applyE_valid hv), d.atop_toList_iff hv]
  unfold Decomp.applyE
  split_ifs with h1 h2
  · rcases h1 with ⟨_, hR⟩
    simp only [hR, hne, false_and, atop_nil, false_or]
    tauto
  · rcases h2 with ⟨hL, _⟩
    simp only [hL, hne, false_and, atop_nil, false_or]
    tauto
  · rfl

lemma Decomp.dtop_i_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup) :
    Dtop d.toList i ↔ d.R ≠ [] := by
  rw [d.dtop_toList_iff hv]
  have hi_not_P : i ∉ d.P := by
    intro hi
    have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
      simp [Decomp.toList, List.append_assoc]
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 i hi i (by simp [Decomp.A0]) rfl
  have hi_not_Q : i ∉ d.B0 ++ d.tailList := by
    intro hi
    have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
      simp [Decomp.toList, List.append_assoc]
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 i (by simp [Decomp.A0]) i hi rfl
  have h1 : ¬ Dtop d.P i := fun h => hi_not_P (dtop_mem h)
  have h2 : ¬ Dtop d.L i := fun h => by have := hv.hL i (dtop_mem h); omega
  have h3 : ¬ Dtop d.R i := fun h => by have := hv.hR i (dtop_mem h); omega
  have h4 : ¬ Dtop (d.B0 ++ d.tailList) i := fun h => hi_not_Q (dtop_mem h)
  have h5 : d.P.getLast? ≠ some i := fun h => hi_not_P (mem_of_getLast?_eq_some h)
  simp [h1, h2, h3, h4, h5]

lemma Decomp.atop_i_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup) :
    Atop d.toList i ↔ d.L ≠ [] := by
  rw [d.atop_toList_iff hv]
  have hi_not_P : i ∉ d.P := by
    intro hi
    have hsplit : d.toList = d.P ++ (d.A0 ++ d.B0 ++ d.tailList) := by
      simp [Decomp.toList, List.append_assoc]
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 i hi i (by simp [Decomp.A0]) rfl
  have hi_not_Q : i ∉ d.B0 ++ d.tailList := by
    intro hi
    have hsplit : d.toList = (d.P ++ d.A0) ++ (d.B0 ++ d.tailList) := by
      simp [Decomp.toList, List.append_assoc]
    rw [hsplit] at hnd
    exact (List.nodup_append.mp hnd).2.2 i (by simp [Decomp.A0]) i hi rfl
  have h1 : ¬ Atop d.P i := fun h => hi_not_P (atop_mem h)
  have h2 : ¬ Atop d.L i := fun h => by have := hv.hL i (atop_mem h); omega
  have h3 : ¬ Atop d.R i := fun h => by have := hv.hR i (atop_mem h); omega
  have h4 : ¬ Atop (d.B0 ++ d.tailList) i := fun h => hi_not_Q (atop_mem h)
  have h5 : d.B0.head? ≠ some i := fun h => by have := hv.hB0_gt i (mem_of_head?_eq_some h); omega
  simp [h1, h2, h3, h4, h5]

lemma Decomp.dtop_applyE_i {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup) :
    Dtop d.applyE.toList i ↔ Atop d.toList i := by
  rw [d.applyE.dtop_i_iff (d.applyE_valid hv) (d.applyE_toList_nodup hnd), d.atop_i_iff hv hnd]
  unfold Decomp.applyE
  split_ifs with h1 h2
  · simp [h1.1]
  · simp [h2.1]
  · cases hL : d.L <;> cases hR : d.R <;> simp_all

lemma Decomp.atop_applyE_i {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup) :
    Atop d.applyE.toList i ↔ Dtop d.toList i := by
  rw [d.applyE.atop_i_iff (d.applyE_valid hv) (d.applyE_toList_nodup hnd), d.dtop_i_iff hv hnd]
  unfold Decomp.applyE
  split_ifs with h1 h2
  · simp [h1.2]
  · simp [h2.2]
  · cases hL : d.L <;> cases hR : d.R <;> simp_all

/-! ### `Dtop` and `Atop` preservation under `Decomp.withAs` -/

def DtopBs : List (List ℕ) → ℕ → Prop
  | [], _ => False
  | [B], x => Dtop B x
  | B :: B' :: rest, x => Dtop B x ∨ B.getLast? = some x ∨ DtopBs (B' :: rest) x

def AtopBs : List (List ℕ) → ℕ → Prop
  | [], _ => False
  | B :: rest, x => Atop B x ∨ B.head? = some x ∨ AtopBs rest x

lemma dtop_flatMap_pairs {i : ℕ} :
    ∀ (ps : List (List ℕ × List ℕ)) (x : ℕ),
      (∀ ab ∈ ps, ab.1 ≠ []) →
      (∀ ab ∈ ps, ∀ u ∈ ab.1, u < i) →
      (∀ ab ∈ ps, ∀ v ∈ ab.2, i < v) →
      (∀ (t : ℕ) (ht : t + 1 < ps.length), (ps[t]).2 ≠ []) →
      (Dtop (ps.flatMap fun ab => ab.1 ++ ab.2) x ↔
        (∃ A ∈ ps.map Prod.fst, Dtop A x) ∨ DtopBs (ps.map Prod.snd) x)
  | [], x, _, _, _, _ => by simp [DtopBs, dtop_nil]
  | (A, B) :: rest, x, hAne, hAlt, hBgt, hBne => by
    have hA_ne : A ≠ [] := hAne (A, B) (by simp)
    have hA_lt : ∀ u ∈ A, u < i := hAlt (A, B) (by simp)
    have hB_gt : ∀ v ∈ B, i < v := hBgt (A, B) (by simp)
    have hAB_dtop : Dtop (A ++ B) x ↔ Dtop A x ∨ Dtop B x := by
      rw [dtop_append_iff]
      have hno : ¬ (A.getLast? = some x ∧ ∃ y, B.head? = some y ∧ y < x) := by
        rintro ⟨hl, y, hh, hyx⟩
        have hx := hA_lt x (mem_of_getLast?_eq_some hl)
        have hy := hB_gt y (mem_of_head?_eq_some hh)
        omega
      simp [hno]
    cases rest with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil, List.mem_singleton, exists_eq_left, DtopBs]
      exact hAB_dtop
    | cons p2 rest' =>
      have hB_ne : B ≠ [] := hBne 0 (by simp)
      have hih := dtop_flatMap_pairs (p2 :: rest') x
        (fun ab hab => hAne ab (List.mem_cons_of_mem _ hab))
        (fun ab hab => hAlt ab (List.mem_cons_of_mem _ hab))
        (fun ab hab => hBgt ab (List.mem_cons_of_mem _ hab))
        (fun t ht => hBne (t + 1) (by simp at ht ⊢; omega))
      have hp2_ne : p2.1 ≠ [] := hAne p2 (by simp)
      have hp2_lt : ∀ u ∈ p2.1, u < i := hAlt p2 (by simp)
      have hrest_head : ∃ a, ((p2 :: rest').flatMap fun ab => ab.1 ++ ab.2).head? = some a ∧ a < i := by
        obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hp2_ne
        refine ⟨a, ?_, hp2_lt a (by simp [ha])⟩
        simp [List.flatMap_cons, ha]
      have hlast_AB : (A ++ B).getLast? = B.getLast? := List.getLast?_append_of_ne_nil _ hB_ne
      have hcross : ((A ++ B).getLast? = some x ∧
          ∃ y, ((p2 :: rest').flatMap fun ab => ab.1 ++ ab.2).head? = some y ∧ y < x) ↔
          B.getLast? = some x := by
        rw [hlast_AB]
        constructor
        · exact And.left
        · intro hl
          obtain ⟨a, ha, hai⟩ := hrest_head
          have hxgt : i < x := hB_gt x (mem_of_getLast?_eq_some hl)
          exact ⟨hl, a, ha, by omega⟩
      rw [List.flatMap_cons, dtop_append_iff, hAB_dtop, hih, hcross]
      have hfst : (∃ A' ∈ ((A, B) :: p2 :: rest').map Prod.fst, Dtop A' x) ↔
          Dtop A x ∨ (∃ A' ∈ (p2 :: rest').map Prod.fst, Dtop A' x) := by
        constructor
        · rintro ⟨A', hA', hd⟩
          rw [List.map_cons, List.mem_cons] at hA'
          rcases hA' with rfl | hmem
          · exact Or.inl hd
          · exact Or.inr ⟨A', hmem, hd⟩
        · rintro (hd | ⟨A', hmem, hd⟩)
          · exact ⟨A, by simp, hd⟩
          · exact ⟨A', List.mem_cons_of_mem _ hmem, hd⟩
      have hsnd : DtopBs (((A, B) :: p2 :: rest').map Prod.snd) x ↔
          Dtop B x ∨ B.getLast? = some x ∨ DtopBs ((p2 :: rest').map Prod.snd) x := Iff.rfl
      rw [hfst, hsnd]
      constructor
      · rintro ((h1 | h2) | (h3 | h4) | h5)
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl (Or.inr h3)
        · exact Or.inr (Or.inr (Or.inr h4))
        · exact Or.inr (Or.inr (Or.inl h5))
      · rintro ((h1 | h3) | (h2 | h5 | h4))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl (Or.inl h3))
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inr h5)
        · exact Or.inr (Or.inl (Or.inr h4))

lemma atop_flatMap_pairs {i : ℕ} :
    ∀ (ps : List (List ℕ × List ℕ)) (x : ℕ),
      (∀ ab ∈ ps, ab.1 ≠ []) →
      (∀ ab ∈ ps, ∀ u ∈ ab.1, u < i) →
      (∀ ab ∈ ps, ∀ v ∈ ab.2, i < v) →
      (∀ (t : ℕ) (ht : t + 1 < ps.length), (ps[t]).2 ≠ []) →
      (Atop (ps.flatMap fun ab => ab.1 ++ ab.2) x ↔
        (∃ A ∈ ps.map Prod.fst, Atop A x) ∨ AtopBs (ps.map Prod.snd) x)
  | [], x, _, _, _, _ => by simp [AtopBs, atop_nil]
  | (A, B) :: rest, x, hAne, hAlt, hBgt, hBne => by
    have hA_ne : A ≠ [] := hAne (A, B) (by simp)
    have hA_lt : ∀ u ∈ A, u < i := hAlt (A, B) (by simp)
    have hB_gt : ∀ v ∈ B, i < v := hBgt (A, B) (by simp)
    have hAB_atop : Atop (A ++ B) x ↔ Atop A x ∨ Atop B x ∨ B.head? = some x := by
      rw [atop_append_iff]
      have hcross : (B.head? = some x ∧ ∃ y, A.getLast? = some y ∧ y < x) ↔ B.head? = some x := by
        constructor
        · exact And.left
        · intro hh
          refine ⟨hh, A.getLast hA_ne, List.getLast?_eq_some_getLast hA_ne, ?_⟩
          have ha := hA_lt _ (List.getLast_mem hA_ne)
          have hx := hB_gt x (mem_of_head?_eq_some hh)
          omega
      rw [hcross]
    cases rest with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
        List.map_nil, List.mem_singleton, exists_eq_left, AtopBs, or_false]
      exact hAB_atop
    | cons p2 rest' =>
      have hB_ne : B ≠ [] := hBne 0 (by simp)
      have hih := atop_flatMap_pairs (p2 :: rest') x
        (fun ab hab => hAne ab (List.mem_cons_of_mem _ hab))
        (fun ab hab => hAlt ab (List.mem_cons_of_mem _ hab))
        (fun ab hab => hBgt ab (List.mem_cons_of_mem _ hab))
        (fun t ht => hBne (t + 1) (by simp at ht ⊢; omega))
      have hp2_ne : p2.1 ≠ [] := hAne p2 (by simp)
      have hp2_lt : ∀ u ∈ p2.1, u < i := hAlt p2 (by simp)
      have hno : ¬ (((p2 :: rest').flatMap fun ab => ab.1 ++ ab.2).head? = some x ∧
          ∃ y, (A ++ B).getLast? = some y ∧ y < x) := by
        rintro ⟨hh, y, hl, hyx⟩
        obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hp2_ne
        simp [List.flatMap_cons, ha] at hh
        subst hh
        rw [List.getLast?_append_of_ne_nil _ hB_ne] at hl
        have ha_lt := hp2_lt a (by simp [ha])
        have hy_gt := hB_gt y (mem_of_getLast?_eq_some hl)
        omega
      rw [List.flatMap_cons, atop_append_iff, hAB_atop, hih]
      simp only [hno, or_false]
      have hfst : (∃ A' ∈ ((A, B) :: p2 :: rest').map Prod.fst, Atop A' x) ↔
          Atop A x ∨ (∃ A' ∈ (p2 :: rest').map Prod.fst, Atop A' x) := by
        constructor
        · rintro ⟨A', hA', hd⟩
          rw [List.map_cons, List.mem_cons] at hA'
          rcases hA' with rfl | hmem
          · exact Or.inl hd
          · exact Or.inr ⟨A', hmem, hd⟩
        · rintro (hd | ⟨A', hmem, hd⟩)
          · exact ⟨A, by simp, hd⟩
          · exact ⟨A', List.mem_cons_of_mem _ hmem, hd⟩
      have hsnd : AtopBs (((A, B) :: p2 :: rest').map Prod.snd) x ↔
          Atop B x ∨ B.head? = some x ∨ AtopBs ((p2 :: rest').map Prod.snd) x := Iff.rfl
      rw [hfst, hsnd]
      constructor
      · rintro ((h1 | h2 | h3) | (h4 | h5))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inl (Or.inr h4)
        · exact Or.inr (Or.inr (Or.inr h5))
      · rintro ((h1 | h4) | (h2 | h3 | h5))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h4)
        · exact Or.inl (Or.inr (Or.inl h2))
        · exact Or.inl (Or.inr (Or.inr h3))
        · exact Or.inr (Or.inr h5)

lemma Decomp.dtop_B0_tail_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Dtop (d.B0 ++ d.tailList) x ↔
      Dtop d.B0 x ∨ (∃ A ∈ d.As, Dtop A x) ∨ DtopBs d.Bs x ∨
      (d.pairs ≠ [] ∧ d.B0.getLast? = some x) := by
  rw [dtop_append_iff]
  unfold Decomp.tailList
  rw [dtop_flatMap_pairs d.pairs x hv.hpairs_A_ne hv.hpairs_A_lt hv.hpairs_B_gt hv.hpairs_B_ne]
  have hcross : (d.B0.getLast? = some x ∧
      ∃ y, (d.pairs.flatMap fun ab => ab.1 ++ ab.2).head? = some y ∧ y < x) ↔
      (d.pairs ≠ [] ∧ d.B0.getLast? = some x) := by
    cases hps : d.pairs with
    | nil => simp
    | cons p rest =>
      have hpne : p.1 ≠ [] := hv.hpairs_A_ne p (by simp [hps])
      obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hpne
      have halt : a < i := hv.hpairs_A_lt p (by simp [hps]) a (by simp [ha])
      simp only [List.flatMap_cons, ha, List.cons_append, List.head?_cons, Option.some.injEq,
        ne_eq, reduceCtorEq, not_false_eq_true, true_and]
      constructor
      · exact And.left
      · intro hl
        have hxgt : i < x := hv.hB0_gt x (mem_of_getLast?_eq_some hl)
        exact ⟨hl, a, rfl, by omega⟩
  rw [hcross]
  simp only [Decomp.As, Decomp.Bs, or_assoc]

lemma Decomp.atop_B0_tail_iff {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Atop (d.B0 ++ d.tailList) x ↔
      Atop d.B0 x ∨ (∃ A ∈ d.As, Atop A x) ∨ AtopBs d.Bs x := by
  rw [atop_append_iff]
  unfold Decomp.tailList
  rw [atop_flatMap_pairs d.pairs x hv.hpairs_A_ne hv.hpairs_A_lt hv.hpairs_B_gt hv.hpairs_B_ne]
  have hno : ¬ ((d.pairs.flatMap fun ab => ab.1 ++ ab.2).head? = some x ∧
      ∃ y, d.B0.getLast? = some y ∧ y < x) := by
    rintro ⟨hh, y, hl, hyx⟩
    cases hps : d.pairs with
    | nil => simp [hps] at hh
    | cons p rest =>
      have hpne : p.1 ≠ [] := hv.hpairs_A_ne p (by simp [hps])
      obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hpne
      simp [hps, List.flatMap_cons, ha] at hh
      subst hh
      have halt : a < i := hv.hpairs_A_lt p (by simp [hps]) a (by simp [ha])
      have hygt : i < y := hv.hB0_gt y (mem_of_getLast?_eq_some hl)
      omega
  simp only [hno, or_false, Decomp.As, Decomp.Bs]

lemma Decomp.dtop_withAs {i : ℕ} {d : Decomp i} (hv : d.Valid)
    {As' : List (List ℕ)} (hperm : As'.Perm d.As) (x : ℕ) :
    Dtop (d.withAs As').toList x ↔ Dtop d.toList x := by
  have hv' := d.withAs_valid hv hperm
  have hlen : As'.length = d.pairs.length := by rw [hperm.length_eq]; simp [Decomp.As]
  rw [(d.withAs As').dtop_toList_iff hv', d.dtop_toList_iff hv,
      (d.withAs As').dtop_B0_tail_iff hv', d.dtop_B0_tail_iff hv,
      d.withAs_As hlen, d.withAs_Bs hlen]
  have hEx : (∃ A ∈ As', Dtop A x) ↔ (∃ A ∈ d.As, Dtop A x) :=
    exists_congr fun A => and_congr_left' hperm.mem_iff
  have hne_iff : (d.withAs As').pairs ≠ [] ↔ d.pairs ≠ [] := by
    simp [Decomp.withAs, Decomp.Bs, List.ne_nil_iff_length_pos, hlen]
  rw [hne_iff]
  simp only [Decomp.withAs, hEx]

lemma Decomp.atop_withAs {i : ℕ} {d : Decomp i} (hv : d.Valid)
    {As' : List (List ℕ)} (hperm : As'.Perm d.As) (x : ℕ) :
    Atop (d.withAs As').toList x ↔ Atop d.toList x := by
  have hv' := d.withAs_valid hv hperm
  have hlen : As'.length = d.pairs.length := by rw [hperm.length_eq]; simp [Decomp.As]
  rw [(d.withAs As').atop_toList_iff hv', d.atop_toList_iff hv,
      (d.withAs As').atop_B0_tail_iff hv', d.atop_B0_tail_iff hv,
      d.withAs_As hlen, d.withAs_Bs hlen]
  have hEx : (∃ A ∈ As', Atop A x) ↔ (∃ A ∈ d.As, Atop A x) :=
    exists_congr fun A => and_congr_left' hperm.mem_iff
  simp only [Decomp.withAs, hEx]

lemma Decomp.applyS_perm_As {i : ℕ} (d : Decomp i) :
    (d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B))).Perm d.As :=
  List.mergeSort_perm d.As _

lemma Decomp.applyV_perm_As {i : ℕ} (d : Decomp i) :
    let As' := d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B))
    let c := d.cutoff
    ((As'.drop (As'.length - c)).reverse ++ As'.take (As'.length - c)).Perm d.As := by
  set As' := d.As.mergeSort (fun A B => decide (blockKey A ≤ blockKey B))
  set c := d.cutoff
  have h1 : (As'.drop (As'.length - c)).reverse.Perm (As'.drop (As'.length - c)) :=
    List.reverse_perm _
  have h2 : (As'.drop (As'.length - c) ++ As'.take (As'.length - c)).Perm
      (As'.take (As'.length - c) ++ As'.drop (As'.length - c)) := List.perm_append_comm
  have h3 : ((As'.drop (As'.length - c)).reverse ++ As'.take (As'.length - c)).Perm As' := by
    simpa [List.take_append_drop] using (h1.append (List.Perm.refl _)).trans h2
  exact h3.trans (List.mergeSort_perm d.As _)

lemma Decomp.applyS_valid {i : ℕ} {d : Decomp i} (hv : d.Valid) : d.applyS.Valid :=
  d.withAs_valid hv d.applyS_perm_As

lemma Decomp.applyV_valid {i : ℕ} {d : Decomp i} (hv : d.Valid) : d.applyV.Valid :=
  d.withAs_valid hv d.applyV_perm_As

lemma Decomp.applyS_toList_perm {i : ℕ} (d : Decomp i) : d.applyS.toList.Perm d.toList :=
  d.withAs_toList_perm d.applyS_perm_As

lemma Decomp.applyV_toList_perm {i : ℕ} (d : Decomp i) : d.applyV.toList.Perm d.toList :=
  d.withAs_toList_perm d.applyV_perm_As

lemma Decomp.dtop_applyS {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Dtop d.applyS.toList x ↔ Dtop d.toList x :=
  d.dtop_withAs hv d.applyS_perm_As x

lemma Decomp.atop_applyS {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Atop d.applyS.toList x ↔ Atop d.toList x :=
  d.atop_withAs hv d.applyS_perm_As x

lemma Decomp.dtop_applyV {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Dtop d.applyV.toList x ↔ Dtop d.toList x :=
  d.dtop_withAs hv d.applyV_perm_As x

lemma Decomp.atop_applyV {i : ℕ} {d : Decomp i} (hv : d.Valid) (x : ℕ) :
    Atop d.applyV.toList x ↔ Atop d.toList x :=
  d.atop_withAs hv d.applyV_perm_As x

/-! ### Lifting `applyE`, `applyS`, `applyV` to canonical functions on `List ℕ` -/

noncomputable def decompOf (i : ℕ) (l : List ℕ) (hnd : l.Nodup) (hi : i ∈ l) : Decomp i :=
  Classical.choose (decomp_exists hnd hi)

lemma decompOf_valid {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    (decompOf i l hnd hi).Valid :=
  (Classical.choose_spec (decomp_exists hnd hi)).1

lemma decompOf_toList {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    (decompOf i l hnd hi).toList = l :=
  (Classical.choose_spec (decomp_exists hnd hi)).2

lemma decompOf_eq_of_valid {i : ℕ} {d : Decomp i} (hv : d.Valid) (hnd : d.toList.Nodup)
    (hi : i ∈ d.toList) :
    decompOf i d.toList hnd hi = d :=
  decomp_unique (decompOf_valid hnd hi) hv (decompOf_toList hnd hi)
    (by rw [decompOf_toList]; exact hnd)

noncomputable def stepE (i : ℕ) (l : List ℕ) : List ℕ :=
  if h : l.Nodup ∧ i ∈ l then (decompOf i l h.1 h.2).applyE.toList else l

noncomputable def stepS (i : ℕ) (l : List ℕ) : List ℕ :=
  if h : l.Nodup ∧ i ∈ l then (decompOf i l h.1 h.2).applyS.toList else l

noncomputable def stepV (i : ℕ) (l : List ℕ) : List ℕ :=
  if h : l.Nodup ∧ i ∈ l then (decompOf i l h.1 h.2).applyV.toList else l

noncomputable def stepT (i : ℕ) (l : List ℕ) : List ℕ := stepS i (stepE i l)

noncomputable def stepU (i : ℕ) (l : List ℕ) : List ℕ := stepE i (stepV i l)

lemma stepE_eq {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    stepE i l = (decompOf i l hnd hi).applyE.toList := by
  simp [stepE, hnd, hi]

lemma stepS_eq {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    stepS i l = (decompOf i l hnd hi).applyS.toList := by
  simp [stepS, hnd, hi]

lemma stepV_eq {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    stepV i l = (decompOf i l hnd hi).applyV.toList := by
  simp [stepV, hnd, hi]

lemma stepE_perm (i : ℕ) (l : List ℕ) : (stepE i l).Perm l := by
  unfold stepE
  split_ifs with h
  · simpa [decompOf_toList h.1 h.2] using (decompOf i l h.1 h.2).applyE_toList_perm
  · exact List.Perm.refl _

lemma stepS_perm (i : ℕ) (l : List ℕ) : (stepS i l).Perm l := by
  unfold stepS
  split_ifs with h
  · simpa [decompOf_toList h.1 h.2] using (decompOf i l h.1 h.2).applyS_toList_perm
  · exact List.Perm.refl _

lemma stepV_perm (i : ℕ) (l : List ℕ) : (stepV i l).Perm l := by
  unfold stepV
  split_ifs with h
  · simpa [decompOf_toList h.1 h.2] using (decompOf i l h.1 h.2).applyV_toList_perm
  · exact List.Perm.refl _

lemma stepT_perm (i : ℕ) (l : List ℕ) : (stepT i l).Perm l :=
  (stepS_perm i _).trans (stepE_perm i l)

lemma stepU_perm (i : ℕ) (l : List ℕ) : (stepU i l).Perm l :=
  (stepE_perm i _).trans (stepV_perm i l)

lemma stepE_involutive (i : ℕ) (l : List ℕ) : stepE i (stepE i l) = l := by
  by_cases h : l.Nodup ∧ i ∈ l
  · rcases h with ⟨hnd, hi⟩
    set d := decompOf i l hnd hi
    have hv : d.Valid := decompOf_valid hnd hi
    have hto : d.toList = l := decompOf_toList hnd hi
    have h1 : stepE i l = d.applyE.toList := stepE_eq hnd hi
    have hnd' : d.applyE.toList.Nodup := d.applyE_toList_nodup (hto ▸ hnd)
    have hi' : i ∈ d.applyE.toList := (d.applyE_toList_perm.mem_iff).mpr (hto ▸ hi)
    rw [h1, stepE_eq hnd' hi', decompOf_eq_of_valid (d.applyE_valid hv) hnd' hi',
        d.applyE_involutive, hto]
  · simp [stepE, h]

lemma stepE_invGen_fwd {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen (i + 1) (i + 1) l) : InvGen i (i + 1) (stepE i l) := by
  rw [stepE_eq hnd hi]
  set d := decompOf i l hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  exact d.invGen_applyE_fwd (decompOf_valid hnd hi) (hto ▸ hnd) (hto ▸ hinv)

lemma stepE_invGen_bwd {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen i (i + 1) l) : InvGen (i + 1) (i + 1) (stepE i l) := by
  rw [stepE_eq hnd hi]
  set d := decompOf i l hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  exact d.invGen_applyE_bwd (decompOf_valid hnd hi) (hto ▸ hnd) (hto ▸ hinv)

lemma stepS_invGen {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen i (i + 1) l) : InvGen i i (stepS i l) := by
  rw [stepS_eq hnd hi]
  set d := decompOf i l hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  exact d.invGen_applyS (decompOf_valid hnd hi) (hto ▸ hnd) (hto ▸ hinv)

lemma stepV_invGen {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen i i l) : InvGen i (i + 1) (stepV i l) := by
  rw [stepV_eq hnd hi]
  set d := decompOf i l hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  exact d.invGen_applyV (decompOf_valid hnd hi) (hto ▸ hnd) (hto ▸ hinv)

lemma stepV_stepS {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen i (i + 1) l) : stepV i (stepS i l) = l := by
  set d := decompOf i l hnd hi
  have hv : d.Valid := decompOf_valid hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  have h1 : stepS i l = d.applyS.toList := stepS_eq hnd hi
  have hnd' : d.applyS.toList.Nodup := (d.applyS_toList_perm.nodup_iff).mpr (hto ▸ hnd)
  have hi' : i ∈ d.applyS.toList := (d.applyS_toList_perm.mem_iff).mpr (hto ▸ hi)
  rw [h1, stepV_eq hnd' hi', decompOf_eq_of_valid (d.applyS_valid hv) hnd' hi',
      d.applyV_applyS hv (hto ▸ hnd) (hto ▸ hinv), hto]

lemma stepS_stepV {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen i i l) : stepS i (stepV i l) = l := by
  set d := decompOf i l hnd hi
  have hv : d.Valid := decompOf_valid hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  have h1 : stepV i l = d.applyV.toList := stepV_eq hnd hi
  have hnd' : d.applyV.toList.Nodup := (d.applyV_toList_perm.nodup_iff).mpr (hto ▸ hnd)
  have hi' : i ∈ d.applyV.toList := (d.applyV_toList_perm.mem_iff).mpr (hto ▸ hi)
  rw [h1, stepS_eq hnd' hi', decompOf_eq_of_valid (d.applyV_valid hv) hnd' hi',
      d.applyS_applyV hv (hto ▸ hnd) (hto ▸ hinv), hto]

lemma stepT_invGen {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen (i + 1) (i + 1) l) : InvGen i i (stepT i l) := by
  unfold stepT
  have hp := stepE_perm i l
  exact stepS_invGen (hp.nodup_iff.mpr hnd) (hp.mem_iff.mpr hi) (stepE_invGen_fwd hnd hi hinv)

lemma stepU_invGen {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen i i l) : InvGen (i + 1) (i + 1) (stepU i l) := by
  unfold stepU
  have hp := stepV_perm i l
  exact stepE_invGen_bwd (hp.nodup_iff.mpr hnd) (hp.mem_iff.mpr hi) (stepV_invGen hnd hi hinv)

lemma stepU_stepT {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen (i + 1) (i + 1) l) : stepU i (stepT i l) = l := by
  unfold stepU stepT
  have hp := stepE_perm i l
  rw [stepV_stepS (hp.nodup_iff.mpr hnd) (hp.mem_iff.mpr hi) (stepE_invGen_fwd hnd hi hinv),
      stepE_involutive]

lemma stepT_stepU {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l)
    (hinv : InvGen i i l) : stepT i (stepU i l) = l := by
  unfold stepT stepU
  rw [stepE_involutive, stepS_stepV hnd hi hinv]

lemma stepT_dtop_of_ne {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) {x : ℕ} (hne : x ≠ i) :
    Dtop (stepT i l) x ↔ Dtop l x := by
  unfold stepT
  have hp := stepE_perm i l
  rw [stepS_eq (hp.nodup_iff.mpr hnd) (hp.mem_iff.mpr hi),
      (decompOf i (stepE i l) _ _).dtop_applyS (decompOf_valid _ _),
      decompOf_toList, stepE_eq hnd hi,
      (decompOf i l hnd hi).dtop_applyE_of_ne (decompOf_valid hnd hi) hne,
      decompOf_toList]

lemma stepT_atop_of_ne {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) {x : ℕ} (hne : x ≠ i) :
    Atop (stepT i l) x ↔ Atop l x := by
  unfold stepT
  have hp := stepE_perm i l
  rw [stepS_eq (hp.nodup_iff.mpr hnd) (hp.mem_iff.mpr hi),
      (decompOf i (stepE i l) _ _).atop_applyS (decompOf_valid _ _),
      decompOf_toList, stepE_eq hnd hi,
      (decompOf i l hnd hi).atop_applyE_of_ne (decompOf_valid hnd hi) hne,
      decompOf_toList]

lemma stepT_dtop_i {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    Dtop (stepT i l) i ↔ Atop l i := by
  unfold stepT
  have hp := stepE_perm i l
  set d := decompOf i l hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  rw [stepS_eq (hp.nodup_iff.mpr hnd) (hp.mem_iff.mpr hi),
      (decompOf i (stepE i l) _ _).dtop_applyS (decompOf_valid _ _),
      decompOf_toList, stepE_eq hnd hi,
      d.dtop_applyE_i (decompOf_valid hnd hi) (hto ▸ hnd), hto]

lemma stepT_atop_i {i : ℕ} {l : List ℕ} (hnd : l.Nodup) (hi : i ∈ l) :
    Atop (stepT i l) i ↔ Dtop l i := by
  unfold stepT
  have hp := stepE_perm i l
  set d := decompOf i l hnd hi
  have hto : d.toList = l := decompOf_toList hnd hi
  rw [stepS_eq (hp.nodup_iff.mpr hnd) (hp.mem_iff.mpr hi),
      (decompOf i (stepE i l) _ _).atop_applyS (decompOf_valid _ _),
      decompOf_toList, stepE_eq hnd hi,
      d.atop_applyE_i (decompOf_valid hnd hi) (hto ▸ hnd), hto]

/-! ## Section 6: Full bijection, `Equiv.Perm` bridge, and `OMA.solution` -/

noncomputable def thetaFwd : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => thetaFwd k (stepT k l)

noncomputable def thetaBwd : ℕ → List ℕ → List ℕ
  | 0, l => l
  | k + 1, l => stepU k (thetaBwd k l)

lemma thetaFwd_perm : ∀ (k : ℕ) (l : List ℕ), (thetaFwd k l).Perm l
  | 0, _ => List.Perm.refl _
  | k + 1, l => (thetaFwd_perm k (stepT k l)).trans (stepT_perm k l)

lemma thetaBwd_perm : ∀ (k : ℕ) (l : List ℕ), (thetaBwd k l).Perm l
  | 0, _ => List.Perm.refl _
  | k + 1, l => (stepU_perm k _).trans (thetaBwd_perm k l)

lemma thetaFwd_invGen : ∀ (k : ℕ) {l : List ℕ},
    l.Nodup → (∀ j < k, j ∈ l) → InvGen k k l → InvGen 0 0 (thetaFwd k l)
  | 0, _, _, _, hinv => hinv
  | k + 1, l, hnd, hmem, hinv => by
    have hk : k ∈ l := hmem k (Nat.lt_succ_self k)
    have hp := stepT_perm k l
    exact thetaFwd_invGen k (hp.nodup_iff.mpr hnd)
      (fun j hj => hp.mem_iff.mpr (hmem j (Nat.lt_succ_of_lt hj)))
      (stepT_invGen hnd hk hinv)

lemma thetaBwd_invGen : ∀ (k : ℕ) {l : List ℕ},
    l.Nodup → (∀ j < k, j ∈ l) → InvGen 0 0 l → InvGen k k (thetaBwd k l)
  | 0, _, _, _, hinv => hinv
  | k + 1, l, hnd, hmem, hinv => by
    have hp := thetaBwd_perm k l
    have hnd' : (thetaBwd k l).Nodup := hp.nodup_iff.mpr hnd
    have hk' : k ∈ thetaBwd k l := hp.mem_iff.mpr (hmem k (Nat.lt_succ_self k))
    have hinv' : InvGen k k (thetaBwd k l) :=
      thetaBwd_invGen k hnd (fun j hj => hmem j (Nat.lt_succ_of_lt hj)) hinv
    exact stepU_invGen hnd' hk' hinv'

lemma thetaBwd_thetaFwd : ∀ (k : ℕ) {l : List ℕ},
    l.Nodup → (∀ j < k, j ∈ l) → InvGen k k l → thetaBwd k (thetaFwd k l) = l
  | 0, _, _, _, _ => rfl
  | k + 1, l, hnd, hmem, hinv => by
    unfold thetaFwd thetaBwd
    have hk : k ∈ l := hmem k (Nat.lt_succ_self k)
    have hp := stepT_perm k l
    have hih := thetaBwd_thetaFwd k (hp.nodup_iff.mpr hnd)
      (fun j hj => hp.mem_iff.mpr (hmem j (Nat.lt_succ_of_lt hj)))
      (stepT_invGen hnd hk hinv)
    rw [hih, stepU_stepT hnd hk hinv]

lemma thetaFwd_thetaBwd : ∀ (k : ℕ) {l : List ℕ},
    l.Nodup → (∀ j < k, j ∈ l) → InvGen 0 0 l → thetaFwd k (thetaBwd k l) = l
  | 0, _, _, _, _ => rfl
  | k + 1, l, hnd, hmem, hinv => by
    unfold thetaFwd thetaBwd
    have hp := thetaBwd_perm k l
    have hnd' : (thetaBwd k l).Nodup := hp.nodup_iff.mpr hnd
    have hk' : k ∈ thetaBwd k l := hp.mem_iff.mpr (hmem k (Nat.lt_succ_self k))
    have hinv' : InvGen k k (thetaBwd k l) :=
      thetaBwd_invGen k hnd (fun j hj => hmem j (Nat.lt_succ_of_lt hj)) hinv
    rw [stepT_stepU hnd' hk' hinv',
        thetaFwd_thetaBwd k hnd (fun j hj => hmem j (Nat.lt_succ_of_lt hj)) hinv]

lemma thetaFwd_dtop_atop : ∀ (k : ℕ) {l : List ℕ},
    l.Nodup → (∀ j < k, j ∈ l) → ∀ x,
      (x < k → (Dtop (thetaFwd k l) x ↔ Atop l x) ∧ (Atop (thetaFwd k l) x ↔ Dtop l x)) ∧
      (k ≤ x → (Dtop (thetaFwd k l) x ↔ Dtop l x) ∧ (Atop (thetaFwd k l) x ↔ Atop l x))
  | 0, _, _, _, x => ⟨fun h => by omega, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  | k + 1, l, hnd, hmem, x => by
    unfold thetaFwd
    have hk : k ∈ l := hmem k (Nat.lt_succ_self k)
    have hp := stepT_perm k l
    have hih := thetaFwd_dtop_atop k (hp.nodup_iff.mpr hnd)
      (fun j hj => hp.mem_iff.mpr (hmem j (Nat.lt_succ_of_lt hj))) x
    constructor
    · intro hlt
      by_cases hx : x < k
      · have hne : x ≠ k := by omega
        exact ⟨(hih.1 hx).1.trans (stepT_atop_of_ne hnd hk hne),
               (hih.1 hx).2.trans (stepT_dtop_of_ne hnd hk hne)⟩
      · have hxeq : x = k := by omega
        subst hxeq
        exact ⟨(hih.2 le_rfl).1.trans (stepT_dtop_i hnd hk),
               (hih.2 le_rfl).2.trans (stepT_atop_i hnd hk)⟩
    · intro hge
      have hne : x ≠ k := by omega
      exact ⟨(hih.2 (by omega)).1.trans (stepT_dtop_of_ne hnd hk hne),
             (hih.2 (by omega)).2.trans (stepT_atop_of_ne hnd hk hne)⟩

/-! ### Pattern predicates on lists and equivalence with `InvGen` -/

def Has3412 (l : List ℕ) : Prop :=
  ∃ a b c d, Before l a b ∧ Before l b c ∧ Before l c d ∧ a < b ∧ c < d ∧ d < a

def Has3421 (l : List ℕ) : Prop :=
  ∃ a b c d, Before l a b ∧ Before l b c ∧ Before l c d ∧ a < b ∧ d < c ∧ c < a

def Has2143 (l : List ℕ) : Prop :=
  ∃ a b c d, Before l a b ∧ Before l b c ∧ Before l c d ∧ b < a ∧ a < d ∧ d < c

lemma has2143_iff_has3412_reverse {l : List ℕ} :
    Has2143 l ↔ Has3412 l.reverse := by
  constructor
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hba, had, hdc⟩
    exact ⟨d, c, b, a, before_reverse_iff.mpr hcd, before_reverse_iff.mpr hbc,
      before_reverse_iff.mpr hab, hdc, hba, had⟩
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hab', hcd', hda⟩
    exact ⟨d, c, b, a, before_reverse_iff.mp hcd, before_reverse_iff.mp hbc,
      before_reverse_iff.mp hab, hcd', hda, hab'⟩

lemma invGen_top_iff_not_has3412 {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) :
    InvGen m m l ↔ ¬ Has3412 l := by
  have hlt_m : ∀ x ∈ l, x < m := fun x hx => List.mem_range.mp (hp.mem_iff.mp hx)
  constructor
  · rintro hinv ⟨a, b, c, d, hab, hbc, hcd, hab', hcd', hda⟩
    have hiff := (hinv a b c d hab hbc hcd hab' (by omega) hda).mp hcd'
    rcases hiff with (hc | hd) | ⟨_, u, v, huv, _, hu, _⟩
    · have := hlt_m c hcd.mem_left; omega
    · have := hlt_m d hcd.mem_right; omega
    · have := hlt_m u huv.mem_left; omega
  · intro hno a b c d hab hbc hcd hab' hca hda
    have hfalse : ¬ ((m ≤ c ∨ m ≤ d) ∨ (Separated l a c d ∧ HasBigAscBefore m l c)) := by
      rintro ((hc | hd) | ⟨_, u, v, huv, _, hu, _⟩)
      · have := hlt_m c hcd.mem_left; omega
      · have := hlt_m d hcd.mem_right; omega
      · have := hlt_m u huv.mem_left; omega
    exact iff_of_false (fun hcd' => hno ⟨a, b, c, d, hab, hbc, hcd, hab', hcd', hda⟩) hfalse

lemma invGen_zero_iff_not_has3421 {l : List ℕ} (hnd : l.Nodup) :
    InvGen 0 0 l ↔ ¬ Has3421 l := by
  constructor
  · rintro hinv ⟨a, b, c, d, hab, hbc, hcd, hab', hdc, hca⟩
    have hlt := (hinv a b c d hab hbc hcd hab' hca (by omega)).mpr (Or.inl (Or.inl (Nat.zero_le c)))
    omega
  · intro hno a b c d hab hbc hcd hab' hca hda
    refine iff_of_true ?_ (Or.inl (Or.inl (Nat.zero_le c)))
    have hne : c ≠ d := hcd.ne hnd
    by_contra hle
    exact hno ⟨a, b, c, d, hab, hbc, hcd, hab', by omega, hca⟩

/-! ### Full `Dtop`-preserving bijection `phiFwd` / `phiBwd` between `2143`- and `3421`-avoiding lists -/

noncomputable def phiFwd (m : ℕ) (l : List ℕ) : List ℕ := thetaFwd m l.reverse

noncomputable def phiBwd (m : ℕ) (l : List ℕ) : List ℕ := (thetaBwd m l).reverse

lemma phiFwd_perm {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) :
    (phiFwd m l).Perm (List.range m) :=
  ((thetaFwd_perm m l.reverse).trans (List.reverse_perm l)).trans hp

lemma phiBwd_perm {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) :
    (phiBwd m l).Perm (List.range m) :=
  ((List.reverse_perm _).trans (thetaBwd_perm m l)).trans hp

lemma phiFwd_avoids {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) (hno : ¬ Has2143 l) :
    ¬ Has3421 (phiFwd m l) := by
  have hp_rev : l.reverse.Perm (List.range m) := (List.reverse_perm l).trans hp
  have hnd_rev : l.reverse.Nodup := hp_rev.nodup_iff.mpr List.nodup_range
  have hmem_rev : ∀ j < m, j ∈ l.reverse := fun j hj => hp_rev.mem_iff.mpr (List.mem_range.mpr hj)
  have hinv_m : InvGen m m l.reverse :=
    (invGen_top_iff_not_has3412 hp_rev).mpr (fun h => hno (has2143_iff_has3412_reverse.mpr h))
  have hinv_0 : InvGen 0 0 (phiFwd m l) := thetaFwd_invGen m hnd_rev hmem_rev hinv_m
  exact (invGen_zero_iff_not_has3421 ((phiFwd_perm hp).nodup_iff.mpr List.nodup_range)).mp hinv_0

lemma phiBwd_avoids {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) (hno : ¬ Has3421 l) :
    ¬ Has2143 (phiBwd m l) := by
  have hnd : l.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hmem : ∀ j < m, j ∈ l := fun j hj => hp.mem_iff.mpr (List.mem_range.mpr hj)
  have hinv_0 : InvGen 0 0 l := (invGen_zero_iff_not_has3421 hnd).mpr hno
  have hinv_m : InvGen m m (thetaBwd m l) := thetaBwd_invGen m hnd hmem hinv_0
  have hp_bwd : (thetaBwd m l).Perm (List.range m) := (thetaBwd_perm m l).trans hp
  have hno3412 : ¬ Has3412 (thetaBwd m l) := (invGen_top_iff_not_has3412 hp_bwd).mp hinv_m
  intro h2143
  have h3412 := has2143_iff_has3412_reverse.mp h2143
  rw [phiBwd, List.reverse_reverse] at h3412
  exact hno3412 h3412

lemma phiBwd_phiFwd {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) (hno : ¬ Has2143 l) :
    phiBwd m (phiFwd m l) = l := by
  have hp_rev : l.reverse.Perm (List.range m) := (List.reverse_perm l).trans hp
  have hnd_rev : l.reverse.Nodup := hp_rev.nodup_iff.mpr List.nodup_range
  have hmem_rev : ∀ j < m, j ∈ l.reverse := fun j hj => hp_rev.mem_iff.mpr (List.mem_range.mpr hj)
  have hinv_m : InvGen m m l.reverse :=
    (invGen_top_iff_not_has3412 hp_rev).mpr (fun h => hno (has2143_iff_has3412_reverse.mpr h))
  unfold phiBwd phiFwd
  rw [thetaBwd_thetaFwd m hnd_rev hmem_rev hinv_m, List.reverse_reverse]

lemma phiFwd_phiBwd {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) (hno : ¬ Has3421 l) :
    phiFwd m (phiBwd m l) = l := by
  have hnd : l.Nodup := hp.nodup_iff.mpr List.nodup_range
  have hmem : ∀ j < m, j ∈ l := fun j hj => hp.mem_iff.mpr (List.mem_range.mpr hj)
  have hinv_0 : InvGen 0 0 l := (invGen_zero_iff_not_has3421 hnd).mpr hno
  unfold phiFwd phiBwd
  rw [List.reverse_reverse, thetaFwd_thetaBwd m hnd hmem hinv_0]

lemma phiFwd_dtop_iff {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) {x : ℕ} (hx : x < m) :
    Dtop (phiFwd m l) x ↔ Dtop l x := by
  have hp_rev : l.reverse.Perm (List.range m) := (List.reverse_perm l).trans hp
  have hnd_rev : l.reverse.Nodup := hp_rev.nodup_iff.mpr List.nodup_range
  have hmem_rev : ∀ j < m, j ∈ l.reverse := fun j hj => hp_rev.mem_iff.mpr (List.mem_range.mpr hj)
  unfold phiFwd
  exact ((thetaFwd_dtop_atop m hnd_rev hmem_rev x).1 hx).1.trans atop_reverse_iff

lemma phiBwd_dtop_iff {m : ℕ} {l : List ℕ} (hp : l.Perm (List.range m)) (hno : ¬ Has3421 l)
    {x : ℕ} (hx : x < m) :
    Dtop (phiBwd m l) x ↔ Dtop l x := by
  have h1 := phiFwd_dtop_iff (phiBwd_perm hp) hx
  rw [phiFwd_phiBwd hp hno] at h1
  exact h1.symm

/-! ### Bridging `Equiv.Perm (Fin m)` and `{l : List ℕ // l.Perm (List.range m)}` -/

def permToList {m : ℕ} (σ : Equiv.Perm (Fin m)) : List ℕ :=
  (List.finRange m).map (fun j => (σ j).val)

lemma permToList_length {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (permToList σ).length = m := by
  simp [permToList]

lemma permToList_getElem {m : ℕ} (σ : Equiv.Perm (Fin m)) (j : ℕ) (hj : j < m) :
    (permToList σ)[j]'(by simp [permToList_length, hj]) = (σ ⟨j, hj⟩).val := by
  simp [permToList]

lemma permToList_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (permToList σ).Perm (List.range m) := by
  have hnd : (permToList σ).Nodup := by
    unfold permToList
    refine (List.nodup_finRange m).map ?_
    intro a b hab
    exact σ.injective (Fin.ext hab)
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range]
  intro x
  simp only [permToList, List.mem_map, List.mem_finRange, true_and, List.mem_range]
  constructor
  · rintro ⟨j, rfl⟩; exact (σ j).isLt
  · intro hx
    refine ⟨σ.symm ⟨x, hx⟩, ?_⟩
    simp

lemma permToList_injective {m : ℕ} : Function.Injective (@permToList m) := by
  intro σ₁ σ₂ h
  ext j
  have h1 := congrArg (fun l => l[j.val]?) h
  rw [List.getElem?_eq_getElem (by rw [permToList_length]; exact j.isLt),
      List.getElem?_eq_getElem (by rw [permToList_length]; exact j.isLt),
      permToList_getElem σ₁ j.val j.isLt, permToList_getElem σ₂ j.val j.isLt] at h1
  exact Option.some.inj h1

noncomputable def listToPerm {m : ℕ} (l : List ℕ) (hl : l.Perm (List.range m)) :
    Equiv.Perm (Fin m) := by
  have hlen : l.length = m := hl.length_eq.trans List.length_range
  have hnd : l.Nodup := hl.nodup_iff.mpr List.nodup_range
  let f : Fin m → Fin m := fun j =>
    ⟨l[j.val]'(by omega), List.mem_range.mp (hl.mem_iff.mp (List.getElem_mem (by omega)))⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : l[a.val]'(by omega) = l[b.val]'(by omega) := congrArg Fin.val hab
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

lemma permToList_listToPerm {m : ℕ} {l : List ℕ} (hl : l.Perm (List.range m)) :
    permToList (listToPerm l hl) = l := by
  have hlen : l.length = m := hl.length_eq.trans List.length_range
  refine List.ext_getElem (by rw [permToList_length, hlen]) ?_
  intro j hj1 hj2
  rw [permToList_length] at hj1
  rw [permToList_getElem _ j hj1]
  rfl

lemma listToPerm_permToList {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    listToPerm (permToList σ) (permToList_perm σ) = σ :=
  permToList_injective (permToList_listToPerm (permToList_perm σ))

lemma before_permToList_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (j₁ j₂ : Fin m) :
    Before (permToList σ) (σ j₁).val (σ j₂).val ↔ j₁ < j₂ := by
  constructor
  · rintro ⟨p, q, hp, hq, hpq, h1, h2⟩
    rw [permToList_length] at hp hq
    rw [permToList_getElem _ p hp] at h1
    rw [permToList_getElem _ q hq] at h2
    have hp_eq : (⟨p, hp⟩ : Fin m) = j₁ := σ.injective (Fin.ext h1)
    have hq_eq : (⟨q, hq⟩ : Fin m) = j₂ := σ.injective (Fin.ext h2)
    have hpv : p = j₁.val := congrArg Fin.val hp_eq
    have hqv : q = j₂.val := congrArg Fin.val hq_eq
    exact Fin.lt_def.mpr (by omega)
  · intro hlt
    refine ⟨j₁.val, j₂.val, by rw [permToList_length]; exact j₁.isLt,
      by rw [permToList_length]; exact j₂.isLt, hlt,
      permToList_getElem σ j₁.val j₁.isLt, permToList_getElem σ j₂.val j₂.isLt⟩

lemma contains_2143_iff_has2143 {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    OMA.S_oeis_a308750.Contains σ ![2, 1, 4, 3] ↔ Has2143 (permToList σ) := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨(σ (f 0)).val, (σ (f 1)).val, (σ (f 2)).val, (σ (f 3)).val, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (before_permToList_iff σ (f 0) (f 1)).mpr (hf (by decide))
    · exact (before_permToList_iff σ (f 1) (f 2)).mpr (hf (by decide))
    · exact (before_permToList_iff σ (f 2) (f 3)).mpr (hf (by decide))
    · exact Fin.lt_def.mp ((hord 1 0).mpr (by decide))
    · exact Fin.lt_def.mp ((hord 0 3).mpr (by decide))
    · exact Fin.lt_def.mp ((hord 3 2).mpr (by decide))
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hba, had, hdc⟩
    have ha : a < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hab.mem_left)
    have hb : b < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hab.mem_right)
    have hc : c < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hcd.mem_left)
    have hd : d < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hcd.mem_right)
    set j0 := σ.symm ⟨a, ha⟩
    set j1 := σ.symm ⟨b, hb⟩
    set j2 := σ.symm ⟨c, hc⟩
    set j3 := σ.symm ⟨d, hd⟩
    have hj01 : j0 < j1 := (before_permToList_iff σ j0 j1).mp (by simpa [j0, j1] using hab)
    have hj12 : j1 < j2 := (before_permToList_iff σ j1 j2).mp (by simpa [j1, j2] using hbc)
    have hj23 : j2 < j3 := (before_permToList_iff σ j2 j3).mp (by simpa [j2, j3] using hcd)
    refine ⟨![j0, j1, j2, j3], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;>
        first | exact hj01 | exact hj12 | exact hj23
              | exact lt_trans hj01 hj12 | exact lt_trans hj12 hj23
              | exact lt_trans (lt_trans hj01 hj12) hj23
    · intro x y
      fin_cases x <;> fin_cases y <;> simp [j0, j1, j2, j3] <;> omega

lemma contains_3421_iff_has3421 {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    OMA.S_oeis_a308750.Contains σ ![3, 4, 2, 1] ↔ Has3421 (permToList σ) := by
  constructor
  · rintro ⟨f, hf, hord⟩
    refine ⟨(σ (f 0)).val, (σ (f 1)).val, (σ (f 2)).val, (σ (f 3)).val, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (before_permToList_iff σ (f 0) (f 1)).mpr (hf (by decide))
    · exact (before_permToList_iff σ (f 1) (f 2)).mpr (hf (by decide))
    · exact (before_permToList_iff σ (f 2) (f 3)).mpr (hf (by decide))
    · exact Fin.lt_def.mp ((hord 0 1).mpr (by decide))
    · exact Fin.lt_def.mp ((hord 3 2).mpr (by decide))
    · exact Fin.lt_def.mp ((hord 2 0).mpr (by decide))
  · rintro ⟨a, b, c, d, hab, hbc, hcd, hab', hdc, hca⟩
    have ha : a < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hab.mem_left)
    have hb : b < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hab.mem_right)
    have hc : c < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hcd.mem_left)
    have hd : d < 2 * n := List.mem_range.mp ((permToList_perm σ).mem_iff.mp hcd.mem_right)
    set j0 := σ.symm ⟨a, ha⟩
    set j1 := σ.symm ⟨b, hb⟩
    set j2 := σ.symm ⟨c, hc⟩
    set j3 := σ.symm ⟨d, hd⟩
    have hj01 : j0 < j1 := (before_permToList_iff σ j0 j1).mp (by simpa [j0, j1] using hab)
    have hj12 : j1 < j2 := (before_permToList_iff σ j1 j2).mp (by simpa [j1, j2] using hbc)
    have hj23 : j2 < j3 := (before_permToList_iff σ j2 j3).mp (by simpa [j2, j3] using hcd)
    refine ⟨![j0, j1, j2, j3], ?_, ?_⟩
    · intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy ⊢ <;>
        first | exact hj01 | exact hj12 | exact hj23
              | exact lt_trans hj01 hj12 | exact lt_trans hj12 hj23
              | exact lt_trans (lt_trans hj01 hj12) hj23
    · intro x y
      fin_cases x <;> fin_cases y <;> simp [j0, j1, j2, j3] <;> omega

lemma dtop_permToList_iff {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    Dtop (permToList σ) (σ i).val ↔
      ∃ j : Fin m, (j : ℕ) = (i : ℕ) + 1 ∧ σ j < σ i := by
  constructor
  · rintro ⟨p, hp, hval, hlt⟩
    rw [permToList_length] at hp
    rw [permToList_getElem σ p (by omega)] at hval
    have hp_eq : (⟨p, by omega⟩ : Fin m) = i := σ.injective (Fin.ext hval)
    have hpv : p = i.val := congrArg Fin.val hp_eq
    refine ⟨⟨p + 1, hp⟩, by simp [hpv], ?_⟩
    rw [permToList_getElem σ p (by omega), permToList_getElem σ (p + 1) hp] at hlt
    rw [hp_eq] at hlt
    exact Fin.lt_def.mpr hlt
  · rintro ⟨j, hj, hlt⟩
    have hp : i.val + 1 < (permToList σ).length := by rw [permToList_length]; omega
    have hj_eq : (⟨i.val + 1, by rw [permToList_length] at hp; exact hp⟩ : Fin m) = j :=
      Fin.ext hj.symm
    refine ⟨i.val, hp, permToList_getElem σ i.val i.isLt, ?_⟩
    rw [permToList_getElem σ i.val i.isLt, permToList_getElem σ (i.val + 1) (by omega), hj_eq]
    exact Fin.lt_def.mp hlt

lemma isDumont1_iff_dtop {n : ℕ} (σ : Equiv.Perm (Fin (2 * n))) :
    OMA.S_oeis_a308750.IsDumont1 σ ↔
      ∀ x < 2 * n, (Even (x + 1) ↔ Dtop (permToList σ) x) := by
  constructor
  · intro hd x hx
    set i := σ.symm ⟨x, hx⟩
    have hsi : (σ i).val = x := by simp [i]
    rw [← hsi, dtop_permToList_iff σ i]
    constructor
    · exact (hd i).1
    · rintro ⟨j, hj, hlt⟩
      by_contra hne
      have hodd : Odd ((σ i : ℕ) + 1) := Nat.not_even_iff_odd.mp hne
      have hgt := (hd i).2 hodd j hj
      exact lt_asymm hlt hgt
  · intro h i
    have hiff := h (σ i).val (σ i).isLt
    rw [dtop_permToList_iff σ i] at hiff
    refine ⟨hiff.mp, ?_⟩
    intro hodd j hj
    have hne : ¬ Even ((σ i : ℕ) + 1) := Nat.not_even_iff_odd.mpr hodd
    have hnot : ¬ ∃ j' : Fin (2 * n), (j' : ℕ) = (i : ℕ) + 1 ∧ σ j' < σ i :=
      fun he => hne (hiff.mpr he)
    have hnotlt : ¬ (σ j < σ i) := fun hlt => hnot ⟨j, hj, hlt⟩
    have hneq : σ j ≠ σ i := fun heq => by
      have := congrArg Fin.val (σ.injective heq); omega
    rcases lt_trichotomy (σ i) (σ j) with hlt | heq | hgt
    · exact hlt
    · exact (hneq heq.symm).elim
    · exact (hnotlt hgt).elim

noncomputable def dumontEquiv (n : ℕ) :
    {σ : Equiv.Perm (Fin (2 * n)) //
      OMA.S_oeis_a308750.IsDumont1 σ ∧ ¬ OMA.S_oeis_a308750.Contains σ ![2, 1, 4, 3]} ≃
    {σ : Equiv.Perm (Fin (2 * n)) //
      OMA.S_oeis_a308750.IsDumont1 σ ∧ ¬ OMA.S_oeis_a308750.Contains σ ![3, 4, 2, 1]} where
  toFun := fun ⟨σ, hd, hno⟩ =>
    let l := permToList σ
    have hp := permToList_perm σ
    have hnoL : ¬ Has2143 l := fun h => hno ((contains_2143_iff_has2143 σ).mpr h)
    let l' := phiFwd (2 * n) l
    have hp' := phiFwd_perm hp
    let σ' := listToPerm l' hp'
    have hlist : permToList σ' = l' := permToList_listToPerm hp'
    ⟨σ',
      (isDumont1_iff_dtop σ').mpr fun x hx => by
        rw [hlist, phiFwd_dtop_iff hp hx]
        exact (isDumont1_iff_dtop σ).mp hd x hx,
      fun h => by
        have h1 := (contains_3421_iff_has3421 σ').mp h
        rw [hlist] at h1
        exact phiFwd_avoids hp hnoL h1⟩
  invFun := fun ⟨σ, hd, hno⟩ =>
    let l := permToList σ
    have hp := permToList_perm σ
    have hnoL : ¬ Has3421 l := fun h => hno ((contains_3421_iff_has3421 σ).mpr h)
    let l' := phiBwd (2 * n) l
    have hp' := phiBwd_perm hp
    let σ' := listToPerm l' hp'
    have hlist : permToList σ' = l' := permToList_listToPerm hp'
    ⟨σ',
      (isDumont1_iff_dtop σ').mpr fun x hx => by
        rw [hlist, phiBwd_dtop_iff hp hnoL hx]
        exact (isDumont1_iff_dtop σ).mp hd x hx,
      fun h => by
        have h1 := (contains_2143_iff_has2143 σ').mp h
        rw [hlist] at h1
        exact phiBwd_avoids hp hnoL h1⟩
  left_inv := fun ⟨σ, _, hno⟩ => by
    apply Subtype.ext
    dsimp only
    have hp := permToList_perm σ
    have hnoL : ¬ Has2143 (permToList σ) := fun h => hno ((contains_2143_iff_has2143 σ).mpr h)
    apply permToList_injective
    rw [permToList_listToPerm, permToList_listToPerm, phiBwd_phiFwd hp hnoL]
  right_inv := fun ⟨σ, _, hno⟩ => by
    apply Subtype.ext
    dsimp only
    have hp := permToList_perm σ
    have hnoL : ¬ Has3421 (permToList σ) := fun h => hno ((contains_3421_iff_has3421 σ).mpr h)
    apply permToList_injective
    rw [permToList_listToPerm, permToList_listToPerm, phiFwd_phiBwd hp hnoL]

end OMA_A308750

open Classical in
theorem OMA.solution : type_of% @OMA.S_oeis_a308750.main := fun n => by
  simpa [OMA.S_oeis_a308750.a, OMA.S_oeis_a308750.count] using
    Fintype.card_congr (OMA_A308750.dumontEquiv n)
