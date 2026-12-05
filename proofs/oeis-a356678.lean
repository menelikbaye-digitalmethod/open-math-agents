import OMAStatements.S_oeis_a356678

-- Problem: A356678: The lexicographically earliest infinite squarefree sequence of nonnegative integers that starts with 2.
-- Upstream: formal-conjectures statements/oeis-a356678.lean:0 (declaration OMA.S_oeis_a356678.main)
-- Credit: @walterreade (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A356678Proof

open OMA.S_oeis_a356678


/-! ### Part 1: Basic utilities on EndsSq, SqFree, next, and word -/

def SqFree (w : List ℕ) : Prop :=
  ∀ i l : ℕ, 1 ≤ l → i + 2 * l ≤ w.length →
    ∃ j < l, w.getD (i + j) 0 ≠ w.getD (i + l + j) 0

def GreedyAt (w : List ℕ) (i : ℕ) : Prop :=
  ∀ m < w.getD i 0, EndsSq (w.take i ++ [m])

lemma getD_eq_getElem {w : List ℕ} {i : ℕ} (h : i < w.length) :
    w.getD i 0 = w[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

lemma getD_append_left {u v : List ℕ} {i : ℕ} (h : i < u.length) :
    (u ++ v).getD i 0 = u.getD i 0 := by
  rw [getD_eq_getElem (by simp; omega), getD_eq_getElem h, List.getElem_append_left h]

lemma getD_append_right {u v : List ℕ} {i : ℕ} (h : u.length ≤ i) :
    (u ++ v).getD i 0 = v.getD (i - u.length) 0 := by
  by_cases hv : i - u.length < v.length
  · rw [getD_eq_getElem (by simp; omega), getD_eq_getElem hv, List.getElem_append_right h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega : (u ++ v).length ≤ i),
      List.getElem?_eq_none (by omega : v.length ≤ i - u.length)]

lemma getD_append_cons_eq {u v : List ℕ} {a i : ℕ} (h : i = u.length) :
    (u ++ a :: v).getD i 0 = a := by
  rw [h, getD_append_right (le_refl _)]; simp

lemma getD_append_singleton {u v : List ℕ} {a i : ℕ} (h : i = u.length) :
    (u ++ [a] ++ v).getD i 0 = a := by
  rw [getD_append_left (by simp; omega), getD_append_right (by omega), h]; simp

lemma getD_append_mid {u v w : List ℕ} {i : ℕ} (h1 : u.length ≤ i) (h2 : i < u.length + v.length) :
    (u ++ v ++ w).getD i 0 = v.getD (i - u.length) 0 := by
  rw [getD_append_left (by simp; omega), getD_append_right h1]

lemma getD_take {w : List ℕ} {n i : ℕ} (h : i < n) :
    (w.take n).getD i 0 = w.getD i 0 := by
  by_cases hw : i < w.length
  · rw [getD_eq_getElem (by simp; omega), getD_eq_getElem hw, List.getElem_take]
  · simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega : (w.take n).length ≤ i),
      List.getElem?_eq_none (by omega : w.length ≤ i)]

lemma getD_drop {w : List ℕ} {n i : ℕ} :
    (w.drop n).getD i 0 = w.getD (n + i) 0 := by
  by_cases h : n + i < w.length
  · rw [getD_eq_getElem (by simp; omega), getD_eq_getElem h, List.getElem_drop]
  · simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simp; omega : (w.drop n).length ≤ i),
      List.getElem?_eq_none (by omega : w.length ≤ n + i)]

lemma getD_cons_zero (a : ℕ) (w : List ℕ) : (a :: w).getD 0 0 = a := rfl

lemma getD_cons_succ (a : ℕ) (w : List ℕ) (i : ℕ) : (a :: w).getD (i + 1) 0 = w.getD i 0 := rfl

lemma getD_mem {w : List ℕ} {i : ℕ} (h : i < w.length) : w.getD i 0 ∈ w := by
  rw [getD_eq_getElem h]
  exact List.getElem_mem h

lemma endsSq_iff (w : List ℕ) :
    EndsSq w ↔ ∃ l : ℕ, 1 ≤ l ∧ 2 * l ≤ w.length ∧
      ∀ j < l, w.getD (w.length - 2 * l + j) 0 = w.getD (w.length - l + j) 0 := by
  constructor
  · rintro ⟨l, hl1, hl2, heq⟩
    refine ⟨l, hl1, hl2, fun j hj => ?_⟩
    have h1 : j < (w.drop (w.length - l)).length := by simp; omega
    have h2 : j < ((w.drop (w.length - 2 * l)).take l).length := by simp; omega
    have := congrArg (fun u => u.getD j 0) heq
    rw [getD_drop, getD_take hj, getD_drop] at this
    exact this.symm
  · rintro ⟨l, hl1, hl2, hall⟩
    refine ⟨l, hl1, hl2, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      have hjl : j < l := by simp at hj1; omega
      have hspec := hall j hjl
      rw [getD_eq_getElem (by omega), getD_eq_getElem (by omega)] at hspec
      simp only [List.getElem_drop, List.getElem_take]
      exact hspec.symm

lemma endsSq_append_left (p u : List ℕ) (h : EndsSq u) : EndsSq (p ++ u) := by
  rw [endsSq_iff] at h ⊢
  rcases h with ⟨l, hl1, hl2, hall⟩
  refine ⟨l, hl1, by simp; omega, fun j hj => ?_⟩
  have hlen : (p ++ u).length = p.length + u.length := List.length_append
  rw [hlen, getD_append_right (by omega), getD_append_right (by omega)]
  have h1 : p.length + u.length - 2 * l + j - p.length = u.length - 2 * l + j := by omega
  have h2 : p.length + u.length - l + j - p.length = u.length - l + j := by omega
  rw [h1, h2]
  exact hall j hj

lemma endsSq_of_eq_append {w p u : List ℕ} (h : w = p ++ u) (hu : EndsSq u) : EndsSq w := by
  rw [h]
  exact endsSq_append_left p u hu

lemma endsSq_of_repeat (u : List ℕ) (hu : 1 ≤ u.length) : EndsSq (u ++ u) := by
  rw [endsSq_iff]
  refine ⟨u.length, hu, by simp; omega, fun j hj => ?_⟩
  have hlen : (u ++ u).length = u.length + u.length := List.length_append
  rw [hlen]
  have h1 : u.length + u.length - 2 * u.length + j = j := by omega
  have h2 : u.length + u.length - u.length + j = u.length + j := by omega
  rw [h1, h2, getD_append_left hj, getD_append_right (by omega)]
  simp

lemma not_endsSq_of_sqFree_take {w : List ℕ} (hw : SqFree w) {k : ℕ} (hk : k ≤ w.length) :
    ¬ EndsSq (w.take k) := by
  rw [endsSq_iff]
  rintro ⟨l, hl1, hl2, hall⟩
  have htk : (w.take k).length = k := List.length_take_of_le hk
  rw [htk] at hl2 hall
  obtain ⟨j, hjl, hne⟩ := hw (k - 2 * l) l hl1 (by omega)
  have hspec := hall j hjl
  rw [getD_take (by omega), getD_take (by omega)] at hspec
  have heq : k - 2 * l + l + j = k - l + j := by omega
  rw [heq] at hne
  exact hne hspec

lemma sqFree_take {w : List ℕ} (hw : SqFree w) (k : ℕ) : SqFree (w.take k) := by
  intro i l hl1 hl2
  have htk : (w.take k).length = min k w.length := List.length_take
  obtain ⟨j, hjl, hne⟩ := hw i l hl1 (by omega)
  refine ⟨j, hjl, ?_⟩
  rw [getD_take (by omega), getD_take (by omega)]
  exact hne

lemma sqFree_drop {w : List ℕ} (hw : SqFree w) (k : ℕ) : SqFree (w.drop k) := by
  intro i l hl1 hl2
  have hdk : (w.drop k).length = w.length - k := List.length_drop
  obtain ⟨j, hjl, hne⟩ := hw (k + i) l hl1 (by omega)
  refine ⟨j, hjl, ?_⟩
  rw [getD_drop, getD_drop]
  have h1 : k + (i + j) = k + i + j := by omega
  have h2 : k + (i + l + j) = k + i + l + j := by omega
  rw [h1, h2]
  exact hne

lemma sqFree_subsegment {w : List ℕ} (hw : SqFree w) {a b : ℕ} :
    SqFree ((w.drop a).take b) :=
  sqFree_take (sqFree_drop hw a) b

lemma sqFree_append_left {u v : List ℕ} (h : SqFree (u ++ v)) : SqFree u := by
  have := sqFree_take h u.length
  simpa using this

lemma sqFree_append_right {u v : List ℕ} (h : SqFree (u ++ v)) : SqFree v := by
  have := sqFree_drop h u.length
  simpa using this

lemma not_endsSq_fresh (w : List ℕ) : ∃ m : ℕ, ¬ EndsSq (w ++ [m]) := by
  refine ⟨(w.foldr max 0) + 1, ?_⟩
  rw [endsSq_iff]
  rintro ⟨l, hl1, hl2, hall⟩
  have hlen : (w ++ [w.foldr max 0 + 1]).length = w.length + 1 := by simp
  rw [hlen] at hl2 hall
  have hspec := hall (l - 1) (by omega)
  have hidx1 : w.length + 1 - 2 * l + (l - 1) = w.length - l := by omega
  have hidx2 : w.length + 1 - l + (l - 1) = w.length := by omega
  rw [hidx1, hidx2, getD_append_left (by omega), getD_append_right (by omega)] at hspec
  simp only [Nat.sub_self, getD_cons_zero] at hspec
  have hmem : w.getD (w.length - l) 0 ∈ w := getD_mem (by omega)
  have hle : ∀ x ∈ w, x ≤ w.foldr max 0 := by
    clear hspec hmem hl1 hl2 hall hidx1 hidx2 hlen
    induction w with
    | nil => intro x hx; cases hx
    | cons a as ih =>
      intro x hx
      simp only [List.mem_cons] at hx
      simp only [List.foldr_cons]
      rcases hx with rfl | hx
      · exact le_max_left _ _
      · exact le_trans (ih x hx) (le_max_right _ _)
  have := hle _ hmem
  omega

lemma next_spec_not_endsSq (w : List ℕ) : ¬ EndsSq (w ++ [next w]) := by
  unfold next
  exact Nat.sInf_mem (not_endsSq_fresh w)

lemma next_spec_lt_endsSq (w : List ℕ) {m : ℕ} (hm : m < next w) : EndsSq (w ++ [m]) := by
  by_contra h
  have hle : next w ≤ m := Nat.sInf_le h
  omega

lemma next_eq_of_sqfree_greedy {w : List ℕ} {a : ℕ}
    (hfree : ¬ EndsSq (w ++ [a])) (hmin : ∀ m < a, EndsSq (w ++ [m])) :
    next w = a := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le hfree
  · by_contra hlt
    push Not at hlt
    have hmem : ¬ EndsSq (w ++ [sInf {m : ℕ | ¬ EndsSq (w ++ [m])}]) :=
      Nat.sInf_mem (not_endsSq_fresh w)
    exact hmem (hmin _ hlt)

lemma word_length (init : List ℕ) (n : ℕ) : (word init n).length = init.length + n := by
  induction n with
  | zero => simp [word]
  | succ n ih => simp [word, ih]; omega

lemma word_eq_take_of_sqfree_greedy {w : List ℕ} (h0 : 1 ≤ w.length) (hw0 : w.getD 0 0 = 2)
    (hsq : SqFree w) (hgr : ∀ i, 1 ≤ i → i < w.length → GreedyAt w i) :
    ∀ n, n + 1 ≤ w.length → word [2] n = w.take (n + 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    cases w with
    | nil => simp at h0
    | cons a as =>
      simp only [getD_cons_zero] at hw0
      subst hw0
      simp [word]
  | succ n ih =>
    intro hn
    have hprev := ih (by omega)
    simp only [word, hprev]
    have htake : w.take (n + 1) ++ [w.getD (n + 1) 0] = w.take (n + 2) := by
      rw [getD_eq_getElem (by omega), ← List.take_succ_eq_append_getElem (by omega)]
    have hnext : next (w.take (n + 1)) = w.getD (n + 1) 0 := by
      apply next_eq_of_sqfree_greedy
      · rw [htake]
        exact not_endsSq_of_sqFree_take hsq hn
      · exact hgr (n + 1) (by omega) (by omega)
    rw [hnext, htake]

/-! ### Part 2: Decidable Squarefree and Greedy Checkers for Base Cases -/

def noRunAux (l : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], _ => true
  | _, _, [] => true
  | run, a :: as, b :: bs =>
    if a == b then
      let r := run + 1
      if r >= l then false else noRunAux l r as bs
    else noRunAux l 0 as bs

lemma noRunAux_spec (l : ℕ) (hl : 1 ≤ l) :
    ∀ (as bs : List ℕ) (run : ℕ), run < l → noRunAux l run as bs = true →
      (∀ k, k ≤ as.length → k ≤ bs.length →
        (∀ j < k, as.getD j 0 = bs.getD j 0) → run + k < l) ∧
      (∀ i, i + l ≤ as.length → i + l ≤ bs.length →
        ∃ j < l, as.getD (i + j) 0 ≠ bs.getD (i + j) 0) := by
  intro as
  induction as with
  | nil =>
    intro bs run hrun _
    refine ⟨fun k hk _ _ => ?_, fun i hi _ => ?_⟩
    · simp at hk; omega
    · simp at hi; omega
  | cons a as ih =>
    intro bs run hrun htrue
    cases bs with
    | nil =>
      refine ⟨fun k _ hk _ => ?_, fun i _ hi => ?_⟩
      · simp at hk; omega
      · simp at hi; omega
    | cons b bs =>
      simp only [noRunAux] at htrue
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte, ge_iff_le] at htrue
        by_cases hrl : l ≤ run + 1
        · simp [hrl] at htrue
        · simp only [hrl, ↓reduceIte] at htrue
          have hrun' : run + 1 < l := by omega
          obtain ⟨hA, hB⟩ := ih bs (run + 1) hrun' htrue
          constructor
          · intro k hka hkb hall
            cases k with
            | zero => omega
            | succ k =>
              have hlt := hA k (by simp at hka; omega) (by simp at hkb; omega) (fun j hj => by
                have := hall (j + 1) (by omega)
                simpa using this)
              omega
          · intro i hia hib
            cases i with
            | zero =>
              by_contra hcon
              push Not at hcon
              have hlt := hA (l - 1) (by simp at hia; omega) (by simp at hib; omega) (fun j hj => by
                have := hcon (j + 1) (by omega)
                simpa using this)
              omega
            | succ i =>
              obtain ⟨j, hjl, hne⟩ := hB i (by simp at hia; omega) (by simp at hib; omega)
              refine ⟨j, hjl, ?_⟩
              simpa [Nat.succ_add] using hne
      · have hbeq : (a == b) = false := beq_false_of_ne hab
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at htrue
        obtain ⟨hA, hB⟩ := ih bs 0 (by omega) htrue
        constructor
        · intro k hka hkb hall
          cases k with
          | zero => omega
          | succ k =>
            have := hall 0 (by omega)
            simp at this
            exact absurd this hab
        · intro i hia hib
          cases i with
          | zero =>
            refine ⟨0, by omega, ?_⟩
            simpa using hab
          | succ i =>
            obtain ⟨j, hjl, hne⟩ := hB i (by simp at hia; omega) (by simp at hib; omega)
            refine ⟨j, hjl, ?_⟩
            simpa [Nat.succ_add] using hne

def noSqAllFast (w : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => true
  | rem + 1, l, t => noRunAux l 0 w t && noSqAllFast w rem (l + 1) t.tail

lemma noSqAllFast_spec (w : List ℕ) :
    ∀ (rem l : ℕ), noSqAllFast w rem l (w.drop l) = true →
      ∀ m, l ≤ m → m < l + rem → noRunAux m 0 w (w.drop m) = true := by
  intro rem
  induction rem with
  | zero => intro l _ m h1 h2; omega
  | succ rem ih =>
    intro l htrue m h1 h2
    cases hdrop : w.drop l with
    | nil =>
      have hge : w.length ≤ l := by
        have := congrArg List.length hdrop
        simp at this
        omega
      have hdm : w.drop m = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdm]
      cases w <;> rfl
    | cons x xs =>
      rw [hdrop] at htrue
      simp only [noSqAllFast, Bool.and_eq_true] at htrue
      rcases htrue with ⟨hcur, hrest⟩
      by_cases hml : m = l
      · subst hml; rw [hdrop]; exact hcur
      · have htail : (w.drop l).tail = w.drop (l + 1) := by
          rw [List.tail_drop]
        rw [← hdrop, htail] at hrest
        exact ih (l + 1) hrest m (by omega) (by omega)

def isSqFreeBool (w : List ℕ) : Bool :=
  noSqAllFast w (w.length / 2) 1 w.tail

lemma sqFree_of_isSqFreeBool {w : List ℕ} (h : isSqFreeBool w = true) : SqFree w := by
  unfold isSqFreeBool at h
  have htail : w.tail = w.drop 1 := by simp [List.drop_one]
  rw [htail] at h
  have hall := noSqAllFast_spec w (w.length / 2) 1 h
  intro i l hl1 hl2
  have hrun := hall l hl1 (by omega)
  have hB := (noRunAux_spec l hl1 w (w.drop l) 0 (by omega) hrun).2
  obtain ⟨j, hjl, hne⟩ := hB i (by omega) (by simp; omega)
  refine ⟨j, hjl, ?_⟩
  rw [getD_drop] at hne
  have hidx : l + (i + j) = i + l + j := by omega
  rw [hidx] at hne
  exact hne

def checkEndsSqAt (w : List ℕ) (i m l : ℕ) : Bool :=
  let u := w.take i ++ [m]
  decide (1 ≤ l) && decide (2 * l ≤ i + 1) &&
    (u.drop (i + 1 - l) == (u.drop (i + 1 - 2 * l)).take l)

lemma endsSq_of_checkEndsSqAt {w : List ℕ} {i m l : ℕ} (hi : i ≤ w.length)
    (h : checkEndsSqAt w i m l = true) : EndsSq (w.take i ++ [m]) := by
  unfold checkEndsSqAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hl1, hl2⟩, heq⟩
  have hlen : (w.take i ++ [m]).length = i + 1 := by
    simp [List.length_take_of_le hi]
  exact ⟨l, hl1, by omega, by simpa [hlen] using heq⟩

def checkRow (w : List ℕ) (skip : ℕ → ℕ → Bool) (i : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | m, l :: ls =>
    (skip i m || checkEndsSqAt w i m l) && checkRow w skip i (m + 1) ls

lemma checkRow_spec (w : List ℕ) (skip : ℕ → ℕ → Bool) (i : ℕ) (hi : i ≤ w.length) :
    ∀ (m0 : ℕ) (ls : List ℕ), checkRow w skip i m0 ls = true →
      ∀ m, m0 ≤ m → m < m0 + ls.length →
        skip i m = true ∨ EndsSq (w.take i ++ [m]) := by
  intro m0 ls
  induction ls generalizing m0 with
  | nil => intro _ m h1 h2; simp at h2; omega
  | cons l ls ih =>
    intro htrue m h1 h2
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true] at htrue
    rcases htrue with ⟨hcur, hrest⟩
    by_cases hm : m = m0
    · subst hm
      rcases hcur with hs | hc
      · exact Or.inl hs
      · exact Or.inr (endsSq_of_checkEndsSqAt hi hc)
    · exact ih (m0 + 1) hrest m (by omega) (by simp at h2; omega)

def checkGreedyWitAux (w : List ℕ) (skip : ℕ → ℕ → Bool) :
    ℕ → List ℕ → List (List ℕ) → Bool
  | _, [], [] => true
  | i, v :: vs, row :: rows =>
    (row.length == v) && checkRow w skip i 0 row && checkGreedyWitAux w skip (i + 1) vs rows
  | _, _, _ => false

lemma checkGreedyWitAux_spec (w : List ℕ) (skip : ℕ → ℕ → Bool) :
    ∀ (i0 : ℕ) (vs : List ℕ) (rows : List (List ℕ)),
      vs = w.drop i0 →
      checkGreedyWitAux w skip i0 vs rows = true →
      ∀ i, i0 ≤ i → i < w.length → ∀ m < w.getD i 0,
        skip i m = true ∨ EndsSq (w.take i ++ [m]) := by
  intro i0 vs
  induction vs generalizing i0 with
  | nil =>
    intro rows hvs _ i h1 h2
    have hlen := congrArg List.length hvs
    simp at hlen
    omega
  | cons v vs ih =>
    intro rows hvs htrue i h1 h2 m hm
    cases rows with
    | nil => simp [checkGreedyWitAux] at htrue
    | cons row rows =>
      simp only [checkGreedyWitAux, Bool.and_eq_true, beq_iff_eq] at htrue
      rcases htrue with ⟨⟨hrlen, hrow⟩, hrest⟩
      by_cases hi : i = i0
      · subst hi
        have hv : w.getD i 0 = v := by
          have := congrArg (fun u => u.getD 0 0) hvs
          simpa [getD_drop] using this.symm
        rw [hv] at hm
        exact checkRow_spec w skip i (by omega) 0 row hrow m (by omega) (by omega)
      · have hvs' : vs = w.drop (i0 + 1) := by
          have := congrArg List.tail hvs
          simpa [List.tail_drop] using this
        exact ih (i0 + 1) rows hvs' hrest i (by omega) h2 m hm

def checkGreedyWit (w : List ℕ) (skip : ℕ → ℕ → Bool) (wit : List (List ℕ)) : Bool :=
  checkGreedyWitAux w skip 0 w wit

lemma greedy_of_checkGreedyWit {w : List ℕ} {skip : ℕ → ℕ → Bool} {wit : List (List ℕ)}
    (h : checkGreedyWit w skip wit = true) :
    ∀ i < w.length, ∀ m < w.getD i 0, skip i m = true ∨ EndsSq (w.take i ++ [m]) :=
  fun i hi => checkGreedyWitAux_spec w skip 0 w wit (by simp) h i (by omega) hi

/-! ### Part 3: Recursive Definitions of R', b', c', R, b, c, bb, cc -/

def R' : ℕ → List ℕ
  | 0 => []
  | n + 1 => R' n ++ [n] ++ R' n

def R (n : ℕ) : List ℕ := R' n ++ [n]

def b2' : List ℕ := [0,1,0,2,0,1,2,0,2,1,0,1]

def b' : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | 2 => b2'
  | n + 3 => b' (n + 2) ++ [n + 2] ++ b' (n + 2) ++ [n + 3] ++ R' (n + 3)

def b (n : ℕ) : List ℕ := b' n ++ [n]

def bb (n : ℕ) : List ℕ := b' n ++ [n] ++ b' n

def c3' : List ℕ :=
  [0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,2,0,1,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,3,0,1,0,2,0,1,0,3,
   0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,3,0,1,0,2,
   0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,3,0,1,0,2,0,1,0,3,0,1,0,2,0,3,0,1,0,3,0,2,0,1,0,2,0,3,0,1,0,2,0,1,0,3,0,
   1,0,2,0,3,0,1,0,3,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,0,1,2,0,2,1,0,1,2,0,2,3,0,1,0,2,0,1,0,3,0,1,0,2,0,1,2,0,2,1,0,1,2,0,1,0,2,
   0,1,2,0,2,1,0,1,3,0,1,0,2,0,1,0]

def c' : ℕ → List ℕ
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => c3'
  | n + 4 => c' (n + 3) ++ [n + 3] ++ c' (n + 3) ++ [n + 4] ++ R' (n + 4) ++ [n + 4] ++ b' (n + 4)

def c (n : ℕ) : List ℕ := c' n ++ [n]

def cc (n : ℕ) : List ℕ := c' n ++ [n] ++ c' n

/-! ### Part 4: Lengths, Letter Bounds, and Unfolding Identities -/

lemma R'_length (n : ℕ) : (R' n).length = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [R', List.length_append, List.length_singleton, ih, Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

lemma R_length (n : ℕ) : (R n).length = 2 ^ n := by
  simp only [R, List.length_append, List.length_singleton, R'_length]
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

lemma R'_mem_lt (n : ℕ) : ∀ x ∈ R' n, x < n := by
  induction n with
  | zero => intro x hx; cases hx
  | succ n ih =>
    intro x hx
    simp only [R', List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact Nat.lt_succ_of_lt (ih x hx)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih x hx)

lemma b'_succ {n : ℕ} (hn : 2 ≤ n) :
    b' (n + 1) = bb n ++ [n + 1] ++ R' (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp [b', bb, List.append_assoc]

lemma b_succ {n : ℕ} (hn : 2 ≤ n) :
    b (n + 1) = b n ++ (b' n ++ [n + 1]) ++ R (n + 1) := by
  simp [b, b'_succ hn, bb, R, List.append_assoc]

lemma bb_succ {n : ℕ} (hn : 2 ≤ n) :
    bb (n + 1) = bb n ++ [n + 1] ++ R' (n + 1) ++ [n + 1] ++ bb n ++ [n + 1] ++ R' (n + 1) := by
  simp [bb, b'_succ hn, List.append_assoc]

lemma c'_succ {n : ℕ} (hn : 3 ≤ n) :
    c' (n + 1) = cc n ++ [n + 1] ++ R' (n + 1) ++ [n + 1] ++ b' (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  simp [c', cc, List.append_assoc]

lemma c_succ {n : ℕ} (hn : 3 ≤ n) :
    c (n + 1) = c n ++ (c' n ++ [n + 1]) ++ R (n + 1) ++ b (n + 1) := by
  simp [c, c'_succ hn, cc, R, b, List.append_assoc]

lemma b_length_succ {n : ℕ} (hn : 2 ≤ n) :
    (b (n + 1)).length = 2 * (b n).length + 2 ^ (n + 1) := by
  simp only [b, b'_succ hn, bb, List.length_append, List.length_singleton, R'_length]
  have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  omega

lemma bb_length (n : ℕ) : (bb n).length = 2 * (b' n).length + 1 := by
  simp [bb]; omega

lemma b_length_eq (n : ℕ) : (b n).length = (b' n).length + 1 := by
  simp [b]

lemma c_length_eq (n : ℕ) : (c n).length = (c' n).length + 1 := by
  simp [c]

lemma cc_length (n : ℕ) : (cc n).length = 2 * (c' n).length + 1 := by
  simp [cc]; omega

lemma b_length_gt_R_succ : ∀ n, 2 ≤ n → 2 ^ (n + 1) < (b n).length := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : 2 ≤ k + 2 := by omega
    have hlen := b_length_succ hk
    have h1 : k + 1 + 2 = (k + 2) + 1 := by omega
    rw [h1]
    have hpow : 2 ^ ((k + 2) + 1 + 1) = 2 * 2 ^ ((k + 2) + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    omega

lemma b'_mem_le : ∀ n, 2 ≤ n → ∀ x ∈ b' n, x ≤ n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    intro x hx
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, b'_succ (by omega)] at hx
    simp only [bb, List.mem_append, List.mem_singleton] at hx
    rcases hx with (((hx | rfl) | hx) | rfl) | hx
    · exact le_trans (ih x hx) (by omega)
    · omega
    · exact le_trans (ih x hx) (by omega)
    · omega
    · exact le_of_lt (R'_mem_lt _ x hx)

lemma bb_mem_lt {n : ℕ} (hn : 2 ≤ n) : ∀ x ∈ bb n, x < n + 1 := by
  intro x hx
  simp only [bb, List.mem_append, List.mem_singleton] at hx
  rcases hx with (hx | rfl) | hx
  · exact Nat.lt_succ_of_le (b'_mem_le n hn x hx)
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_le (b'_mem_le n hn x hx)

set_option maxRecDepth 10000 in
lemma c'_mem_le : ∀ n, 3 ≤ n → ∀ x ∈ c' n, x ≤ n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    have h : c3'.all (fun x => decide (x ≤ 3)) = true := rfl
    intro x hx
    have := List.all_eq_true.mp h x hx
    simpa using this
  | succ k ih =>
    intro x hx
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, c'_succ (by omega)] at hx
    simp only [cc, List.mem_append, List.mem_singleton] at hx
    rcases hx with (((((hx | rfl) | hx) | rfl) | hx) | rfl) | hx
    · exact le_trans (ih x hx) (by omega)
    · omega
    · exact le_trans (ih x hx) (by omega)
    · omega
    · exact le_of_lt (R'_mem_lt _ x hx)
    · omega
    · exact b'_mem_le _ (by omega) x hx

lemma cc_mem_lt {n : ℕ} (hn : 3 ≤ n) : ∀ x ∈ cc n, x < n + 1 := by
  intro x hx
  simp only [cc, List.mem_append, List.mem_singleton] at hx
  rcases hx with (hx | rfl) | hx
  · exact Nat.lt_succ_of_le (c'_mem_le n hn x hx)
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_le (c'_mem_le n hn x hx)

lemma two_cc_mem_lt {n : ℕ} (hn : 3 ≤ n) : ∀ x ∈ (2 :: cc n), x < n + 1 := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · omega
  · exact cc_mem_lt hn x hx

set_option maxRecDepth 10000 in
lemma c_length_gt_two_b : ∀ n, 3 ≤ n → 2 * (b n).length < (c n).length := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => decide
  | succ k ih =>
    have hk : 3 ≤ k + 3 := by omega
    have hcl : (c ((k + 3) + 1)).length =
        2 * (c (k + 3)).length + 2 ^ ((k + 3) + 1) + (b ((k + 3) + 1)).length := by
      simp only [c, c'_succ hk, cc, b, List.length_append, List.length_singleton, R'_length]
      have h1 : 1 ≤ 2 ^ ((k + 3) + 1) := Nat.one_le_two_pow
      omega
    have hbl := b_length_succ (by omega : 2 ≤ k + 3)
    have h1 : k + 1 + 3 = (k + 3) + 1 := by omega
    rw [h1]
    omega

lemma c_length_ge_n {n : ℕ} (hn : 3 ≤ n) : n < (c n).length := by
  have hb := b_length_gt_R_succ n (by omega)
  have hc := c_length_gt_two_b n hn
  have hpow : n < 2 ^ (n + 1) := by
    calc n < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

lemma b'_length_ge_25 {n : ℕ} (hn : 3 ≤ n) : 25 ≤ (b' n).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  cases k with
  | zero => decide
  | succ k' =>
    have h1 := b_length_gt_R_succ (k' + 1 + 3) (by omega)
    rw [b_length_eq] at h1
    have h2 : 32 ≤ 2 ^ (k' + 1 + 3 + 1) := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ (k' + 1 + 3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma c'_length_ge_25 {n : ℕ} (hn : 3 ≤ n) : 25 ≤ (c' n).length := by
  have h1 := c_length_gt_two_b n hn
  have h2 := b'_length_ge_25 hn
  rw [c_length_eq, b_length_eq] at h1
  omega

/-! ### Part 5: Prefix, Suffix, and Exact Mismatch Invariants -/

lemma R'_take7 : ∀ n, 3 ≤ n → (R' n).take 7 = [0,1,0,2,0,1,0] := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, R', List.append_assoc]
    have hlen : 7 ≤ (R' (k + 3)).length := by
      rw [R'_length]
      have : 8 ≤ 2 ^ (k + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [List.take_append_of_le_length hlen]
    exact ih

lemma R'_getD_6 {n : ℕ} (hn : 3 ≤ n) : (R' n).getD 6 0 = 0 := by
  have h := congrArg (fun u => u.getD 6 0) (R'_take7 n hn)
  rw [getD_take (by omega)] at h
  exact h

lemma R'_getD_0 {n : ℕ} (hn : 1 ≤ n) : (R' n).getD 0 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, R', List.append_assoc]
    have hlen : 0 < (R' (k + 1)).length := by
      rw [R'_length]
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [getD_append_left hlen]
    exact ih

lemma b'_take7 : ∀ n, 2 ≤ n → (b' n).take 7 = [0,1,0,2,0,1,2] := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, b'_succ (by omega), bb, List.append_assoc,
      List.append_assoc, List.append_assoc]
    have hlen : 7 ≤ (b' (k + 2)).length := by
      have := b_length_gt_R_succ (k + 2) (by omega)
      rw [b_length_eq] at this
      have : 8 ≤ 2 ^ (k + 2 + 1) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k + 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [List.take_append_of_le_length hlen]
    exact ih

lemma b'_getD_6 {n : ℕ} (hn : 2 ≤ n) : (b' n).getD 6 0 = 2 := by
  have h := congrArg (fun u => u.getD 6 0) (b'_take7 n hn)
  rw [getD_take (by omega)] at h
  exact h

lemma b'_getD_0 {n : ℕ} (hn : 2 ≤ n) : (b' n).getD 0 0 = 0 := by
  have h := congrArg (fun u => u.getD 0 0) (b'_take7 n hn)
  rw [getD_take (by omega)] at h
  exact h

lemma b'_take25 : ∀ n, 3 ≤ n → (b' n).take 25 = (b' 3).take 25 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, b'_succ (by omega), bb, List.append_assoc,
      List.append_assoc, List.append_assoc]
    have hlen : 25 ≤ (b' (k + 3)).length := b'_length_ge_25 (by omega)
    rw [List.take_append_of_le_length hlen]
    exact ih

lemma b'_getD_24 {n : ℕ} (hn : 3 ≤ n) : (b' n).getD 24 0 = 1 := by
  have h := congrArg (fun u => u.getD 24 0) (b'_take25 n hn)
  rw [getD_take (by omega), getD_take (by omega)] at h
  exact h

lemma c'_take25 : ∀ n, 3 ≤ n → (c' n).take 25 = (c' 3).take 25 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, c'_succ (by omega), cc]
    simp only [List.append_assoc]
    have hlen : 25 ≤ (c' (k + 3)).length := by
      have h1 := c_length_gt_two_b (k + 3) (by omega)
      have h2 := b_length_gt_R_succ (k + 3) (by omega)
      rw [c_length_eq] at h1
      have : 16 ≤ 2 ^ (k + 3 + 1) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (k + 3 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [List.take_append_of_le_length hlen]
    exact ih

lemma c'_take24_eq_b' {n : ℕ} (hn : 3 ≤ n) : (c' n).take 24 = (b' n).take 24 := by
  have h1 : (c' n).take 24 = ((c' n).take 25).take 24 := by rw [List.take_take]; simp
  have h2 : (b' n).take 24 = ((b' n).take 25).take 24 := by rw [List.take_take]; simp
  rw [h1, h2, c'_take25 n hn, b'_take25 n hn]
  rfl

lemma c'_getD_0 {n : ℕ} (hn : 3 ≤ n) : (c' n).getD 0 0 = 0 := by
  have h := congrArg (fun u => u.getD 0 0) (c'_take25 n hn)
  rw [getD_take (by omega), getD_take (by omega)] at h
  exact h

lemma c'_getD_6 {n : ℕ} (hn : 3 ≤ n) : (c' n).getD 6 0 = 2 := by
  have h := congrArg (fun u => u.getD 6 0) (c'_take25 n hn)
  rw [getD_take (by omega), getD_take (by omega)] at h
  exact h

lemma c'_getD_24 {n : ℕ} (hn : 3 ≤ n) : (c' n).getD 24 0 = 2 := by
  have h := congrArg (fun u => u.getD 24 0) (c'_take25 n hn)
  rw [getD_take (by omega), getD_take (by omega)] at h
  exact h

set_option maxRecDepth 10000 in
lemma b'_suffix_c' : ∀ n, 3 ≤ n → ∃ p : List ℕ, c' n = p ++ b' n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  cases k with
  | zero =>
    refine ⟨c3'.take (c3'.length - (b' 3).length), ?_⟩
    rfl
  | succ k =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, c'_succ (by omega)]
    exact ⟨_, rfl⟩

lemma R'_drop7_suffix_b' : ∀ n, 3 ≤ n → ∃ p : List ℕ, b' (n - 1) = p ++ (R' n).drop 7 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    refine ⟨b' 2, ?_⟩
    rfl
  | succ k ih =>
    have hsub1 : k + 1 + 3 - 1 = k + 3 := by omega
    have hsub2 : k + 3 - 1 = k + 2 := by omega
    rw [hsub1]
    rw [hsub2] at ih
    rcases ih with ⟨p, hp⟩
    have hRlen : 7 ≤ (R' (k + 3)).length := by
      rw [R'_length]
      have : 8 ≤ 2 ^ (k + 3) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdrop : (R' (k + 1 + 3)).drop 7 = (R' (k + 3)).drop 7 ++ [k + 3] ++ R' (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, R', List.append_assoc,
        List.drop_append_of_le_length hRlen, List.append_assoc]
    rw [hdrop, show k + 3 = (k + 2) + 1 by omega, b'_succ (by omega), bb]
    refine ⟨b' (k + 2) ++ [k + 2] ++ p, ?_⟩
    rw [hp]
    simp [List.append_assoc]

lemma b'_R'_mismatch : ∀ n, 3 ≤ n →
    (b' (n - 1)).getD ((b' (n - 1)).length - (2 ^ n - 7)) 0 = 1 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsub1 : k + 1 + 3 - 1 = k + 3 := by omega
    have hsub2 : k + 3 - 1 = k + 2 := by omega
    rw [hsub1]
    rw [hsub2] at ih
    rw [show k + 3 = (k + 2) + 1 by omega, b'_succ (by omega), bb]
    simp only [List.append_assoc]
    have hlenR : (R' (k + 3)).length = 2 ^ (k + 3) - 1 := R'_length (k + 3)
    have hlenB : 2 ^ (k + 3) < (b' (k + 2)).length + 1 := by
      have := b_length_gt_R_succ (k + 2) (by omega)
      rw [b_length_eq] at this
      exact this
    have hpow : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
      rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]; omega
    have hpow8 : 8 ≤ 2 ^ (k + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    have htot : (b' (k + 2) ++ [k + 2] ++ b' (k + 2) ++ [k + 3] ++ R' (k + 3)).length =
        (b' (k + 2)).length + 1 + (b' (k + 2)).length + 1 + (2 ^ (k + 3) - 1) := by
      simp [hlenR]; omega
    simp only [List.append_assoc] at htot
    rw [htot]
    rw [getD_append_right (by omega)]
    rw [getD_append_right (by simp; omega)]
    rw [getD_append_left (by simp; omega)]
    have hidx : (b' (k + 2)).length + 1 + (b' (k + 2)).length + 1 + (2 ^ (k + 3) - 1) -
        (2 ^ (k + 1 + 3) - 7) - (b' (k + 2)).length - ([k + 2] : List ℕ).length =
        (b' (k + 2)).length - (2 ^ (k + 3) - 7) := by
      simp only [List.length_singleton]
      omega
    rw [hidx]
    exact ih

set_option maxRecDepth 10000 in
lemma b'_drop25_suffix_c' : ∀ n, 3 ≤ n →
    ∃ p : List ℕ, c' n = p ++ (b' n).drop 25 ++ [n] ++ b' n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    refine ⟨c3'.take (c3'.length - ((b' 3).drop 25 ++ [3] ++ b' 3).length), ?_⟩
    rfl
  | succ k ih =>
    rcases ih with ⟨p, hp⟩
    have hblen : 25 ≤ (b' (k + 3)).length := b'_length_ge_25 (by omega)
    have h4 : k + 1 + 3 = (k + 3) + 1 := by omega
    have h4' : (k + 3) + 1 = k + 4 := by omega
    have hdrop : (b' (k + 1 + 3)).drop 25 =
        (b' (k + 3)).drop 25 ++ [k + 3] ++ b' (k + 3) ++ [k + 4] ++ R' (k + 4) := by
      rw [h4, b'_succ (by omega), bb]
      simp only [List.append_assoc, h4']
      rw [List.drop_append_of_le_length hblen]
    rw [hdrop, h4, c'_succ (by omega), cc]
    simp only [h4']
    refine ⟨c' (k + 3) ++ [k + 3] ++ p, ?_⟩
    have hmid : c' (k + 3) ++ [k + 3] ++ c' (k + 3) =
        c' (k + 3) ++ [k + 3] ++ (p ++ (b' (k + 3)).drop 25 ++ [k + 3] ++ b' (k + 3)) := by
      rw [← hp]
    rw [hmid]
    simp only [List.append_assoc]

set_option maxRecDepth 10000 in
lemma c'_bb_mismatch : ∀ n, 3 ≤ n →
    (c' n).getD ((c' n).length - (2 * (b n).length - 25)) 0 = 2 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    set m := k + 3
    have hm : 3 ≤ m := by omega
    rw [show k + 1 + 3 = m + 1 by omega]
    have hbl := b_length_succ (by omega : 2 ≤ m)
    have hR := R'_length (m + 1)
    have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hbc := c_length_gt_two_b m hm
    have hbr := b_length_gt_R_succ m (by omega)
    rw [c_length_eq] at hbc
    have h16 : 16 ≤ 2 ^ (m + 1) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hsplit : c' (m + 1) =
        (c' m ++ [m]) ++ c' m ++ ([m + 1] ++ R' (m + 1) ++ [m + 1] ++ b' (m + 1)) := by
      rw [c'_succ hm, cc]; simp [List.append_assoc]
    have hlen : (c' (m + 1)).length =
        (c' m).length + 1 + (c' m).length + 2 ^ (m + 1) + (b (m + 1)).length := by
      rw [hsplit]; simp [hR, b_length_eq]; omega
    rw [hlen, hsplit]
    rw [getD_append_mid (by simp; omega) (by simp; omega)]
    have hidx : (c' m).length + 1 + (c' m).length + 2 ^ (m + 1) + (b (m + 1)).length -
        (2 * (b (m + 1)).length - 25) - (c' m ++ [m]).length =
        (c' m).length - (2 * (b m).length - 25) := by
      simp; omega
    rw [hidx]
    exact ih

/-! ### Part 6: Squarefreeness of R', bb, and 2 :: cc -/

lemma R'_sqFree : ∀ n, SqFree (R' n) := by
  intro n
  induction n with
  | zero =>
    intro i l hl1 hl2
    simp [R'] at hl2
    omega
  | succ n ih =>
    intro i l hl1 hl2
    by_contra hcon
    push Not at hcon
    set p := (R' n).length
    have hlen : (R' (n + 1)).length = p + 1 + p := by simp [R', p]; omega
    rw [hlen] at hl2
    by_cases hleft : i + 2 * l ≤ p
    · obtain ⟨j, hjl, hne⟩ := ih i l hl1 hleft
      have heq := hcon j hjl
      rw [R', List.append_assoc, getD_append_left (by omega), getD_append_left (by omega)] at heq
      exact hne heq
    · by_cases hright : p + 1 ≤ i
      · obtain ⟨j, hjl, hne⟩ := ih (i - (p + 1)) l hl1 (by omega)
        have heq := hcon j hjl
        rw [R', getD_append_right (by simp [p]; omega), getD_append_right (by simp [p]; omega)] at heq
        simp only [List.length_append, List.length_singleton] at heq
        have h1 : i + j - (p + 1) = i - (p + 1) + j := by omega
        have h2 : i + l + j - (p + 1) = i - (p + 1) + l + j := by omega
        rw [h1, h2] at heq
        exact hne heq
      · -- p lies inside [i, i + 2 * l)
        have hp_at : (R' (n + 1)).getD p 0 = n := by
          rw [R', List.append_assoc, getD_append_right (by omega)]
          simp [p]
        have hother_lt : ∀ q, q < (R' (n + 1)).length → q ≠ p → (R' (n + 1)).getD q 0 < n := by
          intro q hq hqp
          by_cases hql : q < p
          · rw [R', List.append_assoc, getD_append_left hql]
            exact R'_mem_lt n _ (getD_mem hql)
          · rw [R', getD_append_right (by simp [p]; omega)]
            simp only [List.length_append, List.length_singleton]
            exact R'_mem_lt n _ (getD_mem (by rw [hlen] at hq; omega))
        by_cases h1 : p < i + l
        · have heq := hcon (p - i) (by omega)
          have h1' : i + (p - i) = p := by omega
          rw [h1', hp_at] at heq
          have hlt := hother_lt (i + l + (p - i)) (by omega) (by omega)
          omega
        · have heq := hcon (p - (i + l)) (by omega)
          have h2' : i + l + (p - (i + l)) = p := by omega
          rw [h2', hp_at] at heq
          have hlt := hother_lt (i + (p - (i + l))) (by omega) (by omega)
          omega

lemma bb2_sqFree : SqFree (bb 2) :=
  sqFree_of_isSqFreeBool (by decide)

lemma bb_sqFree : ∀ n, 2 ≤ n → SqFree (bb n) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact bb2_sqFree
  | succ k ih =>
    set m := k + 2 with hm_def
    have hm : 2 ≤ m := by omega
    rw [show k + 1 + 2 = m + 1 by omega]
    intro i l hl1 hl2
    by_contra hcon
    push Not at hcon
    -- Decompose bb (m + 1) = B ++ [m+1] ++ R' ++ [m+1] ++ B ++ [m+1] ++ R'
    set B := bb m
    set Rn := R' (m + 1)
    set bl := B.length
    set rl := Rn.length
    have hrl : rl = 2 ^ (m + 1) - 1 := R'_length (m + 1)
    have hrpow : 8 ≤ 2 ^ (m + 1) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbl_gt : 2 * 2 ^ (m + 1) ≤ bl + 1 := by
      have h1 := b_length_gt_R_succ m hm
      have h2 := bb_length m
      have h3 := b_length_eq m
      have h4 : bl = (bb m).length := rfl
      omega
    have hw_eq : bb (m + 1) = B ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn := by
      simpa [B, Rn] using bb_succ hm
    set p1 := bl
    set p2 := bl + 1 + rl
    set p3 := bl + 1 + rl + 1 + bl
    have hlen : (bb (m + 1)).length = p3 + 1 + rl := by
      rw [hw_eq]; simp [p3, bl, rl]; omega
    rw [hlen] at hl2
    have hBlen : (bb m).length = bl := rfl
    have hRlen' : (R' (m + 1)).length = rl := rfl
    have hval_p1 : (bb (m + 1)).getD p1 0 = m + 1 := by
      have h : bb (m + 1) = B ++ (m + 1) :: (Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp [List.append_assoc]
      rw [h, getD_append_cons_eq (by simp [p1, bl])]
    have hval_p2 : (bb (m + 1)).getD p2 0 = m + 1 := by
      have h : bb (m + 1) = (B ++ [m + 1] ++ Rn) ++ (m + 1) :: (B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp [List.append_assoc]
      rw [h, getD_append_cons_eq (by simp [p2, bl, rl]; omega)]
    have hval_p3 : (bb (m + 1)).getD p3 0 = m + 1 := by
      have h : bb (m + 1) = (B ++ [m + 1] ++ Rn ++ [m + 1] ++ B) ++ (m + 1) :: Rn := by
        rw [hw_eq]; simp [List.append_assoc]
      rw [h, getD_append_cons_eq (by simp [p3, bl, rl]; omega)]
    have hseg0 : ∀ q < p1, (bb (m + 1)).getD q 0 = B.getD q 0 := by
      intro q hq
      have h : bb (m + 1) = B ++ ([m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp [List.append_assoc]
      rw [h, getD_append_left hq]
    have hseg1 : ∀ q, p1 + 1 ≤ q → q < p2 → (bb (m + 1)).getD q 0 = Rn.getD (q - (p1 + 1)) 0 := by
      intro q hq1 hq2
      have h : bb (m + 1) = (B ++ [m + 1]) ++ Rn ++ ([m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp [List.append_assoc]
      rw [h, getD_append_mid (by simp [p1, bl]; omega) (by simp [p1, p2, bl, rl]; omega)]
      congr 1; simp [p1, bl]
    have hseg2 : ∀ q, p2 + 1 ≤ q → q < p3 → (bb (m + 1)).getD q 0 = B.getD (q - (p2 + 1)) 0 := by
      intro q hq1 hq2
      have h : bb (m + 1) = (B ++ [m + 1] ++ Rn ++ [m + 1]) ++ B ++ ([m + 1] ++ Rn) := by
        rw [hw_eq]; simp [List.append_assoc]
      rw [h, getD_append_mid (by simp [p2, bl, rl]; omega) (by simp [p2, p3, bl, rl]; omega)]
      congr 1; simp [p2, bl, rl]; omega
    have hseg3 : ∀ q, p3 + 1 ≤ q → q < p3 + 1 + rl → (bb (m + 1)).getD q 0 = Rn.getD (q - (p3 + 1)) 0 := by
      intro q hq1 hq2
      have h : bb (m + 1) = (B ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1]) ++ Rn := hw_eq
      rw [h, getD_append_right (by simp [p3, bl, rl]; omega)]
      congr 1; simp [p3, bl, rl]; omega
    have hlt_other : ∀ q, q < p3 + 1 + rl → q ≠ p1 → q ≠ p2 → q ≠ p3 →
        (bb (m + 1)).getD q 0 < m + 1 := by
      intro q hq h1 h2 h3
      by_cases c0 : q < p1
      · rw [hseg0 q c0]; exact bb_mem_lt hm _ (getD_mem c0)
      · by_cases c1 : q < p2
        · rw [hseg1 q (by omega) c1]; exact R'_mem_lt (m + 1) _ (getD_mem (by omega))
        · by_cases c2 : q < p3
          · rw [hseg2 q (by omega) c2]; exact bb_mem_lt hm _ (getD_mem (by omega))
          · rw [hseg3 q (by omega) hq]; exact R'_mem_lt (m + 1) _ (getD_mem (by omega))
    have hmem_m1 : ∀ q, q < p3 + 1 + rl → ((bb (m + 1)).getD q 0 = m + 1 ↔ q = p1 ∨ q = p2 ∨ q = p3) := by
      intro q hq
      constructor
      · intro hqeq
        by_contra hne
        push Not at hne
        have := hlt_other q hq hne.1 hne.2.1 hne.2.2
        omega
      · rintro (rfl | rfl | rfl)
        · exact hval_p1
        · exact hval_p2
        · exact hval_p3
    have hshift_fwd : ∀ q, i ≤ q → q < i + l → (q = p1 ∨ q = p2 ∨ q = p3) →
        (q + l = p1 ∨ q + l = p2 ∨ q + l = p3) := by
      intro q hq1 hq2 hqp
      have heq := hcon (q - i) (by omega)
      have h1 : i + (q - i) = q := by omega
      have h2 : i + l + (q - i) = q + l := by omega
      rw [h1, h2] at heq
      rw [← hmem_m1 (q + l) (by omega), ← heq, hmem_m1 q (by omega)]
      exact hqp
    have hshift_bwd : ∀ q, i + l ≤ q → q < i + 2 * l → (q = p1 ∨ q = p2 ∨ q = p3) →
        (q - l = p1 ∨ q - l = p2 ∨ q - l = p3) := by
      intro q hq1 hq2 hqp
      have heq := hcon (q - (i + l)) (by omega)
      have h1 : i + (q - (i + l)) = q - l := by omega
      have h2 : i + l + (q - (i + l)) = q := by omega
      rw [h1, h2] at heq
      rw [← hmem_m1 (q - l) (by omega), heq, hmem_m1 q (by omega)]
      exact hqp
    -- Case split on whether any of p1, p2, p3 lies in [i, i + 2*l)
    by_cases hp1 : i ≤ p1 ∧ p1 < i + 2 * l
    · -- p1 is in [i, i + 2*l). Cannot be in [i+l, i+2*l) since p1 - l < p1
      have hp1_l : p1 < i + l := by
        by_contra hge
        have := hshift_bwd p1 (by omega) hp1.2 (Or.inl rfl)
        omega
      have hp1_s := hshift_fwd p1 hp1.1 hp1_l (Or.inl rfl)
      rcases hp1_s with h | h | h
      · omega
      · -- p1 + l = p2, so l = rl + 1 = 2^(m+1)
        have hl_eq : l = 2 ^ (m + 1) := by omega
        -- Mismatch on left (j = 2^(m+1) - 7 before p1/p2) or right (7 after p1/p2)
        by_cases hd : 2 ^ (m + 1) - 7 ≤ p1 - i
        · -- Compare q1 = p1 - (2^(m+1) - 7) and q2 = p2 - (2^(m+1) - 7)
          set q1 := p1 - (2 ^ (m + 1) - 7)
          have hq1_eq := hcon (q1 - i) (by omega)
          have ha1 : i + (q1 - i) = q1 := by omega
          have ha2 : i + l + (q1 - i) = p2 - (2 ^ (m + 1) - 7) := by omega
          rw [ha1, ha2] at hq1_eq
          rw [hseg0 q1 (by omega), hseg1 (p2 - (2 ^ (m + 1) - 7)) (by omega) (by omega)] at hq1_eq
          have hR6 : p2 - (2 ^ (m + 1) - 7) - (p1 + 1) = 6 := by omega
          rw [hR6, R'_getD_6 (by omega)] at hq1_eq
          -- B.getD q1 0 = (b' m).getD ((b' m).length - (2^(m+1) - 7)) 0 = 1
          have hB1 : B.getD q1 0 = 1 := by
            have hBm : B = (b' m ++ [m]) ++ b' m := by simp [B, bb]
            rw [hBm, getD_append_right (by
              have := b_length_gt_R_succ m hm
              rw [b_length_eq] at this
              simp [q1, p1, bl, B, bb]; omega)]
            have hidx : q1 - (b' m ++ [m]).length = (b' m).length - (2 ^ (m + 1) - 7) := by
              simp [q1, p1, bl, B, bb]; omega
            rw [hidx]
            have hm1 := b'_R'_mismatch (m + 1) (by omega)
            simpa using hm1
          omega
        · -- Otherwise k >= 7, compare p1 + 7 and p2 + 7
          set q1 := p1 + 7
          have hq1_eq := hcon (q1 - i) (by omega)
          have ha1 : i + (q1 - i) = p1 + 7 := by omega
          have ha2 : i + l + (q1 - i) = p2 + 7 := by omega
          rw [ha1, ha2] at hq1_eq
          rw [hseg1 (p1 + 7) (by omega) (by omega), hseg2 (p2 + 7) (by omega) (by omega)] at hq1_eq
          have hR6 : p1 + 7 - (p1 + 1) = 6 := by omega
          have hB6 : p2 + 7 - (p2 + 1) = 6 := by omega
          rw [hR6, hB6, R'_getD_6 (by omega)] at hq1_eq
          have hB6v : B.getD 6 0 = 2 := by
            have hbl6 : 6 < (b' m).length := by
              have := b_length_gt_R_succ m hm; rw [b_length_eq] at this; omega
            rw [show B = b' m ++ ([m] ++ b' m) by simp [B, bb], getD_append_left hbl6]
            exact b'_getD_6 hm
          omega
      · -- p1 + l = p3: then p2 is in [i, i+l), so p2 + l must be in {p1, p2, p3}, impossible!
        have hp2_s := hshift_fwd p2 (by omega) (by omega) (Or.inr (Or.inl rfl))
        omega
    · by_cases hp2 : i ≤ p2 ∧ p2 < i + 2 * l
      · -- p1 < i (since p1 ∉ [i, i+2l) and p1 < p2 < i+2l)
        have hp1_lt : p1 < i := by omega
        have hp2_l : p2 < i + l := by
          by_contra hge
          have := hshift_bwd p2 (by omega) hp2.2 (Or.inr (Or.inl rfl))
          omega
        have hp2_s := hshift_fwd p2 hp2.1 hp2_l (Or.inr (Or.inl rfl))
        rcases hp2_s with h | h | h
        · omega
        · omega
        · -- p2 + l = p3, so l = bl + 1, but i > p1 and i + 2l <= p3 + 1 + rl -> l < 2 * 2^(m+1) <= bl + 1
          omega
      · by_cases hp3 : i ≤ p3 ∧ p3 < i + 2 * l
        · -- Neither p1 nor p2 in [i, i+2l), so p3 is the ONLY one -> impossible!
          by_cases h3l : p3 < i + l
          · have := hshift_fwd p3 hp3.1 h3l (Or.inr (Or.inr rfl)); omega
          · have := hshift_bwd p3 (by omega) hp3.2 (Or.inr (Or.inr rfl)); omega
        · -- NONE of p1, p2, p3 in [i, i + 2*l): square lies in one of the 4 segments!
          by_cases c0 : i + 2 * l ≤ p1
          · obtain ⟨j, hjl, hne⟩ := ih i l hl1 c0
            have heq := hcon j hjl
            rw [hseg0 (i + j) (by omega), hseg0 (i + l + j) (by omega)] at heq
            exact hne heq
          · by_cases c1 : i + 2 * l ≤ p2
            · have hi1 : p1 + 1 ≤ i := by omega
              obtain ⟨j, hjl, hne⟩ := R'_sqFree (m + 1) (i - (p1 + 1)) l hl1 (by omega)
              have heq := hcon j hjl
              rw [hseg1 (i + j) (by omega) (by omega), hseg1 (i + l + j) (by omega) (by omega)] at heq
              have e1 : i + j - (p1 + 1) = i - (p1 + 1) + j := by omega
              have e2 : i + l + j - (p1 + 1) = i - (p1 + 1) + l + j := by omega
              rw [e1, e2] at heq
              exact hne heq
            · by_cases c2 : i + 2 * l ≤ p3
              · have hi2 : p2 + 1 ≤ i := by omega
                obtain ⟨j, hjl, hne⟩ := ih (i - (p2 + 1)) l hl1 (by omega)
                have heq := hcon j hjl
                rw [hseg2 (i + j) (by omega) (by omega), hseg2 (i + l + j) (by omega) (by omega)] at heq
                have e1 : i + j - (p2 + 1) = i - (p2 + 1) + j := by omega
                have e2 : i + l + j - (p2 + 1) = i - (p2 + 1) + l + j := by omega
                rw [e1, e2] at heq
                exact hne heq
              · have hi3 : p3 + 1 ≤ i := by omega
                obtain ⟨j, hjl, hne⟩ := R'_sqFree (m + 1) (i - (p3 + 1)) l hl1 (by omega)
                have heq := hcon j hjl
                rw [hseg3 (i + j) (by omega) (by omega), hseg3 (i + l + j) (by omega) (by omega)] at heq
                have e1 : i + j - (p3 + 1) = i - (p3 + 1) + j := by omega
                have e2 : i + l + j - (p3 + 1) = i - (p3 + 1) + l + j := by omega
                rw [e1, e2] at heq
                exact hne heq

set_option maxRecDepth 10000 in
lemma two_cc3_sqFree : SqFree (2 :: cc 3) :=
  sqFree_of_isSqFreeBool rfl

set_option maxHeartbeats 800000 in
lemma two_cc_sqFree : ∀ n, 3 ≤ n → SqFree (2 :: cc n) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact two_cc3_sqFree
  | succ k ih =>
    set m := k + 3 with hm_def
    have hm : 3 ≤ m := by omega
    have hm2 : 2 ≤ m := by omega
    rw [show k + 1 + 3 = m + 1 by omega]
    intro i l hl1 hl2
    by_contra hcon
    push Not at hcon
    set C0 := 2 :: cc m
    set C1 := cc m
    set B := bb m
    set Rn := R' (m + 1)
    set c0l := C0.length
    set cl := C1.length
    set bl := B.length
    set rl := Rn.length
    have hc0l : c0l = cl + 1 := by simp [c0l, cl, C0, C1]
    have hrl : rl = 2 ^ (m + 1) - 1 := R'_length (m + 1)
    have hrpow : 16 ≤ 2 ^ (m + 1) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbl_gt : 2 * 2 ^ (m + 1) < bl + 1 := by
      have h1 := b_length_gt_R_succ m hm2
      have h2 := bb_length m
      have h3 := b_length_eq m
      have h4 : bl = (bb m).length := rfl
      omega
    have hcl_gt : 2 * (bl + 1) < cl + 1 := by
      have h1 := c_length_gt_two_b m hm
      have h2 := cc_length m
      have h3 := bb_length m
      have h4 := c_length_eq m
      have h5 := b_length_eq m
      have h6 : bl = (bb m).length := rfl
      have h7 : cl = (cc m).length := rfl
      omega
    have hw_eq : 2 :: cc (m + 1) =
        C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++
        C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn := by
      simp only [cc, c'_succ hm, b'_succ hm2, C0, C1, B, Rn, List.cons_append, List.append_assoc]
    -- The 7 positions of (m + 1)
    set p1 := c0l
    set p2 := p1 + 1 + rl
    set p3 := p2 + 1 + bl
    set p4 := p3 + 1 + rl
    set p5 := p4 + 1 + cl
    set p6 := p5 + 1 + rl
    set p7 := p6 + 1 + bl
    have hlen : (2 :: cc (m + 1)).length = p7 + 1 + rl := by
      rw [hw_eq]; simp [p7, p6, p5, p4, p3, p2, p1, c0l, cl, bl, rl]; omega
    rw [hlen] at hl2
    have hC0len' : (2 :: cc m).length = c0l := rfl
    have hC1len' : (cc m).length = cl := rfl
    have hBlen' : (bb m).length = bl := rfl
    have hRlen' : (R' (m + 1)).length = rl := rfl
    have hseg0 : ∀ q < p1, (2 :: cc (m + 1)).getD q 0 = C0.getD q 0 := by
      intro q hq
      have h : 2 :: cc (m + 1) = C0 ++ ([m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++
          C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_left hq]
    have hval1 : (2 :: cc (m + 1)).getD p1 0 = m + 1 := by
      have h : 2 :: cc (m + 1) = C0 ++ [m + 1] ++ (Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++
          C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_singleton (by simp only [p1, c0l])]
    have hseg1 : ∀ q, p1 + 1 ≤ q → q < p2 → (2 :: cc (m + 1)).getD q 0 = Rn.getD (q - (p1 + 1)) 0 := by
      intro q h1 h2
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1]) ++ Rn ++ ([m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++
          C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_mid (by simp only [p1, c0l, List.length_append, List.length_singleton]; omega)
        (by simp only [p1, p2, c0l, rl, List.length_append, List.length_singleton]; omega)]
      exact congrArg (fun k => Rn.getD k 0) (by simp only [p1, c0l, List.length_append, List.length_singleton])
    have hval2 : (2 :: cc (m + 1)).getD p2 0 = m + 1 := by
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn) ++ [m + 1] ++ (B ++ [m + 1] ++ Rn ++ [m + 1] ++
          C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_singleton (by simp only [p2, p1, c0l, rl, List.length_append, List.length_singleton])]
    have hseg2 : ∀ q, p2 + 1 ≤ q → q < p3 → (2 :: cc (m + 1)).getD q 0 = B.getD (q - (p2 + 1)) 0 := by
      intro q h1 h2
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1]) ++ B ++ ([m + 1] ++ Rn ++ [m + 1] ++
          C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_mid (by simp only [p2, p1, c0l, rl, List.length_append, List.length_singleton]; omega)
        (by simp only [p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton]; omega)]
      exact congrArg (fun k => B.getD k 0) (by simp only [p2, p1, c0l, rl, List.length_append, List.length_singleton])
    have hval3 : (2 :: cc (m + 1)).getD p3 0 = m + 1 := by
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B) ++ [m + 1] ++ (Rn ++ [m + 1] ++
          C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_singleton (by simp only [p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton])]
    have hseg3 : ∀ q, p3 + 1 ≤ q → q < p4 → (2 :: cc (m + 1)).getD q 0 = Rn.getD (q - (p3 + 1)) 0 := by
      intro q h1 h2
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1]) ++ Rn ++ ([m + 1] ++
          C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_mid (by simp only [p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton]; omega)
        (by simp only [p4, p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton]; omega)]
      exact congrArg (fun k => Rn.getD k 0) (by simp only [p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton])
    have hval4 : (2 :: cc (m + 1)).getD p4 0 = m + 1 := by
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) ++ [m + 1] ++
          (C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_singleton (by simp only [p4, p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton])]
    have hseg4 : ∀ q, p4 + 1 ≤ q → q < p5 → (2 :: cc (m + 1)).getD q 0 = C1.getD (q - (p4 + 1)) 0 := by
      intro q h1 h2
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1]) ++ C1 ++
          ([m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_mid (by simp only [p4, p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton]; omega)
        (by simp only [p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton]; omega)]
      exact congrArg (fun k => C1.getD k 0) (by simp only [p4, p3, p2, p1, c0l, rl, bl, List.length_append, List.length_singleton])
    have hval5 : (2 :: cc (m + 1)).getD p5 0 = m + 1 := by
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++ C1) ++
          [m + 1] ++ (Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_singleton (by simp only [p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton])]
    have hseg5 : ∀ q, p5 + 1 ≤ q → q < p6 → (2 :: cc (m + 1)).getD q 0 = Rn.getD (q - (p5 + 1)) 0 := by
      intro q h1 h2
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++ C1 ++ [m + 1]) ++
          Rn ++ ([m + 1] ++ B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_mid (by simp only [p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton]; omega)
        (by simp only [p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton]; omega)]
      exact congrArg (fun k => Rn.getD k 0) (by simp only [p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton])
    have hval6 : (2 :: cc (m + 1)).getD p6 0 = m + 1 := by
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++ C1 ++ [m + 1] ++ Rn) ++
          [m + 1] ++ (B ++ [m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_singleton (by simp only [p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton])]
    have hseg6 : ∀ q, p6 + 1 ≤ q → q < p7 → (2 :: cc (m + 1)).getD q 0 = B.getD (q - (p6 + 1)) 0 := by
      intro q h1 h2
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++ C1 ++ [m + 1] ++ Rn ++ [m + 1]) ++
          B ++ ([m + 1] ++ Rn) := by
        rw [hw_eq]; simp only [List.append_assoc]
      rw [h, getD_append_mid (by simp only [p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton]; omega)
        (by simp only [p7, p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton]; omega)]
      exact congrArg (fun k => B.getD k 0) (by simp only [p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton])
    have hval7 : (2 :: cc (m + 1)).getD p7 0 = m + 1 := by
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++ C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B) ++
          [m + 1] ++ Rn := hw_eq
      rw [h, getD_append_singleton (by simp only [p7, p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton])]
    have hseg7 : ∀ q, p7 + 1 ≤ q → q < p7 + 1 + rl → (2 :: cc (m + 1)).getD q 0 = Rn.getD (q - (p7 + 1)) 0 := by
      intro q h1 h2
      have h : 2 :: cc (m + 1) = (C0 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1] ++ Rn ++ [m + 1] ++ C1 ++ [m + 1] ++ Rn ++ [m + 1] ++ B ++ [m + 1]) ++ Rn := hw_eq
      rw [h, getD_append_right (by simp only [p7, p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton]; omega)]
      exact congrArg (fun k => Rn.getD k 0) (by simp only [p7, p6, p5, p4, p3, p2, p1, c0l, rl, bl, cl, List.length_append, List.length_singleton])
    -- Characterization of positions equal to m+1
    have hmem_m1 : ∀ q, q < p7 + 1 + rl →
        ((2 :: cc (m + 1)).getD q 0 = m + 1 ↔
          q = p1 ∨ q = p2 ∨ q = p3 ∨ q = p4 ∨ q = p5 ∨ q = p6 ∨ q = p7) := by
      intro q hq
      constructor
      · intro hqeq
        by_contra hne
        push Not at hne
        rcases hne with ⟨h1, h2, h3, h4, h5, h6, h7⟩
        have hlt : (2 :: cc (m + 1)).getD q 0 < m + 1 := by
          by_cases c0 : q < p1
          · rw [hseg0 q c0]; exact two_cc_mem_lt hm _ (getD_mem c0)
          · by_cases c1 : q < p2
            · rw [hseg1 q (by omega) c1]; exact R'_mem_lt (m + 1) _ (getD_mem (by omega))
            · by_cases c2 : q < p3
              · rw [hseg2 q (by omega) c2]; exact bb_mem_lt hm2 _ (getD_mem (by omega))
              · by_cases c3 : q < p4
                · rw [hseg3 q (by omega) c3]; exact R'_mem_lt (m + 1) _ (getD_mem (by omega))
                · by_cases c4 : q < p5
                  · rw [hseg4 q (by omega) c4]; exact cc_mem_lt hm _ (getD_mem (by omega))
                  · by_cases c5 : q < p6
                    · rw [hseg5 q (by omega) c5]; exact R'_mem_lt (m + 1) _ (getD_mem (by omega))
                    · by_cases c6 : q < p7
                      · rw [hseg6 q (by omega) c6]; exact bb_mem_lt hm2 _ (getD_mem (by omega))
                      · rw [hseg7 q (by omega) hq]; exact R'_mem_lt (m + 1) _ (getD_mem (by omega))
        omega
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hval1
        · exact hval2
        · exact hval3
        · exact hval4
        · exact hval5
        · exact hval6
        · exact hval7
    have hshift_fwd : ∀ q, i ≤ q → q < i + l →
        (q = p1 ∨ q = p2 ∨ q = p3 ∨ q = p4 ∨ q = p5 ∨ q = p6 ∨ q = p7) →
        (q + l = p1 ∨ q + l = p2 ∨ q + l = p3 ∨ q + l = p4 ∨ q + l = p5 ∨ q + l = p6 ∨ q + l = p7) := by
      intro q hq1 hq2 hqp
      have heq := hcon (q - i) (by omega)
      have h1 : i + (q - i) = q := by omega
      have h2 : i + l + (q - i) = q + l := by omega
      rw [h1, h2] at heq
      rw [← hmem_m1 (q + l) (by omega), ← heq, hmem_m1 q (by omega)]
      exact hqp
    have hshift_bwd : ∀ q, i + l ≤ q → q < i + 2 * l →
        (q = p1 ∨ q = p2 ∨ q = p3 ∨ q = p4 ∨ q = p5 ∨ q = p6 ∨ q = p7) →
        (q - l = p1 ∨ q - l = p2 ∨ q - l = p3 ∨ q - l = p4 ∨ q - l = p5 ∨ q - l = p6 ∨ q - l = p7) := by
      intro q hq1 hq2 hqp
      have heq := hcon (q - (i + l)) (by omega)
      have h1 : i + (q - (i + l)) = q - l := by omega
      have h2 : i + l + (q - (i + l)) = q := by omega
      rw [h1, h2] at heq
      rw [← hmem_m1 (q - l) (by omega), heq, hmem_m1 q (by omega)]
      exact hqp
    -- Reusable helpers for the exact mismatch bounds
    have hC0_end_R : C0.getD (p1 - (2 ^ (m + 1) - 7)) 0 = 1 := by
      obtain ⟨pref, hpref⟩ := b'_suffix_c' m hm
      have hC0_eq : C0 = (2 :: c' m ++ [m] ++ pref) ++ b' m := by
        have hmid : 2 :: (c' m ++ [m] ++ (pref ++ b' m)) = 2 :: (c' m ++ [m] ++ c' m) := by rw [← hpref]
        calc C0 = 2 :: (c' m ++ [m] ++ c' m) := rfl
          _ = 2 :: (c' m ++ [m] ++ (pref ++ b' m)) := hmid.symm
          _ = (2 :: c' m ++ [m] ++ pref) ++ b' m := by simp [List.append_assoc]
      have hbl_lt : 2 ^ (m + 1) - 7 ≤ (b' m).length := by
        have := b_length_gt_R_succ m hm2; rw [b_length_eq] at this; omega
      have hC0_len : C0.length = (2 :: c' m ++ [m] ++ pref).length + (b' m).length := by
        rw [hC0_eq, List.length_append]
      rw [hC0_eq, getD_append_right (by omega)]
      have hidx : p1 - (2 ^ (m + 1) - 7) - (2 :: c' m ++ [m] ++ pref).length =
          (b' m).length - (2 ^ (m + 1) - 7) := by omega
      rw [hidx]
      have hm1 := b'_R'_mismatch (m + 1) (by omega)
      simpa using hm1
    have hC1_end_R : C1.getD (cl - (2 ^ (m + 1) - 7)) 0 = 1 := by
      obtain ⟨pref, hpref⟩ := b'_suffix_c' m hm
      have hC1_eq : C1 = (c' m ++ [m] ++ pref) ++ b' m := by
        have hmid : c' m ++ [m] ++ (pref ++ b' m) = c' m ++ [m] ++ c' m := by rw [← hpref]
        calc C1 = c' m ++ [m] ++ c' m := rfl
          _ = c' m ++ [m] ++ (pref ++ b' m) := hmid.symm
          _ = (c' m ++ [m] ++ pref) ++ b' m := by simp [List.append_assoc]
      have hbl_lt : 2 ^ (m + 1) - 7 ≤ (b' m).length := by
        have := b_length_gt_R_succ m hm2; rw [b_length_eq] at this; omega
      have hC1_len : C1.length = (c' m ++ [m] ++ pref).length + (b' m).length := by
        rw [hC1_eq, List.length_append]
      rw [hC1_eq, getD_append_right (by omega)]
      have hidx : cl - (2 ^ (m + 1) - 7) - (c' m ++ [m] ++ pref).length =
          (b' m).length - (2 ^ (m + 1) - 7) := by omega
      rw [hidx]
      have hm1 := b'_R'_mismatch (m + 1) (by omega)
      simpa using hm1
    have hB_end_R : B.getD (bl - (2 ^ (m + 1) - 7)) 0 = 1 := by
      have hBm : B = (b' m ++ [m]) ++ b' m := by simp [B, bb]
      have hbl_lt : 2 ^ (m + 1) - 7 ≤ (b' m).length := by
        have := b_length_gt_R_succ m hm2; rw [b_length_eq] at this; omega
      have hB_len : B.length = (b' m ++ [m]).length + (b' m).length := by
        rw [hBm, List.length_append]
      rw [hBm, getD_append_right (by omega)]
      have hidx : bl - (2 ^ (m + 1) - 7) - (b' m ++ [m]).length =
          (b' m).length - (2 ^ (m + 1) - 7) := by omega
      rw [hidx]
      have hm1 := b'_R'_mismatch (m + 1) (by omega)
      simpa using hm1
    have hB_6 : B.getD 6 0 = 2 := by
      have hbl6 : 6 < (b' m).length := by
        have := b_length_gt_R_succ m hm2; rw [b_length_eq] at this; omega
      rw [show B = b' m ++ ([m] ++ b' m) by simp [B, bb], getD_append_left hbl6]
      exact b'_getD_6 hm2
    have hC1_6 : C1.getD 6 0 = 2 := by
      have hcl6 : 6 < (c' m).length := by
        have := c_length_gt_two_b m hm; have := b_length_gt_R_succ m hm2
        rw [c_length_eq] at *; omega
      rw [show C1 = c' m ++ ([m] ++ c' m) by simp [C1, cc], getD_append_left hcl6]
      exact c'_getD_6 hm
    have hB_24 : B.getD 24 0 = 1 := by
      have hbl24 : 24 < (b' m).length := by have := b'_length_ge_25 hm; omega
      rw [show B = b' m ++ ([m] ++ b' m) by simp [B, bb], getD_append_left hbl24]
      exact b'_getD_24 hm
    have hC1_24 : C1.getD 24 0 = 2 := by
      have hcl24 : 24 < (c' m).length := by
        have := c_length_gt_two_b m hm; have := b_length_gt_R_succ m hm2
        rw [c_length_eq] at *; omega
      rw [show C1 = c' m ++ ([m] ++ c' m) by simp [C1, cc], getD_append_left hcl24]
      exact c'_getD_24 hm
    have hC0_end_B : C0.getD (p1 - (bl + 1 - 25)) 0 = 2 := by
      have hC0_eq : C0 = (2 :: c' m ++ [m]) ++ c' m := by
        simp [C0, cc, List.cons_append, List.append_assoc]
      have hcl_lt : bl + 1 - 25 ≤ (c' m).length := by
        have := c_length_gt_two_b m hm
        rw [cc_length, bb_length, c_length_eq, b_length_eq] at *
        omega
      have hC0_len : C0.length = (2 :: c' m ++ [m]).length + (c' m).length := by
        rw [hC0_eq, List.length_append]
      rw [hC0_eq, getD_append_right (by omega)]
      have hbl_eq : bl + 1 = 2 * (b m).length := by
        simp [bl, B, bb_length, b_length_eq]; omega
      have hidx : p1 - (bl + 1 - 25) - (2 :: c' m ++ [m]).length =
          (c' m).length - (2 * (b m).length - 25) := by omega
      rw [hidx]
      exact c'_bb_mismatch m hm
    -- Case split on the smallest p_a in [i, i + 2*l)
    by_cases hp1 : i ≤ p1 ∧ p1 < i + 2 * l
    · have hp1_l : p1 < i + l := by
        by_contra hge
        have := hshift_bwd p1 (by omega) hp1.2 (Or.inl rfl); omega
      have hp1_s := hshift_fwd p1 hp1.1 hp1_l (Or.inl rfl)
      rcases hp1_s with h | h | h | h | h | h | h
      · omega
      · -- (p1, p2): l = rl + 1 = 2^(m+1)
        have hl_eq : l = 2 ^ (m + 1) := by omega
        by_cases hd : 2 ^ (m + 1) - 7 ≤ p1 - i
        · set q1 := p1 - (2 ^ (m + 1) - 7)
          have hq := hcon (q1 - i) (by omega)
          have ha1 : i + (q1 - i) = q1 := by omega
          have ha2 : i + l + (q1 - i) = p2 - (2 ^ (m + 1) - 7) := by omega
          rw [ha1, ha2, hseg0 q1 (by omega), hseg1 (p2 - (2 ^ (m + 1) - 7)) (by omega) (by omega)] at hq
          have hR6 : p2 - (2 ^ (m + 1) - 7) - (p1 + 1) = 6 := by omega
          rw [hR6, R'_getD_6 (by omega), hC0_end_R] at hq
          omega
        · set q1 := p1 + 7
          have hq := hcon (q1 - i) (by omega)
          have ha1 : i + (q1 - i) = p1 + 7 := by omega
          have ha2 : i + l + (q1 - i) = p2 + 7 := by omega
          rw [ha1, ha2, hseg1 (p1 + 7) (by omega) (by omega), hseg2 (p2 + 7) (by omega) (by omega)] at hq
          have hR6 : p1 + 7 - (p1 + 1) = 6 := by omega
          have hB6' : p2 + 7 - (p2 + 1) = 6 := by omega
          rw [hR6, hB6', R'_getD_6 (by omega), hB_6] at hq
          omega
      · -- (p1, p3): l = rl + 1 + bl + 1; also p2 < i + l (else p2 - l < p1, impossible!)
        have hp2_l : p2 < i + l := by
          by_contra hge
          have := hshift_bwd p2 (by omega) (by omega) (Or.inr (Or.inl rfl)); omega
        -- Check mismatch at left (bl + 1 - 25 before p1/p3) or right (25 after p2/p4)
        by_cases hd : bl + 1 - 25 ≤ p1 - i
        · set q1 := p1 - (bl + 1 - 25)
          have hq := hcon (q1 - i) (by omega)
          have ha1 : i + (q1 - i) = q1 := by omega
          have ha2 : i + l + (q1 - i) = p3 - (bl + 1 - 25) := by omega
          rw [ha1, ha2, hseg0 q1 (by omega), hseg2 (p3 - (bl + 1 - 25)) (by omega) (by omega)] at hq
          have hB24' : p3 - (bl + 1 - 25) - (p2 + 1) = 24 := by omega
          rw [hB24', hB_24, hC0_end_B] at hq
          omega
        · -- Otherwise (i + l - 1) - p2 >= 25, so p2 + 25 < i + l
          set q1 := p2 + 25
          have hq := hcon (q1 - i) (by omega)
          have ha1 : i + (q1 - i) = p2 + 25 := by omega
          have ha2 : i + l + (q1 - i) = p4 + 25 := by omega
          rw [ha1, ha2, hseg2 (p2 + 25) (by omega) (by omega), hseg4 (p4 + 25) (by omega) (by omega)] at hq
          have hB24' : p2 + 25 - (p2 + 1) = 24 := by omega
          have hC24' : p4 + 25 - (p4 + 1) = 24 := by omega
          rw [hB24', hC24', hB_24, hC1_24] at hq
          omega
      · -- (p1, p4): p2 in [i, i+l) -> p2 + l in S, impossible (between p4 and p5)
        have hp2_l : p2 < i + l := by
          by_contra hge
          have := hshift_bwd p2 (by omega) (by omega) (Or.inr (Or.inl rfl)); omega
        have := hshift_fwd p2 (by omega) hp2_l (Or.inr (Or.inl rfl)); omega
      · -- (p1, p5): p2 in [i, i+l) -> p2 + l = p6, p3 in [i, i+l) -> p3 + l = p7, p4 in [i, i+l) -> p4 + l > p7!
        have hp4_l : p4 < i + l := by
          by_contra hge
          have := hshift_bwd p4 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
        have := hshift_fwd p4 (by omega) hp4_l (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
      · -- (p1, p6): p3 in [i, i+l) -> p3 + l > p7!
        have hp3_l : p3 < i + l := by
          by_contra hge
          have := hshift_bwd p3 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))); omega
        have := hshift_fwd p3 (by omega) hp3_l (Or.inr (Or.inr (Or.inl rfl))); omega
      · -- (p1, p7): p2 in [i, i+l) -> p2 + l > p7!
        have hp2_l : p2 < i + l := by
          by_contra hge
          have := hshift_bwd p2 (by omega) (by omega) (Or.inr (Or.inl rfl)); omega
        have := hshift_fwd p2 (by omega) hp2_l (Or.inr (Or.inl rfl)); omega
    · by_cases hp2 : i ≤ p2 ∧ p2 < i + 2 * l
      · have hp1_lt : p1 < i := by omega
        have hp2_l : p2 < i + l := by
          by_contra hge
          have := hshift_bwd p2 (by omega) hp2.2 (Or.inr (Or.inl rfl)); omega
        have hp2_s := hshift_fwd p2 hp2.1 hp2_l (Or.inr (Or.inl rfl))
        rcases hp2_s with h | h | h | h | h | h | h
        · omega
        · omega
        · -- (p2, p3): l = bl + 1; p1 < i and p4 >= i + 2l -> impossible!
          have hp4_ge : i + 2 * l ≤ p4 := by
            by_contra hlt
            have := hshift_bwd p4 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
          omega
        · -- (p2, p4): p3 in [i, i+l) -> p3 + l in S, impossible (gap B vs gap C)
          have hp3_l : p3 < i + l := by
            by_contra hge
            have := hshift_bwd p3 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))); omega
          have := hshift_fwd p3 (by omega) hp3_l (Or.inr (Or.inr (Or.inl rfl))); omega
        · -- (p2, p5): p3 in [i, i+l) -> p3 + l in S, impossible (gap B vs gap r)
          have hp3_l : p3 < i + l := by
            by_contra hge
            have := hshift_bwd p3 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))); omega
          have := hshift_fwd p3 (by omega) hp3_l (Or.inr (Or.inr (Or.inl rfl))); omega
        · -- (p2, p6): p4 in [i, i+l) -> p4 + l > p7!
          have hp4_l : p4 < i + l := by
            by_contra hge
            have := hshift_bwd p4 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
          have := hshift_fwd p4 (by omega) hp4_l (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
        · -- (p2, p7): p3 in [i, i+l) -> p3 + l > p7!
          have hp3_l : p3 < i + l := by
            by_contra hge
            have := hshift_bwd p3 (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))); omega
          have := hshift_fwd p3 (by omega) hp3_l (Or.inr (Or.inr (Or.inl rfl))); omega
      · by_cases hp3 : i ≤ p3 ∧ p3 < i + 2 * l
        · have hp2_lt : p2 < i := by omega
          have hp3_l : p3 < i + l := by
            by_contra hge
            have := hshift_bwd p3 (by omega) hp3.2 (Or.inr (Or.inr (Or.inl rfl))); omega
          have hp3_s := hshift_fwd p3 hp3.1 hp3_l (Or.inr (Or.inr (Or.inl rfl)))
          rcases hp3_s with h | h | h | h | h | h | h
          · omega
          · omega
          · omega
          · -- (p3, p4): l = rl + 1 = 2^(m+1)
            have hl_eq : l = 2 ^ (m + 1) := by omega
            by_cases hd : 2 ^ (m + 1) - 7 ≤ p3 - i
            · set q1 := p3 - (2 ^ (m + 1) - 7)
              have hq := hcon (q1 - i) (by omega)
              have ha1 : i + (q1 - i) = q1 := by omega
              have ha2 : i + l + (q1 - i) = p4 - (2 ^ (m + 1) - 7) := by omega
              rw [ha1, ha2, hseg2 q1 (by omega) (by omega), hseg3 (p4 - (2 ^ (m + 1) - 7)) (by omega) (by omega)] at hq
              have hR6 : p4 - (2 ^ (m + 1) - 7) - (p3 + 1) = 6 := by omega
              have hBidx : q1 - (p2 + 1) = bl - (2 ^ (m + 1) - 7) := by omega
              rw [hR6, hBidx, R'_getD_6 (by omega), hB_end_R] at hq
              omega
            · set q1 := p3 + 7
              have hq := hcon (q1 - i) (by omega)
              have ha1 : i + (q1 - i) = p3 + 7 := by omega
              have ha2 : i + l + (q1 - i) = p4 + 7 := by omega
              rw [ha1, ha2, hseg3 (p3 + 7) (by omega) (by omega), hseg4 (p4 + 7) (by omega) (by omega)] at hq
              have hR6 : p3 + 7 - (p3 + 1) = 6 := by omega
              have hC6' : p4 + 7 - (p4 + 1) = 6 := by omega
              rw [hR6, hC6', R'_getD_6 (by omega), hC1_6] at hq
              omega
          · -- (p3, p5): l = rl + 1 + cl + 1; p2 < i and p7 >= i + 2l -> impossible!
            have hp7_ge : i + 2 * l ≤ p7 := by
              by_contra hlt
              have := hshift_bwd p7 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))); omega
            omega
          · -- (p3, p6): p4 in [i, i+l) -> p4 + l in S, impossible (p4 + l = p7? No, gap C+r vs B+r)
            have hp4_l : p4 < i + l := by
              by_contra hge
              have := hshift_bwd p4 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
            have := hshift_fwd p4 (by omega) hp4_l (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
          · -- (p3, p7): p4 in [i, i+l) -> p4 + l > p7!
            have hp4_l : p4 < i + l := by
              by_contra hge
              have := hshift_bwd p4 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
            have := hshift_fwd p4 (by omega) hp4_l (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
        · by_cases hp4 : i ≤ p4 ∧ p4 < i + 2 * l
          · have hp3_lt : p3 < i := by omega
            have hp4_l : p4 < i + l := by
              by_contra hge
              have := hshift_bwd p4 (by omega) hp4.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); omega
            have hp4_s := hshift_fwd p4 hp4.1 hp4_l (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            rcases hp4_s with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · omega
            · -- (p4, p5): l = cl + 1; p3 < i and p6 >= i + 2l -> impossible!
              have hp6_ge : i + 2 * l ≤ p6 := by
                by_contra hlt
                have := hshift_bwd p6 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))); omega
              omega
            · -- (p4, p6): p5 in [i, i+l) -> p5 + l > p7 (gap r vs B)!
              have hp5_l : p5 < i + l := by
                by_contra hge
                have := hshift_bwd p5 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); omega
              have := hshift_fwd p5 (by omega) hp5_l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); omega
            · -- (p4, p7): p5 in [i, i+l) -> p5 + l > p7!
              have hp5_l : p5 < i + l := by
                by_contra hge
                have := hshift_bwd p5 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); omega
              have := hshift_fwd p5 (by omega) hp5_l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); omega
          · by_cases hp5 : i ≤ p5 ∧ p5 < i + 2 * l
            · have hp4_lt : p4 < i := by omega
              have hp5_l : p5 < i + l := by
                by_contra hge
                have := hshift_bwd p5 (by omega) hp5.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))); omega
              have hp5_s := hshift_fwd p5 hp5.1 hp5_l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              rcases hp5_s with h | h | h | h | h | h | h
              · omega
              · omega
              · omega
              · omega
              · omega
              · -- (p5, p6): l = rl + 1 = 2^(m+1)
                have hl_eq : l = 2 ^ (m + 1) := by omega
                by_cases hd : 2 ^ (m + 1) - 7 ≤ p5 - i
                · set q1 := p5 - (2 ^ (m + 1) - 7)
                  have hq := hcon (q1 - i) (by omega)
                  have ha1 : i + (q1 - i) = q1 := by omega
                  have ha2 : i + l + (q1 - i) = p6 - (2 ^ (m + 1) - 7) := by omega
                  rw [ha1, ha2, hseg4 q1 (by omega) (by omega), hseg5 (p6 - (2 ^ (m + 1) - 7)) (by omega) (by omega)] at hq
                  have hR6 : p6 - (2 ^ (m + 1) - 7) - (p5 + 1) = 6 := by omega
                  have hCidx : q1 - (p4 + 1) = cl - (2 ^ (m + 1) - 7) := by omega
                  rw [hR6, hCidx, R'_getD_6 (by omega), hC1_end_R] at hq
                  omega
                · set q1 := p5 + 7
                  have hq := hcon (q1 - i) (by omega)
                  have ha1 : i + (q1 - i) = p5 + 7 := by omega
                  have ha2 : i + l + (q1 - i) = p6 + 7 := by omega
                  rw [ha1, ha2, hseg5 (p5 + 7) (by omega) (by omega), hseg6 (p6 + 7) (by omega) (by omega)] at hq
                  have hR6 : p5 + 7 - (p5 + 1) = 6 := by omega
                  have hB6' : p6 + 7 - (p6 + 1) = 6 := by omega
                  rw [hR6, hB6', R'_getD_6 (by omega), hB_6] at hq
                  omega
              · -- (p5, p7): p6 in [i, i+l) -> p6 + l > p7!
                have hp6_l : p6 < i + l := by
                  by_contra hge
                  have := hshift_bwd p6 (by omega) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))); omega
                have := hshift_fwd p6 (by omega) hp6_l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))); omega
            · by_cases hp6 : i ≤ p6 ∧ p6 < i + 2 * l
              · have hp5_lt : p5 < i := by omega
                have hp6_l : p6 < i + l := by
                  by_contra hge
                  have := hshift_bwd p6 (by omega) hp6.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))); omega
                have hp6_s := hshift_fwd p6 hp6.1 hp6_l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
                -- Only p6 + l = p7 possible, giving l = bl + 1, contradicted by p5 < i and i + 2l <= p7 + 1 + rl
                omega
              · by_cases hp7 : i ≤ p7 ∧ p7 < i + 2 * l
                · by_cases h7l : p7 < i + l
                  · have := hshift_fwd p7 hp7.1 h7l (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))); omega
                  · have := hshift_bwd p7 (by omega) hp7.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))); omega
                · -- NONE of p1..p7 in [i, i+2l): lies in one of the 8 segments!
                  have hC1_sf : SqFree C1 := by
                    have h := sqFree_drop ih 1
                    simpa [C0, C1] using h
                  have hB_sf : SqFree B := bb_sqFree m hm2
                  have hR_sf : SqFree Rn := R'_sqFree (m + 1)
                  by_cases c0 : i + 2 * l ≤ p1
                  · obtain ⟨j, hjl, hne⟩ := ih i l hl1 c0
                    have heq := hcon j hjl
                    rw [hseg0 (i + j) (by omega), hseg0 (i + l + j) (by omega)] at heq
                    exact hne heq
                  · by_cases c1 : i + 2 * l ≤ p2
                    · obtain ⟨j, hjl, hne⟩ := hR_sf (i - (p1 + 1)) l hl1 (by omega)
                      have heq := hcon j hjl
                      rw [hseg1 (i + j) (by omega) (by omega), hseg1 (i + l + j) (by omega) (by omega)] at heq
                      have e1 : i + j - (p1 + 1) = i - (p1 + 1) + j := by omega
                      have e2 : i + l + j - (p1 + 1) = i - (p1 + 1) + l + j := by omega
                      rw [e1, e2] at heq; exact hne heq
                    · by_cases c2 : i + 2 * l ≤ p3
                      · obtain ⟨j, hjl, hne⟩ := hB_sf (i - (p2 + 1)) l hl1 (by omega)
                        have heq := hcon j hjl
                        rw [hseg2 (i + j) (by omega) (by omega), hseg2 (i + l + j) (by omega) (by omega)] at heq
                        have e1 : i + j - (p2 + 1) = i - (p2 + 1) + j := by omega
                        have e2 : i + l + j - (p2 + 1) = i - (p2 + 1) + l + j := by omega
                        rw [e1, e2] at heq; exact hne heq
                      · by_cases c3 : i + 2 * l ≤ p4
                        · obtain ⟨j, hjl, hne⟩ := hR_sf (i - (p3 + 1)) l hl1 (by omega)
                          have heq := hcon j hjl
                          rw [hseg3 (i + j) (by omega) (by omega), hseg3 (i + l + j) (by omega) (by omega)] at heq
                          have e1 : i + j - (p3 + 1) = i - (p3 + 1) + j := by omega
                          have e2 : i + l + j - (p3 + 1) = i - (p3 + 1) + l + j := by omega
                          rw [e1, e2] at heq; exact hne heq
                        · by_cases c4 : i + 2 * l ≤ p5
                          · obtain ⟨j, hjl, hne⟩ := hC1_sf (i - (p4 + 1)) l hl1 (by omega)
                            have heq := hcon j hjl
                            rw [hseg4 (i + j) (by omega) (by omega), hseg4 (i + l + j) (by omega) (by omega)] at heq
                            have e1 : i + j - (p4 + 1) = i - (p4 + 1) + j := by omega
                            have e2 : i + l + j - (p4 + 1) = i - (p4 + 1) + l + j := by omega
                            rw [e1, e2] at heq; exact hne heq
                          · by_cases c5 : i + 2 * l ≤ p6
                            · obtain ⟨j, hjl, hne⟩ := hR_sf (i - (p5 + 1)) l hl1 (by omega)
                              have heq := hcon j hjl
                              rw [hseg5 (i + j) (by omega) (by omega), hseg5 (i + l + j) (by omega) (by omega)] at heq
                              have e1 : i + j - (p5 + 1) = i - (p5 + 1) + j := by omega
                              have e2 : i + l + j - (p5 + 1) = i - (p5 + 1) + l + j := by omega
                              rw [e1, e2] at heq; exact hne heq
                            · by_cases c6 : i + 2 * l ≤ p7
                              · obtain ⟨j, hjl, hne⟩ := hB_sf (i - (p6 + 1)) l hl1 (by omega)
                                have heq := hcon j hjl
                                rw [hseg6 (i + j) (by omega) (by omega), hseg6 (i + l + j) (by omega) (by omega)] at heq
                                have e1 : i + j - (p6 + 1) = i - (p6 + 1) + j := by omega
                                have e2 : i + l + j - (p6 + 1) = i - (p6 + 1) + l + j := by omega
                                rw [e1, e2] at heq; exact hne heq
                              · obtain ⟨j, hjl, hne⟩ := hR_sf (i - (p7 + 1)) l hl1 (by omega)
                                have heq := hcon j hjl
                                rw [hseg7 (i + j) (by omega) (by omega), hseg7 (i + l + j) (by omega) (by omega)] at heq
                                have e1 : i + j - (p7 + 1) = i - (p7 + 1) + j := by omega
                                have e2 : i + l + j - (p7 + 1) = i - (p7 + 1) + l + j := by omega
                                rw [e1, e2] at heq; exact hne heq

lemma two_c_sqFree {n : ℕ} (hn : 3 ≤ n) : SqFree (2 :: c n) := by
  have h := sqFree_take (two_cc_sqFree n hn) (1 + (c n).length)
  have htake : (2 :: cc n).take (1 + (c n).length) = 2 :: c n := by
    have : 2 :: cc n = (2 :: c n) ++ c' n := by simp [cc, c, List.cons_append, List.append_assoc]
    rw [this, List.take_append_of_le_length (by simp; omega)]
    simp
  rw [htake] at h
  exact h

/-! ### Part 7: Greediness of R, b, c, and 2 :: c -/

lemma R_greedy : ∀ n, ∀ i < (R n).length, GreedyAt (R n) i := by
  intro n
  induction n with
  | zero =>
    intro i hi m hm
    simp [R, R'] at hi hm
  | succ n ih =>
    intro i hi m hm
    have hReq : R (n + 1) = R n ++ (R' n ++ [n + 1]) := by
      simp [R, R', List.append_assoc]
    have hRlen : (R n).length = (R' n).length + 1 := by simp [R]
    by_cases h1 : i < (R n).length
    · rw [hReq, getD_append_left h1] at hm
      rw [hReq, List.take_append_of_le_length (by omega)]
      exact ih i h1 m hm
    · set j := i - (R n).length
      have hj_le : j ≤ (R' n).length := by rw [hReq] at hi; simp at hi; omega
      have htake : (R (n + 1)).take i = R n ++ (R' n ++ [n + 1]).take j := by
        rw [hReq, List.take_append, List.take_of_length_le (by omega)]
      rw [htake, List.append_assoc]
      by_cases hlast : j < (R' n).length
      · have hm' : m < (R n).getD j 0 := by
          rw [hReq, getD_append_right (by omega)] at hm
          rw [getD_append_left hlast] at hm
          rw [R, getD_append_left hlast]
          exact hm
        have htake_eq : (R' n ++ [n + 1]).take j = (R n).take j := by
          rw [List.take_append_of_le_length (by omega), R, List.take_append_of_le_length (by omega)]
        rw [htake_eq]
        exact endsSq_append_left (R n) _ (ih j (by omega) m hm')
      · have hj_eq : j = (R' n).length := by omega
        have hval : (R (n + 1)).getD i 0 = n + 1 := by
          have hij : i - (R n).length = (R' n).length := hj_eq
          rw [hReq, getD_append_right (by omega), hij, getD_append_right (le_refl _)]
          simp
        rw [hval] at hm
        have htake_eq : (R' n ++ [n + 1]).take j = R' n := by
          rw [hj_eq, List.take_append_of_le_length (le_refl _), List.take_length]
        rw [htake_eq]
        by_cases hmn : m < n
        · have hRlast : (R n).getD (R' n).length 0 = n := by
            rw [R, getD_append_right (le_refl _)]; simp
          have htakeR : (R n).take (R' n).length = R' n := by
            rw [R, List.take_append_of_le_length (le_refl _), List.take_length]
          have hg := ih (R' n).length (by omega) m (by rw [hRlast]; exact hmn)
          rw [htakeR] at hg
          exact endsSq_append_left (R n) _ hg
        · have hmeq : m = n := by omega
          rw [hmeq]
          have : R n ++ (R' n ++ [n]) = R n ++ R n := by simp [R]
          rw [this]
          exact endsSq_of_repeat (R n) (by rw [R_length]; exact Nat.one_le_two_pow)

def b3Wit : List (List ℕ) :=
  [[], [1], [], [1, 2], [], [1], [0, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2],
   [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

lemma b3_greedy :
    ∀ i < (b 3).length, ∀ m < (b 3).getD i 0,
      (i = 6 ∧ m = 0) ∨ EndsSq ((b 3).take i ++ [m]) := by
  have h := greedy_of_checkGreedyWit
    (w := b 3) (skip := fun i m => decide (i = 6 ∧ m = 0)) (wit := b3Wit) (by decide)
  intro i hi m hm
  rcases h i hi m hm with hs | he
  · exact Or.inl (by simpa using hs)
  · exact Or.inr he

lemma endsSq_R_shift6 {n : ℕ} (hn : 3 ≤ n) (p : List ℕ) :
    EndsSq (p ++ (R' n).drop 7 ++ [n] ++ R' n ++ [n] ++ [0,1,0,2,0,1,0]) := by
  have hR7 : (R' n).take 7 = [0,1,0,2,0,1,0] := R'_take7 n hn
  have hR_split : R' n = [0,1,0,2,0,1,0] ++ (R' n).drop 7 := by
    rw [← hR7, List.take_append_drop]
  set u := (R' n).drop 7 ++ [n] ++ [0,1,0,2,0,1,0]
  have heq : p ++ (R' n).drop 7 ++ [n] ++ R' n ++ [n] ++ [0,1,0,2,0,1,0] =
      p ++ (u ++ u) := by
    conv_lhs => rw [hR_split]
    simp [u, List.append_assoc]
  rw [heq]
  exact endsSq_append_left p (u ++ u) (endsSq_of_repeat u (by simp [u]))

lemma b_greedy : ∀ n, 3 ≤ n →
    ∀ i < (b n).length, ∀ m < (b n).getD i 0,
      (i = 6 ∧ m = 0) ∨ EndsSq ((b n).take i ++ [m]) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact b3_greedy
  | succ k ih =>
    set n0 := k + 3 with hn0_def
    have hn0 : 3 ≤ n0 := by omega
    have hn02 : 2 ≤ n0 := by omega
    rw [show k + 1 + 3 = n0 + 1 by omega]
    intro i hi m hm
    have hbeq : b (n0 + 1) = b n0 ++ (b' n0 ++ [n0 + 1]) ++ R (n0 + 1) := b_succ hn02
    set L1 := (b n0).length
    set L2 := L1 + (b' n0 ++ [n0 + 1]).length
    by_cases h1 : i < L1
    · rw [hbeq, List.append_assoc, getD_append_left h1] at hm
      rw [hbeq, List.append_assoc, List.take_append_of_le_length (by omega)]
      exact ih i h1 m hm
    · by_cases h2 : i < L2
      · right
        set j := i - L1
        have hj_lt : j < (b n0).length := by simp only [j, L1, L2, b_length_eq, List.length_append, List.length_singleton] at h2 ⊢; omega
        have htake : (b (n0 + 1)).take i = b n0 ++ (b' n0 ++ [n0 + 1]).take j := by
          rw [hbeq, List.take_append_of_le_length (by simp [L1, L2] at h2 ⊢; omega),
            List.take_append, List.take_of_length_le (by omega)]
        rw [htake, List.append_assoc]
        by_cases hlast : j < (b' n0).length
        · have hm' : m < (b n0).getD j 0 := by
            have hbeq' : b (n0 + 1) = b n0 ++ ((b' n0 ++ [n0 + 1]) ++ R (n0 + 1)) := by
              rw [hbeq, List.append_assoc]
            rw [hbeq', getD_append_right (by omega),
              getD_append_left (by simp [L1, L2] at h2 ⊢; omega), getD_append_left hlast] at hm
            rw [b, getD_append_left hlast]
            exact hm
          have htake_eq : (b' n0 ++ [n0 + 1]).take j = (b n0).take j := by
            rw [List.take_append_of_le_length (by omega), b, List.take_append_of_le_length (by omega)]
          rw [htake_eq]
          rcases ih j hj_lt m hm' with ⟨hj6, rfl⟩ | hes
          · rw [hj6]
            -- Special case j = 6, m = 0: b n0 ends with (R' n0).drop 7 ++ [n0] ++ R' n0 ++ [n0]
            obtain ⟨p, hp⟩ := R'_drop7_suffix_b' n0 hn0
            have hbn0_eq : b n0 = (b' (n0 - 1) ++ [n0 - 1] ++ p) ++
                (R' n0).drop 7 ++ [n0] ++ R' n0 ++ [n0] := by
              have hsub : (n0 - 1) + 1 = n0 := by omega
              have hb1 : b' n0 = b' (n0 - 1) ++ [n0 - 1] ++ b' (n0 - 1) ++ [n0] ++ R' n0 := by
                conv_lhs => rw [← hsub]
                rw [b'_succ (by omega), bb, hsub]
              rw [b, hb1]
              have hmid : b' (n0 - 1) ++ [n0 - 1] ++ b' (n0 - 1) =
                  b' (n0 - 1) ++ [n0 - 1] ++ (p ++ (R' n0).drop 7) := by
                rw [← hp]
              rw [hmid]; simp [List.append_assoc]
            have hbtake6 : (b n0).take 6 ++ [0] = [0,1,0,2,0,1,0] := by
              have h7 : (b n0).take 7 = [0,1,0,2,0,1,2] := by
                rw [b, List.take_append_of_le_length (by
                  have := b_length_gt_R_succ n0 hn02; rw [b_length_eq] at this
                  have : 8 ≤ 2 ^ (n0 + 1) := by
                    calc 8 = 2 ^ 3 := by norm_num
                      _ ≤ 2 ^ (n0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega)]
                exact b'_take7 n0 hn02
              have h6 : (b n0).take 6 = ((b n0).take 7).take 6 := by rw [List.take_take]; simp
              rw [h6, h7]; rfl
            rw [hbtake6, hbn0_eq]
            simpa [List.append_assoc] using endsSq_R_shift6 hn0 (b' (n0 - 1) ++ [n0 - 1] ++ p)
          · exact endsSq_append_left (b n0) _ hes
        · -- Last letter of b' n0 ++ [n0 + 1]
          have hj_eq : j = (b' n0).length := by simp [L1, L2, b_length_eq] at h2 ⊢; omega
          have hval : (b (n0 + 1)).getD i 0 = n0 + 1 := by
            have hbeq' : b (n0 + 1) = b n0 ++ ((b' n0 ++ [n0 + 1]) ++ R (n0 + 1)) := by
              rw [hbeq, List.append_assoc]
            have hij : i - L1 = (b' n0).length := hj_eq
            rw [hbeq', getD_append_right (by omega),
              getD_append_left (by simp [L1, L2] at h2 ⊢; omega), hij,
              getD_append_right (le_refl _)]
            simp
          rw [hval] at hm
          have htake_eq : (b' n0 ++ [n0 + 1]).take j = b' n0 := by
            rw [hj_eq, List.take_append_of_le_length (le_refl _), List.take_length]
          rw [htake_eq]
          by_cases hmn : m < n0
          · have hlast_val : (b n0).getD (b' n0).length 0 = n0 := by
              rw [b, getD_append_right (le_refl _)]; simp
            have htake_b : (b n0).take (b' n0).length = b' n0 := by
              rw [b, List.take_append_of_le_length (le_refl _), List.take_length]
            have hne6 : (b' n0).length ≠ 6 := by
              have := b_length_gt_R_succ n0 hn02; rw [b_length_eq] at this
              have : 8 ≤ 2 ^ (n0 + 1) := by
                calc 8 = 2 ^ 3 := by norm_num
                  _ ≤ 2 ^ (n0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              omega
            rcases ih (b' n0).length (by simp only [L1, b_length_eq]; omega) m (by change m < (b n0).getD (b' n0).length 0; rw [hlast_val]; exact hmn) with
              ⟨h6, _⟩ | hes
            · exact absurd h6 hne6
            · rw [htake_b] at hes
              exact endsSq_append_left (b n0) _ hes
          · have hmeq : m = n0 := by omega
            subst hmeq
            have : b n0 ++ (b' n0 ++ [n0]) = b n0 ++ b n0 := by simp [b]
            rw [this]
            exact endsSq_of_repeat (b n0) (by rw [b_length_eq]; omega)
      · -- Inside R (n0 + 1)
        right
        set j := i - L2
        have hj_lt : j < (R (n0 + 1)).length := by
          rw [hbeq] at hi
          simp only [j, L1, L2, List.length_append, List.length_singleton] at hi h2 ⊢
          omega
        have hm' : m < (R (n0 + 1)).getD j 0 := by
          rw [hbeq, getD_append_right (by simp [L1, L2] at h2 ⊢; omega)] at hm
          have hsub : i - (b n0 ++ (b' n0 ++ [n0 + 1])).length = j := by simp [j, L1, L2]
          rwa [hsub] at hm
        have htake : (b (n0 + 1)).take i = (b n0 ++ (b' n0 ++ [n0 + 1])) ++ (R (n0 + 1)).take j := by
          rw [hbeq, List.take_append, List.take_of_length_le (by simp [L1, L2] at h2 ⊢; omega)]
          congr 2; simp [j, L1, L2]
        rw [htake, List.append_assoc]
        exact endsSq_append_left _ _ (R_greedy (n0 + 1) j hj_lt m hm')

def c3Wit : List (List ℕ) :=
[
  [], [1], [], [1,2], [], [1], [0,1], [], [1,3], [2], [], [1], [2,1], [], [1],
  [], [1,2], [], [1], [4,1], [], [1,3], [2], [], [1,0], [], [1], [], [1,2], [4],
  [], [1], [2,1], [], [1], [], [1,2], [], [1], [4,1], [], [1,3], [2], [], [1],
  [2,1], [], [1], [], [1,2], [], [1], [4,1,13], [], [1], [], [1,2], [], [1], [],
  [1,2,4], [], [1], [], [1,2], [], [1], [8,1], [], [1,3], [2], [], [1], [2,1], [],
  [1], [], [1,2], [], [1], [4,1], [], [1,3], [2], [], [1], [2,1,13], [], [1], [],
  [1,2], [], [1], [], [1,2,4], [], [1], [], [1,2], [], [1], [8,1], [], [1,3], [2],
  [], [1], [2,1], [], [1], [], [1,2], [], [1], [4,1], [], [1,3], [2,34,1], [], [1],
  [], [1,2], [], [1], [], [1,2,4], [], [1], [], [1,2], [], [1], [8,1], [], [1,3],
  [2], [], [1], [2,1], [], [1], [], [1,2], [], [1], [4,1], [], [1,3,31], [], [1],
  [], [1,2], [], [1], [], [1,2,4], [], [1], [], [1,2], [], [1,8,2], [], [1], [],
  [1,2,6], [], [1,4], [], [1], [], [1,2], [], [1,4,2], [], [1], [], [1,2], [], [1],
  [], [1,2,4], [], [1], [], [1,2], [], [1,8,2], [], [1], [], [1,2,6], [], [1,4], [],
  [1], [26,1], [], [1,3], [2], [], [1], [2,1], [], [1], [], [1,2], [], [1], [4,1],
  [], [1,3], [2], [], [1], [2,1], [], [1,13], [2,6,1], [], [1], [], [1,2], [], [1],
  [], [1,2,4], [], [1], [], [1,2], [], [1], [8,1], [], [1,3], [2], [], [1], [2,1],
  [], [1], [], [1,2], [], [1], [4,1], [], [1,3], [2], [], [1], [2,1,13], [], [1],
  [], [1,2], [], [1], [], [1,2,4]
]

set_option maxRecDepth 10000 in
lemma c3_greedy :
    ∀ i < (c 3).length, ∀ m < (c 3).getD i 0,
      (i = 6 ∧ m = 0) ∨ (i = 24 ∧ m = 1) ∨ EndsSq ((c 3).take i ++ [m]) := by
  have h := greedy_of_checkGreedyWit
    (w := c 3) (skip := fun i m => decide (i = 6 ∧ m = 0) || decide (i = 24 ∧ m = 1))
    (wit := c3Wit) rfl
  intro i hi m hm
  rcases h i hi m hm with hs | he
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at hs
    rcases hs with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr he)

lemma c_greedy : ∀ n, 3 ≤ n →
    ∀ i < (c n).length, ∀ m < (c n).getD i 0,
      (i = 6 ∧ m = 0) ∨ (i = 24 ∧ m = 1) ∨ EndsSq ((c n).take i ++ [m]) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact c3_greedy
  | succ k ih =>
    set n0 := k + 3 with hn0_def
    have hn0 : 3 ≤ n0 := by omega
    have hn02 : 2 ≤ n0 := by omega
    rw [show k + 1 + 3 = n0 + 1 by omega]
    intro i hi m hm
    have hceq : c (n0 + 1) = c n0 ++ (c' n0 ++ [n0 + 1]) ++ R (n0 + 1) ++ b (n0 + 1) := c_succ hn0
    set L1 := (c n0).length
    set L2 := L1 + (c' n0 ++ [n0 + 1]).length
    set L3 := L2 + (R (n0 + 1)).length
    by_cases h1 : i < L1
    · rw [hceq, List.append_assoc, List.append_assoc, getD_append_left h1] at hm
      rw [hceq, List.append_assoc, List.append_assoc, List.take_append_of_le_length (by omega)]
      exact ih i h1 m hm
    · by_cases h2 : i < L2
      · right; right
        set j := i - L1
        have hj_lt : j < (c n0).length := by simp only [j, L1, L2, c_length_eq, List.length_append, List.length_singleton] at h2 ⊢; omega
        have htake : (c (n0 + 1)).take i = c n0 ++ (c' n0 ++ [n0 + 1]).take j := by
          have hceq' : c (n0 + 1) = (c n0 ++ (c' n0 ++ [n0 + 1])) ++ (R (n0 + 1) ++ b (n0 + 1)) := by
            rw [hceq]; simp [List.append_assoc]
          rw [hceq', List.take_append_of_le_length (by simp [L1, L2] at h2 ⊢; omega),
            List.take_append, List.take_of_length_le (by omega)]
        rw [htake, List.append_assoc]
        by_cases hlast : j < (c' n0).length
        · have hm' : m < (c n0).getD j 0 := by
            have hceq' : c (n0 + 1) = c n0 ++ ((c' n0 ++ [n0 + 1]) ++ (R (n0 + 1) ++ b (n0 + 1))) := by
              rw [hceq]; simp [List.append_assoc]
            rw [hceq', getD_append_right (by omega),
              getD_append_left (by simp [L1, L2] at h2 ⊢; omega), getD_append_left hlast] at hm
            rw [c, getD_append_left hlast]
            exact hm
          have htake_eq : (c' n0 ++ [n0 + 1]).take j = (c n0).take j := by
            rw [List.take_append_of_le_length (by omega), c, List.take_append_of_le_length (by omega)]
          rw [htake_eq]
          rcases ih j hj_lt m hm' with ⟨hj6, rfl⟩ | ⟨hj24, rfl⟩ | hes
          · rw [hj6]
            -- Special case j = 6, m = 0: c n0 ends with b n0, which ends with (R' n0).drop 7 ++ [n0] ++ R' n0 ++ [n0]
            obtain ⟨pc, hpc⟩ := b'_suffix_c' n0 hn0
            obtain ⟨pb, hpb⟩ := R'_drop7_suffix_b' n0 hn0
            have hcn0_eq : c n0 = (pc ++ b' (n0 - 1) ++ [n0 - 1] ++ pb) ++
                (R' n0).drop 7 ++ [n0] ++ R' n0 ++ [n0] := by
              have hsub : (n0 - 1) + 1 = n0 := by omega
              have hb1 : b' n0 = b' (n0 - 1) ++ [n0 - 1] ++ b' (n0 - 1) ++ [n0] ++ R' n0 := by
                conv_lhs => rw [← hsub]
                rw [b'_succ (by omega), bb, hsub]
              rw [c, hpc, hb1]
              have hmid : b' (n0 - 1) ++ [n0 - 1] ++ b' (n0 - 1) =
                  b' (n0 - 1) ++ [n0 - 1] ++ (pb ++ (R' n0).drop 7) := by
                rw [← hpb]
              rw [hmid]; simp [List.append_assoc]
            have hctake6 : (c n0).take 6 ++ [0] = [0,1,0,2,0,1,0] := by
              have h24 : (c n0).take 24 = (b' n0).take 24 := by
                rw [c, List.take_append_of_le_length (by have := c'_length_ge_25 hn0; omega)]
                exact c'_take24_eq_b' hn0
              have h6 : (c n0).take 6 = ((b' n0).take 7).take 6 := by
                have : (c n0).take 6 = ((c n0).take 24).take 6 := by rw [List.take_take]; simp
                rw [this, h24]; rw [List.take_take, List.take_take]; simp
              rw [h6, b'_take7 n0 hn02]; rfl
            rw [hctake6, hcn0_eq]
            simpa [List.append_assoc] using endsSq_R_shift6 hn0 (pc ++ b' (n0 - 1) ++ [n0 - 1] ++ pb)
          · rw [hj24]
            -- Special case j = 24, m = 1: c n0 ends with (b' n0).drop 25 ++ [n0] ++ b' n0 ++ [n0]
            obtain ⟨p, hp⟩ := b'_drop25_suffix_c' n0 hn0
            have hcn0_eq : c n0 = p ++ (b' n0).drop 25 ++ [n0] ++ b' n0 ++ [n0] := by
              rw [c, hp]
            have hctake24 : (c n0).take 24 ++ [1] = (b' n0).take 25 := by
              have hcl24 : 24 ≤ (c' n0).length := by have := c'_length_ge_25 hn0; omega
              have hbl25 : 25 ≤ (b' n0).length := b'_length_ge_25 hn0
              rw [c, List.take_append_of_le_length hcl24, c'_take24_eq_b' hn0]
              have h25 := List.take_succ_eq_append_getElem (l := b' n0) (i := 24) (by omega)
              rw [h25, ← getD_eq_getElem (by omega), b'_getD_24 hn0]
            rw [hctake24, hcn0_eq]
            set u := (b' n0).drop 25 ++ [n0] ++ (b' n0).take 25
            have heq : (p ++ (b' n0).drop 25 ++ [n0] ++ b' n0 ++ [n0]) ++ (b' n0).take 25 =
                p ++ (u ++ u) := by
              have htd : (b' n0).take 25 ++ (b' n0).drop 25 = b' n0 := List.take_append_drop 25 (b' n0)
              calc (p ++ (b' n0).drop 25 ++ [n0] ++ b' n0 ++ [n0]) ++ (b' n0).take 25
                  = (p ++ (b' n0).drop 25 ++ [n0] ++ ((b' n0).take 25 ++ (b' n0).drop 25) ++ [n0]) ++ (b' n0).take 25 := by rw [htd]
                _ = p ++ (u ++ u) := by simp only [u, List.append_assoc]
            rw [heq]
            exact endsSq_append_left p (u ++ u) (endsSq_of_repeat u (by simp [u]; omega))
          · exact endsSq_append_left (c n0) _ hes
        · -- Last letter of c' n0 ++ [n0 + 1]
          have hj_eq : j = (c' n0).length := by simp [L1, L2, c_length_eq] at h2 ⊢; omega
          have hval : (c (n0 + 1)).getD i 0 = n0 + 1 := by
            have hceq' : c (n0 + 1) = c n0 ++ ((c' n0 ++ [n0 + 1]) ++ (R (n0 + 1) ++ b (n0 + 1))) := by
              rw [hceq]; simp [List.append_assoc]
            have hij : i - L1 = (c' n0).length := hj_eq
            rw [hceq', getD_append_right (by omega),
              getD_append_left (by simp [L1, L2] at h2 ⊢; omega), hij,
              getD_append_right (le_refl _)]
            simp
          rw [hval] at hm
          have htake_eq : (c' n0 ++ [n0 + 1]).take j = c' n0 := by
            rw [hj_eq, List.take_append_of_le_length (le_refl _), List.take_length]
          rw [htake_eq]
          by_cases hmn : m < n0
          · have hlast_val : (c n0).getD (c' n0).length 0 = n0 := by
              rw [c, getD_append_right (le_refl _)]; simp
            have htake_c : (c n0).take (c' n0).length = c' n0 := by
              rw [c, List.take_append_of_le_length (le_refl _), List.take_length]
            have hgt24 : 24 < (c' n0).length := by
              have := c'_length_ge_25 hn0; omega
            rcases ih (c' n0).length (by simp only [L1, c_length_eq]; omega) m (by change m < (c n0).getD (c' n0).length 0; rw [hlast_val]; exact hmn) with
              ⟨h6, _⟩ | ⟨h24, _⟩ | hes
            · omega
            · omega
            · rw [htake_c] at hes
              exact endsSq_append_left (c n0) _ hes
          · have hmeq : m = n0 := by omega
            subst hmeq
            have : c n0 ++ (c' n0 ++ [n0]) = c n0 ++ c n0 := by simp [c]
            rw [this]
            exact endsSq_of_repeat (c n0) (by rw [c_length_eq]; omega)
      · by_cases h3 : i < L3
        · -- Inside R (n0 + 1)
          right; right
          set j := i - L2
          have hj_lt : j < (R (n0 + 1)).length := by
            simp only [j, L1, L2, L3, List.length_append, List.length_singleton] at h2 h3 ⊢; omega
          have hm' : m < (R (n0 + 1)).getD j 0 := by
            rw [hceq, getD_append_left (by simp [L1, L2, L3] at h3 ⊢; omega),
              getD_append_right (by simp [L1, L2] at h2 ⊢; omega)] at hm
            have hsub : i - (c n0 ++ (c' n0 ++ [n0 + 1])).length = j := by simp [j, L1, L2]
            rwa [hsub] at hm
          have htake : (c (n0 + 1)).take i = (c n0 ++ (c' n0 ++ [n0 + 1])) ++ (R (n0 + 1)).take j := by
            rw [hceq, List.take_append_of_le_length (by simp [L1, L2, L3] at h3 ⊢; omega),
              List.take_append, List.take_of_length_le (by simp [L1, L2] at h2 ⊢; omega)]
            congr 2; simp [j, L1, L2]
          rw [htake, List.append_assoc]
          exact endsSq_append_left _ _ (R_greedy (n0 + 1) j hj_lt m hm')
        · -- Inside b (n0 + 1)
          right; right
          set j := i - L3
          have hj_lt : j < (b (n0 + 1)).length := by
            rw [hceq] at hi
            simp only [j, L1, L2, L3, List.length_append, List.length_singleton] at hi h3 ⊢
            omega
          have hm' : m < (b (n0 + 1)).getD j 0 := by
            rw [hceq, getD_append_right (by simp [L1, L2, L3] at h3 ⊢; omega)] at hm
            have hsub : i - (c n0 ++ (c' n0 ++ [n0 + 1]) ++ R (n0 + 1)).length = j := by
              simp only [j, L1, L2, L3, List.length_append, List.length_singleton]
            rwa [hsub] at hm
          have htake : (c (n0 + 1)).take i =
              (c n0 ++ (c' n0 ++ [n0 + 1]) ++ R (n0 + 1)) ++ (b (n0 + 1)).take j := by
            rw [hceq, List.take_append, List.take_of_length_le (by simp [L1, L2, L3] at h3 ⊢; omega)]
            congr 2; simp only [j, L1, L2, L3, List.length_append, List.length_singleton]
          rw [htake, List.append_assoc]
          rcases b_greedy (n0 + 1) (by omega) j hj_lt m hm' with ⟨hj6, rfl⟩ | hes
          · rw [hj6]
            -- Special case j = 6, m = 0 in b (n0 + 1): c' n0 ends with b' n0 which ends with (R' (n0 + 1)).drop 7!
            obtain ⟨pc, hpc⟩ := b'_suffix_c' n0 hn0
            obtain ⟨pb, hpb⟩ := R'_drop7_suffix_b' (n0 + 1) (by omega)
            have hsub : n0 + 1 - 1 = n0 := by omega
            rw [hsub] at hpb
            have hpref_eq : c n0 ++ (c' n0 ++ [n0 + 1]) ++ R (n0 + 1) =
                (c n0 ++ pc ++ pb) ++ (R' (n0 + 1)).drop 7 ++ [n0 + 1] ++ R' (n0 + 1) ++ [n0 + 1] := by
              rw [hpc, hpb, R]
              simp [List.append_assoc]
            have hbtake6 : (b (n0 + 1)).take 6 ++ [0] = [0,1,0,2,0,1,0] := by
              have h7 : (b (n0 + 1)).take 7 = [0,1,0,2,0,1,2] := by
                rw [b, List.take_append_of_le_length (by
                  have := b_length_gt_R_succ (n0 + 1) (by omega); rw [b_length_eq] at this
                  have : 8 ≤ 2 ^ (n0 + 1 + 1) := by
                    calc 8 = 2 ^ 3 := by norm_num
                      _ ≤ 2 ^ (n0 + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
                  omega)]
                exact b'_take7 (n0 + 1) (by omega)
              have h6 : (b (n0 + 1)).take 6 = ((b (n0 + 1)).take 7).take 6 := by rw [List.take_take]; simp
              rw [h6, h7]; rfl
            rw [hbtake6, hpref_eq]
            simpa [List.append_assoc] using endsSq_R_shift6 (by omega : 3 ≤ n0 + 1) (c n0 ++ pc ++ pb)
          · exact endsSq_append_left _ _ hes

lemma two_c_greedy {n : ℕ} (hn : 3 ≤ n) :
    ∀ i, 1 ≤ i → i < (2 :: c n).length → GreedyAt (2 :: c n) i := by
  intro i hi1 hi2 m hm
  cases i with
  | zero => omega
  | succ j =>
    simp only [List.length_cons] at hi2
    simp only [getD_cons_succ] at hm
    have htake : (2 :: c n).take (j + 1) ++ [m] = [2] ++ ((c n).take j ++ [m]) := by
      simp [List.take_succ_cons]
    rw [htake]
    rcases c_greedy n hn j (by omega) m hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hes
    · have hc6 : (c n).take 6 = [0,1,0,2,0,1] := by
        have hcl : 24 ≤ (c' n).length := by have := c'_length_ge_25 hn; omega
        have h24 : (c n).take 24 = (b' n).take 24 := by
          rw [c, List.take_append_of_le_length hcl, c'_take24_eq_b' hn]
        have h6 : (c n).take 6 = ((b' n).take 7).take 6 := by
          have : (c n).take 6 = ((c n).take 24).take 6 := by rw [List.take_take]; simp
          rw [this, h24]; rw [List.take_take, List.take_take]; simp
        rw [h6, b'_take7 n (by omega)]; rfl
      rw [hc6]
      exact ⟨4, by omega, by decide, by rfl⟩
    · have hc24 : (c n).take 24 = (c' 3).take 24 := by
        have hcl : 24 ≤ (c' n).length := by have := c'_length_ge_25 hn; omega
        rw [c, List.take_append_of_le_length hcl]
        have h1 : (c' n).take 24 = ((c' n).take 25).take 24 := by rw [List.take_take]; simp
        rw [h1, c'_take25 n hn]; rw [List.take_take]; simp
      rw [hc24]
      exact ⟨13, by omega, by decide, by rfl⟩
    · exact endsSq_append_left [2] _ hes

/-! ### Part 8: Every Letter > 2 in 2 :: c n Is Followed by 0, and Final Proof -/

def Gt2Zero (w : List ℕ) : Prop :=
  ∀ j, j + 1 < w.length → 2 < w.getD j 0 → w.getD (j + 1) 0 = 0

lemma gt2Zero_append {u v : List ℕ} (hu : Gt2Zero u) (hv : Gt2Zero v)
    (hseam : 1 ≤ u.length → 1 ≤ v.length → 2 < u.getD (u.length - 1) 0 → v.getD 0 0 = 0) :
    Gt2Zero (u ++ v) := by
  intro j hj hgt
  rw [List.length_append] at hj
  by_cases h1 : j + 1 < u.length
  · rw [getD_append_left (by omega)] at hgt
    rw [getD_append_left h1]
    exact hu j h1 hgt
  · by_cases h2 : u.length ≤ j
    · rw [getD_append_right h2] at hgt
      rw [getD_append_right (by omega)]
      have hsub : j + 1 - u.length = (j - u.length) + 1 := by omega
      rw [hsub]
      exact hv (j - u.length) (by omega) hgt
    · have hjeq : j = u.length - 1 := by omega
      have hu1 : 1 ≤ u.length := by omega
      have hv1 : 1 ≤ v.length := by omega
      rw [getD_append_left (by omega), hjeq] at hgt
      rw [getD_append_right (by omega)]
      have hsub : j + 1 - u.length = 0 := by omega
      rw [hsub]
      exact hseam hu1 hv1 hgt

lemma gt2Zero_singleton (a : ℕ) : Gt2Zero [a] := by
  intro j hj; simp at hj

lemma R'_last_zero : ∀ n, 1 ≤ n → (R' n).getD ((R' n).length - 1) 0 = 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, R']
    have hlen : 1 ≤ (R' (k + 1)).length := by
      rw [R'_length]
      have : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [List.length_append, getD_append_right (by omega)]
    have hsub : (R' (k + 1) ++ [k + 1]).length + (R' (k + 1)).length - 1 - (R' (k + 1) ++ [k + 1]).length =
        (R' (k + 1)).length - 1 := by omega
    rw [hsub]
    exact ih

lemma R'_gt2Zero : ∀ n, 1 ≤ n → Gt2Zero (R' n) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => intro j hj; simp [R'] at hj
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, R']
    apply gt2Zero_append
    · apply gt2Zero_append ih (gt2Zero_singleton _)
      intro _ _ hgt
      rw [R'_last_zero (k + 1) (by omega)] at hgt
      omega
    · exact ih
    · intro _ _ _
      exact R'_getD_0 (by omega)

lemma b'_last_zero : ∀ n, 3 ≤ n → (b' n).getD ((b' n).length - 1) 0 = 0 := by
  intro n hn
  have hsub : (n - 1) + 1 = n := by omega
  rw [← hsub, b'_succ (by omega), hsub]
  have hRlen : 1 ≤ (R' n).length := by
    rw [R'_length]
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [List.length_append, getD_append_right (by omega)]
  have : (bb (n - 1) ++ [n]).length + (R' n).length - 1 - (bb (n - 1) ++ [n]).length =
      (R' n).length - 1 := by omega
  rw [this]
  exact R'_last_zero n (by omega)

lemma b'_gt2Zero : ∀ n, 2 ≤ n → Gt2Zero (b' n) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    intro j hj hgt
    have hle := b'_mem_le 2 (by omega) _ (getD_mem (by simpa using (by omega : j < (b' (0 + 2)).length) : j < (b' 2).length))
    simp only [Nat.zero_add] at hgt
    omega
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, b'_succ (by omega), bb]
    apply gt2Zero_append
    · apply gt2Zero_append
      · apply gt2Zero_append
        · apply gt2Zero_append ih (gt2Zero_singleton _)
          intro _ _ hgt
          cases k with
          | zero =>
            have : (b' 2).getD ((b' 2).length - 1) 0 = 1 := rfl
            simp only [Nat.zero_add] at hgt
            omega
          | succ k' =>
            rw [b'_last_zero (k' + 1 + 2) (by omega)] at hgt; omega
        · exact ih
        · intro _ _ _; exact b'_getD_0 (by omega)
      · exact gt2Zero_singleton _
      · intro _ _ hgt
        have hlen : 1 ≤ (b' (k + 2)).length := by
          have h1 := b_length_gt_R_succ (k + 2) (by omega)
          have h2 : 1 ≤ 2 ^ (k + 2 + 1) := Nat.one_le_two_pow
          rw [b_length_eq] at h1; omega
        rw [List.length_append, getD_append_right (by omega)] at hgt
        have hsub : (b' (k + 2) ++ [k + 2]).length + (b' (k + 2)).length - 1 -
            (b' (k + 2) ++ [k + 2]).length = (b' (k + 2)).length - 1 := by omega
        rw [hsub] at hgt
        cases k with
        | zero =>
          have : (b' 2).getD ((b' 2).length - 1) 0 = 1 := rfl
          simp only [Nat.zero_add] at hgt
          omega
        | succ k' =>
          rw [b'_last_zero (k' + 1 + 2) (by omega)] at hgt; omega
    · exact R'_gt2Zero (k + 3) (by omega)
    · intro _ _ _; exact R'_getD_0 (by omega)

lemma c'_last_zero : ∀ n, 3 ≤ n → (c' n).getD ((c' n).length - 1) 0 = 0 := by
  intro n hn
  obtain ⟨p, hp⟩ := b'_suffix_c' n hn
  rw [hp]
  have hlen : 1 ≤ (b' n).length := by
    have h1 := b_length_gt_R_succ n (by omega)
    have h2 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [b_length_eq] at h1; omega
  rw [List.length_append, getD_append_right (by omega)]
  have hsub : p.length + (b' n).length - 1 - p.length = (b' n).length - 1 := by omega
  rw [hsub]
  exact b'_last_zero n hn

def checkGt2ZeroAux : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (decide (a ≤ 2) || (b == 0)) && checkGt2ZeroAux (b :: rest)

lemma gt2Zero_of_check : ∀ w : List ℕ, checkGt2ZeroAux w = true → Gt2Zero w := by
  intro w
  induction w with
  | nil => intro _ j hj; simp at hj
  | cons a as ih =>
    cases as with
    | nil => intro _ j hj; simp at hj
    | cons b bs =>
      intro htrue j hj hgt
      simp only [checkGt2ZeroAux, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at htrue
      rcases htrue with ⟨hcur, hrest⟩
      cases j with
      | zero =>
        simp only [getD_cons_zero] at hgt
        rcases hcur with hle | hb0
        · omega
        · simpa using hb0
      | succ j' =>
        simp only [getD_cons_succ] at hgt ⊢
        exact ih hrest j' (by simp only [List.length_cons] at hj ⊢; omega) hgt

set_option maxRecDepth 10000 in
lemma c3'_gt2Zero : Gt2Zero c3' :=
  gt2Zero_of_check c3' rfl

lemma c'_gt2Zero : ∀ n, 3 ≤ n → Gt2Zero (c' n) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => exact c3'_gt2Zero
  | succ k ih =>
    set n0 := k + 3
    have hn0 : 3 ≤ n0 := by omega
    rw [show k + 1 + 3 = n0 + 1 by omega, c'_succ hn0, cc]
    have h1 : Gt2Zero (c' n0 ++ [n0]) := by
      apply gt2Zero_append ih (gt2Zero_singleton _)
      intro _ _ hgt
      rw [c'_last_zero n0 hn0] at hgt; omega
    have h2 : Gt2Zero (c' n0 ++ [n0] ++ c' n0) := by
      apply gt2Zero_append h1 ih
      intro _ _ _; exact c'_getD_0 hn0
    have h3 : Gt2Zero (c' n0 ++ [n0] ++ c' n0 ++ [n0 + 1]) := by
      apply gt2Zero_append h2 (gt2Zero_singleton _)
      intro _ _ hgt
      have hlen : 1 ≤ (c' n0).length := by
        have := c_length_ge_n hn0; rw [c_length_eq] at this; omega
      rw [List.length_append, getD_append_right (by omega)] at hgt
      have hsub : (c' n0 ++ [n0]).length + (c' n0).length - 1 - (c' n0 ++ [n0]).length =
          (c' n0).length - 1 := by omega
      rw [hsub, c'_last_zero n0 hn0] at hgt; omega
    have h4 : Gt2Zero (c' n0 ++ [n0] ++ c' n0 ++ [n0 + 1] ++ R' (n0 + 1)) := by
      apply gt2Zero_append h3 (R'_gt2Zero (n0 + 1) (by omega))
      intro _ _ _; exact R'_getD_0 (by omega)
    have h5 : Gt2Zero (c' n0 ++ [n0] ++ c' n0 ++ [n0 + 1] ++ R' (n0 + 1) ++ [n0 + 1]) := by
      apply gt2Zero_append h4 (gt2Zero_singleton _)
      intro _ _ hgt
      have hlen : 1 ≤ (R' (n0 + 1)).length := by
        rw [R'_length]
        have : 2 ≤ 2 ^ (n0 + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (n0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [List.length_append, getD_append_right (by omega)] at hgt
      have hsub : (c' n0 ++ [n0] ++ c' n0 ++ [n0 + 1]).length + (R' (n0 + 1)).length - 1 -
          (c' n0 ++ [n0] ++ c' n0 ++ [n0 + 1]).length = (R' (n0 + 1)).length - 1 := by omega
      rw [hsub, R'_last_zero (n0 + 1) (by omega)] at hgt; omega
    apply gt2Zero_append h5 (b'_gt2Zero (n0 + 1) (by omega))
    intro _ _ _; exact b'_getD_0 (by omega)

lemma two_c_gt2Zero {n : ℕ} (hn : 3 ≤ n) : Gt2Zero (2 :: c n) := by
  have hc : Gt2Zero (c n) := by
    rw [c]
    apply gt2Zero_append (c'_gt2Zero n hn) (gt2Zero_singleton _)
    intro _ _ hgt
    rw [c'_last_zero n hn] at hgt; omega
  intro j hj hgt
  cases j with
  | zero => simp at hgt
  | succ j' =>
    simp only [getD_cons_succ] at hgt ⊢
    exact hc j' (by simp at hj; omega) hgt

lemma word2_eq_take (m : ℕ) : word [2] m = (2 :: c (m + 4)).take (m + 1) := by
  have hlen : m + 1 ≤ (2 :: c (m + 4)).length := by
    have := c_length_ge_n (by omega : 3 ≤ m + 4)
    simp; omega
  exact word_eq_take_of_sqfree_greedy (by simp) rfl (two_c_sqFree (by omega))
    (two_c_greedy (by omega)) m hlen

lemma word2_gt2Zero (m : ℕ) : Gt2Zero (word [2] m) := by
  rw [word2_eq_take m]
  intro j hj hgt
  have hlen : m + 1 ≤ (2 :: c (m + 4)).length := by
    have := c_length_ge_n (by omega : 3 ≤ m + 4)
    simp; omega
  have htk : ((2 :: c (m + 4)).take (m + 1)).length = m + 1 := List.length_take_of_le hlen
  rw [htk] at hj
  rw [getD_take (by omega)] at hgt
  rw [getD_take (by omega)]
  exact two_c_gt2Zero (by omega) j (by omega) hgt

lemma word2_getD_0 (m : ℕ) : (word [2] m).getD 0 0 = 2 := by
  rw [word2_eq_take m, getD_take (by omega)]; rfl

lemma word_k2_eq (k : ℕ) (hk : 2 < k) : ∀ m : ℕ, word [k, 2] m = k :: word [2] m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [word, ih]
    suffices hnext : next (k :: word [2] m) = next (word [2] m) by
      rw [hnext]; rfl
    apply next_eq_of_sqfree_greedy
    · intro hsq
      rw [endsSq_iff] at hsq
      rcases hsq with ⟨l, hl1, hl2, hall⟩
      set w1 := word [2] (m + 1)
      have hw1 : w1 = word [2] m ++ [next (word [2] m)] := rfl
      have hlen_w1 : w1.length = m + 2 := by
        rw [word_length]; simp; omega
      have hkw_eq : k :: word [2] m ++ [next (word [2] m)] = k :: w1 := rfl
      rw [hkw_eq] at hl2 hall
      have hlen_kw : (k :: w1).length = m + 3 := by simp [hlen_w1]
      rw [hlen_kw] at hl2 hall
      by_cases hfull : 2 * l ≤ m + 2
      · -- Square lies inside w1, contradicting ¬ EndsSq w1
        have hnot : ¬ EndsSq w1 := next_spec_not_endsSq (word [2] m)
        rw [endsSq_iff] at hnot
        apply hnot
        refine ⟨l, hl1, by omega, fun j hj => ?_⟩
        have hs := hall j hj
        have e1 : m + 3 - 2 * l + j = (m + 2 - 2 * l + j) + 1 := by omega
        have e2 : m + 3 - l + j = (m + 2 - l + j) + 1 := by omega
        rw [e1, e2, getD_cons_succ, getD_cons_succ] at hs
        simpa [hlen_w1] using hs
      · -- Whole word k :: w1 is a square of length 2 * l = m + 3
        have h2l : 2 * l = m + 3 := by omega
        have hl2' : 2 ≤ l := by omega
        -- j = 0: k = w1.getD (l - 1) 0
        have hs0 := hall 0 (by omega)
        have e0a : m + 3 - 2 * l + 0 = 0 := by omega
        have e0b : m + 3 - l + 0 = (l - 1) + 1 := by omega
        rw [e0a, e0b, getD_cons_zero, getD_cons_succ] at hs0
        -- j = 1: w1.getD 0 0 = w1.getD l 0
        have hs1 := hall 1 (by omega)
        have e1a : m + 3 - 2 * l + 1 = 1 := by omega
        have e1b : m + 3 - l + 1 = l + 1 := by omega
        rw [e1a, e1b, getD_cons_succ, getD_cons_succ] at hs1
        have hw0 : w1.getD 0 0 = 2 := word2_getD_0 (m + 1)
        have hgt : 2 < w1.getD (l - 1) 0 := by omega
        have hlen_w1' : (word [2] (m + 1)).length = m + 2 := hlen_w1
        have hzero := word2_gt2Zero (m + 1) (l - 1) (by rw [hlen_w1']; omega) hgt
        have hl_eq : l - 1 + 1 = l := by omega
        rw [hl_eq] at hzero
        change w1.getD l 0 = 0 at hzero
        omega
    · intro x hx
      have hsq : EndsSq (word [2] m ++ [x]) := next_spec_lt_endsSq (word [2] m) hx
      exact endsSq_append_left [k] (word [2] m ++ [x]) hsq

theorem main_proof : ∀ k : ℕ, 2 < k → ∀ i : ℕ, s [k, 2] (i + 1) = s [2] i := by
  intro k hk i
  unfold s
  rw [word_k2_eq k hk (i + 1), getD_cons_succ]
  have hlen : i < (word [2] i).length := by rw [word_length]; simp
  rw [word, getD_append_left hlen]

end A356678Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a356678.main :=
  A356678Proof.main_proof

