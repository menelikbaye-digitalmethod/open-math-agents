import OMAStatements.S_mo_430834

/-!
The spanning subgraph uses the shuffle-exchange construction of Feldmann and
Mysliwietz (1996), DOI 10.1007/BF01184811. We use lists with the exchange bit
last. A cut removes the outgoing left shift, and each active body retains its
exchange edge. Gray-code moves connect words in each block.
-/

namespace Proof_S_mo_430834

open OMA.S_mo_430834

private abbrev Z (n : ℕ) := List.replicate n false
private abbrev T (n : ℕ) := List.replicate n true

private def firstOne : List Bool → Option ℕ
  | [] => none
  | true :: _ => some 0
  | false :: l => (firstOne l).map Nat.succ

@[simp] private theorem firstOne_prefix (j : ℕ) (u : List Bool) :
    firstOne (Z j ++ true :: u) = some j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, firstOne, ih]

@[simp] private theorem firstOne_zeros (j : ℕ) : firstOne (Z j) = none := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, firstOne, ih]

private theorem firstOne_spec {l : List Bool} {j : ℕ} (h : firstOne l = some j) :
    ∃ u, l = Z j ++ true :: u := by
  induction l generalizing j with
  | nil => simp [firstOne] at h
  | cons a l ih =>
    cases a
    · cases e : firstOne l with
      | none => simp [firstOne, e] at h
      | some k =>
        have hj : k + 1 = j := by simpa [firstOne, e] using h
        obtain ⟨u, rfl⟩ := ih e
        exact ⟨u, by simp [← hj, List.replicate_succ]⟩
    · have hj : j = 0 := by simpa [firstOne] using h.symm
      subst j
      exact ⟨l, rfl⟩

private def mono (l : List Bool) : Prop := l.Pairwise (fun a b => a = true ∨ b = false)

private theorem mono_reps (i j : ℕ) : mono (T i ++ Z j) := by
  induction i with
  | zero =>
    simp [mono, List.pairwise_replicate]
  | succ i ih => simpa [List.replicate_succ, mono] using ih

private theorem mono_spec {l : List Bool} (h : mono l) :
    ∃ i j, l = T i ++ Z j := by
  induction l with
  | nil => exact ⟨0, 0, rfl⟩
  | cons a l ih =>
    cases a
    · have hall : ∀ x ∈ l, x = false := by simpa [mono] using (List.pairwise_cons.mp h).1
      have he : l = Z l.length := List.eq_replicate_of_mem hall
      exact ⟨0, l.length + 1, by simpa [List.replicate_succ] using congrArg (false :: ·) he⟩
    · obtain ⟨i, j, rfl⟩ := ih (List.pairwise_cons.mp h).2
      exact ⟨i + 1, j, by simp [List.replicate_succ]⟩

private theorem not_mono_of_01 (a b c : List Bool) :
    ¬ mono (a ++ false :: b ++ true :: c) := by
  simp [mono, List.pairwise_append]

/-- The head bit is followed by an odd run of zeros and then a one. -/
private def isBlock (l : List Bool) : Prop :=
  ∃ j, firstOne l.tail = some j ∧ j % 2 = 1

/-- A left shift of a word whose body satisfies `isBlock` has this body. -/
private def isBack (l : List Bool) : Prop :=
  ∃ j, firstOne l = some j ∧ j % 2 = 1 ∧ j + 1 < l.length

private def cut (l : List Bool) : Prop :=
  isBlock l.dropLast ∨ ∃ u, mono u ∧ l = u ++ [false]

private def active (l : List Bool) : Prop := isBlock l ∨ isBack l ∨ mono l

@[simp] private theorem block_shape (a : Bool) (j : ℕ) (u : List Bool) :
    isBlock (a :: Z j ++ true :: u) ↔ j % 2 = 1 := by simp [isBlock]

@[simp] private theorem back_shape (j : ℕ) (u : List Bool) :
    isBack (Z j ++ true :: u) ↔ j % 2 = 1 ∧ u ≠ [] := by
  simp [isBack, List.length_pos_iff]

@[simp] private theorem not_back_true (u : List Bool) : ¬ isBack (true :: u) := by
  simp [isBack, firstOne]

private theorem block_spec {l : List Bool} (h : isBlock l) :
    ∃ a j u, j % 2 = 1 ∧ l = a :: Z j ++ true :: u := by
  obtain ⟨j, hj, ho⟩ := h
  cases l with
  | nil => simp [firstOne] at hj
  | cons a l =>
    obtain ⟨u, hu⟩ := firstOne_spec hj
    exact ⟨a, j, u, ho, congrArg (a :: ·) hu⟩

private theorem back_spec {l : List Bool} (h : isBack l) :
    ∃ j u, j % 2 = 1 ∧ u ≠ [] ∧ l = Z j ++ true :: u := by
  obtain ⟨j, hj, ho, hl⟩ := h
  obtain ⟨u, rfl⟩ := firstOne_spec hj
  exact ⟨j, u, ho, by simpa [List.length_pos_iff] using hl, rfl⟩

@[simp] private theorem cut_snoc (u : List Bool) (b : Bool) :
    cut (u ++ [b]) ↔ isBlock u ∨ (mono u ∧ b = false) := by
  simp [cut]

private inductive Move : List Bool → List Bool → Prop
  | shift (a : Bool) (u : List Bool) (h : ¬ cut (a :: u)) : Move (a :: u) (u ++ [a])
  | flip (u : List Bool) (h : active u) : Move (u ++ [false]) (u ++ [true])

private def H : SimpleGraph (List Bool) := SimpleGraph.fromRel Move

private abbrev Reach := H.Reachable

private theorem step {u v : List Bool} (h : Move u v) : Reach u v := by
  by_cases e : u = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact (show H.Adj u v from (SimpleGraph.fromRel_adj _ _ _).2 ⟨e, Or.inl h⟩).reachable

private theorem left (a : Bool) (u : List Bool) (h : ¬ cut (a :: u)) :
    Reach (a :: u) (u ++ [a]) := step (.shift a u h)

private theorem right (a : Bool) (u : List Bool) (h : ¬ cut (a :: u)) :
    Reach (u ++ [a]) (a :: u) := (left a u h).symm

private theorem exchange (u : List Bool) (h : active u) (b : Bool) :
    Reach (u ++ [b]) (u ++ [!b]) := by
  cases b
  · exact step (.flip u h)
  · exact (step (.flip u h)).symm



@[simp] private theorem rep_snoc (b : Bool) (n : ℕ) :
    List.replicate (n+1) b = List.replicate n b ++ [b] := by
  rw [List.replicate_add]
  rfl

private theorem rep_cons (b : Bool) (n : ℕ) :
    List.replicate (n+1) b = b :: List.replicate n b := List.replicate_succ

private theorem exists_snoc {l : List Bool} (h : l ≠ []) :
    ∃ u b, l = u ++ [b] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton u b _ => exact ⟨u, b, rfl⟩

private theorem mono_part {u v : List Bool} (h : mono (u ++ v)) : mono v :=
  (List.pairwise_append.mp h).2.1

private theorem no_mono_marker (a : List Bool) {j : ℕ} (hj : 0 < j) (u : List Bool) :
    ¬ mono (a ++ Z j ++ true :: u) := by
  cases j with
  | zero => omega
  | succ j =>
    simpa only [rep_cons, List.append_assoc] using not_mono_of_01 a (Z j) u

private theorem free_run (a : Bool) {j : ℕ} (hj : j % 2 = 0) (u : List Bool) (b : Bool)
    (hm : b = true ∨ ¬ mono (a :: Z j ++ true :: u)) :
    ¬ cut ((a :: Z j ++ true :: u) ++ [b]) := by
  rw [cut_snoc, block_shape, not_or]
  constructor
  · omega
  · rcases hm with rfl | hm
    · simp
    · exact fun h => hm h.1

private theorem free_pos_run (a : Bool) {j : ℕ} (hj : j % 2 = 0) (hp : 0 < j)
    (u : List Bool) (b : Bool) :
    ¬ cut ((a :: Z j ++ true :: u) ++ [b]) :=
  free_run a hj u b (Or.inr (no_mono_marker [a] hp u))

private theorem free_second_true (a : Bool) (u : List Bool) (b : Bool)
    (hm : b = true ∨ ¬ mono (a :: true :: u)) : ¬ cut ((a :: true :: u) ++ [b]) :=
  free_run a (j := 0) (by decide) u b hm

private theorem free_start_true (a : Bool) (u : List Bool) (b : Bool)
    (hm : b = true ∨ ¬ mono (a :: true :: u)) :
    Reach ((a :: true :: u) ++ [b]) ((true :: u) ++ [b, a]) := by
  simpa [List.append_assoc] using left a ((true :: u) ++ [b]) (free_second_true a u b hm)

private theorem exchange_block (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (u : List Bool) (b : Bool) :
    Reach ((a :: Z j ++ true :: u) ++ [b]) ((a :: Z j ++ true :: u) ++ [!b]) :=
  exchange _ (Or.inl ((block_shape a j u).2 hj)) b

private theorem exchange_back {j : ℕ} (hj : j % 2 = 1) (u : List Bool) (hu : u ≠ []) (b : Bool) :
    Reach ((Z j ++ true :: u) ++ [b]) ((Z j ++ true :: u) ++ [!b]) :=
  exchange _ (Or.inr (Or.inl ((back_shape j u).2 ⟨hj, hu⟩))) b

private theorem exchange_mono (i j : ℕ) (b : Bool) :
    Reach ((T i ++ Z j) ++ [b]) ((T i ++ Z j) ++ [!b]) :=
  exchange _ (Or.inr (Or.inr (mono_reps i j))) b

private def block (a : Bool) (j : ℕ) (u : List Bool) (b : Bool) :=
  (a :: Z j ++ true :: u) ++ [b]

private theorem block_exchange (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (u : List Bool) (b c : Bool) : Reach (block a j u b) (block a j u c) := by
  cases b <;> cases c
  · rfl
  · exact exchange_block a hj u false
  · exact exchange_block a hj u true
  · rfl

/-- Flipping the last bit and flipping the bit immediately before the last
zero suffice to connect all lists of a fixed length. -/
private theorem gray_connected {R : List Bool → List Bool → Prop}
    (hr : ∀ u, R u u) (hs : ∀ {u v}, R u v → R v u)
    (ht : ∀ {u v w}, R u v → R v w → R u w) {k : ℕ}
    (hLast : ∀ u b, u.length + 1 = k → R (u ++ [b]) (u ++ [!b]))
    (hSkip : ∀ u b q, u.length + q + 2 = k →
      R (u ++ b :: false :: T q) (u ++ (!b) :: false :: T q))
    {u v : List Bool} (hu : u.length = k) (hv : v.length = k) : R u v := by
  induction k generalizing R u v with
  | zero =>
    simp at hu hv
    subst u
    subst v
    exact hr _
  | succ k ih =>
    obtain ⟨u', a, rfl⟩ := exists_snoc (l := u) (by rintro rfl; simp at hu)
    obtain ⟨v', b, rfl⟩ := exists_snoc (l := v) (by rintro rfl; simp at hv)
    have toTrue (w : List Bool) (c : Bool) (hw : w.length + 1 = k + 1) :
        R (w ++ [c]) (w ++ [true]) := by
      cases c
      · exact hLast _ _ hw
      · exact hr _
    refine ht (toTrue u' a (by simpa using hu)) (ht ?_ (hs (toTrue v' b (by simpa using hv))))
    apply ih (R := fun x y => R (x ++ [true]) (y ++ [true]))
    · exact fun _ => hr _
    · exact hs
    · exact ht
    · intro w x hx
      apply ht (hs (hLast (w ++ [x]) false (by simp; omega)))
      apply ht ?_ (hLast (w ++ [!x]) false (by simp; omega))
      simpa [List.append_assoc] using hSkip w x 0 (by omega)
    · intro w x q hx
      simpa [rep_snoc, List.append_assoc] using hSkip w x (q + 1) (by omega)
    · simpa using hu
    · simpa using hv


private theorem block_flip_last (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (u : List Bool) (b : Bool) (ha : a = true ∨ u ≠ []) :
    Reach (block a j (u ++ [b]) true) (block a j (u ++ [!b]) true) := by
  have hp : 0 < j := by omega
  have go (c : Bool) :
      Reach (block a j (u ++ [c]) true) ((false :: a :: Z j ++ true :: u) ++ [c]) := by
    refine (block_exchange a hj _ true false).trans ?_
    have hc : ¬ cut ((false :: a :: Z j ++ true :: u) ++ [c]) := by
      cases a
      · simpa only [rep_cons] using
          free_pos_run false (j := j + 1) (by omega) (by omega) u c
      · exact free_second_true false (Z j ++ true :: u) c
          (Or.inr (not_mono_of_01 [] [] (Z j ++ true :: u)))
    simpa only [block, List.append_assoc, List.cons_append] using
      right false ((a :: Z j ++ true :: u) ++ [c]) hc
  have swap :
      Reach ((false :: a :: Z j ++ true :: u) ++ [b])
        ((false :: a :: Z j ++ true :: u) ++ [!b]) := by
    cases a
    · have hu : u ≠ [] := ha.resolve_left (by decide)
      simpa only [rep_cons] using exchange_back (j := j + 2) (by omega) u hu b
    · have hu : Z j ++ true :: u ≠ [] := by simp
      simpa only [rep_cons, List.replicate_zero, List.nil_append, List.cons_append] using
        exchange_back (j := 1) (by decide) (Z j ++ true :: u) hu b
  exact (go b).trans (swap.trans (go (!b)).symm)

/-- Move the trailing ones past the front of the word by right shifts. -/
private theorem move_ones_to_front (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (v : List Bool) (b : Bool) (k q : ℕ) :
    Reach (T k ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T q)
      (T (q+k) ++ (a :: Z j ++ true :: (v ++ [b, false]))) := by
  induction q generalizing k with
  | zero => simp
  | succ q ih =>
    have e : T (q+1+k) = T (q+(k+1)) := congrArg T (by omega)
    rw [e]
    refine SimpleGraph.Reachable.trans ?_ (ih (k+1))
    let w := T k ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T q
    have e1 : T k ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T (q+1) = w ++ [true] := by
      simp [w, List.append_assoc]
    have e2 : T (k+1) ++ (a :: Z j ++ true :: (v ++ [b, false])) ++ T q = true :: w := by
      simp only [w, rep_cons, List.cons_append]
    rw [e1, e2]
    apply right
    obtain ⟨r, c, hr⟩ := exists_snoc (l := v ++ [b, false] ++ T q) (by simp)
    have ew : w = (T k ++ (a :: Z j ++ true :: r)) ++ [c] := by
      unfold w
      simp only [List.append_assoc, List.cons_append] at hr ⊢
      rw [hr]
    rw [ew, ← List.cons_append]
    cases k with
    | zero =>
      cases a
      · simpa only [rep_cons, List.replicate_zero, List.nil_append, List.cons_append] using
          free_pos_run true (j := j+1) (by omega) (by omega) r c
      · simpa only [List.replicate_zero, List.nil_append, List.cons_append] using
          free_second_true true (Z j ++ true :: r) c
            (Or.inr (no_mono_marker [true, true] (j := j) (by omega) r))
    | succ k =>
      have hm : ¬ mono (true :: true :: T k ++ (a :: Z j ++ true :: r)) := by
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using
          no_mono_marker ([true, true] ++ T k ++ [a]) (j := j) (by omega) r
      simpa only [rep_cons, List.cons_append] using
        free_second_true true (T k ++ (a :: Z j ++ true :: r)) c (Or.inr hm)

private theorem block_flip_before_zero (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    (v : List Bool) (b : Bool) (q : ℕ) :
    Reach (block a j (v ++ b :: false :: T q) true)
      (block a j (v ++ (!b) :: false :: T q) true) := by
  let p := a :: Z j ++ true :: v
  have go (c : Bool) :
      Reach (block a j (v ++ c :: false :: T q) true)
        ((false :: T (q+1) ++ p) ++ [c]) := by
    have h1 : Reach (block a j (v ++ c :: false :: T q) true)
        (T (q+1) ++ p ++ [c, false]) := by
      simpa [block, p, List.append_assoc] using move_ones_to_front a hj v c 0 (q+1)
    refine h1.trans ?_
    have hm : ¬ mono (false :: true :: (T q ++ p)) := not_mono_of_01 [] [] _
    simpa only [rep_cons, List.cons_append, List.nil_append, List.append_assoc] using
      right false ((true :: (T q ++ p)) ++ [c]) (free_second_true false _ c (Or.inr hm))
  have hswap :
      Reach ((false :: T (q+1) ++ p) ++ [b]) ((false :: T (q+1) ++ p) ++ [!b]) := by
    simpa only [rep_cons, List.replicate_zero, List.nil_append, List.cons_append] using
      exchange_back (j := 1) (by decide) (T q ++ p) (by simp [p]) b
  exact (go b).trans (hswap.trans (go (!b)).symm)

private theorem block_connected (a : Bool) {j : ℕ} (hj : j % 2 = 1)
    {u v : List Bool} (hlen : u.length = v.length)
    (ha : a = true ∨ u.length ≠ 1) (b c : Bool) :
    Reach (block a j u b) (block a j v c) := by
  refine (block_exchange a hj _ b true).trans
    (SimpleGraph.Reachable.trans ?_ (block_exchange a hj _ true c))
  apply gray_connected (R := fun x y => Reach (block a j x true) (block a j y true))
    (fun _ => .rfl) (fun h => h.symm) (fun h h' => h.trans h')
    (k := u.length)
  · intro w x hx
    apply block_flip_last a hj
    rcases ha with h | h
    · exact Or.inl h
    · apply Or.inr
      rintro rfl
      simp at hx
      omega
  · intro w x q _
    exact block_flip_before_zero a hj w x q
  · rfl
  · exact hlen.symm



/-- The monotone bodies connect the blocks at their ends. -/
private def pWord (i j : ℕ) (b : Bool) := (T i ++ Z j) ++ [b]
private def vWord (i j : ℕ) (b : Bool) := (T i ++ Z j ++ [true]) ++ [b]

private theorem p_exchange (i j : ℕ) (b c : Bool) :
    Reach (pWord i j b) (pWord i j c) := by
  cases b <;> cases c
  · rfl
  · exact exchange_mono i j false
  · exact exchange_mono i j true
  · rfl

private theorem mono_not_block {u : List Bool} (h : mono u) : ¬ isBlock u := by
  intro hb
  obtain ⟨a,j,r,hj,rfl⟩ := block_spec hb
  exact no_mono_marker [a] (by omega : 0 < j) r h

private theorem free_mono_true (i j : ℕ) : ¬ cut (pWord i j true) := by
  rw [pWord, cut_snoc]
  simp [mono_not_block (mono_reps i j)]

private theorem from_p_true (i j : ℕ) :
    Reach (pWord (i+1) j true) (vWord i j true) := by
  have h := free_mono_true (i+1) j
  simp only [pWord, rep_cons, List.cons_append] at h
  simpa only [pWord, vWord, rep_cons, List.cons_append, List.append_assoc, List.nil_append] using
    left true ((T i ++ Z j) ++ [true]) h

private theorem from_p_false (i j : ℕ) (hij : 0 < i+j) :
    Reach (pWord (i+1) (j+1) false) (vWord (i+1) j false) := by
  let u := T i ++ Z j
  have hu : u ≠ [] := by
    intro e
    have hl := congrArg List.length e
    simp [u] at hl
    omega
  have h1 : Reach (pWord (i+1) (j+1) false) ((false :: true :: u) ++ [false]) := by
    simpa only [pWord, u, rep_cons (b := true), rep_snoc (b := false),
      List.cons_append, List.append_assoc] using
      right false ((true :: u) ++ [false])
        (free_second_true false u false (Or.inr (not_mono_of_01 [] [] u)))
  have h2 : Reach ((false :: true :: u) ++ [false]) ((false :: true :: u) ++ [true]) := by
    simpa only [rep_cons, List.replicate_zero, List.nil_append, List.cons_append, Bool.not_false] using
      exchange_back (j := 1) (by decide) u hu false
  have h3 : Reach ((false :: true :: u) ++ [true]) (vWord (i+1) j false) := by
    simpa only [vWord, u, rep_cons, List.cons_append, List.append_assoc, List.nil_append] using
      free_start_true false u true (Or.inl rfl)
  exact h1.trans (h2.trans h3)

private theorem free_two_ones (a b : List Bool) {j : ℕ} (hj : 0 < j) (hb : b ≠ []) :
    ¬ cut (true :: true :: a ++ Z j ++ true :: b) := by
  obtain ⟨u,c,rfl⟩ := exists_snoc hb
  have hm : ¬ mono (true :: true :: a ++ Z j ++ true :: u) := by
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using
      no_mono_marker ([true,true] ++ a) hj u
  simpa only [List.cons_append, List.append_assoc] using
    free_second_true true (a ++ Z j ++ true :: u) c (Or.inr hm)

private theorem scan_leading_ones (j : ℕ) (hj : 0 < j) (b : Bool) (i k t : ℕ) :
    Reach (T (k+(i+1)) ++ Z j ++ [true,b] ++ T t)
      (T (i+1) ++ Z j ++ [true,b] ++ T (t+k)) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hk : k+1+(i+1) = (k+(i+1))+1 := by omega
    have ht : t+(k+1) = (t+1)+k := by omega
    rw [hk, ht]
    refine SimpleGraph.Reachable.trans ?_ (ih (t+1))
    have hcut : ¬ cut (true :: (T (k+(i+1)) ++ Z j ++ [true,b] ++ T t)) := by
      rw [show k+(i+1) = (k+i)+1 by omega]
      simpa only [rep_cons, List.cons_append, List.nil_append, List.append_assoc] using
        free_two_ones (T (k+i)) (b :: T t) hj (by simp)
    simpa only [rep_cons (b := true) (n := k+(i+1)),
      rep_snoc (b := true) (n := t), List.cons_append, List.append_assoc] using
      left true (T (k+(i+1)) ++ Z j ++ [true,b] ++ T t) hcut

private theorem scan_v (i j : ℕ) (hj : 0 < j) (b : Bool) :
    Reach (vWord (i+1) j b) (true :: Z j ++ true :: b :: T i) := by
  simpa only [vWord, Nat.add_zero, Nat.zero_add, List.replicate_zero,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
    rep_cons (b := true) (n := 0)] using
    scan_leading_ones j hj b 0 i 0

private theorem v_to_block_one (i j : ℕ) (hj : j % 2 = 1) (b : Bool) :
    Reach (vWord (i+2) j b) (block true j (b :: T i) true) := by
  simpa only [block, rep_snoc (b := true) (n := i), List.cons_append,
    List.append_assoc] using scan_v (i+1) j (by omega) b

private theorem v_to_block_zero (i j : ℕ) (hj : j % 2 = 1) (b : Bool) :
    Reach (vWord (i+1) (j+1) b) (block false j (b :: T i) true) := by
  refine (scan_v i (j+1) (by omega) b).trans ?_
  let u := Z (j+1) ++ true :: b :: T i
  have hc : ¬ cut (true :: u) := by
    cases i with
    | zero =>
      simpa only [u, List.replicate_zero, List.cons_append, List.append_assoc, List.nil_append] using
        free_pos_run true (j := j+1) (by omega) (by omega) [] b
    | succ i =>
      simpa only [u, rep_snoc (b := true) (n := i), List.cons_append,
        List.append_assoc] using
        free_pos_run true (j := j+1) (by omega) (by omega) (b :: T i) true
  simpa only [u, block, rep_cons (b := false) (n := j), List.cons_append,
    List.append_assoc] using left true u hc

private theorem v_connected (i j : ℕ) (h : i ≠ 0 ∨ j % 2 = 1 ∨ j = 0) :
    Reach (vWord (i+1) j false) (vWord (i+1) j true) := by
  by_cases hj0 : j = 0
  · subst j
    simpa only [vWord, pWord, List.replicate_zero, List.nil_append, List.append_nil,
      ← rep_snoc (b := true) (n := i+1)] using p_exchange (i+2) 0 false true
  by_cases hj : j % 2 = 1
  · cases i with
    | zero =>
      simpa only [vWord, block, rep_cons, List.replicate_zero, List.nil_append,
        List.cons_append, List.append_nil] using block_exchange true hj [] false true
    | succ i =>
      exact (v_to_block_one i j hj false).trans (SimpleGraph.Reachable.trans
        (block_connected true hj (u := false :: T i) (v := true :: T i) (by simp)
          (Or.inl rfl) true true) (v_to_block_one i j hj true).symm)
  · have hi : i ≠ 0 := h.resolve_right (by omega)
    obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
    have hk : k % 2 = 1 := by omega
    exact (v_to_block_zero i k hk false).trans (SimpleGraph.Reachable.trans
      (block_connected false hk (u := false :: T i) (v := true :: T i) (by simp)
        (Or.inr (by simp [hi])) true true) (v_to_block_zero i k hk true).symm)



private theorem zero_to_v (j : ℕ) : Reach (Z (j+2)) (vWord 0 j false) := by
  have h1 : Reach (Z (j+2)) (pWord 0 (j+1) true) := by
    simpa only [pWord, List.replicate_zero, List.nil_append,
      rep_snoc (b := false) (n := j+1)] using p_exchange 0 (j+1) false true
  have hc : ¬ cut (false :: (Z j ++ [true])) := by
    simpa only [pWord, List.replicate_zero, List.nil_append, rep_cons, List.cons_append] using
      free_mono_true 0 (j+1)
  exact h1.trans (by
    simpa only [pWord, vWord, List.replicate_zero, List.nil_append,
      rep_cons (b := false) (n := j), List.cons_append] using
      left false (Z j ++ [true]) hc)

private theorem v_zero_even (k : ℕ) (b : Bool) :
    vWord 0 (k+1) b = block false k [] b := by
  simp only [vWord, block, List.replicate_zero, List.nil_append,
    rep_cons (b := false) (n := k), List.cons_append]

private theorem v_zero_odd (k : ℕ) (hk : k % 2 = 1) (b : Bool) :
    Reach (vWord 0 (k+2) b) (block false k [b] false) := by
  have hc : ¬ cut (false :: (Z (k+1) ++ [true,b])) := by
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using
      free_pos_run false (j := k+1) (by omega) (by omega) [] b
  simpa only [vWord, block, List.replicate_zero, List.nil_append, rep_cons (b := false),
    List.cons_append, List.append_assoc] using left false (Z (k+1) ++ [true,b]) hc

private theorem v_zero_odd_join (k : ℕ) (hk : k % 2 = 1) (b : Bool) :
    Reach (block false k [b] false) (vWord 1 (k+1) b) := by
  refine (block_exchange false hk [b] false true).trans ?_
  have hc : ¬ cut (true :: (Z (k+1) ++ [true,b])) := by
    simpa only [List.cons_append, List.append_assoc, List.nil_append] using
      free_pos_run true (j := k+1) (by omega) (by omega) [] b
  simpa only [vWord, block, List.replicate_zero, List.nil_append, rep_cons (b := false),
    rep_cons (b := true) (n := 0), List.cons_append, List.append_assoc] using
    right true (Z (k+1) ++ [true,b]) hc

private theorem p_next (i j : ℕ) (h : 2 ≤ i+j) :
    Reach (pWord i (j+1) false) (pWord (i+1) j false) := by
  cases i with
  | zero =>
    have h0 : pWord 0 (j+1) false = Z (j+2) := by
      simpa only [pWord, List.replicate_zero, List.nil_append] using
        (rep_snoc false (j+1)).symm
    rw [h0]
    by_cases hj : j % 2 = 0
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      refine (zero_to_v (k+1)).trans ?_
      have hf : Reach (vWord 0 (k+1) false) (vWord 0 (k+1) true) := by
        simp only [v_zero_even]
        exact block_exchange false (by omega) [] false true
      exact hf.trans ((from_p_true 0 (k+1)).symm.trans (p_exchange 1 (k+1) true false))
    · obtain ⟨k,rfl⟩ : ∃ k, j = k+2 := ⟨j-2, by omega⟩
      have hk : k % 2 = 1 := by omega
      exact (zero_to_v (k+2)).trans ((v_zero_odd k hk false).trans
        ((v_zero_odd_join k hk false).trans (from_p_false 0 (k+1) (by omega)).symm))
  | succ i =>
    by_cases he : i ≠ 0 ∨ j % 2 = 1 ∨ j = 0
    · exact (from_p_false i j (by omega)).trans ((v_connected i j he).trans
        ((from_p_true (i+1) j).symm.trans (p_exchange (i+2) j true false)))
    · have hi : i = 0 := by omega
      subst i
      obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
      have hk : k % 2 = 1 := by omega
      exact (p_exchange 1 (k+2) false true).trans ((from_p_true 0 (k+2)).trans
        ((v_zero_odd k hk true).trans ((v_zero_odd_join k hk true).trans
        ((from_p_true 1 (k+1)).symm.trans (p_exchange 2 (k+1) true false)))))

private theorem p_from_zero (i j : ℕ) (b : Bool) (hn : 4 ≤ i+j+1) :
    Reach (Z (i+j+1)) (pWord i j b) := by
  refine SimpleGraph.Reachable.trans ?_ (p_exchange i j false b)
  induction i generalizing j with
  | zero =>
    have e : pWord 0 j false = Z (j+1) := by
      simpa only [pWord, List.replicate_zero, List.nil_append] using (rep_snoc false j).symm
    simp [e]
  | succ i ih =>
    have e : i+1+j+1 = i+(j+1)+1 := by omega
    rw [e]
    exact (ih (j+1) (by omega)).trans (p_next i j (by omega))

private theorem block_from_zero (a : Bool) {j : ℕ} (hj : j % 2 = 1) (u : List Bool) (b : Bool)
    (hn : 4 ≤ j+u.length+3) :
    Reach (Z (j+u.length+3)) (block a j u b) := by
  cases a
  · cases u with
    | nil =>
      simpa only [List.length_nil, Nat.add_zero, v_zero_even] using
        (zero_to_v (j+1)).trans ((v_zero_even j false) ▸ block_exchange false hj [] false b)
    | cons c u =>
      by_cases hu : u = []
      · subst u
        have h0 : Reach (Z (j+1+3)) (vWord 0 (j+2) c) := by
          cases c
          · simpa only [show j+1+3 = j+2+2 by omega] using zero_to_v (j+2)
          · have hp := p_from_zero 1 (j+2) true (by omega)
            simpa only [show j+1+3 = 1+(j+2)+1 by omega] using
              hp.trans (from_p_true 0 (j+2))
        exact h0.trans ((v_zero_odd j hj c).trans (block_exchange false hj [c] false b))
      · let i := u.length
        have hi : 0 < i := List.length_pos_iff.mpr hu
        have h0 := p_from_zero (i+1) (j+2) false (by omega)
        have h1 := from_p_false i (j+1) (by omega)
        have h2 := v_to_block_zero i j hj false
        have h3 := block_connected false hj
          (u := false :: T i) (v := c :: u) (by simp [i])
          (Or.inr (by simp; omega)) true b
        rw [show j+(c::u).length+3 = i+1+(j+2)+1 by simp [i]; omega]
        exact h0.trans (h1.trans (h2.trans h3))
  · cases u with
    | nil =>
      have h0 := p_from_zero 1 (j+1) false (by omega)
      have h1 := from_p_false 0 j (by omega)
      have e : vWord 1 j false = block true j [] false := by
        simp only [vWord, block, rep_cons (b := true) (n := 0),
          List.replicate_zero, List.nil_append, List.cons_append]
      rw [e] at h1
      rw [show j+([] : List Bool).length+3 = 1+(j+1)+1 by simp; omega]
      exact h0.trans (h1.trans (block_exchange true hj [] false b))
    | cons c u =>
      let i := u.length
      have h0 := p_from_zero (i+2) (j+1) false (by omega)
      have h1 := from_p_false (i+1) j (by omega)
      have h2 := v_to_block_one i j hj false
      have h3 := block_connected true hj
        (u := false :: T i) (v := c :: u) (by simp [i]) (Or.inl rfl) true b
      rw [show j+(c::u).length+3 = i+2+(j+1)+1 by simp [i]; omega]
      exact h0.trans (h1.trans (h2.trans h3))


private theorem move_spec {u v : List Bool} (h : Move u v) :
    (∃ a w, u = a :: w ∧ v = w ++ [a] ∧ ¬ cut u) ∨
    (∃ w, u = w ++ [false] ∧ v = w ++ [true] ∧ active w) := by
  cases h with
  | shift a w hc => exact Or.inl ⟨a, w, rfl, rfl, hc⟩
  | flip w h => exact Or.inr ⟨w, rfl, rfl, h⟩

private theorem adj_length {u v : List Bool} (h : H.Adj u v) : u.length = v.length := by
  have same {u v} (m : Move u v) : List.length u = List.length v := by
    cases m <;> simp
  rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with m | m
  · exact same m
  · exact (same m).symm

private theorem support_length {u v : List Bool} (p : H.Walk u v)
    {w : List Bool} (hw : w ∈ p.support) : w.length = u.length := by
  induction p with
  | nil => exact congrArg List.length (List.mem_singleton.mp hw)
  | cons h p ih =>
    rcases List.mem_cons.mp hw with e | hm
    · rw [e]
    · exact (ih hm).trans (adj_length h).symm

private theorem firstOne_some {w : List Bool} (h : true ∈ w) : ∃ j, firstOne w = some j := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    cases a
    · have h' : true ∈ w := by simpa using h
      obtain ⟨j,hj⟩ := ih h'
      exact ⟨j+1, by simp [firstOne, hj]⟩
    · exact ⟨0, rfl⟩

/-- In a mixed word, rotate an occurrence of zero followed by one to the
second and third positions. The resulting word has a cut. -/
private theorem mixed_rotates_to_cut {w : List Bool} (hn : 4 ≤ w.length)
    (hz : false ∈ w) (ht : true ∈ w) :
    ∃ i, cut (w.rotate i) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hz
  have ha : List.IsRotated (p ++ false :: q) (false :: q ++ p) :=
    ⟨p.length, by simpa only [List.cons_append] using
      List.rotate_append_length_eq p (false :: q)⟩
  have hb : true ∈ false :: q ++ p := by
    simpa [List.mem_append, or_comm] using ht
  obtain ⟨j,hj⟩ := firstOne_some hb
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [firstOne] at hj
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1, by omega⟩
  obtain ⟨u,hu⟩ := firstOne_spec hj
  have hb' : List.IsRotated (false :: q ++ p) (false :: true :: (u ++ Z k)) := by
    refine ⟨k, ?_⟩
    rw [hu]
    simpa only [rep_snoc (b := false) (n := k), List.append_assoc, List.cons_append,
      List.nil_append, List.length_replicate] using List.rotate_append_length_eq (Z k) (false :: true :: u)
  generalize eu : u ++ Z k = v at hb'
  have hlen : 2 ≤ v.length := by
    obtain ⟨i,hi⟩ := ha.trans hb'
    have e := congrArg List.length hi
    simp only [List.length_rotate, List.length_append, List.length_cons] at e hn
    omega
  obtain ⟨s,c,hs⟩ := exists_snoc (l := v) (by rintro rfl; simp at hlen)
  rw [hs] at hb' hlen
  obtain ⟨r,b,rfl⟩ := exists_snoc (l := s) (by rintro rfl; simp at hlen)
  have hc : List.IsRotated (false :: true :: (r ++ [b]) ++ [c])
      ((c :: false :: true :: r) ++ [b]) := by
    refine ⟨(false :: true :: (r ++ [b])).length, ?_⟩
    simpa only [List.cons_append, List.nil_append] using
      List.rotate_append_length_eq (false :: true :: (r ++ [b])) [c]
  obtain ⟨i,hi⟩ := ha.trans (hb'.trans hc)
  refine ⟨i, ?_⟩
  rw [hi, cut_snoc]
  exact Or.inl ((block_shape c 1 r).2 (by decide))

private theorem reach_cut {w : List Bool} {i : ℕ} (h : cut (w.rotate i)) :
    ∃ u, Reach w u ∧ cut u := by
  induction i generalizing w with
  | zero => exact ⟨w, .rfl, by simpa using h⟩
  | succ i ih =>
    by_cases hw : cut w
    · exact ⟨w, .rfl, hw⟩
    · have hrot : Reach w (w.rotate 1) := by
        cases w with
        | nil => simp
        | cons a u => simpa using left a u hw
      have h' : cut ((w.rotate 1).rotate i) := by
        simpa only [List.rotate_rotate, Nat.add_comm 1 i] using h
      obtain ⟨u, hu, hc⟩ := ih h'
      exact ⟨u,hrot.trans hu,hc⟩

private theorem cut_from_zero {l : List Bool} (hl : 4 ≤ l.length) (h : cut l) :
    Reach (Z l.length) l := by
  obtain ⟨u,b,rfl⟩ := exists_snoc (l := l) (by rintro rfl; simp at hl)
  rcases (cut_snoc _ _).mp h with hf | ⟨hp,_⟩
  · obtain ⟨a,j,v,hj,rfl⟩ := block_spec hf
    have he : ((a :: Z j ++ true :: v) ++ [b]).length = j+v.length+3 := by simp; omega
    rw [he] at hl ⊢
    exact block_from_zero a hj v b hl
  · obtain ⟨i,j,rfl⟩ := mono_spec hp
    simpa only [pWord, List.length_append, List.length_replicate, List.length_singleton] using
      p_from_zero i j b (by simpa only [List.length_append, List.length_replicate,
        List.length_singleton] using hl)

private theorem constant_one_from_zero (n : ℕ) (hn : 4 ≤ n) : Reach (Z n) (T n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  simpa only [pWord, List.replicate_zero, List.append_nil, Nat.add_zero,
    ← rep_snoc (b := true) (n := k)] using p_from_zero k 0 true (by omega)

private theorem large_connected {w : List Bool} (hn : 4 ≤ w.length) :
    Reach (Z w.length) w := by
  by_cases hz : false ∈ w
  · by_cases ht : true ∈ w
    · obtain ⟨i,hi⟩ := mixed_rotates_to_cut hn hz ht
      obtain ⟨u,⟨p⟩,hc⟩ := reach_cut hi
      have he : u.length = w.length := support_length p p.end_mem_support
      have r := cut_from_zero (he.symm ▸ hn) hc
      exact (he ▸ r).trans p.reachable.symm
    · have he : w = Z w.length := List.eq_replicate_of_mem (by
        intro x hx
        cases x
        · rfl
        · exact (ht hx).elim)
      conv_rhs => rw [he]
  · have he : w = T w.length := List.eq_replicate_of_mem (by
      intro x hx
      cases x
      · exact (hz hx).elim
      · rfl)
    conv_rhs => rw [he]
    exact constant_one_from_zero w.length hn

private theorem snoc_inj {u v : List Bool} {b c : Bool} (h : u ++ [b] = v ++ [c]) :
    u = v ∧ b = c := by
  rcases List.append_inj' h (by simp) with ⟨e, f⟩
  exact ⟨e, by simpa using f⟩

private theorem adj_options {u v : List Bool} {b : Bool} (h : H.Adj (u ++ [b]) v) :
    (v = (u ++ [b]).rotate 1 ∧ ¬ cut (u ++ [b])) ∨
    (v = b :: u ∧ ¬ cut (b :: u)) ∨
    (v = u ++ [!b] ∧ active u) := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_,h | h⟩
  · rcases move_spec h with ⟨a,w,e,g,hc⟩ | ⟨w,e,g,ha⟩
    · exact Or.inl ⟨by rw [e,g]; simp, hc⟩
    · obtain ⟨rfl,rfl⟩ := snoc_inj e
      exact Or.inr (Or.inr ⟨g,ha⟩)
  · rcases move_spec h with ⟨a,w,e,g,hc⟩ | ⟨w,e,g,ha⟩
    · obtain ⟨rfl,rfl⟩ := snoc_inj g
      exact Or.inr (Or.inl ⟨e, e ▸ hc⟩)
    · obtain ⟨rfl,rfl⟩ := snoc_inj g
      exact Or.inr (Or.inr ⟨e,ha⟩)

private theorem active_blocks_shift {u : List Bool} {b : Bool} (h : active u) :
    cut (u ++ [b]) ∨ cut (b :: u) ∨ b :: u = u ++ [b] := by
  rcases h with hf | hb | hm
  · exact Or.inl ((cut_snoc _ _).2 (Or.inl hf))
  · obtain ⟨j,v,hj,hv,rfl⟩ := back_spec hb
    obtain ⟨r,c,rfl⟩ := exists_snoc hv
    right
    left
    have hc := (cut_snoc (b :: Z j ++ true :: r) c).2
      (Or.inl ((block_shape b j r).2 hj))
    simpa only [List.cons_append, List.append_assoc] using hc
  · cases b
    · exact Or.inl ((cut_snoc _ _).2 (Or.inr ⟨hm,rfl⟩))
    · obtain ⟨i,j,rfl⟩ := mono_spec hm
      cases j with
      | zero =>
        right
        right
        simp only [List.replicate_zero, List.append_nil]
        rw [← rep_cons, ← rep_snoc]
      | succ j =>
        right
        left
        have hc := (cut_snoc (T (i+1) ++ Z j) false).2 (Or.inr ⟨mono_reps (i+1) j,rfl⟩)
        simpa only [rep_cons (b := true) (n := i), rep_snoc (b := false) (n := j),
          List.cons_append, List.append_assoc] using hc

private theorem adj_in_two (x : List Bool) :
    ∃ u v, ∀ w, H.Adj x w → w = u ∨ w = v := by
  by_cases hx : x = []
  · subst x
    refine ⟨[],[],fun w hw => ?_⟩
    rcases (SimpleGraph.fromRel_adj _ _ _).mp hw with ⟨_,h | h⟩
    · rcases move_spec h with ⟨a,l,e,_,_⟩ | ⟨l,e,_,_⟩ <;> simp at e
    · rcases move_spec h with ⟨a,l,_,e,_⟩ | ⟨l,_,e,_⟩ <;> simp at e
  · obtain ⟨l,b,rfl⟩ := exists_snoc hx
    by_cases ha : active l
    · rcases active_blocks_shift (b := b) ha with hc | hc | he
      · refine ⟨b :: l,l ++ [!b],fun w hw => ?_⟩
        rcases adj_options hw with ⟨_,hn⟩ | ⟨e,_⟩ | ⟨e,_⟩
        · exact (hn hc).elim
        · exact Or.inl e
        · exact Or.inr e
      · refine ⟨(l ++ [b]).rotate 1,l ++ [!b],fun w hw => ?_⟩
        rcases adj_options hw with ⟨e,_⟩ | ⟨_,hn⟩ | ⟨e,_⟩
        · exact Or.inl e
        · exact (hn hc).elim
        · exact Or.inr e
      · refine ⟨(l ++ [b]).rotate 1,l ++ [!b],fun w hw => ?_⟩
        rcases adj_options hw with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
        · exact Or.inl e
        · exact (hw.ne (e.trans he).symm).elim
        · exact Or.inr e
    · refine ⟨(l ++ [b]).rotate 1,b :: l,fun w hw => ?_⟩
      rcases adj_options hw with ⟨e,_⟩ | ⟨e,_⟩ | ⟨_,h⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact (ha h).elim

private theorem three_adj {x u v w : List Bool}
    (hu : H.Adj x u) (hv : H.Adj x v) (hw : H.Adj x w) : u = v ∨ u = w ∨ v = w := by
  obtain ⟨a,b,h⟩ := adj_in_two x
  rcases h u hu with rfl | rfl <;> rcases h v hv with rfl | rfl <;>
    rcases h w hw with rfl | rfl <;> simp

private theorem constant_adj (b : Bool) (n : ℕ) {w : List Bool}
    (h : H.Adj (List.replicate (n+1) b) w) : w = List.replicate n b ++ [!b] := by
  have hh : H.Adj (List.replicate n b ++ [b]) w := rep_snoc b n ▸ h
  rcases adj_options hh with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
  · have he : w = List.replicate (n+1) b := by
      simpa only [← rep_snoc, List.rotate_replicate] using e
    exact (h.ne he.symm).elim
  · have he : w = List.replicate (n+1) b := by
      simpa only [← rep_cons] using e
    exact (h.ne he.symm).elim
  · exact e



private theorem small_connected_two (a b : Bool) : Reach (Z 2) [a,b] := by
  have h01 : Reach (Z 2) [false,true] := p_exchange 0 1 false true
  have h10 : Reach (Z 2) [true,false] := h01.trans (left false [true] (free_mono_true 0 1))
  have h11 : Reach (Z 2) [true,true] := h10.trans (p_exchange 1 0 false true)
  cases a <;> cases b
  · rfl
  · exact h01
  · exact h10
  · exact h11

private theorem small_connected_three (a b c : Bool) : Reach (Z 3) [a,b,c] := by
  have h001 : Reach (Z 3) [false,false,true] := p_exchange 0 2 false true
  have h010 : Reach (Z 3) [false,true,false] :=
    h001.trans (left false [false,true] (free_mono_true 0 2))
  have h010' (d : Bool) : ¬ cut ([false,true] ++ [d]) :=
    free_second_true false [] d (Or.inr (not_mono_of_01 [] [] []))
  have h100 : Reach (Z 3) [true,false,false] := h010.trans (left false [true,false] (h010' false))
  have h101 : Reach (Z 3) [true,false,true] := h100.trans (p_exchange 1 1 false true)
  have h011 : Reach (Z 3) [false,true,true] := h101.trans (left true [false,true] (free_mono_true 1 1))
  have h110 : Reach (Z 3) [true,true,false] := h011.trans (left false [true,true] (h010' true))
  have h111 : Reach (Z 3) [true,true,true] := h110.trans (p_exchange 2 0 false true)
  cases a <;> cases b <;> cases c
  · rfl
  · exact h001
  · exact h010
  · exact h011
  · exact h100
  · exact h101
  · exact h110
  · exact h111

private theorem all_from_zero (w : List Bool) (h : 2 ≤ w.length) :
    Reach (Z w.length) w := by
  by_cases hl : 4 ≤ w.length
  · exact large_connected hl
  · rcases w with _ | ⟨a,_ | ⟨b,_ | ⟨c,w⟩⟩⟩
    · simp at h
    · simp at h
    · exact small_connected_two a b
    · have hw : w = [] := by
        simp only [List.length_cons] at hl
        exact List.length_eq_zero_iff.mp (by omega)
      subst w
      exact small_connected_three a b c

/-- A path between the two constant words is closed under adjacency. The
endpoints have at most one neighbor and each interior vertex already has two. -/
private theorem path_has_all {n : ℕ} (hn : 1 < n) {p : H.Walk (Z n) (T n)}
    (hp : p.IsPath) (w : List Bool) (hw : w.length = n) : w ∈ p.support := by
  have hEnds : Z n ≠ T n := by
    intro e
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    simp only [rep_cons, List.cons.injEq, Bool.false_eq_true, false_and] at e
  have hLen : 0 < p.length := Nat.pos_of_ne_zero fun h =>
    hEnds (SimpleGraph.Walk.eq_of_length_eq_zero h)
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  have closed : ∀ {x y : List Bool}, x ∈ p.support → H.Adj x y → y ∈ p.support := by
    intro x y hx hxy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i ≤ p.length := by rw [p.length_support] at hi; omega
    rw [p.support_getElem_eq_getVert] at hxy
    by_cases h0 : i = 0
    · subst i
      rw [p.getVert_zero] at hxy
      have hd := p.adj_getVert_succ (i := 0) hLen
      rw [p.getVert_zero] at hd
      have e : y = p.getVert 1 := (constant_adj false k hxy).trans (constant_adj false k hd).symm
      rw [e]
      exact p.getVert_mem_support _
    · have hPrev := p.adj_getVert_succ (i := i-1) (by omega)
      rw [show i-1+1 = i by omega] at hPrev
      by_cases he : i = p.length
      · rw [he, p.getVert_length] at hxy hPrev
        have e := (constant_adj true k hxy).trans (constant_adj true k hPrev.symm).symm
        rw [e]
        exact p.getVert_mem_support _
      · have hNext := p.adj_getVert_succ (i := i) (by omega)
        rcases three_adj hPrev.symm hNext hxy with h | h | h
        · have h' := hp.getVert_injOn (by show i-1 ≤ p.length; omega)
            (by show i+1 ≤ p.length; omega) h
          omega
        · rw [← h]; exact p.getVert_mem_support _
        · rw [← h]; exact p.getVert_mem_support _
  have propagate {x y : List Bool} (q : H.Walk x y) :
      x ∈ p.support → y ∈ p.support := by
    induction q with
    | nil => exact id
    | cons e q ih =>
      intro hx
      exact ih (closed hx e)
  have hr : Reach (Z (k+1)) w := hw ▸ all_from_zero w (by omega)
  obtain ⟨q⟩ := hr
  exact propagate q p.start_mem_support

/-- Move coordinate zero to the end so that exchange acts on the last bit. -/
private def encode {n : ℕ} (x : Fin n → Bool) : List Bool :=
  (List.ofFn x).rotate 1

@[simp] private theorem encode_length {n : ℕ} (x : Fin n → Bool) :
    (encode x).length = n := by simp [encode]

private theorem encode_inj {n : ℕ} : Function.Injective (@encode n) :=
  (List.rotate_injective 1).comp List.ofFn_injective

private theorem encode_surj {n : ℕ} (hn : 0 < n) (w : List Bool) (h : w.length = n) :
    ∃ x : Fin n → Bool, encode x = w := by
  have surj {z : List Bool} {m : ℕ} (hz : z.length = m) :
      ∃ x : Fin m → Bool, List.ofFn x = z := by
    subst m
    exact ⟨z.get, List.ofFn_get z⟩
  obtain ⟨x,hx⟩ : ∃ x : Fin n → Bool, List.ofFn x = w.rotate (n-1) :=
    surj (by simpa using h)
  exact ⟨x, by
    rw [encode, hx, List.rotate_rotate, Nat.sub_add_cancel (by omega : 1 ≤ n),
      ← h, List.rotate_length]⟩

private theorem ofFn_rotL {n : ℕ} (x : Fin n → Bool) :
    List.ofFn (rotL n x) = (List.ofFn x).rotate 1 := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_ofFn, List.getElem_rotate, List.length_ofFn, rotL, Function.comp_apply]
    congr 1
    apply Fin.ext
    have hiN : i < n := by simpa using hi
    have : NeZero n := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

private theorem encode_rotL {n : ℕ} (x : Fin n → Bool) :
    encode (rotL n x) = (encode x).rotate 1 := by
  simp only [encode, ofFn_rotL]

private theorem encode_flip {n : ℕ} (x : Fin (n+1) → Bool) :
    encode x = List.ofFn (fun i : Fin n => x i.succ) ++ [x 0] ∧
      encode (flip0 (n+1) x) = List.ofFn (fun i : Fin n => x i.succ) ++ [!(x 0)] := by
  constructor
  · rw [encode, List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero]
  · rw [encode, List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero]
    simp [flip0]

private theorem move_to_G {n : ℕ} (hn : 0 < n) {x y : Fin n → Bool}
    (h : Move (encode x) (encode y)) :
    y = rotL n x ∨ y = flip0 n x := by
  rcases move_spec h with ⟨a,w,ex,ey,_⟩ | ⟨w,ex,ey,_⟩
  · left
    apply encode_inj
    rw [encode_rotL, ex, ey]
    simp
  · right
    apply encode_inj
    obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    obtain ⟨e, f⟩ := snoc_inj ((encode_flip x).1.symm.trans ex)
    rw [ey, (encode_flip x).2, e, f]
    rfl

private theorem adj_to_G {n : ℕ} (hn : 0 < n) {x y : Fin n → Bool}
    (h : H.Adj (encode x) (encode y)) : (G n).Adj x y := by
  rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨hne,m | m⟩
  · refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => hne (congrArg encode e), Or.inl ?_⟩
    exact (move_to_G hn m).imp_right Or.inr
  · refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun e => hne (congrArg encode e), Or.inr ?_⟩
    exact (move_to_G hn m).imp_right Or.inr

private noncomputable def toTuple {n : ℕ} (hn : 0 < n)
    (w : {l : List Bool // l.length = n}) : Fin n → Bool :=
  (encode_surj hn w.val w.property).choose

@[simp] private theorem encode_toTuple {n : ℕ} (hn : 0 < n)
    (w : {l : List Bool // l.length = n}) : encode (toTuple hn w) = w.val :=
  (encode_surj hn w.val w.property).choose_spec

private theorem toTuple_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (toTuple hn) := by
  constructor
  · intro u v h
    apply Subtype.ext
    simpa only [encode_toTuple] using congrArg encode h
  · intro x
    use ⟨encode x, encode_length x⟩
    apply encode_inj
    rw [encode_toTuple]

private noncomputable def toG {n : ℕ} (hn : 0 < n) :
    H.induce {l | l.length = n} →g G n where
  toFun := toTuple hn
  map_rel' {u v} huv := adj_to_G hn (by
    simpa only [encode_toTuple] using (SimpleGraph.induce_adj.mp huv))

private theorem hamiltonian (n : ℕ) (hn : 1 < n) :
    ∃ (a b : Fin n → Bool) (p : (G n).Walk a b), p.IsHamiltonian := by
  classical
  have hr : Reach (Z n) (T n) := by
    have h := all_from_zero (T n) (by simp; omega)
    simpa using h
  obtain ⟨p,hp⟩ := hr.exists_isPath
  have hl : ∀ x ∈ p.support, x ∈ ({l : List Bool | l.length = n} : Set (List Bool)) := by
    intro x hx
    simpa using support_length p hx
  let q := p.induce {l : List Bool | l.length = n} hl
  have hqPath : q.IsPath := by
    apply SimpleGraph.Walk.IsPath.mk'
    simp only [q, SimpleGraph.Walk.support_induce]
    apply List.Nodup.of_map Subtype.val
    simpa only [List.attachWith_map_subtype_val] using hp.support_nodup
  have hq : q.IsHamiltonian := by
    apply hqPath.isHamiltonian_of_mem
    intro w
    simp only [q, SimpleGraph.Walk.support_induce, List.mem_attachWith]
    exact path_has_all hn hp w.val w.property
  have hpos : 0 < n := by omega
  exact ⟨_, _, q.map (toG hpos), hq.map (toG hpos) (toTuple_bijective hpos)⟩

end Proof_S_mo_430834

theorem OMA.solution : type_of% @OMA.S_mo_430834.main := by
  exact Proof_S_mo_430834.hamiltonian
