import OMAStatements.S_oeis_a060602

/-!
The count follows the contraction argument in Herman Chau, On Enumerating Higher Bruhat
Orders Through Deletion and Contraction, Section 7, which proves Ziegler's formula.
Complementing the indexing sets gives Boolean signs on edges. After fixing the final
edge sign by symmetry, the last vertex determines a cut. The two mixed cases leave
either a pair of triangular tables or a rectangle. The recurrences for their cardinalities
remove one boundary row or column.

Source: https://arxiv.org/abs/2412.10532
-/

namespace Proof_S_oeis_a060602

open OMA.S_oeis_a060602

def Between (a b c : Bool) : Prop := a = c → b = a

def Along (d a b : Bool) : Prop := Between a b d

theorem along_iff (d a b : Bool) :
    Along d a b ↔ (if d then a ≤ b else b ≤ a) := by
  cases d <;> cases a <;> cases b <;> simp [Along, Between]

theorem along_trans {d a b c : Bool} (h : Along d a b) (h' : Along d b c) :
    Along d a c := by
  cases d <;> simp_all [along_iff] <;> exact le_trans ‹_› ‹_›

theorem between_of_along {d a b c : Bool} (h : Along d a b) (h' : Along d b c) :
    Between a b c := by
  revert h h'
  cases d <;> cases a <;> cases b <;> cases c <;> simp [Along, Between]

theorem changes_cons (a b : Bool) (l : List Bool) :
    signChanges (a :: b :: l) = signChanges (b :: l) + if a = b then 0 else 1 := by
  by_cases h : a = b <;> simp [signChanges, h, List.zip]

theorem changes_zero (a : Bool) (l : List Bool) :
    signChanges (a :: l) = 0 ↔ ∀ b ∈ l, b = a := by
  induction l generalizing a with
  | nil => simp [signChanges]
  | cons b l ih =>
    by_cases h : a = b
    · subst b
      simp [changes_cons, ih]
    · rw [changes_cons, if_neg h]
      constructor
      · omega
      · intro H
        exact (h (H b (by simp)).symm).elim

theorem changes_iff (l : List Bool) :
    signChanges l ≤ 1 ↔
      ∀ (i j k : ℕ) (hi : i < j) (hj : j < k) (hk : k < l.length),
        Between (l[i]'(by omega)) (l[j]'(by omega)) l[k] := by
  induction l with
  | nil => simp [signChanges]
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [List.length_cons, List.length_nil]
      constructor
      · intros
        omega
      · intro
        simp [signChanges]
    | cons b l =>
      rw [changes_cons]
      constructor
      · intro H i j k hij hjk hk
        have Htail := ih.mp (by omega : signChanges (b :: l) ≤ 1)
        cases i with
        | succ i =>
          obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j-1, by omega⟩
          obtain ⟨k, rfl⟩ : ∃ t, k = t + 1 := ⟨k-1, by omega⟩
          simpa using Htail i j k (by omega) (by omega) (by simpa using hk)
        | zero =>
          obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j-1, by omega⟩
          obtain ⟨k, rfl⟩ : ∃ t, k = t + 1 := ⟨k-1, by omega⟩
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          by_cases h : a = b
          · subst b
            cases j with
            | zero => simp [Between]
            | succ j =>
              simpa using Htail 0 (j+1) k (by omega) (by omega) (by simpa using hk)
          · have hz : signChanges (b :: l) = 0 := by rw [if_neg h] at H; omega
            have all := (changes_zero b l).mp hz
            have getb (t : ℕ) (ht : t < (b :: l).length) : (b :: l)[t] = b := by
              cases t with
              | zero => rfl
              | succ t => exact all _ (List.getElem_mem (by simpa using ht))
            rw [getb k (by simpa using hk)]
            exact fun e => (h e).elim
      · intro H
        by_cases h : a = b
        · rw [if_pos h, Nat.add_zero, ih]
          intro i j k hij hjk hk
          exact H (i+1) (j+1) (k+1) (by omega) (by omega) (by simpa using hk)
        · rw [if_neg h]
          have hz : signChanges (b :: l) = 0 := by
            rw [changes_zero]
            intro c hc
            obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hc
            have hbet := H 0 1 (k+2) (by omega) (by omega)
              (by simp only [List.length_cons]; omega)
            simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hbet
            rw [he] at hbet
            revert h hbet
            cases a <;> cases b <;> cases c <;> simp [Between]
          omega

theorem changes_map_iff {α : Type} [LinearOrder α] (f : α → Bool)
    (l : List α) (hs : l.Pairwise (· < ·)) :
    signChanges (l.map f) ≤ 1 ↔
      ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, i < j → j < k → Between (f i) (f j) (f k) := by
  rw [changes_iff]
  simp only [List.length_map, List.getElem_map]
  have hp := List.pairwise_iff_getElem.mp hs
  constructor
  · intro H i hi j hj k hk hij hjk
    obtain ⟨p, hp', rfl⟩ := List.mem_iff_getElem.mp hi
    obtain ⟨q, hq', rfl⟩ := List.mem_iff_getElem.mp hj
    obtain ⟨r, hr', rfl⟩ := List.mem_iff_getElem.mp hk
    have order (a b : ℕ) (ha : a < l.length) (hb : b < l.length)
        (hab : l[a] < l[b]) : a < b := by
      rcases lt_trichotomy a b with h | rfl | h
      · exact h
      · exact (lt_irrefl _ hab).elim
      · exact (lt_asymm hab (hp b a hb ha h)).elim
    exact H p q r (order p q hp' hq' hij) (order q r hq' hr' hjk) hr'
  · intro H i j k hij hjk hk
    have hi : i < l.length := by omega
    have hj : j < l.length := by omega
    exact H _ (List.getElem_mem hi) _ (List.getElem_mem hj) _ (List.getElem_mem hk)
      (hp i j hi hj hij) (hp j k hj hk hjk)


def Bounded (n : ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ i j, ¬ (i < j ∧ j < n) → f i j = false

def Table (n : ℕ) := {f : ℕ → ℕ → Bool // Bounded n f}

def atEdge (f : ℕ → ℕ → Bool) (i j : ℕ) : Bool :=
  if i < j then f i j else f j i

def Good (n : ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ v i j k : ℕ, v < n → i < j → j < k → k < n →
    i ≠ v → j ≠ v → k ≠ v →
    Between (atEdge f v i) (atEdge f v j) (atEdge f v k)

abbrev Index (n : ℕ) := {s : Finset (Fin (n+3)) // s.card = n+1}

def toIndex (n i j : ℕ) (h : i < j ∧ j < n+3) : Index n :=
  ⟨({⟨i, by omega⟩, ⟨j, h.2⟩} : Finset (Fin (n+3)))ᶜ, by
    rw [Finset.card_compl, Finset.card_pair]
    · simp
    · intro e
      have he : i = j := congrArg Fin.val e
      omega⟩

theorem toIndex_injective {n i j k l : ℕ} (h : i < j ∧ j < n+3)
    (h' : k < l ∧ l < n+3) (e : toIndex n i j h = toIndex n k l h') :
    i = k ∧ j = l := by
  have he := congrArg (fun s : Index n => s.valᶜ) e
  simp only [toIndex, compl_compl] at he
  have ha := congrArg (fun s : Finset (Fin (n+3)) => (⟨i, by omega⟩ : Fin (n+3)) ∈ s) he
  have hb := congrArg (fun s : Finset (Fin (n+3)) => (⟨j, h.2⟩ : Fin (n+3)) ∈ s) he
  have ha' : i = k ∨ i = l := by simpa using ha
  have hb' : j = k ∨ j = l := by simpa using hb
  omega

theorem toIndex_surjective (n : ℕ) (s : Index n) :
    ∃ (i j : ℕ) (h : i < j ∧ j < n+3), toIndex n i j h = s := by
  have hc : s.valᶜ.card = 2 := by rw [Finset.card_compl, s.property]; simp
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hc
  rcases lt_or_gt_of_ne hxy with h | h
  · refine ⟨x.val, y.val, ⟨h, y.isLt⟩, Subtype.ext ?_⟩
    simpa only [toIndex, compl_compl] using congrArg (fun s : Finset (Fin (n+3)) => sᶜ) hs.symm
  · refine ⟨y.val, x.val, ⟨h, x.isLt⟩, Subtype.ext ?_⟩
    change ({y,x} : Finset (Fin (n+3)))ᶜ = s.val
    rw [Finset.pair_comm, ← hs, compl_compl]

def encode (n : ℕ) (X : Index n → Bool) : Table (n+3) :=
  ⟨fun i j => if h : i < j ∧ j < n+3 then X (toIndex n i j h) else false,
    fun _ _ h => dif_neg h⟩

noncomputable def encodeEquiv (n : ℕ) : (Index n → Bool) ≃ Table (n+3) :=
  Equiv.ofBijective (encode n) (by
    classical
    constructor
    · intro X Y h
      funext s
      obtain ⟨i, j, hj, rfl⟩ := toIndex_surjective n s
      simpa [encode, hj] using congrArg (fun f : Table (n+3) => f.val i j) h
    · intro f
      let pick (s : Index n) := (toIndex_surjective n s).choose
      let pick' (s : Index n) := (toIndex_surjective n s).choose_spec.choose
      refine ⟨fun s => f.val (pick s) (pick' s), Subtype.ext (funext fun i => funext fun j => ?_)⟩
      change (if h : i < j ∧ j < n+3 then
        f.val (pick (toIndex n i j h)) (pick' (toIndex n i j h)) else false) = f.val i j
      split
      · rename_i h
        let s := toIndex n i j h
        have hp : ∃ h' : pick s < pick' s ∧ pick' s < n+3,
            toIndex n (pick s) (pick' s) h' = s :=
          (toIndex_surjective n s).choose_spec.choose_spec
        obtain ⟨h', he⟩ := hp
        obtain ⟨hi, hj⟩ := toIndex_injective h' h he
        change f.val (pick s) (pick' s) = f.val i j
        rw [hi, hj]
      · exact (f.property i j ‹_›).symm)

theorem signOf_atEdge {n : ℕ} (f : Index n → Bool) {v i : Fin (n+3)}
    (h : i ≠ v) :
    signOf f ((Finset.univ.erase v).erase i) = atEdge (encode n f).val v.val i.val := by
  have him : i ∈ Finset.univ.erase v := by simpa
  have hcard : ((Finset.univ.erase v).erase i).card = n+1 := by
    rw [Finset.card_erase_of_mem him, Finset.card_erase_of_mem (Finset.mem_univ v)]
    simp
  simp only [signOf, dif_pos hcard]
  have he : (Finset.univ.erase v).erase i = ({i,v} : Finset (Fin (n+3)))ᶜ := by
    ext t
    simp [Finset.mem_erase, and_comm]
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hv : ¬ v.val < i.val := by exact not_lt_of_ge (le_of_lt hlt)
    have hi : i.val < v.val ∧ v.val < n+3 := ⟨hlt, v.isLt⟩
    simp only [atEdge, if_neg hv, encode, dif_pos hi]
    exact congrArg f (Subtype.ext he)
  · have hi : v.val < i.val ∧ i.val < n+3 := ⟨hlt, i.isLt⟩
    simp only [atEdge, if_pos hi.1, encode, dif_pos hi]
    exact congrArg f (Subtype.ext (he.trans (congrArg (fun s : Finset (Fin (n+3)) => sᶜ) (Finset.pair_comm _ _))))

theorem signotope_iff (n : ℕ) (f : Index n → Bool) :
    IsSignotope f ↔ Good (n+3) (encode n f).val := by
  classical
  have packet (v : Fin (n+3)) :
      signChanges ((((List.finRange (n+3)).filter (fun i => i ∈ Finset.univ.erase v))).map
        (fun i => signOf f ((Finset.univ.erase v).erase i))) ≤ 1 ↔
      ∀ i j k : Fin (n+3), i ≠ v → j ≠ v → k ≠ v → i < j → j < k →
        Between (atEdge (encode n f).val v.val i.val)
          (atEdge (encode n f).val v.val j.val) (atEdge (encode n f).val v.val k.val) := by
    rw [changes_map_iff _ _ ((List.sortedLT_finRange _).pairwise.filter _)]
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro H i j k hi hj hk hij hjk
      simpa only [signOf_atEdge f hi, signOf_atEdge f hj, signOf_atEdge f hk]
        using H i hi j hj k hk hij hjk
    · intro H i hi j hj k hk hij hjk
      simpa only [signOf_atEdge f hi, signOf_atEdge f hj, signOf_atEdge f hk]
        using H i j k hi hj hk hij hjk
  constructor
  · intro H v i j k hv hij hjk hk hiv hjv hkv
    let v' : Fin (n+3) := ⟨v,hv⟩
    have hc : (Finset.univ.erase v').card = n+1+1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v')]
      simp
    exact (packet v').mp (H _ hc) ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,hk⟩
      (fun e => hiv (congrArg Fin.val e)) (fun e => hjv (congrArg Fin.val e))
      (fun e => hkv (congrArg Fin.val e)) hij hjk
  · intro H I hI
    have hc : Iᶜ.card = 1 := by rw [Finset.card_compl, hI]; simp
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    have he : I = Finset.univ.erase v := by
      simpa only [compl_compl, Finset.compl_singleton] using congrArg (fun s : Finset (Fin (n+3)) => sᶜ) hv
    subst I
    apply (packet v).mpr
    intro i j k hi hj hk hij hjk
    exact H v.val i.val j.val k.val v.isLt hij hjk k.isLt
      (fun e => hi (Fin.ext e)) (fun e => hj (Fin.ext e)) (fun e => hk (Fin.ext e))

abbrev GoodTable (n : ℕ) := {f : Table n // Good n f.val}

theorem a_eq_card (n : ℕ) : a n = Nat.card (GoodTable (n+3)) :=
  Nat.card_congr (Equiv.subtypeEquiv (encodeEquiv n) (signotope_iff n))


theorem table_ext {n : ℕ} {f g : Table n}
    (h : ∀ i j, i < j → j < n → f.val i j = g.val i j) : f = g := by
  apply Subtype.ext
  funext i j
  by_cases hij : i < j ∧ j < n
  · exact h i j hij.1 hij.2
  · rw [f.property i j hij, g.property i j hij]

instance tableFinite (n : ℕ) : Finite (Table n) :=
  Finite.of_injective (fun (f : Table n) (i j : Fin n) => f.val i.val j.val) (by
    intro f g h
    apply table_ext
    intro i j hij hj
    exact congrFun (congrFun h (⟨i,by omega⟩ : Fin n)) (⟨j,hj⟩ : Fin n))

def restrictTable (n offset : ℕ) (f : ℕ → ℕ → Bool) : Table n :=
  ⟨fun i j => if i < j ∧ j < n then f (i+offset) (j+offset) else false,
    fun _ _ h => if_neg h⟩

theorem restrict_apply {n offset i j : ℕ} (f : ℕ → ℕ → Bool)
    (hij : i < j) (hj : j < n) :
    (restrictTable n offset f).val i j = f (i+offset) (j+offset) := by
  simp [restrictTable, hij, hj]

theorem table_atEdge {f g : ℕ → ℕ → Bool} {v i : ℕ} (h : i ≠ v)
    (h₁ : v < i → f v i = g v i) (h₂ : i < v → f i v = g i v) :
    atEdge f v i = atEdge g v i := by
  unfold atEdge
  split
  · exact h₁ ‹_›
  · exact h₂ (by omega)

theorem between_not (a b c : Bool) :
    Between (!a) (!b) (!c) ↔ Between a b c := by
  cases a <;> cases b <;> cases c <;> simp [Between]

def flipTable {n : ℕ} (f : Table n) : Table n :=
  ⟨fun i j => if i < j ∧ j < n then !f.val i j else false,
    fun _ _ h => if_neg h⟩

theorem flip_apply {n i j : ℕ} (f : Table n) (hij : i < j) (hj : j < n) :
    (flipTable f).val i j = !f.val i j := by
  simp [flipTable, hij, hj]

theorem flip_flip {n : ℕ} (f : Table n) : flipTable (flipTable f) = f := by
  apply table_ext
  intro i j hij hj
  simp [flip_apply, hij, hj]

theorem flip_good {n : ℕ} (f : Table n) (hf : Good n f.val) :
    Good n (flipTable f).val := by
  intro v i j k hv hij hjk hk hiv hjv hkv
  have aux (t : ℕ) (ht : t < n) (hne : t ≠ v) :
      atEdge (flipTable f).val v t = !atEdge f.val v t := by
    unfold atEdge
    split
    · exact flip_apply f ‹_› ht
    · exact flip_apply f (by omega) hv
  rw [aux i (by omega) hiv, aux j (by omega) hjv, aux k hk hkv, between_not]
  exact hf v i j k hv hij hjk hk hiv hjv hkv

def Prefix (m : ℕ) (f : ℕ → Bool) : Prop :=
  ∀ i j, i < j → j < m → f j = true → f i = true

theorem prefix_cut {m : ℕ} {f : ℕ → Bool} (h : Prefix m f) :
    ∃ r, r ≤ m ∧ ∀ i, i < m → f i = decide (i < r) := by
  have ex : ∃ i, i = m ∨ f i = false := ⟨m, Or.inl rfl⟩
  let r := Nat.find ex
  have hmin := Nat.find_spec ex
  have hr : r ≤ m := Nat.find_min' ex (Or.inl rfl)
  refine ⟨r, hr, fun i hi => ?_⟩
  by_cases hir : i < r
  · rw [decide_eq_true hir]
    have hn := Nat.find_min ex hir
    cases e : f i <;> simp_all
  · rw [decide_eq_false (by exact hir)]
    have hrf : f r = false := hmin.resolve_left (by omega)
    cases e : f i
    · rfl
    · by_cases he : i = r
      · simp_all
      · exact False.elim (Bool.noConfusion (hrf.symm.trans (h r i (by omega) hi e)))

theorem cut_unique {m r s : ℕ} (hr : r ≤ m) (hs : s ≤ m)
    (h : ∀ i, i < m → decide (i < r) = decide (i < s)) : r = s := by
  rcases lt_trichotomy r s with hlt | he | hgt
  · have hh := h r (by omega)
    simp [hlt] at hh
  · exact he
  · have hh := h s (by omega)
    simp [hgt] at hh

def Cut (m r : ℕ) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ i j k, i < j → j < k → k < m →
    Along (decide (i < r)) (f i j) (f i k) ∧
    Along (decide (j < r)) (f i j) (f j k) ∧
    Along (decide (k < r)) (f i k) (f j k)

abbrev CutTable (m r : ℕ) := {f : Table m // Cut m r f.val}

theorem cut_iff_rows {m r : ℕ} {f : ℕ → ℕ → Bool} :
    Cut m r f ↔ ∀ v i j, v < m → i < j → j < m → i ≠ v → j ≠ v →
      Along (decide (v < r)) (atEdge f v i) (atEdge f v j) := by
  constructor
  · intro h v i j hv hij hj hiv hjv
    by_cases hvi : v < i
    · simpa only [atEdge, if_pos hvi, if_pos (show v < j by omega)] using
        (h v i j hvi hij hj).1
    · by_cases hvj : v < j
      · simpa only [atEdge, if_neg hvi, if_pos hvj] using
          (h i v j (by omega) hvj hj).2.1
      · simpa only [atEdge, if_neg hvi, if_neg hvj] using
          (h i j v hij (by omega) hv).2.2
  · intro h i j k hij hjk hk
    have hik : i < k := by omega
    refine ⟨?_, ?_, ?_⟩
    · simpa [atEdge, hij, hik] using h i j k (by omega) hjk hk (by omega) (by omega)
    · simpa [atEdge, not_lt_of_ge (le_of_lt hij), hjk] using
        h j i k (by omega) hik hk (by omega) (by omega)
    · simpa [atEdge, not_lt_of_ge (le_of_lt hik), not_lt_of_ge (le_of_lt hjk)] using
        h k i j hk hij (by omega) (by omega) (by omega)

theorem good_last_iff {m r : ℕ} {f g : ℕ → ℕ → Bool}
    (hin : ∀ i j, i < j → j < m → g i j = f i j)
    (hlast : ∀ i, i < m → g i m = decide (i < r)) :
    Good (m+1) g ↔ Cut m r f := by
  have edges (v i : ℕ) (hv : v < m) (hi : i < m) (hne : i ≠ v) :
      atEdge g v i = atEdge f v i :=
    table_atEdge hne (fun h => hin v i h hi) (fun h => hin i v h hv)
  have last (v : ℕ) (hv : v < m) : atEdge g v m = decide (v < r) := by
    simpa [atEdge, hv] using hlast v hv
  rw [cut_iff_rows]
  constructor
  · intro h v i j hv hij hj hiv hjv
    have hb := h v i j m (by omega) hij hj (by omega) hiv hjv (by omega)
    rwa [edges v i hv (by omega) hiv, edges v j hv hj hjv, last v hv] at hb
  · intro h v i j k hv hij hjk hk hiv hjv hkv
    by_cases he : v = m
    · subst v
      have aux (t : ℕ) (ht : t < m) : atEdge g m t = decide (t < r) := by
        simpa [atEdge, not_lt_of_ge (le_of_lt ht)] using hlast t ht
      rw [aux i (by omega), aux j (by omega), aux k (by omega)]
      unfold Between
      by_cases hi : i < r <;> by_cases hj : j < r <;> by_cases hk' : k < r <;>
        simp_all <;> omega
    · have hv' : v < m := by omega
      rw [edges v i hv' (by omega) hiv, edges v j hv' (by omega) hjv]
      by_cases he' : k = m
      · subst k
        rw [last v hv']
        exact h v i j hv' hij hjk hiv hjv
      · have hk' : k < m := by omega
        rw [edges v k hv' hk' hkv]
        exact between_of_along (h v i j hv' hij (by omega) hiv hjv)
          (h v j k hv' hjk hk' hjv hkv)

def putLast {m r : ℕ} (hr : r ≤ m) (f : Table m) : Table (m+1) :=
  ⟨fun i j => if j = m then decide (i < r) else f.val i j,
    by
      intro i j h
      dsimp
      split
      · simp only [decide_eq_false_iff_not]
        omega
      · exact f.property i j (by omega)⟩

theorem putLast_in {m r : ℕ} (hr : r ≤ m) (f : Table m) {i j : ℕ} (hj : j < m) :
    (putLast hr f).val i j = f.val i j := by simp [putLast, ne_of_lt hj]

theorem putLast_last {m r : ℕ} (hr : r ≤ m) (f : Table m) (i : ℕ) :
    (putLast hr f).val i m = decide (i < r) := by simp [putLast]

abbrev Normal (m : ℕ) := {f : GoodTable (m+1) // f.val.val (m-1) m = false}

def fromCut {m : ℕ} (r : Fin m) (f : CutTable m r) : Normal m :=
  ⟨⟨putLast (Nat.le_of_lt r.isLt) f.val,
    (good_last_iff (fun _ _ _ hj => putLast_in _ _ hj) (fun i _ => putLast_last _ _ i)).mpr
      f.property⟩, by
      rw [putLast_last]
      apply decide_eq_false
      have := r.isLt
      omega⟩

theorem normal_prefix {m : ℕ} (f : Normal m) : Prefix m (fun i => f.val.val.val i m) := by
  intro i j hij hj H
  by_cases he : j = m-1
  · subst j
    simp [f.property] at H
  · have hj' : j < m-1 := by omega
    have hv : m < m+1 := by omega
    have hb := f.val.property m i j (m-1) hv hij hj' (by omega)
      (by omega) (by omega) (by omega)
    simp only [atEdge, if_neg (show ¬ m < i by omega), if_neg (show ¬ m < j by omega),
      if_neg (show ¬ m < m-1 by omega), f.property, H, Between] at hb
    cases e : f.val.val.val i m <;> simp_all

noncomputable def normalEquiv (m : ℕ) (hm : 0 < m) : (Σ r : Fin m, CutTable m r) ≃ Normal m :=
  Equiv.ofBijective (fun p => fromCut p.1 p.2) (by
    constructor
    · rintro ⟨r,f⟩ ⟨s,g⟩ h
      have he : ∀ i j, (putLast (Nat.le_of_lt r.isLt) f.val).val i j =
          (putLast (Nat.le_of_lt s.isLt) g.val).val i j :=
        fun i j => congrArg (fun x : Normal m => x.val.val.val i j) h
      have hrs : r = s := Fin.ext (cut_unique (Nat.le_of_lt r.isLt) (Nat.le_of_lt s.isLt)
        (fun i _ => by simpa only [putLast_last] using he i m))
      subst s
      have hfg : f = g := Subtype.ext (table_ext (fun i j _ hj => by
        simpa only [putLast_in _ _ hj] using he i j))
      subst g
      rfl
    · intro f
      obtain ⟨r, hr, hlast⟩ := prefix_cut (normal_prefix f)
      have hr' : r < m := by
        have hh := hlast (m-1) (by omega)
        rw [f.property] at hh
        by_contra! h
        simp [show m-1 < r by omega] at hh
      let g := restrictTable m 0 f.val.val.val
      have hg : Cut m r g.val :=
        (good_last_iff (f := g.val)
          (fun i j hij hj => by simp [g, restrict_apply _ hij hj]) hlast).mp f.val.property
      refine ⟨⟨⟨r,hr'⟩,⟨g,hg⟩⟩, Subtype.ext (Subtype.ext (table_ext ?_))⟩
      intro i j hij hj
      change (putLast (Nat.le_of_lt hr') g).val i j = f.val.val.val i j
      by_cases he : j = m
      · subst j
        rw [putLast_last, hlast i hij]
      · have hj' : j < m := by omega
        rw [putLast_in _ _ hj', restrict_apply _ hij hj']
        simp)


def Uniform (n : ℕ) (b : Bool) (f : ℕ → ℕ → Bool) : Prop :=
  ∀ i j k, i < j → j < k → k < n →
    Along b (f i j) (f i k) ∧ Along b (f i j) (f j k) ∧ Along b (f i k) (f j k)

abbrev UniformTable (n : ℕ) (b : Bool) := {f : Table n // Uniform n b f.val}

theorem restrict_uniform {n m offset : ℕ} {f : ℕ → ℕ → Bool} {b : Bool}
    (hs : n + offset ≤ m) (hf : Uniform m b f) :
    Uniform n b (restrictTable n offset f).val := by
  intro i j k hij hjk hk
  simp only [restrict_apply _ hij (show j < n by omega),
    restrict_apply _ (show i < k by omega) hk, restrict_apply _ hjk hk]
  exact hf (i+offset) (j+offset) (k+offset) (by omega) (by omega) (by omega)

theorem uniform_corner {n : ℕ} (f : UniformTable (n+2) false) :
    (f.val.val 0 (n+1) = false → ∀ i, i < n+1 → f.val.val i (n+1) = false) ∧
    (f.val.val 0 (n+1) = true → ∀ j, 0 < j → j < n+2 → f.val.val 0 j = true) := by
  constructor
  · intro h i hi
    by_cases he : i = 0
    · simpa [he]
    · have hh := (f.property 0 i (n+1) (by omega) hi (by omega)).2.2
      simpa [along_iff, Bool.le_iff_imp, h] using hh
  · intro h j hj hj'
    by_cases he : j = n+1
    · simpa [he]
    · have hh := (f.property 0 j (n+1) hj (by omega) (by omega)).1
      simpa [along_iff, Bool.le_iff_imp, h] using hh

def extendUniform {n : ℕ} (b : Bool) (f : UniformTable (n+1) false) :
    UniformTable (n+2) false := by
  let g (i j : ℕ) := if b then
    if i = 0 ∧ 0 < j ∧ j < n+2 then true else f.val.val (i-1) (j-1)
    else f.val.val i j
  have hb : Bounded (n+2) g := by
    intro i j h
    cases b with
    | false => exact f.val.property i j (by omega)
    | true =>
      dsimp [g]
      rw [if_neg (by omega)]
      exact f.val.property _ _ (by omega)
  refine ⟨⟨g, hb⟩, ?_⟩
  intro i j k hij hjk hk
  have hj : 0 < j := by omega
  have hk0 : 0 < k := by omega
  have hj' : j < n+2 := by omega
  cases b with
  | false =>
    dsimp [g]
    by_cases he : k = n+1
    · have hik := f.val.property i k (by omega : ¬ (i<k ∧ k<n+1))
      have hjk' := f.val.property j k (by omega : ¬ (j<k ∧ k<n+1))
      simp [hik, hjk', along_iff]
    · exact f.property i j k hij hjk (by omega)
  | true =>
    dsimp [g]
    by_cases he : i = 0
    · simp [he, hj, hk0, hj', hk, ne_of_gt hj, along_iff]
    · simp only [if_neg (show ¬ (i = 0 ∧ 0 < j ∧ j < n+2) by omega),
        if_neg (show ¬ (i = 0 ∧ 0 < k ∧ k < n+2) by omega),
        if_neg (show ¬ (j = 0 ∧ 0 < k ∧ k < n+2) by omega)]
      exact f.property (i-1) (j-1) (k-1) (by omega) (by omega) (by omega)

def uniformStep (n : ℕ) : UniformTable (n+2) false ≃ Bool × UniformTable (n+1) false where
  toFun f :=
    (f.val.val 0 (n+1),
      if f.val.val 0 (n+1) then
        ⟨restrictTable (n+1) 1 f.val.val, restrict_uniform (by omega) f.property⟩
      else ⟨restrictTable (n+1) 0 f.val.val, restrict_uniform (by omega) f.property⟩)
  invFun p := extendUniform p.1 p.2
  left_inv f := by
    apply Subtype.ext
    apply table_ext
    intro i j hij hj
    cases e : f.val.val 0 (n+1) with
    | false =>
      by_cases hj' : j < n+1
      · simp [e, extendUniform, restrict_apply _ hij hj']
      · have he : j = n+1 := by omega
        subst j
        have h := (uniform_corner f).1 e i (by omega)
        simp [e, extendUniform, restrictTable, h]
    | true =>
      by_cases he : i = 0
      · subst i
        have h := (uniform_corner f).2 e j hij hj
        simp [e, extendUniform, h, hij, hj]
      · have hs : i-1 < j-1 := by omega
        have ht : j-1 < n+1 := by omega
        simp [e, extendUniform, he, restrict_apply _ hs ht,
          Nat.sub_add_cancel (show 1 ≤ i by omega), Nat.sub_add_cancel (show 1 ≤ j by omega)]
  right_inv p := by
    obtain ⟨b, f⟩ := p
    have hcorner : (extendUniform b f).val.val 0 (n+1) = b := by
      cases b with
      | false => exact f.val.property 0 (n+1) (by omega)
      | true => simp [extendUniform]
    apply Prod.ext
    · exact hcorner
    · dsimp only
      rw [hcorner]
      apply Subtype.ext
      apply table_ext
      intro i j hij hj
      cases b <;> simp [restrict_apply _ hij hj, extendUniform]

theorem card_uniform_false (n : ℕ) : Nat.card (UniformTable (n+1) false) = 2^n := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨?_⟩, ⟨⟨⟨fun _ _ => false, fun _ _ _ => rfl⟩, ?_⟩⟩⟩
    · intro f g
      apply Subtype.ext
      apply table_ext
      intros
      omega
    · intro i j k hij hjk hk
      omega
  | succ n ih =>
    rw [Nat.card_congr (uniformStep n), Nat.card_prod, ih, Nat.card_eq_fintype_card]
    simp [pow_succ, mul_comm]

theorem uniform_flip {n : ℕ} {b : Bool} (f : UniformTable n b) :
    Uniform n (!b) (flipTable f.val).val := by
  intro i j k hij hjk hk
  have hj : j < n := by omega
  have hik : i < k := by omega
  simpa only [flip_apply _ hij hj, flip_apply _ hik hk, flip_apply _ hjk hk,
    Along, between_not] using f.property i j k hij hjk hk

def uniformFlip (n : ℕ) : UniformTable n true ≃ UniformTable n false where
  toFun f := ⟨flipTable f.val, uniform_flip f⟩
  invFun f := ⟨flipTable f.val, uniform_flip f⟩
  left_inv f := Subtype.ext (flip_flip f.val)
  right_inv f := Subtype.ext (flip_flip f.val)

theorem card_uniform (n : ℕ) (b : Bool) :
    Nat.card (UniformTable (n+1) b) = 2^n := by
  cases b with
  | false => exact card_uniform_false n
  | true => rw [Nat.card_congr (uniformFlip _)]; exact card_uniform_false n

theorem card_cut_zero (m : ℕ) :
    Nat.card (CutTable (m+1) 0) = 2^m := by
  rw [← card_uniform m false]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro f
  simp [Cut, Uniform]


-- The two mixed cases are the split at the edge crossing the cut in Chau, Lemma 7.3.
theorem cross_true {m r : ℕ} {f : ℕ → ℕ → Bool} (hf : Cut m r f)
    (hr : 0 < r) (h : f (r-1) r = true) :
    ∀ i j, i < r → r ≤ j → j < m → f i j = true := by
  intro i j hi hj hjm
  have hp : r-1 < r := by omega
  have hlast : f (r-1) j = true := by
    by_cases he : j = r
    · simpa [he]
    · have hh := (hf (r-1) r j hp (by omega) hjm).1
      simpa [along_iff, Bool.le_iff_imp, hp, h] using hh
  by_cases he : i = r-1
  · simpa [he]
  · have hh := (hf i (r-1) j (by omega) (by omega) hjm).2.2
    simpa [along_iff, Bool.le_iff_imp, not_lt_of_ge hj, hlast] using hh

theorem inside_false {m r : ℕ} {f : ℕ → ℕ → Bool} (hf : Cut m r f)
    (hr : 0 < r) (hm : r < m) (h : f (r-1) r = false) :
    (∀ i j, i < j → j < r → f i j = false) ∧
    (∀ i j, r ≤ i → i < j → j < m → f i j = false) := by
  have hp : r-1 < r := by omega
  constructor
  · intro i j hij hj
    have hh := (hf i (r-1) r (by omega) hp hm).2.1
    have hs : f i (r-1) = false := by
      simpa [along_iff, Bool.le_iff_imp, hp, h] using hh
    by_cases he : j = r-1
    · simpa [he]
    · have hh' := (hf i j (r-1) hij (by omega) (by omega)).1
      simpa [along_iff, Bool.le_iff_imp, show i < r by omega, hs] using hh'
  · intro i j hi hij hj
    have hh := (hf (r-1) r j hp (by omega) hj).2.1
    have hs : f r j = false := by simpa [along_iff, Bool.le_iff_imp, h] using hh
    by_cases he : i = r
    · simpa [he]
    · have hh' := (hf r i j (by omega) hij hj).2.2
      simpa [along_iff, Bool.le_iff_imp, show ¬ j < r by omega, hs] using hh'

theorem cut_uniform_left {m r : ℕ} {f : ℕ → ℕ → Bool} (hr : r ≤ m) (hf : Cut m r f) :
    Uniform r true (restrictTable r 0 f).val := by
  intro i j k hij hjk hk
  have hj : j < r := by omega
  have hi : i < r := by omega
  have hik : i < k := by omega
  simpa [restrict_apply _ hij hj, restrict_apply _ hjk hk, restrict_apply _ hik hk, hi, hj, hk]
    using hf i j k hij hjk (by omega)

theorem cut_uniform_right {m r : ℕ} {f : ℕ → ℕ → Bool} (hf : Cut m r f) :
    Uniform (m-r) false (restrictTable (m-r) r f).val := by
  intro i j k hij hjk hk
  have hj : j < m-r := by omega
  have hik : i < k := by omega
  simpa [restrict_apply _ hij hj, restrict_apply _ hjk hk, restrict_apply _ hik hk]
    using hf (i+r) (j+r) (k+r) (by omega) (by omega) (by omega)

abbrev Full (m r : ℕ) := {f : CutTable m r // f.val.val (r-1) r = true}

abbrev Incomplete (m r : ℕ) := {f : CutTable m r // f.val.val (r-1) r = false}

def combineFull {m r : ℕ} (hr : 0 < r) (hm : r < m)
    (L : UniformTable r true) (R : UniformTable (m-r) false) : Full m r := by
  let f (i j : ℕ) := if i < j ∧ j < m then
    (if j < r then L.val.val i j else if i < r then true else R.val.val (i-r) (j-r))
    else false
  have hb : Bounded m f := fun _ _ h => if_neg h
  refine ⟨⟨⟨f, hb⟩, ?_⟩, by simp [f, hm, show r-1 < r by omega]⟩
  intro i j k hij hjk hk
  have hik : i < k := by omega
  have hjm : j < m := by omega
  by_cases hkr : k < r
  · simpa [f, hij, hjk, hik, hk, hjm, hkr, show i < r by omega, show j < r by omega]
      using L.property i j k hij hjk hkr
  · by_cases hir : i < r
    · by_cases hjr : j < r <;>
        simp [f, hij, hjk, hik, hk, hjm, hkr, hir, hjr, along_iff]
    · simpa [f, hij, hjk, hik, hk, hjm, hkr, hir, show ¬ j < r by omega]
        using R.property (i-r) (j-r) (k-r) (by omega) (by omega) (by omega)

def fullEquiv {m r : ℕ} (hr : 0 < r) (hm : r < m) :
    Full m r ≃ UniformTable r true × UniformTable (m-r) false where
  toFun f := (⟨restrictTable r 0 f.val.val.val, cut_uniform_left (by omega) f.val.property⟩,
    ⟨restrictTable (m-r) r f.val.val.val, cut_uniform_right f.val.property⟩)
  invFun p := combineFull hr hm p.1 p.2
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply table_ext
    intro i j hij hj
    by_cases hjr : j < r
    · simp [combineFull, hij, hj, hjr, restrict_apply _ hij hjr]
    · by_cases hir : i < r
      · have h := cross_true f.val.property hr f.property i j hir (by omega) hj
        simp [combineFull, hij, hj, hjr, hir, h]
      · simp [combineFull, hij, hj, hjr, hir,
          restrict_apply _ (show i-r < j-r by omega) (show j-r < m-r by omega),
          Nat.sub_add_cancel (show r ≤ i by omega), Nat.sub_add_cancel (show r ≤ j by omega)]
  right_inv p := by
    obtain ⟨L,R⟩ := p
    apply Prod.ext <;> apply Subtype.ext <;> apply table_ext <;> intro i j hij hj
    · simp [restrict_apply _ hij hj, combineFull, hij, show j < m by omega, hj]
    · simp [restrict_apply _ hij hj, combineFull, show i+r < j+r by omega,
        show j+r < m by omega]

theorem card_full (n : ℕ) {r : ℕ} (hr : 0 < r) (hm : r < n+2) :
    Nat.card (Full (n+2) r) = 2^n := by
  rw [Nat.card_congr (fullEquiv hr hm), Nat.card_prod]
  have hL : Nat.card (UniformTable r true) = 2^(r-1) := by
    obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1, by omega⟩
    simpa using card_uniform k true
  have hR : Nat.card (UniformTable (n+2-r) false) = 2^(n+2-r-1) := by
    have he : n+2-r = (n+2-r-1)+1 := by omega
    conv_lhs => rw [he]
    exact card_uniform _ false
  rw [hL, hR, ← pow_add]
  congr 1
  omega


def Rectangle {r s : ℕ} (f : Fin r → Fin s → Bool) : Prop :=
  (∀ i i' j, i ≤ i' → f i' j ≤ f i j) ∧
  (∀ i j j', j ≤ j' → f i j ≤ f i j')

abbrev Rect (r s : ℕ) := {f : Fin r → Fin s → Bool // Rectangle f}

def rectConsRow {r s : ℕ} (f : Rect r s) : Rect (r+1) s :=
  ⟨Fin.cases (fun _ => true) f.val, by
    constructor
    · intro i i' j h
      revert h
      refine Fin.cases ?_ (fun a => ?_) i
      · simp
      · refine Fin.cases ?_ (fun a' => ?_) i'
        · simp
        · simpa using f.property.1 a a' j
    · intro i j j' h
      refine Fin.cases ?_ (fun a => ?_) i
      · simp
      · simpa using f.property.2 a j j' h⟩

def rectConsCol {r s : ℕ} (f : Rect r s) : Rect r (s+1) :=
  ⟨fun i => Fin.cases false (f.val i), by
    constructor
    · intro i i' j h
      refine Fin.cases ?_ (fun a => ?_) j
      · simp
      · simpa using f.property.1 i i' a h
    · intro i j j' h
      revert h
      refine Fin.cases ?_ (fun a => ?_) j
      · simp
      · refine Fin.cases ?_ (fun a' => ?_) j'
        · simp
        · simpa using f.property.2 i a a'⟩

def rectTailRow {r s : ℕ} (f : Rect (r+1) s) : Rect r s :=
  ⟨fun i j => f.val i.succ j,
    ⟨fun i i' j h => f.property.1 i.succ i'.succ j (by simpa),
     fun i j j' h => f.property.2 i.succ j j' h⟩⟩

def rectTailCol {r s : ℕ} (f : Rect r (s+1)) : Rect r s :=
  ⟨fun i j => f.val i j.succ,
    ⟨fun i i' j h => f.property.1 i i' j.succ h,
     fun i j j' h => f.property.2 i j.succ j'.succ (by simpa)⟩⟩

def rectStep (r s : ℕ) : Rect (r+1) (s+1) ≃ Rect r (s+1) ⊕ Rect (r+1) s where
  toFun f := if f.val 0 0 then Sum.inl (rectTailRow f) else Sum.inr (rectTailCol f)
  invFun := Sum.elim rectConsRow rectConsCol
  left_inv f := by
    cases h : f.val 0 0
    · apply Subtype.ext
      funext i j
      simp only [h, Bool.false_eq_true, if_false, Sum.elim_inr, rectConsCol]
      refine Fin.cases ?_ (fun j' => ?_) j
      · have hh := f.property.1 0 i 0 (Fin.zero_le _)
        simpa [h, Bool.le_iff_imp] using hh
      · rfl
    · apply Subtype.ext
      funext i j
      simp only [h, if_true, Sum.elim_inl, rectConsRow]
      refine Fin.cases ?_ (fun i' => ?_) i
      · have hh := f.property.2 0 0 j (Fin.zero_le _)
        exact ((Bool.le_iff_imp.mp hh) h).symm
      · rfl
  right_inv p := by
    cases p with
    | inl f =>
      have hc : (rectConsRow f).val 0 0 = true := rfl
      simp only [Sum.elim_inl, hc, if_true]
      rfl
    | inr f =>
      have hc : (rectConsCol f).val 0 0 = false := rfl
      simp only [Sum.elim_inr, hc, Bool.false_eq_true, if_false]
      rfl

theorem card_rect_left_zero (s : ℕ) : Nat.card (Rect 0 s) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨fun _ _ => false, by simp [Rectangle]⟩⟩⟩
  intro f g
  apply Subtype.ext
  funext i
  exact Fin.elim0 i

theorem card_rect_right_zero (r : ℕ) : Nat.card (Rect r 0) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨fun _ _ => false, by simp [Rectangle]⟩⟩⟩
  intro f g
  apply Subtype.ext
  funext i j
  exact Fin.elim0 j

theorem card_rect (r s : ℕ) : Nat.card (Rect r s) = (r+s).choose r := by
  induction r generalizing s with
  | zero => simp [card_rect_left_zero]
  | succ r ih =>
    induction s with
    | zero => simp [card_rect_right_zero]
    | succ s ih' =>
      rw [Nat.card_congr (rectStep r s), Nat.card_sum, ih, ih']
      rw [show r+1+(s+1) = (r+s+1)+1 by omega, Nat.choose_succ_succ]
      congr 2; omega


abbrev RectIncomplete (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :=
  {f : Rect r s // f.val ⟨r-1, by omega⟩ ⟨0,hs⟩ = false}

def restrictRect {m r : ℕ} (hr : 0 < r) (hm : r < m) (f : Incomplete m r) :
    RectIncomplete r (m-r) hr (by omega) := by
  let g (i : Fin r) (j : Fin (m-r)) := f.val.val.val i.val (r+j.val)
  refine ⟨⟨g, ?_⟩, f.property⟩
  constructor
  · intro i i' j h
    rcases lt_or_eq_of_le h with h | rfl
    · have hj := j.isLt
      have hi := i'.isLt
      have hv : i.val < i'.val := h
      have hh := (f.val.property i.val i'.val (r+j.val) hv (by omega) (by omega)).2.2
      simpa [g, along_iff, show ¬ r+j.val < r by omega] using hh
    · exact le_rfl
  · intro i j j' h
    rcases lt_or_eq_of_le h with h | rfl
    · have hj := j'.isLt
      have hi := i.isLt
      have hv : j.val < j'.val := h
      have hh := (f.val.property i.val (r+j.val) (r+j'.val)
        (by omega) (by omega) (by omega)).1
      simpa [g, along_iff, hi] using hh
    · exact le_rfl

def extendRect {m r : ℕ} (hr : 0 < r) (hm : r < m)
    (R : RectIncomplete r (m-r) hr (by omega)) : Incomplete m r := by
  let f (i j : ℕ) := if h : i < r ∧ r ≤ j ∧ j < m then
    R.val.val ⟨i,h.1⟩ ⟨j-r,by omega⟩ else false
  have hb : Bounded m f := fun _ _ h => dif_neg (by omega)
  refine ⟨⟨⟨f,hb⟩, ?_⟩, ?_⟩
  · intro i j k hij hjk hk
    by_cases hkr : k < r
    · simp [f, along_iff, hkr, show i < r by omega, show j < r by omega,
        show ¬ r ≤ j by omega, show ¬ r ≤ k by omega]
    · by_cases hir : i < r
      · by_cases hjr : j < r
        · have hA := R.val.property.1 ⟨i,hir⟩ ⟨j,hjr⟩
            ⟨k-r,by omega⟩ (le_of_lt hij)
          simpa [f, along_iff, hir, hjr, hkr, hk, show r ≤ k by omega,
            show ¬ r ≤ j by omega] using hA
        · have hB := R.val.property.2 ⟨i,hir⟩ ⟨j-r,by omega⟩
            ⟨k-r,by omega⟩ (by change j-r ≤ k-r; omega)
          simpa [f, along_iff, hir, hjr, hkr, hk, show r ≤ j by omega,
            show r ≤ k by omega, show j < m by omega] using hB
      · simp [f, along_iff, hir, hkr, show ¬ j < r by omega]
  · simpa [f, hm, show r-1 < r by omega] using R.property

def incompleteEquiv {m r : ℕ} (hr : 0 < r) (hm : r < m) :
    Incomplete m r ≃ RectIncomplete r (m-r) hr (by omega) where
  toFun := restrictRect hr hm
  invFun := extendRect hr hm
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    apply table_ext
    intro i j hij hj
    have h := inside_false f.val.property hr hm f.property
    by_cases hjr : j < r
    · simp [extendRect, show ¬ r ≤ j by omega, h.1 i j hij hjr]
    · by_cases hir : i < r
      · simp [extendRect, restrictRect, hir, hj, show r ≤ j by omega,
          Nat.add_sub_of_le (show r ≤ j by omega)]
      · simp [extendRect, hir, h.2 i j (by omega) hij hj]
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    have hi := i.isLt
    have hj := j.isLt
    simp [restrictRect, extendRect, show r+j.val < m by omega]

theorem card_split_bit {α : Type} [Finite α] (f : α → Bool) :
    Nat.card α = Nat.card {x // f x = true} + Nat.card {x // f x = false} := by
  rw [← Nat.card_congr (Equiv.sumCompl (fun x => f x = true)), Nat.card_sum]
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => by cases f x <;> simp))

theorem card_rect_corner_true {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    Nat.card {f : Rect r s // f.val ⟨r-1, by omega⟩ ⟨0,hs⟩ = true} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have all (f : Rect r s) (h : f.val ⟨r-1, by omega⟩ ⟨0,hs⟩ = true)
      (i : Fin r) (j : Fin s) : f.val i j = true := by
    have hi := i.isLt
    have h₁ := f.property.1 i ⟨r-1, by omega⟩ ⟨0,hs⟩ (by change i.val ≤ r-1; omega)
    have h₂ := f.property.2 i ⟨0,hs⟩ j (by change 0 ≤ j.val; omega)
    exact (Bool.le_iff_imp.mp (le_trans h₁ h₂)) h
  refine ⟨⟨?_⟩, ⟨⟨⟨fun _ _ => true, ?_⟩, rfl⟩⟩⟩
  · intro f g
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    rw [all f.val f.property i j, all g.val g.property i j]
  · constructor <;> intros <;> exact le_rfl

theorem card_incomplete_add_one {m r : ℕ} (hr : 0 < r) (hm : r < m) :
    Nat.card (Incomplete m r) + 1 = m.choose r := by
  have hs : 0 < m-r := by omega
  have h := card_split_bit (fun f : Rect r (m-r) => f.val ⟨r-1, by omega⟩ ⟨0,hs⟩)
  rw [card_rect, card_rect_corner_true hr hs, Nat.add_sub_of_le (Nat.le_of_lt hm)] at h
  rw [Nat.card_congr (incompleteEquiv hr hm), add_comm]
  exact h.symm

theorem card_cut_add_one (n : ℕ) {r : ℕ} (hr : 0 < r) (hm : r < n+2) :
    Nat.card (CutTable (n+2) r) + 1 = 2^n + (n+2).choose r := by
  rw [card_split_bit (fun f : CutTable (n+2) r => f.val.val (r-1) r)]
  change Nat.card (Full (n+2) r) + Nat.card (Incomplete (n+2) r) + 1 = _
  rw [add_assoc, card_full n hr hm, card_incomplete_add_one hr hm]


def oppositeNormal {m : ℕ} (hm : 0 < m) :
    {f : GoodTable (m+1) // f.val.val (m-1) m = true} ≃ Normal m where
  toFun f := ⟨⟨flipTable f.val.val, flip_good f.val.val f.val.property⟩, by
    simp [flip_apply _ (show m-1 < m by omega) (show m < m+1 by omega), f.property]⟩
  invFun f := ⟨⟨flipTable f.val.val, flip_good f.val.val f.val.property⟩, by
    simp [flip_apply _ (show m-1 < m by omega) (show m < m+1 by omega), f.property]⟩
  left_inv f := Subtype.ext (Subtype.ext (flip_flip f.val.val))
  right_inv f := Subtype.ext (Subtype.ext (flip_flip f.val.val))

theorem card_good (m : ℕ) (hm : 0 < m) :
    Nat.card (GoodTable (m+1)) = 2 * ∑ r : Fin m, Nat.card (CutTable m r) := by
  rw [card_split_bit (fun f : GoodTable (m+1) => f.val.val (m-1) m)]
  change Nat.card {f : GoodTable (m+1) // f.val.val (m-1) m = true} +
    Nat.card (Normal m) = _
  rw [Nat.card_congr (oppositeNormal hm), ← Nat.card_congr (normalEquiv m hm),
    Nat.card_sigma, two_mul]

open Finset

theorem shifted_choose_sum (n : ℕ) :
    (∑ k ∈ range (n+1), (n+2).choose (k+1)) + 2 = 2^(n+2) := by
  have h := Nat.sum_range_choose (n+2)
  rw [sum_range_succ (fun k => (n+2).choose k) (n+2), Nat.choose_self,
    sum_range_succ' (fun k => (n+2).choose k) (n+1), Nat.choose_zero_right] at h
  omega

theorem closed_form (n : ℕ) : (a n : ℤ) = 2 * (-3 + 7 * 2 ^ n + (-1 + 2 ^ n) * n) := by
  let S := ∑ k ∈ range (n+1), Nat.card (CutTable (n+2) (k+1))
  have hS : S + (n+1) + 2 = (n+1) * 2^n + 2^(n+2) := by
    have h : S + (n+1) =
        (n+1) * 2^n + ∑ k ∈ range (n+1), (n+2).choose (k+1) := calc
      _ = ∑ k ∈ range (n+1), (Nat.card (CutTable (n+2) (k+1)) + 1) := by
        simp [S, sum_add_distrib]
      _ = ∑ k ∈ range (n+1), (2^n + (n+2).choose (k+1)) := by
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        exact card_cut_add_one n (by omega) (by omega)
      _ = _ := by simp [sum_add_distrib]
    rw [h, add_assoc, shifted_choose_sum]
  have hcard : a n = 2 * (2^(n+1) + S) := by
    rw [a_eq_card n, card_good (n+2) (by omega)]
    rw [Fin.sum_univ_eq_sum_range (fun k => Nat.card (CutTable (n+2) k))]
    rw [sum_range_succ' (fun k => Nat.card (CutTable (n+2) k)) (n+1)]
    rw [card_cut_zero (n+1), add_comm S]
  have hz : (S : ℤ) + ((n : ℤ)+1) + 2 = ((n : ℤ)+1) * 2^n + 2^(n+2) := by
    exact_mod_cast hS
  rw [hcard]
  push_cast
  simp only [pow_add] at hz ⊢
  ring_nf at hz ⊢
  linarith

open PowerSeries

theorem generating_function :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) ^ 2 * (2 * X - 1) ^ 2) =
      -2 * (4 * X ^ 3 - 11 * X ^ 2 + 12 * X - 4) := by
  let p (n : ℕ) : ℚ := 2 * (-3 + 7 * 2 ^ n + (-1 + 2 ^ n) * n)
  let F := PowerSeries.mk p
  have hF : PowerSeries.mk (fun n => (a n : ℚ)) = F := by
    unfold F
    congr 1
    funext n
    dsimp [p]
    exact_mod_cast closed_form n
  have hL : F * ((X - 1) ^ 2 * (2 * X - 1) ^ 2) =
      C 4 * (F * X^4) - C 12 * (F * X^3) + C 13 * (F * X^2) -
        C 6 * (F * X^1) + F := by
    simp [map_ofNat]
    ring
  have hR : -2 * (4 * X ^ 3 - 11 * X ^ 2 + 12 * X - 4) =
      X^3 * C (-8 : ℚ) + X^2 * C 22 - X^1 * C 24 + X^0 * C 8 := by
    simp [map_ofNat]
    ring
  rw [hF, hL, hR]
  apply PowerSeries.ext
  intro i
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_mul_X_pow',
    coeff_X_pow, F, coeff_mk]
  rcases i with _ | _ | _ | _ | i
  · norm_num [p]
  · norm_num [p]
  · norm_num [p]
  · norm_num [p]
  · have hs (k : ℕ) (hk : k ≤ 4) : k ≤ i.succ.succ.succ.succ := by omega
    have hn (k : ℕ) (hk : k < 4) : i.succ.succ.succ.succ ≠ k := by omega
    have h₄ : i.succ.succ.succ.succ - 4 = i := by omega
    have h₃ : i.succ.succ.succ.succ - 3 = i.succ := by omega
    have h₂ : i.succ.succ.succ.succ - 2 = i.succ.succ := by omega
    have h₁ : i.succ.succ.succ.succ - 1 = i.succ.succ.succ := by omega
    simp only [if_pos (hs 4 (by omega)), if_pos (hs 3 (by omega)),
      if_pos (hs 2 (by omega)), if_pos (hs 1 (by omega)), if_neg (hn 3 (by omega)),
      if_neg (hn 2 (by omega)), if_neg (hn 1 (by omega)), if_neg (hn 0 (by omega)),
      h₄, h₃, h₂, h₁, p, pow_succ, Nat.cast_succ]
    ring

end Proof_S_oeis_a060602

theorem OMA.solution : type_of% @OMA.S_oeis_a060602.main := by
  exact ⟨Proof_S_oeis_a060602.closed_form, Proof_S_oeis_a060602.generating_function⟩
