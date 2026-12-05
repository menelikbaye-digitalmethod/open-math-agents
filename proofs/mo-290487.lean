import OMAStatements.S_mo_290487

/-!
# Anchored increasing triples in permutations

FindStat posed this question and its joint refinement on MathOverflow (290487,
CC BY-SA). SantaDemolisher formalized the catalogue statement and the FindStat
maps Mp00068 and Mp00089. This proof is contributed by @loredan1994 with Codex.
We use the Simion–Schmidt map and count marked adjacencies and superdiagonal
entries by removing the forced entries in each permutation.
-/

section
/-! Structural properties of SantaDemolisher's formalization of FindStat's
Simion–Schmidt and inverse Kreweras maps (MathOverflow 290487). -/
namespace Vincular

open OMA.S_mo_290487

def StandardWord (w : Word) : Prop := w.Perm ((List.range w.length).map (·+1))

theorem get_entry {w : Word} {i : ℕ} (hi : i<w.length) : entry w i = w[i] := by
  simp [entry, List.getElem?_eq_getElem hi]

theorem entry_positions (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem (by simp [positions])
  intro i h₁ h₂
  simp [positions, get_entry h₂]

theorem std_mem {w : Word} (h : StandardWord w) (x : ℕ) :
    x∈w ↔ 0<x ∧ x≤w.length := by
  rw [h.mem_iff,List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; omega
  · rintro ⟨pos,le⟩
    exact ⟨x-1,by omega,by omega⟩

theorem std_nodup {w : Word} (h : StandardWord w) : w.Nodup :=
  h.nodup_iff.mpr (List.nodup_range.map (by intro i j h; exact Nat.succ.inj h))

theorem idx_entry {w : Word} (hw : w.Nodup) {i : ℕ} (hi : i<w.length) :
    w.idxOf (entry w i) = i := by rw [get_entry hi]; exact hw.idxOf_getElem i hi

theorem entry_idx {w : Word} {v : ℕ} (hv : v ∈ w) : entry w (w.idxOf v) = v := by
  have := List.idxOf_lt_length_iff.mpr hv
  rw [get_entry this,List.getElem_idxOf]

def gaps (w : Word) := (positions w).filter (fun i => !(leftMin w i))
def sortedGaps (w : Word) := ((gaps w).map (entry w)).mergeSort (fun a b => a ≥ b)
def gapRank (w : Word) (i : ℕ) := ((gaps w).filter (· < i)).length

theorem ss_len (w : Word) : (simionSchmidt w).length = w.length := by
  simp [simionSchmidt,positions]

theorem ss_entry {w : Word} {i : ℕ} (hi : i<w.length) :
    entry (simionSchmidt w) i = if leftMin w i then entry w i else entry (sortedGaps w) (gapRank w i) := by
  have lt : i < (simionSchmidt w).length := by simpa [ss_len] using hi
  rw [get_entry lt]
  simp [simionSchmidt,positions,gaps,gapRank,sortedGaps]

private theorem RightData_count_before (l : List ℕ) (asc : l.Pairwise (·<·)) (i : ℕ) (hi : i<l.length) :
    (l.filter (· < l[i])).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp asc
    cases i with
    | zero =>
      have none : xs.filter (· < x) = [] := List.filter_eq_nil_iff.mpr (by
        intro t ht; have := all t ht; simp; omega)
      simp [none]
    | succ i =>
      have lt : i<xs.length := by simpa using hi
      have xt := all xs[i] (List.getElem_mem ..)
      simp [xt,ih tail i lt]

private theorem RightData_gapAsc (w : Word) : (gaps w).Pairwise (·<·) :=
  List.pairwise_lt_range.filter _

private theorem RightData_gap_elems (w : Word) :
    (gaps w).map (fun i => entry (sortedGaps w) (gapRank w i)) = sortedGaps w := by
  have len : (sortedGaps w).length = (gaps w).length := by simp [sortedGaps]
  apply List.ext_getElem (by simpa only [List.length_map] using len.symm)
  intro i hi hj
  have lt : i<(gaps w).length := by omega
  simp only [List.getElem_map, gapRank,RightData_count_before _ (RightData_gapAsc w) i lt,get_entry hj]

theorem ss_perm (w : Word) : (simionSchmidt w).Perm w := by
  let f (i : ℕ) := if leftMin w i then entry w i else entry (sortedGaps w) (gapRank w i)
  let recs := (positions w).filter (leftMin w)
  have hp : (recs++gaps w).Perm (positions w) := List.filter_append_perm .. 
  have records : recs.map f = recs.map (entry w) := by
    apply List.map_congr_left
    intro i hi
    have hr := (List.mem_filter.mp hi).2
    simp [f,hr]
  have holes : (gaps w).map f = sortedGaps w := by
    rw [←RightData_gap_elems w]
    apply List.map_congr_left
    intro i hi
    have hr : leftMin w i = false := by simpa using (List.mem_filter.mp hi).2
    simp [f,hr]
  change ((positions w).map f).Perm w
  have p := (hp.map f).symm
  simp only [List.map_append,records,holes] at p
  have q := hp.map (entry w)
  rw [List.map_append] at q
  have e := p.trans (((List.mergeSort_perm _ _).append_left _).trans q)
  rwa [entry_positions w] at e

theorem ss_standard {w : Word} (hw : StandardWord w) : StandardWord (simionSchmidt w) := by
  simpa only [StandardWord,ss_len] using (ss_perm w).trans hw

theorem gap_mem {w : Word} {i : ℕ} : i ∈ gaps w ↔ i<w.length ∧ leftMin w i=false := by
  simp [gaps,positions]

theorem gap_falling {w : Word} {i j : ℕ} (hi : i∈gaps w) (hj : j∈gaps w) (lt : i<j) :
    entry (simionSchmidt w) j ≤ entry (simionSchmidt w) i := by
  have ha := RightData_gapAsc w
  have xi := List.idxOf_lt_length_iff.mpr hi
  have xj := List.idxOf_lt_length_iff.mpr hj
  let G := gaps w
  have ix : G[G.idxOf i]=i := List.getElem_idxOf xi
  have jx : G[G.idxOf j]=j := List.getElem_idxOf xj
  have ij : G.idxOf i < G.idxOf j := by
    rcases lt_trichotomy (G.idxOf i) (G.idxOf j) with l|e|g
    · exact l
    · have : i=j := by
        calc
          i = entry G (G.idxOf i) := (entry_idx hi).symm
          _ = entry G (G.idxOf j) := by rw [e]
          _ = j := entry_idx hj
      omega
    · have rev := List.pairwise_iff_getElem.mp ha _ _ xj xi g
      change G[G.idxOf j] < G[G.idxOf i] at rev
      omega
  obtain ⟨ui,fi⟩ := gap_mem.mp hi
  obtain ⟨uj,fj⟩ := gap_mem.mp hj
  rw [ss_entry ui,ss_entry uj,fi,fj]
  simp only [Bool.false_eq_true,if_false]
  have ri : gapRank w i = G.idxOf i := by
    have eq := RightData_count_before G ha (G.idxOf i) xi
    rw [ix] at eq
    exact eq
  have rj : gapRank w j = G.idxOf j := by
    have eq := RightData_count_before G ha (G.idxOf j) xj
    rw [jx] at eq
    exact eq
  have sl : (sortedGaps w).length = G.length := by simp [sortedGaps,G]
  have sorted : (sortedGaps w).Pairwise (·≥·) := by
    simpa [sortedGaps] using List.pairwise_mergeSort (le:=fun a b : ℕ => decide (a≥b))
      (by intros; simp_all; omega) (by intros; simp; omega) ((gaps w).map (entry w))
  rw [ri,rj,get_entry (w:=sortedGaps w) (i:=G.idxOf i) (by rw [sl]; exact xi),
      get_entry (w:=sortedGaps w) (i:=G.idxOf j) (by rw [sl]; exact xj)]
  apply List.pairwise_iff_getElem.mp sorted _ _ _ _ ij

end Vincular
end

section
namespace VincularSimion
open OMA.S_mo_290487

@[simp] theorem length_simion (w : Word) : (simionSchmidt w).length = w.length := Vincular.ss_len w

theorem record_iff {w : Word} {i : ℕ} : leftMin w i = true ↔ ∀ j < i, entry w i < entry w j := by
  simp [leftMin]

theorem no_triple (w : Word) {i j k : ℕ} (ij : i<j) (jk : j<k) (hk : k<w.length) :
    ¬(entry (simionSchmidt w) i < entry (simionSchmidt w) j ∧
       entry (simionSchmidt w) j < entry (simionSchmidt w) k) := by
  have same (a b : ℕ) (ab : a<b) (hb : b<w.length) (hr : leftMin w a = leftMin w b) :
      entry (simionSchmidt w) b ≤ entry (simionSchmidt w) a := by
    cases ha : leftMin w a with
    | false => exact Vincular.gap_falling (Vincular.gap_mem.mpr ⟨by omega, ha⟩) (Vincular.gap_mem.mpr ⟨hb, hr.symm.trans ha⟩) ab
    | true =>
      have hrec := hr.symm.trans ha
      have h := record_iff.mp hrec a ab
      simpa [Vincular.ss_entry (show a<w.length by omega), Vincular.ss_entry hb, ha, hrec] using h.le
  intro ⟨hij,hjk⟩
  have H₁ := same i j ij (by omega)
  have H₂ := same j k jk hk
  have H₃ := same i k (by omega) hk
  have pair : leftMin w i = leftMin w j ∨ leftMin w j = leftMin w k ∨ leftMin w i = leftMin w k := by
    cases leftMin w i <;> cases leftMin w j <;> cases leftMin w k <;> decide
  rcases pair with p|p|p
  · exact (Nat.not_lt_of_ge (H₁ p)) hij
  · exact (Nat.not_lt_of_ge (H₂ p)) hjk
  · exact (Nat.not_lt_of_ge (H₃ p)) (lt_trans hij hjk)

theorem one_fixed {w : Word} {p : ℕ} (hp : p<w.length) (one : entry w p=1)
    (lower : ∀ j < p, 1 < entry w j) : entry (simionSchmidt w) p = 1 := by
  have hrec : leftMin w p = true := record_iff.mpr (by simpa [one] using lower)
  simp [Vincular.ss_entry hp, hrec, one]

theorem perm_simion (w : Word) : (simionSchmidt w).Perm w := Vincular.ss_perm w

theorem entry_mem (w : Word) {i : ℕ} (hi : i<w.length) : entry w i ∈ w := by
  simp [entry, List.getElem?_eq_getElem hi]

theorem distinct {w : Word} (hn : w.Nodup) {i j : ℕ} (hi : i<w.length) (hj : j<w.length)
    (hne : i ≠ j) : entry w i ≠ entry w j := by
  simpa [entry, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using
    (mt (hn.getElem_inj_iff (i:=i) (j:=j) (hi:=hi) (hj:=hj)).mp hne)

theorem one_at {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p : ℕ}
    (hp : p < w.length) (one : entry w p = 1) : entry (simionSchmidt w) p = 1 := by
  apply one_fixed hp one
  intro i hip
  have hi : i < w.length := lt_trans hip hp
  have H := distinct hn hi hp (Nat.ne_of_lt hip)
  have P := positive _ (entry_mem w hi)
  omega

theorem two_before {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p q : ℕ}
    (hp : p < w.length) (one : entry w p = 1) (two : entry w q = 2) (hq : q < p) :
    entry (simionSchmidt w) q = 2 := by
  have bound := lt_trans hq hp
  have hrecord : leftMin w q = true := by
    apply record_iff.mpr
    intro i hiq
    have hi : i < w.length := lt_trans hiq bound
    have H := distinct hn hi hp (by omega)
    have G := distinct hn hi bound (by omega)
    have P := positive _ (entry_mem w hi)
    omega
  simp [Vincular.ss_entry bound, hrecord, two]

theorem two_after {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) {p q j : ℕ}
    (hq : q<w.length) (one : entry w p = 1) (two : entry w q = 2) (pq : p<q)
    (jpos : entry (simionSchmidt w) j = 2) : p<j := by
  by_contra! hle
  have hp : p < w.length := by omega
  have hj : j < w.length := by omega
  have sq : q < (simionSchmidt w).length := by simpa using hq
  have sp : p < (simionSchmidt w).length := by simpa using hp
  have sj : j < (simionSchmidt w).length := by simpa using hj
  have changed := perm_simion w
  have nd := changed.nodup_iff.mpr hn
  have opos := one_at hn positive hp one
  have memq : q ∈ Vincular.gaps w := by
    apply Vincular.gap_mem.mpr ⟨hq, ?_⟩
    cases h : leftMin w q with
    | false => rfl
    | true => have H := record_iff.mp h p pq; omega
  have memj : j ∈ Vincular.gaps w := by
    apply Vincular.gap_mem.mpr ⟨hj, ?_⟩
    cases h : leftMin w j with
    | false => rfl
    | true =>
      have ej : entry (simionSchmidt w) j = entry w j := by simp [Vincular.ss_entry hj, h]
      have H := distinct hn hj hq (by omega)
      omega
  have le := Vincular.gap_falling memj memq (by omega)
  have neq2 := distinct nd sq sj (by omega)
  have neq1 := distinct nd sq sp (by omega)
  have pos := positive _ (changed.mem_iff.mp (entry_mem _ sq))
  omega

theorem idx_entry {w : Word} (hn : w.Nodup) {j : ℕ} (hj : j < w.length) :
    w.idxOf (entry w j) = j := by
  simpa [entry, List.getElem?_eq_getElem hj] using hn.idxOf_getElem j hj

theorem entry_idx {w : Word} {x : ℕ} (hx : x ∈ w) : entry w (w.idxOf x) = x := by
  simp [entry, hx]

theorem idx_one {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) :
    (simionSchmidt w).idxOf 1 = w.idxOf 1 := by
  have hp := List.idxOf_lt_length_iff.mpr one
  have os := one_at hn positive hp (entry_idx one)
  exact (congrArg (fun x => (simionSchmidt w).idxOf x) os.symm).trans
    (idx_entry ((perm_simion w).nodup_iff.mpr hn) (by simpa using hp))

theorem idx_two_before {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) (two : 2∈w)
    (lt : w.idxOf 2 < w.idxOf 1) : (simionSchmidt w).idxOf 2 = w.idxOf 2 := by
  have hp := List.idxOf_lt_length_iff.mpr one
  have hq := List.idxOf_lt_length_iff.mpr two
  have os := two_before hn positive hp (entry_idx one) (entry_idx two) lt
  exact (congrArg (fun x => (simionSchmidt w).idxOf x) os.symm).trans
    (idx_entry ((perm_simion w).nodup_iff.mpr hn) (by simpa using hq))

theorem idx_two_after {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w) (two : 2∈w)
    (lt : w.idxOf 1 < w.idxOf 2) : w.idxOf 1 < (simionSchmidt w).idxOf 2 :=
  two_after hn positive (List.idxOf_lt_length_iff.mpr two) (entry_idx one) (entry_idx two) lt
    (entry_idx ((perm_simion w).mem_iff.mpr two))

theorem suffix_descending {w : Word} (hn : w.Nodup) (positive : ∀ x ∈ w, 0<x) (one : 1∈w)
    {i j : ℕ} (lb : w.idxOf 1 < i) (lt : i<j) (hj : j<w.length) :
    entry (simionSchmidt w) j < entry (simionSchmidt w) i := by
  have hi := lt_trans lt hj
  have hs := (perm_simion w).nodup_iff.mpr hn
  have hp := List.idxOf_lt_length_iff.mpr one
  have ne := distinct hs (i:=i) (j:=w.idxOf 1) (by simpa) (by simpa) (by omega)
  have neq := distinct hs (i:=i) (j:=j) (by simpa) (by simpa) (by omega)
  have os := one_at hn positive hp (entry_idx one)
  have pos := positive _ ((perm_simion w).mem_iff.mp (entry_mem (simionSchmidt w) (i:=i) (by simpa)))
  have nt := no_triple w lb lt hj
  omega




end VincularSimion
end

section
namespace Vincular
open OMA.S_mo_290487
/-- Move the first letter to its reflected position. Arrange the two intervals
on either side of the letter in the order needed for the anchor gap. -/
def letterMap {n : ℕ} (a : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨if x.val = a.val then n-1-a.val else if a.val < x.val then x.val-a.val-1 else n-a.val+x.val, by
    have := x.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  invFun y := ⟨if y.val = n-1-a.val then a.val else if y.val < n-1-a.val then y.val+a.val+1 else y.val-(n-a.val), by
    have := y.isLt; have := a.isLt; split <;> (try split) <;> omega⟩
  left_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega
  right_inv x := by
    apply Fin.ext
    have := x.isLt; have := a.isLt
    dsimp only
    split_ifs <;> omega

@[simp] theorem letterMap_self {n} (a : Fin n) : letterMap a a = a.rev := by
  apply Fin.ext
  simp [letterMap, Fin.rev]
  omega

def anchorForward {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :=
  (π.trans (letterMap (π 0))).symm

def anchorBackward {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :=
  σ.symm.trans (letterMap (σ.symm 0).rev).symm

def anchorEquiv (n : ℕ) [NeZero n] : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := anchorForward
  invFun := anchorBackward
  left_inv π := by
    ext i
    simp [anchorForward, anchorBackward]
  right_inv σ := by
    have h : (letterMap (σ.symm 0).rev).symm (σ.symm 0) = (σ.symm 0).rev := by
      apply (letterMap (σ.symm 0).rev).injective
      simp
    ext i
    simp [anchorForward,anchorBackward,h]

abbrev word {n : ℕ} (π : Equiv.Perm (Fin n)) : Word :=
  List.ofFn fun i => (π i).val + 1

@[simp] theorem entry_word {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    entry (word π) i.val = (π i).val+1 := by
  simp [entry, word, i.isLt]

theorem idxOf_word {n : ℕ} (π : Equiv.Perm (Fin n)) (a : Fin n) :
    (word π).idxOf (a.val+1) = (π.symm a).val := by
  have hn : (word π).Nodup := List.nodup_ofFn_ofInjective
    (fun _ _ h => π.injective (Fin.ext (Nat.add_right_cancel h)))
  have hi : (π.symm a).val < (word π).length := by simpa [word] using (π.symm a).isLt
  simpa [word] using hn.idxOf_getElem (π.symm a).val hi

theorem word_perm {n} (π : Equiv.Perm (Fin n)) :
    (word π).Perm ((List.range n).map (·+1)) := by
  have he : (List.range n).map (·+1) = List.ofFn (fun i : Fin n => i.val+1) := by
    apply List.ext_getElem <;> simp
  rw [he]
  exact π.ofFn_comp_perm (fun i : Fin n => i.val+1)

end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

theorem filter_range_gt (n b : ℕ) :
    ((List.range n).filter (fun k => decide (b < k+1))).length = n-b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : b ≤ n <;> simp [List.filter_cons, h, Nat.lt_succ_iff] <;> omega

theorem entries_map (w : Word) : (positions w).map (entry w) = w := by
  apply List.ext_getElem
  · simp [positions]
  · intro i _ h
    simp [positions,entry,h]

theorem anchoredTwo_asc (w : Word) (hu : w.Perm ((List.range w.length).map (·+1)))
    (ha : entry w 0 < entry w 1) :
    anchoredTwo w = w.length - entry w 1 := by
  have he : ((positions w).filter fun k =>
      1 < k && entry w 0 < entry w 1 && entry w 1 < entry w k) =
      ((positions w).filter fun k => decide (entry w 1 < entry w k)) := by
    apply List.filter_congr
    intro k hk
    by_cases h : 1 < k
    · simp [h, ha]
    · interval_cases k <;> simp [ha, Nat.not_lt.mpr ha.le]
  rw [anchoredTwo, he]
  let p := fun v : ℕ => decide (entry w 1 < v)
  have heq : ((positions w).filter (p ∘ entry w)).length = (w.filter p).length := by
    conv_rhs => rw [← entries_map w, List.filter_map, List.length_map]
  change ((positions w).filter (p ∘ entry w)).length = _
  rw [heq, (hu.filter p).length_eq, List.filter_map, List.length_map]
  exact filter_range_gt _ _

theorem anchoredTwo_eval {n : ℕ} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (word π) = if (π 0).val < (π 1).val then n+1-(π 1).val else 0 := by
  have a : entry (word π) 0 = (π 0).val+1 := entry_word π 0
  have b : entry (word π) 1 = (π 1).val+1 := by simpa using entry_word π 1
  by_cases h : (π 0).val < (π 1).val
  · rw [if_pos h, anchoredTwo_asc]
    · rw [b]
      simp only [word, List.length_ofFn]
      omega
    · simpa [word] using word_perm π
    · omega
  · rw [if_neg h, anchoredTwo]
    have hd : ¬ entry (word π) 0 < entry (word π) 1 := by omega
    simp only [decide_eq_false hd, Bool.and_false, Bool.false_and ]
    simp
end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

theorem anchor_gap {n} (π : Equiv.Perm (Fin (n+2))) :
    anchoredTwo (word π) =
      ((word (anchorEquiv (n+2) π)).idxOf 1) -
      ((word (anchorEquiv (n+2) π)).idxOf 2) - 1 := by
  have hp := idxOf_word (anchorEquiv (n+2) π) (0 : Fin (n+2))
  have hq := idxOf_word (anchorEquiv (n+2) π) (1 : Fin (n+2))
  simp only [Fin.val_zero, Fin.val_one] at hp hq
  rw [anchoredTwo_eval, hp, hq]
  change _ = (letterMap (π 0) (π 0)).val - (letterMap (π 0) (π 1)).val - 1
  have hne : (π 1).val ≠ (π 0).val := by
    intro e
    have e' : (1 : Fin (n+2)) = 0 := π.injective (Fin.ext e)
    simp at e'
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  simp only [letterMap, Equiv.coe_fn_mk, if_pos rfl, if_neg hne]
  split_ifs <;> omega

theorem distribution_congr_equiv {α : Type} (n : ℕ) (f g : Word → α)
    (e : Equiv.Perm (Equiv.Perm (Fin n))) (h : ∀ π, f (word π) = g (word (e π))) :
    distribution n f = distribution n g := by
  let G := fun π : Equiv.Perm (Fin n) => g (word π)
  have he : (fun π : Equiv.Perm (Fin n) => f (word π)) = G ∘ e := funext h
  change Multiset.map _ _ = Multiset.map G _
  rw [he, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem left_gap_distribution (n : ℕ) :
    distribution (n+2) anchoredTwo =
      distribution (n+2) (fun w => w.idxOf 1 - w.idxOf 2 - 1) :=
  distribution_congr_equiv _ _ _ (anchorEquiv _) anchor_gap

end Vincular
end

section
/-! The record statistic of the maps in SantaDemolisher's FindStat formalization. -/
namespace Vincular
open OMA.S_mo_290487

def cyclicVal (n i : ℕ) := (i+1)%n+1
def invPos (w : Word) (i : ℕ) := w.idxOf (cyclicVal w.length i)

theorem cv_last {n : ℕ} (h : 0<n) : cyclicVal n (n-1) = 1 := by
  simp [cyclicVal,show n-1+1=n by omega]

theorem cv_init {n i : ℕ} (hi : i<n-1) : cyclicVal n i=i+2 := by
  simp [cyclicVal,Nat.mod_eq_of_lt (show i+1<n by omega)]

theorem invPos_value {w : Word} (hw : StandardWord w) (hn : 0<w.length) (i : ℕ) :
    entry w (invPos w i) = cyclicVal w.length i ∧ invPos w i < w.length := by
  have hm : cyclicVal w.length i ∈ w := (std_mem hw _).mpr (by
    have := Nat.mod_lt (i+1) hn
    unfold cyclicVal; omega)
  exact ⟨entry_idx hm,List.idxOf_lt_length_iff.mpr hm⟩

theorem invPos_perm {w : Word} (hw : StandardWord w) (hn : 0<w.length) :
    ((positions w).map (invPos w)).Perm (positions w) := by
  have d : (positions w).Nodup := List.nodup_range
  have inj : ∀ i∈positions w, ∀ j∈positions w, invPos w i=invPos w j → i=j := by
    intro i hi j hj e
    simp [positions] at hi hj
    have eq := (invPos_value hw hn i).1.symm.trans ((congrArg (entry w) e).trans (invPos_value hw hn j).1)
    by_cases il : i=w.length-1 <;> by_cases jl : j=w.length-1
    · omega
    · rw [il,cv_last hn,cv_init (by omega)] at eq; omega
    · rw [jl,cv_last hn,cv_init (by omega)] at eq; omega
    · rw [cv_init (i:=i) (by omega),cv_init (i:=j) (by omega)] at eq; omega
  apply (List.perm_ext_iff_of_nodup (d.map_on inj) d).mpr
  intro t
  simp only [positions,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (invPos_value hw hn i).2
  · intro ht
    have mv : entry w t ∈ w := get_entry ht ▸ List.getElem_mem ht
    have ⟨vpos,vle⟩ := (std_mem hw _).mp mv
    by_cases one : entry w t = 1
    · refine ⟨w.length-1,by omega,?_⟩
      rw [invPos,cv_last hn,←one,idx_entry (std_nodup hw) ht]
    · refine ⟨entry w t-2,by omega,?_⟩
      rw [invPos,cv_init (by omega),show entry w t-2+2=entry w t by omega,idx_entry (std_nodup hw) ht]

theorem ss_one {w : Word} (hw : StandardWord w) (hn : 0<w.length) :
    (simionSchmidt w).idxOf 1 = w.idxOf 1 := by
  have mo : 1∈w := (std_mem hw _).mpr (by omega)
  have hp := List.idxOf_lt_length_iff.mpr mo
  have lmin : leftMin w (w.idxOf 1)=true := by
    apply List.all_eq_true.mpr
    intro j hj
    have hl := List.mem_range.mp hj
    have hj' : j<w.length := by omega
    have mem : entry w j ∈ w := get_entry hj' ▸ List.getElem_mem hj'
    have pos := ((std_mem hw _).mp mem).1
    have ne : entry w j ≠ 1 := by
      intro e
      have eq := idx_entry (std_nodup hw) hj'
      rw [e] at eq
      omega
    simp [entry_idx mo]; omega
  have eo : entry (simionSchmidt w) (w.idxOf 1)=1 := by simp [ss_entry hp,lmin,entry_idx mo]
  have eq := idx_entry (std_nodup (ss_standard hw)) (i := w.idxOf 1) (ss_len w ▸ hp)
  rwa [eo] at eq

theorem after_one_gap {w : Word} (hw : StandardWord w) {i : ℕ} (lo : w.idxOf 1 < i) (hi : i<w.length) :
    i ∈ gaps w := by
  apply gap_mem.mpr
  refine ⟨hi,?_⟩
  have mo : 1∈w := (std_mem hw _).mpr (by omega)
  have mv : entry w i∈w := get_entry hi ▸ List.getElem_mem hi
  have pos := ((std_mem hw _).mp mv).1
  by_contra! h
  have ht : leftMin w i = true := by simpa using h
  have l := List.all_eq_true.mp ht _ (List.mem_range.mpr lo)
  simp [entry_idx mo] at l
  omega

theorem inv_entry {w : Word} {i : ℕ} (hi : i<w.length) :
    entry (invKreweras w) i = invPos w i + 1 := by
  have lt : i<(invKreweras w).length := by simpa [invKreweras,positions] using hi
  rw [get_entry lt]
  simp [invKreweras,positions,invPos,cyclicVal]

private theorem Right_count_ge_range (n p : ℕ) :
    (List.range n).countP (fun i => decide (p ≤ i)) = n-p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : p≤n <;> simp [h] <;> omega

theorem rightRecords_transform {w : Word} (hw : StandardWord w) (hn : 0<w.length) :
    rightRecords (fun a b => a>b) (invKreweras (simionSchmidt w)) = w.length-w.idxOf 1 := by
  let s := simionSchmidt w
  have hs : StandardWord s := ss_standard hw
  have len : s.length=w.length := ss_len w
  have hsn : 0<s.length := by omega
  have ov : invPos s (s.length-1)=w.idxOf 1 := by rw [invPos,cv_last hsn,ss_one hw hn]
  have rpos : positions (invKreweras s) = positions s := by simp [positions,invKreweras]
  change rightRecords _ (invKreweras s) = _
  unfold rightRecords
  rw [rpos,←List.countP_eq_length_filter]
  let p := w.idxOf 1
  have rr : (positions s).countP (fun i => (positions s).all fun j =>
      decide (j ≤ i) || decide (entry (invKreweras s) i > entry (invKreweras s) j)) =
      (positions s).countP ((fun k => decide (p ≤ k)) ∘ invPos s) := by
    apply List.countP_congr
    intro i hi
    have ilt := List.mem_range.mp hi
    simp only [Function.comp_apply,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true]
    constructor
    · intro h
      have lj : s.length-1<s.length := by omega
      have sub := h (s.length-1) (List.mem_range.mpr lj)
      rw [inv_entry ilt,inv_entry lj,ov] at sub
      by_cases eq : i=s.length-1
      · rw [eq,ov]
      · dsimp [p]; omega
    · intro h j hj
      have jlt := List.mem_range.mp hj
      by_cases ij : j ≤ i
      · exact Or.inl ij
      right
      rw [inv_entry ilt,inv_entry jlt]
      have iv := (invPos_value hs hsn i)
      have jv := (invPos_value hs hsn j)
      have ne : invPos s i ≠ invPos s j := by
        intro e
        have eq := iv.1.symm.trans ((congrArg (entry s) e).trans jv.1)
        rw [cv_init (i:=i) (by omega)] at eq
        by_cases jl : j=s.length-1
        · rw [jl,cv_last hsn] at eq; omega
        · rw [cv_init (i:=j) (by omega)] at eq; omega
      by_cases jl : j=s.length-1
      · rw [jl,ov] at ne ⊢; dsimp [p] at h; omega
      have pv : invPos s i ≠ p := by
        intro e
        have mo : 1∈s := (std_mem hs _).mpr (by omega)
        have oneval : entry s p=1 := by
          change entry (simionSchmidt w) (w.idxOf 1)=1
          rw [←ss_one hw hn]; exact entry_idx mo
        rw [e,oneval,cv_init (by omega)] at iv
        omega
      by_contra! bad
      have hlt : invPos s i < invPos s j := by omega
      have gi := after_one_gap hw (i:=invPos s i) (by change p < _; omega) (by omega)
      have gj := after_one_gap hw (i:=invPos s j) (by change p < _; omega) (by omega)
      have dec := gap_falling gi gj hlt
      change entry s _ ≤ entry s _ at dec
      rw [iv.1,jv.1,cv_init (i:=i) (by omega),cv_init (i:=j) (by omega)] at dec
      omega
  rw [rr,←List.countP_map,(invPos_perm hs hsn).countP_congr (by intros; rfl)]
  exact (Right_count_ge_range s.length p).trans (by rw [len])
end Vincular
end

section
/-! In the inverse Kreweras map of a 123-avoiding word, every anchored
increasing triple ends at the final entry (the original position of 1).
This uses SantaDemolisher's formalization of FindStat Mp00089. -/
namespace Vincular
open OMA.S_mo_290487

private theorem RightAnchor_count_open_range (n a b : ℕ) :
    (List.range n).countP (fun k => decide (a<k ∧ k<b)) = min n b - (a+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.countP_append,ih]
    by_cases h : a<n ∧ n<b <;> simp [h] <;> omega

private theorem RightAnchor_count_good (l : List ℕ) (f : ℕ → Bool) :
    (l.map (fun i => if f i then 1 else 0)).sum = l.countP f := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih,List.countP_cons,Nat.add_comm]

theorem anchoredOne_inv {s : Word} (hs : StandardWord s) (hn : 2 ≤ s.length)
    (avoid : ∀ {i j k : ℕ}, i < j → j < k → k < s.length →
      ¬ (entry s i < entry s j ∧ entry s j < entry s k)) :
    anchoredOne (invKreweras s) = s.idxOf 1 - s.idxOf 2 - 1 := by
  have pos : 0<s.length := by omega
  let v := invKreweras s
  let last := s.length-1
  have hlast : last<s.length := by dsimp [last]; omega
  let p := s.idxOf 1
  let q := s.idxOf 2
  have p_lt : p<s.length := List.idxOf_lt_length_iff.mpr ((std_mem hs _).mpr (by omega))
  have zero_val : invPos s 0=q := by
    dsimp [q,invPos]
    rw [cv_init (show 0<s.length-1 by omega)]
  have last_val : invPos s last=p := by simp [last,invPos,p,cv_last pos]
  have vpos : positions v=positions s := by simp [v,positions,invKreweras]
  let test (j k : ℕ) : Bool := decide (0<j) && decide (j<k) &&
    decide (entry v 0<entry v j) && decide (entry v j<entry v k)
  let good (j : ℕ) := decide (q < invPos s j ∧ invPos s j<p)
  have test_iff (j k : ℕ) (hj : j<s.length) (hk : k<s.length) :
      test j k = true ↔ good j=true ∧ k=last := by
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,good, v,inv_entry pos,inv_entry hj,inv_entry hk,zero_val]
    constructor
    · rintro ⟨⟨⟨jpos,jk⟩,qj⟩,jk'⟩
      have kl : k=last := by
        by_contra ne
        have k_lt : k<s.length-1 := by change k≠s.length-1 at ne; omega
        have hm := avoid (i:=invPos s 0) (j:=invPos s j) (k:=invPos s k)
          (by omega) (by omega) (invPos_value hs pos k).2
        have e0 := (invPos_value hs pos 0).1
        have ej := (invPos_value hs pos j).1
        have ek := (invPos_value hs pos k).1
        rw [e0,ej,ek,cv_init (i:=0) (by omega),cv_init (i:=j) (by omega),cv_init k_lt] at hm
        omega
      subst k
      rw [last_val] at jk'
      exact ⟨⟨by omega,by omega⟩,rfl⟩
    · rintro ⟨⟨qj,jp⟩,rfl⟩
      have nz : j≠0 := by intro e; rw [e,zero_val] at qj; omega
      have nl : j≠last := by intro e; rw [e,last_val] at jp; omega
      rw [last_val]
      dsimp [last] at *
      omega
  have inner (j : ℕ) (hj : j∈positions s) :
      ((positions s).filter (test j)).length = if good j then 1 else 0 := by
    rw [←List.countP_eq_length_filter]
    by_cases h : good j=true
    · simp only [h,if_true]
      calc
        _ = (positions s).countP (fun k => k==last) := by
          apply List.countP_congr
          intro k hk
          simp [test_iff j k (List.mem_range.mp hj) (List.mem_range.mp hk),h]
        _ = 1 := by
          rw [←List.count_eq_countP,positions,List.count_range,if_pos hlast]
    · simp only [h]
      calc
        _ = (positions s).countP (fun _ => false) := by
          apply List.countP_congr
          intro k hk
          simp [test_iff j k (List.mem_range.mp hj) (List.mem_range.mp hk),h]
        _ = 0 := by simp
  change anchoredOne v=_
  unfold anchoredOne
  rw [vpos]
  change ((positions s).map (fun j => ((positions s).filter (test j)).length)).sum=_
  rw [List.map_congr_left inner,RightAnchor_count_good]
  change (positions s).countP ((fun i => decide (q < i ∧ i<p)) ∘ invPos s)=_
  rw [←List.countP_map,(invPos_perm hs pos).countP_congr (by intros; rfl)]
  rw [positions,RightAnchor_count_open_range,min_eq_right (by omega)]
  dsimp [p,q]
  omega

end Vincular
end

section
/-! The gap statistic and the unrefined assertion of the FindStat question. -/
namespace Vincular
open OMA.S_mo_290487

theorem ss_gap {w : Word} (hw : StandardWord w) (hn : 2≤w.length) :
    (simionSchmidt w).idxOf 1 - (simionSchmidt w).idxOf 2 - 1 = w.idxOf 1 - w.idxOf 2 - 1 := by
  have nd := std_nodup hw
  have pos : ∀ x∈w, 0<x := fun x h => ((std_mem hw x).mp h).1
  have one : 1 ∈ w := (std_mem hw 1).mpr ⟨by omega,by omega⟩
  have two : 2 ∈ w := (std_mem hw 2).mpr ⟨by omega,hn⟩
  rw [VincularSimion.idx_one nd pos one]
  by_cases h : w.idxOf 2 < w.idxOf 1
  · rw [VincularSimion.idx_two_before nd pos one two h]
  · have ne : w.idxOf 1 ≠ w.idxOf 2 := by simp [List.idxOf_inj one]
    have lt := VincularSimion.idx_two_after nd pos one two (by omega)
    omega

private theorem Synthesis_small_anchor {w : Word} (h : w.length≤1) :
    anchoredTwo w = anchoredOne (invKreweras (simionSchmidt w)) := by
  rcases w with _|⟨a,_|⟨b,l⟩⟩
  · rfl
  · simp [anchoredOne,anchoredTwo,invKreweras,simionSchmidt,positions, leftMin, List.range_succ]
  · simp at h

theorem anchoredOne_transform {w : Word} (hw : StandardWord w) (hn : 2 ≤ w.length) :
    anchoredOne (invKreweras (simionSchmidt w)) = w.idxOf 1 - w.idxOf 2 - 1 := by
  apply (anchoredOne_inv (ss_standard hw) (by simpa using hn) ?_).trans (ss_gap hw hn)
  intro i j k ij jk hk
  exact VincularSimion.no_triple w ij jk (by simpa using hk)

theorem unrefined : ∀ n : ℕ, distribution n anchoredTwo =
    distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w))) := by
  intro n
  by_cases small : n ≤ 1
  · apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    apply Synthesis_small_anchor
    simpa [word] using small
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    rw [left_gap_distribution]
    apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    change (word π).idxOf 1 - (word π).idxOf 2 - 1 = anchoredOne (invKreweras (simionSchmidt (word π)))
    let w := word π
    have hw : StandardWord w := by simpa [w, StandardWord, word] using word_perm π
    have length : 2≤w.length := by simp [w]
    exact (anchoredOne_transform hw length).symm


end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
/-- Number of new running minima in w below the current threshold t. -/
def below (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (if x<t then 1 else 0) + below (min t x) xs

/-- A larger available value in an increasing run never contributes a record. -/
theorem below_skip {t : ℕ} (s w : List ℕ) (h : ∀ x∈s, t ≤ x) :
    below t (s++w) = below t w := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    simp only [List.cons_append, below, if_neg (Nat.not_lt.mpr hx), zero_add, min_eq_left hx]
    exact ih (fun y hy => h y (by simp [hy]))

theorem below_blocks (B : List (ℕ × List ℕ))
    (hs : ∀ b∈B, ∀ x∈b.2, b.1 ≤ x) (t : ℕ) :
    below t (B.flatMap fun b => b.1 :: b.2) = below t (B.map Prod.fst) := by
  induction B generalizing t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons, List.cons_append, List.map_cons, below]
    rw [below_skip b.2 _ (fun x hx => le_trans (min_le_right _ _) (hs b (by simp) x hx))]
    rw [ih (fun b' hb => hs b' (by simp [hb]))]

def minPositions (w : Word) (t : ℕ) : ℕ :=
  ((positions w).filter fun i => leftMin w i && entry w i < t).length

private theorem Records_cons_entry (x : ℕ) (xs : Word) (i : ℕ) :
    entry (x::xs) (i+1) = entry xs i := by simp [entry]

private theorem Records_cons_leftMin (x : ℕ) (xs : Word) (i : ℕ) :
    leftMin (x::xs) (i+1) = (decide (entry xs i < x) && leftMin xs i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [leftMin, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Bool.and_eq_true, Records_cons_entry]
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · simpa [entry] using h 0 (by omega)
    · simpa [Records_cons_entry] using h (j+1) (by omega)
  · rintro ⟨hx,hi⟩ j hj
    cases j with
    | zero => simpa [entry] using hx
    | succ j => simpa [Records_cons_entry] using hi j (by omega)

theorem minPositions_eq_below (w : Word) (t : ℕ) : minPositions w t = below t w := by
  induction w generalizing t with
  | nil => simp [minPositions,positions,below]
  | cons x xs ih =>
    unfold minPositions
    rw [show positions (x::xs) = 0 :: (positions xs).map (·+1) by
      simp [positions, List.range_succ_eq_map]]
    simp only [List.filter_cons, List.filter_map, List.length_map]
    have h : (fun i => leftMin (x::xs) (i+1) && decide (entry (x::xs) (i+1)<t)) =
        (fun i => leftMin xs i && decide (entry xs i < min t x)) := by
      funext i
      rw [Records_cons_leftMin, Records_cons_entry]
      simp [lt_min_iff, Bool.and_comm, Bool.and_assoc, Bool.and_left_comm]
    have hz : leftMin (x::xs) 0 = true := rfl
    have ex : entry (x::xs) 0 = x := rfl
    simp only [Function.comp_def, h, hz, ex, Bool.true_and, below]
    change _ = _ + below (min t x) xs
    rw [← ih]
    by_cases ht : x<t <;> simp [ht,minPositions,Nat.add_comm]

/-- The precise record statistic in the catalogue is unchanged by expanding
each representative to a block of greater entries. -/
theorem below_eq_left_count (w : Word) (t : ℕ) (ht : ∀ x∈w, x<t) :
    below t w = ((positions w).filter (leftMin w)).length := by
  rw [← minPositions_eq_below]
  unfold minPositions
  congr 1
  apply List.filter_congr
  intro i hi
  have hii : i<w.length := List.mem_range.mp hi
  have hv : entry w i < t := by
    simpa [entry,hii] using ht w[i] (List.getElem_mem ..)
  simp [hv]

def suffixRecords : Word → ℕ
  | [] => 0
  | a::l => (if ∀ x∈l, a<x then 1 else 0) + suffixRecords l

theorem delete_nonrecord (p s : Word) (x : ℕ) (hx : ∃ z∈s, z ≤ x) :
    suffixRecords (p++x::s) = suffixRecords (p++s) := by
  obtain ⟨z,hz,hle⟩ := hx
  induction p with
  | nil =>
    have h : ¬∀ y∈s, x<y := fun t => (Nat.not_lt.mpr hle) (t z hz)
    simp [suffixRecords,h]
  | cons a p ih =>
    have h : (∀ y∈p++x::s, a<y) ↔ ∀ y∈p++s, a<y := by
      simp only [List.mem_append,List.mem_cons, forall_eq_or_imp, or_imp, forall_and]
      constructor
      · grind
      · rintro ⟨hp,hs⟩
        exact ⟨hp, fun y hy => hy ▸ (lt_of_lt_of_le (hs z hz) hle), hs⟩
    simp only [List.cons_append,suffixRecords, h, ih]

end Vincular
end

section
namespace Vincular
/-- Mark positions are zero-based. At first value a+1, reverse the first a
edges onto the top a positions and shift the remaining edges down. -/
def markRelabel (N a : ℕ) (ha : a ≤ N) : Equiv.Perm (Fin N) where
  toFun i := ⟨if i.val<a then N-1-i.val else i.val-a, by have := i.isLt; split <;> omega⟩
  invFun j := ⟨if j.val<N-a then j.val+a else N-1-j.val, by have := j.isLt; split <;> omega⟩
  left_inv i := by apply Fin.ext; have := i.isLt; dsimp only; split_ifs <;> omega
  right_inv j := by apply Fin.ext; have := j.isLt; dsimp only; split_ifs <;> omega

theorem marked_prefix {N a} (ha : a ≤ N) (E : Finset (Fin N)) :
    ((E.map (markRelabel N a ha).toEmbedding).filter (fun j => N-a ≤ j.val)).card =
    (E.filter (fun i => i.val < a)).card := by
  rw [Finset.filter_map]
  simp only [Finset.card_map, Equiv.coe_toEmbedding]
  congr 1
  apply Finset.filter_congr
  intro i hi
  have := i.isLt
  change (N-a ≤ (if i.val < a then N-1-i.val else i.val-a)) ↔ _
  split_ifs <;> omega

/-- Boundary between the two relabeled intervals gives precisely the
forbidden marked edge immediately preceding the first letter. -/
theorem mark_forbidden {N a} (ha : a ≤ N) (i : Fin N) :
    (markRelabel N a ha i).val = N-a ↔ i.val+1 = a := by
  change (if i.val<a then N-1-i.val else i.val-a) = N-a ↔ _
  have := i.isLt
  split_ifs <;> omega

theorem mark_forbidden_first {N a} (ha : a ≤ N) (hab : a < N) (i : Fin N) :
    (markRelabel N a ha i).val = 0 ↔ i.val = a := by
  change (if i.val<a then N-1-i.val else i.val-a) = 0 ↔ _
  have := i.isLt
  split_ifs <;> omega

theorem mark_forbidden_second {N a b} (hb : b ≤ N) (hab : a < b) (i : Fin N) :
    (markRelabel N a (by omega) i).val = b-a-1 ↔ i.val+1 = b := by
  change (if i.val<a then N-1-i.val else i.val-a) = b-a-1 ↔ _
  have := i.isLt
  split_ifs <;> omega
end Vincular
end

section
namespace Vincular

/-- The coefficient of the top remaining fiber in the binomial transform is one. -/
theorem recover_fibers (n : ℕ) (f g : ℕ → ℕ)
    (h : ∀ j ≤ n, (∑ t ∈ Finset.range (n+1), f t * t.choose j) =
      ∑ t ∈ Finset.range (n+1), g t * t.choose j) :
    ∀ t ≤ n, f t = g t := by
  intro t ht
  suffices aux : ∀ d ≤ n, f (n-d) = g (n-d) by
    simpa [Nat.sub_sub_self ht] using aux (n-t) (Nat.sub_le _ _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    let j := n-d
    have hj : j ≤ n := Nat.sub_le _ _
    have hjm : j ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
    have rest : (∑ t ∈ (Finset.range (n+1)).erase j, f t * t.choose j) =
        ∑ t ∈ (Finset.range (n+1)).erase j, g t * t.choose j := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hne, hk'⟩ := Finset.mem_erase.mp hk
      have hkbound := Finset.mem_range.mp hk'
      by_cases hlt : k < j
      · simp [Nat.choose_eq_zero_of_lt hlt]
      · have hs : n-k < d := by dsimp [j] at *; omega
        have he := ih (n-k) hs (Nat.sub_le _ _)
        rw [show n-(n-k) = k by omega] at he
        rw [he]
    have eq := h j hj
    rw [← Finset.sum_erase_add _ _ hjm, ← Finset.sum_erase_add _ _ hjm] at eq
    simpa [rest] using eq
end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

/-- The open refinement expressed entirely in the original permutation. -/
def plainRight (w : Word) : ℕ × ℕ × ℕ × ℕ :=
  (w.idxOf 1-w.idxOf 2-1, w.length-w.idxOf 1,
  ((positions w).filter fun i => entry w i == i+2).length,
  rightRecords (fun a b => a<b) w)

theorem rightStats_eq_plain {w : Word} (hw : StandardWord w) (hn : 2≤w.length) :
    rightStats w = plainRight w := by
  simp only [rightStats, plainRight, anchoredOne_transform hw hn,
    rightRecords_transform hw (by omega)]

theorem refined_iff_plain (n : ℕ) :
    distribution (n+2) leftStats = distribution (n+2) rightStats ↔
    distribution (n+2) leftStats = distribution (n+2) plainRight := by
  have he : distribution (n+2) rightStats = distribution (n+2) plainRight := by
    apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π
    change rightStats (word π) = plainRight (word π)
    apply rightStats_eq_plain
    · simpa only [StandardWord,word,List.length_ofFn] using word_perm π
    · simp only [word,List.length_ofFn]; omega
  rw [he]

theorem one_refined : distribution 1 leftStats = distribution 1 rightStats := by
  apply distribution_congr_equiv _ _ _ (Equiv.refl _)
  intro π
  have e : π = Equiv.refl _ := Subsingleton.elim _ _
  subst π
  decide

theorem full_of_plain (h : ∀ n, distribution (n+2) leftStats = distribution (n+2) plainRight) :
    (∀ n : ℕ, distribution n anchoredTwo =
      distribution n (fun w => anchoredOne (invKreweras (simionSchmidt w)))) ∧
    (∀ n : ℕ, 0 < n → distribution n leftStats = distribution n rightStats) := by
  refine ⟨unrefined, ?_⟩
  intro n hn
  obtain _|_|n := n
  · omega
  · exact one_refined
  · exact (refined_iff_plain n).mpr (h n)

end Vincular
end

section
namespace Vincular
/-- Matching the unrestricted distribution and every positive-anchor fiber
also determines the zero-anchor fiber, including the degenerate ascent that
has no larger third entry. -/
theorem dist_from_positive {β : Type*} [DecidableEq β] (X Y : Multiset (ℕ × β))
    (ht : X.map Prod.snd = Y.map Prod.snd)
    (hp : ∀ k b, 0<k → X.count (k,b) = Y.count (k,b)) : X=Y := by
  let p := fun z : ℕ × β => 0<z.1
  have h : X.filter p = Y.filter p := by
    ext ⟨k,b⟩
    by_cases hk : 0<k
    · rw [Multiset.count_filter_of_pos (p:=p) hk, Multiset.count_filter_of_pos (p:=p) hk]
      exact hp _ _ hk
    · rw [Multiset.count_filter_of_neg (p:=p) hk, Multiset.count_filter_of_neg (p:=p) hk]
  have splitX := Multiset.filter_add_not p X
  have splitY := Multiset.filter_add_not p Y
  let q := fun z : ℕ × β => ¬p z
  have tail : (X.filter q).map Prod.snd = (Y.filter q).map Prod.snd := by
    rw [← splitX, ← splitY, Multiset.map_add, Multiset.map_add, h] at ht
    exact add_left_cancel ht
  have reconstruct (Z : Multiset (ℕ × β)) :
      ((Z.filter q).map Prod.snd).map (Prod.mk 0) = Z.filter q := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (Z.filter q)]
    apply Multiset.map_congr rfl
    rintro ⟨k,b⟩ hb
    have hz := (Multiset.mem_filter.mp hb).2
    have : k=0 := by change ¬0<k at hz; omega
    simp [this]
  have z := congrArg (Multiset.map (Prod.mk 0)) tail
  rw [reconstruct, reconstruct] at z
  calc
    X = _ := splitX.symm
    _ = _ := congrArg₂ (·+·) h z
    _ = Y := splitY

/-- Recover exact success-count fibers after matching all marked-subset
binomial moments within each anchor/record slice. -/
theorem bounded_moment_ext {β : Type*} [DecidableEq β] (n : ℕ) (X Y : Multiset (ℕ × β))
    (xb : ∀ z∈X, z.1 ≤ n) (yb : ∀ z∈Y, z.1 ≤ n)
    (hm : ∀ b j, j ≤ n →
      (∑ k ∈ Finset.range (n+1), X.count (k,b) * k.choose j) =
      ∑ k ∈ Finset.range (n+1), Y.count (k,b) * k.choose j) : X = Y := by
  ext ⟨k,b⟩
  by_cases hk : k ≤ n
  · exact recover_fibers n _ _ (hm b) k hk
  · rw [Multiset.count_eq_zero_of_notMem,Multiset.count_eq_zero_of_notMem]
    · exact fun h => hk (yb _ h)
    · exact fun h => hk (xb _ h)


end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
abbrev Stats := ℕ × ℕ × ℕ × ℕ
def omitAnchor (z : Stats) := (z.2.2.1,z.2.1,z.2.2.2)
def successFirst (z : Stats) := (z.2.2.1,z.1,z.2.1,z.2.2.2)

theorem exact_marked_fibers (X Y : Multiset Stats) (n : ℕ)
    (xb : ∀ z∈X, z.2.2.1 ≤ n) (yb : ∀ z∈Y, z.2.2.1 ≤ n)
    (withoutAnchor : ∀ a r j, j ≤ n →
      (∑ t ∈ Finset.range (n+1), (X.map omitAnchor).count (t,a,r)*t.choose j) =
       ∑ t ∈ Finset.range (n+1), (Y.map omitAnchor).count (t,a,r)*t.choose j)
    (positiveAnchor : ∀ k a r j, 0 < k → j ≤ n →
      (∑ t ∈ Finset.range (n+1), X.count (k,a,t,r)*t.choose j) =
       ∑ t ∈ Finset.range (n+1), Y.count (k,a,t,r)*t.choose j) : X=Y := by
  have bound (Z : Multiset Stats) (h : ∀ z∈Z, z.2.2.1≤n) :
      ∀ v∈Z.map omitAnchor, v.1≤n := by
    intro v hv
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hv
    exact h z hz
  have total : X.map omitAnchor = Y.map omitAnchor := by
    apply bounded_moment_ext n _ _ (bound X xb) (bound Y yb)
    rintro ⟨a,r⟩ j
    exact withoutAnchor a r j
  have marg := congrArg (Multiset.map (fun v : ℕ × ℕ × ℕ => (v.2.1,v.1,v.2.2))) total
  rw [Multiset.map_map,Multiset.map_map] at marg
  apply dist_from_positive _ _ marg
  rintro k ⟨a,s,r⟩ hk
  by_cases hs : s ≤ n
  · exact recover_fibers n _ _ (positiveAnchor k a r · hk) s hs
  · rw [Multiset.count_eq_zero_of_notMem,Multiset.count_eq_zero_of_notMem]
    · exact fun h => hs (yb _ h)
    · exact fun h => hs (xb _ h)

end Vincular
end

section
namespace Vincular

theorem sum_mark_fibers {α M : Type*} [DecidableEq M] [Fintype M]
    (A : Finset α) (marks : α → Finset M) (j : ℕ) :
    (∑ x ∈ A, (marks x).card.choose j) =
    ∑ E ∈ (Finset.univ : Finset M).powersetCard j, (A.filter fun x => E ⊆ marks x).card := by
  classical
  let P := (Finset.univ : Finset M).powersetCard j
  have row (x : α) : (marks x).card.choose j =
      ∑ E ∈ P, if E ⊆ marks x then 1 else 0 := by
    rw [Finset.sum_boole]
    have same : P.filter (fun E => E ⊆ marks x) = (marks x).powersetCard j := by
      ext E
      simp [P,Finset.mem_powersetCard,and_comm]
    rw [same,Finset.card_powersetCard]; simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  rw [Finset.sum_boole]; simp

/-- Regroup the left count as coefficients of each possible number of marks.
The predicate can fix anchor, first letter and record count simultaneously. -/
theorem regroup_by_card {α : Type*} (A : Finset α) (t : α → ℕ) (n j : ℕ)
    (hb : ∀ x∈A, t x ≤ n) :
    (∑ k ∈ Finset.range (n+1), (A.filter fun x => t x=k).card * k.choose j) =
    ∑ x ∈ A, (t x).choose j := by
  classical
  have row (k : ℕ) : (A.filter fun x => t x=k).card * k.choose j =
      ∑ x ∈ A, if t x=k then k.choose j else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [row]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have ht : t x ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le (hb x hx))
  simpa [ht, eq_comm] using
    (Finset.sum_ite_eq' (Finset.range (n+1)) (t x) (fun k => k.choose j))

theorem compare_marked {α β M : Type*} [DecidableEq M] [Fintype M]
    (A : Finset α) (B : Finset β) (L : α → Finset M) (R : β → Finset M)
    (e : Equiv.Perm M) (j : ℕ)
    (h : ∀ E : Finset M, E.card = j →
      (A.filter fun x => E ⊆ L x).card = (B.filter fun y => E.map e.toEmbedding ⊆ R y).card) :
    (∑ x ∈ A, (L x).card.choose j) = ∑ y ∈ B, (R y).card.choose j := by
  classical
  rw [sum_mark_fibers, sum_mark_fibers]
  calc
    _ = ∑ E ∈ (Finset.univ : Finset M).powersetCard j, (B.filter fun y => E.map e.toEmbedding ⊆ R y).card := by
      apply Finset.sum_congr rfl
      intro E hE
      exact h E (Finset.mem_powersetCard.mp hE).2
    _ = _ := by
      conv_rhs => rw [← Finset.map_univ_equiv e, Finset.powersetCard_map, Finset.sum_map]
      rfl



end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
/-- The bijection proving the first conjecture also transports the first
value to the transformed number of right-to-left maxima. -/
theorem first_value_transport {n : ℕ} (π : Equiv.Perm (Fin (n+2))) :
    entry (word π) 0 =
      rightRecords (fun a b => a>b) (invKreweras (simionSchmidt (word (anchorEquiv (n+2) π)))) := by
  let σ := anchorEquiv (n+2) π
  have hw : StandardWord (word σ) := by simpa only [StandardWord,word,List.length_ofFn] using word_perm σ
  rw [rightRecords_transform hw (by simp only [word,List.length_ofFn]; omega),
      show entry (word π) 0 = (π 0).val+1 from entry_word π 0]
  have hv := idxOf_word σ (0 : Fin (n+2))
  simp only [Fin.val_zero] at hv
  change (π 0).val + 1 = (word σ).length - (word σ).idxOf 1
  rw [hv]
  change _ = (word σ).length - (letterMap (π 0) (π 0)).val
  rw [letterMap_self]
  simp only [word,List.length_ofFn,Fin.rev]
  have := (π 0).isLt
  omega

theorem paired_distribution (n : ℕ) :
    distribution n (fun w => (anchoredTwo w, entry w 0)) =
    distribution n (fun w => ((rightStats w).1,(rightStats w).2.1)) := by
  obtain _|_|n := n
  · apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π; have eq : π = Equiv.refl _ := Subsingleton.elim _ _
    subst π; decide
  · apply distribution_congr_equiv _ _ _ (Equiv.refl _)
    intro π; have eq : π = Equiv.refl _ := by
      ext i
      change (π i).val=i.val
      have := i.isLt; have := (π i).isLt; omega
    subst π; decide
  · apply distribution_congr_equiv _ _ _ (anchorEquiv _)
    intro π
    apply Prod.ext
    · change anchoredTwo _ = anchoredOne (invKreweras (simionSchmidt _))
      rw [anchor_gap]
      symm
      apply anchoredOne_transform
      · simpa only [StandardWord,word,List.length_ofFn] using word_perm _
      · simp only [word,List.length_ofFn]; omega
    · exact first_value_transport π

end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487
/-- Take a positive anchor count k; it uniquely specifies the second letter
on the left and the position of 2 on the right, after the first is fixed. -/
theorem positive_left_iff {n k a : ℕ} (π : Equiv.Perm (Fin (n+2))) (hk : 0<k) :
    anchoredTwo (word π)=k ∧ entry (word π) 0=a ↔
    a<n+2-k ∧ k≤n+2 ∧ entry (word π) 0=a ∧ entry (word π) 1=n+2-k := by
  rw [anchoredTwo_eval]
  have ha : entry (word π) 0=(π 0).val+1 := entry_word π 0
  have hb : entry (word π) 1=(π 1).val+1 := by simpa using entry_word π 1
  have h0 := (π 0).isLt
  have h1 := (π 1).isLt
  split_ifs <;> omega

theorem positive_right_iff {n k a : ℕ} (π : Equiv.Perm (Fin (n+2))) (hk : 0<k) :
    ((word π).idxOf 1 - (word π).idxOf 2 - 1 = k ∧ n+2-(word π).idxOf 1=a) ↔
    a<n+2-k ∧ 0<a ∧ (word π).idxOf 1=n+2-a ∧ (word π).idxOf 2=n+2-k-a-1 := by
  have h1 := idxOf_word π (0 : Fin (n+2))
  have h2 := idxOf_word π (1 : Fin (n+2))
  simp only [Fin.val_zero,Fin.val_one] at h1 h2
  change (word π).idxOf 1 = (π.symm 0).val at h1
  change (word π).idxOf 2 = (π.symm 1).val at h2
  rw [h1,h2]
  have b1 := (π.symm 0).isLt
  have b2 := (π.symm 1).isLt
  omega
end Vincular
end

section
/-! Reversible contraction of marked successions for FindStat's MO 290487.
The public permutation-word statement is due to SantaDemolisher. -/
namespace Vincular.Runs
open OMA.S_mo_290487

/-- The two specified values are consecutive in the word in the indicated order. -/
def succession (x : ℕ) (w : Word) := ∃ l r : Word, w=l++x::(x+1)::r

def eraseNext (x : ℕ) (w : Word) : Word := w.filter (fun y => decide (y≠x+1))
def grow (x y : ℕ) : Word := if y=x then [x,x+1] else [y]
def insertNext (x : ℕ) (w : Word) : Word := w.flatMap (grow x)

/-- Marks are listed from largest to smallest.  Expansion in reverse order
extends consecutive marked edges into a single increasing interval. -/
def contract : List ℕ → Word → Word
  | [], w => w
  | x::es,w => contract es (eraseNext x w)
def expand : List ℕ → Word → Word
  | [], w => w
  | x::es,w => insertNext x (expand es w)

theorem insert_eq {x : ℕ} {w : Word} (h : x∉w) : insertNext x w=w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    change grow x a ++ insertNext x l = _
    simp [grow,Ne.symm h.1,ih h.2]

theorem erase_eq {x : ℕ} {w : Word} (h : x+1∉w) : eraseNext x w=w := by
  apply List.filter_eq_self.mpr
  intro a ha
  simp only [decide_eq_true_eq]
  exact fun e => h (e ▸ ha)

theorem erase_insert {x : ℕ} {w : Word} (h : x+1∉w) : eraseNext x (insertNext x w)=w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at h
    change eraseNext x (grow x a ++ insertNext x l) = _
    unfold eraseNext at ih ⊢
    rw [List.filter_append,ih h.2]
    by_cases eq : a=x <;> simp [grow,eq,Ne.symm h.1]

theorem insert_erase {x : ℕ} {w : Word} (hn : w.Nodup) (he : succession x w) :
    insertNext x (eraseNext x w)=w := by
  obtain ⟨l,r,rfl⟩ := he
  obtain ⟨_,ht,dis⟩ := List.nodup_append.mp hn
  have xr : x∉r := fun h => (List.nodup_cons.mp ht).1 (by simp [h])
  have nr : x+1∉r := (List.nodup_cons.mp (List.nodup_cons.mp ht).2).1
  have xl : x∉l := fun h => dis x h x (by simp) rfl
  have nl : x+1∉l := fun h => dis _ h _ (by simp) rfl
  have cut : eraseNext x (l++x::(x+1)::r)=l++x::r := by
    unfold eraseNext
    rw [List.filter_append]
    rw [show List.filter _ l=l from erase_eq nl]
    simp only [List.filter_cons]
    rw [show List.filter _ r=r from erase_eq nr]
    simp
  rw [cut]
  unfold insertNext
  simp [List.flatMap_append,List.flatMap_cons,grow,show l.flatMap (grow x)=l from insert_eq xl,
    show r.flatMap (grow x)=r from insert_eq xr]

theorem erase_preserves {d x : ℕ} {w : Word} (h : d<x) (hd : succession d w) :
    succession d (eraseNext x w) := by
  obtain ⟨l,r,rfl⟩ := hd
  refine ⟨eraseNext x l,eraseNext x r,?_⟩
  simp only [eraseNext,List.filter_append,List.filter_cons]
  simp [show d≠x+1 by omega,show d≠x by omega]

theorem insert_preserves {d x : ℕ} {w : Word} (h : d<x) (hd : succession d w) :
    succession d (insertNext x w) := by
  obtain ⟨l,r,rfl⟩ := hd
  by_cases eq : d+1=x
  · refine ⟨insertNext x l,(x+1)::insertNext x r,?_⟩
    simp [insertNext,List.flatMap_append,grow,eq,show d≠x by omega]
  · refine ⟨insertNext x l,insertNext x r,?_⟩
    simp [insertNext,List.flatMap_append,grow,eq,show d≠x by omega]

theorem insert_creates {x : ℕ} {w : Word} (h : x∈w) : succession x (insertNext x w) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨insertNext x l,insertNext x r,by simp [insertNext,List.flatMap_append,grow]⟩

theorem erase_mem {x y : ℕ} {w : Word} : y∈eraseNext x w ↔ y∈w ∧ y≠x+1 := by
  simp [eraseNext]

theorem erase_valid {E : List ℕ} {u : Word} {x : ℕ}
    (desc : (x::E).Pairwise (·>·)) (hu : ∀ e∈x::E, succession e u) :
    ∀ e∈E, succession e (eraseNext x u) := by
  intro e he
  exact erase_preserves ((List.pairwise_cons.mp desc).1 e he) (hu e (by simp [he]))

/-- Partial progress on fixed marks is an honest equivalence of whole permutation
fibers: every order of the surviving heads has a unique valid expansion. -/
def markedEquiv (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) :
    {w : Word // w.Perm u ∧ ∀ e∈E, succession e w} ≃ {v : Word // v.Perm (contract E u)} := by
  induction E generalizing u with
  | nil =>
    exact { toFun := fun w => ⟨w.val,w.property.1⟩
            invFun := fun v => ⟨v.val,v.property,by simp⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
  | cons x es ih =>
    have ux : succession x u := hu x (by simp)
    have xm : x∈u := by obtain ⟨l,r,rfl⟩ := ux; simp
    have hx := (List.pairwise_cons.mp desc).1
    let A := eraseNext x u
    let recEquiv := ih A (List.pairwise_cons.mp desc).2 (hn.filter _) (erase_valid desc hu)
    let peel : {w : Word // w.Perm u ∧ ∀ e∈x::es, succession e w} ≃
        {v : Word // v.Perm A ∧ ∀ e∈es, succession e v} := {
      toFun := fun w => ⟨eraseNext x w.val,(w.property.1.filter _),erase_valid desc w.property.2⟩
      invFun := fun v => ⟨insertNext x v.val,by
        have perm := List.Perm.flatMap_right (grow x) v.property.1
        change (insertNext x v.val).Perm (insertNext x (eraseNext x u)) at perm
        rwa [insert_erase hn ux] at perm,by
        intro e he
        rcases List.mem_cons.mp he with rfl|h
        · apply insert_creates
          exact v.property.1.mem_iff.mpr (erase_mem.mpr ⟨xm,by omega⟩)
        · exact insert_preserves (hx _ h) (v.property.2 _ h)⟩
      left_inv := fun w => Subtype.ext (insert_erase (w.property.1.nodup_iff.mpr hn) (w.property.2 _ (by simp)))
      right_inv := fun v => Subtype.ext (erase_insert (fun h => (erase_mem.mp (v.property.1.mem_iff.mp h)).2 rfl)) }
    exact peel.trans recEquiv

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem markedEquiv_apply (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) (w) :
    (markedEquiv E u desc hn hu w).val = contract E w.val := by
  induction E generalizing u with
  | nil => rfl
  | cons x es ih => apply ih

theorem markedEquiv_symm (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) (v) :
    ((markedEquiv E u desc hn hu).symm v).val = expand E v.val := by
  induction E generalizing u with
  | nil => rfl
  | cons x es ih =>
    change insertNext x _ = insertNext x _
    congr 1
    apply ih

theorem contract_mem {E : List ℕ} {w : Word} {a : ℕ} :
    a∈contract E w ↔ a∈w ∧ ∀ e∈E, a≠e+1 := by
  induction E generalizing w with
  | nil => simp [contract]
  | cons e es ih => simp [contract,ih,erase_mem,and_assoc]

theorem erase_size {x : ℕ} {w : Word} (hn : w.Nodup) (hx : x+1∈w) :
    (eraseNext x w).length=w.length-1 := by
  have h : eraseNext x w = w.erase (x+1) := by
    rw [hn.erase_eq_filter]; apply List.filter_congr
    intro y hy; by_cases eq : y=x+1 <;> simp [eq]
  simp [h,hx]

theorem contract_size {E : List ℕ} {w : Word} (desc : E.Pairwise (·>·)) (hn : w.Nodup)
    (hu : ∀ e∈E, succession e w) :
    (contract E w).length=w.length-E.length := by
  induction E generalizing w with
  | nil => simp [contract]
  | cons x es ih =>
    have xm : x+1∈w := by obtain ⟨l,r,rfl⟩ := hu x (by simp); simp
    rw [contract,ih (w:=eraseNext x w) (List.pairwise_cons.mp desc).2 (hn.filter _) (erase_valid desc hu),erase_size hn xm]
    simp; omega

theorem insert_below (x t : ℕ) (w : Word) :
    below t (insertNext x w)=below t w := by
  induction w generalizing t with
  | nil => rfl
  | cons a l ih =>
    change below t (grow x a ++ insertNext x l) = _
    by_cases eq : a=x
    · subst a
      simp [grow,below,ih]
    · simp [grow,eq,below,ih]

theorem expand_below (E : List ℕ) (t : ℕ) (w : Word) : below t (expand E w) = below t w := by
  induction E with
  | nil => rfl
  | cons x es ih => rw [expand,insert_below,ih]

theorem marked_below (E : List ℕ) (u : Word) (desc : E.Pairwise (·>·)) (hn : u.Nodup)
    (hu : ∀ e∈E, succession e u) (w) (t : ℕ) :
    below t (markedEquiv E u desc hn hu w).val = below t w.val := by
  let f := markedEquiv E u desc hn hu
  have inv := markedEquiv_symm E u desc hn hu (f w)
  change (f.symm (f w)).val = _ at inv
  rw [f.symm_apply_apply] at inv
  exact (expand_below E t _).symm.trans (congrArg (below t) inv.symm)

def edgeVal (N : ℕ) : Fin N ↪ ℕ := ⟨fun i => i.val+1,by intro i j hij; apply Fin.ext; simpa using hij⟩
def edges {N : ℕ} (E : Finset (Fin N)) := (E.map (edgeVal N)).sort (·≥·)
def alphabet (N : ℕ) := List.range' 1 (N+1)
theorem edges_desc {N : ℕ} (E : Finset (Fin N)) : (edges E).Pairwise (·>·) :=
  (E.map (edgeVal N)).sortedGT_sort.pairwise
theorem edges_size {N : ℕ} (E : Finset (Fin N)) : (edges E).length=E.card := by simp [edges]
theorem mem_edges {N : ℕ} {E : Finset (Fin N)} {x : ℕ} : x∈edges E ↔ ∃ i∈E, x=i.val+1 := by
  simp [edges,edgeVal,eq_comm]; rfl

theorem alphabet_marks {N : ℕ} (E : Finset (Fin N)) : ∀ x∈edges E, succession x (alphabet N) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_edges.mp hx
  refine ⟨List.range' 1 i.val,List.range' (i.val+3) (N-1-i.val),?_⟩
  have split := List.range'_append (s:=1) (step:=1) (m:=i.val) (n:=N+1-i.val)
  have h : N+1-i.val=(N-1-i.val)+1+1 := by have := i.isLt; omega
  rw [h,List.range'_succ,List.range'_succ] at split
  simpa [alphabet,show i.val+(N-1-i.val+1+1)=N+1 by have := i.isLt; omega,Nat.add_comm 1 i.val] using split.symm

/-- Contract any choice of marked edges in the catalogue's alphabet 1,...,N+1. -/
def canonicalEquiv {N : ℕ} (E : Finset (Fin N)) :=
  markedEquiv (edges E) (alphabet N) (edges_desc E) (List.nodup_range' 1) (alphabet_marks E)

theorem canonical_size {N : ℕ} (E : Finset (Fin N)) :
    (contract (edges E) (alphabet N)).length=N+1-E.card := by
  rw [contract_size (w:=alphabet N) (edges_desc E) (List.nodup_range' 1) (alphabet_marks E),edges_size]
  simp [alphabet]

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem succession_iff_index {x : ℕ} {w : Word} :
    succession x w ↔ ∃ j, j+1<w.length ∧ entry w j=x ∧ entry w (j+1)=x+1 := by
  constructor
  · rintro ⟨l,r,rfl⟩
    refine ⟨l.length,by simp,?_,?_⟩ <;> simp [entry]
  · rintro ⟨j,hj,eq,eq'⟩
    have hi : j<w.length := by omega
    rw [get_entry hi] at eq
    rw [get_entry hj] at eq'
    have cut := List.take_append_drop j w
    rw [List.drop_eq_getElem_cons hi,List.drop_eq_getElem_cons hj,eq,eq'] at cut
    exact ⟨w.take j,w.drop (j+2),cut.symm⟩

noncomputable def successEdges (N : ℕ) (w : Word) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun e => succession (e.val+1) w)

theorem mem_successEdges {N : ℕ} {w : Word} {e : Fin N} :
    e∈successEdges N w ↔ succession (e.val+1) w := by classical simp [successEdges]

theorem marks_subset {N : ℕ} {w : Word} {E : Finset (Fin N)} :
    E ⊆ successEdges N w ↔ ∀ x∈edges E, succession x w := by
  constructor
  · intro h x hx
    obtain ⟨i,hi,rfl⟩ := mem_edges.mp hx
    exact mem_successEdges.mp (h hi)
  · intro h i hi
    exact mem_successEdges.mpr (h _ (mem_edges.mpr ⟨i,hi,rfl⟩))

/-- This is the success count in the third coordinate of the public left statistic. -/
theorem successEdges_card {N : ℕ} {w : Word} (hw : StandardWord w) (len : w.length=N+1) :
    (successEdges N w).card = ((positions w).filter fun i => i+1<w.length &&
      entry w (i+1) == entry w i+1).length := by
  classical
  let indices := (positions w).filter fun i => i+1<w.length && entry w (i+1) == entry w i+1
  have hn : indices.Nodup := List.nodup_range.filter _
  change (successEdges N w).card=indices.length
  rw [←List.toFinset_card_of_nodup hn]
  have spec (j : ℕ) : j∈indices.toFinset ↔ j+1<w.length ∧ entry w (j+1)=entry w j+1 := by
    simp [indices,positions]; omega
  apply Finset.card_bij (fun e _ => w.idxOf (e.val+1))
  · intro e he
    obtain ⟨j,hle,eq,eq'⟩ := succession_iff_index.mp (mem_successEdges.mp he)
    have hpos := idx_entry (std_nodup hw) (i:=j) (by omega)
    rw [eq] at hpos
    rw [hpos]; exact (spec j).mpr ⟨hle,by omega⟩
  · intro e he f hf eq
    have a : e.val+1∈w := (std_mem hw _).mpr ⟨by omega,by have := e.isLt; omega⟩
    have b : f.val+1∈w := (std_mem hw _).mpr ⟨by omega,by have := f.isLt; omega⟩
    have h := (entry_idx a).symm.trans ((congrArg (entry w) eq).trans (entry_idx b))
    apply Fin.ext; omega
  · intro j hj
    obtain ⟨hle,eq⟩ := (spec j).mp hj
    have val := (std_mem hw _).mp (get_entry (show j<w.length by omega) ▸ List.getElem_mem (l:=w) (n:=j) (by omega))
    have next := (std_mem hw _).mp (get_entry hle ▸ List.getElem_mem (l:=w) hle)
    let e : Fin N := ⟨entry w j-1,by omega⟩
    have ev : e.val+1=entry w j := by dsimp [e]; omega
    refine ⟨e,mem_successEdges.mpr (succession_iff_index.mpr ⟨j,hle,ev.symm,by omega⟩),?_⟩
    rw [ev,idx_entry (std_nodup hw) (i:=j) (by omega)]

theorem erase_filter_comm (x : ℕ) (p : ℕ→Bool) (w : Word) :
    (eraseNext x w).filter p = eraseNext x (w.filter p) := by
  simp only [eraseNext,List.filter_filter]
  congr 1
  funext; exact Bool.and_comm ..

/-- Contracting deletes exactly those marked targets lying below the threshold. -/
theorem contract_rank {E : List ℕ} {w : Word} (desc : E.Pairwise (·>·)) (hn : w.Nodup)
    (hu : ∀ e∈E, succession e w) (a : ℕ) :
    ((contract E w).filter (· < a)).length =
    (w.filter (· < a)).length - E.countP (fun e => decide (e+1<a)) := by
  induction E generalizing w with
  | nil => simp [contract]
  | cons x es ih =>
    have xm : x+1∈w := by obtain ⟨l,r,rfl⟩ := hu x (by simp); simp
    rw [contract,ih (w:=eraseNext x w) (List.pairwise_cons.mp desc).2 (hn.filter _) (erase_valid desc hu),
      erase_filter_comm,List.countP_cons]
    by_cases h : x+1<a
    · rw [erase_size (hn.filter _) (List.mem_filter.mpr ⟨xm,by simpa using h⟩)]
      simp [h]
      omega
    · rw [erase_eq (x:=x) (w:=w.filter (· < a)) (by simp [h])]
      simp [h]

end Vincular.Runs
end

section
namespace Vincular
open OMA.S_mo_290487

/-- Keep the first value and record count, and optionally fix the anchor count. -/
def slice {α : Type} [Fintype α] (f : α → Stats) (k : Option ℕ) (a r : ℕ) : Finset α :=
  Finset.univ.filter fun i => (k = none ∨ k = some (f i).1) ∧ (f i).2.1 = a ∧ (f i).2.2.2 = r

def observations {α : Type} [Fintype α] (f : α → Stats) : Multiset Stats :=
  Finset.univ.val.map f

theorem total_coeff {α : Type} [Fintype α] (f : α → Stats) (a r t : ℕ) :
    ((observations f).map omitAnchor).count (t,a,r) =
      ((slice f none a r).filter fun i => (f i).2.2.1=t).card := by
  classical
  rw [observations,Multiset.map_map,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter _).card = _
  congr 1
  ext x
  simp [slice,omitAnchor,Function.comp_def,Prod.mk.injEq,eq_comm,and_comm,and_assoc,and_left_comm]

theorem anchor_coeff {α : Type} [Fintype α] (f : α → Stats) (k a r t : ℕ) :
    (observations f).count (k,a,t,r) =
      ((slice f (some k) a r).filter fun i => (f i).2.2.1=t).card := by
  classical
  rw [observations,Multiset.count_map,← Finset.filter_val]
  change (Finset.univ.filter _).card = _
  congr 1
  ext x
  rcases h : f x with ⟨k',a',t',r'⟩
  simp [slice,h,Prod.mk.injEq,eq_comm,and_assoc,and_comm,and_left_comm]

theorem observations_of_slices {α β M : Type} [Fintype α] [Fintype β]
    [DecidableEq M] [Fintype M] (f : α → Stats) (g : β → Stats)
    (L : α → Finset M) (R : β → Finset M)
    (hL : ∀ i, (L i).card=(f i).2.2.1) (hR : ∀ i, (R i).card=(g i).2.2.1)
    (e : ℕ → Equiv.Perm M)
    (counts : ∀ k : Option ℕ, k ≠ some 0 → ∀ a r (E : Finset M),
      ((slice f k a r).filter fun x => E ⊆ L x).card =
      ((slice g k a r).filter fun y => E.map (e a).toEmbedding ⊆ R y).card) :
    observations f = observations g := by
  classical
  let n := Fintype.card M
  have bd {T : Type} (m : T → Finset M) (F : T → Stats) (hF : ∀ i, (m i).card=(F i).2.2.1) (x : T) :
      (F x).2.2.1 ≤ n := by rw [← hF]; exact Finset.card_le_univ _
  have bound {T : Type} [Fintype T] (m : T → Finset M) (F : T → Stats) (hF : ∀ i, (m i).card=(F i).2.2.1) :
      ∀ z∈observations F, z.2.2.1 ≤ n := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hz
    exact bd m F hF x
  have pair (k : Option ℕ) (hk : k≠some 0) (a r j : ℕ) :
      (∑ t ∈ Finset.range (n+1),
        ((slice f k a r).filter fun x => (f x).2.2.1=t).card*t.choose j) =
      ∑ t ∈ Finset.range (n+1),
        ((slice g k a r).filter fun y => (g y).2.2.1=t).card*t.choose j := by
    rw [regroup_by_card (slice f k a r) (fun x => (f x).2.2.1) n j (fun x _ => bd L f hL x),
        regroup_by_card (slice g k a r) (fun y => (g y).2.2.1) n j (fun y _ => bd R g hR y)]
    simpa only [hL,hR] using compare_marked (slice f k a r) (slice g k a r) L R (e a) j
      (fun E _ => counts k hk a r E)
  apply exact_marked_fibers _ _ n (bound L f hL) (bound R g hR)
  · intro a r j hj
    simp only [total_coeff]
    exact pair none (by simp) a r j
  · intro k a r j hk hj
    simp only [anchor_coeff]
    exact pair (some k) (by simpa using hk.ne') a r j

end Vincular
end

section
/-! Deletion of arbitrary prescribed entries of a permutation. The prescribed
entries form a partial bijection, so the remaining entries are an unrestricted
bijection from the unoccupied positions to the unused values. -/
namespace Vincular.Pins

variable {α : Type*} [DecidableEq α]

abbrev Graph (α : Type*) := Finset (α × α)
def slots (G : Graph α) := G.image Prod.fst
def letters (G : Graph α) := G.image Prod.snd

def Compatible (G : Graph α) : Prop :=
  (∀ i x y, (i,x)∈G → (i,y)∈G → x=y) ∧ (∀ i j x, (i,x)∈G → (j,x)∈G → i=j)

def Matches (G : Graph α) (π : Equiv.Perm α) := ∀ i x, (i,x)∈G → π i=x

private theorem Pins_has_letter (G : Graph α) (i : slots G) : ∃ x, (i.val,x)∈G := by
  obtain ⟨⟨j,x⟩,h,e⟩ := Finset.mem_image.mp i.property
  exact ⟨x,by simpa only [←e] using h⟩
private theorem Pins_has_slot (G : Graph α) (x : letters G) : ∃ i, (i,x.val)∈G := by
  obtain ⟨⟨i,y⟩,h,e⟩ := Finset.mem_image.mp x.property
  exact ⟨i,by simpa only [←e] using h⟩

noncomputable def prescribed (G : Graph α) (h : Compatible G) : slots G ≃ letters G where
  toFun i := ⟨(Pins_has_letter G i).choose,Finset.mem_image.mpr ⟨_,(Pins_has_letter G i).choose_spec,rfl⟩⟩
  invFun v := ⟨(Pins_has_slot G v).choose,Finset.mem_image.mpr ⟨_,(Pins_has_slot G v).choose_spec,rfl⟩⟩
  left_inv i := Subtype.ext (h.2 _ _ _ (Pins_has_slot G _).choose_spec (Pins_has_letter G i).choose_spec)
  right_inv v := Subtype.ext (h.1 _ _ _ (Pins_has_letter G _).choose_spec (Pins_has_slot G v).choose_spec)

theorem prescribed_eq {G : Graph α} (h : Compatible G) (i : slots G) {x : α} (hx : (i.val,x)∈G) :
    (prescribed G h i).val = x := h.1 _ _ _ (Pins_has_letter G i).choose_spec hx

abbrev OpenSlots (G : Graph α) := ↥((↑(slots G) : Set α)ᶜ)
abbrev OpenLetters (G : Graph α) := ↥((↑(letters G) : Set α)ᶜ)

noncomputable def deletePins (G : Graph α) (h : Compatible G) :
    {π : Equiv.Perm α // Matches G π} ≃ (OpenSlots G ≃ OpenLetters G) := by
  classical
  apply Equiv.trans _ (Equiv.Set.compl (prescribed G h))
  apply Equiv.subtypeEquivRight
  intro π
  constructor
  · intro m i
    exact m _ _ (Pins_has_letter G i).choose_spec
  · intro m i x hx
    let u : slots G := ⟨i,Finset.mem_image.mpr ⟨_,hx,rfl⟩⟩
    exact (m u).trans (prescribed_eq h u hx)

@[simp] theorem deletePins_apply {G : Graph α} (h : Compatible G) (π : {π : Equiv.Perm α // Matches G π})
    (i : OpenSlots G) : (deletePins G h π i).val = π.val i := by rfl

theorem count [Fintype α] (G : Graph α) (h : Compatible G) :
    Nat.card {π : Equiv.Perm α // Matches G π} = (Fintype.card α - (slots G).card).factorial := by
  classical
  have c : Fintype.card (OpenSlots G) = Fintype.card (OpenLetters G) := by
    rw [Fintype.card_compl_set,Fintype.card_compl_set]
    congr 1
    exact Fintype.card_congr (prescribed G h)
  rw [Nat.card_congr (deletePins G h),Nat.card_eq_fintype_card,
    Fintype.card_equiv (Fintype.equivOfCardEq c),Fintype.card_compl_set]
  simp

def marks {N : ℕ} (J : Finset (Fin N)) : Graph (Fin (N+1)) :=
  J.image fun j => (j.castSucc,j.succ)

theorem marks_mem {N : ℕ} {J : Finset (Fin N)} {i x : Fin (N+1)} :
    (i,x)∈ marks J ↔ ∃ j∈J, j.castSucc=i ∧ j.succ=x := by
  simp [marks]

theorem marks_compatible {N : ℕ} (J : Finset (Fin N)) : Compatible (marks J) := by
  constructor
  · intro i x y hx hy
    obtain ⟨j,_,rfl,rfl⟩ := marks_mem.mp hx
    obtain ⟨k,_,eq,rfl⟩ := marks_mem.mp hy
    simpa using congrArg Fin.succ (Fin.castSucc_injective _ eq.symm)
  · intro i j x hi hj
    obtain ⟨a,_,rfl,rfl⟩ := marks_mem.mp hi
    obtain ⟨b,_,rfl,eq⟩ := marks_mem.mp hj
    simpa using congrArg Fin.castSucc (Fin.succ_injective _ eq.symm)

theorem insert_compatible {G : Graph α} (h : Compatible G) (i x : α)
    (hslot : ∀ y, (i,y)∈G → y=x) (hval : ∀ j, (j,x)∈G → j=i) : Compatible (insert (i,x) G) := by
  constructor
  · intro j a b ha hb
    rcases Finset.mem_insert.mp ha with eq|ha <;> rcases Finset.mem_insert.mp hb with eq'|hb
    · simp_all
    · cases eq; exact (hslot _ hb).symm
    · cases eq'; exact hslot _ ha
    · exact h.1 _ _ _ ha hb
  · intro a b j ha hb
    rcases Finset.mem_insert.mp ha with eq|ha <;> rcases Finset.mem_insert.mp hb with eq'|hb
    · simp_all
    · cases eq; exact (hval _ hb).symm
    · cases eq'; exact hval _ ha
    · exact h.2 _ _ _ ha hb

theorem matches_insert {G : Graph α} {i x : α} {π : Equiv.Perm α} :
    Matches (insert (i,x) G) π ↔ π i=x ∧ Matches G π := by
  constructor
  · intro m; exact ⟨m _ _ (by simp), fun j y hy => m _ _ (Finset.mem_insert_of_mem hy)⟩
  · rintro ⟨atPin,rest⟩ j y hy
    rcases Finset.mem_insert.mp hy with eq|old
    · cases eq; exact atPin
    · exact rest _ _ old

theorem matches_marks {N : ℕ} {J : Finset (Fin N)} {π : Equiv.Perm (Fin (N+1))} :
    Matches (marks J) π ↔ ∀ j∈J, π j.castSucc = j.succ := by
  constructor
  · intro m j hj;exact m _ _ (marks_mem.mpr ⟨j,hj,rfl,rfl⟩)
  · intro m i x hx
    rcases marks_mem.mp hx with ⟨j,h,rfl,rfl⟩
    exact m j h

def onePins {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) := insert (p,0) (marks J)

def twoPins {N : ℕ} (J : Finset (Fin (N+1))) (p q : Fin (N+2)) := insert (q,1) (onePins J p)

theorem one_compatible {N : ℕ} {J : Finset (Fin N)} {p : Fin (N+1)}
    (free : ∀ j∈J, j.castSucc≠p) : Compatible (onePins J p) := by
  apply insert_compatible (marks_compatible J)
  · intro y h
    rcases marks_mem.mp h with ⟨j,hj,e,_⟩
    exact False.elim (free _ hj e)
  · intro i h
    rcases marks_mem.mp h with ⟨j,_,_,e⟩
    exact False.elim (Fin.succ_ne_zero _ e)

/-- The pin for 2 may already be present as the superdiagonal mark in the
first position. The biconditional includes this overlap without double counting. -/
theorem two_compatible {N : ℕ} {J : Finset (Fin (N+1))} {p q : Fin (N+2)}
    (ne : q≠p) (free : ∀ j∈J, j.castSucc≠p)
    (overlap : ∀ j∈J, j.castSucc=q ↔ j=0) : Compatible (twoPins J p q) := by
  apply insert_compatible (one_compatible free)
  · intro y h
    rcases Finset.mem_insert.mp h with pair|old
    · exact False.elim (ne (congrArg Prod.fst pair))
    · rcases marks_mem.mp old with ⟨j,hj,e,rfl⟩
      have z := (overlap j hj).mp e
      subst j; rfl
  · intro i h
    rcases Finset.mem_insert.mp h with pair|old
    · have eq : (1 : Fin (N+2)) = 0 := congrArg Prod.snd pair
      simp at eq
    · rcases marks_mem.mp old with ⟨j,hj,rfl,e⟩
      apply (overlap j hj).mpr
      exact Fin.succ_injective _ (show j.succ = (0 : Fin (N+1)).succ from e)

@[simp] theorem slots_insert (G : Graph α) (i x : α) : slots (insert (i,x) G) = insert i (slots G) := by
  simp [slots]

@[simp] theorem slots_marks {N : ℕ} (J : Finset (Fin N)) : slots (marks J) = J.map Fin.castSuccEmb := by
  ext i
  simp [slots, marks, Finset.mem_map, Finset.mem_image]

theorem one_slots {N : ℕ} {J : Finset (Fin N)} {p : Fin (N+1)}
    (free : ∀ j∈J, j.castSucc≠p) : (slots (onePins J p)).card = J.card + 1 := by
  have notMem : p ∉ J.map Fin.castSuccEmb := by
    intro hm
    obtain ⟨j,hj,e⟩ := Finset.mem_map.mp hm
    exact free _ hj e
  simp [onePins, notMem]

theorem two_slots {N : ℕ} {J : Finset (Fin (N+1))} {p q : Fin (N+2)}
    (ne : q≠p) (free : ∀ j∈J, j.castSucc≠p) (overlap : ∀ j∈J, j.castSucc=q ↔ j=0) :
    (slots (twoPins J p q)).card = J.card + 1 + (if (0:Fin (N+1))∈J then 0 else 1) := by
  have hm : q∈slots (onePins J p) ↔ (0:Fin (N+1))∈J := by
    simp only [onePins,slots_insert,slots_marks,Finset.mem_insert,ne,false_or,Finset.mem_map]
    constructor
    · rintro ⟨j,hj,e⟩; have eq := (overlap j hj).mp e;simpa [eq] using hj
    · intro h;exact ⟨0,h,(overlap 0 h).mpr rfl⟩
  by_cases zero : (0:Fin (N+1))∈J
  · simp [twoPins,hm.mpr zero,one_slots free,zero]
  · have hq : q ∉ slots (onePins J p) := fun mem => zero (hm.mp mem)
    simp [twoPins,hq,one_slots free,zero]

/-- Increasing enumeration of unoccupied positions. -/
noncomputable def slotOrder {n : ℕ} (G : Graph (Fin n)) : Fin (n-(slots G).card) ≃o OpenSlots G := by
  classical
  apply monoEquivOfFin
  rw [Fintype.card_compl_set]
  simp

/-- Increasing enumeration of unused letters. -/
noncomputable def letterOrder {n : ℕ} (G : Graph (Fin n)) (h : Compatible G) :
    Fin (n-(slots G).card) ≃o OpenLetters G := by
  classical
  have eq : (slots G).card = (letters G).card := by simpa using Fintype.card_congr (prescribed G h)
  apply monoEquivOfFin
  rw [Fintype.card_compl_set]
  simp [eq]

/-- Renumber both ordered complements consecutively after deleting prescribed entries. -/
noncomputable def compress {n : ℕ} (G : Graph (Fin n)) (h : Compatible G) :
    {π : Equiv.Perm (Fin n) // Matches G π} ≃ Equiv.Perm (Fin (n-(slots G).card)) :=
  (deletePins G h).trans (Equiv.equivCongr (slotOrder G).toEquiv.symm (letterOrder G h).toEquiv.symm)

theorem compress_at {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (π : {π : Equiv.Perm (Fin n) // Matches G π}) (i : Fin (n-(slots G).card)) :
    (letterOrder G h (compress G h π i)).val = π.val (slotOrder G i).val := by
  change (letterOrder G h ((letterOrder G h).symm (deletePins G h π (slotOrder G i)))).val = _
  rw [OrderIso.apply_symm_apply,deletePins_apply]

open OMA.S_mo_290487

theorem prescribed_location {n : ℕ} (π : Equiv.Perm (Fin n)) (p x : Fin n) :
    π p = x ↔ (word π).idxOf (x.val+1) = p.val := by
  rw [idxOf_word]
  constructor
  · rintro rfl;simp
  · intro eq
    have E : π.symm x=p := Fin.ext eq
    rw [← E,π.apply_symm_apply]

theorem marked_entry {N : ℕ} (π : Equiv.Perm (Fin (N+1))) (j : Fin N) :
    π j.castSucc = j.succ ↔ entry (word π) j.val = j.val+2 := by
  have e := entry_word π j.castSucc
  change entry (word π) j.val = (π j.castSucc).val + 1 at e
  rw [e]
  constructor
  · rintro h;simp [h]
  · intro h;apply Fin.ext;change (π j.castSucc).val = j.val+1;omega

theorem one_matches_iff {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) (π : Equiv.Perm (Fin (N+1))) :
    Matches (onePins J p) π ↔ (word π).idxOf 1 = p.val ∧ ∀ j∈J, entry (word π) j.val = j.val+2 := by
  rw [onePins,matches_insert,matches_marks,prescribed_location]
  simp [marked_entry]

theorem two_matches_iff {N : ℕ} (J : Finset (Fin (N+1))) (p q : Fin (N+2)) (π : Equiv.Perm (Fin (N+2))) :
    Matches (twoPins J p q) π ↔ (word π).idxOf 2 = q.val ∧ (word π).idxOf 1 = p.val ∧
      ∀ j∈J, entry (word π) j.val = j.val+2 := by
  simp [twoPins,matches_insert,one_matches_iff,prescribed_location]

theorem one_possible {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    (∃ π, Matches (onePins J p) π) ↔ ∀ j∈J, j.castSucc≠p := by
  constructor
  · rintro ⟨π,m⟩ j hj hit
    obtain ⟨v,rest⟩ := matches_insert.mp m
    have succ := matches_marks.mp rest j hj
    rw [hit,v] at succ
    exact Fin.succ_ne_zero _ succ.symm
  · intro free
    let e := (compress _ (one_compatible free)).symm (Equiv.refl _)
    exact ⟨e.val,e.property⟩

theorem two_possible {N : ℕ} (J : Finset (Fin (N+1))) (p q : Fin (N+2)) :
    (∃ π, Matches (twoPins J p q) π) ↔ q≠p ∧ (∀ j∈J, j.castSucc≠p) ∧
      (∀ j∈J, j.castSucc=q ↔ j=0) := by
  constructor
  · rintro ⟨π,m⟩
    obtain ⟨two,one⟩ := matches_insert.mp m
    obtain ⟨v,rest⟩ := matches_insert.mp one
    refine ⟨?_,(one_possible J p).mp ⟨π,one⟩,?_⟩
    · intro eq
      have z : (0:Fin (N+2))=1 := v.symm.trans (eq ▸ two)
      simp at z
    · intro j hj
      have eq := matches_marks.mp rest j hj
      refine ⟨fun hit => Fin.succ_injective _ ?_, fun z => π.injective ?_⟩
      · change j.succ = (1 : Fin (N+2))
        rw [←eq,hit,two]
      · rw [eq,two,z];rfl
  · rintro ⟨ne,free,overlap⟩
    let e := (compress _ (two_compatible ne free overlap)).symm (Equiv.refl _)
    exact ⟨e.val,e.property⟩





end Vincular.Pins
end

section
namespace Vincular
open OMA.S_mo_290487

abbrev PermN (n : ℕ) := Equiv.Perm (Fin (n+2))
abbrev Lstat {n : ℕ} (π : PermN n) := leftStats (word π)
abbrev Rstat {n : ℕ} (π : PermN n) := plainRight (word π)
noncomputable def leftMarks {n : ℕ} (π : PermN n) := Runs.successEdges (n+1) (word π)
def rightMarks {n : ℕ} (π : PermN n) : Finset (Fin (n+1)) :=
  Finset.univ.filter fun i => entry (word π) i.val = i.val+2

theorem leftMarks_card {n : ℕ} (π : PermN n) : (leftMarks π).card=(Lstat π).2.2.1 :=
  Runs.successEdges_card (by simpa only [StandardWord,word,List.length_ofFn] using word_perm π)
    (by simp only [word,List.length_ofFn])

theorem rightMarks_card {n : ℕ} (π : PermN n) : (rightMarks π).card=(Rstat π).2.2.1 := by
  let w := word π
  let indices := (positions w).filter fun i => entry w i == i+2
  change _ = indices.length
  have hn : indices.Nodup := List.Nodup.filter _ (List.nodup_range)
  rw [← List.toFinset_card_of_nodup hn]
  have hw : StandardWord w := by simpa only [StandardWord,w,word,List.length_ofFn] using word_perm π
  have hlen : w.length = n+2 := List.length_ofFn
  have spec (i : ℕ) : i∈indices.toFinset ↔ i<w.length ∧ entry w i=i+2 := by
    simp [indices,positions,and_comm]
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact (spec _).mpr ⟨by have := i.isLt; omega,(Finset.mem_filter.mp hi).2⟩
  · intro _ _ _ _ hi
    exact Fin.ext hi
  · intro i hi
    obtain ⟨hle,he⟩ := (spec i).mp hi
    have hb := (std_mem hw (entry w i)).mp (by simpa [entry,hle] using (List.getElem_mem (l:=w) (n:=i) hle))
    exact ⟨⟨i,by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,rfl⟩

/-- The remaining statement only compares finite sets with a prescribed
first value, record count, marks, and optionally a positive anchor count. -/
def markFor (n a : ℕ) : Equiv.Perm (Fin (n+1)) :=
  markRelabel (n+1) (min (a-1) (n+1)) (min_le_right _ _)

theorem root_of_marked_counts
    (h : ∀ (n : ℕ) (k : Option ℕ), k ≠ some 0 → ∀ a r (E : Finset (Fin (n+1))),
      ((slice (@Lstat n) k a r).filter fun π => E ⊆ leftMarks π).card =
      ((slice (@Rstat n) k a r).filter fun σ => E.map (markFor n a).toEmbedding ⊆ rightMarks σ).card) :
    type_of% @OMA.S_mo_290487.main := by
  apply full_of_plain
  intro n
  exact observations_of_slices (@Lstat n) (@Rstat n) leftMarks rightMarks
    leftMarks_card rightMarks_card (markFor n) (h n)

end Vincular
end

section
namespace Vincular

/-- After fixed slots and values have been removed, transposing the diagram
of the free permutation and reversing its horizontal order matches the two
record statistics, simultaneously at every possible cutoff. -/
def reflectInverse {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans π.symm

def freeEquiv (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := reflectInverse
  invFun ρ := ρ.symm.trans Fin.revPerm
  left_inv π := by ext i; simp [reflectInverse]
  right_inv ρ := by ext i; simp [reflectInverse]

def leftRecSet {n} (π : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (π i).val < d ∧ ∀ j < i, π i < π j)

def rightRecSet {n} (ρ : Equiv.Perm (Fin n)) (d : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun k => k.rev.val < d ∧ ∀ l > k, ρ k < ρ l)

theorem transposed_records {n} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (leftRecSet π d).map (π.trans Fin.revPerm).toEmbedding =
      rightRecSet (reflectInverse π) d := by
  ext k
  let i := π.symm k.rev
  have hk : (π i).rev = k := by simp [i]
  have hrev (j : Fin n) : k < (π j).rev ↔ π j < π i := by
    conv_lhs => lhs; rw [← hk]
    simp
  have hne (j : Fin n) (h : j ≠ i) : π j ≠ π i := π.injective.ne h
  have he : (∀ j < i, π i<π j) ↔ (∀ l > k, i<π.symm l.rev) := by
    constructor
    · intro h l hl
      let j := π.symm l.rev
      have hj : π j < π i := (hrev j).mp (by simpa [j] using hl)
      by_contra! neg
      change j ≤ i at neg
      rcases neg.lt_or_eq with lt|eq
      · exact (not_lt_of_ge (h j lt).le) hj
      · exact (lt_irrefl _ (eq ▸ hj))
    · intro h j hj
      by_contra! neg
      rcases neg.lt_or_eq with lt|eq
      · have t := h (π j).rev ((hrev j).mpr lt)
        simp only [Fin.rev_rev, Equiv.symm_apply_apply] at t
        exact (not_lt_of_ge hj.le) t
      · exact hne j hj.ne eq
  simp only [leftRecSet, rightRecSet, Finset.mem_map, Finset.mem_filter,
    Finset.mem_univ, true_and, Equiv.coe_toEmbedding, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · rintro ⟨j,⟨hd,hr⟩,hj⟩
    have e : j=i := by apply π.injective; rw [← Fin.rev_inj, hj,hk]
    subst j
    exact ⟨by simpa [i] using hd, he.mp hr⟩
  · rintro ⟨hd,hr⟩
    exact ⟨i,⟨by simpa [i] using hd, he.mpr hr⟩,hk⟩

theorem record_fibers_match {n} (π : Equiv.Perm (Fin n)) (d : ℕ) :
    (leftRecSet π d).card = (rightRecSet (freeEquiv n π) d).card := by
  rw [← show reflectInverse π = freeEquiv n π from rfl, ← transposed_records]
  simp

end Vincular
end

section
namespace Vincular

def freeSize {N : ℕ} (n : ℕ) (E : Finset (Fin N)) (c : ℕ) := n+2-E.card-c
def cutoff {N : ℕ} (a : ℕ) (E : Finset (Fin N)) :=
  a-1-(E.filter fun i => i.val<a-1).card

noncomputable def leftCount (m d r : ℕ) := Fintype.card
  {π : Equiv.Perm (Fin m) // 1+(leftRecSet π d).card=r}
noncomputable def rightCount (m d r : ℕ) := Fintype.card
  {π : Equiv.Perm (Fin m) // 1+(rightRecSet π d).card=r}

theorem counts_equal (m d r : ℕ) : leftCount m d r = rightCount m d r := by
  apply Fintype.card_congr
  apply (freeEquiv m).subtypeEquiv
  intro π
  rw [record_fibers_match]

theorem markFor_eq {n a : ℕ} (ha : a ≤ n+2) :
    markFor n a = markRelabel (n+1) (a-1) (by omega) := by
  unfold markFor
  congr 1
  omega

theorem mapped_boundary {n a} (ha : a ≤ n+2) (E : Finset (Fin (n+1))) :
    (∀ j∈E.map (markFor n a).toEmbedding, j.val ≠ n+1-(a-1)) ↔
    (∀ i∈E, i.val+1 ≠ a-1) := by
  rw [markFor_eq ha]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, forall_exists_index, and_imp]
  constructor
  · intro h i hi hi'
    exact h _ i hi rfl ((mark_forbidden (by omega) i).mpr hi')
  · intro h _ i hi eq
    subst_vars
    exact fun hy => h i hi ((mark_forbidden (by omega) i).mp hy)

theorem mapped_cutoff {n a} (ha : 0<a) (hb : a ≤ n+2) (E : Finset (Fin (n+1)))
    (boundary : ∀ i∈E, i.val+1 ≠ a-1) :
    n+1-(n+2-a)-((E.map (markFor n a).toEmbedding).filter fun j => n+2-a<j.val).card = cutoff a E := by
  have h := marked_prefix (N:=n+1) (a:=a-1) (by omega) E
  rw [← markFor_eq hb] at h
  have b := (mapped_boundary hb E).mpr boundary
  have eq : n+1-(a-1)=n+2-a := by omega
  rw [eq] at h b
  have filtereq :
      ((E.map (markFor n a).toEmbedding).filter fun j => n+2-a<j.val) =
      ((E.map (markFor n a).toEmbedding).filter fun j => n+2-a≤j.val) := by
    apply Finset.filter_congr
    intro j hj
    have := b j hj
    omega
  rw [filtereq,h]
  unfold cutoff
  congr 1
  omega
end Vincular
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem expand_append (E : List ℕ) (u v : Word) : expand E (u++v)=expand E u++expand E v := by
  induction E with
  | nil => rfl
  | cons x es ih => simp only [expand,ih,insertNext,List.flatMap_append]

theorem expand_nil (E : List ℕ) : expand E []=[] := by
  induction E with
  | nil => rfl
  | cons x es ih => simp [expand,ih,insertNext]

theorem expand_heads (E : List ℕ) (u : Word) :
    expand E u=u.flatMap (fun a => expand E [a]) := by
  induction u with
  | nil => exact expand_nil _
  | cons a u ih =>
    exact (expand_append E [a] u).trans (by rw [ih]; rfl)

private theorem RunsIntervals_range_mem {a k i : ℕ} : i∈List.range' a k ↔ a ≤ i ∧ i<a+k := by
  simp only [List.mem_range',one_mul]
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · rintro ⟨_,_⟩; exact ⟨i-a,by omega,by omega⟩

/-- Starting from any letter, expansion continues exactly as long as its
outgoing edge is marked. For a surviving head its incoming edge is unmarked
as well, by contract_mem. Here m denotes the number of marked edges in the run. -/
theorem maximal_interval {E : List ℕ} (desc : E.Pairwise (·>·)) (a : ℕ) :
    ∃ m, expand E [a] = List.range' a (m+1) ∧
      (∀ j, a ≤ j → j < a+m → j∈E) ∧ a+m∉E := by
  induction E with
  | nil => exact ⟨0,by simp [expand,List.range'_succ],by simp,by simp⟩
  | cons x es ih =>
    obtain ⟨hx,hes⟩ := List.pairwise_cons.mp desc
    obtain ⟨m,hm,inter,last⟩ := ih hes
    by_cases eq : a+m=x
    · refine ⟨m+1,?_,?_,?_⟩
      · rw [expand,hm,List.range'_1_concat,insertNext,List.flatMap_append]
        rw [show List.flatMap (grow x) (List.range' a m) = List.range' a m from
          insert_eq (x:=x) (by rw [RunsIntervals_range_mem]; omega)]
        rw [List.range'_1_concat,List.range'_1_concat]
        simp [eq,grow,List.append_assoc]; omega
      · intro j lo hi
        by_cases ex : j=x
        · simp [ex]
        · exact List.mem_cons_of_mem _ (inter j lo (by omega))
      · simp only [List.mem_cons,not_or]
        refine ⟨by omega,fun h => ?_⟩
        have := hx _ h; omega
    · have outside : x∉List.range' a (m+1) := by
        rw [RunsIntervals_range_mem]; rintro ⟨lo,hi⟩
        have := hx _ (inter x lo (by omega)); omega
      refine ⟨m,?_,?_,?_⟩
      · rw [expand,hm,insert_eq outside]
      · intro j lo hi; exact List.mem_cons_of_mem _ (inter j lo hi)
      · simp [eq,last]

/-- All letters below a threshold in the canonical alphabet 1,...,N+1. -/
theorem alphabet_rank (N a : ℕ) :
    ((alphabet N).filter (·<a)).length=min (N+1) (a-1) := by
  induction N with
  | zero =>
    by_cases h : 1<a <;> simp [alphabet,List.range'_succ,h] <;> omega
  | succ N ih =>
    change ((List.range' 1 (N+1+1)).filter _).length=_
    rw [List.range'_1_concat,List.filter_append,List.length_append]
    change ((alphabet N).filter _).length + _ = _
    rw [ih]
    by_cases h : 1 + (N+1) < a <;> simp [h] <;> omega

private theorem RunsIntervals_count_edges {N : ℕ} (E : Finset (Fin N)) (p : ℕ → Prop) [DecidablePred p] :
    (edges E).countP (fun e => decide (p e))=(E.filter fun e => p (e.val+1)).card := by
  have nd : (edges E).Nodup := (E.map (edgeVal N)).sort_nodup (·≥·)
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (nd.filter _)]
  rw [List.toFinset_filter]
  have same : (edges E).toFinset = E.map (edgeVal N) := by ext; simp [edges]
  rw [same,Finset.filter_map,Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e he
  simp [edgeVal]; rfl

/-- The number of surviving heads below a first value equals its original
rank minus the number of contracted marked successors below it. -/
theorem canonical_rank {N : ℕ} (E : Finset (Fin N)) (a : ℕ) (ha : a ≤ N+1) :
    ((contract (edges E) (alphabet N)).filter (·<a)).length =
      a-1-(E.filter (fun i => i.val+2<a)).card := by
  rw [contract_rank (w:=alphabet N) (edges_desc E) (List.nodup_range' 1) (alphabet_marks E),
    alphabet_rank,min_eq_right (by omega)]
  rw [RunsIntervals_count_edges]

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def starts (a : ℕ) (w : Word) : Prop := ∃ r, w=a::r
def startsTwo (a b : ℕ) (w : Word) : Prop := ∃ r, w=a::b::r

@[simp] theorem starts_nil (a : ℕ) : ¬starts a [] := by simp [starts]
@[simp] theorem starts_cons (a b : ℕ) (w : Word) : starts a (b::w) ↔ b=a := by simp [starts]
@[simp] theorem startsTwo_nil (a b : ℕ) : ¬startsTwo a b [] := by simp [startsTwo]
@[simp] theorem startsTwo_cons (a b x : ℕ) (w : Word) : startsTwo a b (x::w) ↔ x=a ∧ starts b w := by
  simp [startsTwo,starts]
theorem starts_mem {a : ℕ} {w : Word} (h : starts a w) : a∈w := by obtain ⟨l,rfl⟩ := h; simp
theorem startsTwo_mem {a b : ℕ} {w : Word} (h : startsTwo a b w) : a∈w ∧ b∈w := by
  obtain ⟨l,rfl⟩ := h; simp

theorem expand_cons (E : List ℕ) (x : ℕ) (w : Word) :
    expand E (x::w)=expand E [x]++expand E w := expand_append E [x] w

theorem starts_expand {E : List ℕ} (h : E.Pairwise (·>·)) (w : Word) (a : ℕ) :
    starts a (expand E w) ↔ starts a w := by
  cases w with
  | nil => simp [expand_nil]
  | cons x w =>
    obtain ⟨m,hm,_,_⟩ := maximal_interval h x
    simp [expand_cons,hm,List.range'_succ]

theorem startsTwo_expand {E : List ℕ} (h : E.Pairwise (·>·)) (w : Word) (a b : ℕ) :
    startsTwo a b (expand E w) ↔
      if a∈E then b=a+1 ∧ starts a w else startsTwo a b w := by
  cases w with
  | nil => simp [expand_nil]
  | cons x w =>
    obtain ⟨m,hm,inter,stop⟩ := maximal_interval h x
    rw [expand_cons,hm]
    cases m with
    | zero =>
      have xm : x∉E := by simpa using stop
      by_cases eq : x=a
      · subst x; simp [List.range'_succ,xm,starts_expand h]
      · simp [List.range'_succ,eq]
    | succ k =>
      have xm : x∈E := inter x (by omega) (by omega)
      by_cases eq : x=a
      · subst x; simp [List.range'_succ,xm,eq_comm]
      · simp [List.range'_succ,eq]

theorem marked_expand_val {N : ℕ} (E : Finset (Fin N)) (w) :
    expand (edges E) (canonicalEquiv E w).val=w.val := by
  have h := markedEquiv_symm (edges E) (alphabet N) (edges_desc E)
    (List.nodup_range' 1) (alphabet_marks E) (canonicalEquiv E w)
  change ((canonicalEquiv E).symm (canonicalEquiv E w)).val=_ at h
  simpa using h.symm

theorem canonical_starts {N : ℕ} (E : Finset (Fin N)) (w) (a : ℕ) :
    starts a w.val ↔ starts a (canonicalEquiv E w).val := by
  simpa only [marked_expand_val] using starts_expand (edges_desc E) (canonicalEquiv E w).val a

theorem canonical_two {N : ℕ} (E : Finset (Fin N)) (w) (a b : ℕ) :
    startsTwo a b w.val ↔ if a∈edges E then b=a+1 ∧ starts a (canonicalEquiv E w).val
      else startsTwo a b (canonicalEquiv E w).val := by
  rw [←startsTwo_expand (edges_desc E),marked_expand_val]

abbrev MarkedWord {N : ℕ} (E : Finset (Fin N)) := {w : Word // w.Perm (alphabet N) ∧ ∀ e∈edges E, succession e w}

theorem head_no_incoming {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a : ℕ} (hw : starts a w.val) :
    ∀ i∈E, i.val+2≠a := by
  intro i hi eq
  have head := starts_mem ((canonical_starts E w a).mp hw)
  have mem := (canonicalEquiv E w).property.mem_iff.mp head
  have miss := (contract_mem.mp mem).2 (i.val+1) (mem_edges.mpr ⟨i,hi,rfl⟩)
  omega

theorem second_no_incoming {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a b : ℕ}
    (hw : startsTwo a b w.val) (skip : b≠a+1) : a∉edges E ∧ ∀ i∈E, i.val+2≠b := by
  have h := (canonical_two E w a b).mp hw
  by_cases active : a∈edges E
  · simp [active,skip] at h
  · simp only [active,if_false] at h
    refine ⟨active,?_⟩
    intro i hi eq
    have mem := (canonicalEquiv E w).property.mem_iff.mp (startsTwo_mem h).2
    have miss := (contract_mem.mp mem).2 (i.val+1) (mem_edges.mpr ⟨i,hi,rfl⟩)
    omega

theorem first_rank {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a : ℕ} (hw : starts a w.val) (ha : a ≤ N+1) :
    ((contract (edges E) (alphabet N)).filter (·<a)).length =
      a-1-(E.filter fun i => i.val<a-1).card := by
  rw [canonical_rank E a ha]
  congr 2
  apply Finset.filter_congr
  intro i hi
  have miss := head_no_incoming (E:=E) hw i hi
  omega

/-- Once the first head is fixed, only later heads strictly below it can
contribute any additional left-to-right minima. -/
theorem below_filter (t a : ℕ) (w : Word) (h : t ≤ a) :
    below t (w.filter (·<a)) = below t w := by
  induction w generalizing t with
  | nil => rfl
  | cons x w ih =>
    by_cases keep : x<a
    · simp only [List.filter_cons,decide_eq_true_eq,keep,if_true,below]
      rw [ih _ (by omega)]
    · have lo : t ≤ x := by omega
      simp [List.filter_cons,keep,below,min_eq_left lo,if_neg (not_lt.mpr lo),ih _ h]

theorem left_record_weight {N : ℕ} {E : Finset (Fin N)} {w : MarkedWord E} {a : ℕ} {r : Word}
    (head : (canonicalEquiv E w).val = a::r) :
    ((positions w.val).filter (leftMin w.val)).length = 1 + below a (r.filter (·<a)) := by
  have bound : ∀ x∈w.val, x<N+2 := by
    intro x hx
    have mem := w.property.1.mem_iff.mp hx
    obtain ⟨i,hi,hx'⟩ := List.mem_range'.mp mem
    omega
  have ma : a∈w.val := starts_mem ((canonical_starts E w a).mpr ⟨r,head⟩)
  have ha := bound a ma
  rw [←below_eq_left_count _ _ bound,←marked_below (edges E) (alphabet N) (edges_desc E)
    (List.nodup_range' 1) (alphabet_marks E) w (N+2)]
  change below (N+2) (canonicalEquiv E w).val=_
  rw [head,below,if_pos ha,min_eq_right (by omega),below_filter a a r le_rfl]

end Vincular.Runs
end

section
namespace Vincular

theorem mapped_free_iff {n a : ℕ} (ha : 0<a) (hb : a ≤ n+2) (E : Finset (Fin (n+1))) (p : Fin (n+2)) (hp : p.val=n+2-a) :
    (∀ j∈E.map (markFor n a).toEmbedding, j.castSucc ≠ p) ↔
      (∀ i∈E, i.val+2≠a) := by
  have h := mapped_boundary hb E
  have e : n+1-(a-1)=p.val := by omega
  rw [e] at h
  simpa only [ne_eq,Fin.ext_iff,Fin.val_castSucc] using
    h.trans (by constructor <;> (intro q i hi; have := q i hi; omega))

theorem mapped_overlap_iff {n a b : ℕ} (ha : 0<a) (hab : a<b) (hb : b≤n+2)
    (E : Finset (Fin (n+1))) (q : Fin (n+2)) (hq : q.val=b-a-1) :
    (∀ j∈E.map (markFor n a).toEmbedding, j.castSucc=q ↔ j=0) ↔
      (∀ i∈E, i.val+2=b ↔ i.val+1=a) := by
  rw [markFor_eq (by omega)]
  let f := markRelabel (n+1) (a-1) (by omega)
  have eqs (i : Fin (n+1)) : ((f i).castSucc = q ↔ i.val+2=b) ∧ (f i=0 ↔ i.val+1=a) := by
    rw [Fin.ext_iff,Fin.ext_iff]
    simp only [Fin.val_castSucc,Fin.val_zero]
    have z := mark_forbidden_first (N:=n+1) (a:=a-1) (by omega) (by omega) i
    have b' := mark_forbidden_second (N:=n+1) (a:=a-1) (b:=b-1) (by omega) (by omega) i
    change (f i).val = _ ↔ _ at z b'
    constructor <;> omega
  constructor
  · intro h i hi
    have hh := h (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    exact (eqs i).1.symm.trans (hh.trans (eqs i).2)
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
    exact (eqs i).1.trans ((h i hi).trans (eqs i).2.symm)

theorem zero_marked_iff {n a : ℕ} (ha : 0<a) (hb : a < n+2) (E : Finset (Fin (n+1))) :
    0 ∈ E.map (markFor n a).toEmbedding ↔ a ∈ Runs.edges E := by
  rw [markFor_eq (by omega), Finset.mem_map, Runs.mem_edges]
  constructor
  · rintro ⟨i,hi,he⟩
    have hv := congrArg Fin.val he
    have hh := (mark_forbidden_first (N:=n+1) (a:=a-1) (by omega) (by omega) i).mp hv
    exact ⟨i,hi,by omega⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨i,hi,Fin.ext ((mark_forbidden_first (N:=n+1) (a:=a-1) (by omega) (by omega) i).mpr (by omega))⟩
end Vincular
end

section
namespace Vincular
open OMA.S_mo_290487

def admissibleSlice (n : ℕ) (k : Option ℕ) (a : ℕ) : Prop :=
  match k with
  | none => 0<a ∧ a≤n+2
  | some b => 0<a ∧ a<n+2-b

theorem left_slice_numeric {n k a r} {π : PermN n} (hk : k ≠ some 0)
    (h : π∈slice Lstat k a r) : admissibleSlice n k a := by
  have H := (Finset.mem_filter.mp h).2
  change (_ ∨ _ = some (anchoredTwo (word π))) ∧ entry (word π) 0 = a ∧ _ at H
  have ha : entry (word π) 0=(π 0).val+1 := entry_word π 0
  have bound := (π 0).isLt
  cases k with
  | none => unfold admissibleSlice; omega
  | some b =>
    have hp : 0<b := by by_contra! nh; exact hk (by congr 1;omega)
    have e : anchoredTwo (word π)=b := by simpa [eq_comm] using H.1
    have ref := (positive_left_iff π hp).mp ⟨e,H.2.1⟩
    unfold admissibleSlice; omega

theorem right_slice_numeric {n k a r} {π : PermN n} (hk : k ≠ some 0)
    (h : π∈slice Rstat k a r) : admissibleSlice n k a := by
  have H := (Finset.mem_filter.mp h).2
  have l : (word π).length=n+2 := List.length_ofFn
  change (_ ∨ _ = some ((word π).idxOf 1-(word π).idxOf 2-1)) ∧ (word π).length-(word π).idxOf 1=a ∧ _ at H
  rw [l] at H
  have ix : (word π).idxOf 1=(π.symm 0).val := idxOf_word π 0
  have hb := (π.symm 0).isLt
  cases k with
  | none => unfold admissibleSlice; omega
  | some b =>
    have hp : 0<b := by by_contra! nh; exact hk (by congr 1;omega)
    have e : (word π).idxOf 1-(word π).idxOf 2-1=b := by simpa [eq_comm] using H.1
    have ref := (positive_right_iff π hp).mp ⟨e,H.2.1⟩
    exact ⟨ref.2.1,ref.1⟩

theorem outside_fibers (n : ℕ) (k : Option ℕ) (hk : k ≠ some 0) (a r : ℕ)
    (E : Finset (Fin (n+1))) (bad : ¬admissibleSlice n k a) :
    ((slice (@Lstat n) k a r).filter fun π => E ⊆ leftMarks π).card =
      ((slice (@Rstat n) k a r).filter fun σ => E.map (markFor n a).toEmbedding ⊆ rightMarks σ).card := by
  have hl : slice (@Lstat n) k a r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun _ h => bad (left_slice_numeric hk h)
  have hr : slice (@Rstat n) k a r = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    exact fun _ h => bad (right_slice_numeric hk h)
  simp [hl,hr]
end Vincular
end

section
namespace Vincular.Pins
open Finset

/-- The surviving positions after the prescribed location of 1. -/
def after {n : ℕ} (G : Graph (Fin n)) (p : Fin n) : Finset (Fin n) := Ioi p \ slots G

private theorem PinsSuffix_mark_inter {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    Ioi p ∩ slots (marks J) = (J.filter (fun j => p.val<j.val)).map Fin.castSuccEmb := by
  ext i
  simp only [Finset.mem_inter,Finset.mem_Ioi,slots_marks,Finset.mem_map, mem_filter]
  constructor
  · rintro ⟨lt,j,hj,rfl⟩; exact ⟨j,⟨hj,lt⟩,rfl⟩
  · rintro ⟨j,⟨hj,lt⟩,rfl⟩; exact ⟨lt,j,hj,rfl⟩

theorem after_one {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) :
    (after (onePins J p) p).card = N-p.val-(J.filter (fun j => p.val<j.val)).card := by
  have inter : Ioi p ∩ slots (onePins J p) = Ioi p ∩ slots (marks J) := by
    ext i
    simp only [onePins,slots_insert,mem_inter,mem_Ioi,mem_insert]
    constructor
    · rintro ⟨h,e|m⟩; · subst i;exact False.elim (lt_irrefl _ h)
      · exact ⟨h,m⟩
    · rintro ⟨h,m⟩; exact ⟨h,Or.inr m⟩
  have eq := card_sdiff_add_card_inter (Ioi p) (slots (onePins J p))
  rw [inter,PinsSuffix_mark_inter,card_map,Fin.card_Ioi] at eq
  unfold after
  omega

theorem after_two {N : ℕ} (J : Finset (Fin (N+1))) {p q : Fin (N+2)} (qp : q<p) :
    after (twoPins J p q) p = after (onePins J p) p := by
  ext i
  simp only [after,twoPins,slots_insert,mem_sdiff,mem_Ioi,mem_insert,not_or]
  constructor
  · rintro ⟨h,ne,m⟩;exact ⟨h,m⟩
  · rintro ⟨h,m⟩;exact ⟨h,(lt_trans qp h).ne',m⟩

/-- Increasing renumbering takes the suffix to the final contiguous `d` slots. -/
theorem after_ranks {n : ℕ} (G : Graph (Fin n)) (p : Fin n) (i : Fin (n-(slots G).card)) :
    p < (slotOrder G i).val ↔ n-(slots G).card-(after G p).card ≤ i.val := by
  let A := (Finset.univ : Finset (Fin (n-(slots G).card))).filter (fun j => p < (slotOrder G j).val)
  have equiv : A.card=(after G p).card := by
    apply Finset.card_bij (fun j _ => (slotOrder G j).val)
    · intro j hj
      exact Finset.mem_sdiff.mpr ⟨mem_Ioi.mpr (mem_filter.mp hj).2, (slotOrder G j).property⟩
    · intro i _ j _ eq
      exact (slotOrder G).injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨gt,free⟩ := Finset.mem_sdiff.mp hj
      let x : OpenSlots G := ⟨j,free⟩
      exact ⟨(slotOrder G).symm x,by simpa [A,x] using mem_Ioi.mp gt,by simp [x]⟩
  have ib := i.isLt
  constructor
  · intro h
    have incl : Finset.Ici i ⊆ A := by
      intro j hj
      have le := (slotOrder G).monotone (mem_Ici.mp hj)
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le h le⟩
    have card := Finset.card_le_card incl
    rw [Fin.card_Ici,equiv] at card
    omega
  · intro h
    by_contra! bad
    have incl : A ⊆ Finset.Ioi i := by
      intro j hj
      have strict : (slotOrder G i).val < (slotOrder G j).val := lt_of_le_of_lt bad (mem_filter.mp hj).2
      exact mem_Ioi.mpr ((slotOrder G).lt_iff_lt.mp strict)
    have card := Finset.card_le_card incl
    rw [Fin.card_Ioi,equiv] at card
    omega

/-- The protected position is absent from the marks, so `marked_prefix`
with a weak cutoff also counts the strict upper suffix used by `rightRecSet`. -/
theorem relabeled_after {N a : ℕ} (ha : a≤N) (E : Finset (Fin N))
    (free : ∀ j ∈ E.map (Vincular.markRelabel N a ha).toEmbedding, j.val≠N-a) :
    N - (N-a) - ((E.map (Vincular.markRelabel N a ha).toEmbedding).filter
      (fun j => N-a<j.val)).card = a - (E.filter (fun i => i.val<a)).card := by
  let J := E.map (Vincular.markRelabel N a ha).toEmbedding
  have eq : J.filter (fun j => N-a<j.val) = J.filter (fun j => N-a≤j.val) := by
    apply Finset.filter_congr
    intro j mem
    have ne := free j mem
    omega
  change N-(N-a)-(J.filter _).card = _
  rw [eq,Vincular.marked_prefix ha E]
  omega


end Vincular.Pins
end

section
namespace Vincular.Pins
open Finset OMA.S_mo_290487

abbrev RMin {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Prop := ∀ j>i, π i<π j

theorem catalog_records {n : ℕ} (π : Equiv.Perm (Fin n)) :
    rightRecords (fun a b => a<b) (word π) = (univ.filter (RMin π)).card := by
  let w := word π
  let pred := fun i : ℕ => (positions w).all fun j => j ≤ i || entry w i < entry w j
  change ((positions w).filter pred).length = _
  have order : (List.finRange n).map Fin.val = positions w := by
    apply List.ext_getElem <;> simp [positions, w, word]
  rw [←order, List.filter_map, List.length_map]
  rw [←List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),List.toFinset_filter]
  congr 1
  ext i
  simp only [mem_filter, List.mem_toFinset,List.mem_finRange, Finset.mem_univ,true_and,Function.comp_apply]
  change ((positions w).all _) = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro H j hj
    have hv := H j.val (by simpa [positions,w] using j.isLt)
    simpa [entry_word, w, Nat.not_le.mpr hj] using hv
  · intro H j hj
    have jlt : j<n := by simpa [positions,w] using hj
    let k : Fin n := ⟨j,jlt⟩
    by_cases lt : i < k
    · have e := H k lt
      change (decide (k.val ≤ i.val) || decide (entry (word π) i.val < entry (word π) k.val)) = true
      simpa [entry_word, Nat.not_le.mpr lt] using e
    · have le : j ≤ i.val := le_of_not_gt lt
      simp [le]

theorem record_value_le {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n} (h : RMin π i) : π i ≤ i := by
  have inc : (Iic (π i)).map π.symm.toEmbedding ⊆ Iic i := by
    intro j mem
    rcases mem_map.mp mem with ⟨a,ha,rfl⟩
    rw [mem_Iic]
    change π.symm a ≤ i
    by_contra! gt
    have hh := h _ gt
    rw [π.apply_symm_apply] at hh
    exact (not_lt_of_ge (mem_Iic.mp ha)) hh
  have card := card_le_card inc
  simpa [Fin.card_Iic] using card

private theorem PinsRecords_later_record {n : ℕ} (π : Equiv.Perm (Fin n)) {i : Fin n} (h : ¬RMin π i) :
    ∃ j>i, π j < π i ∧ RMin π j := by
  simp only [RMin,not_forall,not_lt] at h
  obtain ⟨j,lt,le⟩ := h
  have strict : π j < π i := lt_of_le_of_ne le (π.injective.ne lt.ne')
  let A := univ.filter (fun j => i<j ∧ π j < π i)
  have nonempty : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,lt,strict⟩⟩
  let t := A.max' nonempty
  have ht := (mem_filter.mp (A.max'_mem nonempty)).2
  refine ⟨t,ht.1,ht.2,?_⟩
  intro k hk
  by_contra! wrong
  have low : π k < π t := lt_of_le_of_ne wrong (π.injective.ne hk.ne')
  have km : k∈A := mem_filter.mpr ⟨mem_univ _,lt_trans ht.1 hk,lt_trans low ht.2⟩
  exact (not_lt_of_ge (A.le_max' k km)) hk

private theorem PinsRecords_rank_lt_iff {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (π : {π : Equiv.Perm (Fin n) // Matches G π}) (i j : Fin (n-(slots G).card)) :
    compress G h π i < compress G h π j ↔ π.val (slotOrder G i).val < π.val (slotOrder G j).val := by
  rw [←compress_at,←compress_at];exact (letterOrder G h).lt_iff_lt.symm

/-- After the pinned 1, deleted entries are never suffix minima. Every
failure of the record test has a later genuine minimum as a witness. -/
theorem compressed_record_iff {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (π : {π : Equiv.Perm (Fin n) // Matches G π}) (p : Fin n)
    (dead : ∀ j∈slots G, p<j → ¬ RMin π.val j)
    (i : Fin (n-(slots G).card)) (hi : p < (slotOrder G i).val) :
    RMin (compress G h π) i ↔ RMin π.val (slotOrder G i).val := by
  constructor
  · intro rec
    by_contra bad
    obtain ⟨j,ij,low,good⟩ := PinsRecords_later_record _ bad
    have free : j∉ slots G := fun mem => dead j mem (lt_trans hi ij) good
    let v : OpenSlots G := ⟨j,free⟩
    let k := (slotOrder G).symm v
    have actual : (slotOrder G k).val=j := by simp [k,v]
    have lt : i<k := (slotOrder G).lt_iff_lt.mp (by change (slotOrder G i).val < (slotOrder G k).val; simpa only [actual])
    have e := (PinsRecords_rank_lt_iff G h π i k).mp (rec k lt)
    rw [actual] at e
    exact (not_lt_of_ge e.le) low
  · intro rec j ij
    apply (PinsRecords_rank_lt_iff G h π i j).mpr
    exact rec _ ((slotOrder G).strictMono ij)

/-- Complete record count after deleting a family of prescribed positions.
`lowest` identifies the unique global minimum, and `dead` certifies that
none of the pinned slots after that minimum was itself a record. -/
theorem count_compressed_records {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (π : {π : Equiv.Perm (Fin n) // Matches G π}) (p : Fin n)
    (lowest : ∀ j ≠ p, π.val p < π.val j) (dead : ∀ j∈slots G, p<j → ¬RMin π.val j) :
    rightRecords (fun a b => a<b) (word π.val) =
      1 + (rightRecSet (compress G h π) (after G p).card).card := by
  let T := univ.filter (fun i => p < i ∧ RMin π.val i)
  have rest : (univ.filter (RMin π.val)) = insert p T := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    change RMin π.val i ↔ i=p ∨ i∈T
    constructor
    · intro rec
      rcases lt_trichotomy i p with lt|e|gt
      · exact False.elim ((not_lt_of_ge (lowest i lt.ne).le) (rec p lt))
      · exact Or.inl e
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _,gt,rec⟩)
    · rintro (rfl|r)
      · exact fun j hj => lowest j hj.ne'
      · exact (mem_filter.mp r).2.2
  have notMem : p∉T := by simp [T]
  have he (i : Fin (n-(slots G).card)) : i.rev.val < (after G p).card ↔ p<(slotOrder G i).val := by
    rw [after_ranks,Fin.val_rev]
    have bound := i.isLt
    omega
  have align : (rightRecSet (compress G h π) (after G p).card).card=T.card := by
    apply Finset.card_bij (fun i _ => (slotOrder G i).val)
    · intro i hi
      obtain ⟨rev,rec⟩ := (mem_filter.mp hi).2
      have gt := (he i).mp rev
      exact mem_filter.mpr ⟨mem_univ _,gt,(compressed_record_iff G h π p dead i gt).mp rec⟩
    · intro i _ j _ eq;exact (slotOrder G).injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨gt,rec⟩ := (mem_filter.mp hj).2
      have free : j∉slots G := fun mem => dead j mem gt rec
      let i := (slotOrder G).symm (⟨j,free⟩ : OpenSlots G)
      have orig : (slotOrder G i).val=j := by simp [i]
      have above : p < (slotOrder G i).val := orig ▸ gt
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(he _).mpr above,
        (compressed_record_iff G h π p dead i above).mpr (orig ▸ rec)⟩,orig⟩
  rw [catalog_records,rest,card_insert_of_notMem notMem,align,Nat.add_comm]

private theorem PinsRecords_smallest {N : ℕ} {π : Equiv.Perm (Fin (N+1))} {p : Fin (N+1)} (h : π p=0) :
    ∀ j≠p, π p < π j := by
  intro j ne
  have distinct := π.injective.ne ne
  rw [h] at distinct ⊢
  exact Fin.pos_iff_ne_zero.mpr distinct

private theorem PinsRecords_mark_dead {N : ℕ} {J : Finset (Fin N)} {π : Equiv.Perm (Fin (N+1))}
    (matched : Matches (marks J) π) (j : Fin (N+1)) (mem : j∈slots (marks J)) : ¬RMin π j := by
  rw [slots_marks] at mem
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp mem
  have fixed := matches_marks.mp matched a ha
  intro rec
  have le := record_value_le rec
  change π a.castSucc ≤ a.castSucc at le
  rw [fixed] at le
  exact (Nat.not_succ_le_self a.val) le

theorem one_records {N : ℕ} (J : Finset (Fin N)) (p : Fin (N+1)) (h : Compatible (onePins J p))
    (π : {π : Equiv.Perm (Fin (N+1)) // Matches (onePins J p) π}) :
    rightRecords (fun a b => a<b) (word π.val) =
      1 + (rightRecSet (compress _ h π) (N-p.val-(J.filter (fun j => p.val<j.val)).card)).card := by
  obtain ⟨one,matched⟩ := matches_insert.mp π.property
  rw [← after_one]
  apply count_compressed_records _ _ _ p (PinsRecords_smallest one)
  intro j mem gt
  rw [onePins,slots_insert,mem_insert] at mem
  exact PinsRecords_mark_dead matched j (mem.resolve_left gt.ne')

theorem two_records {N : ℕ} (J : Finset (Fin (N+1))) {p q : Fin (N+2)} (qp : q<p)
    (h : Compatible (twoPins J p q)) (π : {π : Equiv.Perm (Fin (N+2)) // Matches (twoPins J p q) π}) :
    rightRecords (fun a b => a<b) (word π.val) =
      1 + (rightRecSet (compress _ h π) (N+1-p.val-(J.filter (fun j => p.val<j.val)).card)).card := by
  obtain ⟨_,one,matched⟩ := (matches_insert.mp π.property).imp_right matches_insert.mp
  rw [← after_one,←after_two J qp]
  apply count_compressed_records _ _ _ p (PinsRecords_smallest one)
  intro j mem gt
  rw [twoPins,slots_insert,onePins,slots_insert,mem_insert,mem_insert] at mem
  exact PinsRecords_mark_dead matched j ((mem.resolve_left (lt_trans qp gt).ne').resolve_left gt.ne')


end Vincular.Pins
end

section
namespace Vincular.Pins
open Finset OMA.S_mo_290487

abbrev rightSlice {n : ℕ} (k : Option ℕ) (a r : ℕ) (J : Finset (Fin (n+1))) :=
  (slice (@Rstat n) k a r).filter fun π => J ⊆ rightMarks π

theorem marked_subset_iff {n : ℕ} (J : Finset (Fin (n+1))) (π : PermN n) :
    J ⊆ rightMarks π ↔ ∀ j∈J, entry (word π) j.val = j.val+2 := by
  simp only [rightMarks,Finset.subset_iff,mem_filter,mem_univ,true_and]

theorem none_mem {n a r : ℕ} (J : Finset (Fin (n+1))) (π : PermN n) :
    π ∈ rightSlice none a r J ↔ 0<a ∧ a≤n+2 ∧ (word π).idxOf 1=n+2-a ∧
      rightRecords (fun x y => x<y) (word π)=r ∧ J⊆rightMarks π := by
  have oi := idxOf_word π (0 : Fin (n+2))
  change (word π).idxOf 1=(π.symm 0).val at oi
  have bound := (π.symm 0).isLt
  simp only [rightSlice,slice,mem_filter,mem_univ,true_and, true_or, Rstat,plainRight]
  have len : (word π).length=n+2 := by simp
  rw [len]
  constructor
  · rintro ⟨⟨eq,record⟩,marks⟩
    exact ⟨by omega,by omega,by omega,record,marks⟩
  · rintro ⟨ha,hb,eq,record,marks⟩
    exact ⟨⟨by omega,record⟩,marks⟩

theorem some_mem {n k a r : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (π : PermN n) :
    π ∈ rightSlice (some k) a r J ↔ a<n+2-k ∧ 0<a ∧ (word π).idxOf 1=n+2-a ∧
      (word π).idxOf 2=n+2-k-a-1 ∧ rightRecords (fun x y => x<y) (word π)=r ∧ J⊆rightMarks π := by
  simp only [rightSlice,slice,mem_filter,mem_univ,true_and, Option.some_ne_none, false_or,
    Option.some.injEq,Rstat,plainRight]
  have len : (word π).length=n+2 := by simp
  rw [len]
  have test := positive_right_iff (a:=a) π hk
  tauto

private theorem PinsFiber_count_restriction {n : ℕ} (G : Graph (Fin n)) (h : Compatible G)
    (Q : Finset (Equiv.Perm (Fin n))) (d r : ℕ)
    (ident : ∀π, π∈Q ↔ Matches G π ∧ rightRecords (fun x y=>x<y) (word π)=r)
    (calcRecord : ∀π, rightRecords (fun x y=>x<y) (word π.val) =
      1 + (rightRecSet (compress G h π) d).card) :
    Q.card = Fintype.card {τ : Equiv.Perm (Fin (n-(slots G).card)) // 1+(rightRecSet τ d).card=r} := by
  classical
  let e := compress G h
  let equiv : ↥Q ≃ {τ : Equiv.Perm (Fin (n-(slots G).card)) // 1+(rightRecSet τ d).card=r} := {
    toFun := fun π => ⟨e ⟨π.val,((ident _).mp π.property).1⟩,by
      have valueEq := ((ident _).mp π.property).2
      exact (calcRecord ⟨π.val,((ident _).mp π.property).1⟩).symm.trans valueEq⟩
    invFun := fun τ => ⟨(e.symm τ.val).val, (ident _).mpr ⟨(e.symm τ.val).property,by
      rw [calcRecord (e.symm τ.val)]
      change 1 + (rightRecSet (e (e.symm τ.val)) d).card = r
      simpa using τ.property⟩⟩
    left_inv := by
      intro π
      apply Subtype.ext
      change (e.symm (e ⟨π.val,((ident _).mp π.property).1⟩)).val = π.val
      rw [Equiv.symm_apply_apply]
    right_inv := by intro τ;apply Subtype.ext;exact e.apply_symm_apply _ }
  simpa using Fintype.card_congr equiv

theorem right_none {n a r : ℕ} (J : Finset (Fin (n+1))) (p : Fin (n+2))
    (ha : 0<a) (bound : a≤n+2) (hp : p.val=n+2-a) (h : Compatible (onePins J p)) :
    (rightSlice none a r J).card = Fintype.card {τ : Equiv.Perm (Fin (n+2-(slots (onePins J p)).card)) //
      1+(rightRecSet τ (n+1-p.val-(J.filter fun j => p.val<j.val).card)).card = r} := by
  apply PinsFiber_count_restriction _ h _ _ _ _ (one_records J p h)
  intro π
  rw [none_mem,one_matches_iff,marked_subset_iff,hp]
  tauto

theorem right_some {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (p q : Fin (n+2))
    (ha : 0<a) (bound : a<n+2-k) (hp : p.val=n+2-a) (hq : q.val=n+2-k-a-1)
    (h : Compatible (twoPins J p q)) :
    (rightSlice (some k) a r J).card = Fintype.card {τ : Equiv.Perm (Fin (n+2-(slots (twoPins J p q)).card)) //
      1+(rightRecSet τ (n+1-p.val-(J.filter fun j => p.val<j.val).card)).card = r} := by
  have qp : q < p := by change q.val<p.val;omega
  apply PinsFiber_count_restriction _ h _ _ _ _ (two_records J qp h)
  intro π
  rw [some_mem hk,two_matches_iff,marked_subset_iff,hq,hp]
  tauto

private theorem PinsFiber_zero_of_empty {α : Type*} {S : Finset α} (h : ∀ x, x∉S) : S.card=0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr h)

theorem none_outside {n a r : ℕ} (J : Finset (Fin (n+1))) (bad : ¬ (0<a ∧ a≤n+2)) :
    (rightSlice none a r J).card = 0 := PinsFiber_zero_of_empty fun π h => by
  obtain ⟨lo,hi,_⟩ := (none_mem J π).mp h
  exact bad ⟨lo,hi⟩

theorem some_outside {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (bad : ¬ (0<a ∧ a<n+2-k)) :
    (rightSlice (some k) a r J).card = 0 := PinsFiber_zero_of_empty fun π h => by
  obtain ⟨hi,lo,_⟩ := (some_mem hk J π).mp h
  exact bad ⟨lo,hi⟩

theorem none_forbidden {n a r : ℕ} (J : Finset (Fin (n+1))) (p : Fin (n+2))
    (hp : p.val=n+2-a) (bad : ¬ ∀ j∈J, j.castSucc≠p) : (rightSlice none a r J).card = 0 :=
  PinsFiber_zero_of_empty fun π mem => by
    obtain ⟨_,_,pos,_,marks⟩ := (none_mem J π).mp mem
    apply bad ((one_possible J p).mp ⟨π,(one_matches_iff J p π).mpr ?_⟩)
    exact ⟨pos.trans hp.symm,(marked_subset_iff J π).mp marks⟩

theorem some_forbidden {n a r k : ℕ} (hk : 0<k) (J : Finset (Fin (n+1))) (p q : Fin (n+2))
    (hp : p.val=n+2-a) (hq : q.val=n+2-k-a-1)
    (bad : ¬ (q≠p ∧ (∀ j∈J, j.castSucc≠p) ∧ (∀ j∈J, j.castSucc=q ↔ j=0))) :
    (rightSlice (some k) a r J).card = 0 := PinsFiber_zero_of_empty fun π mem => by
  obtain ⟨_,_,one,two,_,marks⟩ := (some_mem hk J π).mp mem
  apply bad ((two_possible J p q).mp ⟨π,(two_matches_iff J p q π).mpr ?_⟩)
  exact ⟨two.trans hq.symm,one.trans hp.symm,(marked_subset_iff J π).mp marks⟩


end Vincular.Pins
end

section
namespace Vincular
open Pins
theorem count_right_none {n a r} (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a≤n+2)
    (free : ∀ i∈E, i.val+2≠a) :
    (rightSlice none a r (E.map (markFor n a).toEmbedding)).card = rightCount (freeSize n E 1) (cutoff a E) r := by
  let p : Fin (n+2) := ⟨n+2-a, by omega⟩
  let J := E.map (markFor n a).toEmbedding
  have f := (mapped_free_iff ha hb E p rfl).mpr free
  have h := right_none (r:=r) J p ha hb rfl (one_compatible f)
  change _ = rightCount _ _ _ at h
  rw [h]
  congr 1
  · rw [one_slots f]
    simp [J,freeSize,Nat.sub_sub]
  · exact mapped_cutoff ha hb E (fun i hi => by have := free i hi; omega)

theorem count_right_some {n a k r} (hk : 0<k) (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a<n+2-k)
    (free : ∀ i∈E, i.val+2≠a) (both : ∀ i∈E, i.val+2=n+2-k ↔ i.val+1=a) :
    (rightSlice (some k) a r (E.map (markFor n a).toEmbedding)).card =
      rightCount (freeSize n E (if a ∈ Runs.edges E then 1 else 2)) (cutoff a E) r := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  let q : Fin (n+2) := ⟨n+2-k-a-1,by omega⟩
  let J := E.map (markFor n a).toEmbedding
  have ne : q ≠ p := by intro e; have h := congrArg Fin.val e; dsimp [p,q] at h; omega
  have f := (mapped_free_iff ha (by omega) E p rfl).mpr free
  have ov := (mapped_overlap_iff ha hb (by omega) E q rfl).mpr both
  have h := right_some (r:=r) hk J p q ha hb rfl rfl (two_compatible ne f ov)
  change _ = rightCount _ _ _ at h
  rw [h]
  congr 1
  · rw [two_slots ne f ov]
    simp only [zero_marked_iff ha (by omega) E]
    by_cases hm : a∈Runs.edges E <;> simp [J,freeSize,hm,Nat.sub_sub]
  · exact mapped_cutoff ha (by omega) E (fun i hi => by have := free i hi; omega)

theorem no_right_none {n a r} (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a≤n+2)
    (bad : ¬∀ i∈E, i.val+2≠a) :
    (rightSlice none a r (E.map (markFor n a).toEmbedding)).card=0 := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  exact none_forbidden _ p rfl (fun h => bad ((mapped_free_iff ha hb E p rfl).mp h))

theorem no_right_some {n a k r} (hk : 0<k) (E : Finset (Fin (n+1))) (ha : 0<a) (hb : a<n+2-k)
    (bad : ¬((∀ i∈E, i.val+2≠a) ∧ (∀ i∈E, i.val+2=n+2-k ↔ i.val+1=a))) :
    (rightSlice (some k) a r (E.map (markFor n a).toEmbedding)).card=0 := by
  let p : Fin (n+2) := ⟨n+2-a,by omega⟩
  let q : Fin (n+2) := ⟨n+2-k-a-1,by omega⟩
  apply some_forbidden hk _ p q rfl rfl
  rintro ⟨_,hf,ho⟩
  exact bad ⟨(mapped_free_iff ha (by omega) E p rfl).mp hf, (mapped_overlap_iff ha hb (by omega) E q rfl).mp ho⟩
end Vincular
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def freeWord (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) : Word :=
  List.ofFn (fun i => A.orderEmbOfFin rfl (π i))

theorem freeWord_perm (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) :
    (freeWord A π).Perm A.sort := by
  have h := π.ofFn_comp_perm (A.orderEmbOfFin rfl)
  change (freeWord A π).Perm _ at h
  have eq : List.ofFn (A.orderEmbOfFin rfl) = A.sort := by
    apply List.ext_getElem (by simp)
    intros; simp [Finset.orderEmbOfFin_apply]
  rwa [eq] at h

@[simp] theorem freeWord_entry (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) (i : Fin A.card) :
    entry (freeWord A π) i.val = A.orderEmbOfFin rfl (π i) := by simp [freeWord,entry,i.isLt]

noncomputable def freeWordEquiv (A : Finset ℕ) :
    Equiv.Perm (Fin A.card) ≃ {w : Word // w.Perm A.sort} := by
  apply Equiv.ofBijective (fun π => ⟨freeWord A π,freeWord_perm A π⟩)
  constructor
  · intro π ρ eq
    apply Equiv.ext
    intro i
    apply (A.orderEmbOfFin rfl).injective
    have ee : entry (freeWord A π) i.val = entry (freeWord A ρ) i.val :=
      congrArg (fun (s : {w : Word // w.Perm A.sort}) => entry s.val i.val) eq
    rwa [freeWord_entry,freeWord_entry] at ee
  · intro w
    have len : w.val.length=A.card := by simpa using w.property.length_eq
    have hn : w.val.Nodup := w.property.nodup_iff.mpr (A.sort_nodup _)
    have hm (i : Fin A.card) : entry w.val i.val ∈ A := by
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hr : entry w.val i.val ∈ w.val := get_entry hi ▸ List.getElem_mem hi
      exact (Finset.mem_sort _).mp (w.property.mem_iff.mp hr)
    let f (i : Fin A.card) := (A.orderIsoOfFin rfl).symm ⟨entry w.val i.val,hm i⟩
    have fi : Function.Injective f := by
      intro i j eq
      have ij := congrArg Subtype.val ((A.orderIsoOfFin rfl).symm.injective eq)
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hj : j.val<w.val.length := by rw [len]; exact j.isLt
      apply Fin.ext
      exact (idx_entry hn hi).symm.trans ((congrArg (List.idxOf · w.val) ij).trans (idx_entry hn hj))
    let π := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp fi)
    refine ⟨π,Subtype.ext ?_⟩
    apply List.ext_getElem (by simp [freeWord,len])
    intro i hi hj
    have il : i<A.card := by omega
    change (freeWord A π)[i]=_
    simp only [freeWord,List.getElem_ofFn]
    change A.orderEmbOfFin rfl (f ⟨i,il⟩)=_
    rw [←Finset.coe_orderIsoOfFin_apply]
    simp [f,get_entry hj]

@[simp] theorem freeWordEquiv_val (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) :
    (freeWordEquiv A π).val=freeWord A π := rfl

theorem rank_cut (A : Finset ℕ) (i : Fin A.card) (a : ℕ) :
    A.orderEmbOfFin rfl i < a ↔ i.val < (A.filter (·<a)).card := by
  let cut := Finset.univ.filter (fun j : Fin A.card => A.orderEmbOfFin rfl j < a)
  have eq : cut.card=(A.filter (·<a)).card := by
    have hm := congrArg (fun S : Finset ℕ => (S.filter (·<a)).card) (A.map_orderEmbOfFin_univ rfl)
    rw [Finset.filter_map,Finset.card_map] at hm
    convert hm using 1
    congr 1
  rw [←eq]
  constructor
  · intro h
    have sub : Finset.Iic i ⊆ cut := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨by simp,lt_of_le_of_lt ((A.orderEmbOfFin rfl).monotone (Finset.mem_Iic.mp hj)) h⟩
    have hc := Finset.card_le_card sub
    simpa using hc
  · intro h
    by_contra! neg
    have sub : cut ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      apply (A.orderEmbOfFin rfl).lt_iff_lt.mp
      exact lt_of_lt_of_le (Finset.mem_filter.mp hj).2 neg
    have hc := Finset.card_le_card sub
    simp at hc
    omega

theorem below_freeWord (A : Finset ℕ) (π : Equiv.Perm (Fin A.card)) (a : ℕ) :
    below a (freeWord A π) = (leftRecSet π (A.filter (·<a)).card).card := by
  let w := freeWord A π
  have wl : w.length=A.card := by simp [w,freeWord]
  have hmin (i : Fin A.card) : leftMin w i.val=true ↔ ∀ j < i, π i<π j := by
    simp only [leftMin,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    constructor
    · intro h j hj
      have hj' := h j.val hj
      simpa [w] using hj'
    · intro h j hj
      let z : Fin A.card := ⟨j,lt_trans hj i.isLt⟩
      have t := (A.orderEmbOfFin rfl).strictMono (h z hj)
      simpa [w,←freeWord_entry] using t
  rw [← minPositions_eq_below]
  unfold minPositions
  have rge : positions (freeWord A π) = (List.finRange A.card).map Fin.val := by simp [positions,freeWord]
  rw [rge,List.filter_map,List.length_map,← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _),
    List.toFinset_filter,List.toFinset_finRange]
  apply congrArg Finset.card
  ext i
  simp only [leftRecSet,Finset.mem_filter,Finset.mem_univ,true_and,Function.comp_apply,
    Bool.and_eq_true,decide_eq_true_eq,freeWord_entry,rank_cut]
  exact (and_comm.trans (and_congr_right (fun _ => hmin i)))

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def freeAlphabet (u p : Word) := u.toFinset \ p.toFinset
def surviving {N : ℕ} (E : Finset (Fin N)) : Word := contract (edges E) (alphabet N)

theorem contract_nodup {w : Word} (E : List ℕ) (hn : w.Nodup) : (contract E w).Nodup := by
  induction E generalizing w with
  | nil => exact hn
  | cons x es ih => exact ih (hn.filter _)

theorem splitAlphabet {u p : Word} (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    (p++(freeAlphabet u p).sort).Perm u := by
  have h : (p++(freeAlphabet u p).sort).Nodup := List.nodup_append.mpr ⟨pn,Finset.sort_nodup _ _,by
    intro a ha b hb eq
    have hn := (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hb)).2
    exact hn (List.mem_toFinset.mpr (eq ▸ ha))⟩
  apply (List.perm_ext_iff_of_nodup h hn).mpr
  intro x
  simp [freeAlphabet]
  grind

theorem free_size {u p : Word} (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    (freeAlphabet u p).card=u.length-p.length := by
  have h := (splitAlphabet hn pn sub).length_eq
  simp at h; omega

theorem drop_prefix {p w : Word} (h : p <+: w) : p++w.drop p.length = w := by
  obtain ⟨t,rfl⟩ := h
  simp

/-- Remove a fixed prefix from a permutation of an arbitrary alphabet. -/
def prefixEquiv (u p : Word) (hn : u.Nodup) (pn : p.Nodup) (sub : ∀ x∈p, x∈u) :
    {w : {w : Word // w.Perm u} // p <+: w.val} ≃ {v : Word // v.Perm (freeAlphabet u p).sort} where
  toFun w := ⟨w.val.val.drop p.length,by
    apply (List.perm_append_left_iff p).mp
    rw [drop_prefix w.property]
    exact w.val.property.trans (splitAlphabet hn pn sub).symm⟩
  invFun v := ⟨⟨p++v.val,(v.property.append_left p).trans (splitAlphabet hn pn sub)⟩,⟨v.val,rfl⟩⟩
  left_inv w := Subtype.ext (Subtype.ext (drop_prefix w.property))
  right_inv _ := Subtype.ext List.drop_left

/-- The source condition can be either a prescribed first letter, or a
prescribed first two letters, already converted to the surviving prefix by
canonical_starts / canonical_two. -/
noncomputable def markedFreeEquiv {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈surviving E) :
    {w : MarkedWord E // p <+: (canonicalEquiv E w).val} ≃
      Equiv.Perm (Fin (freeAlphabet (surviving E) p).card) :=
  (canonicalEquiv E).subtypeEquivOfSubtype |>.trans <|
    (prefixEquiv _ p (contract_nodup _ (List.nodup_range' 1)) pn sub).trans
      (freeWordEquiv _).symm

theorem suffix_decode {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈surviving E) (w) :
    p++freeWord _ (markedFreeEquiv E p pn sub w)=(canonicalEquiv E w.val).val := by
  let A := freeAlphabet (surviving E) p
  let tail := (prefixEquiv _ p (contract_nodup _ (List.nodup_range' 1)) pn sub)
    ((canonicalEquiv E).subtypeEquivOfSubtype (p:=fun v => p <+: v.val) w)
  have h := congrArg Subtype.val ((freeWordEquiv A).apply_symm_apply tail)
  change freeWord A (markedFreeEquiv E p pn sub w) =
    ((canonicalEquiv E w.val).val).drop p.length at h
  rw [h]
  exact drop_prefix w.property

theorem free_rank {u p : Word} (hn : u.Nodup) (a : ℕ) (lo : ∀ x∈p,a≤x) :
    ((freeAlphabet u p).filter (·<a)).card=(u.filter (·<a)).length := by
  have h : (freeAlphabet u p).filter (·<a)= (u.filter (·<a)).toFinset := by
    ext x
    simp [freeAlphabet]
    grind
  rw [h,List.toFinset_card_of_nodup (hn.filter _)]

/-- Whole left-record statistic for both one- and two-prescribed-head cases.
The free permutation is the result of the explicit bijection above. -/
theorem free_record_weight {N : ℕ} (E : Finset (Fin N)) (a : ℕ) (s : Word)
    (pn : (a::s).Nodup) (sub : ∀ x∈a::s,x∈surviving E) (lo : ∀ x∈s,a≤x) (w) :
    ((positions w.val.val).filter (leftMin w.val.val)).length =
      1+(leftRecSet (markedFreeEquiv E (a::s) pn sub w)
        (((freeAlphabet (surviving E) (a::s)).filter (·<a)).card)).card := by
  have h := suffix_decode E (a::s) pn sub w
  let A := freeAlphabet (surviving E) (a::s)
  let π := markedFreeEquiv E (a::s) pn sub w
  change a::(s++freeWord A π)=(canonicalEquiv E w.val).val at h
  rw [left_record_weight h.symm,below_filter a a _ le_rfl,below_skip s _ lo,
    below_freeWord]

theorem canonical_free_size {N : ℕ} (E : Finset (Fin N)) (p : Word)
    (pn : p.Nodup) (sub : ∀ x∈p,x∈surviving E) :
    (freeAlphabet (surviving E) p).card=N+1-E.card-p.length := by
  rw [free_size (u:=surviving E) (contract_nodup _ (List.nodup_range' 1)) pn sub]
  rw [surviving,canonical_size]

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem alphabet_eq_map (N : ℕ) : alphabet N=(List.range (N+1)).map (·+1) := by
  simp [alphabet,List.range'_eq_map_range,Nat.add_comm]

noncomputable def permutationWords (n : ℕ) : PermN n ≃ {w : Word // w.Perm (alphabet (n+1))} := by
  have generated (π : PermN n) : (word π).Perm (alphabet (n+1)) := by
    rw [alphabet_eq_map]; exact word_perm π
  apply Equiv.ofBijective (fun π => ⟨word π,generated π⟩)
  constructor
  · intro π σ eq
    apply Equiv.ext
    intro i
    have h : entry (word π) i.val=entry (word σ) i.val :=
      congrArg (fun (w : {w : Word // w.Perm (alphabet (n+1))}) => entry w.val i.val) eq
    rw [entry_word,entry_word] at h
    apply Fin.ext; omega
  · intro w
    have len : w.val.length=n+2 := by simpa [alphabet] using w.property.length_eq
    have hw : StandardWord w.val := by rw [StandardWord,len]; simpa [alphabet_eq_map] using w.property
    have mem (i : Fin (n+2)) : entry w.val i.val∈w.val := by
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      rw [get_entry hi]; exact List.getElem_mem hi
    let f (i : Fin (n+2)) : Fin (n+2) := ⟨entry w.val i.val-1,by have := (std_mem hw _).mp (mem i); omega⟩
    have ev (i : Fin (n+2)) : (f i).val+1=entry w.val i.val := by
      have := ((std_mem hw _).mp (mem i)).1; dsimp [f]; omega
    have fi : Function.Injective f := by
      intro i j he
      have eq := (ev i).symm.trans ((congrArg (fun (t : Fin (n+2)) => t.val+1) he).trans (ev j))
      apply Fin.ext
      have hi : i.val<w.val.length := by rw [len]; exact i.isLt
      have hj : j.val<w.val.length := by rw [len]; exact j.isLt
      exact (idx_entry (std_nodup hw) hi).symm.trans ((congrArg (List.idxOf · w.val) eq).trans (idx_entry (std_nodup hw) hj))
    let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
    refine ⟨π,Subtype.ext ?_⟩
    apply List.ext_getElem (by simp [word,len])
    intro i hi hj
    have lt : i<n+2 := by omega
    change (word π)[i]=_
    simp only [word,List.getElem_ofFn]
    exact (ev ⟨i,lt⟩).trans (get_entry hj)

noncomputable def markedWords {n : ℕ} (E : Finset (Fin (n+1))) :
    {π : PermN n // E ⊆ leftMarks π} ≃ MarkedWord E where
  toFun π := ⟨word π.val,(permutationWords n π.val).property,marks_subset.mp π.property⟩
  invFun w := ⟨(permutationWords n).symm ⟨w.val,w.property.1⟩,by
    have eq := congrArg Subtype.val ((permutationWords n).apply_symm_apply ⟨w.val,w.property.1⟩)
    change word _=w.val at eq
    apply marks_subset.mpr
    rw [eq]; exact w.property.2⟩
  left_inv π := Subtype.ext ((permutationWords n).symm_apply_apply π.val)
  right_inv w := by
    apply Subtype.ext
    have eq := congrArg Subtype.val ((permutationWords n).apply_symm_apply ⟨w.val,w.property.1⟩)
    exact eq

theorem start_entry {n : ℕ} (π : PermN n) (a : ℕ) : starts a (word π) ↔ entry (word π) 0=a := by
  generalize h : word π=w
  cases w with
  | nil => have := congrArg List.length h; simp [word] at this
  | cons x l => simp [entry]

theorem startsTwo_entry {n : ℕ} (π : PermN n) (a b : ℕ) : startsTwo a b (word π) ↔
    entry (word π) 0=a ∧ entry (word π) 1=b := by
  generalize h : word π=w
  cases w with
  | nil => have := congrArg List.length h; simp [word] at this
  | cons x xs =>
    cases xs with
    | nil => have := congrArg List.length h; simp [word] at this
    | cons y ys => simp [entry]

theorem surviving_mem {n : ℕ} {E : Finset (Fin (n+1))} {a : ℕ} :
    a∈surviving E ↔ 0<a ∧ a≤n+2 ∧ ∀ i∈E, i.val+2≠a := by
  rw [surviving,contract_mem]
  simp only [alphabet,List.mem_range',one_mul]
  constructor
  · rintro ⟨⟨j,h,rfl⟩,forb⟩
    refine ⟨by omega,by omega,?_⟩
    intro i hi
    exact (forb _ (mem_edges.mpr ⟨i,hi,rfl⟩)).symm
  · rintro ⟨lo,hi,forb⟩
    refine ⟨⟨a-1,by omega,by omega⟩,?_⟩
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_edges.mp he
    exact (forb i hi).symm

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

def leftObs {n : ℕ} (k : Option ℕ) (a : ℕ) (π : PermN n) : Prop :=
  (k=none ∨ k=some (Lstat π).1) ∧ (Lstat π).2.1=a

noncomputable def leftSlice {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) :=
  ((slice (@Lstat n) k a r).filter fun π => E ⊆ leftMarks π)

theorem leftSlice_mem {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) (π : PermN n) :
    π∈leftSlice k a r E ↔ (E ⊆ leftMarks π) ∧ leftObs k a π ∧ (Lstat π).2.2.2=r := by
  simp [leftSlice,slice,leftObs,and_assoc,and_left_comm,and_comm]

private def RunsFiberCounts_rawEquiv {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) :
    {π // π∈leftSlice k a r E} ≃
    {v : {u : {π : PermN n // E ⊆ leftMarks π} // leftObs k a u.val} // (Lstat v.val.val).2.2.2=r} where
  toFun π := let h := (leftSlice_mem _ _ _ _ _).mp π.property
             ⟨⟨⟨π.val,h.1⟩,h.2.1⟩,h.2.2⟩
  invFun v := ⟨v.val.val.val,(leftSlice_mem _ _ _ _ _).mpr ⟨v.val.val.property,v.val.property,v.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem RunsFiberCounts_free_cutoff {n : ℕ} (E : Finset (Fin (n+1))) (a : ℕ) (s : Word)
    (sub : ∀ x∈a::s,x∈surviving E) (lo : ∀ x∈s,a≤x) :
    ((freeAlphabet (surviving E) (a::s)).filter (·<a)).card = cutoff a E := by
  have ha := surviving_mem.mp (sub a (by simp))
  rw [free_rank (u:=surviving E) (p:=a::s) (contract_nodup _ (List.nodup_range' 1)) a (by simpa using lo)]
  rw [surviving,canonical_rank E a (by omega)]
  unfold cutoff
  congr 2
  apply Finset.filter_congr
  intro i hi
  have forbid := ha.2.2 i hi
  omega

set_option maxHeartbeats 2500000 in
theorem registered_prefix_count {n : ℕ} (k : Option ℕ) (a r : ℕ) (E : Finset (Fin (n+1))) (s : Word)
    (pn : (a::s).Nodup) (sub : ∀ x∈a::s,x∈surviving E) (lo : ∀ x∈s,a≤x)
    (obs : ∀ π : {π : PermN n // E ⊆ leftMarks π}, leftObs k a π.val ↔
      (a::s) <+: (canonicalEquiv E (markedWords E π)).val) :
    (leftSlice k a r E).card = leftCount (freeSize n E (a::s).length) (cutoff a E) r := by
  let A := freeAlphabet (surviving E) (a::s)
  let lift := (markedWords E).subtypeEquiv (p:=fun π => leftObs k a π.val)
    (q:=fun w => (a::s) <+: (canonicalEquiv E w).val) obs
  let f := lift.trans (markedFreeEquiv E (a::s) pn sub)
  have ok (v : {u : {π : PermN n // E ⊆ leftMarks π} // leftObs k a u.val}) :
      (Lstat v.val.val).2.2.2 = 1+(leftRecSet (f v) (cutoff a E)).card := by
    have h := free_record_weight E a s pn sub lo (lift v)
    rw [RunsFiberCounts_free_cutoff E a s sub lo] at h
    exact h
  have normalized : (leftSlice k a r E).card = leftCount A.card (cutoff a E) r := by
    rw [←Fintype.card_coe]
    apply Fintype.card_congr
    apply (RunsFiberCounts_rawEquiv k a r E).trans
    exact f.subtypeEquiv (fun v => by rw [ok])
  rw [show A.card = freeSize n E (a::s).length from canonical_free_size E _ pn sub] at normalized
  exact normalized

theorem singleton_prefix {a : ℕ} {w : Word} : [a] <+: w ↔ starts a w := by
  constructor <;> rintro ⟨r,rfl⟩ <;> exact ⟨r,rfl⟩
theorem pair_prefix {a b : ℕ} {w : Word} : [a,b] <+: w ↔ startsTwo a b w := by
  constructor <;> rintro ⟨r,rfl⟩ <;> exact ⟨r,rfl⟩

theorem count_none {n a r : ℕ} (E : Finset (Fin (n+1))) (ha : 0<a) (hi : a≤n+2)
    (forb : ∀ i∈E, i.val+2≠a) :
    (leftSlice none a r E).card = leftCount (freeSize n E 1) (cutoff a E) r := by
  apply registered_prefix_count (s:=[]) (pn:=by simp) (lo:=by simp)
  · simpa using (surviving_mem (E:=E)).mpr ⟨ha,hi,forb⟩
  · intro π
    rw [singleton_prefix,←canonical_starts]
    change leftObs none a π.val ↔ starts a (word π.val)
    rw [start_entry]
    simp [leftObs,leftStats]

theorem leftObs_positive {n k a : ℕ} (π : PermN n) (hk : 0<k) :
    leftObs (some k) a π ↔ a<n+2-k ∧ k≤n+2 ∧ startsTwo a (n+2-k) (word π) := by
  rw [startsTwo_entry]
  rw [←positive_left_iff π hk]
  simp [leftObs,leftStats,eq_comm]

theorem count_pair {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (hkn : k≤n+2) (ha : 0<a) (ab : a<n+2-k) (forb : ∀ i∈E,i.val+2≠a)
    (unmarked : a∉edges E) (second : ∀ i∈E, i.val+2≠n+2-k) :
    (leftSlice (some k) a r E).card = leftCount (freeSize n E 2) (cutoff a E) r := by
  let b := n+2-k
  have av : a∈surviving E := surviving_mem.mpr ⟨ha,by omega,forb⟩
  have bv : b∈surviving E := surviving_mem.mpr ⟨by dsimp [b]; omega,by dsimp [b]; omega,second⟩
  apply registered_prefix_count (s:=[b]) (pn:=by simp [show a≠b by dsimp [b]; omega])
    (sub:=by simp [av,bv]) (lo:=by simp [b]; omega)
  intro π
  rw [leftObs_positive π.val hk,pair_prefix]
  have h := canonical_two E (markedWords E π) a b
  simp only [unmarked,if_false] at h
  simp only [ab,hkn,true_and]; exact h

theorem count_collapsed {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (hkn : k≤n+2) (ha : 0<a) (adj : n+2-k=a+1) (forb : ∀ i∈E,i.val+2≠a)
    (marked : a∈edges E) :
    (leftSlice (some k) a r E).card = leftCount (freeSize n E 1) (cutoff a E) r := by
  have av : a∈surviving E := surviving_mem.mpr ⟨ha,by omega,forb⟩
  apply registered_prefix_count (s:=[]) (pn:=by simp) (sub:=by simp [av]) (lo:=by simp)
  intro π
  rw [leftObs_positive π.val hk,singleton_prefix]
  have h := canonical_two E (markedWords E π) a (a+1)
  simp only [marked,if_true,true_and] at h
  simp only [adj,hkn,Nat.lt_succ_self,true_and]; exact h

end Vincular.Runs
end

section
namespace Vincular.Runs
open OMA.S_mo_290487

theorem left_nonempty_first {n a r : ℕ} {E : Finset (Fin (n+1))} {k : Option ℕ}
    (h : (leftSlice k a r E).Nonempty) : 0<a ∧ a≤n+2 ∧ ∀ i∈E,i.val+2≠a := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨marks,obs,_⟩ := (leftSlice_mem _ _ _ _ _).mp hπ
  have first : starts a (word π) := (start_entry _ _).mpr obs.2
  let w := markedWords E ⟨π,marks⟩
  have pres := (canonical_starts E w a).mp first
  exact surviving_mem.mp ((canonicalEquiv E w).property.mem_iff.mp (starts_mem pres))

theorem left_nonempty_pair {n k a r : ℕ} {E : Finset (Fin (n+1))}
    (hk : 0<k) (h : (leftSlice (some k) a r E).Nonempty) :
    a<n+2-k ∧ k≤n+2 ∧ (if a∈edges E then n+2-k=a+1 else ∀ i∈E,i.val+2≠n+2-k) := by
  obtain ⟨π,hπ⟩ := h
  obtain ⟨marks,obs,_⟩ := (leftSlice_mem _ _ _ _ _).mp hπ
  obtain ⟨ab,hk',pair⟩ := (leftObs_positive _ hk).mp obs
  refine ⟨ab,hk',?_⟩
  let w := markedWords E ⟨π,marks⟩
  have pres := (canonical_two E w a (n+2-k)).mp pair
  split_ifs at pres ⊢ with h
  · exact pres.1
  · exact (surviving_mem.mp ((canonicalEquiv E w).property.mem_iff.mp (startsTwo_mem pres).2)).2.2

theorem none_forbidden {n a r : ℕ} (E : Finset (Fin (n+1)))
    (forb : ¬∀ i∈E,i.val+2≠a) : (leftSlice none a r E).card=0 := by
  by_contra nz
  exact forb (left_nonempty_first (Finset.card_pos.mp (Nat.pos_of_ne_zero nz))).2.2

theorem some_forbidden {n k a r : ℕ} (E : Finset (Fin (n+1))) (hk : 0<k)
    (forb : ¬((∀ i∈E,i.val+2≠a) ∧ (∀ i∈E,i.val+2=n+2-k ↔ i.val+1=a))) :
    (leftSlice (some k) a r E).card=0 := by
  by_contra nz
  have ne := Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
  refine forb ⟨(left_nonempty_first ne).2.2,?_⟩
  have h := (left_nonempty_pair hk ne).2.2
  by_cases active : a∈edges E
  · simp only [active,if_true] at h
    intro i hi
    omega
  · simp only [active,if_false] at h
    intro i hi
    have miss : i.val+1≠a := fun eq => active (mem_edges.mpr ⟨i,hi,eq.symm⟩)
    simp [miss,h i hi]

end Vincular.Runs
end

section
/-! The answer to FindStat's question and its simultaneous four-statistic refinement.
The upstream definitions and encodings are due to SantaDemolisher. -/
namespace Vincular
theorem full_solution : type_of% @OMA.S_mo_290487.main := by
  classical
  apply root_of_marked_counts
  intro n k hk a r E
  by_cases valid : admissibleSlice n k a
  · cases k with
    | none =>
      obtain ⟨ha,hb⟩ := valid
      change (Runs.leftSlice none a r E).card =
        (Pins.rightSlice none a r (E.map (markFor n a).toEmbedding)).card
      by_cases hf : ∀ i∈E, i.val+2≠a
      · rw [Runs.count_none E ha hb hf,count_right_none E ha hb hf,counts_equal]
      · rw [Runs.none_forbidden E hf,no_right_none E ha hb hf]
    | some k =>
      have pos : 0<k := by by_contra! h; exact hk (by congr 1; omega)
      obtain ⟨ha,hb⟩ := valid
      change (Runs.leftSlice (some k) a r E).card =
        (Pins.rightSlice (some k) a r (E.map (markFor n a).toEmbedding)).card
      by_cases h : (∀ i∈E,i.val+2≠a) ∧ (∀ i∈E,i.val+2=n+2-k ↔ i.val+1=a)
      · obtain ⟨hf,ho⟩ := h
        rw [count_right_some pos E ha hb hf ho]
        by_cases hm : a∈Runs.edges E
        · obtain ⟨i,hi,he⟩ := Runs.mem_edges.mp hm
          have adj := (ho i hi).mpr he.symm
          rw [if_pos hm,Runs.count_collapsed E pos (by omega) ha (by omega) hf hm,counts_equal]
        · have hs : ∀ i∈E, i.val+2≠n+2-k := by
            intro i hi e
            exact hm (Runs.mem_edges.mpr ⟨i,hi,((ho i hi).mp e).symm⟩)
          rw [if_neg hm,Runs.count_pair E pos (by omega) ha hb hf hm hs,counts_equal]
      · rw [Runs.some_forbidden E pos h,no_right_some pos E ha hb h]
  · exact outside_fibers n k hk a r E valid

end Vincular
end

theorem OMA.solution : type_of% @OMA.S_mo_290487.main := Vincular.full_solution
