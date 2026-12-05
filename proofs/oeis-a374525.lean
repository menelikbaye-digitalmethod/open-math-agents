import OMAStatements.S_oeis_a374525

-- Credit: @GunungApi
-- The maximum and the lower-bound matrix were suggested at
-- https://mathoverflow.net/questions/513971. We verify the full trajectory,
-- the binary prefix acceleration, and the count of changed operations.

namespace OMA.A374525Lex

/-- Lexicographic comparison restricted to the first `b` coordinates. -/
def LexLEBefore {n : ℕ} {α : Type} [LE α] (b : ℕ) (x y : Fin n → α) : Prop :=
  ∀ i : Fin n, i.val < b → (∀ j : Fin n, j < i → x j = y j) → x i ≤ y i

/-- Lexicographic comparison on the full index set. -/
def LexLE {n : ℕ} (x y : Fin n → Fin 2) : Prop :=
  ∀ i : Fin n, (∀ j : Fin n, j < i → x j = y j) → x i ≤ y i

private theorem firstDiff {n : ℕ} {α : Type} {x y : Fin n → α}
    (h : ∃ i : Fin n, x i ≠ y i) :
    ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j < i → x j = y j := by
  classical
  let differing := (Finset.univ : Finset (Fin n)).filter fun i => x i ≠ y i
  have hex : differing.Nonempty := by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let d := differing.min' hex
  have hd : d ∈ differing := Finset.min'_mem _ _
  refine ⟨d, (Finset.mem_filter.mp hd).2, ?_⟩
  intro j hj
  by_contra hne
  have hjmem : j ∈ differing := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  exact (not_le_of_gt hj) (Finset.min'_le _ _ hjmem)

private theorem lex_antisim {n b : ℕ} {α : Type} [PartialOrder α] {x y : Fin n → α}
    (hxy : LexLEBefore b x y) (hyx : LexLEBefore b y x) :
    ∀ i : Fin n, i.val < b → x i = y i := by
  intro i hi
  by_contra hne
  obtain ⟨d, hdiff, hpre⟩ := firstDiff (x := x) (y := y) ⟨i, hne⟩
  have hdi : d ≤ i := le_of_not_gt fun hlt => hne (hpre i hlt)
  have hdb : d.val < b := lt_of_le_of_lt hdi hi
  exact hdiff (le_antisymm (hxy d hdb hpre) (hyx d hdb fun j hj => (hpre j hj).symm))

private theorem narrow {n a b : ℕ} {α : Type} [LE α] {x y : Fin n → α}
    (hle : a ≤ b) (h : LexLEBefore b x y) : LexLEBefore a x y :=
  fun i hi => h i (lt_of_lt_of_le hi hle)

def ColPrefixSorted {n : ℕ} (M : Fin n → Fin n → Fin 2) (b : ℕ) : Prop :=
  ∀ i j : Fin n, i ≤ j → LexLEBefore b (fun r => M r i) (fun r => M r j)

/-- A column sort refines earlier column-prefix blocks. A first bad comparison of
row `r` with another row would have to precede an earlier zero/one comparison in
the same block, which is impossible once row `r` participates in the column sort. -/
theorem column_refinement_preserves_row {n : ℕ} (M : Fin n → Fin n → Fin 2)
    (e : Equiv.Perm (Fin n)) (r s : Fin n)
    (hbefore : ColPrefixSorted M r.val)
    (hafter : ColPrefixSorted (fun i j => M i (e j)) (r.val + 1))
    (hrow : LexLE (M r) (M s)) :
    LexLE (fun j => M r (e j)) (fun j => M s (e j)) := by
  intro c hnewEq
  by_contra hn
  have hc : M s (e c) < M r (e c) := lt_of_not_ge hn
  obtain ⟨d, hne, holdEq⟩ := firstDiff (x := M r) (y := M s) ⟨e c, ne_of_gt hc⟩
  have hd : M r d < M s d := lt_of_le_of_ne (hrow d holdEq) hne
  have hdBefore : d ≤ e c := le_of_not_gt fun hcBefore => (ne_of_gt hc) (holdEq (e c) hcBefore)
  have hcBefore : c ≤ e.symm d := le_of_not_gt fun hdBefore => by
    apply hne
    simpa using hnewEq (e.symm d) hdBefore
  have hforward := hbefore d (e c) hdBefore
  have hback' := hafter c (e.symm d) hcBefore
  have hback : LexLEBefore (r.val + 1) (fun i => M i (e c)) (fun i => M i d) := by
    simpa using hback'
  have hsame := lex_antisim hforward (narrow (Nat.le_succ _) hback)
  have hbadOrder : M r (e c) ≤ M r d :=
    hback r (Nat.lt_succ_self _) (fun j hj => (hsame j hj).symm)
  have hsmall := (M s d).isLt
  have hnewLo : (M s (e c)).val < (M r (e c)).val := hc
  have holdLo : (M r d).val < (M s d).val := hd
  have hcontr : (M r (e c)).val ≤ (M r d).val := hbadOrder
  omega

end OMA.A374525Lex

namespace OMA.A374525Lex

abbrev BinaryMatrix (n : ℕ) := Fin n → Fin n → Fin 2

def transpose {n : ℕ} (M : BinaryMatrix n) : BinaryMatrix n := fun i j => M j i

def RowsPrefixSorted {n : ℕ} (M : BinaryMatrix n) (k : ℕ) : Prop :=
  ColPrefixSorted (transpose M) k

def LeadRows {n : ℕ} (M : BinaryMatrix n) (k : ℕ) : Prop :=
  ∀ r s : Fin n, r.val < k → r ≤ s → LexLE (M r) (M s)

def LeadCols {n : ℕ} (M : BinaryMatrix n) (k : ℕ) : Prop := LeadRows (transpose M) k

theorem lead_rows_zero {n : ℕ} (M : BinaryMatrix n) : LeadRows M 0 := by
  intro r s hr
  omega

theorem col_prefix_zero {n : ℕ} (M : BinaryMatrix n) : ColPrefixSorted M 0 := by
  intro a b hab i hi
  omega

theorem col_prefix_narrow {n p q : ℕ} {M : BinaryMatrix n} (h : ColPrefixSorted M q)
    (hpq : p ≤ q) : ColPrefixSorted M p :=
  fun i j hij => narrow hpq (h i j hij)

theorem lead_rows_of_full_sort {n : ℕ} {M : BinaryMatrix n}
    (h : RowsPrefixSorted M n) (k : ℕ) : LeadRows M k := by
  intro r s _ hrs i hi
  exact h r s hrs i i.isLt hi

theorem full_sort_of_all_but_last {n : ℕ} {M : BinaryMatrix n}
    (h : LeadRows M (n - 1)) : RowsPrefixSorted M n := by
  intro r s hrs i _ hi
  by_cases hlt : r < s
  · have hr : r.val < n - 1 := by
      have hs := s.isLt
      have hd : r.val < s.val := hlt
      omega
    exact h r s hr hrs i hi
  · obtain rfl := le_antisymm hrs (le_of_not_gt hlt)
    exact le_rfl

/-- A full column sort extends the protected row prefix by one. If it fixes the
first `q` column positions, comparisons restricted to those positions survive. -/
theorem column_step {n p q : ℕ} {M : BinaryMatrix n} (e : Equiv.Perm (Fin n))
    (rows : RowsPrefixSorted M n) (cols : ColPrefixSorted M p)
    (sorted : ColPrefixSorted (fun r s => M r (e s)) n)
    (fixed : ∀ i : Fin n, i.val < q → e i = i) :
    LeadRows (fun r s => M r (e s)) (p + 1) ∧
      RowsPrefixSorted (fun r s => M r (e s)) q := by
  constructor
  · intro r s hr hrs
    apply column_refinement_preserves_row M e r s
    · exact col_prefix_narrow cols (by omega)
    · exact col_prefix_narrow sorted (by have h := r.isLt; omega)
    · exact lead_rows_of_full_sort rows (p + 1) r s hr hrs
  · intro r s hrs i hi heq
    change M r (e i) ≤ M s (e i)
    change (∀ j : Fin n, j < i → M r (e j) = M s (e j)) at heq
    rw [fixed i hi]
    refine rows r s hrs i i.isLt ?_
    intro j hj
    have hjval : j.val < i.val := hj
    change M r j = M s j
    simpa only [fixed j (lt_trans hjval hi)] using heq j hj

end OMA.A374525Lex




namespace OMA.A374525Tuple

theorem sort_fixes_prefix {n k : ℕ} {α : Type} [LinearOrder α] (f : Fin n → α)
    (h : ∀ i j : Fin n, i.val < k → i ≤ j → f i ≤ f j)
    (i : Fin n) (hi : i.val < k) : Tuple.sort f i = i := by
  let e := Tuple.sort f
  have hsorted : Monotone (f ∘ e) := Tuple.monotone_sort f
  have htie : ∀ a b : Fin n, a < b → f (e a) = f (e b) → e a < e b :=
    ((Tuple.eq_sort_iff (f := f) (σ := Tuple.sort f)).mp rfl).2
  refine Fin.strong_induction_on (motive := fun i => i.val < k → e i = i) ?_ i hi
  intro p ih hp
  by_contra hne
  have hlt : p < e p := by
    refine lt_of_le_of_ne (le_of_not_gt ?_) (Ne.symm hne)
    intro hpast
    have hpast' : (e p).val < p.val := hpast
    have hfix := ih (e p) hpast (lt_trans hpast' hp)
    exact (ne_of_gt hpast) (e.injective hfix.symm)
  obtain ⟨j, hj⟩ := e.surjective p
  have hjlt : p < j := by
    by_contra jpast
    obtain (hjp | rfl) := lt_or_eq_of_le (le_of_not_gt jpast)
    · have hjp' : j.val < p.val := hjp
      have hfix := ih j hjp (lt_trans hjp' hp)
      exact (ne_of_lt hjp) (hfix.symm.trans hj)
    · exact hne hj
  have hfwd : f (e p) ≤ f (e j) := hsorted hjlt.le
  have hback : f p ≤ f (e p) := h p (e p) hp hlt.le
  have heq : f (e p) = f (e j) := le_antisymm hfwd (by simpa only [hj] using hback)
  have htie' := htie p j hjlt heq
  rw [hj] at htie'
  exact (not_lt_of_ge hlt.le) htie'

end OMA.A374525Tuple


namespace OMA.A374525Lex

open OMA.A374525Tuple (sort_fixes_prefix)

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)

noncomputable def rowPerm (M : BinaryMatrix n) : Equiv.Perm (Fin n) := Tuple.sort (fun i => keyOf (M i))

noncomputable def rSort (M : BinaryMatrix n) : BinaryMatrix n := fun i j => M (rowPerm keyOf M i) j

noncomputable def cSort (M : BinaryMatrix n) : BinaryMatrix n :=
  transpose (rSort keyOf (transpose M))

variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

include keyFaithful in
private theorem rSort_ordered (M : BinaryMatrix n) : RowsPrefixSorted (rSort keyOf M) n := by
  have hm := Tuple.monotone_sort (fun i => keyOf (M i))
  intro i j hij c _ hpre
  exact ((keyFaithful _ _).mpr (hm hij)) c hpre

include keyFaithful in
private theorem cSort_ordered (M : BinaryMatrix n) : ColPrefixSorted (cSort keyOf M) n :=
  rSort_ordered keyOf keyFaithful (transpose M)

include keyFaithful in
private theorem sort_perm_fixes {M : BinaryMatrix n} {p : ℕ} (h : LeadRows M p)
    (i : Fin n) (hi : i.val < p) : rowPerm keyOf M i = i := by
  exact sort_fixes_prefix (fun j => keyOf (M j))
    (fun j k hj hjk => (keyFaithful _ _).mp (h j k hj hjk)) i hi

/-- A row pass fully orders rows. The columns are still sorted on `p` initial rows,
and the first `q` columns are entirely in their final relative order. -/
def RowStage (M : BinaryMatrix n) (p q : ℕ) : Prop :=
  RowsPrefixSorted M n ∧ ColPrefixSorted M p ∧ LeadCols M q

/-- The dual information after a column pass. -/
def ColStage (M : BinaryMatrix n) (p q : ℕ) : Prop :=
  ColPrefixSorted M n ∧ LeadRows M p ∧ RowsPrefixSorted M q

include keyFaithful in
private theorem cStage_of_rStage_fixed {M : BinaryMatrix n} {p q : ℕ}
    (rows : RowsPrefixSorted M n) (cols : ColPrefixSorted M p)
    (fixed : ∀ i : Fin n, i.val < q → rowPerm keyOf (transpose M) i = i) :
    ColStage (cSort keyOf M) (p + 1) q := by
  have full := cSort_ordered keyOf keyFaithful M
  exact ⟨full, column_step (rowPerm keyOf (transpose M)) rows cols full fixed⟩

include keyFaithful in
theorem column_pass {M : BinaryMatrix n} {p q : ℕ} (h : RowStage M p q) :
    ColStage (cSort keyOf M) (p + 1) q :=
  cStage_of_rStage_fixed keyOf keyFaithful h.1 h.2.1 (sort_perm_fixes keyOf keyFaithful h.2.2)

include keyFaithful in
theorem row_pass {M : BinaryMatrix n} {p q : ℕ} (h : ColStage M p q) :
    RowStage (rSort keyOf M) p (q + 1) := by
  have dual : RowStage (transpose M) q p := ⟨h.1, h.2.2, h.2.1⟩
  obtain ⟨hrows, hcols, hlead⟩ := column_pass keyOf keyFaithful dual
  exact ⟨hrows, hlead, hcols⟩

include keyFaithful in
theorem first_row_pass (M : BinaryMatrix n) : RowStage (rSort keyOf M) 0 0 :=
  ⟨rSort_ordered keyOf keyFaithful _, col_prefix_zero _, lead_rows_zero _⟩

include keyFaithful in
private theorem sort_rows_eq_self {M : BinaryMatrix n}
    (hm : RowsPrefixSorted M n) : rSort keyOf M = M := by
  have hmono : Monotone (fun i => keyOf (M i)) := by
    intro i j hij
    exact (keyFaithful _ _).mp (lead_rows_of_full_sort hm n i j i.isLt hij)
  have hr := Tuple.sort_eq_refl_iff_monotone.mpr hmono
  funext i j
  change M (Tuple.sort (fun i => keyOf (M i)) i) j = M i j
  simp [hr]

include keyFaithful in
theorem both_passes_fixed {M : BinaryMatrix n} (hr : RowsPrefixSorted M n)
    (hc : ColPrefixSorted M n) : rSort keyOf M = M ∧ cSort keyOf M = M :=
  ⟨sort_rows_eq_self keyOf keyFaithful hr,
    congrArg transpose (sort_rows_eq_self keyOf keyFaithful hc)⟩

/-- `afterRows M k` is the state after row pass number `k+1`. -/
noncomputable def afterRows (M : BinaryMatrix n) : ℕ → BinaryMatrix n
  | 0 => rSort keyOf M
  | k + 1 => rSort keyOf (cSort keyOf (afterRows M k))

include keyFaithful in
theorem standard_row_stage (M : BinaryMatrix n) (k : ℕ) :
    RowStage (afterRows keyOf M k) k k := by
  induction k with
  | zero => exact first_row_pass keyOf keyFaithful M
  | succ k ih => exact row_pass keyOf keyFaithful (column_pass keyOf keyFaithful ih)

end OMA.A374525Lex


namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

def firstIndex (hn : 0 < n) : Fin n := ⟨0, hn⟩
private def lastIndex (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩

/-- The initial row consists of `g` zeroes, followed by ones. -/
def TopPattern (hn : 0 < n) (M : BinaryMatrix n) (g : ℕ) : Prop :=
  ∀ j : Fin n, M (firstIndex hn) j = if j.val < g then 0 else 1

private theorem top_sorted {M : BinaryMatrix n} (hn : 0 < n)
    (cols : ColPrefixSorted M n) : Monotone (M (firstIndex hn)) := by
  intro i j hij
  apply cols i j hij (firstIndex hn) hn
  intro k hk
  have hk' : k.val < 0 := hk
  omega

private theorem pattern_of_top_sorted {M : BinaryMatrix n} (hn : 0 < n)
    (hm : Monotone (M (firstIndex hn))) : ∃ g ≤ n, TopPattern hn M g := by
  let g := ((Finset.univ : Finset (Fin n)).filter fun i => M (firstIndex hn) i ≤ (0 : Fin 2)).card
  refine ⟨g, ?_, ?_⟩
  · simpa [g] using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => M (firstIndex hn) i ≤ (0 : Fin 2)))
  · intro i
    have hb : i.val < g ↔ M (firstIndex hn) i ≤ 0 :=
      Tuple.lt_card_le_iff_apply_le_of_monotone (a := (0 : Fin 2)) hm
    by_cases hlt : i.val < g
    · rw [if_pos hlt]
      exact le_antisymm (hb.mp hlt) (Fin.zero_le _)
    · rw [if_neg hlt]
      have hp := lt_of_not_ge (fun ht => hlt (hb.mpr ht))
      apply Fin.ext
      have hpval : 0 < (M (firstIndex hn) i).val := hp
      have hmax := (M (firstIndex hn) i).isLt
      omega

private theorem monotone_of_pattern {M : BinaryMatrix n} {g : ℕ} {hn : 0 < n}
    (h : TopPattern hn M g) : Monotone (M (firstIndex hn)) := by
  intro i j hij
  rw [h i, h j]
  by_cases hj : j.val < g
  · have hi : i.val < g := lt_of_le_of_lt hij hj
    simp [hi, hj]
  · simp only [if_neg hj]
    split <;> decide

include keyFaithful in
private theorem top_pattern_after_cols {M : BinaryMatrix n} {g : ℕ} {hn : 0 < n}
    (h : TopPattern hn M g) : TopPattern hn (cSort keyOf M) g := by
  let e := rowPerm keyOf (transpose M)
  have hmono : Monotone (M (firstIndex hn) ∘ e) :=
    top_sorted hn (cSort_ordered keyOf keyFaithful M)
  have hbefore : Monotone (M (firstIndex hn) ∘ Equiv.refl (Fin n)) := monotone_of_pattern h
  have heq := Tuple.unique_monotone (σ := e) (τ := Equiv.refl (Fin n)) hmono hbefore
  intro i
  change (M (firstIndex hn) ∘ e) i = _
  rw [congrFun heq i]
  exact h i

include keyFaithful in
private theorem top_pattern_after_rows {M : BinaryMatrix n} {g p : ℕ} {hn : 0 < n}
    (h : TopPattern hn M g) (hrows : LeadRows M p) (hp : 0 < p) :
    TopPattern hn (rSort keyOf M) g := by
  intro i
  change M (rowPerm keyOf M (firstIndex hn)) i = _
  rw [sort_perm_fixes keyOf keyFaithful hrows (firstIndex hn) hp]
  exact h i

include keyFaithful in
private theorem next_col_fixed {M : BinaryMatrix n} {g : ℕ} {hn : 0 < n}
    (hg : 0 < g) (hgn : g ≤ n) (hpattern : TopPattern hn M g) (hfixed : LeadCols M (g - 1)) :
    rowPerm keyOf (transpose M) ⟨g - 1, by omega⟩ = ⟨g - 1, by omega⟩ := by
  let i : Fin n := ⟨g - 1, by omega⟩
  let e := rowPerm keyOf (transpose M)
  have hzero : (cSort keyOf M) (firstIndex hn) i = 0 := by
    have hp := top_pattern_after_cols keyOf keyFaithful hpattern i
    have hi : i.val < g := by show g - 1 < g; omega
    simpa [hi] using hp
  change M (firstIndex hn) (e i) = 0 at hzero
  have hpos : (e i).val < g := by
    by_contra hnot
    have hh := hpattern (e i)
    rw [if_neg hnot, hzero] at hh
    exact (by decide : (0 : Fin 2) ≠ 1) hh
  apply Fin.ext
  by_contra hne
  have hlt : (e i).val < i.val := by
    change (e i).val < g - 1
    change (e i).val ≠ g - 1 at hne
    omega
  have he := sort_perm_fixes keyOf keyFaithful hfixed (e i) hlt
  have he' : e (e i) = e i := he
  exact hne (congrArg Fin.val (e.injective he'))

include keyFaithful in
private theorem column_pass_extra {M : BinaryMatrix n} {p q : ℕ}
    (h : RowStage M p q) (hq : q < n)
    (hextra : rowPerm keyOf (transpose M) ⟨q, hq⟩ = ⟨q, hq⟩) :
    ColStage (cSort keyOf M) (p + 1) (q + 1) := by
  apply cStage_of_rStage_fixed keyOf keyFaithful h.1 h.2.1
  intro i hi
  by_cases hb : i.val < q
  · exact sort_perm_fixes keyOf keyFaithful h.2.2 i hb
  · have heq : i = ⟨q, hq⟩ := Fin.ext (by change i.val = q; omega)
    rw [heq]
    exact hextra

include keyFaithful in
private theorem duplex_step {M : BinaryMatrix n} {p q g : ℕ} {hn : 0 < n}
    (hstate : ColStage M p q) (hpat : TopPattern hn M g) (hp : 0 < p) :
    ColStage (cSort keyOf (rSort keyOf M)) (p + 1) (q + 1) ∧
      TopPattern hn (cSort keyOf (rSort keyOf M)) g :=
  ⟨column_pass keyOf keyFaithful (row_pass keyOf keyFaithful hstate),
    top_pattern_after_cols keyOf keyFaithful
      (top_pattern_after_rows keyOf keyFaithful hpat hstate.2.1 hp)⟩

end OMA.A374525Lex

namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

private noncomputable def afterCols (A : BinaryMatrix n) (k : ℕ) : BinaryMatrix n :=
  cSort keyOf (afterRows keyOf A k)

include keyFaithful in
private theorem cols_chain (A : BinaryMatrix n) {k p q : ℕ}
    (h : ColStage (afterCols keyOf A k) p q) : ∀ d : ℕ,
    ColStage (afterCols keyOf A (k + d)) (p + d) (q + d) := by
  intro d
  induction d with
  | zero => simpa only [Nat.add_zero] using h
  | succ d ih =>
    have hs := column_pass keyOf keyFaithful (row_pass keyOf keyFaithful ih)
    simp only [Nat.add_succ]
    change ColStage (cSort keyOf (rSort keyOf (afterCols keyOf A (k + d))))
      ((p + d) + 1) ((q + d) + 1)
    exact hs

include keyFaithful in
private theorem pattern_all_cols (A : BinaryMatrix n) {g : ℕ} {hn : 0 < n}
    (h : TopPattern hn (afterCols keyOf A 0) g) (k : ℕ) :
    TopPattern hn (afterCols keyOf A k) g := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have hstate := column_pass keyOf keyFaithful (standard_row_stage keyOf keyFaithful A k)
    exact (duplex_step keyOf keyFaithful hstate ih (Nat.succ_pos _)).2

include keyFaithful in
private theorem pattern_after_later_rows (A : BinaryMatrix n) {g : ℕ} {hn : 0 < n}
    (h : TopPattern hn (afterCols keyOf A 0) g) (k : ℕ) :
    TopPattern hn (afterRows keyOf A (k + 1)) g := by
  have hstate := column_pass keyOf keyFaithful (standard_row_stage keyOf keyFaithful A k)
  exact top_pattern_after_rows keyOf keyFaithful (pattern_all_cols keyOf keyFaithful A h k)
    hstate.2.1 (Nat.succ_pos _)

private theorem initial_zero_column_fixes {M : BinaryMatrix n} {hn : 0 < n}
    (hpat : TopPattern hn (cSort keyOf M) 1) (hzero : M (firstIndex hn) (firstIndex hn) = 0) :
    rowPerm keyOf (transpose M) (firstIndex hn) = firstIndex hn := by
  let e := rowPerm keyOf (transpose M)
  obtain ⟨j, hj⟩ := e.surjective (firstIndex hn)
  have hval : (cSort keyOf M) (firstIndex hn) j = 0 := by
    change M (firstIndex hn) (e j) = 0
    rw [hj]
    exact hzero
  have hlt : j.val < 1 := by
    by_contra hnlt
    have hbad := hpat j
    rw [if_neg hnlt, hval] at hbad
    exact (by decide : (0 : Fin 2) ≠ 1) hbad
  have hzeroj : j = firstIndex hn := Fin.ext (by change j.val = 0; omega)
  rwa [hzeroj] at hj

include keyFaithful in
private theorem final_of_advanced_cols (A : BinaryMatrix n) {g : ℕ} (hg : 0 < g)
    (hgn : g ≤ n - 2)
    (h : ColStage (afterCols keyOf A (g - 1)) g g) :
    RowsPrefixSorted (afterRows keyOf A (n - 2)) n ∧
      ColPrefixSorted (afterRows keyOf A (n - 2)) n := by
  have hchain := cols_chain keyOf keyFaithful A h (n - 2 - g)
  have hn : 3 ≤ n := by omega
  have htime : g - 1 + (n - 2 - g) = n - 3 := by omega
  have hwidth : g + (n - 2 - g) = n - 2 := by omega
  rw [htime, hwidth] at hchain
  have hfinal := row_pass keyOf keyFaithful hchain
  have hstep : n - 3 + 1 = n - 2 := by omega
  have hcol : n - 2 + 1 = n - 1 := by omega
  rw [hcol] at hfinal
  rw [← hstep]
  exact ⟨hfinal.1, full_sort_of_all_but_last hfinal.2.2⟩

include keyFaithful in
private theorem final_after_first_cols {A : BinaryMatrix n} {k : ℕ}
    (hr : RowsPrefixSorted (afterCols keyOf A 0) n)
    (hc : ColPrefixSorted (afterCols keyOf A 0) n) :
    afterRows keyOf A (k + 1) = afterCols keyOf A 0 := by
  have hf := both_passes_fixed keyOf keyFaithful hr hc
  induction k with
  | zero => exact hf.1
  | succ k ih =>
    change rSort keyOf (cSort keyOf (afterRows keyOf A (k + 1))) = _
    rw [ih, hf.2, hf.1]

end OMA.A374525Lex

namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

private theorem one_max (v : Fin 2) : v ≤ 1 := by
  have hv := v.isLt
  change v.val ≤ 1
  omega

private theorem lex_ones_forces_equal {v : Fin n → Fin 2}
    (h : LexLE (fun _ => 1) v) : v = fun _ => 1 := by
  funext i
  by_contra hne
  obtain ⟨w, hd, hp⟩ := firstDiff (x := fun _ => (1 : Fin 2)) (y := v) ⟨i, fun he => hne he.symm⟩
  exact hd (le_antisymm (h w hp) (one_max (v w)))

private theorem first_col_ones {M : BinaryMatrix n} (hn : 0 < n)
    (hrows : RowsPrefixSorted M n) (hfirst : M (firstIndex hn) (firstIndex hn) = 1) :
    ∀ r : Fin n, M r (firstIndex hn) = 1 := by
  intro r
  have hzero : firstIndex hn ≤ r := by change 0 ≤ r.val; omega
  have hc : 1 ≤ M r (firstIndex hn) := by
    rw [← hfirst]
    apply hrows (firstIndex hn) r hzero (firstIndex hn) hn
    intro i hi
    have hzero : i.val < 0 := hi
    omega
  exact le_antisymm (one_max _) hc

include keyFaithful in
private theorem last_col_ones_after_cols {M : BinaryMatrix n} (hn : 0 < n)
    (h : ∃ col : Fin n, ∀ row : Fin n, M row col = 1) :
    ∀ row : Fin n, (cSort keyOf M) row (lastIndex hn) = 1 := by
  obtain ⟨col, hcol⟩ := h
  let e := rowPerm keyOf (transpose M)
  obtain ⟨j, hj⟩ := e.surjective col
  have hjLast : j ≤ lastIndex hn := by
    have h := j.isLt
    change j.val ≤ n - 1
    omega
  have hfull : (fun row => (cSort keyOf M) row j) = (fun _ => (1 : Fin 2)) := by
    funext row
    change M row (e j) = 1
    rw [hj]
    exact hcol row
  have hle : LexLE (fun row => (cSort keyOf M) row j) (fun row => (cSort keyOf M) row (lastIndex hn)) :=
    fun r hr => cSort_ordered keyOf keyFaithful M j (lastIndex hn) hjLast r r.isLt hr
  rw [hfull] at hle
  exact congrFun (lex_ones_forces_equal hle)

private theorem last_col_ones_after_rows {M : BinaryMatrix n} {hn : 0 < n}
    (hlast : ∀ row : Fin n, M row (lastIndex hn) = 1) :
    ∀ row : Fin n, (rSort keyOf M) row (lastIndex hn) = 1 := by
  intro row
  exact hlast (rowPerm keyOf M row)

include keyFaithful in
private theorem last_col_ones_induct (A : BinaryMatrix n) {hn : 0 < n}
    (hfirst : ∃ col : Fin n, ∀ row : Fin n, (afterRows keyOf A 0) row col = 1) (k : ℕ) :
    ∀ row : Fin n, (afterRows keyOf A (k + 1)) row (lastIndex hn) = 1 := by
  induction k with
  | zero => exact last_col_ones_after_rows keyOf (last_col_ones_after_cols keyOf keyFaithful hn hfirst)
  | succ k ih =>
    exact last_col_ones_after_rows keyOf
      (last_col_ones_after_cols keyOf keyFaithful hn ⟨lastIndex hn, ih⟩)

private def secondLast (hn : 2 ≤ n) : Fin n := ⟨n - 2, by omega⟩

private theorem full_cols_of_last_pair {M : BinaryMatrix n} (hn : 2 ≤ n)
    (hlead : LeadCols M (n - 2))
    (hpair : LexLE (fun r => M r (secondLast hn)) (fun r => M r (lastIndex (by omega)))) :
    ColPrefixSorted M n := by
  intro i j hij r _ hr
  by_cases hi : i.val < n - 2
  · exact hlead i j hi hij r hr
  by_cases hEq : i = j
  · subst j
    exact le_rfl
  have hfin : i < j := lt_of_le_of_ne hij hEq
  have hlt : i.val < j.val := hfin
  have hb := j.isLt
  have hi2 : i = secondLast hn := Fin.ext (by change i.val = n - 2; omega)
  have hj1 : j = lastIndex (by omega) := Fin.ext (by change j.val = n - 1; omega)
  change M r i ≤ M r j
  change (∀ a : Fin n, a < r → M a i = M a j) at hr
  rw [hi2, hj1] at hr ⊢
  exact hpair r hr

private theorem lex_of_first_less {u v : Fin n → Fin 2} (hn : 0 < n)
    (h : u (firstIndex hn) < v (firstIndex hn)) : LexLE u v := by
  intro r hr
  by_cases hzero : r = firstIndex hn
  · subst r
    exact h.le
  · have hlt : firstIndex hn < r := by
      change 0 < r.val
      by_contra hnlt
      apply hzero
      exact Fin.ext (by change r.val = 0; omega)
    exact False.elim (h.ne (hr (firstIndex hn) hlt))

include keyFaithful in
private theorem final_of_first_row_ones (A : BinaryMatrix n) (hn : 3 ≤ n)
    (h : TopPattern (by omega) (afterCols keyOf A 0) 0) :
    afterRows keyOf A (n - 2) = afterCols keyOf A 0 := by
  have hstage := column_pass keyOf keyFaithful (standard_row_stage keyOf keyFaithful A 0)
  have htop : (afterCols keyOf A 0) (firstIndex (by omega)) = fun _ => 1 := by
    funext j
    simpa using h j
  have hrow : ∀ i : Fin n, (afterCols keyOf A 0) i = fun _ => 1 := by
    intro i
    have hi : firstIndex (show 0 < n by omega) ≤ i := by change 0 ≤ i.val; omega
    apply lex_ones_forces_equal
    have hlead : LexLE ((afterCols keyOf A 0) (firstIndex (show 0 < n by omega)))
        ((afterCols keyOf A 0) i) :=
      hstage.2.1 (firstIndex (show 0 < n by omega)) i (by change 0 < 1; decide) hi
    rw [htop] at hlead
    exact hlead
  have hrows : RowsPrefixSorted (afterCols keyOf A 0) n := by
    intro i j _ c _ _
    change (afterCols keyOf A 0) i c ≤ (afterCols keyOf A 0) j c
    rw [hrow i, hrow j]
  have htime : n - 2 = n - 3 + 1 := by omega
  rw [htime]
  exact final_after_first_cols keyOf keyFaithful hrows hstage.1

end OMA.A374525Lex

namespace OMA.A374525Lex

variable {n : ℕ}
variable (keyOf : (Fin n → Fin 2) → ℕ)
variable (keyFaithful : ∀ x y, LexLE x y ↔ keyOf x ≤ keyOf y)

include keyFaithful in
private theorem final_of_first_row_zeroes (A : BinaryMatrix n) (hn : 3 ≤ n)
    (h : TopPattern (by omega) (afterCols keyOf A 0) n) :
    RowsPrefixSorted (afterRows keyOf A (n - 2)) n ∧
      ColPrefixSorted (afterRows keyOf A (n - 2)) n := by
  let first := firstIndex (show 0 < n by omega)
  let B := afterRows keyOf A 0
  let e := rowPerm keyOf (transpose B)
  have hzero : ∀ i : Fin n, B first i = 0 := by
    intro i
    obtain ⟨j, hj⟩ := e.surjective i
    have hz : (afterCols keyOf A 0) first j = 0 := by simpa [first, j.isLt] using h j
    change B first (e j) = 0 at hz
    rwa [hj] at hz
  have hpre : ColPrefixSorted B 1 := by
    intro i j _ r hr _
    have hrf : r = first := Fin.ext (by change r.val = 0; omega)
    rw [hrf]
    change B first i ≤ B first j
    rw [hzero i, hzero j]
  have hstage := standard_row_stage keyOf keyFaithful A 0
  have hbase : ColStage (afterCols keyOf A 0) 2 0 :=
    column_pass keyOf keyFaithful (show RowStage B 1 0 from ⟨hstage.1, hpre, hstage.2.2⟩)
  have hh := cols_chain keyOf keyFaithful A hbase (n - 3)
  have hwidth : 2 + (n - 3) = n - 1 := by omega
  rw [Nat.zero_add, hwidth] at hh
  have hfull := full_sort_of_all_but_last hh.2.1
  have hfixed := (both_passes_fixed keyOf keyFaithful hfull hh.1).1
  have htime : n - 2 = n - 3 + 1 := by omega
  rw [htime]
  change RowsPrefixSorted (rSort keyOf (afterCols keyOf A (n - 3))) n ∧
    ColPrefixSorted (rSort keyOf (afterCols keyOf A (n - 3))) n
  rw [hfixed]
  exact ⟨hfull, hh.1⟩

include keyFaithful in
/-- An `n × n` binary matrix is fixed by both sorts after at most `2*n-3` passes.
The index `n-2` denotes the `(n-1)`-st row pass, including the initial row pass. -/
theorem upper_tuple (A : BinaryMatrix n) (hn : 3 ≤ n) :
    rSort keyOf (afterRows keyOf A (n - 2)) = afterRows keyOf A (n - 2) ∧
      cSort keyOf (afterRows keyOf A (n - 2)) = afterRows keyOf A (n - 2) := by
  have hnpos : 0 < n := by omega
  have htime : n - 2 = n - 3 + 1 := by omega
  have hcFirst := cSort_ordered keyOf keyFaithful (afterRows keyOf A 0)
  obtain ⟨g, hgn, hpattern⟩ := pattern_of_top_sorted hnpos (top_sorted hnpos hcFirst)
  change TopPattern hnpos (afterCols keyOf A 0) g at hpattern
  have hsorted : RowsPrefixSorted (afterRows keyOf A (n - 2)) n ∧
      ColPrefixSorted (afterRows keyOf A (n - 2)) n := by
    by_cases hg0 : g = 0
    · subst g
      have hfinal := final_of_first_row_ones keyOf keyFaithful A hn hpattern
      refine ⟨(standard_row_stage keyOf keyFaithful A (n - 2)).1, ?_⟩
      rw [hfinal]
      exact hcFirst
    by_cases hgFull : g = n
    · subst g
      exact final_of_first_row_zeroes keyOf keyFaithful A hn hpattern
    by_cases hgLast : g = n - 1
    · subst g
      have hcase : TopPattern hnpos (afterRows keyOf A (n - 2)) (n - 1) := by
        rw [htime]
        exact pattern_after_later_rows keyOf keyFaithful A hpattern (n - 3)
      have hrow := standard_row_stage keyOf keyFaithful A (n - 2)
      refine ⟨hrow.1, full_cols_of_last_pair (by omega) hrow.2.2 ?_⟩
      apply lex_of_first_less hnpos
      change (afterRows keyOf A (n - 2)) (firstIndex hnpos) (secondLast (by omega)) <
        (afterRows keyOf A (n - 2)) (firstIndex hnpos) (lastIndex hnpos)
      rw [hcase, hcase]
      have hlt : n - 2 < n - 1 := by omega
      simp [secondLast, lastIndex, hlt]
    have hgpos : 0 < g := by omega
    have hgBelow : g ≤ n - 2 := by omega
    by_cases hg1 : g = 1
    · subst g
      let z := firstIndex hnpos
      let B := afterRows keyOf A 0
      by_cases hzero : B z z = 0
      · have hfixed := initial_zero_column_fixes keyOf hpattern hzero
        have h0 := standard_row_stage keyOf keyFaithful A 0
        have h1 : ColStage (afterCols keyOf A (1 - 1)) 1 1 :=
          column_pass_extra keyOf keyFaithful h0 hnpos hfixed
        exact final_of_advanced_cols keyOf keyFaithful A (by decide) hgBelow h1
      · have hone : B z z = 1 := by
          apply Fin.ext
          have hne : (B z z).val ≠ 0 := fun h => hzero (Fin.ext h)
          have hb := (B z z).isLt
          omega
        have hf : ∀ r : Fin n, B r z = 1 :=
          first_col_ones hnpos (standard_row_stage keyOf keyFaithful A 0).1 hone
        have hlast : ∀ r : Fin n, (afterRows keyOf A (n - 2)) r (lastIndex hnpos) = 1 := by
          rw [htime]
          exact last_col_ones_induct keyOf keyFaithful A ⟨z, hf⟩ (n - 3)
        have hrow := standard_row_stage keyOf keyFaithful A (n - 2)
        refine ⟨hrow.1, full_cols_of_last_pair (by omega) hrow.2.2 ?_⟩
        intro r _
        change (afterRows keyOf A (n - 2)) r (secondLast (by omega)) ≤
          (afterRows keyOf A (n - 2)) r (lastIndex hnpos)
        rw [hlast]
        exact one_max _
    · have hgtime : g - 1 = g - 2 + 1 := by omega
      have hx : TopPattern hnpos (afterRows keyOf A (g - 1)) g := by
        rw [hgtime]
        exact pattern_after_later_rows keyOf keyFaithful A hpattern (g - 2)
      have hrow := standard_row_stage keyOf keyFaithful A (g - 1)
      have hfix := next_col_fixed keyOf keyFaithful hgpos hgn hx hrow.2.2
      have hs := column_pass_extra keyOf keyFaithful hrow (by omega) hfix
      have hw : g - 1 + 1 = g := by omega
      rw [hw] at hs
      exact final_of_advanced_cols keyOf keyFaithful A hgpos hgBelow hs
  exact both_passes_fixed keyOf keyFaithful hsorted.1 hsorted.2

end OMA.A374525Lex

namespace A374525

def LexLE {n : ℕ} (x y : Fin n → Fin 2) : Prop :=
  ∀ i, (∀ j, j < i → x j = y j) → x i ≤ y i

def WordKey {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  Nat.ofDigits 2 (List.ofFn fun i => (x i : ℕ)).reverse

theorem wordKey_lt {n : ℕ} (x : Fin n → Fin 2) : WordKey x < 2 ^ n := by
  unfold WordKey
  have hb : ∀ d ∈ (List.ofFn fun i => (x i : ℕ)).reverse, d < 2 := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hd)
    exact (x i).isLt
  simpa using Nat.ofDigits_lt_base_pow_length (by decide : 1 < (2 : ℕ)) hb

theorem wordKey_succ {n : ℕ} (x : Fin (n + 1) → Fin 2) :
    WordKey x = WordKey (fun i : Fin n => x i.succ) + 2 ^ n * (x 0 : ℕ) := by
  simp only [WordKey, List.ofFn_succ, Nat.ofDigits_reverse_cons, List.length_ofFn]

theorem lexLE_succ_iff {n : ℕ} (x y : Fin (n + 1) → Fin 2) :
    LexLE x y ↔ x 0 < y 0 ∨ x 0 = y 0 ∧
      LexLE (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ) := by
  constructor
  · intro h
    have h₀ : x 0 ≤ y 0 := h 0 (fun j hj => (Fin.not_lt_zero j hj).elim)
    rcases lt_or_eq_of_le h₀ with hlt | heq
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      intro i hpre
      apply h i.succ
      intro j
      refine Fin.cases (fun _ => heq) (fun k hk => ?_) j
      exact hpre k (Fin.succ_lt_succ_iff.mp hk)
  · intro h i
    rcases h with hlt | ⟨heq, ht⟩
    · refine Fin.cases (fun _ => hlt.le) (fun k hpre => ?_) i
      have hk : (0 : Fin (n + 1)) < k.succ := Nat.zero_lt_succ k.val
      exact (hlt.ne (hpre 0 hk)).elim
    · refine Fin.cases (fun _ => heq.le) (fun k hpre => ?_) i
      exact ht k (fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj))

theorem bit_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  have hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by have := x.isLt; omega
  rcases hx with hx | hx
  · exact Or.inl (Fin.ext hx)
  · exact Or.inr (Fin.ext hx)

theorem lexLE_iff_wordKey_le {n : ℕ} (x y : Fin n → Fin 2) :
    LexLE x y ↔ WordKey x ≤ WordKey y := by
  induction n with
  | zero =>
    constructor
    · intro _
      simp [WordKey, Nat.ofDigits]
    · intro _ i
      exact Fin.elim0 i
  | succ n ih =>
    have hx := wordKey_lt (fun i : Fin n => x i.succ)
    have hy := wordKey_lt (fun i : Fin n => y i.succ)
    rw [lexLE_succ_iff, wordKey_succ, wordKey_succ,
      ih (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)]
    rcases bit_eq_zero_or_one (x 0) with hx₀ | hx₀ <;>
      rcases bit_eq_zero_or_one (y 0) with hy₀ | hy₀
    · simp [hx₀, hy₀]
    · have hlt : (0 : Fin 2) < 1 := by decide
      simp [hx₀, hy₀, hlt] <;> omega
    · have hnlt : ¬ (1 : Fin 2) < 0 := by decide
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp [hx₀, hy₀, hnlt, hne] <;> omega
    · simp [hx₀, hy₀]

theorem lexLE_of_first_less {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n}
    (hpre : ∀ j < i, x j = y j) (hlt : x i < y i) : LexLE x y := by
  intro j hj
  rcases lt_trichotomy j i with hji | rfl | hij
  · exact (hpre j hji).le
  · exact hlt.le
  · exact (hlt.ne (hj i hij)).elim

theorem wordKey_lt_of_first_less {n : ℕ} {x y : Fin n → Fin 2} {i : Fin n}
    (hpre : ∀ j < i, x j = y j) (hlt : x i < y i) : WordKey x < WordKey y := by
  have hnot : ¬ LexLE y x := fun h => hlt.not_ge (h i (fun j hj => (hpre j hj).symm))
  exact lt_of_not_ge fun h => hnot ((lexLE_iff_wordKey_le y x).mpr h)

theorem wordKey_injective (n : ℕ) : Function.Injective (@WordKey n) := by
  classical
  intro x y h
  by_contra hxy
  have he : ∃ i, x i ≠ y i := by
    by_contra he
    apply hxy
    funext i
    by_contra hi
    exact he ⟨i, hi⟩
  have hnat : ∃ j : ℕ, ∃ hj : j < n, x ⟨j, hj⟩ ≠ y ⟨j, hj⟩ := by
    obtain ⟨i, hi⟩ := he
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨hi, hdiff⟩ := Nat.find_spec hnat
  let i : Fin n := ⟨Nat.find hnat, hi⟩
  have hpre (j : Fin n) (hj : j < i) : x j = y j := by
    by_contra hneq
    exact (Nat.find_min hnat hj) ⟨j.isLt, hneq⟩
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · exact (wordKey_lt_of_first_less hpre hlt).ne h
  · exact (wordKey_lt_of_first_less (fun j hj => (hpre j hj).symm) hgt).ne h.symm

end A374525

namespace OMA.A374525Transpose

universe u

private theorem mapM_pop_ofFn {α : Type u} {n : Nat}
    (cols : Fin n → List α) (row : Fin n → α) :
    ((List.ofFn cols).mapM (m := StateM (List α)) List.transpose.pop) (List.ofFn row) =
      (List.ofFn (fun j => row j :: cols j), []) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.mapM_nil]
    rfl
  | succ n ih =>
    simp only [List.ofFn_succ, List.mapM_cons]
    change ((fun out : List (List α) × List α => ((row 0 :: cols 0) :: out.1, out.2))
      (((List.ofFn fun i : Fin n => cols i.succ).mapM (m := StateM (List α)) List.transpose.pop)
        (List.ofFn fun i : Fin n => row i.succ))) = _
    rw [ih]

private theorem go_empty {α : Type u} (row : List α) :
    List.transpose.go row #[] = (row.map fun a => [a]).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_empty]
  change row.foldl (fun acc a => acc.push [a]) #[] = _
  rw [List.foldl_push_eq_append, Array.empty_append]

private theorem go_ofFn {α : Type u} {n : Nat}
    (row : Fin n → α) (cols : Fin n → List α) :
    List.transpose.go (List.ofFn row) (List.ofFn cols).toArray =
      (List.ofFn fun j => row j :: cols j).toArray := by
  unfold List.transpose.go
  rw [Array.mapM_eq_mapM_toList, List.toList_toArray]
  change (let (ys, rest) := ((List.ofFn cols).mapM (m := StateM (List α)) List.transpose.pop) (List.ofFn row)
    rest.foldl (fun (acc : Array (List α)) a => acc.push [a]) ys.toArray) = _
  rw [mapM_pop_ofFn]
  rfl

private theorem fold_ofFn {α : Type u} {n : Nat} (m : Nat) (f : Fin (m + 1) → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).foldr List.transpose.go #[] =
      (List.ofFn fun j => List.ofFn fun i => f i j).toArray := by
  induction m with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_zero, List.foldr_cons, List.foldr_nil, go_empty]
    simp [Function.comp_def]
  | succ m ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun i => f i.succ), go_ofFn]
    simp only [List.ofFn_succ]

/-- The list transpose of a square matrix agrees with exchanging its finite indices. -/
theorem transpose_ofFn_square {α : Type u} {n : Nat} (f : Fin n → Fin n → α) :
    (List.ofFn fun i => List.ofFn (f i)).transpose =
      List.ofFn (fun j => List.ofFn fun i => f i j) := by
  cases n with
  | zero => simp [List.transpose]
  | succ n =>
    unfold List.transpose
    rw [fold_ofFn, List.toList_toArray]

end OMA.A374525Transpose

namespace OMA.A374525SortBridge

open OMA.S_oeis_a374525 (toRows key sortRows sortCols)
open A374525 (WordKey wordKey_injective)

/-- An increasing row permutation yields the same list as official insertion sort. -/
theorem sortRows_toRows_of_monotone {n : ℕ} (M : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone (fun i => WordKey (M (σ i)))) :
    sortRows (toRows M) = toRows (M ∘ σ) := by
  let r : List ℕ → List ℕ → Prop := fun a b => key a ≤ key b
  let row : Fin n → List ℕ := fun i => List.ofFn fun j => (M i j : ℕ)
  let : ∀ a b, Decidable (r a b) := fun a b => inferInstanceAs (Decidable (key a ≤ key b))
  let : Std.Total r := ⟨fun a b => le_total (key a) (key b)⟩
  let : IsTrans (List ℕ) r := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  change List.insertionSort r (List.ofFn row) = List.ofFn (row ∘ σ)
  have hperm := (List.perm_insertionSort r (List.ofFn row)).trans (σ.ofFn_comp_perm row).symm
  refine List.Perm.eq_of_pairwise (le := r) ?_ (List.pairwise_insertionSort r _) ?_ hperm
  · intro a b ha hb hab hba
    have ha' : a ∈ List.ofFn row := (List.perm_insertionSort r _).mem_iff.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha'
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    have he : WordKey (M i) = WordKey (M (σ j)) := le_antisymm hab hba
    have hh := wordKey_injective n he
    change (List.ofFn fun x => (M i x : ℕ)) = List.ofFn fun x => (M (σ j) x : ℕ)
    rw [hh]
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    exact hσ (le_of_lt hij)

theorem sortRows_toRows {n : ℕ} (M : Fin n → Fin n → Fin 2) :
    sortRows (toRows M) = toRows (M ∘ Tuple.sort (fun i => WordKey (M i))) :=
  sortRows_toRows_of_monotone M _ (Tuple.monotone_sort (fun i => WordKey (M i)))

theorem transpose_toRows {n : ℕ} (M : Fin n → Fin n → Fin 2) :
    (toRows M).transpose = toRows (fun i j => M j i) :=
  OMA.A374525Transpose.transpose_ofFn_square (fun i j => (M i j : ℕ))

theorem sortCols_toRows_of_monotone {n : ℕ} (M : Fin n → Fin n → Fin 2)
    (σ : Equiv.Perm (Fin n)) (hσ : Monotone (fun j => WordKey (fun i => M i (σ j)))) :
    sortCols (toRows M) = toRows (fun i j => M i (σ j)) := by
  simpa only [sortCols, transpose_toRows, Function.comp_apply] using
    congrArg List.transpose (sortRows_toRows_of_monotone (fun j i => M i j) σ hσ)

theorem sortCols_toRows {n : ℕ} (M : Fin n → Fin n → Fin 2) :
    sortCols (toRows M) = toRows (fun i j => M i (Tuple.sort (fun c => WordKey (fun r => M r c)) j)) :=
  sortCols_toRows_of_monotone M _ (Tuple.monotone_sort (fun j => WordKey (fun i => M i j)))

end OMA.A374525SortBridge

namespace A374525

def zeroCell (n row col : ℕ) : Prop :=
  (row = 0 ∧ (col = 0 ∨ col = 2)) ∨
  (1 ≤ row ∧ row + 2 < n ∧ (col = row + 1 ∨ col = row + 2)) ∨
  (row + 2 = n ∧ col + 1 = n) ∨
  (row + 1 = n ∧ col = 1)

instance zeroCellDecidable (n row col : ℕ) : Decidable (zeroCell n row col) := by
  unfold zeroCell
  infer_instance

def witness (n : ℕ) (row col : Fin n) : Fin 2 :=
  if zeroCell n row.val col.val then 0 else 1

theorem witness_eq_zero {n : ℕ} (row col : Fin n) :
    witness n row col = 0 ↔ zeroCell n row.val col.val := by
  unfold witness
  by_cases h : zeroCell n row.val col.val <;> simp [h]

theorem witness_eq_one {n : ℕ} (row col : Fin n) :
    witness n row col = 1 ↔ ¬ zeroCell n row.val col.val := by
  unfold witness
  by_cases h : zeroCell n row.val col.val <;> simp [h]

def rowLabel (n k i : ℕ) : ℕ :=
  if i < k then i else if i = k then n - 1 else i - 1

def rowIndex (n k i : ℕ) : ℕ :=
  if i < k then i else if i + 1 = n then k else i + 1

def rowPerm {n k : ℕ} (hk : k < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨rowLabel n k i, by
    have hi := i.isLt
    unfold rowLabel
    split_ifs <;> omega⟩
  invFun i := ⟨rowIndex n k i, by
    have hi := i.isLt
    unfold rowIndex
    split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change rowIndex n k (rowLabel n k i.val) = i.val
    unfold rowIndex rowLabel
    split_ifs <;> omega
  right_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change rowLabel n k (rowIndex n k i.val) = i.val
    unfold rowIndex rowLabel
    split_ifs <;> omega

@[simp]
theorem rowPerm_val {n k : ℕ} (hk : k < n) (i : Fin n) :
    (rowPerm hk i : ℕ) = rowLabel n k i.val := rfl

theorem rowPerm_last {n : ℕ} (hk : n - 1 < n) : rowPerm hk = Equiv.refl (Fin n) := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hi := i.isLt
  change rowLabel n (n - 1) i.val = i.val
  unfold rowLabel
  split_ifs <;> omega

def colLabel (k i : ℕ) : ℕ :=
  if i = 0 then 2
  else if i = 1 then 0
  else if i ≤ k then i + 1
  else if i = k + 1 then 1
  else i

def colIndex (k i : ℕ) : ℕ :=
  if i = 0 then 1
  else if i = 1 then k + 1
  else if i = 2 then 0
  else if i ≤ k + 1 then i - 1
  else i

def colPerm {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) : Equiv.Perm (Fin n) where
  toFun i := ⟨colLabel k i, by
    have hi := i.isLt
    unfold colLabel
    split_ifs <;> omega⟩
  invFun i := ⟨colIndex k i, by
    have hi := i.isLt
    unfold colIndex
    split_ifs <;> omega⟩
  left_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change colIndex k (colLabel k i.val) = i.val
    by_cases h₀ : i.val = 0
    · simp [colIndex, colLabel, h₀]
    by_cases h₁ : i.val = 1
    · simp [colIndex, colLabel, h₁]
    by_cases hₖ : i.val ≤ k
    · have hlt : i.val + 1 ≤ k + 1 := by omega
      have hd₀ : i.val + 1 ≠ 0 := by omega
      have hd₁ : i.val + 1 ≠ 1 := by omega
      have hd₂ : i.val + 1 ≠ 2 := by omega
      simp [colIndex, colLabel, h₀, h₁, hₖ, hd₀, hd₁, hd₂, hlt]
    by_cases hs : i.val = k + 1
    · have hd₀ : k + 1 ≠ 0 := by omega
      have hd₁ : k + 1 ≠ 1 := by omega
      have hdₖ : ¬ k + 1 ≤ k := by omega
      have hk₀ : k ≠ 0 := by omega
      simp [colIndex, colLabel, hs, hk₀, hdₖ]
    · have hlt : ¬ i.val ≤ k + 1 := by omega
      have h₂ : i.val ≠ 2 := by omega
      simp [colIndex, colLabel, h₀, h₁, h₂, hₖ, hs, hlt]
  right_inv i := by
    have hi := i.isLt
    apply Fin.ext
    change colLabel k (colIndex k i.val) = i.val
    by_cases h₀ : i.val = 0
    · simp [colIndex, colLabel, h₀]
    by_cases h₁ : i.val = 1
    · have hd₀ : k + 1 ≠ 0 := by omega
      have hd₁ : k + 1 ≠ 1 := by omega
      have hdₖ : ¬ k + 1 ≤ k := by omega
      have hk₀ : k ≠ 0 := by omega
      simp [colIndex, colLabel, h₁, hk₀, hdₖ]
    by_cases h₂ : i.val = 2
    · simp [colIndex, colLabel, h₂]
    by_cases hₖ : i.val ≤ k + 1
    · have hd₀ : i.val - 1 ≠ 0 := by omega
      have hd₁ : i.val - 1 ≠ 1 := by omega
      have hdₖ : i.val - 1 ≤ k := by omega
      simp [colIndex, colLabel, h₀, h₁, h₂, hₖ, hd₀, hd₁, hdₖ] <;> omega
    · have hlt : ¬ i.val ≤ k := by omega
      have hs : i.val ≠ k + 1 := by omega
      simp [colIndex, colLabel, h₀, h₁, h₂, hₖ, hlt, hs]

@[simp]
theorem colPerm_val {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) (i : Fin n) :
    (colPerm hk hkn i : ℕ) = colLabel k i.val := rfl

def FirstZero {n : ℕ} (x : Fin n → Fin 2) (i : Fin n) : Prop :=
  x i = 0 ∧ ∀ j < i, x j = 1

theorem wordKey_lt_of_firstZero_lt {n : ℕ} {x y : Fin n → Fin 2} {i j : Fin n}
    (hx : FirstZero x i) (hy : FirstZero y j) (hij : i < j) : WordKey x < WordKey y := by
  apply wordKey_lt_of_first_less (i := i)
  · intro k hk
    exact (hx.2 k hk).trans (hy.2 k (lt_trans hk hij)).symm
  · rw [hx.1, hy.2 i hij]
    decide

theorem initialRows_firstZero {n : ℕ} (hn : 4 ≤ n) (p : Fin n) :
    FirstZero (fun q => witness n (rowPerm (k := 1) (by omega) p) q) p := by
  have hp := p.isLt
  constructor
  · rw [witness_eq_zero, rowPerm_val]
    unfold zeroCell rowLabel
    split_ifs <;> omega
  · intro j hj
    have hjn := j.isLt
    rw [witness_eq_one, rowPerm_val]
    unfold zeroCell rowLabel
    split_ifs <;> omega

theorem initialRows_key_strictMono {n : ℕ} (hn : 4 ≤ n) :
    StrictMono fun p : Fin n => WordKey (fun q => witness n (rowPerm (k := 1) (by omega) p) q) := by
  intro p q hpq
  exact wordKey_lt_of_firstZero_lt (initialRows_firstZero hn p) (initialRows_firstZero hn q) hpq

def nextRowZero {n : ℕ} (hn : 4 ≤ n) (p : Fin n) : Fin n :=
  ⟨if p.val ≤ 1 then 0 else p.val, by have := p.isLt; split_ifs <;> omega⟩

theorem laterRows_firstZero {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) (p : Fin n) :
    FirstZero (fun q => witness n (rowPerm (k := k + 1) (by omega) p) (colPerm hk hkn q))
      (nextRowZero hn p) := by
  have hp := p.isLt
  constructor
  · rw [witness_eq_zero, rowPerm_val, colPerm_val]
    unfold zeroCell rowLabel colLabel nextRowZero
    dsimp only
    split_ifs <;> omega
  · intro j hj
    have hjn := j.isLt
    change j.val < (nextRowZero hn p).val at hj
    by_cases hp₀ : p.val ≤ 1
    · simp [nextRowZero, hp₀] at hj
    have hj' : j.val < p.val := by simpa [nextRowZero, hp₀] using hj
    rw [witness_eq_one, rowPerm_val, colPerm_val]
    unfold zeroCell
    intro hz
    unfold rowLabel colLabel at hz
    split_ifs at hz <;>
      (rcases hz with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega)

theorem laterRows_key_strictMono {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) :
    StrictMono fun p : Fin n =>
      WordKey (fun q => witness n (rowPerm (k := k + 1) (by omega) p) (colPerm hk hkn q)) := by
  intro p q hpq
  have hp := p.isLt
  have hq := q.isLt
  have hpq' : p.val < q.val := hpq
  by_cases hq₁ : q.val ≤ 1
  · have hp₀ : p.val = 0 := by omega
    have hq₁' : q.val = 1 := by omega
    let d : Fin n := ⟨1, by omega⟩
    apply wordKey_lt_of_first_less (i := d)
    · intro j hj
      have hj' : j.val < 1 := hj
      have hj₀ : j.val = 0 := by omega
      have h₁ : witness n (rowPerm (k := k + 1) (by omega) p) (colPerm hk hkn j) = 0 := by
        rw [witness_eq_zero, rowPerm_val, colPerm_val]
        simp [zeroCell, rowLabel, colLabel, hp₀, hj₀]
      have h₂ : witness n (rowPerm (k := k + 1) (by omega) q) (colPerm hk hkn j) = 0 := by
        rw [witness_eq_zero, rowPerm_val, colPerm_val]
        have hk₁ : 1 < k + 1 := by omega
        simp [zeroCell, rowLabel, colLabel, hq₁', hj₀, hk₁] <;> omega
      exact h₁.trans h₂.symm
    · have h₁ : witness n (rowPerm (k := k + 1) (by omega) p) (colPerm hk hkn d) = 0 := by
        rw [witness_eq_zero, rowPerm_val, colPerm_val]
        simp [zeroCell, rowLabel, colLabel, hp₀, d]
      have h₂ : witness n (rowPerm (k := k + 1) (by omega) q) (colPerm hk hkn d) = 1 := by
        rw [witness_eq_one, rowPerm_val, colPerm_val]
        have hk₁ : 1 < k + 1 := by omega
        simp [zeroCell, rowLabel, colLabel, hq₁', hk₁, d] <;> omega
      rw [h₁, h₂]
      decide
  · apply wordKey_lt_of_firstZero_lt (laterRows_firstZero hn hk hkn p) (laterRows_firstZero hn hk hkn q)
    change (nextRowZero hn p).val < (nextRowZero hn q).val
    unfold nextRowZero
    dsimp only
    split_ifs <;> omega

def colZero {n : ℕ} (k t : ℕ) (ht : t < n) (p : Fin n) : Fin n :=
  ⟨if p.val ≤ 1 then 0 else if p.val = k + 1 then t else p.val - 1, by
    have hp := p.isLt
    split_ifs <;> omega⟩

theorem witnessCols_firstZero {n k t : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) (ht : t < n) (hphase : t = k ∨ (k + 2 = n ∧ t = k + 1))
    (p : Fin n) :
    FirstZero (fun q => witness n (rowPerm ht q) (colPerm hk hkn p)) (colZero k t ht p) := by
  have hp := p.isLt
  constructor
  · rw [witness_eq_zero, rowPerm_val, colPerm_val]
    unfold zeroCell rowLabel colLabel colZero
    dsimp only
    rcases hphase with rfl | ⟨hLast, rfl⟩ <;> split_ifs <;> omega
  · intro j hj
    have hjn := j.isLt
    change j.val < (colZero k t ht p).val at hj
    by_cases hp₀ : p.val ≤ 1
    · simp [colZero, hp₀] at hj
    rw [witness_eq_one, rowPerm_val, colPerm_val]
    unfold zeroCell
    intro hz
    by_cases hpk : p.val = k + 1
    · have hkzero : k ≠ 0 := by omega
      have hjt : j.val < t := by simpa [colZero, hp₀, hpk, hkzero] using hj
      have hcol : colLabel k p.val = 1 := by
        have hn₀ : p.val ≠ 0 := by omega
        have hn₁ : p.val ≠ 1 := by omega
        have hnₖ : ¬ p.val ≤ k := by omega
        have hk₀ : k + 1 ≠ 0 := by omega
        have hk₁ : k + 1 ≠ 1 := by omega
        have hkk : ¬ k + 1 ≤ k := by omega
        simp [colLabel, hpk, hkzero, hkk]
      rw [hcol] at hz
      simp [rowLabel, hjt] at hz <;> omega
    · have hjp : j.val < p.val - 1 := by simpa [colZero, hp₀, hpk] using hj
      unfold rowLabel colLabel at hz
      rcases hphase with rfl | ⟨hLast, rfl⟩ <;> split_ifs at hz <;>
        (rcases hz with ⟨h1, h2 | h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> omega)

theorem witnessCols_key_strictMono {n k t : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (hkn : k + 2 ≤ n) (ht : t < n) (hphase : t = k ∨ (k + 2 = n ∧ t = k + 1)) :
    StrictMono fun p : Fin n => WordKey (fun q => witness n (rowPerm ht q) (colPerm hk hkn p)) := by
  intro p q hpq
  have hp := p.isLt
  have hq := q.isLt
  have hpq' : p.val < q.val := hpq
  have ht₁ : 1 ≤ t := by omega
  by_cases hq₁ : q.val ≤ 1
  · have hp₀ : p.val = 0 := by omega
    have hq₁' : q.val = 1 := by omega
    have ht₂ : t < n := ht
    let d : Fin n := ⟨if t = 1 then 2 else 1, by split_ifs <;> omega⟩
    have hd : rowLabel n t d.val = 1 := by
      unfold d rowLabel
      dsimp only
      split_ifs <;> omega
    apply wordKey_lt_of_first_less (i := d)
    · intro j hj
      have hjn := j.isLt
      have hj' : j.val < d.val := hj
      suffices hcommon : (rowLabel n t j.val = 0 ∨ rowLabel n t j.val = n - 1) by
        apply Fin.ext
        simp only [witness, colPerm_val, colLabel, hp₀, hq₁', rowPerm_val]
        have h₀ : zeroCell n (rowLabel n t j.val) 2 ↔ zeroCell n (rowLabel n t j.val) 0 := by
          unfold zeroCell
          omega
        by_cases hz : zeroCell n (rowLabel n t j.val) 2
        · simp [hz, h₀.mp hz]
        · have hnone : ¬ zeroCell n (rowLabel n t j.val) 0 := fun h => hz (h₀.mpr h)
          simp [hz, hnone]
      unfold d at hj'
      dsimp only at hj'
      unfold rowLabel
      split_ifs at * <;> omega
    · have h₁ : witness n (rowPerm ht d) (colPerm hk hkn p) = 0 := by
        rw [witness_eq_zero, rowPerm_val, colPerm_val, hd]
        simp [zeroCell, colLabel, hp₀] <;> omega
      have h₂ : witness n (rowPerm ht d) (colPerm hk hkn q) = 1 := by
        rw [witness_eq_one, rowPerm_val, colPerm_val, hd]
        simp [zeroCell, colLabel, hq₁'] <;> omega
      rw [h₁, h₂]
      decide
  · apply wordKey_lt_of_firstZero_lt
      (witnessCols_firstZero hn hk hkn ht hphase p) (witnessCols_firstZero hn hk hkn ht hphase q)
    change (colZero k t ht p).val < (colZero k t ht q).val
    unfold colZero
    dsimp only
    rcases hphase with rfl | ⟨hLast, rfl⟩ <;> split_ifs <;> omega

end A374525

namespace A374525

abbrev Bits (n : ℕ) := Fin n → Fin n → Fin 2

noncomputable def lowerSortRows {n : ℕ} (A : Bits n) : Bits n :=
  A ∘ Tuple.sort (WordKey ∘ A)

noncomputable def lowerSortCols {n : ℕ} (A : Bits n) : Bits n :=
  let perm := Tuple.sort (fun j => WordKey (fun i => A i j))
  fun i j => A i (perm j)

noncomputable def lowerIter {n : ℕ} (A : Bits n) : ℕ → Bits n
  | 0 => A
  | t + 1 => if t % 2 = 0 then lowerSortRows (lowerIter A t) else lowerSortCols (lowerIter A t)

theorem lowerSortRows_reindex {n : ℕ} (A : Bits n) (perm : Equiv.Perm (Fin n))
    (h : Monotone (WordKey ∘ A ∘ perm)) : lowerSortRows A = A ∘ perm := by
  funext i
  apply wordKey_injective n
  exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort (WordKey ∘ A)) h) i

theorem lowerSortCols_reindex {n : ℕ} (A : Bits n) (perm : Equiv.Perm (Fin n))
    (h : Monotone fun j => WordKey (fun i => A i (perm j))) :
    lowerSortCols A = fun i j => A i (perm j) := by
  let flipA : Bits n := fun i j => A j i
  have hp := lowerSortRows_reindex flipA perm h
  funext i j
  exact congrFun (congrFun hp j) i

def state {n : ℕ} (r c : Equiv.Perm (Fin n)) : Bits n := fun i j => witness n (r i) (c j)

theorem lowerSortRows_state {n : ℕ} (r r' c : Equiv.Perm (Fin n))
    (h : Monotone (WordKey ∘ state r' c)) : lowerSortRows (state r c) = state r' c := by
  let perm := r'.trans r.symm
  have hp : state r c ∘ perm = state r' c := by
    funext i j
    simp [state, perm]
  exact (lowerSortRows_reindex (state r c) perm (by simpa [Function.comp_assoc, hp] using h)).trans hp

theorem lowerSortCols_state {n : ℕ} (r c c' : Equiv.Perm (Fin n))
    (h : Monotone fun j => WordKey (fun i => state r c' i j)) :
    lowerSortCols (state r c) = state r c' := by
  let perm := c'.trans c.symm
  have hp (i j) : state r c i (perm j) = state r c' i j := by simp [state, perm]
  rw [lowerSortCols_reindex (state r c) perm (by simpa only [hp] using h)]
  funext i j
  exact hp i j

def priorCols {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : Equiv.Perm (Fin n) :=
  if h : k = 1 then Equiv.refl _ else colPerm (k := k - 1) (by omega) (by omega)

@[simp]
theorem priorCols_first {n : ℕ} (h : 1 < n) :
    priorCols (Nat.le_refl 1) h = Equiv.refl (Fin n) := by simp [priorCols]

@[simp]
theorem priorCols_succ {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    priorCols (k := k + 1) (by omega) (by omega) = colPerm hk hkn := by
  have hk₀ : k ≠ 0 := by omega
  simp [priorCols, hk₀]

def rowState {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : Bits n :=
  state (rowPerm hkn) (priorCols hk hkn)

def colState {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 2 ≤ n) : Bits n :=
  state (rowPerm (k := k) (by omega)) (colPerm hk hkn)

theorem firstLowerRows {n : ℕ} (hn : 4 ≤ n) :
    lowerSortRows (witness n) = rowState (k := 1) (by omega) (by omega) := by
  change lowerSortRows (state (Equiv.refl _) (Equiv.refl _)) = rowState _ _
  rw [rowState, priorCols_first]
  exact lowerSortRows_state _ _ _ (initialRows_key_strictMono hn).monotone

theorem lowerCols_of_rows {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    lowerSortCols (rowState hk (by omega)) = colState hk hkn := by
  unfold rowState colState
  exact lowerSortCols_state _ _ _ (witnessCols_key_strictMono hn hk hkn (by omega) (Or.inl rfl)).monotone

theorem lowerRows_of_cols {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    lowerSortRows (colState hk hkn) = rowState (k := k + 1) (by omega) (by omega) := by
  simp only [rowState, colState, priorCols_succ hk hkn]
  exact lowerSortRows_state _ _ _ (laterRows_key_strictMono hn hk hkn).monotone

theorem firstLowerRows_changed {n : ℕ} (hn : 4 ≤ n) :
    witness n ≠ rowState (k := 1) (by omega) (by omega) := by
  let i : Fin n := ⟨1, by omega⟩
  have h₀ : witness n i i = 1 := by
    rw [witness_eq_one]
    simp [zeroCell, i] <;> omega
  have h₁ : rowState (k := 1) (by omega) (by omega) i i = 0 := by
    simp only [rowState, priorCols_first, state, Equiv.refl_apply, witness_eq_zero, rowPerm_val]
    simp [rowLabel, zeroCell, i] <;> omega
  intro h
  have he := congrFun (congrFun h i) i
  rw [h₀, h₁] at he
  exact (by decide : (1 : Fin 2) ≠ 0) he

theorem lowerCols_changed {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    rowState hk (by omega) ≠ colState hk hkn := by
  let i : Fin n := ⟨k, by omega⟩
  have hp : (priorCols hk (by omega) i).val = 1 := by
    unfold priorCols
    split_ifs with h
    · simp [i, h]
    · rw [colPerm_val]
      change colLabel (k - 1) k = 1
      have hk₀ : k ≠ 0 := by omega
      have hlt : ¬ k ≤ k - 1 := by omega
      have heq : k = k - 1 + 1 := by omega
      simp only [colLabel, if_neg hk₀, if_neg h, if_neg hlt, if_pos heq]
  have hnew : (colPerm hk hkn i).val ≠ 1 := by
    rw [colPerm_val]
    unfold colLabel
    split_ifs <;> dsimp [i] at * <;> omega
  have h₀ : rowState hk (by omega) i i = 0 := by
    simp only [rowState, state, witness_eq_zero, rowPerm_val, hp]
    simp [rowLabel, zeroCell, i] <;> omega
  have h₁ : colState hk hkn i i = 1 := by
    simp only [colState, state, witness_eq_one, rowPerm_val]
    have hr : rowLabel n k i.val = n - 1 := by
      simp [rowLabel, i]
    rw [hr]
    unfold zeroCell
    omega
  intro h
  have he := congrFun (congrFun h i) i
  rw [h₀, h₁] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

theorem lowerRows_changed {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    colState hk hkn ≠ rowState (k := k + 1) (by omega) (by omega) := by
  let i : Fin n := ⟨k, by omega⟩
  let j : Fin n := (colPerm hk hkn).symm ⟨1, by omega⟩
  have hp : (colPerm hk hkn j).val = 1 := by simp [j]
  have h₀ : colState hk hkn i j = 0 := by
    simp only [colState, state, witness_eq_zero, rowPerm_val, hp]
    simp [rowLabel, zeroCell, i] <;> omega
  have h₁ : rowState (k := k + 1) (by omega) (by omega) i j = 1 := by
    simp only [rowState, priorCols_succ hk hkn, state, witness_eq_one, rowPerm_val, hp]
    simp [rowLabel, zeroCell, i] <;> omega
  intro h
  have he := congrFun (congrFun h i) j
  rw [h₀, h₁] at he
  exact (by decide : (0 : Fin 2) ≠ 1) he

theorem lowerIter_atRows {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    lowerIter (witness n) (2 * k - 1) = rowState hk hkn := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk₀ : k = 0
    · subst k
      simpa [lowerIter] using firstLowerRows hn
    · have hlow : 1 ≤ k := by omega
      have hsize : k + 2 ≤ n := by omega
      have hcol : lowerIter (witness n) (2 * k) = colState hlow hsize := by
        rw [show 2 * k = (2 * k - 1) + 1 by omega, lowerIter]
        simp only [show (2 * k - 1) % 2 ≠ 0 by omega, if_false, ih hlow (by omega)]
        exact lowerCols_of_rows hn hlow hsize
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, lowerIter]
      simp only [show (2 * k) % 2 = 0 by omega, if_true, hcol]
      exact lowerRows_of_cols hn hlow hsize

theorem lowerIter_atCols {n : ℕ} (hn : 4 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hkn : k + 2 ≤ n) :
    lowerIter (witness n) (2 * k) = colState hk hkn := by
  rw [show 2 * k = (2 * k - 1) + 1 by omega, lowerIter]
  simp only [show (2 * k - 1) % 2 ≠ 0 by omega, if_false, lowerIter_atRows hn k hk (by omega)]
  exact lowerCols_of_rows hn hk hkn

theorem witness_steps_change {n : ℕ} (hn : 4 ≤ n) (t : ℕ) (ht : t < 2 * n - 3) :
    lowerIter (witness n) t ≠ lowerIter (witness n) (t + 1) := by
  rcases Nat.mod_two_eq_zero_or_one t with hre | hro
  · let k := t / 2
    have ht' : t = 2 * k := by dsimp [k]; omega
    rw [ht']
    by_cases hk : k = 0
    · have htime : 2 * k = 0 := by omega
      rw [htime]
      simpa [lowerIter, firstLowerRows hn] using firstLowerRows_changed hn
    · have hlow : 1 ≤ k := by omega
      have hsize : k + 2 ≤ n := by omega
      rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega,
          lowerIter_atCols hn k hlow hsize, lowerIter_atRows hn (k + 1) (by omega) (by omega)]
      exact lowerRows_changed hn hlow hsize
  · let k := t / 2 + 1
    have ht' : t = 2 * k - 1 := by dsimp [k]; omega
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hkn : k + 2 ≤ n := by omega
    rw [ht', show (2 * k - 1) + 1 = 2 * k by omega,
        lowerIter_atRows hn k hk (by omega), lowerIter_atCols hn k hk hkn]
    exact lowerCols_changed hn hk hkn

theorem witness_final_fixed {n : ℕ} (hn : 4 ≤ n) :
    let A := lowerIter (witness n) (2 * n - 3)
    lowerSortRows A = A ∧ lowerSortCols A = A := by
  let k := n - 2
  have hlow : 1 ≤ k := by dsimp [k]; omega
  have hkn : k + 2 = n := by dsimp [k]; omega
  have hr : 2 * n - 3 = 2 * (k + 1) - 1 := by omega
  dsimp only
  rw [hr, lowerIter_atRows hn (k + 1) (by omega) (by omega)]
  simp only [rowState, priorCols_succ hlow (by omega : k + 2 ≤ n)]
  constructor
  · exact lowerSortRows_state _ _ _ (laterRows_key_strictMono hn hlow (by omega)).monotone
  · exact lowerSortCols_state _ _ _
      (witnessCols_key_strictMono hn hlow (by omega) (by omega) (Or.inr ⟨hkn, rfl⟩)).monotone

end A374525

namespace A374525

open OMA.S_oeis_a374525

theorem lowerToRows_injective {n : ℕ} : Function.Injective (@toRows n) := by
  intro A B h
  funext i j
  unfold toRows at h
  have hi := congrFun (List.ofFn_injective h) i
  exact Fin.ext (congrFun (List.ofFn_injective hi) j)

/-- Translate the witness trajectory to the exact list-based catalogue convention. -/
theorem lowerIter_toRows {n : ℕ} (A : Bits n)
    (hr : ∀ M : Bits n, sortRows (toRows M) = toRows (lowerSortRows M))
    (hc : ∀ M : Bits n, sortCols (toRows M) = toRows (lowerSortCols M)) :
    ∀ t : ℕ, iter (toRows A) t = toRows (lowerIter A t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    by_cases ht : t % 2 = 0 <;> simp [iter, lowerIter, ih, ht, hr, hc]

def lowerWitnessThree (i j : Fin 3) : Fin 2 :=
  if i.val = 0 ∧ j.val = 1 ∨ i.val = 1 ∧ j.val ≤ 1 ∨ i.val = 2 ∧ j.val ≠ 1
  then 1 else 0

private theorem lowerTranspose_three (a b c d e f g h i : ℕ) :
    ([[a, b, c], [d, e, f], [g, h, i]] : List (List ℕ)).transpose =
      [[a, d, g], [b, e, h], [c, f, i]] := by
  let row (x y z : ℕ) (j : Fin 3) : ℕ := if j.val = 0 then x else if j.val = 1 then y else z
  let M (r j : Fin 3) : ℕ := if r.val = 0 then row a b c j else if r.val = 1 then row d e f j else row g h i j
  simpa [M, row, List.ofFn_succ] using OMA.A374525Transpose.transpose_ofFn_square M

theorem lowerWitnessThree_reaches : Reaches (toRows lowerWitnessThree) 3 := by
  let m₀ : List (List ℕ) := [[0, 1, 0], [1, 1, 0], [1, 0, 1]]
  let m₁ : List (List ℕ) := [[0, 1, 0], [1, 0, 1], [1, 1, 0]]
  let m₂ : List (List ℕ) := [[0, 0, 1], [1, 1, 0], [0, 1, 1]]
  let m₃ : List (List ℕ) := [[0, 0, 1], [0, 1, 1], [1, 1, 0]]
  have h₀ : iter (toRows lowerWitnessThree) 0 = m₀ := by
    simp [iter, toRows, lowerWitnessThree, m₀, List.ofFn_succ]
  have h₁ : iter (toRows lowerWitnessThree) 1 = m₁ := by
    change sortRows (iter (toRows lowerWitnessThree) 0) = m₁
    rw [h₀]
    simp only [sortRows, m₀, m₁, List.insertionSort_cons, List.insertionSort_nil]
    have hy : ¬ key [1, 1, 0] ≤ key [1, 0, 1] := by decide +kernel
    have hx : key [0, 1, 0] ≤ key [1, 0, 1] := by decide +kernel
    rw [List.orderedInsert_nil, List.orderedInsert_cons, if_neg hy,
      List.orderedInsert_nil, List.orderedInsert_cons, if_pos hx]
  have h₂ : iter (toRows lowerWitnessThree) 2 = m₂ := by
    change sortCols (iter (toRows lowerWitnessThree) 1) = m₂
    rw [h₁]
    simp [sortCols, lowerTranspose_three, sortRows, key, Nat.ofDigits, m₁, m₂]
  have h₃ : iter (toRows lowerWitnessThree) 3 = m₃ := by
    change sortRows (iter (toRows lowerWitnessThree) 2) = m₃
    rw [h₂]
    simp only [sortRows, m₂, m₃, List.insertionSort_cons, List.insertionSort_nil]
    have hy : ¬ key [1, 1, 0] ≤ key [0, 1, 1] := by decide +kernel
    have hx : key [0, 0, 1] ≤ key [0, 1, 1] := by decide +kernel
    rw [List.orderedInsert_nil, List.orderedInsert_cons, if_neg hy,
      List.orderedInsert_nil, List.orderedInsert_cons, if_pos hx]
  refine ⟨3, ?_, ?_⟩
  · rw [h₃]
    constructor
    · unfold sortRows
      apply List.Pairwise.insertionSort_eq
      simp [key, Nat.ofDigits, m₃]
    · simp [sortCols, lowerTranspose_three, sortRows, key, Nat.ofDigits, m₃]
  · have hfilter : (Finset.range 3).filter (fun j =>
        iter (toRows lowerWitnessThree) (j + 1) ≠ iter (toRows lowerWitnessThree) j) = Finset.range 3 := by
      apply Finset.filter_eq_self.mpr
      intro j hj
      have hj' : j < 3 := Finset.mem_range.mp hj
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · change iter (toRows lowerWitnessThree) 1 ≠ iter (toRows lowerWitnessThree) 0
        rw [h₁, h₀]
        simp [m₁, m₀]
      · change iter (toRows lowerWitnessThree) 2 ≠ iter (toRows lowerWitnessThree) 1
        rw [h₂, h₁]
        simp [m₂, m₁]
      · change iter (toRows lowerWitnessThree) 3 ≠ iter (toRows lowerWitnessThree) 2
        rw [h₃, h₂]
        simp [m₃, m₂]
    rw [hfilter, Finset.card_range]

theorem lowerWitness_reaches {n : ℕ} (hn : 4 ≤ n)
    (hr : ∀ M : Bits n, sortRows (toRows M) = toRows (lowerSortRows M))
    (hc : ∀ M : Bits n, sortCols (toRows M) = toRows (lowerSortCols M)) :
    Reaches (toRows (witness n)) (2 * n - 3) := by
  classical
  let d := 2 * n - 3
  refine ⟨d, ?_, ?_⟩
  · rw [lowerIter_toRows (witness n) hr hc d]
    unfold Stable
    rw [hr, hc]
    have hf : lowerSortRows (lowerIter (witness n) d) = lowerIter (witness n) d ∧
        lowerSortCols (lowerIter (witness n) d) = lowerIter (witness n) d := witness_final_fixed hn
    exact ⟨congrArg toRows hf.1, congrArg toRows hf.2⟩
  · have hf : ((Finset.range d).filter fun i =>
        iter (toRows (witness n)) (i + 1) ≠ iter (toRows (witness n)) i) = Finset.range d := by
      apply Finset.filter_eq_self.mpr
      intro i hi
      rw [lowerIter_toRows (witness n) hr hc (i + 1), lowerIter_toRows (witness n) hr hc i]
      intro h
      exact witness_steps_change hn i (Finset.mem_range.mp hi) (lowerToRows_injective h.symm)
    rw [hf, Finset.card_range]

theorem lower_bound {n : ℕ} (hn : 3 ≤ n)
    (hr : ∀ M : Bits n, sortRows (toRows M) = toRows (lowerSortRows M))
    (hc : ∀ M : Bits n, sortCols (toRows M) = toRows (lowerSortCols M)) :
    0 < T n (2 * n - 3) := by
  classical
  by_cases h : 4 ≤ n
  · letI : Nonempty {M : Bits n // Reaches (toRows M) (2 * n - 3)} :=
      ⟨⟨witness n, lowerWitness_reaches h hr hc⟩⟩
    exact Nat.card_pos
  · have heq : n = 3 := by omega
    subst n
    letI : Nonempty {M : Bits 3 // Reaches (toRows M) (2 * 3 - 3)} :=
      ⟨⟨lowerWitnessThree, lowerWitnessThree_reaches⟩⟩
    exact Nat.card_pos

end A374525

namespace OMA.A374525SortBridge

open A374525 (WordKey)
open OMA.A374525Lex (BinaryMatrix afterRows rSort cSort)
open OMA.S_oeis_a374525 (iter toRows sortRows sortCols Stable)

/-- The official alternating list computation agrees with the tuple computation
immediately after its `(k+1)`-st row operation. -/
theorem iter_odd_eq_toRows {n : ℕ} (M : BinaryMatrix n) (k : ℕ) :
    iter (toRows M) (2 * k + 1) = toRows (afterRows WordKey M k) := by
  induction k with
  | zero =>
    change iter (toRows M) 1 = toRows (rSort WordKey M)
    rw [iter]
    exact sortRows_toRows M
  | succ k ih =>
    have hindex : 2 * (k + 1) + 1 = ((2 * k + 1) + 1) + 1 := by omega
    have heven : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have hodd : ¬ ((2 * k + 1) % 2 = 0) := by omega
    rw [hindex, iter, if_pos heven, iter, if_neg hodd, ih,
      sortCols_toRows, sortRows_toRows]
    rfl

theorem stable_iter_of_afterRows_fixed {n : ℕ} (M : BinaryMatrix n) (k : ℕ)
    (hr : rSort WordKey (afterRows WordKey M k) = afterRows WordKey M k)
    (hc : cSort WordKey (afterRows WordKey M k) = afterRows WordKey M k) :
    Stable (iter (toRows M) (2 * k + 1)) := by
  rw [iter_odd_eq_toRows]
  exact ⟨(sortRows_toRows _).trans (congrArg toRows hr),
    (sortCols_toRows _).trans (congrArg toRows hc)⟩

end OMA.A374525SortBridge

namespace OMA.A374525ReachBridge

open OMA.S_oeis_a374525 (Stable iter Reaches T toRows)

/-- Either operation leaves a stable iterate fixed at every later time. -/
theorem iter_eq_of_stable {M : List (List ℕ)} {t u : ℕ}
    (h : Stable (iter M t)) (hu : t ≤ u) : iter M u = iter M t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  rcases h with ⟨hr, hc⟩
  clear hu
  induction d with
  | zero => rfl
  | succ d ih =>
    change iter M ((t + d) + 1) = iter M t
    rw [iter, ih]
    simp only [hr, hc, ite_self]

/-- The number of changed operations is bounded by any stable time. -/
theorem reaches_le_stable_time {M : List (List ℕ)} {k t : ℕ}
    (h : Stable (iter M t)) (hk : Reaches M k) : k ≤ t := by
  obtain ⟨u, _, hcard⟩ := hk
  rw [← hcard, ← Finset.card_range t]
  apply Finset.card_le_card
  intro i hi
  apply Finset.mem_range.mpr
  by_contra hn
  have ht : t ≤ i := Nat.le_of_not_gt hn
  have hnow := iter_eq_of_stable h ht
  have hnext := iter_eq_of_stable h (Nat.le_trans ht (Nat.le_succ i))
  exact (Finset.mem_filter.mp hi).2 (hnext.trans hnow.symm)

theorem T_zero_of_unreachable {n k : ℕ} (h : ∀ A : Fin n → Fin n → Fin 2, ¬ Reaches (toRows A) k) :
    T n k = 0 := by
  unfold T
  let : IsEmpty {A : Fin n → Fin n → Fin 2 // Reaches (toRows A) k} := ⟨fun A => h A.val A.property⟩
  exact Nat.card_of_isEmpty

end OMA.A374525ReachBridge

theorem OMA.solution : type_of% @OMA.S_oeis_a374525.main := by
  intro n hn
  refine ⟨A374525.lower_bound hn
    (fun M => OMA.A374525SortBridge.sortRows_toRows M)
    (fun M => OMA.A374525SortBridge.sortCols_toRows M), ?_⟩
  intro k hk
  apply OMA.A374525ReachBridge.T_zero_of_unreachable
  intro M hM
  have h := OMA.A374525Lex.upper_tuple A374525.WordKey
    (fun x y => A374525.lexLE_iff_wordKey_le x y) M hn
  have hstable := OMA.A374525SortBridge.stable_iter_of_afterRows_fixed M (n - 2) h.1 h.2
  have htime : 2 * (n - 2) + 1 = 2 * n - 3 := by omega
  rw [htime] at hstable
  exact (not_le_of_gt hk) (OMA.A374525ReachBridge.reaches_le_stable_time hstable hM)
