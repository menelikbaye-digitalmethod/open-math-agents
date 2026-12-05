import OMAStatements.S_oeis_a263789

/-!
# Fixed cyclic-valley counts

Assign every value of a bottom-rooted word to one of the alternating monotone buckets.
Each non-bottom extremum can be assigned to either incident bucket. Conversely, if each
bucket has at least two values, sorting the buckets produces a word with the prescribed
number of cyclic valleys. Counting the labelings with a smaller bucket bounds the error
by a polynomial factor times a strictly smaller exponential.
-/

namespace OMA.A263789

open Finset

/-- The number of changes of direction before edge `n`. -/
def rank (up : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rank up n + if up n = up (n + 1) then 0 else 1

/-- The internal valleys through edge `n`. The bottom vertex closing the cycle is separate. -/
def rises (up : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rises up n + if up n = false ∧ up (n + 1) = true then 1 else 0

theorem rank_le_next (up : ℕ → Bool) (i : ℕ) : rank up i ≤ rank up (i + 1) := by
  simp only [rank]
  omega

private theorem card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    ((range (n + 1)).filter p).card = ((range n).filter p).card + if p n then 1 else 0 := by
  rw [range_add_one]
  by_cases h : p n
  · have hn : n ∉ (range n).filter p := by simp
    simp [filter_insert, h, card_insert_of_notMem hn]
  · simp [filter_insert, h]

theorem rank_eq_card (up : ℕ → Bool) (n : ℕ) :
    rank up n = ((range n).filter (fun i => up i ≠ up (i + 1))).card := by
  induction n with
  | zero => simp [rank]
  | succ n ih =>
    rw [card_filter_range_succ, rank, ih]
    by_cases h : up n = up (n + 1) <;> simp [h]

theorem rises_eq_card (up : ℕ → Bool) (n : ℕ) :
    rises up n = ((range n).filter (fun i => up i = false ∧ up (i + 1) = true)).card := by
  induction n with
  | zero => simp [rises]
  | succ n ih => rw [card_filter_range_succ, rises, ih]

/-- An upward first edge makes odd rank equivalent to a downward current edge. -/
theorem rank_eq_two_rises (up : ℕ → Bool) (hup : up 0 = true) (n : ℕ) :
    rank up n = 2 * rises up n + if up n = true then 0 else 1 := by
  induction n with
  | zero => simp [rank, rises, hup]
  | succ n ih =>
    rw [rank, rises, ih]
    cases up n <;> cases up (n + 1) <;> simp [Nat.mul_add, Nat.add_assoc]

theorem up_iff_rank_even (up : ℕ → Bool) (hup : up 0 = true) (n : ℕ) :
    up n = true ↔ rank up n % 2 = 0 := by
  rw [rank_eq_two_rises up hup n]
  cases up n <;> simp

/-- A path through the ranks of consecutive monotone buckets is the count of direction changes
when it starts at zero, increases by at most one, and records the direction in its parity. -/
theorem rank_eq_of_parity (up : ℕ → Bool) (r : ℕ → ℕ) {n : ℕ}
    (hr0 : r 0 = 0)
    (hstep : ∀ i < n, r i ≤ r (i + 1) ∧ r (i + 1) ≤ r i + 1)
    (hpar : ∀ i ≤ n, up i = true ↔ r i % 2 = 0) :
    ∀ i ≤ n, rank up i = r i := by
  intro i hi
  induction i with
  | zero => simpa [rank] using hr0.symm
  | succ i ih =>
    have hi' : i ≤ n := by omega
    obtain ⟨hle, hle'⟩ := hstep i (by omega)
    have hp := hpar i hi'
    have hp' := hpar (i + 1) hi
    rw [rank, ih hi']
    cases ha : up i <;> cases hb : up (i + 1) <;>
      simp [ha, hb] at hp hp' ⊢ <;> omega

/-- An interior extremum can be put into either neighboring bucket. -/
def cutLabel (up : ℕ → Bool) (chooseAfter : ℕ → Bool) (i : ℕ) : ℕ :=
  if chooseAfter i then rank up (i + 1) else rank up i

theorem cutLabel_bounds (up : ℕ → Bool) (chooseAfter : ℕ → Bool) (i : ℕ) :
    rank up i ≤ cutLabel up chooseAfter i ∧ cutLabel up chooseAfter i ≤ rank up (i + 1) := by
  have h := rank_le_next up i
  unfold cutLabel
  split <;> omega

theorem turn_rank_next (up : ℕ → Bool) {i : ℕ} (hi : up i ≠ up (i + 1)) :
    rank up (i + 1) = rank up i + 1 := by simp [rank, hi]

theorem turn_choice_inj (up : ℕ → Bool) {i : ℕ} (hi : up i ≠ up (i + 1))
    {a b : ℕ → Bool} (h : cutLabel up a i = cutLabel up b i) : a i = b i := by
  have hNext := turn_rank_next up hi
  cases ha : a i <;> cases hb : b i <;> simp [cutLabel, ha, hb, hNext] at h ⊢

/-- Every label between the incident gap ranks is realized by an extremum choice. -/
theorem exists_cut_choice (up : ℕ → Bool) {i j : ℕ}
    (hlo : rank up i ≤ j) (hhi : j ≤ rank up (i + 1)) :
    j = rank up i ∨ j = rank up (i + 1) := by
  have hstep : rank up (i + 1) ≤ rank up i + 1 := by
    rw [rank]
    split <;> omega
  omega

end OMA.A263789

namespace OMA.A263789

open Finset Equiv

abbrev Word (N : ℕ) := Equiv.Perm (Fin N)
abbrev Labeling (N D : ℕ) := Fin N → Fin D

/-- Write the global minimum `0` at both ends of the word, with positive vertices in between. -/
def value {N : ℕ} (w : Word N) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ N then (w ⟨i - 1, by omega⟩).val + 1 else 0

@[simp] theorem value_pos {N : ℕ} (w : Word N) (i : Fin N) :
    value w (i.val + 1) = (w i).val + 1 := by
  simp [value, show i.val + 1 ≤ N by omega]

@[simp] theorem value_zero {N : ℕ} (w : Word N) : value w 0 = 0 := by simp [value]

@[simp] theorem value_end {N : ℕ} (w : Word N) : value w (N + 1) = 0 := by simp [value]

def up {N : ℕ} (w : Word N) (i : ℕ) : Bool :=
  decide (value w i < value w (i + 1))

theorem up_start {N : ℕ} (hN : 0 < N) (w : Word N) : up w 0 = true := by
  have h : value w 1 = (w ⟨0, hN⟩).val + 1 := value_pos w ⟨0, hN⟩
  simp [up, h]

theorem up_end {N : ℕ} (w : Word N) : up w N = false := by simp [up]

theorem up_inner {N : ℕ} (w : Word N) {i j : Fin N} (hij : j.val = i.val + 1) :
    up w (i.val + 1) = true ↔ w i < w j := by
  simp only [up, show i.val + 1 + 1 = j.val + 1 by omega, value_pos, decide_eq_true_eq,
    Fin.lt_def]
  omega

/-- Inside each bucket, reverse the value order when the bucket number is odd. -/
def subkey {N D : ℕ} (f : Labeling N D) (x : Fin N) : ℕ :=
  if (f x).val % 2 = 0 then x.val else N - 1 - x.val

def key {N D : ℕ} (f : Labeling N D) (x : Fin N) : ℕ :=
  (f x).val * N + subkey f x

private theorem subkey_lt {N D : ℕ} (f : Labeling N D) (x : Fin N) : subkey f x < N := by
  have hx := x.isLt
  unfold subkey
  split <;> omega

theorem key_lt_of_label_lt {N D : ℕ} (f : Labeling N D) {x y : Fin N}
    (h : (f x).val < (f y).val) : key f x < key f y := by
  have ht := subkey_lt f x
  have hm := Nat.mul_le_mul_right N (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hm
  unfold key
  omega

theorem label_le_of_key_lt {N D : ℕ} (f : Labeling N D) {x y : Fin N}
    (h : key f x < key f y) : (f x).val ≤ (f y).val := by
  by_contra hn
  exact (not_lt_of_ge (key_lt_of_label_lt f (Nat.lt_of_not_ge hn)).le) h

theorem key_lt_same_label {N D : ℕ} (f : Labeling N D) {x y : Fin N}
    (h : (f x).val = (f y).val) :
    key f x < key f y ↔ (if (f x).val % 2 = 0 then x < y else y < x) := by
  have hx := x.isLt
  have hy := y.isLt
  by_cases hp : (f x).val % 2 = 0
  · simp only [key, subkey, ← h, if_pos hp, Fin.lt_def]
    omega
  · simp only [key, subkey, ← h, if_neg hp, Fin.lt_def]
    omega

theorem key_injective {N D : ℕ} (f : Labeling N D) : Function.Injective (key f) := by
  intro x y h
  have hcol : (f x).val = (f y).val := by
    rcases lt_trichotomy (f x).val (f y).val with hxy | he | hyx
    · exact False.elim ((key_lt_of_label_lt f hxy).ne h)
    · exact he
    · exact False.elim ((key_lt_of_label_lt f hyx).ne h.symm)
  by_contra hxy
  rcases lt_or_gt_of_ne hxy with hx | hy
  · by_cases hp : (f x).val % 2 = 0
    · exact ((key_lt_same_label f hcol).mpr (by simp [hp, hx])).ne h
    · exact ((key_lt_same_label f hcol.symm).mpr (by simp [← hcol, hp, hx])).ne h.symm
  · by_cases hp : (f x).val % 2 = 0
    · exact ((key_lt_same_label f hcol.symm).mpr (by simp [← hcol, hp, hy])).ne h.symm
    · exact ((key_lt_same_label f hcol).mpr (by simp [hp, hy])).ne h

private def keys {N D : ℕ} (f : Labeling N D) : Finset ℕ := univ.image (key f)

private theorem keys_card {N D : ℕ} (f : Labeling N D) : (keys f).card = N := by
  rw [keys, card_image_of_injective _ (key_injective f)]
  simp

private noncomputable def keyEquiv {N D : ℕ} (f : Labeling N D) : Fin N ≃ ↥(keys f) :=
  Equiv.ofBijective (fun x => ⟨key f x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => key_injective f (congrArg Subtype.val h),
      fun y => by
        obtain ⟨x, -, hx⟩ := mem_image.mp y.property
        exact ⟨x, Subtype.ext hx⟩⟩

noncomputable def sortedWord {N D : ℕ} (f : Labeling N D) : Word N :=
  ((keys f).orderIsoOfFin (keys_card f)).toEquiv.trans (keyEquiv f).symm

private theorem key_sortedWord {N D : ℕ} (f : Labeling N D) (i : Fin N) :
    key f (sortedWord f i) = (keys f).orderEmbOfFin (keys_card f) i := by
  have h := (keyEquiv f).apply_symm_apply ((keys f).orderIsoOfFin (keys_card f) i)
  exact congrArg Subtype.val h

theorem key_ordered {N D : ℕ} (f : Labeling N D) : StrictMono (key f ∘ sortedWord f) := by
  intro i j h
  change key f (sortedWord f i) < key f (sortedWord f j)
  rw [key_sortedWord, key_sortedWord]
  exact ((keys f).orderEmbOfFin (keys_card f)).strictMono h

theorem sortedWord_unique {N D : ℕ} (f : Labeling N D) (w : Word N)
    (h : StrictMono (key f ∘ w)) : w = sortedWord f := by
  have hKey := (keys f).orderEmbOfFin_unique (keys_card f) (f := key f ∘ w)
    (fun x => mem_image.mpr ⟨w x, mem_univ _, rfl⟩) h
  apply Equiv.ext
  intro i
  apply key_injective f
  exact (congrFun hKey i).trans (key_sortedWord f i).symm

theorem strictMono_of_adjacent {N : ℕ} {α : Type*} [Preorder α] (f : Fin N → α)
    (h : ∀ i j : Fin N, j.val = i.val + 1 → f i < f j) : StrictMono f := by
  cases N with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n =>
    exact Fin.strictMono_iff_lt_succ.mpr (fun i => h i.castSucc i.succ rfl)

end OMA.A263789

namespace OMA.A263789

open Finset Equiv

def Turns {N : ℕ} (w : Word N) :=
  {i : Fin N // up w i.val ≠ up w (i.val + 1)}

def Column (N k : ℕ) :=
  {w : Word N // rises (up w) N + 1 = k}

def Encoding (N k : ℕ) :=
  Σ w : Column N k, Turns w.val → Bool

instance {N : ℕ} (w : Word N) : Fintype (Turns w) := inferInstanceAs
  (Fintype {i : Fin N // up w i.val ≠ up w (i.val + 1)})

instance {N : ℕ} (w : Word N) : DecidableEq (Turns w) := inferInstanceAs
  (DecidableEq {i : Fin N // up w i.val ≠ up w (i.val + 1)})

instance {N k : ℕ} : Fintype (Column N k) := inferInstanceAs
  (Fintype {w : Word N // rises (up w) N + 1 = k})

instance {N k : ℕ} : Fintype (Encoding N k) := inferInstanceAs
  (Fintype (Σ w : Column N k, Turns w.val → Bool))

theorem column_rank {N k : ℕ} (hN : 0 < N) (w : Column N k) :
    rank (up w.val) N + 1 = 2 * k := by
  rw [rank_eq_two_rises _ (up_start hN w.val), up_end]
  have h : rises (up w.val) N + 1 = k := w.property
  simp only [Bool.false_eq_true, if_false]
  omega

private theorem rank_nondec (u : ℕ → Bool) : Monotone (rank u) :=
  monotone_nat_of_le_succ (rank_le_next u)

def afterChoice {N : ℕ} (w : Word N) (b : Turns w → Bool) (i : ℕ) : Bool :=
  if h : i < N then
    if ht : up w i ≠ up w (i + 1) then b ⟨⟨i, h⟩, ht⟩ else false
  else false

theorem afterChoice_of_turn {N : ℕ} (w : Word N) (b : Turns w → Bool) (i : Turns w) :
    afterChoice w b i.val.val = b i := by
  rw [afterChoice, dif_pos i.val.isLt, dif_pos i.property]
  exact congrArg b (Subtype.ext (Fin.ext rfl))

noncomputable def encode {N k : ℕ} (hN : 0 < N) (a : Encoding N k) : Labeling N (2 * k) :=
  fun x =>
    let i := a.1.val.symm x
    let b := afterChoice a.1.val a.2
    ⟨cutLabel (up a.1.val) b i.val, by
      have hcut := (cutLabel_bounds (up a.1.val) b i.val).2
      have hmono := rank_nondec (up a.1.val) (show i.val + 1 ≤ N by omega)
      have htotal := column_rank hN a.1
      omega⟩

theorem encode_at {N k : ℕ} (hN : 0 < N) (a : Encoding N k) (i : Fin N) :
    (encode hN a (a.1.val i)).val =
      cutLabel (up a.1.val) (afterChoice a.1.val a.2) i.val := by simp [encode]

theorem encode_sorted {N k : ℕ} (hN : 0 < N) (a : Encoding N k) :
    a.1.val = sortedWord (encode hN a) := by
  apply sortedWord_unique
  apply strictMono_of_adjacent
  intro i j hij
  let w := a.1.val
  let b := afterChoice w a.2
  let f := encode hN a
  have hi : (f (w i)).val = cutLabel (up w) b i.val := encode_at hN a i
  have hj : (f (w j)).val = cutLabel (up w) b j.val := encode_at hN a j
  have hc₁ := (cutLabel_bounds (up w) b i.val).2
  have hc₂ := (cutLabel_bounds (up w) b j.val).1
  have hiUpper : (f (w i)).val ≤ rank (up w) (i.val + 1) := hi.trans_le hc₁
  have hjLower : rank (up w) (i.val + 1) ≤ (f (w j)).val := by
    rw [← hij, hj]
    exact hc₂
  have hc := hiUpper.trans hjLower
  change key f (w i) < key f (w j)
  rcases lt_or_eq_of_le hc with hlt | heq
  · exact key_lt_of_label_lt f hlt
  · apply (key_lt_same_label f heq).mpr
    have hr : (f (w i)).val = rank (up w) (i.val + 1) :=
      le_antisymm hiUpper (by rwa [heq])
    have hp : w i < w j ↔ (f (w i)).val % 2 = 0 :=
      (up_inner w hij).symm.trans (by rw [hr]; exact up_iff_rank_even _ (up_start hN w) _)
    by_cases hpar : (f (w i)).val % 2 = 0
    · simpa [hpar] using hp.mpr hpar
    · have hn : ¬ w i < w j := fun h => hpar (hp.mp h)
      have hne : w j ≠ w i := by
        intro h
        have he := congrArg Fin.val (w.injective h)
        omega
      simpa [hpar] using (lt_of_le_of_ne (le_of_not_gt hn) hne)

theorem encode_injective {N k : ℕ} (hN : 0 < N) :
    Function.Injective (encode (k := k) hN) := by
  intro a b hab
  rcases a with ⟨u, ub⟩
  rcases b with ⟨v, vb⟩
  have hwords := (encode_sorted hN (⟨u, ub⟩ : Encoding N k)).trans
    ((congrArg sortedWord hab).trans (encode_sorted hN ⟨v, vb⟩).symm)
  have huv : u = v := Subtype.ext hwords
  subst v
  have hbits : ub = vb := by
    funext i
    have he := congrArg (fun f : Labeling N (2*k) => (f (u.val i.val)).val) hab
    rw [encode_at hN (⟨u, ub⟩ : Encoding N k) i.val,
      encode_at hN (⟨u, vb⟩ : Encoding N k) i.val] at he
    have hchoice := turn_choice_inj (up u.val) i.property he
    simpa only [afterChoice_of_turn] using hchoice
  subst vb
  rfl

theorem turns_card {N : ℕ} (w : Word N) : Fintype.card (Turns w) = rank (up w) N := by
  let s := (range N).filter (fun i => up w i ≠ up w (i + 1))
  let e : Turns w ≃ ↥s :=
    { toFun := fun i => ⟨i.val.val, mem_filter.mpr ⟨mem_range.mpr i.val.isLt, i.property⟩⟩
      invFun := fun j =>
        ⟨⟨j.val, mem_range.mp (mem_filter.mp j.property).1⟩, (mem_filter.mp j.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, rank_eq_card]

theorem card_encoding {N k : ℕ} (hN : 0 < N) :
    Fintype.card (Encoding N k) =
      Fintype.card (Column N k) * 2 ^ (2*k - 1) := by
  classical
  change Fintype.card (Σ w : Column N k, Turns w.val → Bool) = _
  rw [Fintype.card_sigma]
  have hf : ∀ w : Column N k,
      Fintype.card (Turns w.val → Bool) = 2 ^ (2*k - 1) := by
    intro w
    have hr := column_rank hN w
    rw [Fintype.card_fun, turns_card, Fintype.card_bool,
      show rank (up w.val) N = 2*k-1 by omega]
  simp [hf]

theorem column_upper {N k : ℕ} (hN : 0 < N) :
    Fintype.card (Column N k) * 2 ^ (2*k - 1) ≤ (2*k) ^ N := by
  rw [← card_encoding hN]
  have h := Fintype.card_le_of_injective _ (encode_injective (k := k) hN)
  simpa [Labeling, Fintype.card_fun] using h

end OMA.A263789

namespace OMA.A263789

open Finset

def Good {N D : ℕ} (f : Labeling N D) : Prop :=
  ∀ c : Fin D, 2 ≤ (univ.filter (fun x => f x = c)).card

/-- Bucket number at a positive vertex, with endpoint colors added at the bottom vertex. -/
noncomputable def color {N D : ℕ} (f : Labeling N D) (i : ℕ) : ℕ :=
  if h : 0 < i ∧ i ≤ N then (f (sortedWord f ⟨i - 1, by omega⟩)).val
  else if i = 0 then 0 else D - 1

private theorem color_at {N D : ℕ} (f : Labeling N D) (i : Fin N) :
    color f (i.val + 1) = (f (sortedWord f i)).val := by
  simp [color, show i.val + 1 ≤ N by omega]

private theorem color_bound {N D : ℕ} (f : Labeling N D) (hD : 0 < D) (i : ℕ) :
    color f i < D := by
  unfold color
  split
  · exact (f _).isLt
  · split <;> omega

private theorem color_mono {N D : ℕ} (f : Labeling N D) (hD : 0 < D) :
    Monotone (color f) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  by_cases hi : 0 < i ∧ i ≤ N
  · by_cases hj : 0 < j ∧ j ≤ N
    · rw [color, dif_pos hi, color, dif_pos hj]
      apply label_le_of_key_lt
      exact key_ordered f (show (⟨i - 1, by omega⟩ : Fin N) < ⟨j - 1, by omega⟩ by
        change i - 1 < j - 1
        omega)
    · have hj' : j ≠ 0 := by omega
      have h := color_bound f hD i
      have he : color f j = D - 1 := by simp [color, hj, hj']
      rw [he]
      omega
  · by_cases hzero : i = 0
    · subst i
      simp [color]
    · have hj : ¬ (0 < j ∧ j ≤ N) := by omega
      have hj' : j ≠ 0 := by omega
      rw [color, dif_neg hi, if_neg hzero, color, dif_neg hj, if_neg hj']

private theorem two_positions {N D : ℕ} {f : Labeling N D} (hf : Good f) (a : Fin D) :
    ∃ i j : Fin N, i ≠ j ∧ color f (i.val + 1) = a.val ∧ color f (j.val + 1) = a.val := by
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < _ from hf a)
  let w := sortedWord f
  refine ⟨w.symm x, w.symm y, w.symm.injective.ne hne, ?_, ?_⟩
  · simpa [color_at, w] using congrArg Fin.val (mem_filter.mp hx).2
  · simpa [color_at, w] using congrArg Fin.val (mem_filter.mp hy).2

private theorem color_step {N D : ℕ} {f : Labeling N D} (hf : Good f)
    (hD : 0 < D) (i : ℕ) : color f (i + 1) ≤ color f i + 1 := by
  by_contra hn
  let a : Fin D := ⟨color f i + 1, by have h := color_bound f hD (i + 1); omega⟩
  obtain ⟨j, -, -, hj, -⟩ := two_positions hf a
  by_cases hle : j.val + 1 ≤ i
  · have hm := color_mono f hD hle
    dsimp [a] at hj
    omega
  · have hm := color_mono f hD (show i + 1 ≤ j.val + 1 by omega)
    dsimp [a] at hj
    omega

private theorem color_plateau {N D : ℕ} {f : Labeling N D} (hf : Good f)
    (hD : 0 < D) (i : ℕ) :
    color f i = color f (i + 1) ∨ color f (i + 1) = color f (i + 1 + 1) := by
  by_contra hn
  push Not at hn
  let a : Fin D := ⟨color f (i + 1), color_bound f hD _⟩
  obtain ⟨j, l, hjl, hj, hl⟩ := two_positions hf a
  have sole (k : Fin N) (hk : color f (k.val + 1) = a.val) : k.val = i := by
    dsimp [a] at hk
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := color_mono f hD (show k.val + 1 ≤ i by omega)
      have hi : color f i ≤ color f (i + 1) := color_mono f hD (by omega)
      omega
    · have hm := color_mono f hD (show i + 1 + 1 ≤ k.val + 1 by omega)
      have hi : color f (i + 1) ≤ color f (i + 1 + 1) := color_mono f hD (by omega)
      omega
  exact hjl (Fin.ext ((sole j hj).trans (sole l hl).symm))

private theorem color_end {N D : ℕ} {f : Labeling N D} (hf : Good f) (hD : 0 < D) :
    color f N = D - 1 := by
  obtain ⟨i, -, -, hi, -⟩ := two_positions hf ⟨D-1, by omega⟩
  have h := color_mono f hD (show i.val + 1 ≤ N by omega)
  have hmax := color_bound f hD N
  change color f (i.val + 1) = D - 1 at hi
  omega

private theorem up_same_color {N k : ℕ} {f : Labeling N (2*k)} (hf : Good f)
    (hN : 0 < N) (hk : 0 < k) {i : ℕ} (hi : i ≤ N)
    (he : color f i = color f (i + 1)) :
    up (sortedWord f) i = true ↔ color f i % 2 = 0 := by
  by_cases hzero : i = 0
  · subst i
    simp [up_start hN, color]
  by_cases hend : i = N
  · subst i
    rw [up_end, color_end hf (by omega)]
    simp
    omega
  let j : Fin N := ⟨i - 1, by omega⟩
  let l : Fin N := ⟨i, by omega⟩
  have hj : j.val + 1 = i := by dsimp [j]; omega
  have hl : l.val = j.val + 1 := by dsimp [l, j]; omega
  have hcol := he
  rw [← hj] at hcol
  rw [show j.val + 1 + 1 = l.val + 1 by omega, color_at, color_at] at hcol
  have hs : j < l := by
    change j.val < l.val
    omega
  have hkey := (key_lt_same_label f hcol).mp (key_ordered f hs)
  rw [← hj, up_inner _ hl, color_at]
  by_cases hp : (f (sortedWord f j)).val % 2 = 0
  · simp [hp]
    simpa [hp] using hkey
  · have hnot := not_lt_of_ge (show sortedWord f l ≤ sortedWord f j from (by simpa [hp] using hkey :
          sortedWord f l < sortedWord f j).le)
    simp [hp, hnot]

/-- At a bucket boundary the connecting edge can have either of the two directions. -/
noncomputable def gapLabel {N D : ℕ} (f : Labeling N D) (i : ℕ) : ℕ :=
  if up (sortedWord f) i = decide (color f i % 2 = 0) then color f i else color f (i + 1)

private theorem gap_bounds {N D : ℕ} (f : Labeling N D) (hD : 0 < D) (i : ℕ) :
    color f i ≤ gapLabel f i ∧ gapLabel f i ≤ color f (i + 1) := by
  have h : color f i ≤ color f (i + 1) := color_mono f hD (by omega)
  unfold gapLabel
  split <;> omega

private theorem gap_step {N D : ℕ} {f : Labeling N D} (hf : Good f) (hD : 0 < D) (i : ℕ) :
    gapLabel f i ≤ gapLabel f (i + 1) ∧ gapLabel f (i + 1) ≤ gapLabel f i + 1 := by
  have h₁ := gap_bounds f hD i
  have h₂ := gap_bounds f hD (i + 1)
  have h₃ := color_step hf hD i
  have h₄ := color_step hf hD (i + 1)
  rcases color_plateau hf hD i with h | h <;> omega

private theorem gap_parity {N k : ℕ} {f : Labeling N (2*k)} (hf : Good f)
    (hN : 0 < N) (hk : 0 < k) {i : ℕ} (hi : i ≤ N) :
    up (sortedWord f) i = true ↔ gapLabel f i % 2 = 0 := by
  unfold gapLabel
  by_cases h : up (sortedWord f) i = decide (color f i % 2 = 0)
  · rw [if_pos h, h, decide_eq_true_eq]
  · rw [if_neg h]
    have hne : color f i ≠ color f (i + 1) := by
      intro he
      have hp := up_same_color hf hN hk hi he
      apply h
      cases hu : up (sortedWord f) i <;> simp [hu] at hp ⊢ <;> simp [hp]
    have hs := color_step hf (by omega) i
    have hm : color f i ≤ color f (i + 1) := color_mono f (by omega) (by omega)
    have hsucc : color f (i + 1) = color f i + 1 := by omega
    rw [hsucc]
    by_cases hp : color f i % 2 = 0 <;>
      cases hu : up (sortedWord f) i <;> simp [hp, hu] at h ⊢ <;> omega

private theorem gap_rank {N k : ℕ} {f : Labeling N (2*k)} (hf : Good f)
    (hN : 0 < N) (hk : 0 < k) {i : ℕ} (hi : i ≤ N) :
    rank (up (sortedWord f)) i = gapLabel f i := by
  apply rank_eq_of_parity (n := N) _ (gapLabel f) _ _ _ i hi
  · simp [gapLabel, up_start hN, color]
  · intro j _
    exact gap_step hf (by omega) j
  · intro j hj
    exact gap_parity hf hN hk hj

theorem good_in_range {N k : ℕ} {f : Labeling N (2*k)} (hf : Good f)
    (hN : 0 < N) (hk : 0 < k) : ∃ a : Encoding N k, encode hN a = f := by
  let w := sortedWord f
  have hr := gap_rank hf hN hk (le_refl N)
  have hlast : gapLabel f N = 2*k - 1 := by
    have hc := gap_bounds f (by omega) N
    rw [color_end hf (by omega), show color f (N+1) = 2*k-1 by simp [color]] at hc
    omega
  have hcol : rises (up w) N + 1 = k := by
    change rank (up w) N = gapLabel f N at hr
    rw [rank_eq_two_rises _ (up_start hN w), up_end, hlast] at hr
    simp only [Bool.false_eq_true, if_false] at hr
    omega
  let a : Column N k := ⟨w, hcol⟩
  let b : Turns w → Bool := fun i =>
    decide ((f (w i.val)).val = rank (up w) (i.val.val + 1))
  refine ⟨⟨a, b⟩, ?_⟩
  funext x
  let i : Fin N := w.symm x
  have hxi : w i = x := w.apply_symm_apply x
  apply Fin.ext
  rw [← hxi]
  change (encode hN (⟨a, b⟩ : Encoding N k) (a.val i)).val = (f (a.val i)).val
  rw [encode_at hN (⟨a, b⟩ : Encoding N k) i]
  change cutLabel (up w) (afterChoice w b) i.val = (f (w i)).val
  have hleft := (gap_bounds f (by omega) i.val).2
  have hright := (gap_bounds f (by omega) (i.val + 1)).1
  rw [← gap_rank hf hN hk (show i.val ≤ N by omega), color_at] at hleft
  rw [← gap_rank hf hN hk (show i.val + 1 ≤ N by omega), color_at] at hright
  change rank (up w) i.val ≤ (f (w i)).val at hleft
  change (f (w i)).val ≤ rank (up w) (i.val + 1) at hright
  rcases exists_cut_choice (up w) hleft hright with hr₁ | hr₂
  · by_cases hturn : up w i.val ≠ up w (i.val + 1)
    · have hb : afterChoice w b i.val = false := by
        rw [afterChoice_of_turn w b (⟨i, hturn⟩ : Turns w)]
        have hneq : rank (up w) i.val ≠ rank (up w) (i.val + 1) := by
          rw [turn_rank_next _ hturn]
          omega
        simp [b, hr₁, hneq]
      simp [cutLabel, hb, hr₁]
    · have hs : rank (up w) (i.val + 1) = rank (up w) i.val := by simp [rank, not_ne_iff.mp hturn]
      simp [cutLabel, hr₁, hs]
  · by_cases hturn : up w i.val ≠ up w (i.val + 1)
    · have hb : afterChoice w b i.val = true := by
        rw [afterChoice_of_turn w b (⟨i, hturn⟩ : Turns w)]
        simp [b, hr₂]
      simp [cutLabel, hb, hr₂]
    · have hs : rank (up w) (i.val + 1) = rank (up w) i.val := by simp [rank, not_ne_iff.mp hturn]
      simp [cutLabel, hr₂, hs]

end OMA.A263789

namespace OMA.A263789

open Finset Equiv Fin.NatCast

def valleys {N : ℕ} (p : Equiv.Perm (Fin (N+1))) : Finset (Fin (N+1)) :=
  univ.filter fun i => p i < p (i-1) ∧ p i < p (i+1)

private def bottom {N : ℕ} (w : Word N) : Equiv.Perm (Fin (N+1)) :=
  Equiv.Perm.decomposeFin.symm (0, w)

@[simp] private theorem bottom_zero {N : ℕ} (w : Word N) : bottom w 0 = 0 := by simp [bottom]

@[simp] private theorem bottom_succ {N : ℕ} (w : Word N) (i : Fin N) :
    bottom w i.succ = (w i).succ := by simp [bottom]

private theorem cast_succ {N : ℕ} (i : Fin N) : (Nat.cast (i.val + 1) : Fin (N+1)) = i.succ := by
  apply Fin.ext
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show i.val + 1 < N+1 by omega), Fin.val_succ]

private theorem value_bottom {N : ℕ} (w : Word N) {j : ℕ} (hj : j ≤ N+1) :
    value w j = (bottom w (Nat.cast j : Fin (N+1))).val := by
  by_cases h : 0 < j ∧ j ≤ N
  · let i : Fin N := ⟨j-1, by omega⟩
    have hi : i.val + 1 = j := by dsimp [i]; omega
    rw [← hi, value_pos w i, cast_succ i, bottom_succ w i]
    rfl
  · have h' : j = 0 ∨ j = N+1 := by omega
    rcases h' with rfl | rfl
    · simp
    · simp

private theorem previous_succ {N : ℕ} (i : Fin N) : i.succ - 1 = (Nat.cast i.val : Fin (N+1)) := by
  rw [← cast_succ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

private theorem next_succ {N : ℕ} (i : Fin N) :
    i.succ + 1 = (Nat.cast (i.val + 1 + 1) : Fin (N+1)) := by
  calc
    i.succ + 1 = (Nat.cast (i.val + 1) : Fin (N+1)) + Nat.cast (1 : ℕ) := by
      rw [cast_succ i, Nat.cast_one]
    _ = _ := (Nat.cast_add (i.val + 1) (1 : ℕ)).symm

private theorem one_ne_zero {N : ℕ} (hN : 0 < N) : (1 : Fin (N+1)) ≠ 0 := by
  intro h
  have h' := congrArg Fin.val h
  change 1 % (N+1) = 0 at h'
  rw [Nat.mod_eq_of_lt (by omega)] at h'
  omega

private theorem bottom_mem_zero {N : ℕ} (hN : 0 < N) (w : Word N) :
    0 ∈ valleys (bottom w) := by
  have h1 : (1 : Fin (N+1)) ≠ 0 := one_ne_zero hN
  have h2 : (0 : Fin (N+1)) - 1 ≠ 0 := sub_ne_zero.mpr h1.symm
  have hprev := (bottom w).injective.ne h2
  have hnext := (bottom w).injective.ne h1
  simp only [bottom_zero] at hprev hnext
  simpa [valleys, pos_iff_ne_zero] using And.intro hprev hnext

private theorem bottom_mem_succ {N : ℕ} (hN : 0 < N) (w : Word N) (i : Fin N) :
    i.succ ∈ valleys (bottom w) ↔ up w i.val = false ∧ up w (i.val + 1) = true := by
  have hne : i.succ - (1 : Fin (N+1)) ≠ i.succ := by
    intro he
    have h1 : (1 : Fin (N+1)) = 0 := by
      have hh := congrArg (fun x : Fin (N+1) => x + 1) he
      simp only [sub_add_cancel] at hh
      exact add_left_cancel (show i.succ + 1 = i.succ + 0 by simpa only [add_zero] using hh.symm)
    exact one_ne_zero hN h1
  have hneq : value w i.val ≠ value w (i.val + 1) := by
    rw [value_bottom w (by omega), value_bottom w (by omega), cast_succ, ← previous_succ]
    exact fun h => hne ((bottom w).injective (Fin.ext h))
  simp only [valleys, mem_filter, mem_univ, true_and, up, decide_eq_false_iff_not,
    decide_eq_true_eq, not_lt, Fin.lt_def]
  rw [previous_succ, next_succ, ← cast_succ i]
  rw [← value_bottom w (by omega : i.val ≤ N+1),
    ← value_bottom w (by omega : i.val + 1 ≤ N+1),
    ← value_bottom w (by omega : i.val + 1 + 1 ≤ N+1)]
  omega

private theorem bottom_valley_count {N : ℕ} (hN : 0 < N) (w : Word N) :
    (valleys (bottom w)).card = rises (up w) N + 1 := by
  let s := (univ : Finset (Fin N)).filter
    (fun i => up w i.val = false ∧ up w (i.val+1) = true)
  let e : Fin N ↪ Fin (N+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have hzero : (0 : Fin (N+1)) ∉ s.map e := by
    intro h
    obtain ⟨i, -, he⟩ := mem_map.mp h
    exact Fin.succ_ne_zero i he
  have he : valleys (bottom w) = insert 0 (s.map e) := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [bottom_mem_zero hN w]
    · simp only [bottom_mem_succ hN, mem_insert, Fin.succ_ne_zero, false_or]
      constructor
      · intro hi
        exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩
      · intro hi
        obtain ⟨l, hl, he⟩ := mem_map.mp hi
        have hel : l = i := e.injective he
        subst l
        exact (mem_filter.mp hl).2
  rw [he, card_insert_of_notMem hzero, card_map, rises_eq_card]
  congr 1
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt, (mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro j hj
    obtain ⟨hjN, hj⟩ := mem_filter.mp hj
    exact ⟨⟨j, mem_range.mp hjN⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩

private def shift {N : ℕ} (r : Fin (N+1)) : Equiv.Perm (Fin (N+1)) where
  toFun i := i + r
  invFun i := i - r
  left_inv i := add_sub_cancel_right i r
  right_inv i := sub_add_cancel i r

private def fromCycle {N : ℕ} (r : Fin (N+1)) (w : Word N) : Equiv.Perm (Fin (N+1)) :=
  (shift r).symm.trans (bottom w)

private theorem fromCycle_root {N : ℕ} (r : Fin (N+1)) (w : Word N) : fromCycle r w r = 0 := by
  change bottom w (r-r) = 0
  simp

private theorem fromCycle_valley_count {N : ℕ} (hN : 0 < N) (r : Fin (N+1)) (w : Word N) :
    (valleys (fromCycle r w)).card = rises (up w) N + 1 := by
  have hm : (valleys (bottom w)).map (shift r).toEmbedding = valleys (fromCycle r w) := by
    ext x
    rw [mem_map_equiv]
    simp only [valleys, mem_filter, mem_univ, true_and]
    change (bottom w (x-r) < bottom w (x-r-1) ∧ bottom w (x-r) < bottom w (x-r+1)) ↔
      (bottom w (x-r) < bottom w (x-1-r) ∧ bottom w (x-r) < bottom w (x+1-r))
    rw [show x-r-1 = x-1-r by abel, show x-r+1 = x+1-r by abel]
  rw [← hm, card_map, bottom_valley_count hN]

private theorem fromCycle_bijective (N : ℕ) :
    Function.Bijective (fun x : Fin (N+1) × Word N => fromCycle x.1 x.2) := by
  constructor
  · rintro ⟨r,w⟩ ⟨s,v⟩ h
    have hrs : r = s := by
      apply (fromCycle r w).injective
      rw [fromCycle_root, show fromCycle r w = fromCycle s v from h, fromCycle_root]
    subst s
    have huv : bottom w = bottom v := by
      apply Equiv.ext
      intro i
      have he := congrArg (fun e : Equiv.Perm (Fin (N+1)) => e (i+r)) h
      change bottom w (i+r-r) = bottom v (i+r-r) at he
      simpa using he
    have hwv := congrArg (fun p : Equiv.Perm (Fin (N+1)) =>
      (Equiv.Perm.decomposeFin p).2) huv
    simp only [bottom, Equiv.apply_symm_apply] at hwv
    simp [hwv]
  · intro p
    let r := p.symm 0
    let q := (shift r).trans p
    let d := Equiv.Perm.decomposeFin q
    have hq : q 0 = 0 := by
      change p (0+r) = 0
      simp [r]
    have hde : Equiv.Perm.decomposeFin.symm d = q := Equiv.symm_apply_apply _ _
    have hfst : d.1 = 0 := by
      rw [← Equiv.Perm.decomposeFin_symm_apply_zero d.1 d.2]
      change Equiv.Perm.decomposeFin.symm d 0 = 0
      rw [hde, hq]
    have hbottom : bottom d.2 = q := by
      change Equiv.Perm.decomposeFin.symm (0, d.2) = q
      rw [← hfst]
      exact hde
    refine ⟨⟨r,d.2⟩, ?_⟩
    apply Equiv.ext
    intro i
    change bottom d.2 (i-r) = p i
    rw [hbottom]
    change p (i-r+r) = p i
    simp

theorem cnt_eq_rotated_column {N : ℕ} (hN : 0 < N) (k : ℕ) :
    OMA.S_oeis_a263789.cnt N k = (N+1) * Fintype.card (Column N k) := by
  classical
  let P := {t : Fin (N+1) × Word N // rises (up t.2) N + 1 = k}
  let Q := {p : Equiv.Perm (Fin (N+1)) // (valleys p).card = k}
  let e₁ : (Fin (N+1) × Column N k) ≃ P :=
    { toFun := fun t => ⟨(t.1, t.2.val), t.2.property⟩
      invFun := fun t => (t.val.1, ⟨t.val.2, t.property⟩)
      left_inv := by rintro ⟨_, ⟨_, _⟩⟩; rfl
      right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl }
  let e := Equiv.ofBijective (fun t : Fin (N+1) × Word N => fromCycle t.1 t.2)
    (fromCycle_bijective N)
  let e₂ : P ≃ Q := e.subtypeEquiv (fun t => by
    change rises (up t.2) N + 1 = k ↔ (valleys (fromCycle t.1 t.2)).card = k
    rw [fromCycle_valley_count hN])
  have hcard := Fintype.card_congr (e₁.trans e₂).symm
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  have hcnt : Fintype.card Q = OMA.S_oeis_a263789.cnt N k := by
    change Fintype.card {p : Equiv.Perm (Fin (N+1)) // (valleys p).card = k} = _
    rw [Fintype.card_subtype]
    rfl
  exact hcnt.symm.trans hcard

end OMA.A263789

namespace OMA.A263789

open Finset

private theorem card_label_excluded {D : ℕ} (c : Fin D) :
    Fintype.card {a : Fin D // a ≠ c} = D - 1 := by
  classical
  rw [Fintype.card_subtype]
  have he : ((univ : Finset (Fin D)).filter (· ≠ c)) = univ.erase c := by
    ext
    simp
  rw [he, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]

private theorem atMostOne_injective {N D : ℕ} (c d : Fin D) (hd : d ≠ c) :
    Nonempty ({f : Labeling N D // ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1}
      ↪ (Option (Fin N) × (Fin N → {a : Fin D // a ≠ c}))) := by
  classical
  let Source := {f : Labeling N D // ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1}
  let first : Source → Option (Fin N) := fun f =>
    if h : ∃ i, f.val i = c then some (Classical.choose h) else none
  have hfirst (f : Source) (i : Fin N) : first f = some i ↔ f.val i = c := by
    unfold first
    by_cases h : ∃ j, f.val j = c
    · rw [dif_pos h, Option.some_inj]
      have hx := Classical.choose_spec h
      constructor
      · rintro rfl
        exact hx
      · intro hi
        by_contra hne
        exact (not_lt_of_ge f.property) (one_lt_card.mpr
          ⟨Classical.choose h, mem_filter.mpr ⟨mem_univ _, hx⟩,
            i, mem_filter.mpr ⟨mem_univ _, hi⟩, hne⟩)
    · rw [dif_neg h]
      constructor
      · intro hi
        cases hi
      · intro hi
        exact (h ⟨i, hi⟩).elim
  let rest : Source → Fin N → {a : Fin D // a ≠ c} := fun f i =>
    ⟨if f.val i = c then d else f.val i, by split <;> assumption⟩
  refine ⟨⟨fun f => (first f, rest f), ?_⟩⟩
  intro f g h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  apply Subtype.ext
  funext i
  by_cases hc : f.val i = c
  · exact hc.trans ((hfirst g i).mp (h₁.symm.trans ((hfirst f i).mpr hc))).symm
  · have hnc : g.val i ≠ c := by
      intro hg
      exact hc ((hfirst f i).mp (h₁.trans ((hfirst g i).mpr hg)))
    have he := congrArg Subtype.val (congrFun h₂ i)
    simpa [rest, hc, hnc] using he

private theorem card_atMostOne {N D : ℕ} (hD : 2 ≤ D) (c : Fin D) :
    ((univ : Finset (Labeling N D)).filter
      (fun f => ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1)).card
      ≤ (N + 1) * (D - 1)^N := by
  classical
  let z : Fin D := ⟨0, by omega⟩
  let o : Fin D := ⟨1, by omega⟩
  have hne : z ≠ o := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 1 at hv
    omega
  obtain ⟨d, hd⟩ : ∃ d : Fin D, d ≠ c := by
    by_cases hz : z = c
    · exact ⟨o, (hz ▸ hne).symm⟩
    · exact ⟨z, hz⟩
  obtain ⟨e⟩ := atMostOne_injective (N := N) c d hd
  have h := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_subtype, Fintype.card_prod, Fintype.card_option, Fintype.card_fun,
    card_label_excluded, Fintype.card_fin] at h
  exact h

private noncomputable def goodSet (N D : ℕ) : Finset (Labeling N D) := by
  classical
  exact univ.filter Good

private noncomputable def badSet (N D : ℕ) : Finset (Labeling N D) := by
  classical
  exact univ.filter fun f => ¬ Good f

private theorem card_bad_le (N : ℕ) {D : ℕ} (hD : 2 ≤ D) :
    (badSet N D).card ≤ D * ((N+1) * (D-1)^N) := by
  classical
  let s (c : Fin D) := (univ : Finset (Labeling N D)).filter
    fun f => ((univ : Finset (Fin N)).filter (fun x => f x = c)).card ≤ 1
  have hs : badSet N D ⊆ (univ : Finset (Fin D)).biUnion s := by
    intro f hf
    have hn : ¬ Good f := by simpa [badSet] using hf
    simp only [Good, not_forall, not_le] at hn
    obtain ⟨c, hc⟩ := hn
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  refine (card_le_card hs).trans ?_
  simpa using card_biUnion_le_card_mul (univ : Finset (Fin D)) s ((N+1) * (D-1)^N)
    (fun c _ => card_atMostOne hD c)

private theorem card_good_le {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (goodSet N (2*k)).card ≤ Fintype.card (Encoding N k) := by
  classical
  have hp (f : ↥(goodSet N (2*k))) : ∃ a : Encoding N k, encode hN a = f.val :=
    good_in_range (by simpa [goodSet] using f.property) hN hk
  let e (f : ↥(goodSet N (2*k))) := Classical.choose (hp f)
  have he : Function.Injective e := by
    intro f g h
    apply Subtype.ext
    exact (Classical.choose_spec (hp f)).symm.trans
      ((congrArg (encode hN) h).trans (Classical.choose_spec (hp g)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e he

theorem column_lower {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (2*k)^N ≤ Fintype.card (Column N k) * 2^(2*k-1) +
      (2*k) * ((N+1) * (2*k-1)^N) := by
  classical
  have hpart : (goodSet N (2*k)).card + (badSet N (2*k)).card = (2*k)^N := by
    simpa [goodSet, badSet, Labeling, Fintype.card_fun] using
      card_filter_add_card_filter_not (s := (univ : Finset (Labeling N (2*k)))) Good
  rw [← card_encoding hN, ← hpart]
  exact Nat.add_le_add (card_good_le hN hk) (card_bad_le N (by omega))

end OMA.A263789

namespace OMA.A263789

open Filter Topology
open OMA.S_oeis_a263789

private noncomputable def normalized (N k : ℕ) : ℝ :=
  (Fintype.card (Column N k) : ℝ) * (2 : ℝ)^(2*k-1) / ((2 : ℝ) * k)^N

private noncomputable def fraction (k : ℕ) : ℝ :=
  ((2*k-1 : ℕ) : ℝ) / ((2 : ℝ) * k)

private noncomputable def error (N k : ℕ) : ℝ :=
  ((2 : ℝ) * k) * ((N : ℝ) + 1) * (fraction k)^N

private theorem normalized_bounds {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    1 - error N k ≤ normalized N k ∧ normalized N k ≤ 1 := by
  let d : ℝ := 2 * k
  let q : ℝ := ((2*k-1 : ℕ) : ℝ)
  let z : ℝ := (Fintype.card (Column N k) : ℝ) * (2 : ℝ)^(2*k-1)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < d^N := by dsimp [d]; positivity
  have hl : d^N ≤ z + d * (((N : ℝ) + 1)*q^N) := by
    dsimp only [d,q,z]
    exact_mod_cast (column_lower hN hk)
  have hu : z ≤ d^N := by
    dsimp only [d,z]
    exact_mod_cast (column_upper (k := k) hN)
  have heq : (d * (((N : ℝ)+1)*q^N))/d^N = error N k := by
    unfold error fraction
    change (d * (((N : ℝ)+1)*q^N))/d^N = d * ((N : ℝ)+1) * (q/d)^N
    rw [div_pow]
    ring
  have h := div_le_div_of_nonneg_right hl hd.le
  rw [div_self hd.ne', add_div, heq] at h
  change 1 ≤ normalized N k + error N k at h
  exact ⟨by linarith only [h], (div_le_one hd).mpr hu⟩

private theorem error_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => error N k) atTop (𝓝 0) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hr₀ : 0 ≤ fraction k := by unfold fraction; positivity
  have hr₁ : fraction k < 1 := by
    apply (div_lt_one (by positivity : (0 : ℝ) < 2*k)).mpr
    exact_mod_cast (show 2*k-1 < 2*k by omega)
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁
  have hmul := tendsto_self_mul_const_pow_of_lt_one hr₀ hr₁
  simpa only [error, zero_add, mul_zero, add_mul, one_mul, mul_add, mul_assoc] using
    ((hmul.add hpow).const_mul ((2 : ℝ) * k))

private theorem normalized_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => normalized N k) atTop (𝓝 1) := by
  have hl : Tendsto (fun N : ℕ => 1 - error N k) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub (error_tendsto k hk)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (normalized_bounds hN hk).1
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (normalized_bounds hN hk).2

private noncomputable def expected (n k : ℕ) : ℝ :=
  (n : ℝ) * (2 : ℝ)^((n : ℤ)-2*(k : ℤ)) * (k : ℝ)^(n-1)

private theorem expected_pos {n k : ℕ} (hn : 0 < n) (hk : 0 < k) : 0 < expected n k := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold expected
  positivity

private theorem expected_scale {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    expected n k * (2 : ℝ)^(2*k-1) = (n : ℝ) * ((2 : ℝ)*k)^(n-1) := by
  have hpow : (2 : ℝ)^((n : ℤ)-2*(k : ℤ)) * (2 : ℝ)^(2*k-1) = (2 : ℝ)^(n-1) := by
    rw [← zpow_natCast (2 : ℝ) (2*k-1), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (n : ℤ)-2*(k : ℤ)+((2*k-1 : ℕ) : ℤ) = ((n-1 : ℕ) : ℤ) by omega,
      zpow_natCast]
  calc
    _ = (n : ℝ) * ((2 : ℝ)^((n : ℤ)-2*(k : ℤ)) * (2 : ℝ)^(2*k-1)) * (k : ℝ)^(n-1) := by
      unfold expected
      ring
    _ = _ := by rw [hpow, mul_pow, mul_assoc]

private theorem normalized_exact {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) :
    (T n k : ℝ) / expected n k = normalized (n-1) k := by
  have hD : ((2 : ℝ) * k)^(n-1) ≠ 0 := by
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    positivity
  have hE := (expected_pos (n := n) (k := k) (by omega) hk).ne'
  have hcount : T n k = n * Fintype.card (Column (n-1) k) := by
    rw [T, if_neg (by omega), cnt_eq_rotated_column (by omega), Nat.sub_add_cancel (by omega)]
  rw [hcount, Nat.cast_mul, normalized]
  apply (eq_div_iff hD).mpr
  rw [div_mul_eq_mul_div₀]
  apply (div_eq_iff hE).mpr
  have he := expected_scale (n := n) (k := k) (by omega) hk
  calc
    _ = (Fintype.card (Column (n-1) k) : ℝ) * ((n : ℝ) * ((2 : ℝ)*k)^(n-1)) := by ring
    _ = _ := by rw [← he]; ring

theorem column_asymptotic (k : ℕ) (hk : 0 < k) :
    Asymptotics.IsEquivalent atTop (fun n : ℕ => (T n k : ℝ)) (fun n : ℕ => expected n k) := by
  have hp : ∀ᶠ n : ℕ in atTop, expected n k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (expected_pos hn hk).ne'
  apply (Asymptotics.isEquivalent_iff_tendsto_one hp).mpr
  apply ((normalized_tendsto k hk).comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (normalized_exact hn hk).symm

end OMA.A263789

theorem OMA.solution : type_of% @OMA.S_oeis_a263789.main := OMA.A263789.column_asymptotic
