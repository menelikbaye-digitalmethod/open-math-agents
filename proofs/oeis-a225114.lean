import OMAStatements.S_oeis_a225114
import Mathlib

/-!
# Proof of OEIS A225114

We prove that the generating function of skew partitions of `n` with no empty rows and columns
equals `1 / (2 - 1 / cf_inf 1)` coefficientwise.

1. Skew partitions with no empty rows and columns correspond bijectively to bottom-to-top lists of
   nonempty intervals `(a_i, b_i]` starting at `a_0 = 0` with `a_i <= a_{i+1}`, `b_i <= b_{i+1}`,
   and `a_{i+1} <= b_i`.
2. Splitting at the first touch point `a_{i+1} = b_i` decomposes every nonempty skew diagram into
   a parallelogram polyomino (strict overlap `a_{i+1} < b_i`) and a shifted skew diagram, giving
   `A = (1 - C)⁻¹`.
3. Peeling off the top row of width `k` of a parallelogram polyomino gives the recurrence
   `p k n = [k = n] + sum_{j=1}^{n-k} min k j * p j (n - k)`. Setting
   `S k = 1 + sum_{j >= 1} min k j * P j`, we obtain `S 0 = 1`, `S 1 = 1 + C`, and
   `S (k + 1) - 2 * S k + S (k - 1) = -X^k * S k`.
4. Defining `U a c = sum_{m >= 0} (-1)^m X^(m(m+1)/2 + c*m) / ((X;X)_{m+a} (X;X)_m)`, the series
   `F k = U 0 k` satisfies the same recurrence and stabilizes for `k > n`, forcing
   `S k = F k * (F 0)⁻¹` and hence `1 + C = U 0 1 * (U 0 0)⁻¹`.
5. Setting `W k = U (k / 2) ((k + 1) / 2)`, the two-parameter identities for `U` yield
   `W (k - 1) = W k - X^((k + 1) / 2) * W (k + 1)`, so `cf m k` agrees with `W (k - 1) * (W k)⁻¹`
   through degree `m`. Evaluating at `k = 1`, `m = 2 * n + 2` completes the proof.
-/

namespace OMA.A225114Proof

open OMA.S_oeis_a225114
open scoped BigOperators

/-! ## Part 1: Combinatorial representation and recurrences -/

/-- Adjacent relation on a list. -/
def ChainRel {α : Type*} (R : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => R x y ∧ ChainRel R (y :: t)

instance instDecidableChainRel {α : Type*} (R : α → α → Prop) [DecidableRel R] :
    ∀ L : List α, Decidable (ChainRel R L)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | x :: y :: t =>
    letI := instDecidableChainRel R (y :: t)
    inferInstanceAs (Decidable (R x y ∧ ChainRel R (y :: t)))

lemma chainRel_append_iff {α : Type*} {R : α → α → Prop} :
    ∀ L₁ L₂ : List α, ChainRel R (L₁ ++ L₂) ↔
      ChainRel R L₁ ∧ ChainRel R L₂ ∧
        ∀ x y, L₁.getLast? = some x → L₂.head? = some y → R x y
  | [], L₂ => by simp [ChainRel]
  | [x], [] => by simp [ChainRel]
  | [x], y :: t => by simp [ChainRel, and_comm]
  | x :: y :: t, L₂ => by
    have ih := chainRel_append_iff (R := R) (y :: t) L₂
    change ChainRel R (x :: (y :: t ++ L₂)) ↔ _
    have hcons : ChainRel R (x :: (y :: t ++ L₂)) ↔ R x y ∧ ChainRel R (y :: t ++ L₂) := Iff.rfl
    rw [hcons, ih, ChainRel, List.getLast?_cons_cons]
    tauto

lemma chainRel_map {α β : Type*} {R : β → β → Prop} {f : α → β} :
    ∀ L : List α, ChainRel R (L.map f) ↔ ChainRel (fun x y => R (f x) (f y)) L
  | [] => by simp [ChainRel]
  | [_] => by simp [ChainRel]
  | x :: y :: t => by
    have ih := chainRel_map (R := R) (f := f) (y :: t)
    rw [List.map_cons, List.map_cons, ChainRel, ChainRel, ← List.map_cons, ih]

lemma chainRel_mono {α : Type*} {R S : α → α → Prop} (h : ∀ x y, R x y → S x y) :
    ∀ {L : List α}, ChainRel R L → ChainRel S L
  | [], _ => trivial
  | [_], _ => trivial
  | x :: y :: _, ⟨hxy, ht⟩ => ⟨h x y hxy, chainRel_mono h ht⟩

lemma chainRel_getElem_iff {α : Type*} {R : α → α → Prop} :
    ∀ L : List α, ChainRel R L ↔
      ∀ (i : ℕ) (h : i + 1 < L.length), R L[i] L[i + 1]
  | [] => by simp [ChainRel]
  | [_] => by simp [ChainRel]
  | x :: y :: t => by
    rw [ChainRel, chainRel_getElem_iff (y :: t)]
    constructor
    · rintro ⟨hxy, ht⟩ i hi
      cases i with
      | zero => exact hxy
      | succ i =>
        have hi' : i + 1 < (y :: t).length := by simpa using hi
        exact ht i hi'
    · intro h
      refine ⟨h 0 (by simp), fun i hi => ?_⟩
      exact h (i + 1) (by simpa using hi)

lemma chainRel_trans_getElem {α : Type*} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    (hrefl : ∀ a, R a a) {L : List α} (hL : ChainRel R L) :
    ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≤ j → R L[i] L[j] := by
  intro i j hi hj hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simpa using hrefl L[i]
  | succ k ih =>
    have h1 : i + k < L.length := by omega
    have h2 : i + k + 1 < L.length := by omega
    exact htrans _ _ _ (ih h1 (by omega)) ((chainRel_getElem_iff L).mp hL (i + k) h2)

/-- Sum of widths of rows in a list of intervals `(a, b]`. -/
def rowSum (L : List (ℕ × ℕ)) : ℕ :=
  (L.map (fun p => p.2 - p.1)).sum

lemma rowSum_nil : rowSum [] = 0 := rfl

lemma rowSum_cons (p : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    rowSum (p :: t) = (p.2 - p.1) + rowSum t := rfl

lemma rowSum_append (L₁ L₂ : List (ℕ × ℕ)) :
    rowSum (L₁ ++ L₂) = rowSum L₁ + rowSum L₂ := by
  simp [rowSum]

/-- Bottom-to-top representation of a skew partition of `n` with no empty rows and columns. -/
def IsSkew (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  rowSum L = n ∧
  (∀ p ∈ L, p.1 < p.2) ∧
  ChainRel (fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ q.1 ≤ p.2) L ∧
  (∀ p t, L = p :: t → p.1 = 0)

/-- Parallelogram polyomino: nonempty skew diagram with strict overlap between adjacent rows. -/
def IsPoly (n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  IsSkew n L ∧ L ≠ [] ∧ ChainRel (fun p q => q.1 < p.2) L

lemma length_le_rowSum {L : List (ℕ × ℕ)} (hpos : ∀ p ∈ L, p.1 < p.2) :
    L.length ≤ rowSum L := by
  induction L with
  | nil => simp [rowSum]
  | cons p t ih =>
    have hp : 1 ≤ p.2 - p.1 := by
      have := hpos p List.mem_cons_self
      omega
    have ht : t.length ≤ rowSum t := ih (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
    simp only [List.length_cons, rowSum_cons]
    omega

lemma getLast_snd_le_rowSum_add_head :
    ∀ (p : ℕ × ℕ) (t : List (ℕ × ℕ)),
      (∀ q ∈ p :: t, q.1 < q.2) →
      ChainRel (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ y.1 ≤ x.2) (p :: t) →
      ((p :: t).getLast (List.cons_ne_nil p t)).2 ≤ rowSum (p :: t) + p.1
  | p, [], hpos, _ => by
    have hp := hpos p List.mem_cons_self
    simp only [List.getLast_singleton, rowSum_cons, rowSum_nil]
    omega
  | p, q :: t, hpos, ⟨hstep, htail⟩ => by
    have ih := getLast_snd_le_rowSum_add_head q t
      (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) htail
    have hp := hpos p List.mem_cons_self
    simp only [List.getLast_cons_cons, rowSum_cons] at ih ⊢
    omega

lemma mem_snd_le_of_isSkew {n : ℕ} {L : List (ℕ × ℕ)} (hL : IsSkew n L) :
    ∀ p ∈ L, p.2 ≤ n := by
  rcases hL with ⟨hsum, hpos, hchain, hhead⟩
  cases L with
  | nil => intro p hp; simp at hp
  | cons x t =>
    have hx0 : x.1 = 0 := hhead x t rfl
    have hlast : ((x :: t).getLast (by simp)).2 ≤ n := by
      have := getLast_snd_le_rowSum_add_head x t hpos hchain
      omega
    intro p hp
    rw [List.mem_iff_getElem] at hp
    rcases hp with ⟨i, hi, rfl⟩
    have hmono := chainRel_trans_getElem (R := fun a b : ℕ × ℕ => a.2 ≤ b.2)
      (fun _ _ _ h1 h2 => le_trans h1 h2) (fun _ => le_rfl)
      (chainRel_mono (fun _ _ h => h.2.1) hchain)
    have hle := hmono i ((x :: t).length - 1) hi (by simp) (by omega)
    have hlast_eq : (x :: t)[(x :: t).length - 1]'(by simp) = (x :: t).getLast (by simp) := by
      rw [List.getLast_eq_getElem]
    rw [hlast_eq] at hle
    exact le_trans hle hlast

/-- Convert `(f, g) : (Fin n → ℕ) × (Fin n → ℕ)` to its bottom-to-top list of nonempty rows. -/
def toSkewList (n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : List (ℕ × ℕ) :=
  (((List.finRange n).filter (fun i => 0 < p.1 i)).map (fun i => (p.2 i, p.1 i))).reverse

/-- Convert a bottom-to-top list of nonempty rows back to `(f, g) : (Fin n → ℕ) × (Fin n → ℕ)`. -/
def fromSkewList (n : ℕ) (L : List (ℕ × ℕ)) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => (L.reverse.getD i.1 (0, 0)).2, fun i => (L.reverse.getD i.1 (0, 0)).1)

lemma filter_finRange_of_antitone {n : ℕ} {f : Fin n → ℕ}
    (hf : ∀ i j : Fin n, i ≤ j → f j ≤ f i) :
    let L := (List.finRange n).filter (fun i => 0 < f i)
    (∀ i : Fin n, i.1 < L.length ↔ 0 < f i) ∧
    (∀ (k : ℕ) (hk : k < L.length), L[k].1 = k) := by
  intro L
  have hsorted : L.Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  have hsub : ∀ i j : Fin n, i < j → 0 < f j → 0 < f i := fun i j hij hj =>
    lt_of_lt_of_le hj (hf i j (le_of_lt hij))
  have hlen : L.length ≤ n := by
    calc L.length ≤ (List.finRange n).length := List.length_filter_le _ _
      _ = n := List.length_finRange
  have hval : ∀ (k : ℕ) (hk : k < L.length), L[k].1 = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_contra hne
      have hpos : 0 < L[0].1 := Nat.pos_of_ne_zero hne
      have h0mem : (⟨0, by omega⟩ : Fin n) ∈ L := by
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        simp only [decide_eq_true_eq]
        have hL0 : 0 < f L[0] := by
          have := (List.mem_filter.mp (List.getElem_mem hk)).2
          simpa using this
        exact hsub ⟨0, by omega⟩ L[0] (Fin.mk_lt_mk.mpr hpos) hL0
      rw [List.mem_iff_getElem] at h0mem
      rcases h0mem with ⟨j, hj, hj_eq⟩
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact hne (by simpa using congrArg Fin.val hj_eq)
      · have hlt := List.pairwise_iff_getElem.mp hsorted 0 j hk hj hjpos
        rw [hj_eq] at hlt
        exact Nat.not_lt_zero _ (Fin.mk_lt_mk.mp hlt)
    | succ k ih =>
      intro hk
      have hk' : k < L.length := by omega
      have hprev : L[k].1 = k := ih hk'
      have hlt : k < L[k + 1].1 := by
        have := List.pairwise_iff_getElem.mp hsorted k (k + 1) hk' hk (Nat.lt_succ_self k)
        rw [Fin.lt_def, hprev] at this
        exact this
      by_contra hne
      have hgt : k + 1 < L[k + 1].1 := by omega
      have hmem : (⟨k + 1, by omega⟩ : Fin n) ∈ L := by
        rw [List.mem_filter]
        refine ⟨List.mem_finRange _, ?_⟩
        simp only [decide_eq_true_eq]
        have hLk1 : 0 < f L[k + 1] := by
          have := (List.mem_filter.mp (List.getElem_mem hk)).2
          simpa using this
        exact hsub ⟨k + 1, by omega⟩ L[k + 1] (Fin.mk_lt_mk.mpr hgt) hLk1
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨j, hj, hj_eq⟩
      have hvalj : L[j].1 = k + 1 := congrArg Fin.val hj_eq
      rcases lt_trichotomy j (k + 1) with hjlt | rfl | hjgt
      · have hle : j ≤ k := by omega
        rcases eq_or_lt_of_le hle with rfl | hjlt'
        · omega
        · have := List.pairwise_iff_getElem.mp hsorted j k hj hk' hjlt'
          omega
      · omega
      · have := List.pairwise_iff_getElem.mp hsorted (k + 1) j hk hj hjgt
        omega
  refine ⟨fun i => ?_, hval⟩
  constructor
  · intro hi
    have hmem : L[i.1] ∈ L := List.getElem_mem hi
    have heq : L[i.1] = i := Fin.ext (hval i.1 hi)
    rw [heq, List.mem_filter] at hmem
    simpa using hmem.2
  · intro hfi
    have hmem : i ∈ L := by
      rw [List.mem_filter]
      exact ⟨List.mem_finRange i, by simpa using hfi⟩
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨k, hk, hk_eq⟩
    have : k = i.1 := by rw [← hval k hk, hk_eq]
    omega

lemma fromSkewList_toSkewList {n : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)} (hp : SkewOK n p) :
    fromSkewList n (toSkewList n p) = p := by
  rcases hp with ⟨hf, hg, hle, hsum, hrow, hcol⟩
  have hflt := filter_finRange_of_antitone hf
  set L := (List.finRange n).filter (fun i => 0 < p.1 i)
  have hrev : (toSkewList n p).reverse = L.map (fun i => (p.2 i, p.1 i)) := by
    simp [toSkewList, L]
  ext i
  · simp only [fromSkewList, hrev]
    by_cases hi : i.1 < L.length
    · have hi' : i.1 < (L.map (fun i => (p.2 i, p.1 i))).length := by simpa using hi
      rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
      have : L[i.1] = i := Fin.ext (hflt.2 i.1 hi)
      rw [this]
    · have hi' : (L.map (fun i => (p.2 i, p.1 i))).length ≤ i.1 := by simpa using not_lt.mp hi
      rw [List.getD_eq_default _ _ hi']
      have h0 : ¬ (0 < p.1 i) := fun h => hi ((hflt.1 i).mpr h)
      omega
  · simp only [fromSkewList, hrev]
    by_cases hi : i.1 < L.length
    · have hi' : i.1 < (L.map (fun i => (p.2 i, p.1 i))).length := by simpa using hi
      rw [List.getD_eq_getElem _ _ hi', List.getElem_map]
      have : L[i.1] = i := Fin.ext (hflt.2 i.1 hi)
      rw [this]
    · have hi' : (L.map (fun i => (p.2 i, p.1 i))).length ≤ i.1 := by simpa using not_lt.mp hi
      rw [List.getD_eq_default _ _ hi']
      have h0 : ¬ (0 < p.1 i) := fun h => hi ((hflt.1 i).mpr h)
      have hp1 : p.1 i = 0 := by omega
      have hp2 := hle i
      omega

lemma isSkew_toSkewList {n : ℕ} {p : (Fin n → ℕ) × (Fin n → ℕ)}
    (hp_range : p ∈ (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)) ×ˢ
      (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)))
    (hp : SkewOK n p) :
    IsSkew n (toSkewList n p) := by
  rcases hp with ⟨hf, hg, hle, hsum, hrow, hcol⟩
  have hf_le : ∀ i : Fin n, p.1 i ≤ n := by
    intro i
    have h1 := (Finset.mem_product.mp hp_range).1
    have h2 := Fintype.mem_piFinset.mp h1 i
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)
  have hflt := filter_finRange_of_antitone hf
  set F := (List.finRange n).filter (fun i => 0 < p.1 i)
  set M := F.map (fun i => (p.2 i, p.1 i))
  have hto : toSkewList n p = M.reverse := rfl
  have hMlen : M.length = F.length := List.length_map _
  have hF_get : ∀ (k : ℕ) (hk : k < F.length), F[k] = ⟨k, by
      have := hflt.2 k hk
      have := F[k].2
      omega⟩ := fun k hk => Fin.ext (hflt.2 k hk)
  have hsum_eq : rowSum (toSkewList n p) = n := by
    rw [hto, rowSum, List.map_reverse, List.sum_reverse]
    have hMsum : (M.map (fun q => q.2 - q.1)).sum = ∑ i : Fin n, (p.1 i - p.2 i) := by
      have hfin : ∑ i : Fin n, (p.1 i - p.2 i) =
          ((List.finRange n).map (fun i => p.1 i - p.2 i)).sum := by
        rw [Fin.sum_univ_def]
      rw [hfin, ← List.sum_map_filter_add_sum_map_filter_not (l := List.finRange n)
        (p := fun i => decide (0 < p.1 i))]
      have hzero : (((List.finRange n).filter (fun i => decide (¬ 0 < p.1 i))).map
          (fun i => p.1 i - p.2 i)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨i, hi, rfl⟩
        rw [List.mem_filter] at hi
        have : p.1 i = 0 := by simpa using hi.2
        omega
      simp only [decide_eq_true_eq]
      rw [hzero, add_zero]
      simp [M, F, Function.comp_def]
    rw [hMsum, hsum]
  have hpos : ∀ q ∈ toSkewList n p, q.1 < q.2 := by
    intro q hq
    rw [hto, List.mem_reverse, List.mem_map] at hq
    rcases hq with ⟨i, hi, rfl⟩
    rw [List.mem_filter] at hi
    have hfi : 0 < p.1 i := by simpa using hi.2
    rcases hrow i with hlt | h0
    · exact hlt
    · omega
  have hchain : ChainRel (fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 ∧ y.1 ≤ x.2) (toSkewList n p) := by
    rw [hto, chainRel_getElem_iff]
    intro k hk
    simp only [List.length_reverse] at hk
    rw [List.getElem_reverse, List.getElem_reverse]
    have idx1_lt : M.length - 1 - k < F.length := by omega
    have idx2_lt : M.length - 1 - (k + 1) < F.length := by omega
    simp only [M, List.getElem_map]
    set j₂ := F[M.length - 1 - (k + 1)]
    set j₁ := F[M.length - 1 - k]
    have hj_le : j₂ ≤ j₁ := by
      rw [Fin.le_def, hflt.2 _ idx2_lt, hflt.2 _ idx1_lt]
      omega
    refine ⟨hg j₂ j₁ hj_le, hf j₂ j₁ hj_le, ?_⟩
    -- Prove p.2 j₂ ≤ p.1 j₁ using hcol
    by_contra hgt
    push Not at hgt
    have hj₂_pos : 0 < p.1 j₂ := by
      have := (List.mem_filter.mp (List.getElem_mem idx2_lt)).2
      simpa using this
    have hj₂_lt : p.2 j₂ < p.1 j₂ := by
      rcases hrow j₂ with h | h
      · exact h
      · omega
    have hcol_mem : p.2 j₂ ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      have := hf_le j₂
      omega
    have hex : ∃ i, p.2 j₂ ≤ p.1 i := ⟨j₂, le_of_lt hj₂_lt⟩
    rcases hcol (p.2 j₂) hcol_mem hex with ⟨i, hi1, hi2⟩
    by_cases hij : i ≤ j₂
    · have := hg i j₂ hij
      omega
    · have hj₁_le_i : j₁ ≤ i := by
        rw [Fin.le_def]
        have h1 := hflt.2 _ idx1_lt
        have h2 := hflt.2 _ idx2_lt
        have h3 : j₂.1 < i.1 := by
          rw [Fin.le_def] at hij
          omega
        omega
      have := hf j₁ i hj₁_le_i
      omega
  have hhead : ∀ x t, toSkewList n p = x :: t → x.1 = 0 := by
    intro x t hxt
    rw [hto] at hxt
    have hFne : 0 < F.length := by
      have : M.reverse.length = t.length + 1 := by rw [hxt]; simp
      rw [List.length_reverse, hMlen] at this
      omega
    have hx_eq : x = (p.2 F[F.length - 1], p.1 F[F.length - 1]) := by
      have h0 : M.reverse[0]'(by rw [hxt]; simp) = x := by simp [hxt]
      rw [← h0, List.getElem_reverse]
      simp [M]
    rw [hx_eq]
    by_contra hne
    have hpos1 : 0 < p.2 F[F.length - 1] := Nat.pos_of_ne_zero hne
    have hFlast_pos : 0 < p.1 F[F.length - 1] := by
      have := (List.mem_filter.mp (List.getElem_mem (by omega : F.length - 1 < F.length))).2
      simpa using this
    have h1_le_n : 1 ≤ n := by
      have := hf_le F[F.length - 1]
      omega
    have hcol1 := hcol 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1_le_n⟩) ⟨F[F.length - 1], hFlast_pos⟩
    rcases hcol1 with ⟨i, hi1, hi2⟩
    have hi_lt : i.1 < F.length := (hflt.1 i).mpr (by omega)
    have hi_le : i ≤ F[F.length - 1] := by
      rw [Fin.le_def, hflt.2 _ (by omega)]
      omega
    have := hg i F[F.length - 1] hi_le
    omega
  exact ⟨hsum_eq, hpos, hchain, hhead⟩

lemma fromSkewList_mem_and_ok {n : ℕ} {L : List (ℕ × ℕ)} (hL : IsSkew n L) :
    fromSkewList n L ∈
      (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)) ∧
    SkewOK n (fromSkewList n L) ∧
    toSkewList n (fromSkewList n L) = L := by
  have hsum := hL.1
  have hpos := hL.2.1
  have hchain := hL.2.2.1
  have hhead := hL.2.2.2
  have hlen : L.length ≤ n := by
    have := length_le_rowSum hpos
    omega
  have hbound : ∀ q ∈ L, q.2 ≤ n := mem_snd_le_of_isSkew hL
  have hgetD_lt : ∀ (i : ℕ) (hi : i < L.length),
      L.reverse.getD i (0, 0) = L[L.length - 1 - i]'(by omega) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse]
  have hgetD_ge : ∀ (i : ℕ), L.length ≤ i → L.reverse.getD i (0, 0) = (0, 0) := by
    intro i hi
    exact List.getD_eq_default _ _ (by simpa using hi)
  have hmem_range : fromSkewList n L ∈
      (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)) := by
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor <;> intro i <;> rw [Finset.mem_range]
    · by_cases hi : i.1 < L.length
      · simp only [fromSkewList, hgetD_lt i.1 hi]
        exact Nat.lt_succ_of_le (hbound _ (List.getElem_mem _))
      · simp only [fromSkewList, hgetD_ge i.1 (not_lt.mp hi)]
        exact Nat.zero_lt_succ n
    · by_cases hi : i.1 < L.length
      · simp only [fromSkewList, hgetD_lt i.1 hi]
        have h1 := hpos _ (List.getElem_mem (by omega : L.length - 1 - i.1 < L.length))
        have h2 := hbound _ (List.getElem_mem (by omega : L.length - 1 - i.1 < L.length))
        omega
      · simp only [fromSkewList, hgetD_ge i.1 (not_lt.mp hi)]
        exact Nat.zero_lt_succ n
  have hmono1 := chainRel_trans_getElem (R := fun a b : ℕ × ℕ => a.1 ≤ b.1)
    (fun _ _ _ h1 h2 => le_trans h1 h2) (fun _ => le_rfl)
    (chainRel_mono (fun _ _ h => h.1) hchain)
  have hmono2 := chainRel_trans_getElem (R := fun a b : ℕ × ℕ => a.2 ≤ b.2)
    (fun _ _ _ h1 h2 => le_trans h1 h2) (fun _ => le_rfl)
    (chainRel_mono (fun _ _ h => h.2.1) hchain)
  have hok : SkewOK n (fromSkewList n L) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      by_cases hj : j.1 < L.length
      · have hi : i.1 < L.length := lt_of_le_of_lt hij hj
        simp only [fromSkewList, hgetD_lt i.1 hi, hgetD_lt j.1 hj]
        exact hmono2 _ _ (by omega) (by omega) (by omega)
      · simp only [fromSkewList, hgetD_ge j.1 (not_lt.mp hj)]
        exact Nat.zero_le _
    · intro i j hij
      by_cases hj : j.1 < L.length
      · have hi : i.1 < L.length := lt_of_le_of_lt hij hj
        simp only [fromSkewList, hgetD_lt i.1 hi, hgetD_lt j.1 hj]
        exact hmono1 _ _ (by omega) (by omega) (by omega)
      · simp only [fromSkewList, hgetD_ge j.1 (not_lt.mp hj)]
        exact Nat.zero_le _
    · intro i
      by_cases hi : i.1 < L.length
      · simp only [fromSkewList, hgetD_lt i.1 hi]
        exact le_of_lt (hpos _ (List.getElem_mem _))
      · simp only [fromSkewList, hgetD_ge i.1 (not_lt.mp hi)]
        exact le_rfl
    · have hsum_fin : ∑ i : Fin n, ((fromSkewList n L).1 i - (fromSkewList n L).2 i) =
          ∑ k ∈ Finset.range n, ((L.reverse.getD k (0, 0)).2 - (L.reverse.getD k (0, 0)).1) :=
        Fin.sum_univ_eq_sum_range (fun k => (L.reverse.getD k (0, 0)).2 - (L.reverse.getD k (0, 0)).1) n
      rw [hsum_fin, ← Finset.sum_range_add_sum_Ico _ hlen]
      have htail0 : ∑ k ∈ Finset.Ico L.length n,
          ((L.reverse.getD k (0, 0)).2 - (L.reverse.getD k (0, 0)).1) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Finset.mem_Ico] at hk
        simp only [hgetD_ge k hk.1, Nat.sub_self]
      rw [htail0, add_zero, ← hsum, rowSum, ← List.sum_reverse, ← List.map_reverse]
      have hrange : ∀ (M : List (ℕ × ℕ)),
          ∑ k ∈ Finset.range M.length, ((M.getD k (0, 0)).2 - (M.getD k (0, 0)).1) =
            (M.map (fun q => q.2 - q.1)).sum := by
        intro M
        induction M with
        | nil => simp
        | cons x xs ih =>
          rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm, ← ih]
          simp [List.getD]
      simpa using hrange L.reverse
    · intro i
      by_cases hi : i.1 < L.length
      · left
        simp only [fromSkewList, hgetD_lt i.1 hi]
        exact hpos _ (List.getElem_mem _)
      · right
        simp only [fromSkewList, hgetD_ge i.1 (not_lt.mp hi)]
    · intro j hj hex
      rw [Finset.mem_Icc] at hj
      rcases hex with ⟨i₀, hi₀⟩
      have hLne : 0 < L.length := by
        by_contra h0
        have hlen0 : L.length = 0 := by omega
        simp only [fromSkewList, hgetD_ge i₀.1 (by omega)] at hi₀
        omega
      -- Find the smallest index k < L.length with j ≤ L[k].2
      have hexL : ∃ k : ℕ, ∃ hk : k < L.length, j ≤ L[k].2 := by
        by_cases hi₀' : i₀.1 < L.length
        · simp only [fromSkewList, hgetD_lt i₀.1 hi₀'] at hi₀
          exact ⟨L.length - 1 - i₀.1, by omega, hi₀⟩
        · simp only [fromSkewList, hgetD_ge i₀.1 (not_lt.mp hi₀')] at hi₀
          omega
      classical
      let k := Nat.find (show ∃ k, ∃ _ : k < L.length, j ≤ L[k].2 from hexL)
      have hk_spec : ∃ _ : k < L.length, j ≤ L[k].2 := Nat.find_spec hexL
      rcases hk_spec with ⟨hk_lt, hk_le⟩
      have hk_lt_j : L[k].1 < j := by
        by_cases hk0 : k = 0
        · cases L with
          | nil => simp at hLne
          | cons x t =>
            have hx0 : x.1 = 0 := hhead x t rfl
            simp only [hk0, List.getElem_cons_zero, hx0]
            omega
        · obtain ⟨k', hk'eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
          have hnot : ¬ (∃ _ : k' < L.length, j ≤ L[k'].2) :=
            Nat.find_min hexL (by omega : k' < k)
          have hk'lt : k' < L.length := by omega
          have hlt2 : L[k'].2 < j := by
            by_contra hge
            exact hnot ⟨hk'lt, not_lt.mp hge⟩
          have hstep := (chainRel_getElem_iff L).mp hchain k' (by omega)
          have heq_elem : L[k] = L[k' + 1]'(by omega) := by simp [hk'eq]
          rw [heq_elem]
          omega
      refine ⟨⟨L.length - 1 - k, by omega⟩, ?_, ?_⟩
      · simp only [fromSkewList, hgetD_lt (L.length - 1 - k) (by omega)]
        have : L.length - 1 - (L.length - 1 - k) = k := by omega
        simpa [this] using hk_lt_j
      · simp only [fromSkewList, hgetD_lt (L.length - 1 - k) (by omega)]
        have : L.length - 1 - (L.length - 1 - k) = k := by omega
        simpa [this] using hk_le
  have hinv : toSkewList n (fromSkewList n L) = L := by
    rw [toSkewList, ← List.reverse_inj, List.reverse_reverse]
    apply List.ext_getElem
    · have hflt : ((List.finRange n).filter (fun i => 0 < (fromSkewList n L).1 i)).length =
          L.length := by
        have hiff : ∀ i : Fin n, 0 < (fromSkewList n L).1 i ↔ i.1 < L.length := by
          intro i
          by_cases hi : i.1 < L.length
          · simp only [fromSkewList, hgetD_lt i.1 hi, hi, iff_true]
            have := hpos _ (List.getElem_mem (by omega : L.length - 1 - i.1 < L.length))
            omega
          · simp only [fromSkewList, hgetD_ge i.1 (not_lt.mp hi), hi, iff_false]
            omega
        have heq : (List.finRange n).filter (fun i => 0 < (fromSkewList n L).1 i) =
            (List.finRange n).filter (fun i => i.1 < L.length) := by
          apply List.filter_congr
          intro i _
          simp [hiff i]
        rw [heq]
        have hnodup : ((List.finRange n).filter (fun i => decide (i.1 < L.length))).Nodup :=
          (List.nodup_finRange n).filter _
        rw [← List.toFinset_card_of_nodup hnodup]
        have hset : ((List.finRange n).filter (fun i => decide (i.1 < L.length))).toFinset =
            (Finset.univ : Finset (Fin L.length)).map
              ⟨Fin.castLE hlen, Fin.castLE_injective hlen⟩ := by
          ext i
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk]
          constructor
          · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
          · rintro ⟨j, rfl⟩; exact j.2
        rw [hset, Finset.card_map, Finset.card_fin]
      simp [hflt]
    · intro k hk1 hk2
      have hflt2 := filter_finRange_of_antitone hok.1
      have hk1' : k < ((List.finRange n).filter (fun i => 0 < (fromSkewList n L).1 i)).length := by
        simpa using hk1
      rw [List.getElem_map]
      have hval : ((List.finRange n).filter (fun i => 0 < (fromSkewList n L).1 i))[k].1 = k :=
        hflt2.2 k hk1'
      have hkL : k < L.length := by simpa using hk2
      have hget : L.reverse.getD k (0, 0) = L.reverse[k]'(by simpa using hkL) :=
        List.getD_eq_getElem _ _ (by simpa using hkL)
      change ((L.reverse.getD ((List.finRange n).filter (fun i => 0 < (fromSkewList n L).1 i))[k].1 (0, 0)).1,
        (L.reverse.getD ((List.finRange n).filter (fun i => 0 < (fromSkewList n L).1 i))[k].1 (0, 0)).2) =
        L.reverse[k]
      rw [hval, hget]
  exact ⟨hmem_range, hok, hinv⟩

/-- Finset of all bottom-to-top skew diagrams of size `n`. -/
def skewFinset (n : ℕ) : Finset (List (ℕ × ℕ)) :=
  (((Fintype.piFinset fun _ : Fin n => Finset.range (n + 1)) ×ˢ
    (Fintype.piFinset fun _ : Fin n => Finset.range (n + 1))).filter (SkewOK n)).image
      (toSkewList n)

lemma mem_skewFinset {n : ℕ} {L : List (ℕ × ℕ)} :
    L ∈ skewFinset n ↔ IsSkew n L := by
  simp only [skewFinset, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨hp_range, hp_ok⟩, rfl⟩
    exact isSkew_toSkewList hp_range hp_ok
  · intro hL
    rcases fromSkewList_mem_and_ok hL with ⟨hrange, hok, hinv⟩
    exact ⟨fromSkewList n L, ⟨hrange, hok⟩, hinv⟩

lemma card_skewFinset (n : ℕ) : (skewFinset n).card = a n := by
  unfold skewFinset a
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  rw [Finset.mem_coe, Finset.mem_filter] at hp hq
  have h1 := fromSkewList_toSkewList hp.2
  have h2 := fromSkewList_toSkewList hq.2
  rw [← h1, ← h2, hpq]

/-- Finset of all parallelogram polyominoes of size `n`. -/
def polyFinset (n : ℕ) : Finset (List (ℕ × ℕ)) :=
  (skewFinset n).filter (fun L => L ≠ [] ∧ ChainRel (fun p q => q.1 < p.2) L)

lemma mem_polyFinset {n : ℕ} {L : List (ℕ × ℕ)} :
    L ∈ polyFinset n ↔ IsPoly n L := by
  simp only [polyFinset, Finset.mem_filter, mem_skewFinset, IsPoly]

/-- Number of parallelogram polyominoes of size `n`. -/
def c (n : ℕ) : ℕ := (polyFinset n).card

/-- Width of the top (last) row of a bottom-to-top diagram. -/
def lastWidth (L : List (ℕ × ℕ)) : ℕ :=
  match L.getLast? with
  | none => 0
  | some p => p.2 - p.1

/-- Finset of parallelogram polyominoes of size `n` whose top row has width `k`. -/
def polyWidthFinset (k n : ℕ) : Finset (List (ℕ × ℕ)) :=
  (polyFinset n).filter (fun L => lastWidth L = k)

/-- Number of parallelogram polyominoes of size `n` with top-row width `k`. -/
def p (k n : ℕ) : ℕ := (polyWidthFinset k n).card

lemma a_zero : a 0 = 1 := by
  rw [← card_skewFinset]
  have h : skewFinset 0 = {[]} := by
    ext L
    rw [mem_skewFinset, Finset.mem_singleton]
    constructor
    · intro hL
      have hlen := length_le_rowSum hL.2.1
      rw [hL.1] at hlen
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    · rintro rfl
      exact ⟨rfl, by simp, trivial, by simp⟩
  rw [h, Finset.card_singleton]

lemma c_zero : c 0 = 0 := by
  unfold c
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro L hL
  rw [mem_polyFinset] at hL
  have hlen := length_le_rowSum hL.1.2.1
  rw [hL.1.1] at hlen
  exact hL.2.1 (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen))

lemma p_eq_zero_of_zero_left (n : ℕ) : p 0 n = 0 := by
  unfold p
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro L hL
  rw [polyWidthFinset, Finset.mem_filter, mem_polyFinset] at hL
  cases hlast : L.getLast? with
  | none => exact hL.1.2.1 (List.getLast?_eq_none_iff.mp hlast)
  | some x =>
    have hx : x ∈ L := List.mem_of_getLast? hlast
    have hlt := hL.1.1.2.1 x hx
    have hw : x.2 - x.1 = 0 := by simpa [lastWidth, hlast] using hL.2
    omega

lemma p_eq_zero_of_lt {k n : ℕ} (h : n < k) : p k n = 0 := by
  unfold p
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro L hL
  rw [polyWidthFinset, Finset.mem_filter, mem_polyFinset] at hL
  cases hlast : L.getLast? with
  | none => exact hL.1.2.1 (List.getLast?_eq_none_iff.mp hlast)
  | some x =>
    have hx : x ∈ L := List.mem_of_getLast? hlast
    have hw : x.2 - x.1 = k := by simpa [lastWidth, hlast] using hL.2
    have hle : x.2 - x.1 ≤ rowSum L := by
      rw [rowSum]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [hL.1.1.1] at hle
    omega

lemma c_eq_sum_p {n : ℕ} (_hn : 1 ≤ n) :
    c n = ∑ k ∈ Finset.Icc 1 n, p k n := by
  unfold c p polyWidthFinset
  rw [Finset.card_eq_sum_card_fiberwise (f := lastWidth)]
  intro L hL
  rw [Finset.mem_coe, mem_polyFinset] at hL
  rw [Finset.mem_coe, Finset.mem_Icc]
  cases hlast : L.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hL.2.1
  | some x =>
    have hx : x ∈ L := List.mem_of_getLast? hlast
    have hlt := hL.1.2.1 x hx
    have hle : x.2 - x.1 ≤ rowSum L := by
      rw [rowSum]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [hL.1.1] at hle
    simp only [lastWidth, hlast]
    omega

/-- Split a bottom-to-top skew diagram at the first touch point `y.1 = x.2`. -/
def splitPoly : List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: t =>
    if y.1 < x.2 then
      let pq := splitPoly (y :: t)
      (x :: pq.1, pq.2)
    else
      ([x], y :: t)

lemma splitPoly_spec :
    ∀ L : List (ℕ × ℕ),
      (splitPoly L).1 ++ (splitPoly L).2 = L ∧
      (L ≠ [] → (splitPoly L).1 ≠ []) ∧
      ChainRel (fun x y => y.1 < x.2) (splitPoly L).1 ∧
      (∀ x y, (splitPoly L).1.getLast? = some x → (splitPoly L).2.head? = some y → ¬ (y.1 < x.2))
  | [] => by simp [splitPoly, ChainRel]
  | [x] => by simp [splitPoly, ChainRel]
  | x :: y :: t => by
    simp only [splitPoly]
    split_ifs with hxy
    · rcases splitPoly_spec (y :: t) with ⟨happ, hne, hch, hbd⟩
      have hne' : (splitPoly (y :: t)).1 ≠ [] := hne (by simp)
      refine ⟨by simpa using happ, by simp, ?_, ?_⟩
      · cases h1 : (splitPoly (y :: t)).1 with
        | nil => exact absurd h1 hne'
        | cons z zs =>
          have hz : z = y := by
            have := happ
            rw [h1] at this
            simpa using congrArg List.head? this
          subst hz
          rw [h1] at hch
          exact ⟨hxy, hch⟩
      · intro a b ha hb
        have ha' : (splitPoly (y :: t)).1.getLast? = some a := by
          cases h1 : (splitPoly (y :: t)).1 with
          | nil => exact absurd h1 hne'
          | cons z zs =>
            rw [h1] at ha
            simpa using ha
        exact hbd a b ha' hb
    · refine ⟨rfl, by simp, trivial, ?_⟩
      intro a b ha hb
      simp only [List.getLast?_singleton, Option.some.injEq] at ha
      simp only [List.head?_cons, Option.some.injEq] at hb
      subst ha; subst hb
      exact hxy

lemma splitPoly_append :
    ∀ P Q : List (ℕ × ℕ),
      P ≠ [] →
      ChainRel (fun x y => y.1 < x.2) P →
      (∀ x y, P.getLast? = some x → Q.head? = some y → ¬ (y.1 < x.2)) →
      splitPoly (P ++ Q) = (P, Q)
  | [], _, hne, _, _ => absurd rfl hne
  | [x], [], _, _, _ => by simp [splitPoly]
  | [x], y :: t, _, _, hbd => by
    have hnot : ¬ (y.1 < x.2) := hbd x y (by simp) (by simp)
    simp [splitPoly, hnot]
  | x :: y :: t, Q, _, ⟨hxy, hch⟩, hbd => by
    have ih := splitPoly_append (y :: t) Q (by simp) hch (fun a b ha hb => by
      exact hbd a b (by simpa using ha) hb)
    simp only [List.cons_append, splitPoly, hxy, ↓reduceIte]
    rw [← List.cons_append, ih]

def shiftUp (s : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun q => (q.1 + s, q.2 + s))

def shiftDown (s : ℕ) (L : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  L.map (fun q => (q.1 - s, q.2 - s))

lemma rowSum_shiftUp (s : ℕ) (L : List (ℕ × ℕ)) : rowSum (shiftUp s L) = rowSum L := by
  simp [rowSum, shiftUp, List.map_map, Function.comp_def, Nat.add_sub_add_right]

lemma a_recurrence {n : ℕ} (hn : 1 ≤ n) :
    a n = ∑ k ∈ Finset.Icc 1 n, c k * a (n - k) := by
  rw [← card_skewFinset]
  have hdisj : (Finset.Icc 1 n : Set ℕ).PairwiseDisjoint
      (fun k => ((polyFinset k) ×ˢ (skewFinset (n - k))).image
        (fun pq => pq.1 ++ shiftUp (pq.1.getLast?.map Prod.snd |>.getD 0) pq.2)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro L hL1 hL2
    rw [Finset.mem_image] at hL1 hL2
    rcases hL1 with ⟨⟨P₁, Q₁⟩, h1, rfl⟩
    rcases hL2 with ⟨⟨P₂, Q₂⟩, h2, heq⟩
    rw [Finset.mem_product, mem_polyFinset, mem_skewFinset] at h1 h2
    have hsp1 : splitPoly (P₁ ++ shiftUp (P₁.getLast?.map Prod.snd |>.getD 0) Q₁) =
        (P₁, shiftUp (P₁.getLast?.map Prod.snd |>.getD 0) Q₁) := by
      apply splitPoly_append P₁ _ h1.1.2.1 h1.1.2.2
      intro x y hx hy
      cases Q₁ with
      | nil => simp [shiftUp] at hy
      | cons q qt =>
        simp only [shiftUp, List.map_cons, List.head?_cons, Option.some.injEq] at hy
        have hq0 : q.1 = 0 := h1.2.2.2.2 q qt rfl
        rw [← hy, hx]
        simp [hq0]
    have hsp2 : splitPoly (P₂ ++ shiftUp (P₂.getLast?.map Prod.snd |>.getD 0) Q₂) =
        (P₂, shiftUp (P₂.getLast?.map Prod.snd |>.getD 0) Q₂) := by
      apply splitPoly_append P₂ _ h2.1.2.1 h2.1.2.2
      intro x y hx hy
      cases Q₂ with
      | nil => simp [shiftUp] at hy
      | cons q qt =>
        simp only [shiftUp, List.map_cons, List.head?_cons, Option.some.injEq] at hy
        have hq0 : q.1 = 0 := h2.2.2.2.2 q qt rfl
        rw [← hy, hx]
        simp [hq0]
    dsimp only at heq
    rw [heq, hsp1] at hsp2
    have hPeq : P₁ = P₂ := congrArg Prod.fst hsp2
    have hk : k₁ = k₂ := by
      rw [← h1.1.1.1, hPeq, h2.1.1.1]
    exact hne hk
  have hunion : skewFinset n = (Finset.Icc 1 n).biUnion
      (fun k => ((polyFinset k) ×ˢ (skewFinset (n - k))).image
        (fun pq => pq.1 ++ shiftUp (pq.1.getLast?.map Prod.snd |>.getD 0) pq.2)) := by
    ext L
    rw [mem_skewFinset, Finset.mem_biUnion]
    constructor
    · intro hL
      have hLne : L ≠ [] := by
        intro hnil
        have hsum0 := hL.1
        rw [hnil, rowSum_nil] at hsum0
        omega
      set P := (splitPoly L).1
      set R := (splitPoly L).2
      rcases splitPoly_spec L with ⟨happ, hPne', hPch, hbd⟩
      have hPne : P ≠ [] := hPne' hLne
      set k := rowSum P
      have hch_app := (chainRel_append_iff P R).mp (by rw [happ]; exact hL.2.2.1)
      have hP_pos : ∀ q ∈ P, q.1 < q.2 := fun q hq =>
        hL.2.1 q (by rw [← happ]; exact List.mem_append_left _ hq)
      have hP_head : ∀ x t, P = x :: t → x.1 = 0 := by
        intro x t hPeq
        have hLeq : L = x :: (t ++ R) := by
          rw [← happ]
          change P ++ R = x :: (t ++ R)
          rw [hPeq]; rfl
        exact hL.2.2.2 x (t ++ R) hLeq
      have hP_poly : IsPoly k P := ⟨⟨rfl, hP_pos, hch_app.1, hP_head⟩, hPne, hPch⟩
      have hk_pos : 1 ≤ k := by
        have h1 := length_le_rowSum hP_pos
        have h2 : 1 ≤ P.length := List.length_pos_iff.mpr hPne
        omega
      have hsum_add : k + rowSum R = n := by
        rw [← hL.1, ← happ, rowSum_append]
      have hk_le : k ≤ n := by omega
      cases hlast : P.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hPne
      | some x =>
        set s := x.2
        set Q := shiftDown s R
        have hR_ge : ∀ q ∈ R, s ≤ q.1 := by
          cases hR : R with
          | nil => intro q hq; simp at hq
          | cons y yt =>
            have hstep := hch_app.2.2 x y hlast (by rw [hR]; rfl)
            have hnot := hbd x y hlast (by change R.head? = some y; rw [hR]; rfl)
            have hy1 : y.1 = s := by omega
            intro q hq
            rw [List.mem_iff_getElem] at hq
            rcases hq with ⟨i, hi, rfl⟩
            have hchR : ChainRel (fun a b : ℕ × ℕ => a.1 ≤ b.1) (y :: yt) := by
              rw [← hR]
              exact chainRel_mono (fun _ _ h => h.1) hch_app.2.1
            have hmono := chainRel_trans_getElem (R := fun a b : ℕ × ℕ => a.1 ≤ b.1)
              (fun _ _ _ h1 h2 => le_trans h1 h2) (fun _ => le_rfl) hchR
            have := hmono 0 i (by simp) hi (Nat.zero_le i)
            simpa [hy1] using this
        have hR_eq : shiftUp s Q = R := by
          simp only [Q, shiftUp, shiftDown, List.map_map]
          conv_rhs => rw [← List.map_id R]
          apply List.map_congr_left
          intro q hq
          have hs1 : s ≤ q.1 := hR_ge q hq
          have hs2 : q.1 < q.2 := hL.2.1 q (by rw [← happ]; exact List.mem_append_right _ hq)
          ext <;> simp <;> omega
        have hQ_skew : IsSkew (n - k) Q := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · have : rowSum Q = rowSum R := by
              rw [← hR_eq, rowSum_shiftUp]
            omega
          · intro q hq
            dsimp only [Q, shiftDown] at hq
            rw [List.mem_map] at hq
            rcases hq with ⟨r, hr, rfl⟩
            have h1 := hR_ge r hr
            have h2 := hL.2.1 r (by rw [← happ]; exact List.mem_append_right _ hr)
            dsimp only
            omega
          · have hmemR : ∀ q ∈ R, q ∈ L := fun q hq => by
              rw [← happ]; exact List.mem_append_right _ hq
            dsimp only [Q, shiftDown]
            rw [chainRel_map, chainRel_getElem_iff]
            intro i hi
            have hstep := (chainRel_getElem_iff R).mp hch_app.2.1 i hi
            have h1 := hR_ge R[i] (List.getElem_mem _)
            have h2 := hR_ge R[i + 1] (List.getElem_mem _)
            have hp1 := hL.2.1 R[i] (hmemR _ (List.getElem_mem _))
            have hp2 := hL.2.1 R[i + 1] (hmemR _ (List.getElem_mem _))
            dsimp only
            omega
          · intro q qt hqt
            cases hR : R with
            | nil =>
              dsimp only [Q, shiftDown] at hqt
              rw [hR] at hqt
              simp at hqt
            | cons y yt =>
              dsimp only [Q, shiftDown] at hqt
              rw [hR, List.map_cons, List.cons.injEq] at hqt
              have hstep := hch_app.2.2 x y hlast (by rw [hR]; rfl)
              have hnot := hbd x y hlast (by change R.head? = some y; rw [hR]; rfl)
              have hy1 : y.1 = s := by omega
              rw [← hqt.1]
              simp [hy1]
        refine ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨(P, Q), Finset.mem_product.mpr ⟨mem_polyFinset.mpr hP_poly, mem_skewFinset.mpr hQ_skew⟩, ?_⟩
        simpa [hlast, s, hR_eq] using happ
    · rintro ⟨k, hk, hmem⟩
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨⟨P, Q⟩, hPQ, rfl⟩
      rw [Finset.mem_product, mem_polyFinset, mem_skewFinset] at hPQ
      rcases hPQ with ⟨hP, hQ⟩
      cases hlast : P.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hP.2.1
      | some x =>
        simp only [Option.map_some, Option.getD_some]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [rowSum_append, rowSum_shiftUp, hP.1.1, hQ.1]
          omega
        · intro q hq
          rw [List.mem_append] at hq
          rcases hq with hqP | hqQ
          · exact hP.1.2.1 q hqP
          · rw [shiftUp, List.mem_map] at hqQ
            rcases hqQ with ⟨r, hr, rfl⟩
            have := hQ.2.1 r hr
            dsimp only
            omega
        · rw [chainRel_append_iff]
          refine ⟨hP.1.2.2.1, ?_, ?_⟩
          · rw [shiftUp, chainRel_map]
            exact chainRel_mono (fun a b h => by dsimp only; omega) hQ.2.2.1
          · intro a b ha hb
            rw [hlast, Option.some.injEq] at ha
            subst ha
            cases Q with
            | nil => simp [shiftUp] at hb
            | cons q qt =>
              simp only [shiftUp, List.map_cons, List.head?_cons, Option.some.injEq] at hb
              subst hb
              have hq0 : q.1 = 0 := hQ.2.2.2 q qt rfl
              have hqlt : q.1 < q.2 := hQ.2.1 q List.mem_cons_self
              have hxlt : x.1 < x.2 := hP.1.2.1 x (List.mem_of_getLast? hlast)
              dsimp only
              omega
        · intro a t hat
          cases P with
          | nil => exact absurd rfl hP.2.1
          | cons y yt =>
            simp only [List.cons_append, List.cons.injEq] at hat
            rw [← hat.1]
            exact hP.1.2.2.2 y yt rfl
  rw [hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.card_image_of_injOn, Finset.card_product]
  · rw [card_skewFinset]; rfl
  · intro pq₁ hpq₁ pq₂ hpq₂ heq
    dsimp only at heq
    rw [Finset.mem_coe, Finset.mem_product, mem_polyFinset, mem_skewFinset] at hpq₁ hpq₂
    have hsp1 : splitPoly (pq₁.1 ++ shiftUp (pq₁.1.getLast?.map Prod.snd |>.getD 0) pq₁.2) =
        (pq₁.1, shiftUp (pq₁.1.getLast?.map Prod.snd |>.getD 0) pq₁.2) := by
      apply splitPoly_append pq₁.1 _ hpq₁.1.2.1 hpq₁.1.2.2
      intro x y hx hy
      cases hq : pq₁.2 with
      | nil => simp [hq, shiftUp] at hy
      | cons q qt =>
        rw [hq] at hy
        simp only [shiftUp, List.map_cons, List.head?_cons, Option.some.injEq] at hy
        have hq0 : q.1 = 0 := hpq₁.2.2.2.2 q qt hq
        rw [← hy, hx]
        simp [hq0]
    have hsp2 : splitPoly (pq₂.1 ++ shiftUp (pq₂.1.getLast?.map Prod.snd |>.getD 0) pq₂.2) =
        (pq₂.1, shiftUp (pq₂.1.getLast?.map Prod.snd |>.getD 0) pq₂.2) := by
      apply splitPoly_append pq₂.1 _ hpq₂.1.2.1 hpq₂.1.2.2
      intro x y hx hy
      cases hq : pq₂.2 with
      | nil => simp [hq, shiftUp] at hy
      | cons q qt =>
        rw [hq] at hy
        simp only [shiftUp, List.map_cons, List.head?_cons, Option.some.injEq] at hy
        have hq0 : q.1 = 0 := hpq₂.2.2.2.2 q qt hq
        rw [← hy, hx]
        simp [hq0]
    rw [heq, hsp2] at hsp1
    have h1 : pq₁.1 = pq₂.1 := (Prod.mk.inj hsp1).1.symm
    have h2 : shiftUp (pq₁.1.getLast?.map Prod.snd |>.getD 0) pq₁.2 =
        shiftUp (pq₂.1.getLast?.map Prod.snd |>.getD 0) pq₂.2 := (Prod.mk.inj hsp1).2.symm
    rw [h1] at h2
    have hinj : Function.Injective (fun q : ℕ × ℕ =>
        (q.1 + (pq₂.1.getLast?.map Prod.snd |>.getD 0),
         q.2 + (pq₂.1.getLast?.map Prod.snd |>.getD 0))) := by
      intro a b hab
      ext <;> [exact Nat.add_right_cancel (congrArg Prod.fst hab);
               exact Nat.add_right_cancel (congrArg Prod.snd hab)]
    exact Prod.ext h1 (List.map_injective_iff.mpr hinj h2)

/-- Top-row peeling recurrence for parallelogram polyominoes. -/
lemma p_recurrence {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    p k n = (if k = n then 1 else 0) +
      ∑ j ∈ Finset.Icc 1 (n - k), min k j * p j (n - k) := by
  unfold p
  have hpart : (polyWidthFinset k n).card =
      ((polyWidthFinset k n).filter (fun L => L.length = 1)).card +
      ((polyWidthFinset k n).filter (fun L => ¬ (L.length = 1))).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  rw [hpart]
  congr 1
  · -- Length 1 case: L = [(0, k)] iff k = n
    by_cases heq : k = n
    · subst heq
      rw [if_pos rfl]
      have hsing : (polyWidthFinset k k).filter (fun L => L.length = 1) = {[(0, k)]} := by
        ext L
        simp only [Finset.mem_filter, polyWidthFinset, mem_polyFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨⟨⟨hsum, hpos, _, hhead⟩, _, _⟩, hw⟩, hlen⟩
          rcases List.length_eq_one_iff.mp hlen with ⟨x, rfl⟩
          have hx0 : x.1 = 0 := hhead x [] rfl
          have hxw : x.2 - x.1 = k := by simpa [lastWidth] using hw
          have hx2 : x.2 = k := by omega
          exact congrArg (fun a => [a]) (Prod.ext hx0 hx2)
        · rintro rfl
          refine ⟨⟨⟨⟨by simp [rowSum], by simp; omega, trivial, by simp⟩,
            by simp, trivial⟩, by simp [lastWidth]⟩, rfl⟩
      rw [hsing, Finset.card_singleton]
    · rw [if_neg heq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro L hL
      simp only [Finset.mem_filter, polyWidthFinset, mem_polyFinset] at hL
      rcases List.length_eq_one_iff.mp hL.2 with ⟨x, rfl⟩
      have h1 : x.2 - x.1 = n := by simpa [rowSum] using hL.1.1.1.1
      have h2 : x.2 - x.1 = k := by simpa [lastWidth] using hL.1.2
      exact heq (by omega)
  · -- Length ≥ 2 case: peel off last row
    let S_j (j : ℕ) : Finset (List (ℕ × ℕ)) :=
      (polyWidthFinset j (n - k)).biUnion fun P' =>
        match P'.getLast? with
        | none => ∅
        | some q => (Finset.Ico (max q.1 (q.2 - k)) q.2).image (fun a => P' ++ [(a, a + k)])
    have hEq : (polyWidthFinset k n).filter (fun L => ¬ (L.length = 1)) =
        (Finset.Icc 1 (n - k)).biUnion S_j := by
      ext L
      simp only [Finset.mem_filter, polyWidthFinset, mem_polyFinset, Finset.mem_biUnion,
        Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hL, hLw⟩, hlen1⟩
        have hlen2 : 2 ≤ L.length := by
          have : 0 < L.length := List.length_pos_iff.mpr hL.2.1
          omega
        set P' := L.dropLast
        cases hlast : L.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hL.2.1
        | some x =>
          have hL_eq : P' ++ [x] = L := by
            have := List.dropLast_append_getLast hL.2.1
            have hx : L.getLast hL.2.1 = x := by
              rw [List.getLast?_eq_some_getLast hL.2.1] at hlast
              exact Option.some.inj hlast
            simpa [P', hx] using this
          have hP'ne : P' ≠ [] := by
            intro hnil
            rw [hnil] at hL_eq
            have : L.length = 1 := by rw [← hL_eq]; simp
            exact hlen1 this
          have hxw : x.2 - x.1 = k := by simpa [lastWidth, hlast] using hLw
          have hxlt : x.1 < x.2 := hL.1.2.1 x (List.mem_of_getLast? hlast)
          have hx2 : x.2 = x.1 + k := by omega
          have hch1 := (chainRel_append_iff P' [x]).mp (by rw [hL_eq]; exact hL.1.2.2.1)
          have hch2 := (chainRel_append_iff P' [x]).mp (by rw [hL_eq]; exact hL.2.2)
          have hP'sum : rowSum P' = n - k := by
            have := hL.1.1
            rw [← hL_eq, rowSum_append, rowSum_cons, rowSum_nil] at this
            omega
          have hP'head : ∀ y t, P' = y :: t → y.1 = 0 := by
            intro y t hP'eq
            have hLeq : L = y :: (t ++ [x]) := by rw [← hL_eq, hP'eq]; rfl
            exact hL.1.2.2.2 y (t ++ [x]) hLeq
          have hP'poly : IsPoly (n - k) P' :=
            ⟨⟨hP'sum, fun q hq => hL.1.2.1 q (by rw [← hL_eq]; exact List.mem_append_left _ hq),
              hch1.1, hP'head⟩, hP'ne, hch2.1⟩
          cases hP'last : P'.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hP'last) hP'ne
          | some q =>
            set j := q.2 - q.1
            have hqlt : q.1 < q.2 := hP'poly.1.2.1 q (List.mem_of_getLast? hP'last)
            have hj_le : j ≤ n - k := by
              have hle : q.2 - q.1 ≤ rowSum P' := by
                rw [rowSum]
                exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, List.mem_of_getLast? hP'last, rfl⟩)
              omega
            refine ⟨j, ⟨by omega, hj_le⟩, ?_⟩
            simp only [S_j, Finset.mem_biUnion, polyWidthFinset, Finset.mem_filter, mem_polyFinset]
            refine ⟨P', ⟨hP'poly, by simp [lastWidth, hP'last, j]⟩, ?_⟩
            simp only [hP'last, Finset.mem_image, Finset.mem_Ico]
            have hstep1 := hch1.2.2 q x hP'last (by simp)
            have hstep2 := hch2.2.2 q x hP'last (by simp)
            refine ⟨x.1, ⟨max_le hstep1.1 (by omega), hstep2⟩, ?_⟩
            have hx_eq : (x.1, x.1 + k) = x := Prod.ext rfl hx2.symm
            rw [hx_eq, hL_eq]
      · rintro ⟨j, ⟨hj1, hjnk⟩, hmem⟩
        simp only [S_j, Finset.mem_biUnion, polyWidthFinset, Finset.mem_filter, mem_polyFinset] at hmem
        rcases hmem with ⟨P', ⟨hP', hP'w⟩, hmem2⟩
        cases hP'last : P'.getLast? with
        | none => simp [hP'last] at hmem2
        | some q =>
          simp only [hP'last, Finset.mem_image, Finset.mem_Ico] at hmem2
          rcases hmem2 with ⟨a, ⟨ha1, ha2⟩, rfl⟩
          have hP'ne : P' ≠ [] := hP'.2.1
          have hqlt : q.1 < q.2 := hP'.1.2.1 q (List.mem_of_getLast? hP'last)
          have ha_ge1 : q.1 ≤ a := le_trans (le_max_left _ _) ha1
          have ha_ge2 : q.2 - k ≤ a := le_trans (le_max_right _ _) ha1
          refine ⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, by simp, ?_⟩, ?_⟩, ?_⟩
          · rw [rowSum_append, rowSum_cons, rowSum_nil, hP'.1.1]
            omega
          · intro r hr
            rw [List.mem_append, List.mem_singleton] at hr
            rcases hr with hrP | rfl
            · exact hP'.1.2.1 r hrP
            · dsimp only; omega
          · rw [chainRel_append_iff]
            refine ⟨hP'.1.2.2.1, trivial, ?_⟩
            intro x y hx hy
            rw [hP'last, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.some.injEq] at hy
            subst hx; subst hy
            dsimp only
            omega
          · intro x t hxt
            cases P' with
            | nil => exact absurd rfl hP'ne
            | cons y yt =>
              simp only [List.cons_append, List.cons.injEq] at hxt
              rw [← hxt.1]
              exact hP'.1.2.2.2 y yt rfl
          · rw [chainRel_append_iff]
            refine ⟨hP'.2.2, trivial, ?_⟩
            intro x y hx hy
            rw [hP'last, Option.some.injEq] at hx
            simp only [List.head?_cons, Option.some.injEq] at hy
            subst hx; subst hy
            exact ha2
          · simp [lastWidth]
          · have : 1 ≤ P'.length := List.length_pos_iff.mpr hP'ne
            simp only [List.length_append, List.length_singleton]
            omega
    rw [hEq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      dsimp only [S_j]
      rw [Finset.card_biUnion]
      · have hsum_const : ∑ P' ∈ polyWidthFinset j (n - k),
            (match P'.getLast? with
              | none => (∅ : Finset (List (ℕ × ℕ)))
              | some q => (Finset.Ico (max q.1 (q.2 - k)) q.2).image
                  (fun a => P' ++ [(a, a + k)])).card =
            ∑ P' ∈ polyWidthFinset j (n - k), min k j := by
          refine Finset.sum_congr rfl fun P' hP' => ?_
          rw [polyWidthFinset, Finset.mem_filter, mem_polyFinset] at hP'
          cases hlast : P'.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hP'.1.2.1
          | some q =>
            have hqw : q.2 - q.1 = j := by simpa [lastWidth, hlast] using hP'.2
            have hqlt : q.1 < q.2 := hP'.1.1.2.1 q (List.mem_of_getLast? hlast)
            rw [Finset.card_image_of_injective]
            · rw [Nat.card_Ico]
              omega
            · intro a b hab
              have := List.append_cancel_left hab
              simp only [List.cons.injEq, Prod.mk.injEq, and_true] at this
              exact this.1
        rw [hsum_const, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro P₁ _ P₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L h1 h2
        cases hlast1 : P₁.getLast? with
        | none => simp [hlast1] at h1
        | some q₁ =>
          cases hlast2 : P₂.getLast? with
          | none => simp [hlast2] at h2
          | some q₂ =>
            simp only [hlast1, Finset.mem_image] at h1
            simp only [hlast2, Finset.mem_image] at h2
            rcases h1 with ⟨a₁, _, rfl⟩
            rcases h2 with ⟨a₂, _, heq⟩
            have hdrop := congrArg List.dropLast heq
            simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
              List.dropLast_singleton, List.append_nil] at hdrop
            exact hne hdrop.symm
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro L h1 h2
      simp only [S_j, Finset.mem_biUnion, polyWidthFinset, Finset.mem_filter] at h1 h2
      rcases h1 with ⟨P₁, ⟨_, hw1⟩, h1'⟩
      rcases h2 with ⟨P₂, ⟨_, hw2⟩, h2'⟩
      cases hlast1 : P₁.getLast? with
      | none => simp [hlast1] at h1'
      | some q₁ =>
        cases hlast2 : P₂.getLast? with
        | none => simp [hlast2] at h2'
        | some q₂ =>
          simp only [hlast1, Finset.mem_image] at h1'
          simp only [hlast2, Finset.mem_image] at h2'
          rcases h1' with ⟨a₁, _, rfl⟩
          rcases h2' with ⟨a₂, _, heq⟩
          have hdrop := congrArg List.dropLast heq
          simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
            List.dropLast_singleton, List.append_nil] at hdrop
          rw [hdrop] at hw2
          exact hne (hw1.symm.trans hw2)

/-! ## Part 2: Power series and combinatorial equations -/

noncomputable def A : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (a n : ℚ))

noncomputable def C : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (c n : ℚ))

noncomputable def P (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (p k n : ℚ))

noncomputable def S (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n =>
    (if n = 0 then (1 : ℚ) else 0) +
      ∑ j ∈ Finset.Icc 1 n, ((min k j : ℕ) : ℚ) * (p j n : ℚ))

lemma coeff_A (n : ℕ) : PowerSeries.coeff n A = (a n : ℚ) := by
  simp [A]

lemma coeff_C (n : ℕ) : PowerSeries.coeff n C = (c n : ℚ) := by
  simp [C]

lemma coeff_P (k n : ℕ) : PowerSeries.coeff n (P k) = (p k n : ℚ) := by
  simp [P]

lemma coeff_S (k n : ℕ) :
    PowerSeries.coeff n (S k) =
      (if n = 0 then (1 : ℚ) else 0) +
        ∑ j ∈ Finset.Icc 1 n, ((min k j : ℕ) : ℚ) * (p j n : ℚ) := by
  simp [S]

lemma S_zero : S 0 = 1 := by
  ext n
  rw [coeff_S, PowerSeries.coeff_one]
  simp

lemma S_one : S 1 = 1 + C := by
  ext n
  rw [coeff_S, map_add, PowerSeries.coeff_one, coeff_C]
  cases n with
  | zero => simp [c_zero]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    have hsum : ∑ j ∈ Finset.Icc 1 (n + 1), ((min 1 j : ℕ) : ℚ) * (p j (n + 1) : ℚ) =
        ∑ j ∈ Finset.Icc 1 (n + 1), (p j (n + 1) : ℚ) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      rw [Nat.min_eq_left hj1]
      simp
    rw [hsum, ← Nat.cast_sum, ← c_eq_sum_p (Nat.succ_pos n)]

lemma A_mul_one_sub_C' : A * (1 - C) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_A, PowerSeries.coeff_one, PowerSeries.coeff_mul]
  cases n with
  | zero =>
    simp [a_zero, c_zero, coeff_A, coeff_C]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i A * PowerSeries.coeff j C)]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_A, coeff_C, c_zero, Nat.cast_zero, mul_zero, add_zero]
    have hsum : ∑ k ∈ Finset.range (n + 1), (a k : ℚ) * (c (n + 1 - k) : ℚ) =
        ∑ k ∈ Finset.Icc 1 (n + 1), ((c k * a (n + 1 - k) : ℕ) : ℚ) := by
      symm
      refine Finset.sum_bij (fun k _ => n + 1 - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨n + 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have : n + 1 - (n + 1 - k) = k := by omega
        rw [this, Nat.cast_mul, mul_comm]
    rw [hsum, ← Nat.cast_sum, ← a_recurrence (Nat.succ_pos n), sub_self]

lemma P_eq_X_pow_mul_S {k : ℕ} (hk : 1 ≤ k) :
    P k = PowerSeries.X ^ k * S k := by
  ext n
  rw [coeff_P, PowerSeries.coeff_X_pow_mul']
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, coeff_S, p_recurrence hk hkn]
    push_cast
    congr 1
    by_cases heq : k = n
    · subst heq; simp
    · have hne : n - k ≠ 0 := by omega
      simp [heq, hne]
  · rw [if_neg hkn, p_eq_zero_of_lt (not_le.mp hkn), Nat.cast_zero]

lemma S_recurrence {k : ℕ} (hk : 1 ≤ k) :
    S (k + 1) - 2 * S k + S (k - 1) = -PowerSeries.X ^ k * S k := by
  rw [neg_mul, ← P_eq_X_pow_mul_S hk]
  ext n
  have h2coeff : PowerSeries.coeff n (2 * S k) = 2 * PowerSeries.coeff n (S k) := by
    rw [two_mul, map_add, two_mul]
  simp only [map_add, map_sub, map_neg, h2coeff, coeff_S, coeff_P]
  have h0 : ((if n = 0 then (1 : ℚ) else 0) - 2 * (if n = 0 then (1 : ℚ) else 0) +
      (if n = 0 then (1 : ℚ) else 0)) = 0 := by ring
  have hsum : (∑ j ∈ Finset.Icc 1 n, ((min (k + 1) j : ℕ) : ℚ) * (p j n : ℚ)) -
      2 * (∑ j ∈ Finset.Icc 1 n, ((min k j : ℕ) : ℚ) * (p j n : ℚ)) +
      (∑ j ∈ Finset.Icc 1 n, ((min (k - 1) j : ℕ) : ℚ) * (p j n : ℚ)) =
      ∑ j ∈ Finset.Icc 1 n,
        ((((min (k + 1) j : ℕ) : ℚ) - 2 * ((min k j : ℕ) : ℚ) + ((min (k - 1) j : ℕ) : ℚ)) *
          (p j n : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hterm : ∀ j ∈ Finset.Icc 1 n,
      ((((min (k + 1) j : ℕ) : ℚ) - 2 * ((min k j : ℕ) : ℚ) + ((min (k - 1) j : ℕ) : ℚ)) *
        (p j n : ℚ)) =
      if j = k then -(p k n : ℚ) else 0 := by
    intro j _
    by_cases hjk : j = k
    · subst hjk
      have h1 : min (j + 1) j = j := Nat.min_eq_right (Nat.le_succ j)
      have h2 : min j j = j := Nat.min_self j
      have h3 : min (j - 1) j = j - 1 := Nat.min_eq_left (Nat.sub_le j 1)
      rw [h1, h2, h3, if_pos rfl, Nat.cast_sub hk]
      push_cast
      ring
    · rw [if_neg hjk]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have h1 : min (k + 1) j = j := Nat.min_eq_right (by omega)
        have h2 : min k j = j := Nat.min_eq_right (by omega)
        have h3 : min (k - 1) j = j := Nat.min_eq_right (by omega)
        rw [h1, h2, h3]
        ring
      · have h1 : min (k + 1) j = k + 1 := Nat.min_eq_left (by omega)
        have h2 : min k j = k := Nat.min_eq_left (by omega)
        have h3 : min (k - 1) j = k - 1 := Nat.min_eq_left (by omega)
        rw [h1, h2, h3, Nat.cast_sub hk]
        push_cast
        ring
  calc ((if n = 0 then (1 : ℚ) else 0) + ∑ j ∈ Finset.Icc 1 n, ((min (k + 1) j : ℕ) : ℚ) * (p j n : ℚ)) -
        2 * ((if n = 0 then (1 : ℚ) else 0) + ∑ j ∈ Finset.Icc 1 n, ((min k j : ℕ) : ℚ) * (p j n : ℚ)) +
        ((if n = 0 then (1 : ℚ) else 0) + ∑ j ∈ Finset.Icc 1 n, ((min (k - 1) j : ℕ) : ℚ) * (p j n : ℚ))
      = ((if n = 0 then (1 : ℚ) else 0) - 2 * (if n = 0 then (1 : ℚ) else 0) +
          (if n = 0 then (1 : ℚ) else 0)) +
        ((∑ j ∈ Finset.Icc 1 n, ((min (k + 1) j : ℕ) : ℚ) * (p j n : ℚ)) -
          2 * (∑ j ∈ Finset.Icc 1 n, ((min k j : ℕ) : ℚ) * (p j n : ℚ)) +
          (∑ j ∈ Finset.Icc 1 n, ((min (k - 1) j : ℕ) : ℚ) * (p j n : ℚ))) := by ring
    _ = ∑ j ∈ Finset.Icc 1 n, if j = k then -(p k n : ℚ) else 0 := by
        rw [h0, zero_add, hsum]
        exact Finset.sum_congr rfl hterm
    _ = -(p k n : ℚ) := by
        rw [Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · rw [Finset.mem_Icc] at hmem
          have hlt : n < k := by omega
          rw [p_eq_zero_of_lt hlt, Nat.cast_zero, neg_zero]

lemma coeff_S_stabilize {k n : ℕ} (h : n ≤ k) :
    PowerSeries.coeff n (S (k + 1) - S k) = 0 := by
  rw [map_sub, coeff_S, coeff_S]
  have hsum : ∑ j ∈ Finset.Icc 1 n, ((min (k + 1) j : ℕ) : ℚ) * (p j n : ℚ) =
      ∑ j ∈ Finset.Icc 1 n, ((min k j : ℕ) : ℚ) * (p j n : ℚ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
  rw [hsum, sub_self]

/-! ## Part 3: q-Pochhammer series `U a c` and identification `S k = U 0 k * (U 0 0)⁻¹` -/

lemma isUnit_of_constantCoeff_eq_one {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) : IsUnit f := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hf]
  exact isUnit_one

lemma mul_inv_cancel_of_constantCoeff_eq_one {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) : f * f⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel f (by rw [hf]; exact one_ne_zero)

lemma inv_mul_cancel_of_constantCoeff_eq_one {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) : f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact mul_inv_cancel_of_constantCoeff_eq_one hf

lemma constantCoeff_inv_of_eq_one {f : PowerSeries ℚ}
    (hf : PowerSeries.constantCoeff f = 1) : PowerSeries.constantCoeff f⁻¹ = 1 := by
  simp [hf]

/-- Finite q-Pochhammer symbol `(X; X)_n = ∏_{j=1}^n (1 - X^j)`. -/
noncomputable def qPoch (n : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ j)

lemma qPoch_zero : qPoch 0 = 1 := by
  simp [qPoch]

lemma qPoch_succ (n : ℕ) : qPoch (n + 1) = qPoch n * (1 - PowerSeries.X ^ (n + 1)) := by
  unfold qPoch
  rw [Finset.prod_Icc_succ_top (Nat.succ_pos n)]

lemma constantCoeff_qPoch (n : ℕ) : PowerSeries.constantCoeff (qPoch n) = 1 := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [qPoch_succ, map_mul, ih, one_mul, map_sub, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (Nat.succ_ne_zero n), sub_zero]

lemma qPoch_inv_mul_one_sub (n : ℕ) :
    (qPoch (n + 1))⁻¹ * (1 - PowerSeries.X ^ (n + 1)) = (qPoch n)⁻¹ := by
  have h1 := mul_inv_cancel_of_constantCoeff_eq_one (constantCoeff_qPoch n)
  have h2 := mul_inv_cancel_of_constantCoeff_eq_one (constantCoeff_qPoch (n + 1))
  calc (qPoch (n + 1))⁻¹ * (1 - PowerSeries.X ^ (n + 1))
      = (qPoch n)⁻¹ * (qPoch n * (1 - PowerSeries.X ^ (n + 1)) * (qPoch (n + 1))⁻¹) := by
          rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_of_constantCoeff_eq_one (constantCoeff_qPoch n),
            one_mul, mul_comm]
    _ = (qPoch n)⁻¹ * (qPoch (n + 1) * (qPoch (n + 1))⁻¹) := by rw [← qPoch_succ]
    _ = (qPoch n)⁻¹ := by rw [h2, mul_one]

/-- The `m`-th term of the q-Bessel series `U a c`. -/
noncomputable def uTerm (a c m : ℕ) : PowerSeries ℚ :=
  (-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 + c * m) *
    (qPoch (m + a))⁻¹ * (qPoch m)⁻¹

lemma coeff_uTerm_eq_zero_of_lt {a c m n : ℕ} (h : n < m) :
    PowerSeries.coeff n (uTerm a c m) = 0 := by
  unfold uTerm
  have hexp : n < m * (m + 1) / 2 + c * m := by
    have hm : m ≤ m * (m + 1) / 2 := by
      have : 2 * m ≤ m * (m + 1) := by nlinarith
      omega
    omega
  have hmul : (-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 + c * m) *
      (qPoch (m + a))⁻¹ * (qPoch m)⁻¹ =
      PowerSeries.X ^ (m * (m + 1) / 2 + c * m) *
        ((-1 : PowerSeries ℚ) ^ m * (qPoch (m + a))⁻¹ * (qPoch m)⁻¹) := by ring
  rw [hmul, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hexp)]

/-- Two-parameter q-Bessel power series `U a c`. -/
noncomputable def U (a c : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff n (uTerm a c m))

lemma coeff_U_eq_sum {a c n N : ℕ} (hN : n ≤ N) :
    PowerSeries.coeff n (U a c) = ∑ m ∈ Finset.range (N + 1), PowerSeries.coeff n (uTerm a c m) := by
  simp only [U, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hN 1)) fun m _ hm => ?_
  rw [Finset.mem_range] at hm
  exact coeff_uTerm_eq_zero_of_lt (by omega)

lemma constantCoeff_U (a c : ℕ) : PowerSeries.constantCoeff (U a c) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_U_eq_sum le_rfl]
  simp only [Finset.range_one, Finset.sum_singleton, uTerm, pow_zero, mul_zero,
    Nat.zero_div, one_mul, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
    qPoch_zero, inv_one, map_one, mul_one]
  exact constantCoeff_inv_of_eq_one (constantCoeff_qPoch a)

lemma U_sub_right (a c : ℕ) :
    U a (c + 1) - U a c = PowerSeries.X ^ (c + 1) * U (a + 1) (c + 1) := by
  ext n
  rw [map_sub, coeff_U_eq_sum (Nat.le_succ n), coeff_U_eq_sum (Nat.le_succ n),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ']
  have h0 : PowerSeries.coeff n (uTerm a (c + 1) 0) - PowerSeries.coeff n (uTerm a c 0) = 0 := by
    simp [uTerm]
  rw [h0, add_zero]
  have hstep : ∀ m : ℕ, uTerm a (c + 1) (m + 1) - uTerm a c (m + 1) =
      PowerSeries.X ^ (c + 1) * uTerm (a + 1) (c + 1) m := by
    intro m
    unfold uTerm
    have hexp1 : (m + 1) * (m + 1 + 1) / 2 + (c + 1) * (m + 1) =
        ((m + 1) * (m + 1 + 1) / 2 + c * (m + 1)) + (m + 1) := by ring
    have hexp2 : (m + 1) * (m + 1 + 1) / 2 + c * (m + 1) =
        (c + 1) + (m * (m + 1) / 2 + (c + 1) * m) := by
      have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
        have h2 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
        rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
      rw [show m + 1 + 1 = m + 2 by ring, htri]
      ring
    have hma : m + 1 + a = m + (a + 1) := by omega
    rw [hexp1, pow_add PowerSeries.X, hma]
    calc (-1 : PowerSeries ℚ) ^ (m + 1) *
            (PowerSeries.X ^ ((m + 1) * (m + 1 + 1) / 2 + c * (m + 1)) * PowerSeries.X ^ (m + 1)) *
            (qPoch (m + (a + 1)))⁻¹ * (qPoch (m + 1))⁻¹ -
          (-1 : PowerSeries ℚ) ^ (m + 1) *
            PowerSeries.X ^ ((m + 1) * (m + 1 + 1) / 2 + c * (m + 1)) *
            (qPoch (m + (a + 1)))⁻¹ * (qPoch (m + 1))⁻¹
        = (-1 : PowerSeries ℚ) ^ m *
            PowerSeries.X ^ ((m + 1) * (m + 1 + 1) / 2 + c * (m + 1)) *
            (qPoch (m + (a + 1)))⁻¹ * ((qPoch (m + 1))⁻¹ * (1 - PowerSeries.X ^ (m + 1))) := by
              rw [pow_succ]; ring
      _ = (-1 : PowerSeries ℚ) ^ m *
            PowerSeries.X ^ ((c + 1) + (m * (m + 1) / 2 + (c + 1) * m)) *
            (qPoch (m + (a + 1)))⁻¹ * (qPoch m)⁻¹ := by
              rw [qPoch_inv_mul_one_sub, hexp2]
      _ = PowerSeries.X ^ (c + 1) *
            ((-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 + (c + 1) * m) *
              (qPoch (m + (a + 1)))⁻¹ * (qPoch m)⁻¹) := by
              rw [pow_add PowerSeries.X]; ring
  have hsum : ∑ m ∈ Finset.range (n + 1),
      (PowerSeries.coeff n (uTerm a (c + 1) (m + 1)) - PowerSeries.coeff n (uTerm a c (m + 1))) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n (PowerSeries.X ^ (c + 1) * uTerm (a + 1) (c + 1) m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_sub, hstep m]
  rw [hsum]
  by_cases hcn : c + 1 ≤ n
  · rw [PowerSeries.coeff_X_pow_mul', if_pos hcn, coeff_U_eq_sum (Nat.sub_le n (c + 1))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_X_pow_mul', if_pos hcn]
  · rw [PowerSeries.coeff_X_pow_mul', if_neg hcn]
    apply Finset.sum_eq_zero
    intro m _
    rw [PowerSeries.coeff_X_pow_mul', if_neg hcn]

lemma U_sub_left (a c : ℕ) :
    U (a + 1) c - U a c = PowerSeries.X ^ (a + 1) * U (a + 1) (c + 1) := by
  ext n
  rw [map_sub, coeff_U_eq_sum le_rfl, coeff_U_eq_sum le_rfl, ← Finset.sum_sub_distrib]
  have hstep : ∀ m : ℕ, uTerm (a + 1) c m - uTerm a c m =
      PowerSeries.X ^ (a + 1) * uTerm (a + 1) (c + 1) m := by
    intro m
    unfold uTerm
    have hinv : (qPoch (m + (a + 1)))⁻¹ - (qPoch (m + a))⁻¹ =
        PowerSeries.X ^ (m + a + 1) * (qPoch (m + (a + 1)))⁻¹ := by
      have hq : m + (a + 1) = (m + a) + 1 := by omega
      rw [hq, ← qPoch_inv_mul_one_sub (m + a)]
      ring
    have hexp : m * (m + 1) / 2 + c * m + (m + a + 1) =
        (a + 1) + (m * (m + 1) / 2 + (c + 1) * m) := by ring
    calc (-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 + c * m) *
            (qPoch (m + (a + 1)))⁻¹ * (qPoch m)⁻¹ -
          (-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 + c * m) *
            (qPoch (m + a))⁻¹ * (qPoch m)⁻¹
        = (-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 + c * m) *
            ((qPoch (m + (a + 1)))⁻¹ - (qPoch (m + a))⁻¹) * (qPoch m)⁻¹ := by ring
      _ = (-1 : PowerSeries ℚ) ^ m *
            PowerSeries.X ^ (m * (m + 1) / 2 + c * m + (m + a + 1)) *
            (qPoch (m + (a + 1)))⁻¹ * (qPoch m)⁻¹ := by
              rw [hinv, pow_add]; ring
      _ = PowerSeries.X ^ (a + 1) *
            ((-1 : PowerSeries ℚ) ^ m * PowerSeries.X ^ (m * (m + 1) / 2 + (c + 1) * m) *
              (qPoch (m + (a + 1)))⁻¹ * (qPoch m)⁻¹) := by
              rw [hexp, pow_add]; ring
  have hsum : ∑ m ∈ Finset.range (n + 1),
      (PowerSeries.coeff n (uTerm (a + 1) c m) - PowerSeries.coeff n (uTerm a c m)) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n (PowerSeries.X ^ (a + 1) * uTerm (a + 1) (c + 1) m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_sub, hstep m]
  rw [hsum]
  by_cases han : a + 1 ≤ n
  · rw [PowerSeries.coeff_X_pow_mul', if_pos han, coeff_U_eq_sum (Nat.sub_le n (a + 1))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PowerSeries.coeff_X_pow_mul', if_pos han]
  · rw [PowerSeries.coeff_X_pow_mul', if_neg han]
    apply Finset.sum_eq_zero
    intro m _
    rw [PowerSeries.coeff_X_pow_mul', if_neg han]

lemma U_symm_succ (a : ℕ) : U a (a + 1) = U (a + 1) a := by
  have h1 := U_sub_right a a
  have h2 := U_sub_left a a
  linear_combination h1 - h2

/-- Second-order difference recurrence for `F k = U 0 k`. -/
lemma F_recurrence {k : ℕ} (hk : 1 ≤ k) :
    U 0 (k + 1) - 2 * U 0 k + U 0 (k - 1) = -PowerSeries.X ^ k * U 0 k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  ext n
  have h2coeff (f : PowerSeries ℚ) : PowerSeries.coeff n (2 * f) = 2 * PowerSeries.coeff n f := by
    rw [two_mul, map_add, two_mul]
  rw [map_add, map_sub, h2coeff,
    coeff_U_eq_sum (Nat.le_succ n), coeff_U_eq_sum (Nat.le_succ n),
    coeff_U_eq_sum (Nat.le_succ n), Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_range_succ']
  have h0 : PowerSeries.coeff n (uTerm 0 (k' + 1 + 1) 0) -
      2 * PowerSeries.coeff n (uTerm 0 (k' + 1) 0) +
      PowerSeries.coeff n (uTerm 0 k' 0) = 0 := by
    simp [uTerm]; ring
  rw [h0, add_zero]
  have hstep : ∀ m : ℕ,
      uTerm 0 (k' + 1 + 1) (m + 1) - 2 * uTerm 0 (k' + 1) (m + 1) + uTerm 0 k' (m + 1) =
      -PowerSeries.X ^ (k' + 1) * uTerm 0 (k' + 1) m := by
    intro m
    unfold uTerm
    have htri : (m + 1) * (m + 2) / 2 = m * (m + 1) / 2 + (m + 1) := by
      have h2 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    have hexp_base : (m + 1) * (m + 1 + 1) / 2 + k' * (m + 1) =
        (k' + 1) + (m * (m + 1) / 2 + (k' + 1) * m) := by
      rw [show m + 1 + 1 = m + 2 by ring, htri]; ring
    have hexp1 : (m + 1) * (m + 1 + 1) / 2 + (k' + 1 + 1) * (m + 1) =
        ((m + 1) * (m + 1 + 1) / 2 + k' * (m + 1)) + 2 * (m + 1) := by ring
    have hexp2 : (m + 1) * (m + 1 + 1) / 2 + (k' + 1) * (m + 1) =
        ((m + 1) * (m + 1 + 1) / 2 + k' * (m + 1)) + (m + 1) := by ring
    simp only [add_zero]
    set B : PowerSeries ℚ := PowerSeries.X ^ ((m + 1) * (m + 1 + 1) / 2 + k' * (m + 1))
    set Y : PowerSeries ℚ := PowerSeries.X ^ (m + 1)
    set Q1 : PowerSeries ℚ := (qPoch (m + 1))⁻¹
    have hX1 : (PowerSeries.X : PowerSeries ℚ) ^ ((m + 1) * (m + 1 + 1) / 2 + (k' + 1 + 1) * (m + 1)) =
        B * Y ^ 2 := by
      rw [hexp1, pow_add, pow_mul']
    have hX2 : (PowerSeries.X : PowerSeries ℚ) ^ ((m + 1) * (m + 1 + 1) / 2 + (k' + 1) * (m + 1)) =
        B * Y := by
      rw [hexp2, pow_add]
    have hsq : Q1 * Q1 * (1 - Y) ^ 2 = (qPoch m)⁻¹ * (qPoch m)⁻¹ := by
      calc Q1 * Q1 * (1 - Y) ^ 2
          = (Q1 * (1 - Y)) * (Q1 * (1 - Y)) := by ring
        _ = (qPoch m)⁻¹ * (qPoch m)⁻¹ := by rw [qPoch_inv_mul_one_sub]
    have hfactor :
        (-1 : PowerSeries ℚ) ^ (m + 1) * (B * Y ^ 2) * Q1 * Q1 -
          2 * ((-1 : PowerSeries ℚ) ^ (m + 1) * (B * Y) * Q1 * Q1) +
          (-1 : PowerSeries ℚ) ^ (m + 1) * B * Q1 * Q1 =
        (-1 : PowerSeries ℚ) ^ (m + 1) * B * (Q1 * Q1 * (1 - Y) ^ 2) := by ring
    have hB : B = (PowerSeries.X : PowerSeries ℚ) ^ ((k' + 1) + (m * (m + 1) / 2 + (k' + 1) * m)) := by
      simp only [B, hexp_base]
    rw [hX1, hX2, hfactor, hsq, hB, pow_add (PowerSeries.X : PowerSeries ℚ),
      pow_succ (-1 : PowerSeries ℚ)]
    ring
  have hsum : ∑ m ∈ Finset.range (n + 1),
      (PowerSeries.coeff n (uTerm 0 (k' + 1 + 1) (m + 1)) -
        2 * PowerSeries.coeff n (uTerm 0 (k' + 1) (m + 1)) +
        PowerSeries.coeff n (uTerm 0 k' (m + 1))) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n (-PowerSeries.X ^ (k' + 1) * uTerm 0 (k' + 1) m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← h2coeff, ← map_sub, ← map_add, hstep m]
  rw [hsum, neg_mul, map_neg]
  by_cases hkn : k' + 1 ≤ n
  · rw [PowerSeries.coeff_X_pow_mul', if_pos hkn, coeff_U_eq_sum (Nat.sub_le n (k' + 1)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [neg_mul, map_neg, PowerSeries.coeff_X_pow_mul', if_pos hkn]
  · rw [PowerSeries.coeff_X_pow_mul', if_neg hkn, neg_zero]
    apply Finset.sum_eq_zero
    intro m _
    rw [neg_mul, map_neg, PowerSeries.coeff_X_pow_mul', if_neg hkn, neg_zero]

lemma coeff_U0_eq_one_of_lt {k n : ℕ} (h : n < k) :
    PowerSeries.coeff n (U 0 k) = PowerSeries.coeff n 1 := by
  rw [coeff_U_eq_sum le_rfl, Finset.sum_range_succ']
  have htail : ∑ m ∈ Finset.range n, PowerSeries.coeff n (uTerm 0 k (m + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    unfold uTerm
    have hexp : n < (m + 1) * (m + 1 + 1) / 2 + k * (m + 1) := by
      have : k ≤ k * (m + 1) := Nat.le_mul_of_pos_right k (Nat.succ_pos m)
      omega
    have hmul : (-1 : PowerSeries ℚ) ^ (m + 1) *
        PowerSeries.X ^ ((m + 1) * (m + 1 + 1) / 2 + k * (m + 1)) *
        (qPoch (m + 1 + 0))⁻¹ * (qPoch (m + 1))⁻¹ =
        PowerSeries.X ^ ((m + 1) * (m + 1 + 1) / 2 + k * (m + 1)) *
          ((-1 : PowerSeries ℚ) ^ (m + 1) * (qPoch (m + 1 + 0))⁻¹ * (qPoch (m + 1))⁻¹) := by ring
    rw [hmul, PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr hexp)]
  rw [htail, zero_add]
  simp [uTerm, qPoch_zero]

lemma S_eq_F_div_F0 (k : ℕ) : S k = U 0 k * (U 0 0)⁻¹ := by
  let Z : ℕ → PowerSeries ℚ := fun j => S j - U 0 j * (U 0 0)⁻¹
  have hZ0 : Z 0 = 0 := by
    simp only [Z, S_zero, mul_inv_cancel_of_constantCoeff_eq_one (constantCoeff_U 0 0), sub_self]
  have hZrec : ∀ j, 1 ≤ j → Z (j + 1) - Z j = (Z j - Z (j - 1)) - PowerSeries.X ^ j * Z j := by
    intro j hj
    have h1 := S_recurrence hj
    have h2 := congrArg (· * (U 0 0)⁻¹) (F_recurrence hj)
    dsimp only [Z]
    linear_combination h1 - h2
  have hZstab : ∀ n j, n < j → PowerSeries.coeff n (Z (j + 1) - Z j) = 0 := by
    intro n j hnj
    have h1 : PowerSeries.coeff n (S (j + 1) - S j) = 0 := coeff_S_stabilize (le_of_lt hnj)
    have h2 : PowerSeries.coeff n ((U 0 (j + 1) - U 0 j) * (U 0 0)⁻¹) = 0 := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        PowerSeries.coeff a (U 0 (j + 1) - U 0 j) * PowerSeries.coeff b (U 0 0)⁻¹)]
      apply Finset.sum_eq_zero
      intro a ha
      rw [Finset.mem_range] at ha
      have ha' : a < j := by omega
      rw [map_sub, coeff_U0_eq_one_of_lt (by omega), coeff_U0_eq_one_of_lt ha', sub_self, zero_mul]
    have heq : Z (j + 1) - Z j = (S (j + 1) - S j) - (U 0 (j + 1) - U 0 j) * (U 0 0)⁻¹ := by
      dsimp only [Z]; ring
    rw [heq, map_sub, h1, h2, sub_self]
  have hZzero : ∀ n j, PowerSeries.coeff n (Z j) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hdiff_const : ∀ j, 1 ≤ j →
          PowerSeries.coeff n (Z (j + 1) - Z j) = PowerSeries.coeff n (Z j - Z (j - 1)) := by
        intro j hj
        rw [hZrec j hj, map_sub]
        have hXj : PowerSeries.coeff n (PowerSeries.X ^ j * Z j) = 0 := by
          rw [PowerSeries.coeff_X_pow_mul']
          split_ifs with hjn
          · exact ih (n - j) (by omega) j
          · rfl
        rw [hXj, sub_zero]
      have hdiff_eq : ∀ j, PowerSeries.coeff n (Z (j + 1) - Z j) = PowerSeries.coeff n (Z 1 - Z 0) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ihj =>
          rw [hdiff_const (j + 1) (Nat.succ_pos j)]
          simpa using ihj
      have hdiff0 : PowerSeries.coeff n (Z 1 - Z 0) = 0 := by
        rw [← hdiff_eq (n + 1)]
        exact hZstab n (n + 1) (Nat.lt_succ_self n)
      intro j
      induction j with
      | zero => simp [hZ0]
      | succ j ihj =>
        have hstep : PowerSeries.coeff n (Z (j + 1)) - PowerSeries.coeff n (Z j) = 0 := by
          rw [← map_sub, hdiff_eq j, hdiff0]
        linarith
  ext n
  have h := hZzero n k
  dsimp only [Z] at h
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-! ## Part 4: Continued fraction identification and truncation agreement -/

/-- Sequence `W k = U (k / 2) ((k + 1) / 2)` satisfying the 3-term continued fraction recurrence. -/
noncomputable def W (k : ℕ) : PowerSeries ℚ :=
  U (k / 2) ((k + 1) / 2)

lemma constantCoeff_W (k : ℕ) : PowerSeries.constantCoeff (W k) = 1 :=
  constantCoeff_U _ _

lemma W_recurrence {k : ℕ} (hk : 1 ≤ k) :
    W (k - 1) = W k - PowerSeries.X ^ ((k + 1) / 2) * W (k + 1) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- k = 2 * m with m ≥ 1
    have hm1 : 1 ≤ m := by omega
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm1
    have hk_eq : k = 2 * m' + 2 := by omega
    subst hk_eq
    have h1 : (2 * m' + 2 - 1) / 2 = m' := by omega
    have h2 : (2 * m' + 2 - 1 + 1) / 2 = m' + 1 := by omega
    have h3 : (2 * m' + 2) / 2 = m' + 1 := by omega
    have h4 : (2 * m' + 2 + 1) / 2 = m' + 1 := by omega
    have h5 : (2 * m' + 2 + 1 + 1) / 2 = m' + 2 := by omega
    simp only [W, h1, h2, h3, h4, h5]
    rw [U_symm_succ m', U_symm_succ (m' + 1)]
    have hsub := U_sub_right (m' + 1) m'
    linear_combination -hsub
  · -- k = 2 * m + 1
    subst hm
    have h1 : (2 * m + 1 - 1) / 2 = m := by omega
    have h2 : (2 * m + 1 - 1 + 1) / 2 = m := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    have h4 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have h5 : (2 * m + 1 + 1 + 1) / 2 = m + 1 := by omega
    simp only [W, h1, h2, h3, h4, h5]
    have hsub := U_sub_right m m
    linear_combination -hsub

/-- Exact infinite continued fraction tail `R k = W (k - 1) * (W k)⁻¹`. -/
noncomputable def R (k : ℕ) : PowerSeries ℚ :=
  W (k - 1) * (W k)⁻¹

lemma constantCoeff_R (k : ℕ) : PowerSeries.constantCoeff (R k) = 1 := by
  simp [R, constantCoeff_W, constantCoeff_inv_of_eq_one (constantCoeff_W k)]

lemma R_recurrence {k : ℕ} (hk : 1 ≤ k) :
    R k = 1 - PowerSeries.X ^ ((k + 1) / 2) * (R (k + 1))⁻¹ := by
  have hRinv : (R (k + 1))⁻¹ = W (k + 1) * (W k)⁻¹ := by
    have hprod : R (k + 1) * (W (k + 1) * (W k)⁻¹) = 1 := by
      simp only [R, Nat.add_sub_cancel]
      calc W k * (W (k + 1))⁻¹ * (W (k + 1) * (W k)⁻¹)
          = (W k * (W k)⁻¹) * ((W (k + 1))⁻¹ * W (k + 1)) := by ring
        _ = 1 := by
            rw [mul_inv_cancel_of_constantCoeff_eq_one (constantCoeff_W k),
              inv_mul_cancel_of_constantCoeff_eq_one (constantCoeff_W (k + 1)), mul_one]
    calc (R (k + 1))⁻¹
        = (R (k + 1))⁻¹ * (R (k + 1) * (W (k + 1) * (W k)⁻¹)) := by rw [hprod, mul_one]
      _ = ((R (k + 1))⁻¹ * R (k + 1)) * (W (k + 1) * (W k)⁻¹) := by ring
      _ = W (k + 1) * (W k)⁻¹ := by
          rw [inv_mul_cancel_of_constantCoeff_eq_one (constantCoeff_R (k + 1)), one_mul]
  rw [hRinv, R, W_recurrence hk, sub_mul,
    mul_inv_cancel_of_constantCoeff_eq_one (constantCoeff_W k), mul_assoc]

lemma coeff_inv_congr {f g : PowerSeries ℚ} {N : ℕ}
    (hf : PowerSeries.constantCoeff f = 1)
    (hfg : ∀ d ≤ N, PowerSeries.coeff d f = PowerSeries.coeff d g) :
    ∀ d ≤ N, PowerSeries.coeff d f⁻¹ = PowerSeries.coeff d g⁻¹ := by
  have hg : PowerSeries.constantCoeff g = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, ← hfg 0 (Nat.zero_le N),
      PowerSeries.coeff_zero_eq_constantCoeff, hf]
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    cases d with
    | zero =>
      simp only [PowerSeries.coeff_zero_eq_constantCoeff,
        constantCoeff_inv_of_eq_one hf, constantCoeff_inv_of_eq_one hg]
    | succ d =>
      have h1 := congrArg (PowerSeries.coeff (d + 1)) (mul_inv_cancel_of_constantCoeff_eq_one hf)
      have h2 := congrArg (PowerSeries.coeff (d + 1)) (mul_inv_cancel_of_constantCoeff_eq_one hg)
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i f * PowerSeries.coeff j f⁻¹), Finset.sum_range_succ'] at h1
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        PowerSeries.coeff i g * PowerSeries.coeff j g⁻¹), Finset.sum_range_succ'] at h2
      have hsum : ∑ k ∈ Finset.range (d + 1),
          PowerSeries.coeff (k + 1) f * PowerSeries.coeff (d + 1 - (k + 1)) f⁻¹ =
          ∑ k ∈ Finset.range (d + 1),
          PowerSeries.coeff (k + 1) g * PowerSeries.coeff (d + 1 - (k + 1)) g⁻¹ := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hfg (k + 1) (by omega), ih (d + 1 - (k + 1)) (by omega) (by omega)]
      simp only [Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff, hf, hg, one_mul] at h1 h2
      linarith

lemma constantCoeff_cf (m k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.constantCoeff (cf m k) = 1 := by
  cases m with
  | zero => simp [cf]
  | succ m =>
    have he : 1 ≤ (k + 1) / 2 := by omega
    simp only [cf, map_sub, map_one, map_mul, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (by omega : (k + 1) / 2 ≠ 0), zero_mul, sub_zero]

lemma coeff_cf_eq_R :
    ∀ m k, 1 ≤ k → ∀ d ≤ m, PowerSeries.coeff d (cf m k) = PowerSeries.coeff d (R k)
  | 0, k, _, d, hd => by
    have hd0 : d = 0 := Nat.eq_zero_of_le_zero hd
    subst hd0
    simp only [cf, PowerSeries.coeff_zero_eq_constantCoeff, map_one, constantCoeff_R]
  | m + 1, k, hk, d, hd => by
    rw [cf, R_recurrence hk, map_sub, map_sub]
    congr 1
    have ih := coeff_cf_eq_R m (k + 1) (by omega)
    have hinv := coeff_inv_congr (constantCoeff_cf m (k + 1) (by omega)) ih
    have he : 1 ≤ (k + 1) / 2 := by omega
    rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    split_ifs with hde
    · exact hinv (d - (k + 1) / 2) (by omega)
    · rfl

lemma main_proof : ∀ n : ℕ, (a n : ℚ) = PowerSeries.coeff n (G (2 * n + 2)) := by
  intro n
  have hcf : ∀ d ≤ n, PowerSeries.coeff d (cf (2 * n + 2) 1) = PowerSeries.coeff d (R 1) :=
    fun d hd => coeff_cf_eq_R (2 * n + 2) 1 le_rfl d (by omega)
  have hcf_inv : ∀ d ≤ n, PowerSeries.coeff d (cf (2 * n + 2) 1)⁻¹ = PowerSeries.coeff d (R 1)⁻¹ :=
    coeff_inv_congr (constantCoeff_cf (2 * n + 2) 1 le_rfl) hcf
  have hR1_inv : (R 1)⁻¹ = 1 + C := by
    have hS1 : 1 + C = U 0 1 * (U 0 0)⁻¹ := by
      rw [← S_one, S_eq_F_div_F0 1]
    have hR1 : R 1 = U 0 0 * (U 0 1)⁻¹ := by
      simp [R, W]
    have hprod : R 1 * (1 + C) = 1 := by
      rw [hR1, hS1]
      calc U 0 0 * (U 0 1)⁻¹ * (U 0 1 * (U 0 0)⁻¹)
          = (U 0 0 * (U 0 0)⁻¹) * ((U 0 1)⁻¹ * U 0 1) := by ring
        _ = 1 := by
            rw [mul_inv_cancel_of_constantCoeff_eq_one (constantCoeff_U 0 0),
              inv_mul_cancel_of_constantCoeff_eq_one (constantCoeff_U 0 1), mul_one]
    calc (R 1)⁻¹
        = (R 1)⁻¹ * (R 1 * (1 + C)) := by rw [hprod, mul_one]
      _ = ((R 1)⁻¹ * R 1) * (1 + C) := by ring
      _ = 1 + C := by rw [inv_mul_cancel_of_constantCoeff_eq_one (constantCoeff_R 1), one_mul]
  have hden : ∀ d ≤ n,
      PowerSeries.coeff d (2 - (cf (2 * n + 2) 1)⁻¹) = PowerSeries.coeff d (1 - C) := by
    intro d hd
    rw [map_sub, hcf_inv d hd, hR1_inv, ← map_sub]
    congr 1
    ring
  have hden_cc : PowerSeries.constantCoeff (2 - (cf (2 * n + 2) 1)⁻¹) = 1 := by
    rw [map_sub, map_ofNat, constantCoeff_inv_of_eq_one (constantCoeff_cf (2 * n + 2) 1 le_rfl)]
    norm_num
  have hG : PowerSeries.coeff n (G (2 * n + 2)) = PowerSeries.coeff n (1 - C)⁻¹ :=
    coeff_inv_congr hden_cc hden n le_rfl
  have hA_eq : A = (1 - C)⁻¹ := by
    have hcc : PowerSeries.constantCoeff (1 - C) = 1 := by
      simp [C, c_zero]
    calc A = A * ((1 - C) * (1 - C)⁻¹) := by
            rw [mul_inv_cancel_of_constantCoeff_eq_one hcc, mul_one]
      _ = (A * (1 - C)) * (1 - C)⁻¹ := by ring
      _ = (1 - C)⁻¹ := by rw [A_mul_one_sub_C', one_mul]
  rw [hG, ← hA_eq, coeff_A]

end OMA.A225114Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a225114.main := by
  exact OMA.A225114Proof.main_proof
