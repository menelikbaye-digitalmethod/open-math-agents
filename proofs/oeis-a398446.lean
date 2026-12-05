import OMAStatements.S_oeis_a398446
import Mathlib


/-!
The fixed-bottom shuffle, minimum-splitting recurrence, and Catalan series
formalizations below are adapted from The Omega Institute's trureturing modules
A398542FixedBottom, A398542MinimumRecurrence, and A398542Polynomial.
The cited work settles Norton's A398542 for a fixed 132-avoiding bottom.
Source snapshot eeeb577f770162693b1489ba6ece24ba4cf221fc, Apache-2.0.
-/
namespace D5.S1.Words.Patterns.DerangementRatioNonconvergence
def Contains {k n : ℕ} (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

end D5.S1.Words.Patterns.DerangementRatioNonconvergence
namespace D5.S1.Words.Patterns.Separable.CutFactorization
def blockSum {m k : ℕ} (skew : Bool)
    (α : Equiv.Perm (Fin m)) (β : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (m + k)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans
    (if skew then (Equiv.sumComm _ _).trans
      (finSumFinEquiv.trans (finCongr (Nat.add_comm k m))) else finSumFinEquiv))

end D5.S1.Words.Patterns.Separable.CutFactorization
namespace D5.S1.Words.Patterns.A398542FixedBottom

open D5.S1.Words.Patterns.DerangementRatioNonconvergence

noncomputable section

/-- The pattern 132, with values shifted down by one. -/
def pattern132 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![0, 2, 1] i) (by decide)

/-- The pattern 213, with values shifted down by one. -/
def pattern213 : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => ![1, 0, 2] i) (by decide)

/-- The pattern 1324, with values shifted down by one. -/
def pattern1324 : Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun i : Fin 4 => ![0, 2, 1, 3] i) (by decide)

/-- The literal lower-value subsequence, in position order. -/
def lowerWord {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) : List ℕ :=
  (List.ofFn fun i => (w i).val).filter (· < m)

/-- The literal upper-value subsequence, standardized by subtracting the cut. -/
def upperWord {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) : List ℕ :=
  ((List.ofFn fun i => (w i).val).filter (m ≤ ·)).map (· - m)

/-- Lower positions, with the value map restricted to the lower alphabet. -/
def lowerValues {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
    {i : Fin (m + k) // (w i).val < m} ≃ Fin m where
  toFun i := ⟨(w i).val, i.property⟩
  invFun j := ⟨w.symm (j.castAdd k), by simp⟩
  left_inv i := by apply Subtype.ext; exact w.symm_apply_apply i
  right_inv j := by apply Fin.ext; simp

/-- Upper positions, with exactly the source's subtraction by `m`. -/
def upperValues {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
    {i : Fin (m + k) // ¬(w i).val < m} ≃ Fin k where
  toFun i := ⟨(w i).val - m, by have := (w i).isLt; have := i.property; omega⟩
  invFun j := ⟨w.symm (j.natAdd m), by simp⟩
  left_inv i := by
    apply Subtype.ext
    have hi : m ≤ (w i).val := Nat.le_of_not_gt i.property
    change w.symm ⟨m + ((w i).val - m), _⟩ = i.val
    have hv : (⟨m + ((w i).val - m), by omega⟩ : Fin (m + k)) = w i := by
      apply Fin.ext; dsimp; omega
    rw [hv, w.symm_apply_apply]
  right_inv j := by apply Fin.ext; simp

/-- Increasing enumeration of precisely the positions whose values are below the cut. -/
def lowerOrder {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
    Fin m ≃o {i : Fin (m + k) // (w i).val < m} :=
  Fintype.orderIsoFinOfCardEq _
    ((Fintype.card_congr (lowerValues w)).trans (Fintype.card_fin m))

/-- Increasing enumeration of precisely the positions whose values are above the cut. -/
def upperOrder {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
    Fin k ≃o {i : Fin (m + k) // ¬(w i).val < m} :=
  Fintype.orderIsoFinOfCardEq _
    ((Fintype.card_congr (upperValues w)).trans (Fintype.card_fin k))

/-- The lower permutation read in its actual position order. -/
def lowerPerm {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) : Equiv.Perm (Fin m) :=
  (lowerOrder w).toEquiv.trans (lowerValues w)

/-- The upper permutation read in position order and standardized by subtracting `m`. -/
def upperPerm {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) : Equiv.Perm (Fin k) :=
  (upperOrder w).toEquiv.trans (upperValues w)

/-- An interleaving of two ordered position sets. Both sets can be empty. -/
structure Shuffle (m k : ℕ) where
  positions : Fin m ⊕ Fin k ≃ Fin (m + k)
  lower_mono : StrictMono (fun i => positions (Sum.inl i))
  upper_mono : StrictMono (fun i => positions (Sum.inr i))

/-- The ordered positions determine the shuffle. -/
theorem Shuffle.positions_injective {m k : ℕ} :
    Function.Injective (Shuffle.positions : Shuffle m k → _) := by
  rintro ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩ hab
  cases hab
  rfl

/-- Extract the ordered interleaving by the literal value cut. -/
def extractShuffle {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) : Shuffle m k where
  positions := (Equiv.sumCongr (lowerOrder w).toEquiv (upperOrder w).toEquiv).trans
    (Equiv.sumCompl (fun i => (w i).val < m))
  lower_mono := (Subtype.strictMono_coe _).comp (lowerOrder w).strictMono
  upper_mono := (Subtype.strictMono_coe _).comp (upperOrder w).strictMono

/-- Insert both permutations into one shared ordered position set. -/
def insert {m k : ℕ} (b : Equiv.Perm (Fin m)) (u : Equiv.Perm (Fin k))
    (s : Shuffle m k) : Equiv.Perm (Fin (m + k)) :=
  s.positions.symm.trans ((Equiv.sumCongr b u).trans finSumFinEquiv)

/-- Insertion and extraction give a bijection on actual permutations, for all two cell sizes.
The order in each cell is retained; the shuffle only chooses positions. -/
def insertionEquiv (m k : ℕ) :
    ((Equiv.Perm (Fin m) × Equiv.Perm (Fin k)) × Shuffle m k) ≃
      Equiv.Perm (Fin (m + k)) where
  toFun x := insert x.1.1 x.1.2 x.2
  invFun w := ((lowerPerm w, upperPerm w), extractShuffle w)
  left_inv := by
    rintro ⟨⟨b, u⟩, s⟩
    let w := insert b u s
    have hl (i : Fin m) : w (s.positions (Sum.inl i)) = (b i).castAdd k := by
      simp [w, insert]
    have hu (i : Fin k) : w (s.positions (Sum.inr i)) = (u i).natAdd m := by
      simp [w, insert]
    have rangeL : Set.range (fun i => s.positions (Sum.inl i)) =
        {x | (w x).val < m} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; simpa [hl] using (b i).isLt
      · intro hx
        obtain ⟨i | i, rfl⟩ := s.positions.surjective x
        · exact ⟨i, rfl⟩
        · simp [hu] at hx
    have rangeU : Set.range (fun i => s.positions (Sum.inr i)) =
        {x | ¬(w x).val < m} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩; simp [hu]
      · intro hx
        obtain ⟨i | i, rfl⟩ := s.positions.surjective x
        · exact (hx (by simpa [hl] using (b i).isLt)).elim
        · exact ⟨i, rfl⟩
    have enumL : (fun i => ((lowerOrder w) i).val) =
        (fun i => s.positions (Sum.inl i)) := by
      apply ((Subtype.strictMono_coe _).comp (lowerOrder w).strictMono).range_inj
        s.lower_mono |>.mp
      rw [rangeL]
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ((lowerOrder w) i).property
      · intro hx
        obtain ⟨i, hi⟩ := (lowerOrder w).surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have enumU : (fun i => ((upperOrder w) i).val) =
        (fun i => s.positions (Sum.inr i)) := by
      apply ((Subtype.strictMono_coe _).comp (upperOrder w).strictMono).range_inj
        s.upper_mono |>.mp
      rw [rangeU]
      ext x
      constructor
      · rintro ⟨i, rfl⟩; exact ((upperOrder w) i).property
      · intro hx
        obtain ⟨i, hi⟩ := (upperOrder w).surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have hb : lowerPerm w = b := by
      apply Equiv.ext; intro i; apply Fin.ext
      change (w ((lowerOrder w i).val)).val = (b i).val
      rw [congrFun enumL i, hl]; rfl
    have hub : upperPerm w = u := by
      apply Equiv.ext; intro i; apply Fin.ext
      change (w ((upperOrder w i).val)).val - m = (u i).val
      rw [congrFun enumU i, hu]; simp
    have hs : extractShuffle w = s := by
      have he : (extractShuffle w).positions = s.positions := by
        apply Equiv.ext
        rintro (i | i)
        · exact congrFun enumL i
        · exact congrFun enumU i
      exact Shuffle.positions_injective he
    exact Prod.ext (Prod.ext hb hub) hs
  right_inv w := by
    apply Equiv.ext
    intro x
    by_cases hx : (w x).val < m
    · let i := (lowerOrder w).symm ⟨x, hx⟩
      have hi : ((lowerOrder w) i).val = x := by simp [i]
      have he : (extractShuffle w).positions (Sum.inl i) = x := hi
      rw [← he]
      simp only [insert, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl, finSumFinEquiv_apply_left]
      apply Fin.ext
      change (w ((lowerOrder w i).val)).val = _
      rw [hi, he]
    · let i := (upperOrder w).symm ⟨x, hx⟩
      have hi : ((upperOrder w) i).val = x := by simp [i]
      have he : (extractShuffle w).positions (Sum.inr i) = x := hi
      rw [← he]
      simp only [insert, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr, finSumFinEquiv_apply_right]
      apply Fin.ext
      change m + ((w ((upperOrder w i).val)).val - m) = _
      rw [hi, he]
      omega

/-- A gap is literally the number of lower points before the given upper point. -/
def gap {m k : ℕ} (s : Shuffle m k) (j : Fin k) : Fin (m + 1) :=
  ⟨(Finset.univ.filter (fun i => s.positions (Sum.inl i) < s.positions (Sum.inr j))).card,
    Nat.lt_succ_of_le (by
      simpa using Finset.card_le_card
        (Finset.filter_subset (fun i => s.positions (Sum.inl i) < s.positions (Sum.inr j))
          Finset.univ))⟩

/-- Gaps are weakly increasing, describe the exact lower prefix, and recover upper positions.
In particular equal consecutive gaps are permitted. -/
theorem gap_spec {m k : ℕ} (s : Shuffle m k) :
    Monotone (gap s) ∧
    (∀ i j, s.positions (Sum.inl i) < s.positions (Sum.inr j) ↔ i.val < (gap s j).val) ∧
    (∀ j, (s.positions (Sum.inr j)).val = (gap s j).val + j.val) := by
  classical
  have hprefix (i : Fin m) (j : Fin k) :
      s.positions (Sum.inl i) < s.positions (Sum.inr j) ↔ i.val < (gap s j).val := by
    let l := Finset.univ.filter
      (fun i => s.positions (Sum.inl i) < s.positions (Sum.inr j))
    change _ ↔ i.val < l.card
    constructor
    · intro hij
      have hsub : Finset.Iic i ⊆ l := by
        intro a ha
        simp only [Finset.mem_Iic] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_le_of_lt (s.lower_mono.monotone ha) hij⟩
      have hcard := Finset.card_le_card hsub
      simpa using hcard
    · intro hic
      by_contra hij
      have hsub : l ⊆ Finset.Iio i := by
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        apply Finset.mem_Iio.mpr
        by_contra hai
        have := s.lower_mono.monotone (le_of_not_gt hai)
        exact hij (lt_of_le_of_lt this ha')
      have hcard := Finset.card_le_card hsub
      have : l.card ≤ i.val := by simpa using hcard
      omega
  refine ⟨?_, hprefix, ?_⟩
  · intro i j hij
    change (Finset.univ.filter (fun a => s.positions (Sum.inl a) < s.positions (Sum.inr i))).card ≤
      (Finset.univ.filter (fun a => s.positions (Sum.inl a) < s.positions (Sum.inr j))).card
    apply Finset.card_le_card
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      lt_of_lt_of_le (Finset.mem_filter.mp ha).2 (s.upper_mono.monotone hij)⟩
  · intro j
    let l := Finset.univ.filter
      (fun i => s.positions (Sum.inl i) < s.positions (Sum.inr j))
    let lo := l.image (fun i => s.positions (Sum.inl i))
    let up := (Finset.Iio j).image (fun i => s.positions (Sum.inr i))
    have hd : Disjoint lo up := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hy
      cases s.positions.injective he
    have he : lo ∪ up = Finset.Iio (s.positions (Sum.inr j)) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hi).2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_Iio.mpr (s.upper_mono (Finset.mem_Iio.mp hi))
      · intro hx
        have hx' := Finset.mem_Iio.mp hx
        obtain ⟨i | i, rfl⟩ := s.positions.surjective x
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨i, Finset.mem_Iio.mpr (s.upper_mono.lt_iff_lt.mp hx'), rfl⟩)
    have hc := congrArg Finset.card he
    rw [Finset.card_union_of_disjoint hd] at hc
    dsimp [lo, up] at hc
    rw [Finset.card_image_of_injective _ s.lower_mono.injective,
      Finset.card_image_of_injective _ s.upper_mono.injective] at hc
    simpa [gap, l] using hc.symm

/-- Insert arbitrary weakly increasing gap labels; upper point `i` occupies `gap(i)+i`.
The complementary positions hold the one shared bottom, in its original order. -/
def shuffleOfGaps {m k : ℕ} (g : Fin k → Fin (m + 1)) (hg : Monotone g) : Shuffle m k := by
  classical
  let hi : Fin k ↪o Fin (m + k) := OrderEmbedding.ofStrictMono
    (fun i => ⟨(g i).val + i.val, by have := (g i).isLt; have := i.isLt; omega⟩)
    (by
      intro i j hij
      have hgij := hg (le_of_lt hij)
      change (g i).val + i.val < (g j).val + j.val
      omega)
  let u := Finset.univ.image hi
  have huc : u.card = k := by simp [u, Finset.card_image_of_injective, hi.injective]
  have hlc : uᶜ.card = m := by simp [Finset.card_compl, huc]
  let lo := uᶜ.orderEmbOfFin hlc
  have hlo (i : Fin m) : lo i ∉ u := by
    exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem _ _ i)
  have hhi (j : Fin k) : hi j ∈ u := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  let e : Fin m ⊕ Fin k ≃ Fin (m + k) := Equiv.ofBijective (Sum.elim lo hi) (by
    constructor
    · rintro (i | i) (j | j) he
      · exact congrArg Sum.inl (lo.injective he)
      · change lo i = hi j at he
        exact (hlo i (he.symm ▸ hhi j)).elim
      · change hi i = lo j at he
        exact (hlo j (he ▸ hhi i)).elim
      · exact congrArg Sum.inr (hi.injective he)
    · intro x
      by_cases hx : x ∈ u
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨Sum.inr j, rfl⟩
      · obtain ⟨i, he⟩ := (uᶜ.orderIsoOfFin hlc).surjective ⟨x, Finset.mem_compl.mpr hx⟩
        exact ⟨Sum.inl i, congrArg Subtype.val he⟩)
  exact ⟨e, lo.strictMono, hi.strictMono⟩

/-- Ordered interleavings are exactly weakly increasing gap labels. -/
def gapEquiv (m k : ℕ) : Shuffle m k ≃ {g : Fin k → Fin (m + 1) // Monotone g} where
  toFun s := ⟨gap s, (gap_spec s).1⟩
  invFun g := shuffleOfGaps g.val g.property
  right_inv g := by
    apply Subtype.ext
    funext j
    apply Fin.ext
    have h := (gap_spec (shuffleOfGaps g.val g.property)).2.2 j
    have hp : ((shuffleOfGaps g.val g.property).positions (Sum.inr j)).val =
        (g.val j).val + j.val := rfl
    change (gap (shuffleOfGaps g.val g.property) j).val = (g.val j).val
    omega
  left_inv s := by
    let t := shuffleOfGaps (gap s) (gap_spec s).1
    have hu (j : Fin k) : t.positions (Sum.inr j) = s.positions (Sum.inr j) := by
      apply Fin.ext
      exact ((gap_spec s).2.2 j).symm
    have hr (a : Shuffle m k) :
        Set.range (fun i => a.positions (Sum.inl i)) =
          (Set.range (fun i => a.positions (Sum.inr i)))ᶜ := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩ ⟨j, he⟩
        cases a.positions.injective he
      · intro hx
        obtain ⟨i | j, rfl⟩ := a.positions.surjective x
        · exact ⟨i, rfl⟩
        · exact (hx ⟨j, rfl⟩).elim
    have hl : (fun i => t.positions (Sum.inl i)) =
        (fun i => s.positions (Sum.inl i)) := by
      apply (t.lower_mono.range_inj s.lower_mono).mp
      rw [hr t, hr s]
      congr 2
      funext j
      exact hu j
    have he : t.positions = s.positions := by
      apply Equiv.ext
      rintro (i | j)
      · exact congrFun hl i
      · exact hu j
    exact Shuffle.positions_injective he


/-- Minimum lower value before gap `g`; the empty prefix has sentinel value `m`. -/
def prefixMin {m : ℕ} (b : Equiv.Perm (Fin m)) (g : ℕ) : ℕ :=
  (Insert.insert m ((Finset.univ.filter (fun i : Fin m => i.val < g)).image
    (fun i => (b i).val))).min' (Finset.insert_nonempty _ _)

/-- The first later bottom endpoint above the prefix minimum, in the source's
one-based endpoint convention. The absent endpoint has sentinel `m+2`. -/
def dead {m : ℕ} (b : Equiv.Perm (Fin m)) (g : ℕ) : ℕ :=
  (Insert.insert (m + 2) ((Finset.univ.filter
    (fun j : Fin m => g ≤ j.val ∧ prefixMin b g < (b j).val)).image
      (fun j => j.val + 1))).min' (Finset.insert_nonempty _ _)

/-- Under the two cell-avoidance conditions, the only possible 1324 consists of
two interleaved ascents, one in each cell. This is a statement about actual positions. -/
theorem contains1324_iff_mixed {m k : ℕ} (w : Equiv.Perm (Fin (m + k)))
    (hb : ¬Contains pattern132 (lowerPerm w))
    (hu : ¬Contains pattern213 (upperPerm w)) :
    Contains pattern1324 w ↔
      ∃ a x c y : Fin (m + k), a < x ∧ x < c ∧ c < y ∧
        (w a).val < m ∧ (w c).val < m ∧ m ≤ (w x).val ∧ m ≤ (w y).val ∧
        w a < w c ∧ w x < w y := by
  have mk132 {n : ℕ} (v : Equiv.Perm (Fin n)) (a b c : Fin n)
      (hab : a < b) (hbc : b < c) (hacv : v a < v c) (hcbv : v c < v b) :
      Contains pattern132 v := by
    refine ⟨OrderEmbedding.ofStrictMono ![a, b, c] ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.reduceFinMk, Matrix.cons_val] <;> omega
    · intro i j
      change pattern132 i < pattern132 j ↔ v (![a, b, c] i) < v (![a, b, c] j)
      fin_cases i <;> fin_cases j <;> simp [pattern132] <;> omega
  have mk213 {n : ℕ} (v : Equiv.Perm (Fin n)) (a b c : Fin n)
      (hab : a < b) (hbc : b < c) (hbav : v b < v a) (hacv : v a < v c) :
      Contains pattern213 v := by
    refine ⟨OrderEmbedding.ofStrictMono ![a, b, c] ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.reduceFinMk, Matrix.cons_val] <;> omega
    · intro i j
      change pattern213 i < pattern213 j ↔ v (![a, b, c] i) < v (![a, b, c] j)
      fin_cases i <;> fin_cases j <;> simp [pattern213] <;> omega
  have noLower (a b c : Fin (m + k)) (ha : (w a).val < m)
      (hb' : (w b).val < m) (hc : (w c).val < m)
      (hab : a < b) (hbc : b < c) (hacv : w a < w c) (hcbv : w c < w b) : False := by
    apply hb
    apply mk132 (lowerPerm w) ((lowerOrder w).symm ⟨a, ha⟩)
      ((lowerOrder w).symm ⟨b, hb'⟩) ((lowerOrder w).symm ⟨c, hc⟩)
    · exact (lowerOrder w).symm.strictMono hab
    · exact (lowerOrder w).symm.strictMono hbc
    · change (w ((lowerOrder w) ((lowerOrder w).symm ⟨a, ha⟩))).val <
        (w ((lowerOrder w) ((lowerOrder w).symm ⟨c, hc⟩))).val
      rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      exact hacv
    · change (w ((lowerOrder w) ((lowerOrder w).symm ⟨c, hc⟩))).val <
        (w ((lowerOrder w) ((lowerOrder w).symm ⟨b, hb'⟩))).val
      rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      exact hcbv
  have noUpper (a b c : Fin (m + k)) (ha : ¬(w a).val < m)
      (hb' : ¬(w b).val < m) (hc : ¬(w c).val < m)
      (hab : a < b) (hbc : b < c) (hbav : w b < w a) (hacv : w a < w c) : False := by
    apply hu
    apply mk213 (upperPerm w) ((upperOrder w).symm ⟨a, ha⟩)
      ((upperOrder w).symm ⟨b, hb'⟩) ((upperOrder w).symm ⟨c, hc⟩)
    · exact (upperOrder w).symm.strictMono hab
    · exact (upperOrder w).symm.strictMono hbc
    · change (w ((upperOrder w) ((upperOrder w).symm ⟨b, hb'⟩))).val - m <
        (w ((upperOrder w) ((upperOrder w).symm ⟨a, ha⟩))).val - m
      rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      change (w b).val - m < (w a).val - m
      omega
    · change (w ((upperOrder w) ((upperOrder w).symm ⟨a, ha⟩))).val - m <
        (w ((upperOrder w) ((upperOrder w).symm ⟨c, hc⟩))).val - m
      rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
      change (w a).val - m < (w c).val - m
      omega
  constructor
  · rintro ⟨f, hf⟩
    have h01 : f 0 < f 1 := f.strictMono (by decide)
    have h12 : f 1 < f 2 := f.strictMono (by decide)
    have h23 : f 2 < f 3 := f.strictMono (by decide)
    have v02 : w (f 0) < w (f 2) := (hf 0 2).mp (by decide)
    have v21 : w (f 2) < w (f 1) := (hf 2 1).mp (by decide)
    have v13 : w (f 1) < w (f 3) := (hf 1 3).mp (by decide)
    by_cases hlow : (w (f 1)).val < m
    · exact (noLower (f 0) (f 1) (f 2) (by omega) hlow (by omega)
        h01 h12 v02 v21).elim
    · by_cases hhigh : (w (f 2)).val < m
      · exact ⟨f 0, f 1, f 2, f 3, h01, h12, h23, by omega, hhigh,
          by omega, by omega, v02, v13⟩
      · exact (noUpper (f 1) (f 2) (f 3) hlow hhigh (by omega)
          h12 h23 v21 v13).elim
  · rintro ⟨a, x, c, y, hax, hxc, hcy, ha, hc, hx, hy, hacv, hxyv⟩
    have hcxv : w c < w x := by omega
    refine ⟨OrderEmbedding.ofStrictMono ![a, x, c, y] ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.reduceFinMk, Matrix.cons_val] <;> omega
    · intro i j
      change pattern1324 i < pattern1324 j ↔
        w (![a, x, c, y] i) < w (![a, x, c, y] j)
      fin_cases i <;> fin_cases j <;> simp [pattern1324] <;> omega

/-- The exact cutoff criterion, with its strict guard and empty-prefix sentinel.
It uses the same complete bottom in every gap. -/
theorem gap_criterion {m k : ℕ} (w : Equiv.Perm (Fin (m + k)))
    (hb : ¬Contains pattern132 (lowerPerm w))
    (hu : ¬Contains pattern213 (upperPerm w)) :
    dead (lowerPerm w) 0 = m + 2 ∧
    (∀ g ≤ m, g < dead (lowerPerm w) g) ∧
    (¬Contains pattern1324 w ↔ ∀ i j : Fin k, i < j → upperPerm w i < upperPerm w j →
      (gap (extractShuffle w) j).val < dead (lowerPerm w) (gap (extractShuffle w) i).val) := by
  classical
  let b := lowerPerm w
  let u := upperPerm w
  let s := extractShuffle w
  have pm (g : ℕ) (j : Fin m) : prefixMin b g < (b j).val ↔
      ∃ i : Fin m, i.val < g ∧ b i < b j := by
    constructor
    · intro h
      have hm := Finset.min'_mem
        (Insert.insert m ((Finset.univ.filter (fun i : Fin m => i.val < g)).image
          (fun i => (b i).val))) (Finset.insert_nonempty _ _)
      change prefixMin b g ∈ _ at hm
      rcases Finset.mem_insert.mp hm with hm | hm
      · have := (b j).isLt; omega
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
        exact ⟨i, (Finset.mem_filter.mp hi).2, by change (b i).val < (b j).val; omega⟩
    · rintro ⟨i, hi, hij⟩
      have hle : prefixMin b g ≤ (b i).val := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩))
      exact lt_of_le_of_lt hle hij
  have dl (g t : ℕ) (ht : t ≤ m) : dead b g ≤ t ↔
      ∃ a c : Fin m, a.val < g ∧ g ≤ c.val ∧ c.val < t ∧ b a < b c := by
    constructor
    · intro h
      have hm := Finset.min'_mem
        (Insert.insert (m + 2) ((Finset.univ.filter
          (fun j : Fin m => g ≤ j.val ∧ prefixMin b g < (b j).val)).image
            (fun j => j.val + 1))) (Finset.insert_nonempty _ _)
      change dead b g ∈ _ at hm
      rcases Finset.mem_insert.mp hm with hm | hm
      · omega
      · obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
        obtain ⟨hgc, hpc⟩ := (Finset.mem_filter.mp hc).2
        obtain ⟨a, ha, hac⟩ := (pm g c).mp hpc
        exact ⟨a, c, ha, hgc, by omega, hac⟩
    · rintro ⟨a, c, ha, hgc, hct, hac⟩
      have hle : dead b g ≤ c.val + 1 := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgc,
            (pm g c).mpr ⟨a, ha, hac⟩⟩, rfl⟩))
      omega
  have hl (a : Fin m) : (w (s.positions (Sum.inl a))).val = (b a).val := rfl
  have hh (i : Fin k) : (w (s.positions (Sum.inr i))).val = m + (u i).val := by
    have hnot := (upperOrder w i).property
    change (w ((upperOrder w i).val)).val = m + ((w ((upperOrder w i).val)).val - m)
    omega
  have cross (i : Fin k) (c : Fin m) :
      s.positions (Sum.inr i) < s.positions (Sum.inl c) ↔ (gap s i).val ≤ c.val := by
    have hp := (gap_spec s).2.1 c i
    have hn : s.positions (Sum.inr i) ≠ s.positions (Sum.inl c) := by
      intro h; cases s.positions.injective h
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hnone : (Finset.univ.filter
        (fun j : Fin m => 0 ≤ j.val ∧ prefixMin b 0 < (b j).val)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj h
      obtain ⟨i, hi, _⟩ := (pm 0 j).mp h.2
      omega
    change dead b 0 = m + 2
    unfold dead
    simp only [hnone, Finset.image_empty]
    simp
  · intro g hg
    change g < dead b g
    unfold dead
    rw [Finset.lt_min'_iff]
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · omega
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
      have := (Finset.mem_filter.mp hj).2.1
      omega
  · constructor
    · intro hw i j hij huv
      by_contra hbad
      change ¬(gap s j).val < dead b (gap s i).val at hbad
      obtain ⟨a, c, hag, hgc, hcj, hac⟩ :=
        (dl (gap s i).val (gap s j).val (Nat.le_of_lt_succ (gap s j).isLt)).mp
          (Nat.le_of_not_gt hbad)
      apply hw
      apply (contains1324_iff_mixed w hb hu).mpr
      refine ⟨s.positions (Sum.inl a), s.positions (Sum.inr i),
        s.positions (Sum.inl c), s.positions (Sum.inr j),
        ((gap_spec s).2.1 a i).mpr hag, (cross i c).mpr hgc,
        ((gap_spec s).2.1 c j).mpr hcj, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hl]; exact (b a).isLt
      · rw [hl]; exact (b c).isLt
      · rw [hh]; omega
      · rw [hh]; omega
      · change (w _).val < (w _).val; rw [hl, hl]; exact hac
      · change (w _).val < (w _).val; rw [hh, hh]; exact Nat.add_lt_add_left huv m
    · intro hs hw
      obtain ⟨a, x, c, y, hax, hxc, hcy, ha, hc, hx, hy, hac, hxy⟩ :=
        (contains1324_iff_mixed w hb hu).mp hw
      let a' := (lowerOrder w).symm ⟨a, ha⟩
      let c' := (lowerOrder w).symm ⟨c, hc⟩
      let i := (upperOrder w).symm ⟨x, by omega⟩
      let j := (upperOrder w).symm ⟨y, by omega⟩
      have ea : s.positions (Sum.inl a') = a := by change ((lowerOrder w) a').val = a; simp [a']
      have ec : s.positions (Sum.inl c') = c := by change ((lowerOrder w) c').val = c; simp [c']
      have ex : s.positions (Sum.inr i) = x := by change ((upperOrder w) i).val = x; simp [i]
      have ey : s.positions (Sum.inr j) = y := by change ((upperOrder w) j).val = y; simp [j]
      have hij : i < j := s.upper_mono.lt_iff_lt.mp (by rw [ex, ey]; exact lt_trans hxc hcy)
      have huv : u i < u j := by
        have hxi := hh i; have hyj := hh j
        rw [ex] at hxi; rw [ey] at hyj
        change (u i).val < (u j).val
        omega
      have hle : dead b (gap s i).val ≤ (gap s j).val :=
        (dl _ _ (Nat.le_of_lt_succ (gap s j).isLt)).mpr ⟨a', c',
          ((gap_spec s).2.1 a' i).mp (by rw [ea, ex]; exact hax),
          (cross i c').mp (by rw [ex, ec]; exact hxc),
          ((gap_spec s).2.1 c' j).mp (by rw [ec, ey]; exact hcy), by
            have hal := hl a'; have hcl := hl c'
            rw [ea] at hal; rw [ec] at hcl
            change (b a').val < (b c').val
            omega⟩
      exact (Nat.not_lt_of_ge hle) (hs i j hij huv)

/-- The source class counts actual permutations, with no recursive count definition. -/
def Actual {m : ℕ} (b : Equiv.Perm (Fin m)) (k : ℕ) :=
  {w : Equiv.Perm (Fin (m + k)) //
    lowerWord w = List.ofFn (fun i => (b i).val) ∧
    ¬Contains pattern1324 w ∧ ¬Contains pattern213 (upperPerm w)}

/-- A fixed-bottom configuration consists of an upper permutation and monotone gaps,
subject to the exact mixed-pattern cutoff. -/
def Configuration {m : ℕ} (b : Equiv.Perm (Fin m)) (k : ℕ) :=
  {c : Equiv.Perm (Fin k) × {g : Fin k → Fin (m + 1) // Monotone g} //
    ¬Contains pattern213 c.1 ∧ ∀ i j, i < j → c.1 i < c.1 j →
      (c.2.val j).val < dead b (c.2.val i).val}

/-- The actual source class and the fixed-bottom gap configurations are equivalent.
Both composites are identities, including at upper size zero. -/
def actualEquiv {m : ℕ} (b : Equiv.Perm (Fin m))
    (hb : ¬Contains pattern132 b) (k : ℕ) : Actual b k ≃ Configuration b k := by
  have cell_words {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
      lowerWord w = List.ofFn (fun i => (lowerPerm w i).val) ∧
      upperWord w = List.ofFn (fun i => (upperPerm w i).val) := by
    have filtered {n r : ℕ} (p : Fin n → Prop) [DecidablePred p]
        (e : Fin r ≃o {i // p i}) :
        (List.finRange n).filter (fun i => decide (p i)) =
          List.ofFn (fun i => (e i).val) := by
      apply List.SortedLT.eq_of_mem_iff
      · exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
      · exact ((Subtype.strictMono_coe _).comp e.strictMono).sortedLT_ofFn
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_ofFn]
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
          exact ⟨i, congrArg Subtype.val hi⟩
        · rintro ⟨i, rfl⟩; exact (e i).property
    constructor
    · unfold lowerWord
      rw [List.ofFn_eq_map, List.filter_map]
      change ((List.finRange (m + k)).filter (fun i => decide ((w i).val < m))).map
        (fun i => (w i).val) = _
      rw [filtered _ (lowerOrder w), List.map_ofFn]
      rfl
    · unfold upperWord
      rw [List.ofFn_eq_map, List.filter_map]
      have hp : (fun i : Fin (m + k) => decide (m ≤ (w i).val)) =
          (fun i => decide (¬(w i).val < m)) := by ext i; simp
      change (((List.finRange (m + k)).filter (fun i => decide (m ≤ (w i).val))).map
        (fun i => (w i).val)).map (· - m) = _
      rw [hp, filtered _ (upperOrder w), List.map_ofFn, List.map_ofFn]
      rfl
  have lower_eq (w : Equiv.Perm (Fin (m + k)))
      (hw : lowerWord w = List.ofFn (fun i => (b i).val)) : lowerPerm w = b := by
    have hl := (cell_words w).1.symm.trans hw
    apply Equiv.ext
    intro i
    apply Fin.ext
    have he := congrArg (fun l : List ℕ => l[i.val]?) hl
    simpa using he
  let encode : Actual b k → Configuration b k := fun a => by
    have hl := lower_eq a.val a.property.1
    refine ⟨(upperPerm a.val, (gapEquiv m k) (extractShuffle a.val)), a.property.2.2, ?_⟩
    have h := (gap_criterion a.val (hl.symm ▸ hb) a.property.2.2).2.2.mp a.property.2.1
    change ∀ i j : Fin k, i < j → upperPerm a.val i < upperPerm a.val j →
      (gap (extractShuffle a.val) j).val < dead b (gap (extractShuffle a.val) i).val
    simpa only [hl] using h
  let decode : Configuration b k → Actual b k := fun c => by
    let s := (gapEquiv m k).symm c.val.2
    let w := insert b c.val.1 s
    have he := (insertionEquiv m k).symm_apply_apply ((b, c.val.1), s)
    have hl : lowerPerm w = b := congrArg (fun x => x.1.1) he
    have hu : upperPerm w = c.val.1 := congrArg (fun x => x.1.2) he
    have hs : extractShuffle w = s := congrArg Prod.snd he
    have hg : gap s = c.val.2.val :=
      congrArg Subtype.val ((gapEquiv m k).apply_symm_apply c.val.2)
    have hav : ¬Contains pattern213 (upperPerm w) := hu.symm ▸ c.property.1
    refine ⟨w, (cell_words w).1.trans ?_, ?_, hav⟩
    · rw [hl]
    · apply (gap_criterion w (hl.symm ▸ hb) hav).2.2.mpr
      simpa only [hl, hu, hs, hg] using c.property.2
  refine ⟨encode, decode, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    change insert b (upperPerm a.val)
      ((gapEquiv m k).symm ((gapEquiv m k) (extractShuffle a.val))) = a.val
    rw [(gapEquiv m k).symm_apply_apply]
    have h := (insertionEquiv m k).apply_symm_apply a.val
    change insert (lowerPerm a.val) (upperPerm a.val) (extractShuffle a.val) = a.val at h
    rwa [lower_eq a.val a.property.1] at h
  · intro c
    apply Subtype.ext
    let s := (gapEquiv m k).symm c.val.2
    let w := insert b c.val.1 s
    have he := (insertionEquiv m k).symm_apply_apply ((b, c.val.1), s)
    have hu : upperPerm w = c.val.1 := congrArg (fun x => x.1.2) he
    have hs : extractShuffle w = s := congrArg Prod.snd he
    change (upperPerm w, (gapEquiv m k) (extractShuffle w)) = c.val
    apply Prod.ext hu
    rw [hs]
    exact (gapEquiv m k).apply_symm_apply c.val.2

/-- The exact fixed-bottom completion count, including an empty upper cell. -/
def count {m : ℕ} (b : Equiv.Perm (Fin m)) (k : ℕ) : ℕ :=
  Nat.card (Actual b k)

end

end D5.S1.Words.Patterns.A398542FixedBottom
namespace D5.S1.Words.Patterns.A398542MinimumRecurrence

open D5.S1.Words.Patterns.DerangementRatioNonconvergence (Contains)
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.Separable.CutFactorization (blockSum)

noncomputable section

/-- The interval condition on the gaps of an actual source permutation. -/
def IntervalActual {m : ℕ} (b : Equiv.Perm (Fin m)) (l h k : ℕ) :=
  {w : Actual b k // ∀ i, l ≤ (gap (extractShuffle w.val) i).val ∧
    (gap (extractShuffle w.val) i).val ≤ h}

/-- Restriction of the existing configuration class, with the same entire bottom. -/
def IntervalConfiguration {m : ℕ} (b : Equiv.Perm (Fin m)) (l h k : ℕ) :=
  {w : Configuration b k // ∀ i, l ≤ (w.val.2.val i).val ∧ (w.val.2.val i).val ≤ h}

/-- Literal cardinality; this definition makes no recursive counting assumption. -/
def intervalCount {m : ℕ} (b : Equiv.Perm (Fin m)) (l h k : ℕ) : ℕ :=
  Nat.card (IntervalActual b l h k)

/-- The forced upper values: left shifted by `c+1`, root zero, right shifted by one. -/
def joinUpper {a c : ℕ} (v : Equiv.Perm (Fin a)) (r : Equiv.Perm (Fin c)) :
    Equiv.Perm (Fin (a + (c + 1))) :=
  blockSum true v ((finSuccEquiv c).trans ((Equiv.optionCongr r).trans (finSuccEquiv c).symm))

/-- A minimum join avoids 213 exactly when both children do, including empty children. -/
theorem join_avoids_iff {a c : ℕ} (v : Equiv.Perm (Fin a)) (r : Equiv.Perm (Fin c)) :
    ¬Contains pattern213 (joinUpper v r) ↔
      ¬Contains pattern213 v ∧ ¬Contains pattern213 r := by
  let u := joinUpper v r
  have vl (i : Fin a) : (u (i.castAdd (c + 1))).val = c + 1 + (v i).val := by
    simp [u, joinUpper, blockSum, Equiv.sumComm, Nat.add_comm]
  have vz : u (Fin.natAdd a 0) = 0 := by
    apply Fin.ext
    simp [u, joinUpper, blockSum, Equiv.sumComm]
  have vr (i : Fin c) : (u (Fin.natAdd a i.succ)).val = (r i).val + 1 := by
    simp [u, joinUpper, blockSum, Equiv.sumComm]
  have lift (n : ℕ) (p : Equiv.Perm (Fin n)) (e : Fin n ↪o Fin (a + (c + 1)))
      (he : ∀ i j, p i < p j ↔ u (e i) < u (e j)) :
      Contains pattern213 p → Contains pattern213 u := by
    rintro ⟨f, hf⟩
    exact ⟨f.trans e, fun i j => (hf i j).trans (he _ _)⟩
  constructor
  · intro hu
    constructor
    · apply mt (lift a v (OrderEmbedding.ofStrictMono (Fin.castAdd (c + 1))
        (by intro i j hij; exact hij)) ?_) hu
      intro i j
      change v i < v j ↔ u (i.castAdd (c + 1)) < u (j.castAdd (c + 1))
      simp only [Fin.lt_def, vl, Nat.add_lt_add_iff_left]
    · apply mt (lift c r (OrderEmbedding.ofStrictMono (fun i => Fin.natAdd a i.succ)
        (by intro i j hij; simpa using hij)) ?_) hu
      intro i j
      change r i < r j ↔ u (Fin.natAdd a i.succ) < u (Fin.natAdd a j.succ)
      simp only [Fin.lt_def, vr, Nat.add_lt_add_iff_right]
  · rintro ⟨hv, hr⟩ ⟨f, hf⟩
    have p01 : f 0 < f 1 := f.strictMono (by decide)
    have p12 : f 1 < f 2 := f.strictMono (by decide)
    have q10 : u (f 1) < u (f 0) := (hf 1 0).mp (by decide)
    have q02 : u (f 0) < u (f 2) := (hf 0 2).mp (by decide)
    have left (i : Fin (a + (c + 1))) (hi : i.val < a) :
        (u i).val = c + 1 + (v ⟨i.val, hi⟩).val := vl ⟨i.val, hi⟩
    have right (i : Fin (a + (c + 1))) (hi : a < i.val) :
        (u i).val = (r ⟨i.val - a - 1, by have := i.isLt; omega⟩).val + 1 := by
      have ei : i = Fin.natAdd a (⟨i.val - a - 1, by have := i.isLt; omega⟩ : Fin c).succ := by
        apply Fin.ext; simp; omega
      exact (congrArg (fun x => (u x).val) ei).trans (vr _)
    have zero (i : Fin (a + (c + 1))) (hi : i.val = a) : u i = 0 := by
      have ei : i = Fin.natAdd a 0 := Fin.ext (by simpa using hi)
      rw [ei, vz]
    have sides : (∀ i, (f i).val < a) ∨ (∀ i, a < (f i).val) := by
      by_cases h2 : (f 2).val < a
      · left; intro i; fin_cases i <;> dsimp <;> omega
      by_cases h0 : a < (f 0).val
      · right; intro i; fin_cases i <;> dsimp <;> omega
      by_cases h0z : (f 0).val = a
      · rw [zero _ h0z] at q10; exact (Fin.not_lt_zero _ q10).elim
      have h0l : (f 0).val < a := by omega
      by_cases h2z : (f 2).val = a
      · rw [zero _ h2z] at q02; exact (Fin.not_lt_zero _ q02).elim
      have h2r : a < (f 2).val := by omega
      have e0 := left _ h0l
      have e2 := right _ h2r
      have hb := (r ⟨(f 2).val - a - 1, by have := (f 2).isLt; omega⟩).isLt
      omega
    rcases sides with hl | hh
    · apply hv
      let e : Fin 3 ↪o Fin a := OrderEmbedding.ofStrictMono
        (fun i => ⟨(f i).val, hl i⟩) (by intro i j hij; exact f.strictMono hij)
      refine ⟨e, fun i j => ?_⟩
      rw [hf]
      change (u (f i)).val < (u (f j)).val ↔ _
      rw [left _ (hl i), left _ (hl j)]
      exact Nat.add_lt_add_iff_left
    · apply hr
      let e : Fin 3 ↪o Fin c := OrderEmbedding.ofStrictMono
        (fun i => ⟨(f i).val - a - 1, by have := (f i).isLt; have := hh i; omega⟩)
        (by intro i j hij; have := f.strictMono hij; have := hh i; have := hh j
            change (f i).val - a - 1 < (f j).val - a - 1; omega)
      refine ⟨e, fun i j => ?_⟩
      rw [hf]
      change (u (f i)).val < (u (f j)).val ↔ _
      rw [right _ (hh i), right _ (hh j)]
      exact Nat.add_lt_add_iff_right

/-- Splitting at the actual minimum forces both value sets, hence unique standardized
children. Their sizes may be zero; there is no choice of a subset of upper values. -/
theorem minimum_factorization {a c : ℕ} (u : Equiv.Perm (Fin (a + (c + 1))))
    (hz : u (Fin.natAdd a 0) = 0) (hu : ¬Contains pattern213 u) :
    ∃! q : Equiv.Perm (Fin a) × Equiv.Perm (Fin c),
      joinUpper q.1 q.2 = u ∧ ¬Contains pattern213 q.1 ∧ ¬Contains pattern213 q.2 := by
  classical
  have nz (i : Fin (a + (c + 1))) (hi : i ≠ Fin.natAdd a 0) : 0 < u i := by
    apply Fin.pos_iff_ne_zero.mpr
    intro he
    exact hi (u.injective (he.trans hz.symm))
  have cross (i : Fin a) (j : Fin c) :
      u (Fin.natAdd a j.succ) < u (i.castAdd (c + 1)) := by
    have hn : u (i.castAdd (c + 1)) ≠ u (Fin.natAdd a j.succ) := by
      intro he
      have := congrArg Fin.val (u.injective he)
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_succ] at this
      omega
    by_contra hh
    have hv := lt_of_le_of_ne (le_of_not_gt hh) hn
    have hmin := nz (i.castAdd (c + 1)) (by
      intro he; have := congrArg Fin.val he; simp at this; omega)
    apply hu
    refine ⟨OrderEmbedding.ofStrictMono
      ![i.castAdd (c + 1), Fin.natAdd a 0, Fin.natAdd a j.succ] ?_, ?_⟩
    · intro s t hst
      fin_cases s <;> fin_cases t <;>
        simp_all only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
          Fin.reduceFinMk, Matrix.cons_val, Fin.lt_def, Fin.val_castAdd,
          Fin.val_natAdd, Fin.val_succ, Fin.val_zero] <;> omega
    · intro s t
      change pattern213 s < pattern213 t ↔
        u (![i.castAdd (c + 1), Fin.natAdd a 0, Fin.natAdd a j.succ] s) <
        u (![i.castAdd (c + 1), Fin.natAdd a 0, Fin.natAdd a j.succ] t)
      fin_cases s <;> fin_cases t <;> simp [pattern213, hz] <;> omega
  let lv : Fin a → Fin (a + (c + 1)) := fun i => u (i.castAdd (c + 1))
  let rv : Fin c → Fin (a + (c + 1)) := fun i => u (Fin.natAdd a i.succ)
  let v := (Tuple.sort lv).symm
  let r := (Tuple.sort rv).symm
  have lm : StrictMono (lv ∘ Tuple.sort lv) :=
    (Tuple.monotone_sort lv).strictMono_of_injective
      ((u.injective.comp (Fin.castAdd_injective a (c + 1))).comp (Tuple.sort lv).injective)
  have rm : StrictMono (rv ∘ Tuple.sort rv) :=
    (Tuple.monotone_sort rv).strictMono_of_injective
      ((u.injective.comp ((Fin.natAdd_injective (c + 1) a).comp (Fin.succ_injective c))).comp
        (Tuple.sort rv).injective)
  have leq (i j : Fin a) : v i < v j ↔ lv i < lv j := by
    simpa [v, Function.comp_def] using (lm.lt_iff_lt (a := v i) (b := v j)).symm
  have req (i j : Fin c) : r i < r j ↔ rv i < rv j := by
    simpa [r, Function.comp_def] using (rm.lt_iff_lt (a := r i) (b := r j)).symm
  have jl (v : Equiv.Perm (Fin a)) (r : Equiv.Perm (Fin c)) (i : Fin a) :
      (joinUpper v r (i.castAdd (c + 1))).val = c + 1 + (v i).val := by
    simp [joinUpper, blockSum, Equiv.sumComm, Nat.add_comm]
  have jz (v : Equiv.Perm (Fin a)) (r : Equiv.Perm (Fin c)) :
      joinUpper v r (Fin.natAdd a 0) = 0 := by
    apply Fin.ext; simp [joinUpper, blockSum, Equiv.sumComm]
  have jr (v : Equiv.Perm (Fin a)) (r : Equiv.Perm (Fin c)) (i : Fin c) :
      (joinUpper v r (Fin.natAdd a i.succ)).val = (r i).val + 1 := by
    simp [joinUpper, blockSum, Equiv.sumComm]
  have same (i j : Fin (a + (c + 1))) :
      joinUpper v r i < joinUpper v r j ↔ u i < u j := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · change _ ↔ lv i < lv j
      rw [← leq]
      simp only [Fin.lt_def, jl, Nat.add_lt_add_iff_left]
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [jz, hz]; simp
      · have := cross i j
        simp only [Fin.lt_def, jl, jr]
        have := (r j).isLt
        omega
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [jz, hz]
        have hn := nz (j.castAdd (c + 1)) (by
          intro he; have := congrArg Fin.val he; simp at this; omega)
        simp only [Fin.lt_def, jl, Fin.val_zero] at *
        omega
      · have := cross j i
        simp only [Fin.lt_def, jl, jr]
        have := (r i).isLt
        omega
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rw [jz, hz]
      · rw [jz, hz]
        have hn := nz (Fin.natAdd a j.succ) (by
          intro he; have := congrArg Fin.val he; simp at this)
        simp only [Fin.lt_def, jr, Fin.val_zero] at *
        omega
      · rw [jz, hz]; simp
      · change _ ↔ rv i < rv j
        rw [← req]
        simp only [Fin.lt_def, jr, Nat.add_lt_add_iff_right]
  have he : joinUpper v r = u := by
    have mono : StrictMono ((joinUpper v r).symm.trans u) := by
      intro i j hij
      apply (same _ _).mp
      simpa using hij
    have hid := (Equiv.Perm.monotone_iff _).mp mono.monotone
    apply Equiv.ext
    intro i
    have hh := Equiv.congr_fun hid (joinUpper v r i)
    simpa using hh.symm
  refine ⟨(v, r), ⟨he, (join_avoids_iff v r).mp (he.symm ▸ hu)⟩, ?_⟩
  rintro ⟨v', r'⟩ ⟨he', _⟩
  apply Prod.ext
  · apply Equiv.ext; intro i; apply Fin.ext
    change (v' i).val = (v i).val
    have hh := congrArg (fun p : Equiv.Perm (Fin (a + (c + 1))) =>
      (p (i.castAdd (c + 1))).val) (he'.trans he.symm)
    simp only [jl] at hh
    omega
  · apply Equiv.ext; intro i; apply Fin.ext
    change (r' i).val = (r i).val
    have hh := congrArg (fun p : Equiv.Perm (Fin (a + (c + 1))) =>
      (p (Fin.natAdd a i.succ)).val) (he'.trans he.symm)
    simp only [jr] at hh
    omega

/-- In-order concatenation retains repeated gaps at either side of the root. -/
def joinGaps {m a c : ℕ} (g : Fin (m + 1)) (v : Fin a → Fin (m + 1))
    (r : Fin c → Fin (m + 1)) : Fin (a + (c + 1)) → Fin (m + 1) :=
  Fin.addCases v (Fin.cases g r)

/-- Reconstruct one valid configuration on one entire bottom. The right deadline
is imposed only at this root; no monotonicity of `dead` is used. -/
def joinConfiguration {m a c l h : ℕ} (b : Equiv.Perm (Fin m))
    (g : Fin (m + 1)) (hl : l ≤ g.val) (hh : g.val ≤ h) (hd : g.val < dead b g.val)
    (v : IntervalConfiguration b l g.val a)
    (r : IntervalConfiguration b g.val (min h (dead b g.val - 1)) c) :
    IntervalConfiguration b l h (a + (c + 1)) := by
  have rightInterval : g.val ≤ min h (dead b g.val - 1) := le_min hh (by omega)
  let u := joinUpper v.val.val.1 r.val.val.1
  let γ := joinGaps g v.val.val.2.val r.val.val.2.val
  have gl (i : Fin a) : γ (i.castAdd (c + 1)) = v.val.val.2.val i := by simp [γ, joinGaps]
  have gz : γ (Fin.natAdd a 0) = g := by simp [γ, joinGaps]
  have gr (i : Fin c) : γ (Fin.natAdd a i.succ) = r.val.val.2.val i := by simp [γ, joinGaps]
  have vl (i : Fin a) : (u (i.castAdd (c + 1))).val = c + 1 + (v.val.val.1 i).val := by
    simp [u, joinUpper, blockSum, Equiv.sumComm, Nat.add_comm]
  have vz : u (Fin.natAdd a 0) = 0 := by
    apply Fin.ext; simp [u, joinUpper, blockSum, Equiv.sumComm]
  have vr (i : Fin c) : (u (Fin.natAdd a i.succ)).val = (r.val.val.1 i).val + 1 := by
    simp [u, joinUpper, blockSum, Equiv.sumComm]
  have hm : Monotone γ := by
    intro i j hij
    revert hij
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij
      rw [gl, gl]
      exact v.val.val.2.property hij
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rw [gl, gz]; exact (v.property i).2
      · intro _; rw [gl, gr]
        exact le_trans (v.property i).2 (r.property j).1
    · intro hij
      have := i.isLt; have := j.isLt
      simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij
      omega
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro _; rfl
      · intro _; rw [gz, gr]; exact (r.property j).1
      · intro hij; simp at hij
      · intro hij; rw [gr, gr]
        exact r.val.val.2.property (by simpa using hij)
  refine ⟨⟨(u, ⟨γ, hm⟩), (join_avoids_iff _ _).mpr
    ⟨v.val.property.1, r.val.property.1⟩, ?_⟩, ?_⟩
  · intro i j hij huv
    change (γ j).val < dead b (γ i).val
    revert hij huv
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · intro hij huv
      rw [gl, gl]
      exact v.val.property.2 i j hij (by
        change (u _).val < (u _).val at huv
        rw [vl, vl] at huv; omega)
    · refine Fin.cases ?_ (fun j => ?_) j
      · intro _ huv; rw [vz] at huv; exact (Fin.not_lt_zero _ huv).elim
      · intro _ huv
        change (u _).val < (u _).val at huv
        rw [vl, vr] at huv
        have := (r.val.val.1 j).isLt
        omega
    · intro hij _
      simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hij
      have := j.isLt; omega
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro hij _; exact (lt_irrefl _ hij).elim
      · intro _ _; rw [gz, gr]
        have := (r.property j).2
        omega
      · intro hij _; simp at hij
      · intro hij huv
        rw [gr, gr]
        exact r.val.property.2 i j (by simpa using hij) (by
          change (u _).val < (u _).val at huv
          rw [vr, vr] at huv; omega)
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · change l ≤ (γ _).val ∧ (γ _).val ≤ h
      rw [gl]
      exact ⟨(v.property i).1, le_trans (v.property i).2 hh⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · change l ≤ (γ _).val ∧ (γ _).val ≤ h
        rw [gz]; exact ⟨hl, le_trans rightInterval (min_le_left _ _)⟩
      · change l ≤ (γ _).val ∧ (γ _).val ≤ h
        rw [gr]
        exact ⟨le_trans hl (r.property i).1, le_trans (r.property i).2 (min_le_left _ _)⟩

/-- The disjoint splitting data, with both children still actual permutations over `b`. -/
def SplitActual {m : ℕ} (b : Equiv.Perm (Fin m)) (l h k : ℕ) :=
  Σ g : {g : Fin (m + 1) // l ≤ g.val ∧ g.val ≤ h}, Σ a : Fin (k + 1),
    IntervalActual b l g.val.val a.val ×
      IntervalActual b g.val.val (min h (dead b g.val.val - 1)) (k - a.val)

/-- Actual interval objects have a unique empty object and the minimum-split
convolution. The full interval is exactly the original, nonrecursive source count. -/
theorem actual_cardinal_recurrence {m : ℕ} (b : Equiv.Perm (Fin m))
    (hb : ¬Contains pattern132 b) {l h : ℕ} (_hlh : l ≤ h) (_hhm : h ≤ m) :
    intervalCount b l h 0 = 1 ∧
    (∀ k, Nonempty (IntervalActual b l h (k + 1) ≃ SplitActual b l h k) ∧
      intervalCount b l h (k + 1) =
        ∑ g : {g : Fin (m + 1) // l ≤ g.val ∧ g.val ≤ h}, ∑ a : Fin (k + 1),
          intervalCount b l g.val.val a.val *
            intervalCount b g.val.val (min h (dead b g.val.val - 1)) (k - a.val)) ∧
    (∀ k, intervalCount b 0 m k = count b k) := by
  classical
  let ea (l h k : ℕ) : IntervalActual b l h k ≃ IntervalConfiguration b l h k :=
    (actualEquiv b hb k).subtypeEquiv (fun _ => Iff.rfl)
  have dp (g : Fin (m + 1)) : g.val < dead b g.val := by
    let s : Shuffle m 0 := shuffleOfGaps Fin.elim0 (by intro i; exact Fin.elim0 i)
    let w := insert b (Equiv.refl (Fin 0)) s
    have he := (insertionEquiv m 0).symm_apply_apply ((b, Equiv.refl (Fin 0)), s)
    have hl : lowerPerm w = b := congrArg (fun x => x.1.1) he
    have hu : ¬Contains pattern213 (upperPerm w) := by
      rintro ⟨e, _⟩; exact Fin.elim0 (e 0)
    have hd := (gap_criterion w (hl.symm ▸ hb) hu).2.1 g.val (Nat.le_of_lt_succ g.isLt)
    simpa only [hl] using hd
  have (l h k : ℕ) : Finite (IntervalActual b l h k) := by
    unfold IntervalActual Actual
    infer_instance
  have zero : intervalCount b l h 0 = 1 := by
    rw [intervalCount, Nat.card_congr (ea l h 0)]
    apply Nat.card_eq_one_iff_exists.mpr
    let z : IntervalConfiguration b l h 0 :=
      ⟨⟨(Equiv.refl _, ⟨Fin.elim0, by intro i; exact Fin.elim0 i⟩),
        (by rintro ⟨f, _⟩; exact Fin.elim0 (f 0)), by intro i; exact Fin.elim0 i⟩,
        by intro i; exact Fin.elim0 i⟩
    refine ⟨z, fun y => ?_⟩
    apply Subtype.ext; apply Subtype.ext
    apply Prod.ext
    · apply Equiv.ext; intro i; exact Fin.elim0 i
    · apply Subtype.ext; funext i; exact Fin.elim0 i
  refine ⟨zero, ?_, ?_⟩
  · intro k
    let C := IntervalConfiguration b l h (k + 1)
    let D := Σ g : {g : Fin (m + 1) // l ≤ g.val ∧ g.val ≤ h}, Σ a : Fin (k + 1),
      IntervalConfiguration b l g.val.val a.val ×
        IntervalConfiguration b g.val.val (min h (dead b g.val.val - 1)) (k - a.val)
    let resize {s t l h : ℕ} (he : s = t) (w : IntervalConfiguration b l h s) :
        IntervalConfiguration b l h t := he ▸ w
    have rp {s t l h : ℕ} (he : s = t) (w : IntervalConfiguration b l h s) (i : Fin s) :
        ((resize he w).val.val.1 (Fin.cast he i)).val = (w.val.val.1 i).val := by
      subst t; rfl
    have rg {s t l h : ℕ} (he : s = t) (w : IntervalConfiguration b l h s) (i : Fin s) :
        (resize he w).val.val.2.val (Fin.cast he i) = w.val.val.2.val i := by
      subst t; rfl
    let sizeEq (a : Fin (k + 1)) : a.val + ((k - a.val) + 1) = k + 1 := by omega
    let lp (a : Fin (k + 1)) (i : Fin a.val) : Fin (k + 1) := ⟨i.val, by omega⟩
    let rp' (a : Fin (k + 1)) (i : Fin (k - a.val)) : Fin (k + 1) :=
      ⟨a.val + (i.val + 1), by omega⟩
    let f : D → C := fun x => resize (sizeEq x.2.1)
      (joinConfiguration b x.1.val x.1.property.1 x.1.property.2 (dp x.1.val) x.2.2.1 x.2.2.2)
    have fs (x : D) :
        (f x).val.val.1 x.2.1 = 0 ∧ (f x).val.val.2.val x.2.1 = x.1.val ∧
        (∀ i : Fin x.2.1.val,
          ((f x).val.val.1 (lp x.2.1 i)).val = k - x.2.1.val + 1 + (x.2.2.1.val.val.1 i).val ∧
          (f x).val.val.2.val (lp x.2.1 i) = x.2.2.1.val.val.2.val i) ∧
        (∀ i : Fin (k - x.2.1.val),
          ((f x).val.val.1 (rp' x.2.1 i)).val = (x.2.2.2.val.val.1 i).val + 1 ∧
          (f x).val.val.2.val (rp' x.2.1 i) = x.2.2.2.val.val.2.val i) := by
      rcases x with ⟨g, a, v, r⟩
      let w := joinConfiguration b g.val g.property.1 g.property.2 (dp g.val) v r
      have ez : Fin.cast (sizeEq a) (Fin.natAdd a.val 0) = a := Fin.ext (by simp)
      have vp (i) := rp (sizeEq a) w i
      have vg (i) := rg (sizeEq a) w i
      change (resize (sizeEq a) w).val.val.1 a = 0 ∧
        (resize (sizeEq a) w).val.val.2.val a = g.val ∧ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply Fin.ext
        have hp := vp (Fin.natAdd a.val 0)
        rw [ez] at hp
        exact hp.trans (by
          change (joinUpper v.val.val.1 r.val.val.1 (Fin.natAdd a.val 0)).val = 0
          simp [joinUpper, blockSum, Equiv.sumComm])
      · have hp := vg (Fin.natAdd a.val 0)
        rw [ez] at hp
        exact hp.trans (by
          change joinGaps g.val v.val.val.2.val r.val.val.2.val (Fin.natAdd a.val 0) = g.val
          simp [joinGaps])
      · intro i
        constructor
        · exact (vp (i.castAdd ((k - a.val) + 1))).trans (by
            change (joinUpper v.val.val.1 r.val.val.1 (i.castAdd ((k - a.val) + 1))).val = _
            simp [joinUpper, blockSum, Equiv.sumComm, Nat.add_comm])
        · exact (vg (i.castAdd ((k - a.val) + 1))).trans (by
            change joinGaps g.val v.val.val.2.val r.val.val.2.val (i.castAdd ((k - a.val) + 1)) = _
            simp [joinGaps])
      · intro i
        constructor
        · exact (vp (Fin.natAdd a.val i.succ)).trans (by
            change (joinUpper v.val.val.1 r.val.val.1 (Fin.natAdd a.val i.succ)).val = _
            simp [joinUpper, blockSum, Equiv.sumComm])
        · exact (vg (Fin.natAdd a.val i.succ)).trans (by
            change joinGaps g.val v.val.val.2.val r.val.val.2.val (Fin.natAdd a.val i.succ) = _
            simp [joinGaps])
    have fi : Function.Injective f := by
      intro x y he
      have amin (x : D) : (f x).val.val.1.symm 0 = x.2.1 := by
        apply (f x).val.val.1.injective
        rw [Equiv.apply_symm_apply, (fs x).1]
      have ha : x.2.1 = y.2.1 := by
        rw [← amin x, ← amin y, he]
      have hg : x.1 = y.1 := by
        apply Subtype.ext
        rw [← (fs x).2.1, ← (fs y).2.1, he, ha]
      rcases x with ⟨g, a, v, r⟩
      rcases y with ⟨g', a', v', r'⟩
      change g = g' at hg
      change a = a' at ha
      cases hg; cases ha
      congr 1
      apply congrArg (Sigma.mk a)
      apply Prod.ext
      · apply Subtype.ext; apply Subtype.ext
        apply Prod.ext
        · apply Equiv.ext; intro i; apply Fin.ext
          change (v.val.val.1 i).val = (v'.val.val.1 i).val
          have hx := ((fs ⟨g, a, v, r⟩).2.2.1 i).1
          have hy := ((fs ⟨g, a, v', r'⟩).2.2.1 i).1
          rw [he] at hx
          exact Nat.add_left_cancel (hx.symm.trans hy)
        · apply Subtype.ext; funext i
          exact (((fs ⟨g, a, v, r⟩).2.2.1 i).2).symm.trans
            ((congrArg (fun w : C => w.val.val.2.val (lp a i)) he).trans
              ((fs ⟨g, a, v', r'⟩).2.2.1 i).2)
      · apply Subtype.ext; apply Subtype.ext
        apply Prod.ext
        · apply Equiv.ext; intro i; apply Fin.ext
          change (r.val.val.1 i).val = (r'.val.val.1 i).val
          have hx := ((fs ⟨g, a, v, r⟩).2.2.2 i).1
          have hy := ((fs ⟨g, a, v', r'⟩).2.2.2 i).1
          rw [he] at hx
          exact Nat.add_right_cancel (hx.symm.trans hy)
        · apply Subtype.ext; funext i
          exact (((fs ⟨g, a, v, r⟩).2.2.2 i).2).symm.trans
            ((congrArg (fun w : C => w.val.val.2.val (rp' a i)) he).trans
              ((fs ⟨g, a, v', r'⟩).2.2.2 i).2)
    have fj : Function.Surjective f := by
      intro w
      let a : Fin (k + 1) := w.val.val.1.symm 0
      let c := k - a.val
      let w' := resize (sizeEq a).symm w
      let z : Fin (a.val + (c + 1)) := Fin.natAdd a.val 0
      have ez : Fin.cast (sizeEq a) z = a := Fin.ext (by simp [z])
      have wp (i : Fin (a.val + (c + 1))) :
          (w'.val.val.1 i).val = (w.val.val.1 (Fin.cast (sizeEq a) i)).val := by
        have hp := rp (sizeEq a).symm w (Fin.cast (sizeEq a) i)
        exact hp
      have wg (i : Fin (a.val + (c + 1))) :
          w'.val.val.2.val i = w.val.val.2.val (Fin.cast (sizeEq a) i) := by
        have hp := rg (sizeEq a).symm w (Fin.cast (sizeEq a) i)
        exact hp
      have hz : w'.val.val.1 z = 0 := by
        apply Fin.ext; rw [wp, ez]; exact congrArg Fin.val (w.val.val.1.apply_symm_apply 0)
      obtain ⟨⟨v, r⟩, ⟨he, hv, hr⟩, _⟩ :=
        minimum_factorization w'.val.val.1 hz w'.val.property.1
      let g := w'.val.val.2.val z
      have gb : l ≤ g.val ∧ g.val ≤ h := w'.property z
      let lam : Fin a.val → Fin (m + 1) := fun i => w'.val.val.2.val (i.castAdd (c + 1))
      let ρ : Fin c → Fin (m + 1) := fun i => w'.val.val.2.val (Fin.natAdd a.val i.succ)
      have vl (i : Fin a.val) :
          (w'.val.val.1 (i.castAdd (c + 1))).val = c + 1 + (v i).val := by
        rw [← he]
        simp [c, joinUpper, blockSum, Equiv.sumComm, Nat.add_comm]
      have vr (i : Fin c) :
          (w'.val.val.1 (Fin.natAdd a.val i.succ)).val = (r i).val + 1 := by
        rw [← he]
        simp [joinUpper, blockSum, Equiv.sumComm]
      let v' : IntervalConfiguration b l g.val a.val := by
        refine ⟨⟨(v, ⟨lam, ?_⟩), hv, ?_⟩, ?_⟩
        · intro i j hij; exact w'.val.val.2.property hij
        · intro i j hij huv
          change v i < v j at huv
          apply w'.val.property.2 (i.castAdd (c + 1)) (j.castAdd (c + 1)) hij
          change (w'.val.val.1 _).val < (w'.val.val.1 _).val
          rw [vl, vl]; exact Nat.add_lt_add_left huv _
        · intro i
          exact ⟨(w'.property _).1, w'.val.val.2.property (show i.castAdd (c + 1) ≤ z by
            change i.val ≤ a.val + 0; omega)⟩
      let r' : IntervalConfiguration b g.val (min h (dead b g.val - 1)) c := by
        refine ⟨⟨(r, ⟨ρ, ?_⟩), hr, ?_⟩, ?_⟩
        · intro i j hij; apply w'.val.val.2.property; simpa using hij
        · intro i j hij huv
          change r i < r j at huv
          apply w'.val.property.2 (Fin.natAdd a.val i.succ) (Fin.natAdd a.val j.succ)
            (by simpa using hij)
          change (w'.val.val.1 _).val < (w'.val.val.1 _).val
          rw [vr, vr]; exact Nat.add_lt_add_right huv _
        · intro i
          have hd := w'.val.property.2 z (Fin.natAdd a.val i.succ)
            (by simp [z]) (by rw [hz]; change 0 < (w'.val.val.1 _).val; rw [vr]; omega)
          refine ⟨w'.val.val.2.property (show z ≤ Fin.natAdd a.val i.succ by simp [z]), ?_⟩
          have hhi := (w'.property (Fin.natAdd a.val i.succ)).2
          change (ρ i).val ≤ min h (dead b g.val - 1)
          change (ρ i).val < dead b g.val at hd
          exact le_min hhi (by omega)
      let x : D := ⟨⟨g, gb⟩, a, v', r'⟩
      refine ⟨x, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      apply Prod.ext
      · apply Equiv.ext; intro i; apply Fin.ext
        obtain ⟨j, rfl⟩ := (finCongr (sizeEq a)).surjective i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · have hfx := ((fs x).2.2.1 j).1
          have hw := wp (j.castAdd (c + 1))
          rw [vl] at hw
          exact hfx.trans hw
        · refine Fin.cases ?_ (fun j => ?_) j
          · have hfx := congrArg Fin.val (fs x).1
            have hw := wp z
            rw [hz] at hw
            simpa [x, z, ez] using hfx.trans hw
          · have hfx := ((fs x).2.2.2 j).1
            have hw := wp (Fin.natAdd a.val j.succ)
            rw [vr] at hw
            exact hfx.trans hw
      · apply Subtype.ext; funext i
        obtain ⟨j, rfl⟩ := (finCongr (sizeEq a)).surjective i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · exact ((fs x).2.2.1 j).2.trans (wg (j.castAdd (c + 1)))
        · refine Fin.cases ?_ (fun j => ?_) j
          · simpa [x, z, ez] using (fs x).2.1.trans (wg z)
          · exact ((fs x).2.2.2 j).2.trans (wg (Fin.natAdd a.val j.succ))
    let ed : D ≃ SplitActual b l h k := Equiv.sigmaCongrRight (fun g =>
      Equiv.sigmaCongrRight (fun a => Equiv.prodCongr (ea l g.val.val a.val).symm
        (ea g.val.val (min h (dead b g.val.val - 1)) (k - a.val)).symm))
    let e := (ea l h (k + 1)).trans ((Equiv.ofBijective f ⟨fi, fj⟩).symm.trans ed)
    refine ⟨⟨e⟩, ?_⟩
    change Nat.card (IntervalActual b l h (k + 1)) = _
    rw [Nat.card_congr e]
    unfold SplitActual
    simp only [Nat.card_sigma, Nat.card_prod, intervalCount]
  · intro k
    unfold intervalCount count
    exact Nat.card_congr (Equiv.subtypeUnivEquiv (fun w : Actual b k => by
      intro i
      exact ⟨Nat.zero_le _, Nat.le_of_lt_succ (gap (extractShuffle w.val) i).isLt⟩))

end

end D5.S1.Words.Patterns.A398542MinimumRecurrence
namespace D5.S1.Words.Patterns.A398542Polynomial

open D5.S1.Words.Patterns.DerangementRatioNonconvergence (Contains)
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.A398542MinimumRecurrence
open Finset PowerSeries

noncomputable section

/-- Coefficients are cardinalities of actual source permutations. -/
def intervalSeries {m : ℕ} (b : Equiv.Perm (Fin m)) (l h : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (intervalCount b l h k : ℚ))

/-- The pinned Catalan series, with rational coefficients. -/
def catalanQ : PowerSeries ℚ := catalanSeries.map (Nat.castRingHom ℚ)

/-- The inverse of the constant-one series `1-2XC`. -/
def centralSeries : PowerSeries ℚ :=
  invOfUnit (1 - 2 * X * catalanQ) (Units.mk0 (1 : ℚ) one_ne_zero)

/-- The actual minimum split gives the interval equation. Singleton intervals
have the Catalan series, by uniqueness of its coefficient recurrence. -/
theorem actual_series {m : ℕ} (b : Equiv.Perm (Fin m))
    (hb : ¬Contains pattern132 b) :
    (∀ l h, l ≤ h → h ≤ m →
      intervalSeries b l h = 1 + X * ∑ g ∈ Icc l h,
        intervalSeries b l g * intervalSeries b g (min h (dead b g - 1))) ∧
    (∀ g ≤ m, intervalSeries b g g = catalanQ) := by
  classical
  have dp (g : ℕ) (hg : g ≤ m) : g < dead b g := by
    unfold dead
    apply (Finset.lt_min'_iff _ _).mpr
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · omega
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have := (Finset.mem_filter.mp hi).2.1
    omega
  have eqn (l h : ℕ) (hlh : l ≤ h) (hhm : h ≤ m) :
      intervalSeries b l h = 1 + X * ∑ g ∈ Icc l h,
        intervalSeries b l g * intervalSeries b g (min h (dead b g - 1)) := by
    have hc := actual_cardinal_recurrence b hb hlh hhm
    ext k
    cases k with
    | zero => simp [intervalSeries, hc.1]
    | succ k =>
      simp only [map_add, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add,
        coeff_succ_X_mul]
      simp only [map_sum, coeff_mul, intervalSeries, coeff_mk]
      rw [(hc.2.1 k).2]
      push_cast
      apply Finset.sum_bij (fun g _ => g.val.val)
      · intro g hg
        exact Finset.mem_Icc.mpr g.property
      · intro g hg j hj he
        apply Subtype.ext
        exact Fin.ext he
      · intro g hg
        have gh := Finset.mem_Icc.mp hg
        exact ⟨⟨⟨g, by omega⟩, gh⟩, Finset.mem_univ _, rfl⟩
      · intro g hg
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact Fin.sum_univ_eq_sum_range (fun a =>
          (intervalCount b l g.val.val a : ℚ) *
            (intervalCount b g.val.val (min h (dead b g.val.val - 1)) (k - a) : ℚ)) (k + 1)
  refine ⟨eqn, ?_⟩
  intro g hg
  have eg := eqn g g le_rfl hg
  have hmin : min g (dead b g - 1) = g := min_eq_left (by have := dp g hg; omega)
  simp only [Finset.Icc_self, Finset.sum_singleton, hmin] at eg
  have ec : catalanQ = 1 + X * (catalanQ * catalanQ) := by
    have hh := congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.catalanSeries_sq_mul_X_add_one
    simpa [catalanQ, pow_two, add_comm, mul_comm] using hh.symm
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simpa [intervalSeries, catalanQ] using
        congrArg (fun n : ℕ => (n : ℚ)) (actual_cardinal_recurrence b hb le_rfl hg).1
    | succ k =>
      rw [eg, ec]
      simp only [map_add, coeff_one, Nat.add_one_ne_zero, ↓reduceIte, zero_add,
        coeff_succ_X_mul]
      simp only [coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hij' := HasAntidiagonal.mem_antidiagonal.mp hij
      rw [ih ij.1 (by omega), ih ij.2 (by omega)]

end
end D5.S1.Words.Patterns.A398542Polynomial


namespace NortonDiagonal
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section

def prefixOK {n} (p : ℕ) (w : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ c.val < p ∧ w a < w c ∧ w c < w b

def highOK {n} (d : ℕ) (w : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ a b c : Fin n, a < b ∧ b < c ∧ d ≤ (w b).val ∧ w b < w a ∧ w a < w c

def ins {n : ℕ} (p : Fin (n+1)) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  (finSuccEquiv' p).trans (w.optionCongr.trans finSuccEquivLast.symm)

lemma ins_p {n} (p : Fin (n+1)) (w : Equiv.Perm (Fin n)) : ins p w p = Fin.last n := by
  simp [ins]

lemma ins_s {n} (p : Fin (n+1)) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    ins p w (p.succAbove i) = (w i).castSucc := by simp [ins, finSuccEquivLast_symm_some]

lemma lift_inj {n} (p : Fin (n+1)) : Function.Injective (ins p) := by
  intro u v huv
  apply Equiv.ext; intro i
  exact Fin.castSucc_injective _ (by simpa [ins_s] using congrArg (fun w : Equiv.Perm _ => w (p.succAbove i)) huv)

lemma lift_image {n} (p : Fin (n+1)) (w : Equiv.Perm (Fin (n+1))) (hw : w p = Fin.last n) :
    ∃ v, ins p v = w := by
  let t := (finSuccEquiv' p).symm.trans (w.trans finSuccEquivLast)
  have hn : t none = none := by simp [t, hw, finSuccEquivLast_last]
  refine ⟨t.removeNone, ?_⟩
  have ht : t.removeNone.optionCongr = t := by
    rw [map_equiv_removeNone, hn, Equiv.swap_self]
    exact one_mul t
  apply Equiv.ext; intro i
  change finSuccEquivLast.symm (t.removeNone.optionCongr (finSuccEquiv' p i)) = w i
  rw [ht]
  simp [t]

lemma before {n} (p : Fin (n+1)) (i : Fin n) : p.succAbove i < p ↔ i.val < p.val := by
  rcases lt_or_ge i.val p.val with h|h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]; exact Iff.rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ h]; change i.val + 1 < p.val ↔ _; omega

lemma ins_avoid {n : ℕ} (p : Fin (n+1)) (v : Equiv.Perm (Fin n)) :
    avoids1324 (ins p v) ↔ avoids1324 v ∧ prefixOK p.val v := by
  let w := ins p v
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · rintro ⟨a,b,c,d,hab,hbc,hcd,hac,hcb,hbd⟩
      apply hw
      refine ⟨_,_,_,_,p.strictMono_succAbove hab,p.strictMono_succAbove hbc,
        p.strictMono_succAbove hcd,?_,?_,?_⟩ <;> simpa only [ins_s, Fin.castSucc_lt_castSucc_iff] 
    · rintro ⟨a,b,c,hab,hbc,hp,hac,hcb⟩
      apply hw
      refine ⟨_,_,_,p,p.strictMono_succAbove hab,p.strictMono_succAbove hbc,(before p c).2 hp,
        ?_,?_,?_⟩ <;> simp only [ins_p, ins_s, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last] <;> assumption
  · rintro ⟨hv,hp⟩ ⟨a,b,c,d,hab,hbc,hcd,hac,hcb,hbd⟩
    have hlast (i j : Fin (n+1)) (hij : w i < w j) : i ≠ p := by
      intro hip; subst i
      have H := Fin.le_last (w j)
      change ins p v p < _ at hij
      rw [ins_p] at hij
      exact (not_lt_of_ge H) hij
    obtain ⟨a',rfl⟩ := Fin.exists_succAbove_eq (hlast _ _ hac)
    obtain ⟨b',rfl⟩ := Fin.exists_succAbove_eq (hlast _ _ hbd)
    obtain ⟨c',rfl⟩ := Fin.exists_succAbove_eq (hlast _ _ hcb)
    simp only [ins_s, Fin.castSucc_lt_castSucc_iff] at hac hcb hbd
    have ab := p.strictMono_succAbove.lt_iff_lt.mp hab
    have bc := p.strictMono_succAbove.lt_iff_lt.mp hbc
    by_cases hd : d=p
    · subst d; exact hp ⟨a',b',c',ab,bc,(before p c').1 hcd,hac,hcb⟩
    · obtain ⟨d',rfl⟩ := Fin.exists_succAbove_eq hd
      simp only [ins_s, Fin.castSucc_lt_castSucc_iff] at hbd
      exact hv ⟨a',b',c',d',ab,bc,p.strictMono_succAbove.lt_iff_lt.mp hcd,hac,hcb,hbd⟩

/-- The inverse permutation followed by reverse-complement, an involution. -/
def turn {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.trans (w.symm.trans Fin.revPerm)

lemma turning {n} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    turn w (w i).rev = i.rev := by simp [turn, Fin.revPerm]

lemma turn_twice {n} (w : Equiv.Perm (Fin n)) : turn (turn w) = w := by
  ext i; simp [turn, Fin.revPerm]

lemma turn_avoid_dir {n} (w : Equiv.Perm (Fin n)) (h : avoids1324 (turn w)) : avoids1324 w := by
  rintro ⟨a,b,c,d,ab,bc,cd,ac,cb,bd⟩
  apply h
  refine ⟨(w d).rev,(w b).rev,(w c).rev,(w a).rev,Fin.rev_lt_rev.mpr bd,Fin.rev_lt_rev.mpr cb,
    Fin.rev_lt_rev.mpr ac,?_,?_,?_⟩ <;> simp only [turning, Fin.rev_lt_rev] <;> assumption

lemma turn_avoid {n} (w : Equiv.Perm (Fin n)) : avoids1324 (turn w) ↔ avoids1324 w :=
  ⟨turn_avoid_dir w, fun h => turn_avoid_dir (turn w) (by simpa only [turn_twice] using h)⟩

lemma turn_high {n} (w : Equiv.Perm (Fin n)) {d p : ℕ} (hn : d+p=n) :
    highOK d (turn w) ↔ prefixOK p w := by
  have cut (i : Fin n) : d ≤ i.rev.val ↔ i.val < p := by
    change d ≤ n-(i.val+1) ↔ _
    have := i.isLt; omega
  constructor
  · rintro h ⟨a,b,c,ab,bc,cp,ac,cb⟩
    apply h
    refine ⟨(w b).rev,(w c).rev,(w a).rev,Fin.rev_lt_rev.mpr cb,Fin.rev_lt_rev.mpr ac,?_,?_,?_⟩
    · simpa only [turning, cut] using cp
    · simpa only [turning, Fin.rev_lt_rev] using bc
    · simpa only [turning, Fin.rev_lt_rev] using ab
  · rintro h ⟨a,b,c,ab,bc,bd,ba,ac⟩
    let v := turn w
    have hpos (i : Fin n) : w (v i).rev = i.rev := by
      simpa only [v, turn_twice] using turning v i
    apply h
    refine ⟨(v c).rev,(v a).rev,(v b).rev,Fin.rev_lt_rev.mpr ac,Fin.rev_lt_rev.mpr ba,?_,?_,?_⟩
    · apply (cut _).mp; simpa only [Fin.rev_rev] using bd
    · simpa only [hpos, Fin.rev_lt_rev] using bc
    · simpa only [hpos, Fin.rev_lt_rev] using ab

lemma diagonal_to_high (p d : ℕ) : diagonal p d =
    Nat.card {w : Equiv.Perm (Fin (d+p)) // avoids1324 w ∧ highOK d w} := by
  let n := p+d
  let a : Fin (n+1) := ⟨p, by dsimp [n]; omega⟩
  let f (w : {w : Equiv.Perm (Fin n) // avoids1324 w ∧ highOK d w}) :
      {v : Equiv.Perm (Fin (n+1)) // avoids1324 v ∧ v a = Fin.last n} :=
    ⟨ins a (turn w.val), (ins_avoid _ _).2 ⟨(turn_avoid _).2 w.property.1,
      (turn_high (turn w.val) (d := d) (p := p) (by dsimp [n]; omega)).1
        (by simpa only [turn_twice] using w.property.2)⟩, ins_p _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v huv
      apply Subtype.ext
      have ht := lift_inj a (congrArg Subtype.val huv)
      simpa only [turn_twice] using congrArg turn ht
    · rintro ⟨v,hv,hp⟩
      obtain ⟨w,rfl⟩ := lift_image a v hp
      have hh := (ins_avoid a w).1 hv
      refine ⟨⟨turn w,(turn_avoid w).2 hh.1,(turn_high w (d := d) (p := p)
        (by dsimp [n]; omega)).2 hh.2⟩,?_⟩
      apply Subtype.ext
      change ins a (turn (turn w)) = _
      rw [turn_twice]
  have hc := Nat.card_congr (Equiv.ofBijective f hf).symm
  change Nat.card {v : Equiv.Perm (Fin (n+1)) // avoids1324 v ∧ v a = Fin.last n} = _
  rw [hc]
  change Nat.card {w : Equiv.Perm (Fin (p+d)) // avoids1324 w ∧ highOK d w} = _
  rw [Nat.add_comm p d]

end
end NortonDiagonal

namespace NortonDiagonal
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section

/-- No upper 213 and no interleaving of a bottom ascent with an upper ascent. -/
def raw213 {k} (u : Equiv.Perm (Fin k)) : Prop :=
  ¬ ∃ a b c, a < b ∧ b < c ∧ u b < u a ∧ u a < u c

def noMix {m k} (b : Equiv.Perm (Fin m)) (u : Equiv.Perm (Fin k)) (G : Fin k → ℕ) : Prop :=
  ¬ ∃ (a c : Fin m) (x y : Fin k), a.val < G x ∧ G x ≤ c.val ∧ c.val < G y ∧
    b a < b c ∧ u x < u y

lemma gates {m k} (b : Equiv.Perm (Fin m)) (u : Equiv.Perm (Fin k)) (s : Shuffle m k) :
    let w := insert b u s
    (avoids1324 w ∧ highOK m w) ↔ avoids1324 b ∧ raw213 u ∧
      (∀ j : Fin k, prefixOK (gap s j).val b) ∧ noMix b u (fun j => (gap s j).val) := by
  dsimp only
  let w := insert b u s
  let L (i : Fin m) := s.positions (Sum.inl i)
  let U (i : Fin k) := s.positions (Sum.inr i)
  have LL (i j : Fin m) : L i < L j ↔ i < j := s.lower_mono.lt_iff_lt
  have UU (i j : Fin k) : U i < U j ↔ i < j := s.upper_mono.lt_iff_lt
  have LU (i : Fin m) (j : Fin k) : L i < U j ↔ i.val < (gap s j).val := (gap_spec s).2.1 i j
  have UL (i : Fin k) (j : Fin m) : U i < L j ↔ (gap s i).val ≤ j.val := by
    have hd : U i ≠ L j := s.positions.injective.ne (by simp)
    rw [← not_lt, ← LU]; omega
  have LLv (i j : Fin m) : w (L i) < w (L j) ↔ b i < b j := by
    simp [w,L,D5.S1.Words.Patterns.A398542FixedBottom.insert]
    rfl
  have UUv (i j : Fin k) : w (U i) < w (U j) ↔ u i < u j := by simp [w,U,D5.S1.Words.Patterns.A398542FixedBottom.insert]
  have LUv (i : Fin m) (j : Fin k) : w (L i) < w (U j) := by
    simp [w,L,U,D5.S1.Words.Patterns.A398542FixedBottom.insert]
    change (b i).val < m+(u j).val
    have := (b i).isLt; omega
  have ULv (i : Fin k) (j : Fin m) : ¬ w (U i) < w (L j) := (not_lt_of_gt (LUv j i))
  have Low (i : Fin m) : ¬ m ≤ (w (L i)).val := by simp [w,L,D5.S1.Words.Patterns.A398542FixedBottom.insert]
  have High (i : Fin k) : m ≤ (w (U i)).val := by simp [w,U,D5.S1.Words.Patterns.A398542FixedBottom.insert]
  have lr (i : Fin (m+k)) : (∃ a, i=L a) ∨ (∃ a, i=U a) := by
    obtain ⟨j|j,rfl⟩ := s.positions.surjective i
    · exact Or.inl ⟨_,rfl⟩
    · exact Or.inr ⟨_,rfl⟩
  change (avoids1324 w ∧ highOK m w) ↔ _
  constructor
  · rintro ⟨hw,hh⟩
    refine ⟨?_,?_,?_,?_⟩
    · rintro ⟨a,x,c,y,h1,h2,h3,h4,h5,h6⟩
      exact hw ⟨L a,L x,L c,L y,(LL ..).2 h1,(LL ..).2 h2,(LL ..).2 h3,
        (LLv ..).2 h4,(LLv ..).2 h5,(LLv ..).2 h6⟩
    · rintro ⟨x,y,z,h1,h2,h3,h4⟩
      exact hh ⟨U x,U y,U z,(UU ..).2 h1,(UU ..).2 h2,High y,(UUv ..).2 h3,(UUv ..).2 h4⟩
    · rintro y ⟨a,x,c,h1,h2,h3,h4,h5⟩
      exact hw ⟨L a,L x,L c,U y,(LL ..).2 h1,(LL ..).2 h2,(LU ..).2 h3,
        (LLv ..).2 h4,(LLv ..).2 h5,LUv x y⟩
    · rintro ⟨a,c,x,y,h1,h2,h3,h4,h5⟩
      exact hw ⟨L a,U x,L c,U y,(LU ..).2 h1,(UL ..).2 h2,(LU ..).2 h3,
        (LLv ..).2 h4,LUv c x,(UUv ..).2 h5⟩
  · rintro ⟨hb,hu,hp,hm⟩
    refine ⟨?_,?_⟩
    · rintro ⟨a,x,c,y,h1,h2,h3,h4,h5,h6⟩
      rcases lr a with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases lr x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
        rcases lr c with ⟨c,rfl⟩|⟨c,rfl⟩ <;> rcases lr y with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
        simp only [LL,UU,LU,UL,LLv,UUv,ULv,LUv] at h1 h2 h3 h4 h5 h6
      · exact hb ⟨_,_,_,_,h1,h2,h3,h4,h5,h6⟩
      · exact hp _ ⟨_,_,_,h1,h2,h3,h4,h5⟩
      · exact hm ⟨_,_,_,_,h1,h2,h3,h4,h6⟩
      · exact hu ⟨_,_,_,h2,h3,h5,h6⟩
      · exact hu ⟨_,_,_,h2,h3,h5,h6⟩
    · rintro ⟨a,x,c,h1,h2,h3,h4,h5⟩
      rcases lr a with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases lr x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
        rcases lr c with ⟨c,rfl⟩|⟨c,rfl⟩ <;>
        simp only [LL,UU,LU,UL,LLv,UUv,ULv,LUv,Low,High] at h1 h2 h3 h4 h5
      exact hu ⟨_,_,_,h1,h2,h4,h5⟩

end
end NortonDiagonal

namespace NortonDiagonal
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section

lemma prefix_down {m a b} {w : Equiv.Perm (Fin m)} (hab : a ≤ b)
    (h : prefixOK b w) : prefixOK a w := by
  rintro ⟨x,y,z,hxy,hyz,hz,hxz,hzy⟩
  exact h ⟨x,y,z,hxy,hyz,lt_of_lt_of_le hz hab,hxz,hzy⟩

lemma prefix_zero {m} (w : Equiv.Perm (Fin m)) : prefixOK 0 w := by
  rintro ⟨x,y,z,hxy,hyz,hz,hxz,hzy⟩; omega

lemma prefix_one {m} (w : Equiv.Perm (Fin m)) : prefixOK 1 w := by
  rintro ⟨x,y,z,hxy,hyz,hz,hxz,hzy⟩; omega

def height {m} (w : Equiv.Perm (Fin m)) : ℕ := by
  classical
  exact ((Finset.range (m+1)).filter (fun i => prefixOK i w)).max'
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prefix_zero _⟩⟩

lemma height_spec {m} (b : Equiv.Perm (Fin m)) : height b ≤ m ∧ prefixOK (height b) b ∧
    (∀ i ≤ m, prefixOK i b ↔ i ≤ height b) := by
  classical
  unfold height
  have he := Finset.max'_mem ((Finset.range (m+1)).filter (fun i => prefixOK i b))
    ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),prefix_zero _⟩⟩
  obtain ⟨hm,hp⟩ := Finset.mem_filter.mp he
  exact ⟨by have := Finset.mem_range.mp hm; omega,hp, fun i hi =>
    ⟨fun h => Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩),
     fun h => prefix_down h hp⟩⟩

lemma height_positive {m} (b : Equiv.Perm (Fin m)) (hm : 0 < m) : 0 < height b :=
  ((height_spec b).2.2 1 hm).1 (prefix_one b)

/-- Standardize an injective finite word by sorting its set of values. -/
def standard {h m} (f : Fin h → Fin m) (hf : Function.Injective f) : Equiv.Perm (Fin h) :=
  let e := Equiv.ofInjective f hf
  let o := Fintype.orderIsoFinOfCardEq (Set.range f)
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin h))
  e.trans o.symm.toEquiv

lemma std_lt {h m} (f : Fin h → Fin m) (hf : Function.Injective f) (a b : Fin h) :
    standard f hf a < standard f hf b ↔ f a < f b := by
  let e := Equiv.ofInjective f hf
  let o := Fintype.orderIsoFinOfCardEq (Set.range f)
    ((Fintype.card_congr e.symm).trans (Fintype.card_fin h))
  exact o.symm.lt_iff_lt

def seg {m} (b : Equiv.Perm (Fin m)) (l h : ℕ) (hh : l+h ≤ m) : Equiv.Perm (Fin h) :=
  standard (fun i => b ⟨l+i.val,by omega⟩) (by
    intro a c ha
    apply Fin.ext
    have ht := congrArg Fin.val (b.injective ha)
    dsimp at ht
    omega)

lemma seg_lt {m} (b : Equiv.Perm (Fin m)) (l h : ℕ) (hh : l+h ≤ m) (x y : Fin h) :
    seg b l h hh x < seg b l h hh y ↔
      b ⟨l+x.val,by omega⟩ < b ⟨l+y.val,by omega⟩ := std_lt _ _ _ _

def trunc {m} (b : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (height b)) :=
  seg b 0 (height b) (by simpa using (height_spec b).1)

lemma trunc_lt {m} (b : Equiv.Perm (Fin m)) (x y : Fin (height b)) :
    trunc b x < trunc b y ↔ b (x.castLE (height_spec b).1) < b (y.castLE (height_spec b).1) := by
  simpa [trunc, Fin.castLE] using seg_lt b 0 (height b) (by simpa using (height_spec b).1) x y

lemma prefix_trunc {m} (b : Equiv.Perm (Fin m)) (i : ℕ) : prefixOK i (trunc b) := by
  rintro ⟨a,c,z,hac,hcz,_,haz,hzc⟩
  apply (height_spec b).2.1
  exact ⟨_,_,_,hac,hcz,z.isLt,(trunc_lt _ _ _).mp haz,(trunc_lt _ _ _).mp hzc⟩

lemma avoids_of_prefix {m} (b : Equiv.Perm (Fin m)) (hb : prefixOK m b) : avoids1324 b := by
  rintro ⟨a,x,c,y,hax,hxc,hcy,hac,hcx,hxy⟩
  exact hb ⟨a,x,c,hax,hxc,c.isLt,hac,hcx⟩

lemma mix_trunc {m k} (b : Equiv.Perm (Fin m)) (u : Equiv.Perm (Fin k))
    (G : Fin k → ℕ) (hg : ∀ j, G j ≤ height b) : noMix b u G ↔ noMix (trunc b) u G := by
  constructor
  · rintro h ⟨a,c,x,y,h1,h2,h3,h4,h5⟩
    exact h ⟨_,_,x,y,h1,h2,h3,(trunc_lt _ _ _).mp h4,h5⟩
  · rintro h ⟨a,c,x,y,h1,h2,h3,h4,h5⟩
    let a' : Fin (height b) := ⟨a.val,lt_of_lt_of_le h1 (hg x)⟩
    let c' : Fin (height b) := ⟨c.val,lt_of_lt_of_le h3 (hg y)⟩
    exact h ⟨a',c',x,y,h1,h2,h3,(trunc_lt b a' c').mpr h4,h5⟩

end
end NortonDiagonal

namespace NortonDiagonal
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section
open scoped Classical

abbrev Gaps (m k : ℕ) := {g : Fin k → Fin (m+1) // Monotone g}
abbrev Cell (m k : ℕ) := Equiv.Perm (Fin k) × Gaps m k

def good {m k} (b : Equiv.Perm (Fin m)) (c : Cell m k) := raw213 c.1 ∧
  (∀ j, prefixOK (c.2.val j).val b) ∧ noMix b c.1 (fun j => (c.2.val j).val)

def Bits {m} (b : Equiv.Perm (Fin m)) (k : ℕ) := {c : Cell m k // good b c}

def reduction {m k} (b : Equiv.Perm (Fin m)) : Bits b k ≃ Bits (trunc b) k where
  toFun := fun ⟨⟨u,⟨g,mg⟩⟩,hu,hp,hm⟩ => by
    have hcap (i : Fin k) : (g i).val ≤ height b :=
      ((height_spec b).2.2 _ (by have := (g i).isLt; omega)).mp (hp i)
    let g' : Fin k → Fin (height b+1) := fun i => ⟨(g i).val,by have := hcap i; omega⟩
    exact ⟨(u,⟨g',fun _ _ hij => mg hij⟩),hu,fun i => prefix_trunc b _,(mix_trunc b u _ hcap).mp hm⟩
  invFun := fun ⟨⟨u,⟨g,mg⟩⟩,hu,_,hm⟩ => by
    have hcap (i : Fin k) : (g i).val ≤ height b := Nat.le_of_lt_succ (g i).isLt
    let g' : Fin k → Fin (m+1) := fun i => ⟨(g i).val,by have := (hcap i).trans (height_spec b).1; omega⟩
    exact ⟨(u,⟨g',fun _ _ hij => mg hij⟩),hu,fun i => prefix_down (hcap i) (height_spec b).2.1,
      (mix_trunc b u _ hcap).mpr hm⟩
  left_inv := by rintro ⟨⟨u,⟨g,mg⟩⟩,hu,hp,hm⟩; rfl
  right_inv := by rintro ⟨⟨u,⟨g,mg⟩⟩,hu,hp,hm⟩; rfl

def cellEquiv (m k : ℕ) : Equiv.Perm (Fin m) × Cell m k ≃ Equiv.Perm (Fin (m+k)) :=
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (gapEquiv m k).symm)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans (insertionEquiv m k))

lemma cell_gates {m k : ℕ} (b : Equiv.Perm (Fin m)) (c : Cell m k) :
    let w := cellEquiv m k (b,c)
    (avoids1324 w ∧ highOK m w) ↔ avoids1324 b ∧ good b c := by
  let s := (gapEquiv m k).symm c.2
  have h := gates b c.1 s
  have hg : gap s = c.2.val := congrArg Subtype.val ((gapEquiv m k).apply_symm_apply c.2)
  change (avoids1324 (D5.S1.Words.Patterns.A398542FixedBottom.insert b c.1 s) ∧ highOK m (D5.S1.Words.Patterns.A398542FixedBottom.insert b c.1 s)) ↔ _
  simpa only [good,hg] using h

def split (m k : ℕ) : {w : Equiv.Perm (Fin (m+k)) // avoids1324 w ∧ highOK m w} ≃
    Σ b : {b : Equiv.Perm (Fin m) // avoids1324 b}, Bits b.val k := by
  let e := (cellEquiv m k).subtypeEquiv (p := fun bc => avoids1324 bc.1 ∧ good bc.1 bc.2)
      (q := fun w => avoids1324 w ∧ highOK m w) (fun bc => (cell_gates bc.1 bc.2).symm)
  refine e.symm.trans ?_
  let f (w : {bc : Equiv.Perm (Fin m) × Cell m k // avoids1324 bc.1 ∧ good bc.1 bc.2}) :
      Σ b : {b : Equiv.Perm (Fin m) // avoids1324 b}, Bits b.val k :=
    ⟨⟨w.val.1,w.property.1⟩,w.val.2,w.property.2⟩
  exact ⟨f,fun ⟨⟨b,hb⟩,⟨c,hc⟩⟩ => ⟨(b,c),hb,hc⟩,by rintro ⟨⟨b,c⟩,h⟩;rfl,
    by rintro ⟨⟨b,hb⟩,⟨c,hc⟩⟩;rfl⟩

lemma cell_words {m k : ℕ} (w : Equiv.Perm (Fin (m + k))) :
      lowerWord w = List.ofFn (fun i => (lowerPerm w i).val) ∧
      upperWord w = List.ofFn (fun i => (upperPerm w i).val) := by
    have filtered {n r : ℕ} (p : Fin n → Prop) [DecidablePred p]
        (e : Fin r ≃o {i // p i}) :
        (List.finRange n).filter (fun i => decide (p i)) =
          List.ofFn (fun i => (e i).val) := by
      apply List.SortedLT.eq_of_mem_iff
      · exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
      · exact ((Subtype.strictMono_coe _).comp e.strictMono).sortedLT_ofFn
      · intro x
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_ofFn]
        constructor
        · intro hx
          obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
          exact ⟨i, congrArg Subtype.val hi⟩
        · rintro ⟨i, rfl⟩; exact (e i).property
    constructor
    · unfold lowerWord
      rw [List.ofFn_eq_map, List.filter_map]
      change ((List.finRange (m + k)).filter (fun i => decide ((w i).val < m))).map
        (fun i => (w i).val) = _
      rw [filtered _ (lowerOrder w), List.map_ofFn]
      rfl
    · unfold upperWord
      rw [List.ofFn_eq_map, List.filter_map]
      have hp : (fun i : Fin (m + k) => decide (m ≤ (w i).val)) =
          (fun i => decide (¬(w i).val < m)) := by ext i; simp
      change (((List.finRange (m + k)).filter (fun i => decide (m ≤ (w i).val))).map
        (fun i => (w i).val)).map (· - m) = _
      rw [hp, filtered _ (upperOrder w), List.map_ofFn, List.map_ofFn]
      rfl

lemma lower_eq {m k : ℕ} {b : Equiv.Perm (Fin m)} (w : Equiv.Perm (Fin (m + k)))
      (hw : lowerWord w = List.ofFn (fun i => (b i).val)) : lowerPerm w = b := by
    have hl := (cell_words w).1.symm.trans hw
    apply Equiv.ext
    intro i
    apply Fin.ext
    have he := congrArg (fun l : List ℕ => l[i.val]?) hl
    simpa using he

lemma lit4 {n} (w : Equiv.Perm (Fin n)) : avoids1324 w ↔ ¬Contains pattern1324 w := by
  constructor
  · rintro h ⟨v,hv⟩; apply h
    exact ⟨v 0,v 1,v 2,v 3,v.strictMono (by decide),v.strictMono (by decide),v.strictMono (by decide),(hv 0 2).mp (by decide),(hv 2 1).mp (by decide),(hv 1 3).mp (by decide)⟩
  · rintro h ⟨a,b,c,d,h0,h1,h2,h3,h4,h5⟩; apply h
    refine ⟨OrderEmbedding.ofStrictMono ![a,b,c,d] ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i j
      change pattern1324 i < pattern1324 j ↔ w (![a,b,c,d] i) < w (![a,b,c,d] j)
      fin_cases i <;> fin_cases j <;> simp [pattern1324] <;> omega

lemma lit3 {n} (w : Equiv.Perm (Fin n)) : raw213 w ↔ ¬Contains pattern213 w := by
  constructor
  · rintro h ⟨v,hv⟩; apply h
    exact ⟨v 0,v 1,v 2,v.strictMono (by decide),v.strictMono (by decide),(hv 1 0).mp (by decide),(hv 0 2).mp (by decide)⟩
  · rintro h ⟨a,b,c,h0,h1,h2,h3⟩; apply h
    refine ⟨OrderEmbedding.ofStrictMono ![a,b,c] ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i j
      change pattern213 i < pattern213 j ↔ w (![a,b,c] i) < w (![a,b,c] j)
      fin_cases i <;> fin_cases j <;> simp [pattern213] <;> omega

lemma lit1 {n} (w : Equiv.Perm (Fin n)) : prefixOK n w ↔ ¬Contains pattern132 w := by
  constructor
  · rintro h ⟨v,hv⟩; apply h
    exact ⟨v 0,v 1,v 2,v.strictMono (by decide),v.strictMono (by decide),(v 2).isLt,(hv 0 2).mp (by decide),(hv 2 1).mp (by decide)⟩
  · rintro h ⟨a,b,c,h0,h1,h2,h3,h4⟩; apply h
    refine ⟨OrderEmbedding.ofStrictMono ![a,b,c] ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
    · intro i j
      change pattern132 i < pattern132 j ↔ w (![a,b,c] i) < w (![a,b,c] j)
      fin_cases i <;> fin_cases j <;> simp [pattern132] <;> omega

lemma hi_lit {m k} (w : Equiv.Perm (Fin (m+k))) : highOK m w ↔ raw213 (upperPerm w) := by
  obtain ⟨⟨⟨b,u⟩,s⟩,rfl⟩ := (insertionEquiv m k).surjective w
  let v := insert b u s
  have he := (insertionEquiv m k).symm_apply_apply ((b,u),s)
  have hupper : upperPerm v = u := congrArg (fun z => z.1.2) he
  change highOK m v ↔ raw213 (upperPerm v)
  rw [hupper]
  let U (i : Fin k) := s.positions (Sum.inr i)
  have uu (i j : Fin k) : v (U i) < v (U j) ↔ u i < u j := by simp [v,U,D5.S1.Words.Patterns.A398542FixedBottom.insert]
  have high (i : Fin k) : m ≤ (v (U i)).val := by simp [v,U,D5.S1.Words.Patterns.A398542FixedBottom.insert]
  have inv (i : Fin (m+k)) (hi : m ≤ (v i).val) : ∃ j, i=U j := by
    obtain ⟨j|j,rfl⟩ := s.positions.surjective i
    · have hh : m ≤ (b j).val := by simpa [v,D5.S1.Words.Patterns.A398542FixedBottom.insert] using hi
      exact (Nat.not_le_of_lt (b j).isLt hh).elim
    · exact ⟨_,rfl⟩
  constructor
  · rintro h ⟨a,b,c,h1,h2,h3,h4⟩
    exact h ⟨_,_,_,s.upper_mono h1,s.upper_mono h2,high b,(uu _ _).mpr h3,(uu _ _).mpr h4⟩
  · rintro h ⟨a,b,c,h1,h2,h3,h4,h5⟩
    obtain ⟨i,rfl⟩ := inv a (by omega)
    obtain ⟨j,rfl⟩ := inv b h3
    obtain ⟨l,rfl⟩ := inv c (by omega)
    exact h ⟨_,_,_,s.upper_mono.lt_iff_lt.mp h1,s.upper_mono.lt_iff_lt.mp h2,(uu _ _).mp h4,(uu _ _).mp h5⟩

lemma lower_cell {m k} (b : Equiv.Perm (Fin m)) (c : Cell m k) :
    lowerPerm (cellEquiv m k (b,c)) = b := by
  exact congrArg (fun z => z.1.1) ((insertionEquiv m k).symm_apply_apply
    ((b,c.1),(gapEquiv m k).symm c.2))

def toActual {m} (b : Equiv.Perm (Fin m)) (hb : avoids1324 b) (k : ℕ) : Bits b k ≃ Actual b k := by
  let f (z : Bits b k) : Actual b k := by
    let w := cellEquiv m k (b,z.val)
    have h := (cell_gates b z.val).2 ⟨hb,z.property⟩
    have hl : lowerPerm w = b := lower_cell _ _
    exact ⟨w, (cell_words w).1.trans (by rw [hl]),(lit4 w).1 h.1,
      (lit3 _).1 ((hi_lit w).1 h.2)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y he
    exact Subtype.ext (congrArg Prod.snd ((cellEquiv m k).injective (congrArg Subtype.val he)))
  · rintro ⟨w,hl,hv,hu⟩
    obtain ⟨⟨t,c⟩,rfl⟩ := (cellEquiv m k).surjective w
    have ht : t=b := (lower_cell t c).symm.trans (lower_eq _ hl)
    subst t
    let v := cellEquiv m k (b,c)
    have h := (cell_gates b c).1 ⟨(lit4 v).2 hv,(hi_lit v).2 ((lit3 _).2 hu)⟩
    exact ⟨⟨c,h.2⟩,rfl⟩

theorem diagonal_sum (m k : ℕ) : diagonal k m = ∑ b : {b : Equiv.Perm (Fin m) // avoids1324 b},
    count (trunc b.val) k := by
  classical
  rw [diagonal_to_high, Nat.card_congr (split m k)]
  let e (b : {b : Equiv.Perm (Fin m) // avoids1324 b}) : Bits b.val k ≃ Actual (trunc b.val) k :=
    (reduction b.val).trans (toActual _ (avoids_of_prefix _ (prefix_trunc b.val _)) k)
  letI (b : {b : Equiv.Perm (Fin m) // avoids1324 b}) : Finite (Actual (trunc b.val) k) := by
    unfold Actual; infer_instance
  rw [Nat.card_congr (Equiv.sigmaCongrRight e), Nat.card_sigma]
  rfl

end
end NortonDiagonal

namespace NortonDiagonal
open Finset PowerSeries
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.A398542MinimumRecurrence
open D5.S1.Words.Patterns.A398542Polynomial
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section

def rep {m} (b : Equiv.Perm (Fin m)) (l h : ℕ) : Polynomial ℚ :=
  1 + ∑ g ∈ Ioo l h, if hg : g ∈ Ioo l h then
    let r := min h (dead b g - 1)
    if r=g then Polynomial.C (1/2 : ℚ) * (Polynomial.X-1) * rep b l g
    else Polynomial.C (1/4 : ℚ) * (Polynomial.X^2-1) * rep b l g * rep b g r
    else 0
termination_by h-l
decreasing_by
  all_goals have := Finset.mem_Ioo.mp hg
  all_goals omega

def term {m} (b : Equiv.Perm (Fin m)) (l h g : ℕ) : Polynomial ℚ :=
  let r := min h (dead b g - 1)
  if r=g then Polynomial.C (1/2 : ℚ) * (Polynomial.X-1) * rep b l g
  else Polynomial.C (1/4 : ℚ) * (Polynomial.X^2-1) * rep b l g * rep b g r

lemma rep_step {m} (b : Equiv.Perm (Fin m)) (l h : ℕ) :
    rep b l h = 1 + ∑ g ∈ Ioo l h, term b l h g := by
  rw [rep]
  congr 1
  exact Finset.sum_congr rfl fun g hg => by simp only [dif_pos hg,term]

theorem rep_proof {m : ℕ} (b : Equiv.Perm (Fin m))
    (hb : ¬Contains pattern132 b) {l h : ℕ}
    (hlh : l < h) (hhm : h ≤ m) (guard : h < dead b l) :
    (rep b l h).natDegree ≤ 2 * (h - l) - 2 ∧
      intervalSeries b l h = centralSeries * (rep b l h).eval₂ PowerSeries.C centralSeries := by
  classical
  let T := centralSeries
  let C := catalanQ
  let s : PowerSeries ℚ := 1 - 2 * X * C
  have ec : C ^ 2 * X + 1 = C := by
    simpa [C, catalanQ] using congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.catalanSeries_sq_mul_X_add_one
  have ss : s * s = 1 - 4 * X := by
    have h1 : X * C ^ 2 = C - 1 := by
      rw [mul_comm]
      exact eq_sub_of_add_eq ec
    have h2 : X ^ 2 * C ^ 2 = X * C - X := by
      calc
        X ^ 2 * C ^ 2 = X * (X * C ^ 2) := by ring
        _ = X * (C - 1) := by rw [h1]
        _ = X * C - X := by ring
    calc
      s * s = 1 - 4 * (X * C) + 4 * (X ^ 2 * C ^ 2) := by dsimp [s]; ring
      _ = 1 - 4 * X := by rw [h2]; ring
  have st : s * T = 1 := by
    apply PowerSeries.mul_invOfUnit
    simp [s]
  have ts : T * s = 1 := by rw [mul_comm, st]
  have t2 : 4 * X * T ^ 2 = T ^ 2 - 1 := by
    calc
      4 * X * T ^ 2 = T ^ 2 - T ^ 2 * (s * s) := by rw [ss]; ring
      _ = T ^ 2 - (T * s) ^ 2 := by ring
      _ = T ^ 2 - 1 := by rw [ts]; ring
  have tc : 2 * X * C * T = T - 1 := by
    calc
      2 * X * C * T = T - s * T := by dsimp [s]; ring
      _ = T - 1 := by rw [st]
  have scalar (a : ℚ) (ha : a ≠ 0) :
      (PowerSeries.C a⁻¹ : PowerSeries ℚ) * PowerSeries.C a = 1 := by
    rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have xt2 : X * T ^ 2 = PowerSeries.C (1 / 4 : ℚ) * (T ^ 2 - 1) := by
    rw [← t2]
    have hc : (PowerSeries.C (1 / 4 : ℚ) : PowerSeries ℚ) * 4 = 1 := by
      simpa only [one_div, map_ofNat] using scalar 4 (by norm_num)
    calc
      X * T ^ 2 = (PowerSeries.C (1 / 4 : ℚ) * 4) * (X * T ^ 2) := by rw [hc, one_mul]
      _ = _ := by ring
  have xct : X * C * T = PowerSeries.C (1 / 2 : ℚ) * (T - 1) := by
    rw [← tc]
    have hc : (PowerSeries.C (1 / 2 : ℚ) : PowerSeries ℚ) * 2 = 1 := by
      simpa only [one_div, map_ofNat] using scalar 2 (by norm_num)
    calc
      X * C * T = (PowerSeries.C (1 / 2 : ℚ) * 2) * (X * C * T) := by rw [hc, one_mul]
      _ = _ := by ring
  obtain ⟨equation, singleton⟩ := actual_series b hb
  have dp (g : ℕ) (hg : g ≤ m) : g < dead b g := by
    unfold dead
    apply (Finset.lt_min'_iff _ _).mpr
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · omega
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    have := (Finset.mem_filter.mp hi).2.1
    omega
  have induction_step (w : ℕ) : ∀ l h, h - l = w → l < h → h ≤ m → h < dead b l →
      (rep b l h).natDegree ≤ 2 * w - 2 ∧
        intervalSeries b l h = T * (rep b l h).eval₂ PowerSeries.C T := by
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro l h hw hlh hhm guard
      have terms (g : ℕ) (hg : g ∈ Ioo l h) :
          (term b l h g).natDegree ≤ 2 * w - 2 ∧
            T * (term b l h g).eval₂ PowerSeries.C T = X * T *
              intervalSeries b l g * intervalSeries b g (min h (dead b g - 1)) := by
        obtain ⟨hlg, hgh⟩ := Finset.mem_Ioo.mp hg
        let A := rep b l g
        obtain ⟨hA, eA⟩ := ih (g - l) (by omega) l g rfl hlg (by omega) (by omega)
        change A.natDegree ≤ _ at hA
        change intervalSeries b l g = T * A.eval₂ _ _ at eA
        let r := min h (dead b g - 1)
        have gr : g ≤ r := le_min (by omega) (by have := dp g (by omega); omega)
        have rh : r ≤ h := min_le_left _ _
        by_cases he : r = g
        · have er : intervalSeries b g r = C := by rw [he]; exact singleton g (by omega)
          unfold term
          dsimp only
          rw [if_pos he]
          constructor
          · have hd : (Polynomial.C (1 / 2 : ℚ) * (Polynomial.X - 1) * A).natDegree ≤
                1 + A.natDegree := by
              apply le_trans Polynomial.natDegree_mul_le
              apply Nat.add_le_add_right
              apply le_trans Polynomial.natDegree_mul_le
              simp only [Polynomial.natDegree_C, zero_add]
              apply le_trans (Polynomial.natDegree_sub_le _ _)
              simp
            exact hd.trans (by omega)
          · change T * _ = X * T * intervalSeries b l g * intervalSeries b g r
            rw [eA, er]
            simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_sub,
              Polynomial.eval₂_X, Polynomial.eval₂_one]
            calc
              T * (PowerSeries.C (1 / 2 : ℚ) * (T - 1) * A.eval₂ PowerSeries.C T) =
                  T * (X * C * T) * A.eval₂ PowerSeries.C T := by rw [xct]; ring
              _ = _ := by ring
        · have gr' : g < r := by omega
          let B := rep b g r
          obtain ⟨hB, eB⟩ := ih (r - g) (by omega) g r rfl gr' (by omega)
            (by have := min_le_right h (dead b g - 1); have := dp g (by omega); dsimp [r]; omega)
          change B.natDegree ≤ _ at hB
          change intervalSeries b g r = T * B.eval₂ _ _ at eB
          unfold term
          dsimp only
          rw [if_neg he]
          constructor
          · have hd : (Polynomial.C (1 / 4 : ℚ) * (Polynomial.X ^ 2 - 1) * A * B).natDegree ≤
                2 + A.natDegree + B.natDegree := by
              apply le_trans Polynomial.natDegree_mul_le
              apply Nat.add_le_add_right
              apply le_trans Polynomial.natDegree_mul_le
              apply Nat.add_le_add_right
              apply le_trans Polynomial.natDegree_mul_le
              simp only [Polynomial.natDegree_C, zero_add]
              apply le_trans (Polynomial.natDegree_sub_le _ _)
              simp
            exact hd.trans (by omega)
          · change T * _ = X * T * intervalSeries b l g * intervalSeries b g r
            rw [eA, eB]
            simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_sub,
              Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]
            calc
              T * (PowerSeries.C (1 / 4 : ℚ) * (T ^ 2 - 1) *
                  A.eval₂ PowerSeries.C T * B.eval₂ PowerSeries.C T) =
                  T * (X * T ^ 2) * A.eval₂ PowerSeries.C T * B.eval₂ PowerSeries.C T := by
                    rw [xt2]; ring
              _ = _ := by ring
      rw [rep_step b l h]
      constructor
      · apply Polynomial.natDegree_add_le_of_degree_le (by simp)
        exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun g hg => (terms g hg).1)
      · have e := equation l h (by omega) hhm
        have decomp : Icc l h = insert l (insert h (Ioo l h)) := by
          ext j
          simp only [mem_Icc, mem_insert, mem_Ioo]
          omega
        rw [decomp, sum_insert (by simp; omega), sum_insert (by simp)] at e
        have ml : min h (dead b l - 1) = h := min_eq_left (by omega)
        have mh : min h (dead b h - 1) = h := min_eq_left (by have := dp h hhm; omega)
        rw [ml, mh, singleton l (by omega), singleton h hhm] at e
        have isolated : s * intervalSeries b l h = 1 + X * ∑ g ∈ Ioo l h,
            intervalSeries b l g * intervalSeries b g (min h (dead b g - 1)) := by
          dsimp [s, C]
          linear_combination e
        have solve : intervalSeries b l h = T + ∑ g ∈ Ioo l h,
            X * T * intervalSeries b l g * intervalSeries b g (min h (dead b g - 1)) := by
          calc
            intervalSeries b l h = T * (s * intervalSeries b l h) := by
              rw [← mul_assoc, ts, one_mul]
            _ = T * (1 + X * ∑ g ∈ Ioo l h,
                intervalSeries b l g * intervalSeries b g (min h (dead b g - 1))) := by
              rw [isolated]
            _ = _ := by
              simp only [mul_add, mul_one, Finset.mul_sum]
              congr 1
              apply sum_congr rfl
              intros
              ring
        rw [solve]
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_finsetSum,
          mul_add, mul_one, Finset.mul_sum]
        congr 1
        exact sum_congr rfl (fun g hg => (terms g hg).2.symm)
  exact induction_step (h - l) l h rfl hlh hhm guard


end
end NortonDiagonal

namespace NortonDiagonal
open D5.S1.Words.Patterns.A398542FixedBottom
open Finset
noncomputable section
open scoped Classical
lemma prefix_min_spec {m} (b : Equiv.Perm (Fin m)) (g : ℕ) (j : Fin m) : prefixMin b g < (b j).val ↔
      ∃ i : Fin m, i.val < g ∧ b i < b j := by
    constructor
    · intro h
      have hm := Finset.min'_mem
        (Insert.insert m ((Finset.univ.filter (fun i : Fin m => i.val < g)).image
          (fun i => (b i).val))) (Finset.insert_nonempty _ _)
      change prefixMin b g ∈ _ at hm
      rcases Finset.mem_insert.mp hm with hm | hm
      · have := (b j).isLt; omega
      · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
        exact ⟨i, (Finset.mem_filter.mp hi).2, by change (b i).val < (b j).val; omega⟩
    · rintro ⟨i, hi, hij⟩
      have hle : prefixMin b g ≤ (b i).val := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩))
      exact lt_of_le_of_lt hle hij

lemma dead_spec {m} (b : Equiv.Perm (Fin m)) (g t : ℕ) (ht : t ≤ m) : dead b g ≤ t ↔
      ∃ a c : Fin m, a.val < g ∧ g ≤ c.val ∧ c.val < t ∧ b a < b c := by
    constructor
    · intro h
      have hm := Finset.min'_mem
        (Insert.insert (m + 2) ((Finset.univ.filter
          (fun j : Fin m => g ≤ j.val ∧ prefixMin b g < (b j).val)).image
            (fun j => j.val + 1))) (Finset.insert_nonempty _ _)
      change dead b g ∈ _ at hm
      rcases Finset.mem_insert.mp hm with hm | hm
      · omega
      · obtain ⟨c, hc, he⟩ := Finset.mem_image.mp hm
        obtain ⟨hgc, hpc⟩ := (Finset.mem_filter.mp hc).2
        obtain ⟨a, ha, hac⟩ := (prefix_min_spec b g c).mp hpc
        exact ⟨a, c, ha, hgc, by omega, hac⟩
    · rintro ⟨a, c, ha, hgc, hct, hac⟩
      have hle : dead b g ≤ c.val + 1 := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgc,
            (prefix_min_spec b g c).mpr ⟨a, ha, hac⟩⟩, rfl⟩))
      omega

lemma before_dead {m} (b : Equiv.Perm (Fin m)) (g : ℕ) (hg : g ≤ m) : g < dead b g := by
  by_contra h
  obtain ⟨a,c,_,h1,h2,_⟩ := (dead_spec b g g hg).mp (by omega)
  omega

lemma empty_guard {m} (b : Equiv.Perm (Fin m)) : m < dead b 0 := by
  by_contra h
  obtain ⟨a,c,ha,_,_,_⟩ := (dead_spec b 0 m le_rfl).mp (by omega)
  omega

lemma dead_step {m} (b : Equiv.Perm (Fin m)) (g : Fin m) : dead b g = g.val+1 ↔
    ∃ a : Fin m, a < g ∧ b a < b g := by
  have := before_dead b g.val (by have := g.isLt; omega)
  rw [show dead b g = g.val+1 ↔ dead b g ≤ g.val+1 by omega,dead_spec _ _ _ g.isLt]
  constructor
  · rintro ⟨a,c,ha,hc1,hc2,hh⟩
    have he : c=g := Fin.ext (by omega)
    exact ⟨a,ha,he ▸ hh⟩
  · rintro ⟨a,ha,hv⟩; exact ⟨a,g,ha,le_rfl,Nat.lt_succ_self _,hv⟩

lemma dead_skew {m} (b : Equiv.Perm (Fin m)) {g h : ℕ} (hh : h ≤ m) :
    h < dead b g ↔ ∀ a c : Fin m, a.val < g → g ≤ c.val → c.val < h → b c < b a := by
  rw [← not_le,dead_spec _ _ _ hh]
  constructor
  · intro H a c ha hc hc' ; by_contra he
    have hne : b a ≠ b c := b.injective.ne (by intro he; subst c; omega)
    exact H ⟨a,c,ha,hc,hc',by omega⟩
  · rintro H ⟨a,c,ha,hc,hc',h⟩; exact (not_lt_of_gt (H a c ha hc hc')) h

def dec {m} (b : Equiv.Perm (Fin m)) (h : ℕ) : Prop := ∀ i j : Fin m, i < j → j.val < h → b j < b i

lemma dec_one {m} (b : Equiv.Perm (Fin m)) : dec b 1 := by intro a c h1 h2; omega

lemma dec_succ {m} (b : Equiv.Perm (Fin m)) (g : Fin m) : dec b (g.val+1) ↔
    dec b g.val ∧ dead b g.val ≠ g.val+1 := by
  change dec b (g.val+1) ↔ dec b g.val ∧ ¬dead b g.val = g.val+1
  rw [dead_step]
  constructor
  · intro H; exact ⟨fun i j hij hj => H i j hij (by omega),fun ⟨a,ha,h⟩ =>
      (not_lt_of_gt (H a g ha (Nat.lt_succ_self _))) h⟩
  · rintro ⟨H,hh⟩ a c ha hc
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hc) with hl|he
    · exact H a c ha hl
    · have q : c=g := Fin.ext he; subst c
      have hne := b.injective.ne (ne_of_lt ha)
      by_contra hp; exact hh ⟨a,ha,by omega⟩

lemma eval_term_mone {m} (b : Equiv.Perm (Fin m)) {l h g : ℕ} (gh : g < h) (hm : h ≤ m) :
    (term b l h g).eval (-1) = if dead b g = g+1 then -(rep b l g).eval (-1) else 0 := by
  classical
  have hd := before_dead b g (by omega)
  have e : min h (dead b g-1) = g ↔ dead b g=g+1 := by omega
  unfold term; dsimp only
  rw [if_congr e rfl rfl]
  by_cases hh : dead b g=g+1 <;> simp [hh] <;> ring

lemma eval_prefix {m} (b : Equiv.Perm (Fin m)) (h : ℕ) (hh : h ≤ m) :
    (rep b 0 h).eval (-1) = 1 + ∑ g ∈ Ioo 0 h,
      if dead b g = g+1 then -(rep b 0 g).eval (-1) else 0 := by
  rw [rep_step, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum]
  exact congrArg (1+·) (Finset.sum_congr rfl (fun g hg => eval_term_mone b (Finset.mem_Ioo.mp hg).2 hh))

lemma eval_dec {m} (b : Equiv.Perm (Fin m)) {h : ℕ} (hpos : 0 < h) (hm : h ≤ m) :
    (rep b 0 h).eval (-1) = if dec b h then 1 else 0 := by
  classical
  induction h with
  | zero => omega
  | succ g ih =>
    by_cases hg : g=0
    · subst g
      rw [eval_prefix b 1 hm,if_pos (dec_one b)]
      rw [show Ioo 0 1 = (∅ : Finset ℕ) by ext x; simp; omega]
      simp
    · have ip := ih (by omega) (by omega)
      have step := eval_prefix b (g+1) hm
      have prev := eval_prefix b g (by omega)
      have cut : Ioo 0 (g+1) = insert g (Ioo 0 g) := by ext x; simp; omega
      rw [cut,Finset.sum_insert (by simp)] at step
      have ed := dec_succ b (⟨g,hm⟩ : Fin m)
      change dec b (g+1) ↔ dec b g ∧ dead b g ≠ g+1 at ed
      rw [ed]
      by_cases hh : dead b g = g+1 <;> by_cases hdec : dec b g <;>
        simp [hh,hdec] at step ip ⊢ <;> linarith


end
end NortonDiagonal

namespace NortonDiagonal
open D5.S1.Words.Patterns.A398542FixedBottom
open Finset
noncomputable section

lemma dead_local {m} (b : Equiv.Perm (Fin m)) {L W : ℕ} (hw : L+W ≤ m)
    (hg : L+W < dead b L) (g t : ℕ) (ht : t ≤ W) (hgt : g ≤ W) :
    dead b (L+g) ≤ L+t ↔ dead (seg b L W hw) g ≤ t := by
  rw [dead_spec _ _ _ (by omega), dead_spec _ _ _ ht]
  constructor
  · rintro ⟨a,c,ha,hgc,hct,hv⟩
    have hla : L ≤ a.val := by
      by_contra he
      have := (dead_skew b hw).1 hg a c (by omega) (by omega) (by omega)
      omega
    let a' : Fin W := ⟨a.val-L,by omega⟩
    let c' : Fin W := ⟨c.val-L,by omega⟩
    refine ⟨a',c',by dsimp [a']; omega,by dsimp [c']; omega,by dsimp [c']; omega,?_⟩
    apply (seg_lt _ _ _ _ _ _).mpr
    have ha' : (⟨L+a'.val,by dsimp [a']; omega⟩ : Fin m) = a := Fin.ext (by dsimp [a']; omega)
    have hc' : (⟨L+c'.val,by dsimp [c']; omega⟩ : Fin m) = c := Fin.ext (by dsimp [c']; omega)
    simpa only [ha',hc'] using hv
  · rintro ⟨a,c,ha,hgc,hct,hv⟩
    exact ⟨_,_,by change L+a.val < _; omega,by change _ ≤ L+c.val; omega,
      by change L+c.val < _; omega,(seg_lt _ _ _ _ _ _).mp hv⟩

lemma cutoff_local {m} (b : Equiv.Perm (Fin m)) {L W : ℕ} (hw : L+W ≤ m)
    (hg : L+W < dead b L) (g h : ℕ) (hh : h ≤ W) (gg : g ≤ W) :
    min (L+h) (dead b (L+g)-1) = L + min h (dead (seg b L W hw) g-1) := by
  have dl := dead_local b hw hg g
  have p := before_dead b (L+g) (by omega)
  have q := before_dead (seg b L W hw) g gg
  by_cases h1 : dead (seg b L W hw) g ≤ h
  · have h2 := (dl h hh gg).2 h1
    have f := dl (dead (seg b L W hw) g) (by omega) gg
    have f' := dl (dead (seg b L W hw) g-1) (by omega) gg
    omega
  · have h2 := dl h hh gg
    omega

lemma rep_local {m} (b : Equiv.Perm (Fin m)) {L W : ℕ} (hw : L+W ≤ m)
    (hg : L+W < dead b L) (i j : ℕ) (hj : j ≤ W) (hij : i ≤ j) :
    rep b (L+i) (L+j) = rep (seg b L W hw) i j := by
  let v := seg b L W hw
  change rep b (L+i) (L+j) = rep v i j
  generalize hi : j-i = w
  induction w using Nat.strong_induction_on generalizing i j with
  | h w ih =>
    rw [rep_step b,rep_step v]
    congr 1
    symm
    apply sum_bij (fun g _ => L+g)
    · intro g gg; have := mem_Ioo.mp gg; exact mem_Ioo.mpr (by omega)
    · intro g _ k _ he; omega
    · intro g gg; have := mem_Ioo.mp gg; exact ⟨g-L,mem_Ioo.mpr (by omega),by omega⟩
    · intro g gg
      obtain ⟨ig,gj⟩ := mem_Ioo.mp gg
      let r := min j (dead v g-1)
      have rg : g ≤ r := by have := before_dead v g (by omega); dsimp [r]; omega
      have rj : r ≤ j := min_le_left _ _
      have ec := cutoff_local b hw hg g j hj (by omega)
      change min (L+j) (dead b (L+g)-1) = L+r at ec
      have e1 := ih (g-i) (by omega) i g (by omega) (by omega) rfl
      have e2 := ih (r-g) (by omega) g r (by omega) (by omega) rfl
      simp only [term,ec,Nat.add_right_inj,e1,e2,r]

lemma local_full {m} (b : Equiv.Perm (Fin m)) {l w : ℕ} (hw : l+w ≤ m)
    (hg : l+w < dead b l) : rep b l (l+w) = rep (seg b l w hw) 0 w := by
  simpa using rep_local b hw hg 0 w le_rfl (Nat.zero_le w)

end
end NortonDiagonal

namespace NortonDiagonal
open Finset Polynomial
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.A398542Polynomial
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section

/-- The second coefficient with a prescribed upper degree, including a zero at width one. -/
def subc (p : Polynomial ℚ) (n : ℕ) : ℚ := (reflect n p).coeff 1

lemma sub_pos (p : Polynomial ℚ) {n : ℕ} (hn : 0 < n) : subc p n = p.coeff (n-1) := by
  simp [subc,revAt_le hn]

lemma sub_mul {p q : Polynomial ℚ} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    subc (p*q) (a+b) = subc p a*q.coeff b+p.coeff a*subc q b := by
  unfold subc
  rw [reflect_mul _ _ hp hq,mul_coeff_one]
  simp only [coeff_reflect,revAt_zero]
  ring

lemma sub_small {p : Polynomial ℚ} {n : ℕ} (h : p.natDegree+1 < n) : subc p n = 0 := by
  rw [sub_pos _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

def degcap (w : ℕ) := 2*w-2

def top {m} (b : Equiv.Perm (Fin m)) (l h : ℕ) : ℚ := (rep b l h).coeff (degcap (h-l))

def second {m} (b : Equiv.Perm (Fin m)) (l h : ℕ) : ℚ := subc (rep b l h) (degcap (h-l))

def lin : Polynomial ℚ := C (1/2 : ℚ) * (X-1)
def quad : Polynomial ℚ := C (1/4 : ℚ) * (X^2-1)

lemma lin_bound : lin.natDegree ≤ 1 := by
  apply le_trans natDegree_mul_le; simp [natDegree_C]; exact (natDegree_sub_le _ _).trans (by simp)
lemma quad_bound : quad.natDegree ≤ 2 := by
  apply le_trans natDegree_mul_le; simp [natDegree_C]; exact (natDegree_sub_le _ _).trans (by simp)
lemma lin_top : lin.coeff 1 = 1/2 := by simp [lin,coeff_sub,coeff_one]
lemma quad_top : quad.coeff 2 = 1/4 := by simp [quad,coeff_sub,coeff_X_pow,coeff_one]
lemma quad_second : subc quad 2 = 0 := by simp [subc,quad,coeff_sub,coeff_X_pow,coeff_one]

lemma curv_product {A B : Polynomial ℚ} {a b : ℕ} (ha : A.natDegree ≤ a) (hb : B.natDegree ≤ b) :
    let J := quad*A*B
    J.natDegree ≤ 2+a+b ∧ J.coeff (2+a+b) = A.coeff a*B.coeff b/4 ∧
    subc J (2+a+b) = (subc A a*B.coeff b + A.coeff a*subc B b)/4 := by
  have h₁ : (quad*A).natDegree ≤ 2+a := natDegree_mul_le.trans (Nat.add_le_add quad_bound ha)
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add h₁ hb),?_,?_⟩
  · rw [coeff_mul_add_eq_of_natDegree_le h₁ hb, coeff_mul_add_eq_of_natDegree_le quad_bound ha,quad_top]
    ring
  · rw [sub_mul h₁ hb,sub_mul quad_bound ha,coeff_mul_add_eq_of_natDegree_le quad_bound ha,
      quad_top,quad_second]; ring

lemma lin_product {A : Polynomial ℚ} {a : ℕ} (ha : A.natDegree ≤ a) :
    (lin*A).natDegree ≤ 1+a ∧ (lin*A).coeff (1+a) = A.coeff a/2 := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add lin_bound ha),?_⟩
  rw [coeff_mul_add_eq_of_natDegree_le lin_bound ha,lin_top]; ring

lemma scalar_parts {m} (b : Equiv.Perm (Fin m)) (hb : ¬Contains pattern132 b)
    {l h g : ℕ} (lg : l < g) (gh : g < h) (hm : h ≤ m) (gd : h < dead b l)
    (dg : g < dead b g) :
    let r := min h (dead b g - 1)
    let N := degcap (h-l)
    (term b l h g).coeff N = (if r=h then top b l g*top b g h/4 else 0) ∧
    subc (term b l h g) N =
      (if r=h then (second b l g*top b g h+top b l g*second b g h)/4
       else if r=g ∧ g+1=h then top b l g/2 else 0) := by
  let r := min h (dead b g-1)
  let a := degcap (g-l)
  let v := degcap (r-g)
  let N := degcap (h-l)
  have ha : (rep b l g).natDegree ≤ a := (rep_proof b hb lg (by omega) (by omega)).1
  have gr : g ≤ r := by dsimp [r]; omega
  have rh : r ≤ h := min_le_left _ _
  change (term b l h g).coeff N = (if r=h then _ else _) ∧ subc (term b l h g) N = (if r=h then _ else _)
  by_cases hr : r=g
  · have hn : r ≠ h := by omega
    have term_eq : term b l h g = lin * rep b l g := by
      unfold term; dsimp only; rw [if_pos hr]; rfl
    rw [term_eq,if_neg hn,if_neg hn]
    obtain ⟨hdeg,hlead⟩ := lin_product ha
    have size : 1+a < N := by dsimp [a,N,degcap]; omega
    rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt size)]
    refine ⟨rfl,?_⟩
    by_cases he : g+1=h
    · rw [if_pos ⟨hr,he⟩,sub_pos _ (by omega)]
      have x : N-1=1+a := by dsimp [N,a,degcap]; omega
      rw [x,hlead]; rfl
    · have sz : 1+a+1 < N := by dsimp [a,N,degcap]; omega
      rw [if_neg (by omega),sub_small (by omega)]
  · have hv : (rep b g r).natDegree ≤ v :=
      (rep_proof b hb (by omega) (by omega) (by have := min_le_right h (dead b g-1); dsimp [r]; omega)).1
    have term_eq : term b l h g = quad * rep b l g * rep b g r := by
      unfold term; dsimp only; rw [if_neg hr]; rfl
    rw [term_eq]
    obtain ⟨hdeg,hlead,hnext⟩ := curv_product ha hv
    by_cases eh : r=h
    · rw [if_pos eh,if_pos eh]
      have size : N=2+a+v := by dsimp [N,a,v,degcap]; omega
      rw [size,hlead,hnext]; simp only [top,second,←eh]; exact ⟨rfl,rfl⟩
    · rw [if_neg eh,if_neg eh,if_neg (by tauto)]
      have size : 2+a+v+1 < N := by dsimp [N,a,v,degcap]; omega
      rw [sub_small (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]; exact ⟨rfl,rfl⟩

end
end NortonDiagonal

namespace NortonDiagonal
open Finset Polynomial
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section
open scoped Classical

def tCat (w : ℕ) : ℚ := (catalan (w-1) : ℚ)/4^(w-1)

lemma tCat_rec {l h : ℕ} (hw : l+1 < h) :
    (∑ g ∈ Ioo l h, tCat (g-l)*tCat (h-g)/4) = tCat (h-l) := by
  let W := h-l-2
  have e : h-l-1 = W+1 := by dsimp [W]; omega
  have hc := congrArg (fun x : ℕ => (x:ℚ)) (catalan_succ W)
  push_cast at hc
  unfold tCat
  rw [e,hc,Finset.sum_div]
  symm
  apply Finset.sum_bij (fun i _ => l+1+i.val)
  · intro i _; have := i.isLt; dsimp [W] at this; exact mem_Ioo.mpr (by omega)
  · intro i _ j _ h; exact Fin.ext (by omega)
  · intro g hg; obtain ⟨hl,hh⟩ := mem_Ioo.mp hg
    exact ⟨⟨g-l-1,by dsimp [W]; omega⟩,Finset.mem_univ _,by dsimp; omega⟩
  · intro i hi; have := i.isLt
    have a : l+1+i.val-l-1=i.val := by omega
    have b : h-(l+1+i.val)-1=W-i.val := by dsimp [W]; omega
    have p : W+1=i.val+(W-i.val)+1 := by omega
    rw [a,b,p,pow_succ,pow_add]; ring

def decreasing {m} (b : Equiv.Perm (Fin m)) (l h : ℕ) :=
  ∀ i j : Fin m, l ≤ i.val → i < j → j.val < h → b j < b i

lemma dsplit {m} (b : Equiv.Perm (Fin m)) {l g h : ℕ} (lg : l < g) (gh : g < h)
    (hm : h ≤ m) (gd : h < dead b l) : decreasing b l h ↔
    h < dead b g ∧ decreasing b l g ∧ decreasing b g h := by
  constructor
  · intro hh
    refine ⟨(dead_skew b hm).2 ?_,fun i j hli hij hj => hh i j hli hij (by omega),
      fun i j hli hij hj => hh i j (by omega) hij hj⟩
    intro i j hi hgj hj
    by_cases il : i.val < l
    · exact (dead_skew b hm).1 gd i j il (by omega) hj
    · exact hh i j (by omega) (by omega) hj
  · rintro ⟨hc,hl,hr⟩ i j hli hij hj
    by_cases jg : j.val < g
    · exact hl i j hli hij jg
    · by_cases ig : i.val < g
      · exact (dead_skew b hm).1 hc i j ig (by omega) hj
      · exact hr i j (by omega) hij hj

lemma top_rec {m} (b : Equiv.Perm (Fin m)) (hb : ¬Contains pattern132 b) {l h : ℕ}
    (hw : l+1 < h) (hm : h ≤ m) (gd : h < dead b l) : top b l h =
    ∑ g ∈ Ioo l h, if h < dead b g then top b l g * top b g h /4 else 0 := by
  unfold top
  rw [rep_step b l h,coeff_add,finsetSum_coeff,coeff_one,if_neg (by dsimp [degcap]; omega),zero_add]
  apply Finset.sum_congr rfl
  intro g hg
  obtain ⟨lg,gh⟩ := mem_Ioo.mp hg
  have p := (scalar_parts b hb lg gh hm gd (before_dead b g (by omega))).1
  have e : min h (dead b g-1) = h ↔ h < dead b g := by omega
  simpa only [e,top] using p

lemma second_rec {m} (b : Equiv.Perm (Fin m)) (hb : ¬Contains pattern132 b) {l h : ℕ}
    (hw : l+1 < h) (hm : h ≤ m) (gd : h < dead b l) : second b l h =
    ∑ g ∈ Ioo l h, if h < dead b g then (second b l g * top b g h + top b l g * second b g h)/4
      else if dead b g = g+1 ∧ g+1=h then top b l g/2 else 0 := by
  change subc (rep b l h) (degcap (h-l)) = _
  have hN : 1 < degcap (h-l) := by dsimp [degcap]; omega
  rw [sub_pos _ (by omega),rep_step b l h,coeff_add,finsetSum_coeff,coeff_one,if_neg (by omega),zero_add]
  apply Finset.sum_congr rfl
  intro g hg
  obtain ⟨lg,gh⟩ := mem_Ioo.mp hg
  have dg := before_dead b g (by omega)
  have p := (scalar_parts b hb lg gh hm gd dg).2
  have e : min h (dead b g-1) = h ↔ h < dead b g := by omega
  have e' : min h (dead b g-1) = g ↔ dead b g=g+1 := by omega
  simpa only [e,e',sub_pos _ (by omega : 0 < degcap (h-l))] using p

lemma one_rep {m} (b : Equiv.Perm (Fin m)) (l : ℕ) : rep b l (l+1) = 1 := by
  rw [rep_step,show Ioo l (l+1) = (∅ : Finset ℕ) by ext x; simp]; simp

lemma actual_top {m} (b : Equiv.Perm (Fin m)) (hb : ¬Contains pattern132 b) {l h : ℕ}
    (lh : l < h) (hm : h ≤ m) (gd : h < dead b l) : top b l h =
    if decreasing b l h then tCat (h-l) else 0 := by
  generalize he : h-l=w
  induction w using Nat.strong_induction_on generalizing l h with
  | h w ih =>
    by_cases eq : h=l+1
    · subst h
      have d : decreasing b l (l+1) := by intro i j hli hij hj; omega
      rw [if_pos d]; have hw : w=1 := by omega
      rw [hw]; simp [top,one_rep,degcap,tCat]
    · have hw : l+1 < h := by omega
      rw [top_rec b hb hw hm gd]
      by_cases hd : decreasing b l h
      · rw [if_pos hd,←he,←tCat_rec hw]
        apply sum_congr rfl; intro g hg
        obtain ⟨lg,gh⟩ := mem_Ioo.mp hg
        obtain ⟨cut,ld,rd⟩ := (dsplit b lg gh hm gd).1 hd
        rw [if_pos cut,ih (g-l) (by omega) lg (by omega) (by omega) rfl,
          ih (h-g) (by omega) gh hm cut rfl,if_pos ld,if_pos rd]
      · rw [if_neg hd]
        apply sum_eq_zero; intro g hg
        obtain ⟨lg,gh⟩ := mem_Ioo.mp hg
        by_cases cut : h < dead b g
        · rw [if_pos cut,ih (g-l) (by omega) lg (by omega) (by omega) rfl,
            ih (h-g) (by omega) gh hm cut rfl]
          by_cases ld : decreasing b l g
          · have rd : ¬decreasing b g h := fun r => hd ((dsplit b lg gh hm gd).2 ⟨cut,ld,r⟩)
            simp [rd]
          · simp [ld]
        · simp [cut]

end
end NortonDiagonal

namespace NortonDiagonal
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.Separable.CutFactorization
noncomputable section
open scoped Classical

abbrev Free (m : ℕ) := {b : Equiv.Perm (Fin m) // prefixOK m b}

lemma perm_of_order {m} (p q : Equiv.Perm (Fin m)) (h : ∀ i j, p i < p j ↔ q i < q j) : p=q := by
  have hs : StrictMono (p.symm.trans q) := by
    intro i j hij; exact (h _ _).1 (by simpa using hij)
  have hid := (Equiv.Perm.monotone_iff (p.symm.trans q)).mp hs.monotone
  apply Equiv.ext; intro i; simpa using (Equiv.congr_fun hid (p i)).symm

lemma seg_free {m} (b : Free m) (l h : ℕ) (hh : l+h ≤ m) : prefixOK h (seg b.val l h hh) := by
  rintro ⟨a,c,z,ha,hc,_,hv,hw⟩
  apply b.property
  exact ⟨_,_,_,by change l+a.val < l+c.val; omega,by change l+c.val < l+z.val; omega,
    by change l+z.val < m; omega,(seg_lt _ _ _ _ _ _).mp hv,(seg_lt _ _ _ _ _ _).mp hw⟩

lemma seg_full {m} (b : Equiv.Perm (Fin m)) : seg b 0 m (by omega) = b := by
  apply perm_of_order; intro i j; simpa using seg_lt b 0 m (by omega) i j

abbrev skew {a c} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin c)) := blockSum true p q
lemma skew_left {a c} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin c)) (i : Fin a) :
    (skew p q (i.castAdd c)).val = c+(p i).val := by simp [blockSum,Equiv.sumCongr,Equiv.sumComm,Nat.add_comm]
lemma skew_right {a c} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin c)) (i : Fin c) :
    (skew p q (i.natAdd a)).val = (q i).val := by simp [blockSum,Equiv.sumCongr,Equiv.sumComm]
lemma skew_guard {a c} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin c)) :
    a+c < dead (skew p q) a := by
  apply (dead_skew _ le_rfl).2; intro i j hi hj _
  let i' : Fin a := ⟨i.val,hi⟩
  let j' : Fin c := ⟨j.val-a,by have := j.isLt; omega⟩
  have hi' : i=i'.castAdd c := Fin.ext rfl
  have hj' : j=j'.natAdd a := Fin.ext (by simp [j']; omega)
  rw [hi',hj',Fin.lt_def,skew_left,skew_right]; have := (q j').isLt; omega

lemma skew_free {a c} (p : Free a) (q : Free c) : prefixOK (a+c) (skew p.val q.val) := by
  rintro ⟨i,j,k,hij,hjk,hk,hik,hkj⟩
  have cross := (dead_skew _ le_rfl).1 (skew_guard p.val q.val)
  by_cases h : k.val < a
  · let i' : Fin a := ⟨i.val,by omega⟩; let j' : Fin a := ⟨j.val,by omega⟩; let k' : Fin a := ⟨k.val,h⟩
    have e (z : Fin a) := skew_left p.val q.val z
    apply p.property
    refine ⟨i',j',k',hij,hjk,h,?_,?_⟩
    · change (skew p.val q.val (i'.castAdd c)).val < (skew p.val q.val (k'.castAdd c)).val at hik
      rw [e,e] at hik; exact Nat.lt_of_add_lt_add_left hik
    · change (skew p.val q.val (k'.castAdd c)).val < (skew p.val q.val (j'.castAdd c)).val at hkj
      rw [e,e] at hkj; exact Nat.lt_of_add_lt_add_left hkj
  · have hii : a ≤ i.val := by by_contra hi; exact (not_lt_of_gt (cross i k (by omega) (by omega) hk)) hik
    let i' : Fin c := ⟨i.val-a,by have := i.isLt; omega⟩
    let j' : Fin c := ⟨j.val-a,by have := j.isLt; omega⟩
    let k' : Fin c := ⟨k.val-a,by omega⟩
    have ei : i=i'.natAdd a := Fin.ext (by simp [i']; omega)
    have ej : j=j'.natAdd a := Fin.ext (by simp [j']; omega)
    have ek : k=k'.natAdd a := Fin.ext (by simp [k']; omega)
    rw [ei,ek,Fin.lt_def,skew_right,skew_right] at hik
    rw [ej,ek,Fin.lt_def,skew_right,skew_right] at hkj
    exact q.property ⟨i',j',k',by change i.val-a < j.val-a; omega,by change j.val-a < k.val-a; omega,k'.isLt,hik,hkj⟩

lemma skew_pieces {a c} (p : Equiv.Perm (Fin a)) (q : Equiv.Perm (Fin c)) :
    seg (skew p q) 0 a (by omega) = p ∧ seg (skew p q) a c le_rfl = q := by
  constructor
  · apply perm_of_order; intro i j; rw [seg_lt]
    have ha (z : Fin a) : (⟨0+z.val,by omega⟩ : Fin (a+c)) = z.castAdd c := Fin.ext (by simp)
    rw [ha,ha,Fin.lt_def,skew_left,skew_left]; omega
  · apply perm_of_order; intro i j; rw [seg_lt]; change
      (skew p q (i.natAdd a)).val < (skew p q (j.natAdd a)).val ↔ _
    rw [skew_right,skew_right]; rfl

lemma skew_reconstruct {a c} (b : Equiv.Perm (Fin (a+c))) (hb : a+c < dead b a) :
    skew (seg b 0 a (by omega)) (seg b a c le_rfl) = b := by
  let p := seg b 0 a (by omega)
  let q := seg b a c le_rfl
  change skew p q = b
  have cross := (dead_skew b le_rfl).1 hb
  have lp (i j : Fin a) : p i < p j ↔ b (i.castAdd c) < b (j.castAdd c) := by
    change seg b 0 a _ i < seg b 0 a _ j ↔ _
    rw [seg_lt]; simp only [Nat.zero_add]; rfl
  have rp (i j : Fin c) : q i < q j ↔ b (i.natAdd a) < b (j.natAdd a) := seg_lt ..
  apply perm_of_order; intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [←lp,Fin.lt_def,skew_left,skew_left]; omega
  · have hc := cross (i.castAdd c) (j.natAdd a) (by simp) (by simp) (j.natAdd a).isLt
    rw [Fin.lt_def,skew_left,skew_right]; have := (q j).isLt; omega
  · have hc := cross (j.castAdd c) (i.natAdd a) (by simp) (by simp) (i.natAdd a).isLt
    rw [Fin.lt_def,skew_left,skew_right]; have := (q i).isLt; omega
  · rw [←rp,Fin.lt_def,skew_right,skew_right]; rfl

def cuts (a c : ℕ) : Free a × Free c ≃ {b : Free (a+c) // a+c < dead b.val a} where
  toFun x := ⟨⟨skew x.1.val x.2.val,skew_free _ _⟩,skew_guard _ _⟩
  invFun y := (⟨seg y.val.val 0 a (by omega),seg_free y.val 0 a (by omega)⟩,
    ⟨seg y.val.val a c le_rfl,seg_free y.val a c le_rfl⟩)
  left_inv := by rintro ⟨p,q⟩; exact Prod.ext (Subtype.ext (skew_pieces p.val q.val).1) (Subtype.ext (skew_pieces p.val q.val).2)
  right_inv := by intro b; exact Subtype.ext (Subtype.ext (skew_reconstruct b.val.val b.property))

end
end NortonDiagonal

namespace NortonDiagonal
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
noncomputable section
open scoped Classical

lemma rev_dec (m : ℕ) : dec (Fin.revPerm : Equiv.Perm (Fin m)) m := by
  intro i j hij _; exact Fin.rev_lt_rev.mpr hij

lemma dec_rev {m} (b : Equiv.Perm (Fin m)) : dec b m ↔ b=Fin.revPerm := by
  constructor
  · intro h; apply perm_of_order; intro i j
    change b i < b j ↔ i.rev < j.rev
    rw [Fin.rev_lt_rev]
    constructor
    · intro hh; by_contra he
      have hij : i ≠ j := fun he => (ne_of_lt hh) (congrArg b he)
      have := h i j (by omega) j.isLt; omega
    · exact fun hh => h j i hh i.isLt
  · rintro rfl; exact rev_dec _

lemma dec_prefix {m h} (b : Equiv.Perm (Fin m)) (H : dec b h) : prefixOK (h+1) b := by
  rintro ⟨a,c,z,hac,hcz,hz,haz,hzc⟩
  have hh := H a c hac (by omega); omega

lemma dec_trunc_iff {m} (b : Equiv.Perm (Fin m)) : dec b (height b) ↔ dec b m := by
  constructor
  · intro hh
    by_cases he : height b=m
    · simpa only [he] using hh
    · have he := (height_spec b).1
      have := ((height_spec b).2.2 _ (by omega : height b+1 ≤ m)).mp (dec_prefix b hh)
      omega
  · intro h i j hij hj; exact h i j hij (by have := (height_spec b).1; omega)

/-- The unique permutation with a decreasing first m entries and specified final rank. -/
def ending {m} (z : Fin (m+1)) : Equiv.Perm (Fin (m+1)) :=
  finSuccEquivLast.trans ((Fin.revPerm : Equiv.Perm (Fin m)).optionCongr.trans (finSuccEquiv' z).symm)

lemma ending_last {m} (z : Fin (m+1)) : ending z (Fin.last m) = z := by simp [ending,finSuccEquivLast_last]
lemma ending_prev {m} (z : Fin (m+1)) (i : Fin m) : ending z i.castSucc = z.succAbove i.rev := by
  simp [ending,finSuccEquivLast_castSucc]

lemma ending_dec {m} (z : Fin (m+1)) : dec (ending z) m := by
  intro i j hij hj
  let j' : Fin m := ⟨j.val,hj⟩; let i' : Fin m := ⟨i.val,by omega⟩
  change ending z j'.castSucc < ending z i'.castSucc
  rw [ending_prev,ending_prev]; exact z.strictMono_succAbove (Fin.rev_lt_rev.mpr hij)

lemma ending_unique {m} (b : Equiv.Perm (Fin (m+1))) (h : dec b m) : ending (b (Fin.last m)) = b := by
  let z := b (Fin.last m)
  let t := finSuccEquivLast.symm.trans (b.trans (finSuccEquiv' z))
  have hn : t none = none := by simp [t,z]
  have ht : t.removeNone.optionCongr = t := by
    rw [map_equiv_removeNone,hn,Equiv.swap_self]; exact one_mul t
  have hv (i : Fin m) : b i.castSucc = z.succAbove (t.removeNone i) := by
    have e := Equiv.congr_fun ht (some i)
    change some (t.removeNone i) = finSuccEquiv' z (b (finSuccEquivLast.symm (some i))) at e
    rw [finSuccEquivLast_symm_some] at e
    exact finSuccEquiv'_eq_some.mp e.symm
  have hd : dec t.removeNone m := by
    intro i j hij _; apply z.strictMono_succAbove.lt_iff_lt.mp
    rw [←hv,←hv]; exact h _ _ hij j.isLt
  have he := (dec_rev _).mp hd
  apply Equiv.ext; intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ending_last z
  · rw [hv,he,ending_prev]; rfl

lemma last_dead_iff {m} (b : Equiv.Perm (Fin (m+1))) : dead b m=m+1 ↔ b (Fin.last m) ≠ 0 := by
  change dead b (Fin.last m).val=(Fin.last m).val+1 ↔ _
  rw [dead_step]
  constructor
  · rintro ⟨a,_,ha⟩ hz; rw [hz] at ha; exact (Fin.not_lt_zero _) ha
  · intro h
    have hneq : b.symm 0 ≠ Fin.last m := by intro he; apply h; rw [←he,b.apply_symm_apply]
    exact ⟨b.symm 0,Fin.lt_last_iff_ne_last.mpr hneq,by rw [b.apply_symm_apply]; exact Fin.pos_iff_ne_zero.mpr h⟩

abbrev Exceptional (m : ℕ) := {b : Free (m+1) // dec b.val m ∧ dead b.val m=m+1}

def lastRank (m : ℕ) : Fin m ≃ Exceptional m where
  toFun i := ⟨⟨ending i.succ,dec_prefix _ (ending_dec _)⟩,ending_dec _,(last_dead_iff _).mpr (by rw [ending_last]; simp)⟩
  invFun b := ((b.val.val (Fin.last m)).pred ((last_dead_iff _).mp b.property.2))
  left_inv := by intro i; apply Fin.ext; simp [ending_last]
  right_inv := by
    intro b; apply Subtype.ext; apply Subtype.ext
    change ending (((b.val.val (Fin.last m)).pred _).succ) = b.val.val
    rw [Fin.succ_pred]; exact ending_unique _ b.property.1

end
end NortonDiagonal

namespace NortonDiagonal
open Finset Polynomial
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.DerangementRatioNonconvergence
noncomputable section
open scoped Classical

lemma sum_guard {A R : Type*} [Fintype A] [AddCommMonoid R] (P : A → Prop) [DecidablePred P]
    (f : A → R) : (∑ x : A, if P x then f x else 0) = ∑ x : {x : A // P x}, f x.val := by
  rw [← Finset.sum_filter]; apply Finset.sum_subtype; simp

lemma dec_zero {m} (b : Equiv.Perm (Fin m)) (h : ℕ) : decreasing b 0 h ↔ dec b h := by
  exact ⟨fun z i j hij hj => z i j (Nat.zero_le _) hij hj,fun z i j _ hij hj => z i j hij hj⟩

lemma ftop {n} (p : Free n) {g : ℕ} (hg : 0 < g) (gg : g ≤ n) : top p.val 0 g =
    if dec p.val g then tCat g else 0 := by
  have h := actual_top p.val ((lit1 _).1 p.property) (l := 0) (h := g) hg gg
    (by have := empty_guard p.val; omega)
  simpa only [dec_zero,Nat.sub_zero] using h

def freeRev (n : ℕ) : Free n := ⟨Fin.revPerm,prefix_down (by omega : n ≤ n+1) (dec_prefix _ (rev_dec n))⟩

lemma top_sum (n : ℕ) (hn : 0 < n) : (∑ b : Free n, top b.val 0 n) = tCat n := by
  rw [Finset.sum_eq_single (freeRev n)]
  · rw [ftop _ hn le_rfl,if_pos (show dec (freeRev n).val n from rev_dec n)]
  · intro b _ hh; rw [ftop _ hn le_rfl,if_neg (fun h => hh (Subtype.ext ((dec_rev _).mp h)))]
  · simp

def E (d : ℕ) : ℚ := ∑ b : Free d, second b.val 0 d

def mixedWeight {m} (b : Equiv.Perm (Fin m)) (g : ℕ) : ℚ :=
  (second b 0 g * top b g m + top b 0 g * second b g m)/4

lemma cut_terms {a c} (p : Free a) (q : Free c) : mixedWeight (skew p.val q.val) a =
    (second p.val 0 a * top q.val 0 c + top p.val 0 a * second q.val 0 c)/4 := by
  let b := skew p.val q.val
  have hh := skew_guard p.val q.val
  have e1 : rep b 0 a = rep p.val 0 a := by
    have he := local_full b (l := 0) (w := a) (by omega) (by have := empty_guard b; omega)
    rw [(skew_pieces p.val q.val).1] at he
    simpa using he
  have e2 : rep b a (a+c) = rep q.val 0 c := by
    have he := local_full b (l := a) (w := c) le_rfl hh
    rw [(skew_pieces p.val q.val).2] at he; exact he
  unfold mixedWeight top second
  change (subc (rep b 0 a) _ * (rep b a (a+c)).coeff _ + (rep b 0 a).coeff _ * subc (rep b a (a+c)) _)/4 = _
  simp only [e1,e2,Nat.sub_zero,Nat.add_sub_cancel_left]

lemma sum_cuts (a c : ℕ) (ha : 0 < a) (hc : 0 < c) :
    (∑ b : Free (a+c), if a+c < dead b.val a then mixedWeight b.val a else 0) =
    (E a*tCat c + tCat a*E c)/4 := by
  rw [sum_guard (fun b : Free (a+c) => a+c < dead b.val a) (fun b => mixedWeight b.val a)]
  have he := (cuts a c).sum_comp (fun b => mixedWeight b.val.val a)
  rw [←he]; change (∑ z : Free a × Free c, mixedWeight (skew z.1.val z.2.val) a) = _
  simp_rw [cut_terms]
  rw [Fintype.sum_prod_type]
  simp only [←Finset.sum_div,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,top_sum _ hc,
    ← Finset.sum_div,← top_sum a ha,E]

lemma last_sum (g : ℕ) (hg : 0 < g) :
    (∑ b : Free (g+1), if dead b.val g=g+1 then top b.val 0 g/2 else 0) =
       (g:ℚ)*tCat g/2 := by
  let P (b : Free (g+1)) := dec b.val g ∧ dead b.val g=g+1
  have hh (b : Free (g+1)) : (if dead b.val g=g+1 then top b.val 0 g/2 else 0) =
      if P b then tCat g/2 else 0 := by
    rw [ftop _ hg (by omega)]; by_cases h : dead b.val g=g+1 <;> by_cases d : dec b.val g <;> simp [P,h,d]
  simp_rw [hh]; rw [sum_guard P (fun _ => tCat g/2)]
  have hcard : Fintype.card {b : Free (g+1) // P b} = g := by
    exact (Fintype.card_congr (lastRank g).symm).trans (Fintype.card_fin _)
  simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul]; ring

lemma second_separated {m} (b : Free m) (hm : 2 ≤ m) : second b.val 0 m =
    (∑ g ∈ Ioo 0 m, if m < dead b.val g then mixedWeight b.val g else 0) +
    (if dead b.val (m-1)=m then top b.val 0 (m-1)/2 else 0) := by
  rw [second_rec b.val ((lit1 _).1 b.property) (by omega) le_rfl (empty_guard _)]
  have p (g : ℕ) (hg : g ∈ Ioo 0 m) :
      (if m < dead b.val g then mixedWeight b.val g else if dead b.val g=g+1 ∧ g+1=m then top b.val 0 g/2 else 0) =
      (if m < dead b.val g then mixedWeight b.val g else 0) +
      (if g=m-1 then (if dead b.val g=m then top b.val 0 g/2 else 0) else 0) := by
    have := mem_Ioo.mp hg
    split_ifs <;> first | exfalso; omega | ring
  change (∑ g ∈ Ioo 0 m, if m < dead b.val g then mixedWeight b.val g else _) = _
  rw [sum_congr rfl p,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (m-1)]
  · simp
  · intro b _ h; simp [h]
  · intro h; exact False.elim (h (mem_Ioo.mpr (by omega)))

lemma e_rec (m : ℕ) (hm : 2 ≤ m) : E m =
    (∑ g ∈ Ioo 0 m, (E g*tCat (m-g) + tCat g*E (m-g))/4) + (m-1:ℕ)*tCat (m-1)/2 := by
  change (∑ b : Free m, second b.val 0 m) = _
  simp_rw [fun b : Free m => second_separated b hm]
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  congr 1
  · apply sum_congr rfl; intro g hg; obtain ⟨_hg,hgm⟩ := mem_Ioo.mp hg
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hgm.le
    subst m
    simpa using sum_cuts g c _hg (by omega)
  · obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simpa using last_sum g (by omega)

end
end NortonDiagonal

namespace NortonDiagonal
open Finset Polynomial
open OMA.S_oeis_a398446
open D5.S1.Words.Patterns.A398542FixedBottom
open D5.S1.Words.Patterns.A398542MinimumRecurrence
open D5.S1.Words.Patterns.A398542Polynomial
noncomputable section
open scoped Classical

abbrev AllB (n : ℕ) := {b : Equiv.Perm (Fin n) // avoids1324 b}

def piece {n} (b : Equiv.Perm (Fin n)) : Polynomial ℚ := rep b 0 (height b)
def whole (n : ℕ) : Polynomial ℚ := ∑ b : AllB n, piece b.val

lemma piece_trunc {n} (b : Equiv.Perm (Fin n)) : piece b = rep (trunc b) 0 (height b) := by
  have h := local_full b (l := 0) (w := height b) (by simpa using (height_spec b).1)
    (by have p := empty_guard b; have q := (height_spec b).1; omega)
  simpa only [piece,trunc,Nat.zero_add] using h

lemma piece_bound {n} (b : Equiv.Perm (Fin n)) (hn : 0 < n) : (piece b).natDegree ≤ degcap (height b) := by
  rw [piece_trunc]; simpa only [Nat.sub_zero,degcap] using
    (rep_proof (trunc b) ((lit1 _).1 (prefix_trunc b _)) (l := 0) (h := height b)
    (height_positive b hn) le_rfl (empty_guard _)).1

lemma whole_bound {n} (hn : 0 < n) : (whole n).natDegree ≤ 2*n-2 := by
  apply natDegree_sum_le_of_forall_le; intro b _
  have := piece_bound b.val hn; have := (height_spec b.val).1; dsimp [degcap] at *; omega

lemma whole_counts {n} (hn : 0 < n) (k : ℕ) : (diagonal k n : ℚ) =
    PowerSeries.coeff k (centralSeries*(whole n).eval₂ PowerSeries.C centralSeries) := by
  rw [diagonal_sum, Nat.cast_sum,whole,eval₂_finsetSum,Finset.mul_sum,map_sum]
  apply sum_congr rfl
  intro b _
  let v := trunc b.val
  have hb := (lit1 v).1 (prefix_trunc b.val _)
  have h := (rep_proof v hb (l := 0) (h := height b.val) (height_positive _ hn) le_rfl (empty_guard _)).2
  rw [piece_trunc,←h]
  have hh := (actual_cardinal_recurrence v hb (Nat.zero_le _) le_rfl).2.2 k
  simp only [intervalSeries,PowerSeries.coeff_mk]; exact_mod_cast hh.symm

lemma whole_plus (n : ℕ) : (whole n).eval 1 = (avoiderCount n:ℚ) := by
  unfold whole; rw [eval_finsetSum]
  have e (b : AllB n) : (piece b.val).eval 1=1 := by
    rw [piece,rep_step,eval_add,eval_one,eval_finsetSum]
    simp only [add_eq_left]; apply sum_eq_zero; intro g _
    unfold term; dsimp only; split <;> simp
  simp [e,avoiderCount,Nat.card_eq_fintype_card]

lemma whole_minus (n : ℕ) (hn : 0 < n) : (whole n).eval (-1) = 1 := by
  let r : AllB n := ⟨Fin.revPerm,avoids_of_prefix _ (freeRev n).property⟩
  have e (b : AllB n) : (piece b.val).eval (-1) = if b=r then 1 else 0 := by
    rw [piece,eval_dec _ (height_positive _ hn) (height_spec _).1,dec_trunc_iff,dec_rev]
    by_cases he : b=r
    · subst b; simp [r]
    · have hv : b.val ≠ Fin.revPerm := fun h => he (Subtype.ext h); simp [he,hv]
  unfold whole; rw [eval_finsetSum]; simp_rw [e]; simp

lemma full_height {n} (b : Equiv.Perm (Fin n)) : prefixOK n b ↔ height b=n := by
  rw [(height_spec b).2.2 n le_rfl]; have := (height_spec b).1; omega

/-- Restrict genuine bottom 1324-avoiders to those also avoiding 132. -/
def fullBottom (n : ℕ) : {b : AllB n // prefixOK n b.val} ≃ Free n where
  toFun b := ⟨b.val.val,b.property⟩
  invFun b := ⟨⟨b.val,avoids_of_prefix _ b.property⟩,b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma whole_top {n} (hn : 0 < n) : (whole n).coeff (2*n-2) = tCat n := by
  unfold whole; rw [finsetSum_coeff]
  have e (b : AllB n) : (piece b.val).coeff (2*n-2) = if prefixOK n b.val then top b.val 0 n else 0 := by
    by_cases hh : prefixOK n b.val
    · rw [if_pos hh,piece,(full_height _).1 hh]; simp [top,degcap]
    · rw [if_neg hh]; apply coeff_eq_zero_of_natDegree_lt
      have ht := piece_bound b.val hn; have he := (full_height b.val).not.mp hh
      have := (height_spec b.val).1; have := height_positive b.val hn; dsimp [degcap] at ht; omega
  simp_rw [e]; rw [sum_guard]
  have h := (fullBottom n).sum_comp (fun b => top b.val 0 n)
  exact h.trans (top_sum n hn)

lemma whole_second {n} (hn : 2 ≤ n) : (whole n).coeff (2*n-3) = E n := by
  unfold whole; rw [finsetSum_coeff]
  have e (b : AllB n) : (piece b.val).coeff (2*n-3) = if prefixOK n b.val then second b.val 0 n else 0 := by
    by_cases hh : prefixOK n b.val
    · rw [if_pos hh,piece,(full_height _).1 hh,second,Nat.sub_zero,sub_pos _ (by dsimp [degcap]; omega)];
      congr 1
    · rw [if_neg hh]; apply coeff_eq_zero_of_natDegree_lt
      have ht := piece_bound b.val (by omega); have he := (full_height b.val).not.mp hh
      have := (height_spec b.val).1; have := height_positive b.val (by omega); dsimp [degcap] at ht; omega
  simp_rw [e]; rw [sum_guard]
  exact (fullBottom n).sum_comp (fun b => second b.val 0 n)

lemma E_one : E 1 = 0 := by
  unfold E; apply sum_eq_zero; intro b _
  unfold second; rw [one_rep b.val 0]
  simp [degcap,subc,coeff_one,revAt]

end
end NortonDiagonal

/-! The power-series coefficient and basis-polynomial lemmas below extract the corresponding
local lemmas of The Omega Institute's A398542Polynomial result, Apache-2.0,
repository revision eeeb577f770162693b1489ba6ece24ba4cf221fc. -/
namespace NortonExtraction
open D5.S1.Words.Patterns.A398542Polynomial
open Finset PowerSeries
noncomputable section

def oddP (r : ℕ) : Polynomial ℚ := ∏ i ∈ Finset.range r,
  Polynomial.C (1 / (2 * (i : ℚ) + 1)) *
    (Polynomial.C 2 * Polynomial.X + Polynomial.C (2 * (i : ℚ) + 1))
def evenP (r : ℕ) : Polynomial ℚ := ∏ i ∈ Finset.range r,
  Polynomial.C (1 / ((i : ℚ) + 1)) * (Polynomial.X + Polynomial.C ((i : ℚ) + 1))
theorem deg_odd (r : ℕ) : (oddP r).natDegree ≤ r := by
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  calc
    _ ≤ ∑ _i ∈ Finset.range r, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      apply le_trans Polynomial.natDegree_mul_le
      simp only [Polynomial.natDegree_C, zero_add]
      apply Polynomial.natDegree_add_le_of_degree_le
      · apply le_trans Polynomial.natDegree_mul_le
        simp
      · rw [Polynomial.natDegree_C]
        omega
    _ = r := by simp
theorem deg_even (r : ℕ) : (evenP r).natDegree ≤ r := by
  apply le_trans (Polynomial.natDegree_prod_le _ _)
  calc
    _ ≤ ∑ _i ∈ Finset.range r, 1 := by
      apply Finset.sum_le_sum
      intro i hi
      apply le_trans Polynomial.natDegree_mul_le
      simp only [Polynomial.natDegree_C, zero_add]
      apply Polynomial.natDegree_add_le_of_degree_le
      · simp only [Polynomial.natDegree_X, le_refl]
      · rw [Polynomial.natDegree_C]
        omega
    _ = r := by simp
theorem odd_eval (r k : ℕ) : (oddP r).eval (k : ℚ) =
    ∏ i ∈ Finset.range r, ((2 * (k : ℚ) + 2 * i + 1) / (2 * i + 1)) := by
  simp only [oddP, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X]
  apply Finset.prod_congr rfl
  intro i hi
  ring
theorem even_eval (r k : ℕ) : (evenP r).eval (k : ℚ) =
    ∏ i ∈ Finset.range r, (((k : ℚ) + i + 1) / (i + 1)) := by
  simp only [evenP, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X]
  apply Finset.prod_congr rfl
  intro i hi
  ring

theorem seriesBasis (r k : ℕ) :
    coeff k (centralSeries ^ (2*r+1)) = (Nat.centralBinom k : ℚ)*(oddP r).eval (k:ℚ) ∧
    coeff k (centralSeries ^ (2*r+2)) = (4:ℚ)^k*(evenP r).eval (k:ℚ) := by
  classical
  let T := centralSeries
  let s : PowerSeries ℚ := 1 - 2 * X * catalanQ
  have ec : catalanQ ^ 2 * X + 1 = catalanQ := by
    simpa [catalanQ] using congrArg (PowerSeries.map (Nat.castRingHom ℚ))
      PowerSeries.catalanSeries_sq_mul_X_add_one
  have ss : s * s = 1 - 4 * X := by
    have h1 : X * catalanQ ^ 2 = catalanQ - 1 := by
      rw [mul_comm]
      exact eq_sub_of_add_eq ec
    have h2 : X ^ 2 * catalanQ ^ 2 = X * catalanQ - X := by
      calc
        X ^ 2 * catalanQ ^ 2 = X * (X * catalanQ ^ 2) := by ring
        _ = X * (catalanQ - 1) := by rw [h1]
        _ = X * catalanQ - X := by ring
    calc
      s * s = 1 - 4 * (X * catalanQ) + 4 * (X ^ 2 * catalanQ ^ 2) := by dsimp [s]; ring
      _ = 1 - 4 * X := by rw [h2]; ring
  have sc : constantCoeff s = 1 := by simp [s]
  have st : s * T = 1 := PowerSeries.mul_invOfUnit _ _ sc
  let B : PowerSeries ℚ := rescale (-4 : ℚ) (binomialSeries ℚ (1 / 2 : ℚ))
  have bc : constantCoeff B = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [B]
  have bs : B * B = 1 - 4 * X := by
    have hadd := PowerSeries.binomialSeries_add (A := ℚ) (1 / 2 : ℚ) (1 / 2 : ℚ)
    have hone := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
    have hbin : PowerSeries.binomialSeries ℚ (1 : ℚ) = 1 + X := by simpa using hone
    have hsum : PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) ^ 2 = 1 + X := by
      rw [show (1 / 2 + 1 / 2 : ℚ) = 1 by norm_num, hbin] at hadd
      exact (pow_two _).trans hadd.symm
    change rescale (-4 : ℚ) _ * rescale (-4 : ℚ) _ = _
    rw [← map_mul, ← pow_two, hsum, map_add, PowerSeries.rescale_X]
    simp only [map_one, map_neg, map_ofNat]
    ring
  have be : B = s := by
    have hu : IsUnit (s + B) := PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [map_add, sc, bc]; norm_num)
    have he : (s + B) * s = (s + B) * B := by
      calc
        (s + B) * s = s * s + B * s := by ring
        _ = B * B + B * s := by rw [ss, bs]
        _ = (s + B) * B := by ring
    exact (hu.mul_left_cancel he).symm
  have te : T = rescale (-4 : ℚ) (binomialSeries ℚ (-(1 / 2 : ℚ))) := by
    have hh : s * rescale (-4 : ℚ) (binomialSeries ℚ (-(1 / 2 : ℚ))) = 1 := by
      rw [← be]
      change rescale (-4 : ℚ) _ * rescale (-4 : ℚ) _ = _
      rw [← map_mul, ← binomialSeries_add, add_neg_cancel, binomialSeries_zero, map_one]
    have hu : IsUnit s := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [sc]; exact isUnit_one)
    exact hu.mul_left_cancel (st.trans hh.symm)
  have tp (j : ℕ) : T ^ j = rescale (-4 : ℚ) (binomialSeries ℚ (-(j : ℚ) / 2)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, ih, te, ← map_mul, ← binomialSeries_add]
      congr 2
      push_cast
      ring
  have choose_neg (a : ℚ) (n : ℕ) : Ring.choose (-a) n =
      ((-1 : ℚ) ^ n) * (ascPochhammer ℚ n).eval a / (n.factorial : ℚ) := by
    rw [Ring.choose_neg']
    have hh := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hh
    have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    rw [← hh]
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
    field_simp
  have tcoeff (j k : ℕ) : coeff k (T ^ j) =
      (4 : ℚ) ^ k * (ascPochhammer ℚ k).eval ((j : ℚ) / 2) / (k.factorial : ℚ) := by
    rw [tp, coeff_rescale, binomialSeries_coeff]
    simp only [smul_eq_mul, mul_one]
    rw [neg_div, choose_neg, mul_div_assoc, ← mul_assoc, ← mul_pow]
    ring
  have half (k : ℕ) : (4 : ℚ) ^ k * (ascPochhammer ℚ k).eval (1 / 2) =
      (Nat.centralBinom k : ℚ) * (k.factorial : ℚ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have hc : ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) =
          2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      calc
        (4 : ℚ) ^ k * 4 * ((ascPochhammer ℚ k).eval (1 / 2) * (1 / 2 + k)) =
            ((4 : ℚ) ^ k * (ascPochhammer ℚ k).eval (1 / 2)) * (2 * (2 * k + 1)) := by ring
        _ = ((Nat.centralBinom k : ℚ) * k.factorial) * (2 * (2 * k + 1)) := by rw [ih]
        _ = ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) * k.factorial := by rw [hc]; ring
        _ = _ := by ring
  have ratio (a : ℚ) (ha : 0 < a) (k r : ℕ) :
      (ascPochhammer ℚ k).eval (a + r) = (ascPochhammer ℚ k).eval a *
        ∏ i ∈ Finset.range r, ((a + k + i) / (a + i)) := by
    have shift (a : ℚ) (k : ℕ) : a * (ascPochhammer ℚ k).eval (a + 1) =
        (ascPochhammer ℚ k).eval a * (a + k) := by
      have h1 := congrArg (Polynomial.eval a) (ascPochhammer_mul ℚ 1 k)
      have h2 := congrArg (Polynomial.eval a) (ascPochhammer_mul ℚ k 1)
      simp only [Polynomial.eval_mul, Polynomial.eval_comp, ascPochhammer_one,
        Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_natCast] at h1 h2
      rw [Nat.add_comm 1 k] at h1
      exact h1.trans h2.symm
    induction r with
    | zero => simp
    | succ r ih =>
      have hn : a + (r : ℚ) ≠ 0 := ne_of_gt (by positivity)
      have hs := shift (a + r) k
      rw [ih] at hs
      rw [Finset.prod_range_succ]
      push_cast
      rw [show a + ((r : ℚ) + 1) = a + r + 1 by ring]
      apply mul_left_cancel₀ hn
      calc
        (a + r) * (ascPochhammer ℚ k).eval (a + r + 1) =
            ((ascPochhammer ℚ k).eval a * ∏ i ∈ Finset.range r, ((a + k + i) / (a + i))) *
              (a + r + k) := hs
        _ = _ := by field_simp; ring
  have oddcoeff (r k : ℕ) : coeff k (T ^ (2 * r + 1)) = (Nat.centralBinom k : ℚ) *
      ∏ i ∈ Finset.range r, ((2 * (k : ℚ) + 2 * i + 1) / (2 * i + 1)) := by
    rw [tcoeff]
    have he : ((2 * r + 1 : ℕ) : ℚ) / 2 = 1 / 2 + r := by push_cast; ring
    rw [he, ratio (1 / 2) (by norm_num), ← mul_assoc, half]
    have hn : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hp : (∏ i ∈ Finset.range r, ((1 / 2 + (k : ℚ) + i) / (1 / 2 + i))) =
        ∏ i ∈ Finset.range r, ((2 * (k : ℚ) + 2 * i + 1) / (2 * i + 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      have h1 : (1 / 2 + (i : ℚ)) ≠ 0 := by positivity
      have h2 : (2 * (i : ℚ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    rw [hp]
    field_simp
  have evencoeff (r k : ℕ) : coeff k (T ^ (2 * r + 2)) = (4 : ℚ) ^ k *
      ∏ i ∈ Finset.range r, (((k : ℚ) + i + 1) / (i + 1)) := by
    rw [tcoeff]
    have he : ((2 * r + 2 : ℕ) : ℚ) / 2 = 1 + r := by push_cast; ring
    rw [he, ratio 1 (by norm_num), ascPochhammer_eval_one]
    have hn : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have hp : (∏ i ∈ Finset.range r, ((1 + (k : ℚ) + i) / (1 + i))) =
        ∏ i ∈ Finset.range r, (((k : ℚ) + i + 1) / (i + 1)) := by
      apply Finset.prod_congr rfl
      intro i hi
      congr 1 <;> ring
    rw [hp]
    field_simp
  exact ⟨(oddcoeff r k).trans (congrArg _ (odd_eval r k).symm),
    (evencoeff r k).trans (congrArg _ (even_eval r k).symm)⟩

end
end NortonExtraction

namespace NortonExtraction
open Finset
open D5.S1.Words.Patterns.A398542Polynomial
open OMA.S_oeis_a398446
noncomputable section

private theorem oddDeg (r : ℕ) : (oddP r).natDegree = r := by
  unfold oddP
  rw [Polynomial.natDegree_prod]
  · have H (i : ℕ) : (1/(2*(i:ℚ)+1)) ≠ 0 := by positivity
    calc
      _ = ∑ _i ∈ range r, 1 := by
        apply sum_congr rfl
        intro i _
        rw [Polynomial.natDegree_C_mul (H i), Polynomial.natDegree_linear (by norm_num : (2:ℚ) ≠ 0)]
      _ = r := by simp
  · intro i _
    apply mul_ne_zero
    · apply Polynomial.C_ne_zero.mpr; positivity
    · intro h
      have z := Polynomial.natDegree_linear (b:=2*(i:ℚ)+1) (by norm_num : (2:ℚ) ≠ 0)
      rw [h] at z; simp at z

private theorem evenDeg (r : ℕ) : (evenP r).natDegree = r := by
  unfold evenP
  rw [Polynomial.natDegree_prod]
  · have H (i : ℕ) : (1/((i:ℚ)+1)) ≠ 0 := by positivity
    calc
      _ = ∑ _i ∈ range r, 1 := by
        apply sum_congr rfl
        intro i _
        rw [Polynomial.natDegree_C_mul (H i), Polynomial.natDegree_X_add_C]
      _ = r := by simp
  · intro i _
    apply mul_ne_zero
    · apply Polynomial.C_ne_zero.mpr; positivity
    · exact Polynomial.X_add_C_ne_zero _

private theorem oddLC (r : ℕ) :
    (oddP r).leadingCoeff * (r.centralBinom:ℚ) * (r.factorial:ℚ) = 4^r := by
  induction r with
  | zero => norm_num [oddP]
  | succ r ih =>
    have hb : ((r:ℚ)+1)*((r+1).centralBinom:ℚ) = 2*(2*(r:ℚ)+1)*(r.centralBinom:ℚ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ r
    have hh : (2*(r:ℚ)+1) ≠ 0 := by positivity
    have recur : (oddP (r+1)).leadingCoeff =
        (oddP r).leadingCoeff*(1/(2*(r:ℚ)+1)*2) := by
      simp only [oddP, prod_range_succ, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_linear (by norm_num : (2:ℚ) ≠ 0)]
    rw [recur, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ, ← ih]
    field_simp
    linear_combination (oddP r).leadingCoeff * 2 * hb

private theorem evenLC (r : ℕ) : (evenP r).leadingCoeff * (r.factorial:ℚ) = 1 := by
  induction r with
  | zero => norm_num [evenP]
  | succ r ih =>
    have hr : (r:ℚ)+1 ≠ 0 := by positivity
    have recur : (evenP (r+1)).leadingCoeff = (evenP r).leadingCoeff/((r:ℚ)+1) := by
      simp only [evenP, prod_range_succ, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_X_add_C]
      ring
    rw [recur, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp
    linear_combination ih

private theorem sumPairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ i ∈ range (2*n), f i =
      (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.mul_succ, sum_range_succ, ih]; ac_rfl

def combine (family : ℕ → Polynomial ℚ) (a : ℕ → ℚ) (n : ℕ) :=
  ∑ i ∈ range n, Polynomial.C (a i) * family i

private theorem boundCombine (family : ℕ → Polynomial ℚ) (a : ℕ → ℚ) (n : ℕ)
    (hb : ∀ i, (family i).natDegree ≤ i) : (combine family a (n+1)).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have := mem_range.mp hi
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((hb i).trans (by omega))

private theorem topCombine (family : ℕ → Polynomial ℚ) (a : ℕ → ℚ) (n : ℕ)
    (hb : ∀ i, (family i).natDegree = i) :
    (combine family a (n+1)).coeff n = a n * (family n).leadingCoeff := by
  unfold combine
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, sum_range_succ]
  have ht : (∑ i ∈ range n, a i * (family i).coeff n) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hb]; exact mem_range.mp hi), mul_zero]
  rw [ht, zero_add, Polynomial.leadingCoeff, hb]

private theorem evalCombine (F : ℕ → Polynomial ℚ) (a : ℕ → ℚ) (s : ℕ) (k : ℚ) :
    (combine F a s).eval k = ∑ i ∈ range s, a i * (F i).eval k := by
  simp [combine, Polynomial.eval_finsetSum]

private theorem extractCount (n : ℕ) (R : Polynomial ℚ) (hd : R.natDegree ≤ 2*n) (k : ℕ) :
    PowerSeries.coeff k (centralSeries*R.eval₂ PowerSeries.C centralSeries) =
      (combine oddP (fun i => R.coeff (2*i)) (n+1)).eval (k:ℚ)*(k.centralBinom:ℚ) +
      (combine evenP (fun i => R.coeff (2*i+1)) n).eval (k:ℚ)*4^k := by
  let T := centralSeries
  have hx (i : ℕ) : PowerSeries.coeff k (T * (PowerSeries.C (R.coeff i) * T^i)) =
      R.coeff i * PowerSeries.coeff k (T^(i+1)) := by
    rw [show T * (PowerSeries.C (R.coeff i)*T^i) = PowerSeries.C (R.coeff i)*T^(i+1)
      by rw [pow_succ]; ring, PowerSeries.coeff_C_mul]
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (show R.natDegree < 2*n+1 by omega)
  change PowerSeries.coeff k (T*R.eval₂ PowerSeries.C T)=_
  rw [Polynomial.eval₂_eq_sum_range' _ (show R.natDegree<2*(n+1) by omega)]
  simp only [Finset.mul_sum, map_sum, hx]
  rw [sumPairs]
  simp only [evalCombine, sum_mul]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [show PowerSeries.coeff k (T^(2*i+1)) = _ from (seriesBasis i k).1]
    ring
  · rw [sum_range_succ, hz, zero_mul, add_zero]
    apply sum_congr rfl
    intro i _
    rw [show PowerSeries.coeff k (T^(2*i+1+1)) = _ from (seriesBasis i k).2]
    ring

private theorem evalConstants (n : ℕ) (R : Polynomial ℚ) (hd : R.natDegree ≤ 2*n) :
    let p := combine oddP (fun i => R.coeff (2*i)) (n+1)
    let q := combine evenP (fun i => R.coeff (2*i+1)) n
    p.eval 0 - q.eval 0 = R.eval (-1) ∧ p.eval 0 + q.eval 0 = R.eval 1 := by
  have zo (i : ℕ) : (oddP i).eval 0 = 1 := by
    have h := odd_eval i 0
    simp only [Nat.cast_zero, mul_zero, zero_add] at h
    rw [h]; apply Finset.prod_eq_one; intro j _; apply div_self; positivity
  have ze (i : ℕ) : (evenP i).eval 0 = 1 := by
    have h := even_eval i 0
    simp only [Nat.cast_zero, zero_add] at h
    rw [h]; apply Finset.prod_eq_one; intro j _; apply div_self; positivity
  have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (show R.natDegree < 2*n+1 by omega)
  have hdeg : R.natDegree < 2*(n+1) := by omega
  dsimp only
  simp only [evalCombine, zo, ze, mul_one]
  constructor
  · rw [Polynomial.eval_eq_sum_range' hdeg, sumPairs]
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, mul_neg, mul_one,
      Finset.sum_neg_distrib, sub_eq_add_neg]
    rw [sum_range_succ (f:=fun i => R.coeff (2*i+1)), hz, add_zero]
  · rw [Polynomial.eval_eq_sum_range' hdeg]
    simp only [one_pow, mul_one]
    rw [sumPairs, sum_range_succ (f:=fun i => R.coeff (2*i+1)), hz, add_zero]

private theorem oddTop (n : ℕ) :
    ((catalan n:ℚ)/4^n)*(oddP n).leadingCoeff = 1/((n+1).factorial:ℚ) := by
  have hc : ((n:ℚ)+1)*(catalan n:ℚ) = (n.centralBinom:ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hn : (n.factorial:ℚ) ≠ 0 := by positivity
  have h1 : (n:ℚ)+1 ≠ 0 := by positivity
  have h4 : (4:ℚ)^n ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  field_simp
  calc
    _ = (oddP n).leadingCoeff * (((n:ℚ)+1)*(catalan n:ℚ)) * (n.factorial:ℚ) := by ring
    _ = 4^n := by rw [hc, oddLC]

private theorem evenTop (n : ℕ) :
    (1/2:ℚ)*(evenP n).leadingCoeff = ((n+2).choose 2:ℚ)/((n+2).factorial:ℚ) := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ n+2 by omega)
  rw [show n+2-2=n by omega] at hc
  have h : ((n+2).choose 2:ℚ)*2*(n.factorial:ℚ) = ((n+2).factorial:ℚ) := by
    exact_mod_cast hc
  have hf : ((n+2).factorial:ℚ) ≠ 0 := by positivity
  field_simp
  rw [← h]
  linear_combination (2*((n+2).choose 2:ℚ)) * evenLC n

open OMA.S_oeis_a398446

theorem diagonal_polynomials {d : ℕ} (hd : 1 ≤ d) (R : Polynomial ℚ)
    (hdeg : R.natDegree ≤ 2*d-2)
    (ht : R.coeff (2*d-2) = (catalan (d-1):ℚ)/4^(d-1))
    (hs : 2 ≤ d → R.coeff (2*d-3) = 1/2)
    (hminus : R.eval (-1) = 1) (hplus : R.eval 1 = (avoiderCount d:ℚ))
    (hc : ∀ k, (diagonal k d:ℚ) =
      PowerSeries.coeff k (centralSeries*R.eval₂ PowerSeries.C centralSeries)) :
    ∃ p q : Polynomial ℚ,
      (∀ k : ℕ, (diagonal k d:ℚ) = p.eval (k:ℚ)*(k.centralBinom:ℚ)+q.eval (k:ℚ)*4^k) ∧
      p.natDegree=d-1 ∧ p.leadingCoeff=1/(d.factorial:ℚ) ∧
      (d=1 → q=0) ∧ (2 ≤ d → q.natDegree=d-2 ∧
        q.leadingCoeff=(d.choose 2:ℚ)/(d.factorial:ℚ) ∧ p.eval 0-q.eval 0=1 ∧
        p.eval 0+q.eval 0=(avoiderCount d:ℚ)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d≠0)
  have hdeg' : R.natDegree ≤ 2*n := by omega
  let p := combine oddP (fun i => R.coeff (2*i)) (n+1)
  let q := combine evenP (fun i => R.coeff (2*i+1)) n
  have pt : p.coeff n = 1/((n+1).factorial:ℚ) := by
    dsimp only [p]
    rw [topCombine _ _ _ oddDeg, ← show 2*(n+1)-2=2*n by omega, ht]
    simpa using oddTop n
  have dp : p.natDegree=n := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (boundCombine _ _ _ deg_odd) (by rw [pt]; positivity)
  refine ⟨p,q,fun k => (hc k).trans (extractCount n R hdeg' k), by simpa using dp, ?_, ?_, ?_⟩
  · simpa only [Polynomial.leadingCoeff, dp] using pt
  · intro h
    obtain rfl : n=0 := by omega
    simp [q, combine]
  · intro hh
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    have qt : q.coeff s = (((s+1)+1).choose 2:ℚ)/(((s+1)+1).factorial:ℚ) := by
      dsimp only [q]
      rw [topCombine _ _ _ evenDeg, ← show 2*(s+1+1)-3=2*s+1 by omega, hs hh]
      exact evenTop s
    have dq : q.natDegree=s := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (boundCombine _ _ _ deg_even) (by
        rw [qt]
        exact div_ne_zero (by exact_mod_cast (Nat.choose_pos hh).ne') (by positivity))
    obtain ⟨cm,cp⟩ := evalConstants _ _ hdeg'
    exact ⟨by simpa using dq, by simpa only [Polynomial.leadingCoeff, dq] using qt,
      cm.trans hminus, cp.trans hplus⟩

end
end NortonExtraction

namespace NortonScalar
open Finset
noncomputable section

def T (w : ℕ) : ℚ := (catalan (w-1):ℚ)/4^(w-1)

private theorem step (j : ℕ) : ((j:ℚ)+2)*T (j+2) =
    ((j:ℚ)+1)*T (j+1) - T (j+1)/2 := by
  have h0 : ((j:ℚ)+1)*(catalan j:ℚ) = (j.centralBinom:ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom j
  have h1 : ((j:ℚ)+2)*(catalan (j+1):ℚ) = ((j+1).centralBinom:ℚ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (j+1)
  have h2 : ((j:ℚ)+1)*((j+1).centralBinom:ℚ) =
       2*(2*(j:ℚ)+1)*(j.centralBinom:ℚ) := by exact_mod_cast Nat.succ_mul_centralBinom_succ j
  rw [← h0, ← h1] at h2
  have hj : (j:ℚ)+1 ≠ 0 := by positivity
  have h : ((j:ℚ)+2)*(catalan (j+1):ℚ) = 2*(2*(j:ℚ)+1)*(catalan j:ℚ) := by
    apply mul_left_cancel₀ hj
    linear_combination h2
  unfold T
  rw [show j+2-1=j+1 by omega, show j+1-1=j by omega, pow_succ]
  field_simp
  linear_combination 2*h

private theorem telescopes (n : ℕ) :
    ∑ i ∈ range n, T (i+1) = 2*(1-((n:ℚ)+1)*T (n+1)) := by
  induction n with
  | zero => simp [T, catalan_zero]
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_add_one]
    linear_combination 2*step n

theorem scalarE {E : ℕ → ℚ} (one : E 1=0)
    (rec : ∀ d : ℕ, 2 ≤ d → E d =
      (∑ g ∈ Ioo 0 d, (E g*T (d-g)+T g*E (d-g))/4) + ((d-1:ℕ):ℚ)*T (d-1)/2) :
    ∀ d : ℕ, 2 ≤ d → E d=1/2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hd
    have er := rec (2+n) (by omega)
    have sw (f : ℕ → ℚ) :
        ∑ i ∈ Ioo 0 (2+n), f i = ∑ i ∈ range (n+1), f (i+1) := by
      rw [show Ioo 0 (2+n) = Ico 1 (2+n) by ext i; simp; omega, sum_Ico_eq_sum_range]
      simp only [show 2+n-1=n+1 by omega, Nat.add_comm 1]
    have reflEq :
        ∑ i ∈ Ioo 0 (2+n), E i*T (2+n-i) =
          ∑ i ∈ Ioo 0 (2+n), T i*E (2+n-i) := by
      let f := fun i => T i*E (2+n-i)
      have eq : (∑ i ∈ Ioo 0 (2+n), E i*T (2+n-i)) =
          ∑ i ∈ Ico 1 (2+n), f (2+n-i) := by
        apply sum_congr (by ext i; simp; omega)
        intro i hi
        have hi' : i ≤ 2+n := (mem_Ioo.mp hi).2.le
        change E i * T (2+n-i) = T (2+n-i)*E (2+n-(2+n-i))
        rw [Nat.sub_sub_self hi', mul_comm]
      rw [eq, sum_Ico_reflect _ _ (by omega)]
      apply sum_congr (by ext i; simp; omega)
      intro _ _; rfl
    have e : (∑ i ∈ Ioo 0 (2+n), T i*E (2+n-i)) =
        (∑ i ∈ range n, T (i+1))/2 := by
      rw [sw, sum_range_succ, show 2+n-(n+1)=1 by omega, one, mul_zero, add_zero, sum_div]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [ih (2+n-(i+1)) (by omega) (by omega)]
      ring
    rw [← sum_div, sum_add_distrib, reflEq, e, telescopes, show 2+n-1=n+1 by omega,
      Nat.cast_add_one] at er
    rw [er]
    ring
end
end NortonScalar

theorem OMA.solution : type_of% @OMA.S_oeis_a398446.main := by
  intro d hd
  exact NortonExtraction.diagonal_polynomials hd (NortonDiagonal.whole d)
    (NortonDiagonal.whole_bound hd) (NortonDiagonal.whole_top hd)
    (fun h => (NortonDiagonal.whole_second h).trans
      (NortonScalar.scalarE NortonDiagonal.E_one NortonDiagonal.e_rec d h))
    (NortonDiagonal.whole_minus d hd) (NortonDiagonal.whole_plus d) (NortonDiagonal.whole_counts hd)
