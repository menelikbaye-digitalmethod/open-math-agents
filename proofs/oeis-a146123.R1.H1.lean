import OMAReductions.R_oeis_a146123_R1
import Mathlib

/-!
Axis-compression proof of OMA.R_oeis_a146123_R1.H1.
Adapts the support-rank gap-embedding framework from A146125/A146126
to the sixteen (n-3) x (n-3) windows of sum four (boundary width 3 on each side),
showing that the count is a polynomial of degree at most four for all n >= 12.
-/

namespace A146123H1

open Finset Polynomial OMA.S_oeis_a146123

private abbrev compressedPoint (n : ℕ) := Fin n × Fin n

private def compressedWindow (n r c : ℕ) : Finset (compressedPoint n) :=
  Finset.univ.filter fun p => r ≤ p.1.val ∧ p.1.val < r + (n - 3) ∧
    c ≤ p.2.val ∧ p.2.val < c + (n - 3)

private def compressedGoodNeighbours {n : ℕ} (s : Finset (compressedPoint n)) : Prop :=
  ∀ p, ∃ q, Adj p q ∧ (q ∈ s ↔ p ∈ s)

private def compressedValidMask {n : ℕ} (s : Finset (compressedPoint n)) : Prop :=
  (∀ r ≤ 3, ∀ c ≤ 3, ((compressedWindow n r c) ∩ s).card = 4) ∧ compressedGoodNeighbours s

private def middle {n : ℕ} (i : Fin n) : Prop := 3 ≤ i.val ∧ i.val < n - 3

private instance {n : ℕ} (i : Fin n) : Decidable (middle i) := by
  unfold middle; infer_instance

private theorem axis_weight {n : ℕ} (hn : 6 ≤ n) {s : Finset (compressedPoint n)}
    (hw : ∀ r ≤ 3, ∀ c ≤ 3, ((compressedWindow n r c) ∩ s).card = 4) :
    (s.filter fun p => middle p.1).card + (s.filter fun p => middle p.2).card ≤ 8 := by
  have w (r : ℕ) (hr : r ≤ 3) : (s.filter fun p => p ∈ compressedWindow n r r).card = 4 := by
    rw [filter_mem_eq_inter, inter_comm]
    exact hw r hr r hr
  have two : (s.filter fun p => p ∈ compressedWindow n 0 0).card +
      (s.filter fun p => p ∈ compressedWindow n 3 3).card = 8 := by
    rw [w _ (by decide), w _ (by decide)]
  rw [← two]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have ar := p.1.isLt
  have ac := p.2.isLt
  by_cases r0 : 3 ≤ p.1.val <;> by_cases r3 : p.1.val < n - 3 <;>
    by_cases c0 : 3 ≤ p.2.val <;> by_cases c3 : p.2.val < n - 3 <;>
    simp [compressedWindow, middle, r0, r3, c0, c3, show 3 + (n - 3) = n by omega] <;> omega

private abbrev Gap (r : ℕ) := Finset (Fin (r + 1))
private abbrev Grid (r c : ℕ) := Finset (Fin r × Fin c)

private def touch {r : ℕ} (g : Gap r) (i j : Fin r) : Prop :=
  (i.val + 1 = j.val ∧ j.castSucc ∉ g) ∨ (j.val + 1 = i.val ∧ i.castSucc ∉ g)

private def rankAdj {r c : ℕ} (R : Gap r) (C : Gap c) (p q : Fin r × Fin c) : Prop :=
  (p.1 = q.1 ∧ touch C p.2 q.2) ∨ (p.2 = q.2 ∧ touch R p.1 q.1)

private def door {r c : ℕ} (R : Gap r) (C : Gap c) (p : Fin r × Fin c) : Prop :=
  p.1.castSucc ∈ R ∨ p.1.succ ∈ R ∨ p.2.castSucc ∈ C ∨ p.2.succ ∈ C

private def Valid {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Prop :=
  ∀ p, (p ∉ S ∧ door R C p) ∨ ∃ q, rankAdj R C p q ∧ (q ∈ S ↔ p ∈ S)

private instance {r c : ℕ} (S : Grid r c) (R : Gap r) (C : Gap c) : Decidable (Valid S R C) := by
  unfold Valid rankAdj touch door
  infer_instance

private def embedWeight (n r b : ℕ) : ℕ :=
  if b = 0 then (if n = r then 1 else 0)
  else if r + b ≤ n then (n - r - 1).choose (b - 1) else 0

private def point {n r : ℕ} (e : Fin r ↪o Fin n) (j : ℕ) : ℕ :=
  if h : j < r then (e ⟨j, h⟩).val else n

private def previous {n r : ℕ} (e : Fin r ↪o Fin n) : ℕ → ℕ
  | 0 => 0
  | j + 1 => point e j + 1

private def gapLength {n r : ℕ} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) : ℕ :=
  point e j - previous e j

private def gapMask {n r : ℕ} (e : Fin r ↪o Fin n) : Gap r :=
  univ.filter (fun j => 0 < gapLength e j)

private theorem mem_gapMask {n r} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) :
    j ∈ gapMask e ↔ previous e j < point e j := by
  simp [gapMask, gapLength]

private theorem point_lt_next {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j < r) :
    point e j < point e (j + 1) := by
  simp only [point, dif_pos h]
  split <;> rename_i hj
  · exact e.strictMono (show (⟨j, h⟩ : Fin r) < ⟨j + 1, hj⟩ by exact Nat.lt_succ_self _)
  · exact (e ⟨j, h⟩).isLt

private def extGap {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) : ℕ :=
  if h : j ≤ r then g ⟨j, by omega⟩ else 0

private def pos {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) : ℕ :=
  j + ∑ i ∈ range (j + 1), extGap g i

private theorem pos_succ {r : ℕ} (g : Fin (r + 1) → ℕ) (j : ℕ) :
    pos g (j + 1) = pos g j + 1 + extGap g (j + 1) := by
  simp only [pos, sum_range_succ _ (j + 1)]; omega

private theorem pos_strict {r : ℕ} (g : Fin (r + 1) → ℕ) : StrictMono (pos g) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [pos_succ]; omega

private theorem pos_last {r : ℕ} (g : Fin (r + 1) → ℕ) : pos g r = r + ∑ i, g i := by
  unfold pos
  rw [← Fin.sum_univ_eq_sum_range (extGap g) (r + 1)]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [extGap, Nat.le_of_lt_succ i.isLt]

private theorem pos_read {n r} (e : Fin r ↪o Fin n) (j : ℕ) (h : j ≤ r) :
    pos (gapLength e) j = point e j := by
  induction j with
  | zero => simp [pos, extGap, gapLength, previous]
  | succ j ih =>
    rw [pos_succ, ih (by omega)]
    have hh := point_lt_next e j (by omega)
    simp only [extGap, dif_pos h, gapLength, previous]
    omega

private def GapVector (n r : ℕ) := {g : Fin (r + 1) → ℕ // r + ∑ i, g i = n}

private def writeGaps {n r} (g : GapVector n r) : Fin r ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun j : Fin r => ⟨pos g.val j, by
    have h := pos_strict g.val j.isLt
    rw [pos_last, g.prop] at h
    exact h⟩) (fun _ _ h => pos_strict g.val h)

private theorem point_write {n r} (g : GapVector n r) (j : ℕ) (h : j ≤ r) :
    point (writeGaps g) j = pos g.val j := by
  by_cases hh : j < r
  · simp [point, hh, writeGaps, OrderEmbedding.ofStrictMono]
  · have hj : j = r := by omega
    subst j
    simp [point, pos_last, g.prop]

private def coordEquiv (n r : ℕ) : (Fin r ↪o Fin n) ≃ GapVector n r where
  toFun e := ⟨gapLength e, by
    have h := pos_read e r le_rfl
    simpa [pos_last, point] using h⟩
  invFun := writeGaps
  left_inv e := by
    ext i
    change pos (gapLength e) i.val = (e i).val
    simpa [point, i.isLt] using pos_read e i.val (Nat.le_of_lt i.isLt)
  right_inv g := by
    apply Subtype.ext
    funext i
    change gapLength (writeGaps g) i = g.val i
    obtain ⟨j, hj⟩ := i
    have hjr := Nat.le_of_lt_succ hj
    unfold gapLength
    change point (writeGaps g) j - previous (writeGaps g) j = _
    rw [point_write g j hjr]
    cases j with
    | zero => simp [pos, previous, extGap]
    | succ k =>
      rw [pos_succ]; simp only [previous, point_write g k (by omega)]
      simp [extGap, hjr]

private def Fixed (n r : ℕ) (s : Gap r) :=
  {g : GapVector n r // ∀ i, i ∈ s ↔ 0 < g.val i}

private def restrictCoord (n r : ℕ) (s : Gap r) :
    {e : Fin r ↪o Fin n // gapMask e = s} ≃ Fixed n r s :=
  (coordEquiv n r).subtypeEquiv <| by
    intro e
    change gapMask e = s ↔ ∀ i, i ∈ s ↔ 0 < gapLength e i
    constructor
    · rintro rfl i; simp [gapMask]
    · intro h; ext i; simpa [gapMask] using (h i).symm

private def expand {r : ℕ} (s : Gap r) (f : s → ℕ) (i : Fin (r + 1)) :=
  if h : i ∈ s then f ⟨i, h⟩ + 1 else 0

private theorem sum_expand {r : ℕ} (s : Gap r) (f : s → ℕ) :
    ∑ i, expand s f i = (∑ i, f i) + s.card := by
  unfold expand
  rw [← sum_attach_eq_sum_dite s (fun i => f i + 1)]
  simp [sum_add_distrib]

private def extra {n r} {s : Gap r} (g : Fixed n r s) (i : s) : ℕ := g.val.val i - 1

private theorem expand_extra {n r} {s : Gap r} (g : Fixed n r s) :
    expand s (extra g) = g.val.val := by
  funext i
  by_cases h : i ∈ s
  · have hp := (g.prop i).mp h
    simp [expand, extra, h]; omega
  · have hp := (g.prop i).not.mp h
    simp [expand, h]; omega

private theorem total_eq {n r} {s : Gap r} (g : Fixed n r s) :
    n = r + (∑ i, extra g i) + s.card := by
  have h := g.val.prop
  rw [← expand_extra g, sum_expand] at h
  omega

private def extraEquiv {n r} (s : Gap r) (hn : r + s.card ≤ n) :
    Fixed n r s ≃ {f : s → ℕ // ∑ i, f i = n - r - s.card} where
  toFun g := ⟨extra g, by have h := total_eq g; omega⟩
  invFun f := ⟨⟨expand s f.val, by rw [sum_expand, f.prop]; omega⟩, by
    intro i; by_cases h : i ∈ s <;> simp [expand, h]⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact expand_extra g
  right_inv f := by
    apply Subtype.ext
    funext i
    simp [extra, expand, i.prop]

private theorem count_gapMask (n r : ℕ) (s : Gap r) :
    Nat.card {e : Fin r ↪o Fin n // gapMask e = s} = embedWeight n r s.card := by
  classical
  rw [Nat.card_congr (restrictCoord n r s)]
  by_cases hn : r + s.card ≤ n
  · let e := (extraEquiv s hn).trans (Sym.equivNatSumOfFintype s (n - r - s.card)).symm
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]
    simp only [Fintype.card_coe]
    unfold embedWeight
    by_cases hb : s.card = 0
    · simp only [hb, zero_add, Nat.sub_zero, ↓reduceIte]
      by_cases he : n = r
      · simp [he]
      · rw [if_neg he, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [if_neg hb, if_pos hn]
      have h := Nat.choose_symm (n := s.card + (n - r - s.card) - 1) (k := n - r - s.card) (by omega)
      rw [← h]; congr 1 <;> omega
  · have : IsEmpty (Fixed n r s) := ⟨fun g => by have h := total_eq g; omega⟩
    simp only [Nat.card_of_isEmpty, embedWeight, if_neg hn]
    split_ifs <;> omega

private theorem point_index {n r} (e : Fin r ↪o Fin n) (i : Fin r) : point e i = (e i).val := by
  simp [point, i.isLt]

private theorem no_point_in_gap {n r} (e : Fin r ↪o Fin n) (j : Fin (r + 1)) (v : Fin n)
    (hlo : previous e j ≤ v.val) (hhi : v.val < point e j) : v ∉ Set.range e := by
  rintro ⟨u, rfl⟩
  by_cases h : j.val ≤ u.val
  · have hj : j.val < r := lt_of_le_of_lt h u.isLt
    have hh := e.monotone (show (⟨j.val, hj⟩ : Fin r) ≤ u from h)
    simp only [point, dif_pos hj] at hhi
    exact (not_lt_of_ge hh) hhi
  · obtain ⟨j, hj⟩ := j
    cases j with
    | zero => simp at h
    | succ j =>
      change ¬ j + 1 ≤ u.val at h
      have hjr : j < r := by omega
      have hh := e.monotone (show u ≤ (⟨j, hjr⟩ : Fin r) from by change u.val ≤ j; omega)
      change point e j + 1 ≤ (e u).val at hlo
      simp only [point, dif_pos hjr] at hlo
      exact (not_lt_of_ge hh) hlo

private theorem left_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.castSucc ∈ gapMask e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ v.val + 1 = (e i).val := by
  rw [mem_gapMask]
  change previous e i.val < point e i.val ↔ _
  rw [point_index]
  constructor
  · intro h
    let v : Fin n := ⟨(e i).val - 1, by have := (e i).isLt; omega⟩
    have hv : v.val + 1 = (e i).val := by dsimp [v]; omega
    refine ⟨v, no_point_in_gap e i.castSucc v ?_ ?_, hv⟩
    · change previous e i.val ≤ v.val; omega
    · change v.val < point e i.val; rw [point_index]; omega
  · rintro ⟨v, hn, hv⟩
    obtain ⟨k, hk⟩ := i
    cases k with
    | zero => change 0 < _; omega
    | succ k =>
      have hkr : k < r := by omega
      let l : Fin r := ⟨k, hkr⟩
      have hlt : (e l).val < (e ⟨k + 1, hk⟩).val := e.strictMono (Nat.lt_succ_self k)
      change point e k + 1 < _
      rw [point, dif_pos hkr]
      by_contra! he
      apply hn
      exact ⟨l, Fin.ext (by change (e l).val + 1 ≥ (e ⟨k + 1, hk⟩).val at he; omega)⟩

private theorem right_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    i.succ ∈ gapMask e ↔ ∃ v : Fin n, v ∉ Set.range e ∧ (e i).val + 1 = v.val := by
  rw [mem_gapMask]
  change point e i.val + 1 < point e (i.val + 1) ↔ _
  rw [point_index]
  constructor
  · intro h
    have hb : point e (i.val + 1) ≤ n := by
      unfold point; split <;> first | exact Nat.le_of_lt (Fin.isLt _) | exact le_rfl
    let v : Fin n := ⟨(e i).val + 1, by omega⟩
    exact ⟨v, no_point_in_gap e i.succ v (by change point e i.val + 1 ≤ _; rw [point_index]) h, rfl⟩
  · rintro ⟨v, hn, hv⟩
    have hh := point_lt_next e i.val i.isLt
    rw [point_index] at hh
    by_contra! he
    have heq : point e (i.val + 1) = v.val := by omega
    by_cases hs : i.val + 1 < r
    · exact hn ⟨⟨i.val + 1, hs⟩, Fin.ext (by simpa [point, hs] using heq)⟩
    · simp [point, hs] at heq; have := v.isLt; omega

private theorem gap_door {n r} (e : Fin r ↪o Fin n) (i : Fin r) :
    (i.castSucc ∈ gapMask e ∨ i.succ ∈ gapMask e) ↔
      ∃ k : Fin n, k ∉ Set.range e ∧ ((e i).val + 1 = k.val ∨ k.val + 1 = (e i).val) := by
  rw [left_door, right_door]; grind

private theorem forward_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    (i.val + 1 = j.val ∧ j.castSucc ∉ gapMask e) ↔ (e i).val + 1 = (e j).val := by
  rw [mem_gapMask]
  change (i.val + 1 = j.val ∧ ¬ previous e j.val < point e j.val) ↔ _
  rw [point_index]
  constructor
  · rintro ⟨h, hg⟩
    rw [← h] at hg
    change ¬ point e i.val + 1 < (e j).val at hg
    rw [point_index] at hg
    have hh : (e i).val < (e j).val :=
      e.strictMono (show i < j from by change i.val < j.val; omega)
    omega
  · intro h
    have hij : i < j :=
      e.lt_iff_lt.mp (show e i < e j by change (e i).val < (e j).val; omega)
    have hval : i.val < j.val := hij
    have hrank : i.val + 1 = j.val := by
      by_contra! hg
      let u : Fin r := ⟨i.val + 1, by have := j.isLt; omega⟩
      have ha : (e i).val < (e u).val := e.strictMono (Nat.lt_succ_self _)
      have hb : (e u).val < (e j).val :=
        e.strictMono (show u < j from by change i.val + 1 < j.val; omega)
      omega
    refine ⟨hrank, ?_⟩
    rw [← hrank]; change ¬ point e i.val + 1 < (e j).val; rw [point_index]; omega

private theorem gap_touch {n r} (e : Fin r ↪o Fin n) (i j : Fin r) :
    touch (gapMask e) i j ↔ (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val := by
  simp only [touch, forward_touch]

private def drawGrid {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : Grid n n :=
  S.image fun p => (er p.1, ec p.2)

private theorem draw_inj {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n) :
    Function.Injective (fun p : Fin r × Fin c => (er p.1, ec p.2)) :=
  fun _ _ h => Prod.ext (er.injective (congrArg Prod.fst h)) (ec.injective (congrArg Prod.snd h))

private theorem draw_card {r c n : ℕ} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) : (drawGrid er ec S).card = S.card :=
  card_image_of_injective _ (draw_inj er ec)

private def SingleEnds {r m} (e : Fin (r + 2) ↪o Fin (m + 2)) : Prop :=
  e 0 = 0 ∧ e (Fin.last (r + 1)) = Fin.last (m + 1)

private def SingleBoundary {r : ℕ} (g : Gap r) : Prop :=
  (0 : Fin (r + 1)) ∉ g ∧ Fin.last r ∉ g

private theorem single_ends_gap {r m} (e : Fin (r + 2) ↪o Fin (m + 2)) :
    SingleBoundary (gapMask e) ↔ SingleEnds e := by
  have hi : 0 < r + 2 := by omega
  have hfirst : point e 0 = (e 0).val := by simp [point, hi]
  have hlast : point e (r + 1) = (e (Fin.last (r + 1))).val := by
    simp only [point, dif_pos (by omega : r + 1 < r + 2)]; rfl
  have hprevious : previous e (r + 2) = (e (Fin.last (r + 1))).val + 1 := by
    simp only [previous, hlast]
  change (¬ (0 : Fin (r + 2 + 1)) ∈ gapMask e) ∧ (¬ Fin.last (r + 2) ∈ gapMask e) ↔ _
  simp only [mem_gapMask, Fin.val_zero, Fin.val_last, hfirst, hprevious]
  have hend : point e (r + 2) = m + 2 := by simp only [point, dif_neg (Nat.lt_irrefl _)]
  rw [hend]
  change (¬ 0 < (e 0).val) ∧ (¬ (e (Fin.last (r + 1))).val + 1 < m + 2) ↔ SingleEnds e
  simp only [SingleEnds, Fin.ext_iff, Fin.val_last, Fin.val_zero]
  omega

private def atRank {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) := (er p.1, ec p.2)

private theorem atRank_mem {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (p : Fin r × Fin c) : atRank er ec p ∈ drawGrid er ec S ↔ p ∈ S := by
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := mem_image.mp h
    have h1 := er.injective (congrArg Prod.fst he)
    have h2 := ec.injective (congrArg Prod.snd he)
    exact (Prod.ext h1 h2 : q = p) ▸ hq
  · exact fun h => mem_image.mpr ⟨_, h, rfl⟩

private theorem atRank_adj {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p q : Fin r × Fin c) :
    Adj (atRank er ec p) (atRank er ec q) ↔ rankAdj (gapMask er) (gapMask ec) p q := by
  simp only [Adj, atRank, rankAdj, gap_touch, er.injective.eq_iff, ec.injective.eq_iff]

private theorem outside_empty {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) (q : Fin n × Fin n)
    (hout : q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) : q ∉ drawGrid er ec S := by
  rintro h
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  exact hout.elim (fun h => h ⟨p.1, rfl⟩) (fun h => h ⟨p.2, rfl⟩)

private theorem door_iff_outside {r c n} (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (p : Fin r × Fin c) :
    door (gapMask er) (gapMask ec) p ↔
      ∃ q : Fin n × Fin n, Adj (atRank er ec p) q ∧
        (q.1 ∉ Set.range er ∨ q.2 ∉ Set.range ec) := by
  have hh : door (gapMask er) (gapMask ec) p ↔
      (p.1.castSucc ∈ gapMask er ∨ p.1.succ ∈ gapMask er) ∨
        (p.2.castSucc ∈ gapMask ec ∨ p.2.succ ∈ gapMask ec) := by
    unfold door
    tauto
  rw [hh, gap_door, gap_door]
  constructor
  · rintro (⟨k, hk, hd⟩ | ⟨k, hk, hd⟩)
    · exact ⟨(k, ec p.2), Or.inr ⟨rfl, hd⟩, Or.inl hk⟩
    · exact ⟨(er p.1, k), Or.inl ⟨rfl, hd⟩, Or.inr hk⟩
  · rintro ⟨⟨u, v⟩, ha, hout⟩
    change ((er p.1 = u ∧ _) ∨ (ec p.2 = v ∧ _)) at ha
    rcases ha with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · exact Or.inr ⟨v, hout.resolve_left (fun h => h ⟨_, rfl⟩), hd⟩
    · exact Or.inl ⟨u, hout.resolve_right (fun h => h ⟨_, rfl⟩), hd⟩

private theorem next_coordinate {n : ℕ} (hn : 2 ≤ n) (x : Fin n) :
    ∃ y : Fin n, x.val + 1 = y.val ∨ y.val + 1 = x.val := by
  by_cases h : x.val + 1 < n
  · exact ⟨⟨_, h⟩, Or.inl rfl⟩
  · exact ⟨⟨x.val - 1, by omega⟩, Or.inr (by simp; omega)⟩

private theorem draw_valid_iff {n r c : ℕ} (hn : 2 ≤ n) (er : Fin r ↪o Fin n) (ec : Fin c ↪o Fin n)
    (S : Grid r c) :
    compressedGoodNeighbours (drawGrid er ec S) ↔ Valid S (gapMask er) (gapMask ec) := by
  constructor
  · intro h p
    obtain ⟨q, had, hm⟩ := h (atRank er ec p)
    by_cases hr : q.1 ∈ Set.range er
    · by_cases hc : q.2 ∈ Set.range ec
      · obtain ⟨i, hi⟩ := hr
        obtain ⟨j, hj⟩ := hc
        have hq : atRank er ec (i, j) = q := Prod.ext hi hj
        rw [← hq] at had hm
        exact Or.inr ⟨(i, j), (atRank_adj er ec _ _).mp had,
          by simpa only [atRank_mem] using hm⟩
      · have hout := Or.inr (a := q.1 ∉ Set.range er) hc
        exact Or.inl ⟨fun hp => outside_empty er ec S q hout
          (hm.mpr ((atRank_mem er ec S p).mpr hp)),
          (door_iff_outside er ec p).mpr ⟨q, had, hout⟩⟩
    · have hout := Or.inl (b := q.2 ∉ Set.range ec) hr
      exact Or.inl ⟨fun hp => outside_empty er ec S q hout
        (hm.mpr ((atRank_mem er ec S p).mpr hp)),
        (door_iff_outside er ec p).mpr ⟨q, had, hout⟩⟩
  · intro hv ⟨x, y⟩
    by_cases hx : x ∈ Set.range er
    · by_cases hy : y ∈ Set.range ec
      · obtain ⟨i, rfl⟩ := hx
        obtain ⟨j, rfl⟩ := hy
        change ∃ q, Adj (atRank er ec (i, j)) q ∧ (_ ↔ atRank er ec (i, j) ∈ _)
        rcases hv (i, j) with ⟨hp, hd⟩ | ⟨q, hq, hm⟩
        · obtain ⟨q, hq, hout⟩ := (door_iff_outside er ec _).mp hd
          exact ⟨q, hq, by simp [outside_empty er ec S q hout, atRank_mem, hp]⟩
        · exact ⟨atRank er ec q, (atRank_adj er ec _ _).mpr hq,
            by simpa only [atRank_mem] using hm⟩
      · obtain ⟨z, hz⟩ := next_coordinate hn x
        exact ⟨(z, y), Or.inr ⟨rfl, hz⟩, by
          simp [outside_empty er ec S (z, y) (Or.inr hy),
            outside_empty er ec S (x, y) (Or.inr hy)]⟩
    · obtain ⟨z, hz⟩ := next_coordinate hn y
      exact ⟨(x, z), Or.inl ⟨rfl, hz⟩, by
        simp [outside_empty er ec S (x, z) (Or.inl hx),
          outside_empty er ec S (x, y) (Or.inl hx)]⟩

private noncomputable instance embFintype (r n : ℕ) : Fintype (Fin r ↪o Fin n) :=
  Fintype.ofInjective (fun e : Fin r ↪o Fin n => (e : Fin r → Fin n)) DFunLike.coe_injective

private theorem gap_sum {n r : ℕ} (f : Gap r → ℕ) :
    (∑ e : Fin r ↪o Fin n, f (gapMask e)) =
      ∑ g : Gap r, embedWeight n r g.card * f g := by
  classical
  let g := @gapMask n r
  calc
    _ = ∑ z : (s : Gap r) × {e : Fin r ↪o Fin n // g e = s}, f (g z.2.val) :=
      ((Equiv.sigmaFiberEquiv g).sum_comp (fun e => f (g e))).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro s _
      have hs (x : {e : Fin r ↪o Fin n // g e = s}) : g x.val = s := x.property
      simp_rw [hs]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card, count_gapMask]
      rfl

private theorem subtype_sum {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℕ) : (∑ x : {x // P x}, f x.val) = ∑ x, if P x then f x else 0 := by
  rw [← sum_subtype (univ.filter P) (by simp) f, sum_filter]

/-! Six boundary positions: three at the front (0, 1, 2) and three at the back (r+3, r+4, r+5). -/

private def b2 (r : ℕ) : Fin (r + 6) := ⟨2, by omega⟩
private def e3 (r : ℕ) : Fin (r + 6) := ⟨r + 3, by omega⟩
private def e4 (r : ℕ) : Fin (r + 6) := ⟨r + 4, by omega⟩
private def e5 (r : ℕ) : Fin (r + 6) := Fin.last (r + 5)

private def compressedMarked {m} (s : Finset (Fin (m + 6))) : Finset (Fin (m + 6)) :=
  insert 0 (insert 1 (insert (b2 m) (insert (e3 m) (insert (e4 m) (insert (e5 m) s)))))

private def Ends {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) : Prop :=
  e 0 = 0 ∧ e 1 = 1 ∧ e (b2 r) = b2 m ∧ e (e3 r) = e3 m ∧ e (e4 r) = e4 m ∧ e (e5 r) = e5 m

private instance {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) : Decidable (Ends e) := by
  unfold Ends; infer_instance

private def BoundaryGap {r : ℕ} (g : Gap (r + 6)) : Prop :=
  SingleBoundary g ∧ (1 : Fin (r + 7)) ∉ g ∧ (b2 r).castSucc ∉ g ∧
    (e4 r).castSucc ∉ g ∧ (e5 r).castSucc ∉ g

private instance {r} (g : Gap (r + 6)) : Decidable (BoundaryGap g) := by
  unfold BoundaryGap SingleBoundary; infer_instance

private theorem ends_gap {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) :
    BoundaryGap (gapMask e) ↔ Ends e := by
  have hc (i j : Fin (r + 6)) (hj : i.val + 1 = j.val) :
      j.castSucc ∉ gapMask e ↔ (e i).val + 1 = (e j).val := by
    have h := gap_touch e i j
    have he : (e i).val < (e j).val :=
      e.strictMono (show i < j from by change i.val < j.val; omega)
    unfold touch at h
    grind
  have l1 := hc 0 1 (by simp)
  have l2 := hc 1 (b2 r) (by simp [b2])
  have h1 := hc (e3 r) (e4 r) (by simp [e3, e4])
  have h2 := hc (e4 r) (e5 r) (by simp [e4, e5])
  have hb := @single_ends_gap (r + 4) (m + 4) e
  change SingleBoundary (gapMask e) ↔ e 0 = 0 ∧ e (e5 r) = e5 m at hb
  change (1 : Fin (r + 7)) ∉ gapMask e ↔ (e 0).val + 1 = (e 1).val at l1
  simp only [BoundaryGap, Ends, hb, l1, l2, h1, h2, Fin.ext_iff]
  simp only [b2, e3, e4, e5, Fin.val_zero, Fin.val_one, Fin.val_last]
  omega

private theorem ends_of_image {r m} (e : Fin (r + 6) ↪o Fin (m + 6))
    (s : Finset (Fin (m + 6))) (hr : univ.image e = compressedMarked s) : Ends e := by
  have ex (i : Fin (m + 6)) (hi : i ∈ compressedMarked s) : ∃ j, e j = i := by
    simpa [← hr] using hi
  obtain ⟨i0, hi0⟩ := ex 0 (by simp [compressedMarked])
  obtain ⟨i1, hi1⟩ := ex 1 (by simp [compressedMarked])
  obtain ⟨i2, hi2⟩ := ex (b2 m) (by simp [compressedMarked])
  obtain ⟨u3, hu3⟩ := ex (e3 m) (by simp [compressedMarked])
  obtain ⟨u4, hu4⟩ := ex (e4 m) (by simp [compressedMarked])
  obtain ⟨u5, hu5⟩ := ex (e5 m) (by simp [compressedMarked])
  have h0 : e 0 = 0 := le_antisymm (hi0 ▸ e.monotone (Fin.zero_le i0)) (Fin.zero_le _)
  have h5 : e (e5 r) = e5 m := le_antisymm (Fin.le_last _) (hu5 ▸ e.monotone (Fin.le_last u5))
  have lt01 : (e 0).val < (e 1).val :=
    e.strictMono (show (0 : Fin (r + 6)) < 1 from by change (0 : Fin (r + 6)).val < (1 : Fin (r + 6)).val; simp)
  have lt12 : (e 1).val < (e (b2 r)).val :=
    e.strictMono (show (1 : Fin (r + 6)) < b2 r from by change (1 : Fin (r + 6)).val < 2; simp)
  have lt34 : (e (e3 r)).val < (e (e4 r)).val :=
    e.strictMono (show e3 r < e4 r from by change r + 3 < r + 4; omega)
  have lt45 : (e (e4 r)).val < (e (e5 r)).val :=
    e.strictMono (show e4 r < e5 r from by change r + 4 < r + 5; omega)
  have hi1_pos : 1 ≤ i1.val := by
    by_contra! H
    have J : i1 = 0 := Fin.ext (by change i1.val = 0; omega)
    rw [J, h0] at hi1
    have := congrArg Fin.val hi1
    simp at this
  have h1_le : (e 1).val ≤ 1 := by
    have h := e.monotone (show (1 : Fin (r + 6)) ≤ i1 from by change 1 ≤ i1.val; omega)
    rw [hi1] at h; exact h
  have h1 : e 1 = 1 := Fin.ext (by simp [h0] at lt01; change (e 1).val = 1; omega)
  have hi2_ge : 2 ≤ i2.val := by
    by_contra! H
    have hle : i2 ≤ 1 := by change i2.val ≤ 1; omega
    have hm := e.monotone hle
    rw [hi2, h1] at hm
    change (b2 m).val ≤ (1 : Fin (m + 6)).val at hm
    simp [b2] at hm
  have h2_le : (e (b2 r)).val ≤ 2 := by
    have h := e.monotone (show b2 r ≤ i2 from by change 2 ≤ i2.val; omega)
    rw [hi2] at h; exact h
  have h2 : e (b2 r) = b2 m := Fin.ext (by
    simp [h1] at lt12; change (e (b2 r)).val = 2; omega)
  have hu4_le : u4 ≤ e4 r := by
    by_contra! H
    have eq : u4 = e5 r := Fin.ext (by
      have := u4.isLt; change r + 4 < u4.val at H; change u4.val = r + 5; omega)
    rw [eq, h5] at hu4
    have := congrArg Fin.val hu4
    change m + 5 = m + 4 at this
    omega
  have h4_ge := e.monotone hu4_le
  rw [hu4] at h4_ge
  have h4 : e (e4 r) = e4 m := Fin.ext (by
    change m + 4 ≤ (e (e4 r)).val at h4_ge
    rw [h5] at lt45
    change (e (e4 r)).val < m + 5 at lt45
    change (e (e4 r)).val = m + 4
    omega)
  have hu3_le : u3 ≤ e3 r := by
    by_contra! H
    have hge : e4 r ≤ u3 := by change r + 4 ≤ u3.val; change r + 3 < u3.val at H; omega
    have hm := e.monotone hge
    rw [h4, hu3] at hm
    change m + 4 ≤ m + 3 at hm
    omega
  have h3_ge := e.monotone hu3_le
  rw [hu3] at h3_ge
  have h3 : e (e3 r) = e3 m := Fin.ext (by
    change m + 3 ≤ (e (e3 r)).val at h3_ge
    rw [h4] at lt34
    change (e (e3 r)).val < m + 4 at lt34
    change (e (e3 r)).val = m + 3
    omega)
  exact ⟨h0, h1, h2, h3, h4, h5⟩

private def keep {n : ℕ} (s : Fin 4) (i : Fin n) : Prop :=
  s.val ≤ i.val ∧ i.val + (3 - s.val) < n

private instance {n} (s : Fin 4) (i : Fin n) : Decidable (keep s i) := by
  unfold keep; infer_instance

private theorem keep_image {r m} (e : Fin (r + 6) ↪o Fin (m + 6)) (he : Ends e)
    (s : Fin 4) (i : Fin (r + 6)) : keep s (e i) ↔ keep s i := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
  have H (t : Fin (r + 6)) : e i = e t ↔ i = t := e.injective.eq_iff
  have h0 := H 0; have h1 := H 1; have h2 := H (b2 r)
  have h3 := H (e3 r); have h4 := H (e4 r); have h5 := H (e5 r)
  rw [a0] at h0; rw [a1] at h1; rw [a2] at h2
  rw [a3] at h3; rw [a4] at h4; rw [a5] at h5
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, b2, e3, e4, e5, Fin.val_last] at h0 h1 h2 h3 h4 h5
  have := (e i).isLt; have := i.isLt
  fin_cases s <;> unfold keep <;> simp <;> omega

private def ir (n : ℕ) (s : Finset (Fin n)) := s.filter (fun i => 3 ≤ i.val ∧ i.val + 3 < n)
private def interiorIndex {r : ℕ} (i : Fin (r + 6)) : Prop := 3 ≤ i.val ∧ i.val + 3 < r + 6

private def FullInterior {r c : ℕ} (S : Grid (r + 6) (c + 6)) : Prop :=
  (∀ i, interiorIndex i → i ∈ S.image Prod.fst) ∧
  (∀ j, interiorIndex j → j ∈ S.image Prod.snd)

private def Blocks {r c : ℕ} (S : Grid r c) : Prop :=
  ∀ u v : Fin 4, (S.filter (fun p => keep u p.1 ∧ keep v p.2)).card = 4

private instance {r c} (S : Grid r c) : Decidable (Blocks S) := by unfold Blocks; infer_instance
private instance {r c} (S : Grid (r + 6) (c + 6)) : Decidable (FullInterior S) := by
  unfold FullInterior interiorIndex; infer_instance

private def Shapes (r c : ℕ) : Finset (Grid (r + 6) (c + 6)) :=
  univ.filter (fun S => FullInterior S ∧ Blocks S)

private def patternCount (n : ℕ) : ℕ :=
  ∑ r : Fin 9, ∑ c : Fin 9, if r.val + c.val ≤ 8 then
    ∑ S ∈ Shapes r c, ∑ R : Gap (r.val + 6), ∑ C : Gap (c.val + 6),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight n (r.val + 6) R.card * embedWeight n (c.val + 6) C.card else 0
    else 0

private theorem full_iff_marked {r} (s : Finset (Fin (r + 6))) :
    (∀ i, interiorIndex i → i ∈ s) ↔ compressedMarked s = univ := by
  rw [eq_univ_iff_forall]
  simp only [compressedMarked, mem_insert, Fin.ext_iff, Fin.val_zero, Fin.val_one, b2,
    e3, e4, e5, Fin.val_last, interiorIndex]
  constructor
  · intro hr i
    have := i.isLt
    by_cases hi : 3 ≤ i.val ∧ i.val + 3 < r + 6
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hr i hi))))))
    · omega
  · intro hr i hi
    specialize hr i
    grind

private theorem marked_size {m} (s : Finset (Fin (m + 6))) :
    (compressedMarked s).card = (ir (m + 6) s).card + 6 := by
  have h : compressedMarked s = compressedMarked (ir (m + 6) s) := by
    ext i
    simp only [compressedMarked, ir, mem_insert, mem_filter, Fin.ext_iff,
      Fin.val_zero, Fin.val_one, b2, e3, e4, e5, Fin.val_last]
    have := i.isLt
    grind
  rw [h]
  simp [compressedMarked, ir, b2, e3, e4, e5, Fin.ext_iff]

private theorem marked_project {r m} (s : Finset (Fin (r + 6)))
    (e : Fin (r + 6) ↪o Fin (m + 6)) (he : Ends e) :
    compressedMarked (s.image e) = (compressedMarked s).image e := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
  simp [compressedMarked, a0, a1, a2, a3, a4, a5]

private theorem block_iff {n : ℕ} (hn : 6 ≤ n) (s : Grid n n) :
    Blocks s ↔ ∀ r ≤ 3, ∀ c ≤ 3, ((compressedWindow n r c) ∩ s).card = 4 := by
  have eq (u v : Fin 4) : s.filter (fun p => keep u p.1 ∧ keep v p.2) =
      compressedWindow n u.val v.val ∩ s := by
    ext p
    simp only [mem_filter, compressedWindow, mem_inter, mem_univ, true_and, keep]
    have := u.isLt; have := v.isLt
    grind
  constructor
  · intro hb r hr c hc
    exact (congrArg card (eq ⟨r, by omega⟩ ⟨c, by omega⟩)).symm.trans (hb _ _)
  · intro hb r c
    rw [eq]
    exact hb _ (by omega) _ (by omega)

private theorem ir_le {n : ℕ} (s : Grid n n) (f : compressedPoint n → Fin n) :
    (ir n (s.image f)).card ≤ (s.filter fun p => middle (f p)).card := by
  have eq : ir n (s.image f) = (s.filter (fun p => middle (f p))).image f := by
    ext i
    simp only [ir, mem_filter, mem_image, middle]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, b, c⟩
      exact ⟨p, mem_filter.mpr ⟨hp, b, by omega⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hp, b, c⟩ := mem_filter.mp hp
      exact ⟨⟨_, hp, rfl⟩, b, by omega⟩
  rw [eq]
  exact card_image_le

private theorem axes_bound {n : ℕ} (T : Grid n n) (hn : 6 ≤ n) (ht : Blocks T) :
    (ir n (T.image Prod.fst)).card + (ir n (T.image Prod.snd)).card ≤ 8 :=
  (Nat.add_le_add (ir_le T Prod.fst) (ir_le T Prod.snd)).trans
    (axis_weight hn ((block_iff hn T).mp ht))

private theorem marked_projects {r c m} (er : Fin (r + 6) ↪o Fin (m + 6))
    (ec : Fin (c + 6) ↪o Fin (m + 6)) (her : Ends er) (hec : Ends ec)
    (S : Grid (r + 6) (c + 6)) (h : FullInterior S) :
    compressedMarked ((drawGrid er ec S).image Prod.fst) = univ.image er ∧
    compressedMarked ((drawGrid er ec S).image Prod.snd) = univ.image ec := by
  have hr := (full_iff_marked _).mp h.1
  have hc := (full_iff_marked _).mp h.2
  constructor
  · rw [← hr, ← marked_project _ _ her]
    simp only [drawGrid, image_image, Function.comp_def]
  · rw [← hc, ← marked_project _ _ hec]
    simp only [drawGrid, image_image, Function.comp_def]

private theorem blocks_draw {r c m} (er : Fin (r + 6) ↪o Fin (m + 6))
    (ec : Fin (c + 6) ↪o Fin (m + 6)) (her : Ends er) (hec : Ends ec)
    (S : Grid (r + 6) (c + 6)) :
    Blocks (drawGrid er ec S) ↔ Blocks S := by
  have h (u v : Fin 4) :
      (drawGrid er ec S).filter (fun p => keep u p.1 ∧ keep v p.2) =
        drawGrid er ec (S.filter (fun p => keep u p.1 ∧ keep v p.2)) := by
    classical
    simp only [drawGrid, filter_image, keep_image er her, keep_image ec hec]
  unfold Blocks
  simp_rw [h, draw_card]

private abbrev EndEmb (r m : ℕ) := {e : Fin (r + 6) ↪o Fin (m + 6) // Ends e}

private abbrev Placement (m : ℕ) := (r : Fin 9) × (c : Fin 9) ×
  (_S : {S : Grid (r.val + 6) (c.val + 6) // S ∈ Shapes r c ∧ r.val + c.val ≤ 8}) ×
  (EndEmb r m × EndEmb c m)

private def placedGrid {m} (x : Placement m) : Grid (m + 6) (m + 6) :=
  drawGrid x.2.2.2.1.val x.2.2.2.2.val x.2.2.1.val

private theorem placed_blocks {m} (u : Placement m) : Blocks (placedGrid u) :=
  (blocks_draw _ _ u.2.2.2.1.property u.2.2.2.2.property _).mpr
    ((mem_filter.mp u.2.2.1.property.1).2.2)

private theorem placed_injective {m} : Function.Injective (@placedGrid m) := by
  rintro ⟨r, c, ⟨S, hS⟩, ⟨er, her⟩, ⟨ec, hec⟩⟩ ⟨r', c', ⟨T, hT⟩, ⟨fr, hfr⟩, ⟨fc, hfc⟩⟩ he
  change drawGrid er ec S = drawGrid fr fc T at he
  obtain ⟨hr, hc⟩ := marked_projects er ec her hec S (mem_filter.mp hS.1).2.1
  obtain ⟨hr', hc'⟩ := marked_projects fr fc hfr hfc T (mem_filter.mp hT.1).2.1
  rw [he, hr'] at hr
  rw [he, hc'] at hc
  have rr : r = r' := by
    apply Fin.ext
    have eq := congrArg card hr
    simp only [card_image_of_injective _ er.injective, card_image_of_injective _ fr.injective,
      card_univ, Fintype.card_fin] at eq
    omega
  have cc : c = c' := by
    apply Fin.ext
    have eq := congrArg card hc
    simp only [card_image_of_injective _ ec.injective, card_image_of_injective _ fc.injective,
      card_univ, Fintype.card_fin] at eq
    omega
  subst r'
  subst c'
  have uniqueMap {k : ℕ} (f g : Fin k ↪o Fin (m + 6))
      (hg : univ.image f = univ.image g) : f = g := by
    have hcard : (univ.image f).card = k := by simp [card_image_of_injective _ f.injective]
    apply (orderEmbOfFin_unique' hcard (f := f) (by simp)).trans
    symm
    apply orderEmbOfFin_unique' hcard
    rw [hg]
    simp
  obtain rfl := uniqueMap fr er hr
  obtain rfl := uniqueMap fc ec hc
  have st : S = T := Finset.image_injective (draw_inj fr fc) he
  subst T
  rfl

private theorem exists_placement {m : ℕ} (T : Grid (m + 6) (m + 6)) (ht : Blocks T) :
    ∃ u : Placement m, placedGrid u = T := by
  let rows := compressedMarked (T.image Prod.fst)
  let cols := compressedMarked (T.image Prod.snd)
  have hsum := axes_bound T (by omega) ht
  let r : Fin 9 := ⟨(ir (m + 6) (T.image Prod.fst)).card, by omega⟩
  let c : Fin 9 := ⟨(ir (m + 6) (T.image Prod.snd)).card, by omega⟩
  have hr : rows.card = r.val + 6 := marked_size _
  have hc : cols.card = c.val + 6 := marked_size _
  let er := rows.orderEmbOfFin hr
  let ec := cols.orderEmbOfFin hc
  have erange : univ.image er = rows := image_orderEmbOfFin_univ ..
  have ecrange : univ.image ec = cols := image_orderEmbOfFin_univ ..
  have her := ends_of_image er _ erange
  have hec := ends_of_image ec _ ecrange
  let S : Grid (r.val + 6) (c.val + 6) := univ.filter fun p => (er p.1, ec p.2) ∈ T
  have rang {a b : Fin (m + 6)} (h : (a, b) ∈ T) :
      (∃ i, er i = a) ∧ (∃ j, ec j = b) := by
    constructor
    · have ha : a ∈ rows := by
        simpa [rows, compressedMarked] using
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.fst h))))))
      simpa [← erange] using ha
    · have hb : b ∈ cols := by
        simpa [cols, compressedMarked] using
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_image_of_mem Prod.snd h))))))
      simpa [← ecrange] using hb
  have same : drawGrid er ec S = T := by
    ext ⟨a, b⟩
    constructor
    · rintro hp
      rcases mem_image.mp hp with ⟨⟨i, j⟩, h, he⟩
      rw [← he]
      exact (mem_filter.mp h).2
    · intro h
      obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := rang h
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have marked_mem {k} {e : Fin (k + 6) ↪o Fin (m + 6)} {Z : Finset (Fin (m + 6))}
      (he : Ends e) (i : Fin (k + 6)) (hi : interiorIndex i) (hs : e i ∈ compressedMarked Z) :
      e i ∈ Z := by
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := he
    rcases mem_insert.mp hs with h | hs
    · have e0 : i = 0 := e.injective (h.trans a0.symm)
      subst i; simp [interiorIndex] at hi
    rcases mem_insert.mp hs with h | hs
    · have e1 : i = 1 := e.injective (h.trans a1.symm)
      subst i; simp [interiorIndex] at hi
    rcases mem_insert.mp hs with h | hs
    · have e2 : i = b2 k := e.injective (h.trans a2.symm)
      subst i; simp [interiorIndex, b2] at hi
    rcases mem_insert.mp hs with h | hs
    · have e3' : i = e3 k := e.injective (h.trans a3.symm)
      subst i; simp [interiorIndex, e3] at hi
    rcases mem_insert.mp hs with h | hs
    · have e4' : i = e4 k := e.injective (h.trans a4.symm)
      subst i; simp [interiorIndex, e4] at hi
    rcases mem_insert.mp hs with h | hs
    · have e5' : i = e5 k := e.injective (h.trans a5.symm)
      subst i; simp [interiorIndex, e5] at hi
    exact hs
  have full : FullInterior S := by
    constructor
    · intro i hi
      have hrm : er i ∈ rows := erange ▸ mem_image_of_mem _ (mem_univ i)
      obtain ⟨⟨a, b⟩, htab, ha⟩ := mem_image.mp (marked_mem her i hi hrm)
      change a = er i at ha
      subst a
      obtain ⟨_, ⟨j, rfl⟩⟩ := rang htab
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, htab⟩, rfl⟩
    · intro j hj
      have hcm : ec j ∈ cols := ecrange ▸ mem_image_of_mem _ (mem_univ j)
      obtain ⟨⟨a, b⟩, htab, hb⟩ := mem_image.mp (marked_mem hec j hj hcm)
      change b = ec j at hb
      subst b
      obtain ⟨⟨i, rfl⟩, _⟩ := rang htab
      exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, htab⟩, rfl⟩
  have hblock := (blocks_draw er ec her hec S).mp (same.symm ▸ ht)
  exact ⟨⟨r, c, ⟨S, by simpa [Shapes, full, hblock] using hsum⟩, ⟨er, her⟩, ⟨ec, hec⟩⟩, same⟩

private noncomputable def placementEquiv {m : ℕ} :
    Placement m ≃ {T : Grid (m + 6) (m + 6) // Blocks T} :=
  Equiv.ofBijective (fun u => ⟨placedGrid u, placed_blocks u⟩)
    ⟨fun _ _ he => placed_injective (congrArg Subtype.val he), fun ⟨T, hT⟩ => by
      obtain ⟨u, hu⟩ := exists_placement T hT
      exact ⟨u, Subtype.ext hu⟩⟩

private theorem end_sum {m r} (f : Gap (r + 6) → ℕ) :
    (∑ e : EndEmb r m, f (gapMask e.val)) =
      ∑ g : Gap (r + 6), embedWeight (m + 6) (r + 6) g.card * (if BoundaryGap g then f g else 0) := by
  classical
  change (∑ e : {e : Fin (r + 6) ↪o Fin (m + 6) // Ends e}, f (gapMask e.val)) = _
  rw [subtype_sum Ends (fun e => f (gapMask e))]
  simpa only [ends_gap] using
    gap_sum (n := m + 6) (r := r + 6) (fun g => if BoundaryGap g then f g else 0)

private theorem end_count {r c m} (S : Grid (r + 6) (c + 6)) :
    (∑ er : EndEmb r m, ∑ ec : EndEmb c m,
      if Valid S (gapMask er.val) (gapMask ec.val) then 1 else 0) =
    ∑ R : Gap (r + 6), ∑ C : Gap (c + 6),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        embedWeight (m + 6) (r + 6) R.card * embedWeight (m + 6) (c + 6) C.card else 0 := by
  classical
  rw [end_sum (m := m) (r := r) (fun R => ∑ ec : EndEmb c m,
      if Valid S R (gapMask ec.val) then 1 else 0)]
  apply sum_congr rfl
  intro R _
  by_cases hr : BoundaryGap R
  · simp only [hr, if_true, true_and]
    rw [end_sum (m := m) (r := c) (fun C => if Valid S R C then 1 else 0), mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases hc : BoundaryGap C <;> by_cases hv : Valid S R C <;> simp [hc, hv]
  · simp [hr]

set_option maxHeartbeats 1500000 in
private theorem a_eq_patternCount (n : ℕ) (hn : 6 ≤ n) : a n = patternCount n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  let ind (T : Grid (m + 6) (m + 6)) : ℕ := if compressedGoodNeighbours T then 1 else 0
  calc
    _ = ∑ T : {T : Grid (m + 6) (m + 6) // Blocks T}, ind T.val := by
      have localCount : a (m + 6) =
          Nat.card {s : Finset (compressedPoint (m + 6)) // compressedValidMask s} :=
        SquareWindows.source_binary_count (by omega)
      rw [localCount, Nat.card_eq_fintype_card,
        Fintype.card_subtype (compressedValidMask (n := m + 6)), subtype_sum, card_filter]
      apply sum_congr rfl
      intro T _
      have bor : compressedValidMask T ↔ Blocks T ∧ compressedGoodNeighbours T :=
        and_congr_left fun _ => (block_iff hn T).symm
      by_cases h : Blocks T <;> by_cases h' : compressedGoodNeighbours T <;> simp [ind, bor, h, h']
    _ = ∑ u : Placement m, ind (placedGrid u) :=
      ((placementEquiv (m := m)).sum_comp (fun T => ind T.val)).symm
    _ = patternCount (m + 6) := by
      unfold patternCount Placement
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro r _
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro c _
      rw [Fintype.sum_sigma]
      let count (S : Grid (r.val + 6) (c.val + 6)) :=
        ∑ R : Gap (r.val + 6), ∑ C : Gap (c.val + 6),
          if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
            embedWeight (m + 6) (r.val + 6) R.card * embedWeight (m + 6) (c.val + 6) C.card else 0
      calc
        _ = ∑ S : {S : Grid (r.val + 6) (c.val + 6) // S ∈ Shapes r c ∧ r.val + c.val ≤ 8},
              count S.val := by
          apply sum_congr rfl
          intro S _
          rw [Fintype.sum_prod_type]
          simpa only [count, ind, placedGrid, draw_valid_iff (show 2 ≤ m + 6 by omega)] using
            end_count (m := m) S.val
        _ = _ := by
          rw [subtype_sum]
          by_cases h : r.val + c.val ≤ 8
          · simp only [h, and_true, if_pos]
            exact Fintype.sum_extend_by_zero (Shapes r c) count
          · simp [h]

private noncomputable def basis (r b : ℕ) : ℚ[X] :=
  if b = 0 then 0 else C ((b - 1).factorial : ℚ)⁻¹ *
    (descPochhammer ℚ (b - 1)).comp (X - C (↑(r + 1) : ℚ))

private theorem basis_eval {n r b : ℕ} (hn : r < n) :
    (basis r b).eval (n : ℚ) = embedWeight n r b := by
  by_cases hb : b = 0
  · simp [basis, embedWeight, hb, hn.ne']
  have e : (n : ℚ) - (r + 1 : ℕ) = (↑(n - r - 1) : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - r), Nat.cast_sub hn.le]; push_cast; ring
  have fac : ((b - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [basis, hb, if_false, eval_mul, eval_C, eval_comp, eval_sub, eval_X, e,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, inv_mul_cancel_left₀ fac]
  unfold embedWeight
  rw [if_neg hb]
  by_cases h : r + b ≤ n
  · rw [if_pos h]
  · rw [if_neg h, Nat.choose_eq_zero_of_lt (by omega : n - r - 1 < b - 1)]

private theorem basis_deg (r b : ℕ) : (basis r b).natDegree ≤ b - 1 := by
  by_cases hb : b = 0
  · simp [basis, hb]
  rw [basis, if_neg hb]
  apply natDegree_mul_le.trans
  simp only [natDegree_C, zero_add]
  apply natDegree_comp_le.trans
  rw [descPochhammer_natDegree, natDegree_X_sub_C, mul_one]

private noncomputable def rankPolynomial : ℚ[X] :=
  ∑ r : Fin 9, ∑ c : Fin 9, if r.val + c.val ≤ 8 then
    ∑ S ∈ Shapes r c, ∑ R : Gap (r.val + 6), ∑ C : Gap (c.val + 6),
      if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then
        basis (r.val + 6) R.card * basis (c.val + 6) C.card else 0
    else 0

private theorem cut_pos {r} {G : Gap (r + 6)} (hg : BoundaryGap G) (j : Fin (r + 7))
    (hj : j ∈ G) : 3 ≤ j.val ∧ j.val ≤ r + 3 := by
  obtain ⟨⟨hz, hl⟩, h1, h2, h4, h5⟩ := hg
  have a0 : j.val ≠ 0 := fun h => hz ((show j = 0 from Fin.ext h) ▸ hj)
  have a1 : j.val ≠ 1 := fun h => h1 ((show j = 1 from Fin.ext h) ▸ hj)
  have a2 : j.val ≠ 2 := fun h => h2 ((show j = (b2 r).castSucc from Fin.ext h) ▸ hj)
  have a4 : j.val ≠ r + 4 := fun h => h4 ((show j = (e4 r).castSucc from Fin.ext h) ▸ hj)
  have a5 : j.val ≠ r + 5 := fun h => h5 ((show j = (e5 r).castSucc from Fin.ext h) ▸ hj)
  have a6 : j.val ≠ r + 6 := fun h => hl ((show j = Fin.last (r + 6) from Fin.ext h) ▸ hj)
  have := j.isLt
  omega

private theorem touch_side {m} {G : Gap m} {i j : Fin m} (ht : touch G i j)
    (k : Fin (m + 1)) (hk : k ∈ G) : (k.val ≤ i.val ↔ k.val ≤ j.val) := by
  rcases ht with ⟨he, ha⟩ | ⟨he, ha⟩
  · have hn : k.val ≠ j.val := fun h => ha ((show k = j.castSucc from Fin.ext h) ▸ hk)
    omega
  · have hn : k.val ≠ i.val := fun h => ha ((show k = i.castSucc from Fin.ext h) ▸ hk)
    omega

private theorem gap_charge {α : Type*} [DecidableEq α] {r} (S : Finset α) (f : α → Fin (r + 6))
    (G : Gap (r + 6)) (hg : BoundaryGap G) (hs : ∀ i, interiorIndex i → i ∈ S.image f)
    (neighbor : ∀ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ∀ k ∈ G, (k.val ≤ (f p).val ↔ k.val ≤ (f q).val)) :
    2 * (G.card - 1) ≤ (S.filter (fun p => 3 ≤ (f p).val ∧ (f p).val + 3 < r + 6)).card := by
  classical
  by_cases h0 : G.card = 0
  · simp [h0]
  have hh : G.card = (G.card - 1) + 1 := by omega
  let e := G.orderEmbOfFin hh
  have mem (i) : e i ∈ G := orderEmbOfFin_mem ..
  let band (i : Fin (G.card - 1)) := S.filter fun p =>
    (e i.castSucc).val ≤ (f p).val ∧ (f p).val < (e i.succ).val
  have valid (i : Fin (G.card - 1)) : 2 ≤ (band i).card := by
    have lt : (e i.castSucc).val < (e i.succ).val := e.strictMono Fin.castSucc_lt_succ
    have hl := cut_pos hg _ (mem i.castSucc)
    have hr := cut_pos hg _ (mem i.succ)
    let j : Fin (r + 6) := ⟨(e i.castSucc).val, by omega⟩
    have hi : interiorIndex j := by
      change 3 ≤ (e i.castSucc).val ∧ (e i.castSucc).val + 3 < r + 6; omega
    obtain ⟨p, hp, hf⟩ := mem_image.mp (hs j hi)
    have hpv : (f p).val = (e i.castSucc).val := congrArg Fin.val hf
    obtain ⟨q, hq, hn, hside⟩ := neighbor p hp
    have x := hside _ (mem i.castSucc)
    have y := hside _ (mem i.succ)
    have b1 : p ∈ band i := mem_filter.mpr ⟨hp, by omega⟩
    have b2 : q ∈ band i := mem_filter.mpr ⟨hq, by omega⟩
    have sub : {p, q} ⊆ band i := by simpa [insert_subset_iff] using And.intro b1 b2
    simpa [hn] using card_le_card sub
  have dis : (↑(univ : Finset (Fin (G.card - 1))) : Set (Fin (G.card - 1))).PairwiseDisjoint band := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    have x := (mem_filter.mp hp).2
    have y := (mem_filter.mp hq).2
    rcases lt_or_gt_of_ne hij with h | h
    · have : (e i.succ).val ≤ (e j.castSucc).val :=
        e.monotone (by simpa using h : i.succ ≤ j.castSucc)
      omega
    · have : (e j.succ).val ≤ (e i.castSucc).val :=
        e.monotone (by simpa using h : j.succ ≤ i.castSucc)
      omega
  have sub : univ.biUnion band ⊆ S.filter (fun p => 3 ≤ (f p).val ∧ (f p).val + 3 < r + 6) := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    obtain ⟨hm, x⟩ := mem_filter.mp hi
    have hl := cut_pos hg _ (mem i.castSucc)
    have hr := cut_pos hg _ (mem i.succ)
    exact mem_filter.mpr ⟨hm, by omega⟩
  calc
    2 * (G.card - 1) = ∑ _i : Fin (G.card - 1), 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin (G.card - 1), (band i).card := sum_le_sum fun i _ => valid i
    _ = (univ.biUnion band).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_card sub

private theorem rect_charge {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) :
    (S.filter (fun p => 3 ≤ p.1.val ∧ p.1.val + 3 < r + 6)).card +
    (S.filter (fun p => 3 ≤ p.2.val ∧ p.2.val + 3 < c + 6)).card ≤ 8 := by
  have a := hs 0 0
  have b := hs 3 3
  rw [← (show _ + _ = 8 from (congrArg₂ Nat.add a b))]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  simp only [keep, Fin.isValue, Fin.val_zero, zero_le, true_and,
    Nat.sub_zero, show ((3 : Fin 4) : ℕ) = 3 by decide, Nat.sub_self, Nat.add_zero]
  have hr := p.1.isLt
  have hc := p.2.isLt
  split_ifs <;> omega

private theorem interior_gap_dimension {r c} (S : Grid (r + 6) (c + 6))
    (R : Gap (r + 6)) (C : Gap (c + 6))
    (hs : S ∈ Shapes r c) (hg : BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C) :
    (R.card - 1) + (C.card - 1) ≤ 4 := by
  obtain ⟨hfill, hblocks⟩ := (mem_filter.mp hs).2
  have hn (p) (hp : p ∈ S) : ∃ q ∈ S, q ≠ p ∧ rankAdj R C p q := by
    rcases hg.2.2 p with h | ⟨q, ha, hq⟩
    · exact False.elim (h.1 hp)
    · refine ⟨q, hq.mpr hp, ?_, ha⟩
      rintro rfl
      rcases ha with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> omega
  have a := gap_charge S Prod.fst R hg.1 hfill.1 (by
    intro p hp
    obtain ⟨q, hq, hn, h⟩ := hn p hp
    refine ⟨q, hq, hn.symm, ?_⟩
    intro k hk
    rcases h with ⟨h, _⟩ | ⟨_, h⟩
    · simp [h]
    · exact touch_side h k hk)
  have b := gap_charge S Prod.snd C hg.2.1 hfill.2 (by
    intro p hp
    obtain ⟨q, hq, hn, h⟩ := hn p hp
    refine ⟨q, hq, hn.symm, ?_⟩
    intro k hk
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · exact touch_side h k hk
    · simp [h])
  have z := rect_charge S hblocks
  omega

private theorem poly_quartic : rankPolynomial.natDegree ≤ 4 := by
  unfold rankPolynomial
  apply natDegree_sum_le_of_forall_le; intro r _
  apply natDegree_sum_le_of_forall_le; intro c _
  split <;> rename_i h
  · apply natDegree_sum_le_of_forall_le; intro S hS
    apply natDegree_sum_le_of_forall_le; intro R _
    apply natDegree_sum_le_of_forall_le; intro C _
    split <;> rename_i hrc
    · exact natDegree_mul_le.trans ((Nat.add_le_add (basis_deg _ _) (basis_deg _ _)).trans
        (interior_gap_dimension S R C hS hrc))
    · simp
  · simp

/-! Row-charge bounds, boundary row pairing, and optional cuts for r in {6, 7, 8}. -/

private theorem row_cell_bound {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 4) :
    (S.filter (fun p => keep u p.1)).card ≤ 8 := by
  have e := congrArg₂ (fun x y : ℕ => x + y) (hs u 0) (hs u 3)
  rw [← (show _ = 8 from e)]
  simp only [card_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have hv := p.2.isLt
  by_cases x : keep u p.1 <;> by_cases y : keep 0 p.2 <;> by_cases z : keep 3 p.2 <;>
    simp [x, y, z]
  simp only [keep, Fin.val_zero, show ((3 : Fin 4) : ℕ) = 3 by decide,
    zero_le, true_and, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at *
  omega

private theorem row_sum_le {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 4)
    (A : Finset (Fin (r + 6))) (hA : ∀ i ∈ A, keep u i) :
    ∑ i ∈ A, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
  have dis : (↑A : Set (Fin (r + 6))).PairwiseDisjoint (fun i => S.filter (fun p => p.1 = i)) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro p hp hq
    exact hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hq).2)
  have sub : A.biUnion (fun i => S.filter (fun p => p.1 = i)) ⊆ S.filter (fun p => keep u p.1) := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hp
    obtain ⟨hpS, rfl⟩ := mem_filter.mp hpi
    exact mem_filter.mpr ⟨hpS, hA _ hi⟩
  calc
    ∑ i ∈ A, (S.filter (fun p => p.1 = i)).card
      = (A.biUnion (fun i => S.filter (fun p => p.1 = i))).card := (card_biUnion dis).symm
    _ ≤ (S.filter (fun p => keep u p.1)).card := card_le_card sub
    _ ≤ 8 := row_cell_bound S hs u

private theorem paired_rows {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 3)
    (v : Fin 4) : (S.filter (fun p => p.1.val = u.val ∧ keep v p.2)).card =
    (S.filter (fun p => p.1.val = r + 3 + u.val ∧ keep v p.2)).card := by
  have eq : (S.filter (fun p => p.1.val = u.val ∧ keep v p.2)).card +
      (S.filter (fun p => keep u.succ p.1 ∧ keep v p.2)).card =
    (S.filter (fun p => p.1.val = r + 3 + u.val ∧ keep v p.2)).card +
      (S.filter (fun p => keep u.castSucc p.1 ∧ keep v p.2)).card := by
    simp only [card_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    have hu := u.isLt
    by_cases xy : keep v p.2 <;> by_cases a : p.1.val = u.val <;>
      by_cases b : p.1.val = r + 3 + u.val <;> by_cases x : keep u.succ p.1 <;>
      by_cases y : keep u.castSucc p.1 <;> simp [xy, a, b, x, y] <;>
      simp only [keep, Fin.val_succ, Fin.val_castSucc] at x y <;> omega
  rw [hs, hs] at eq
  omega

private theorem paired_support {r c} (S : Grid (r + 6) (c + 6)) (hs : Blocks S) (u : Fin 3)
    (i j : Fin (r + 6)) (hi : i.val = u.val) (hj : j.val = r + 3 + u.val) :
    i ∈ S.image Prod.fst ↔ j ∈ S.image Prod.fst := by
  have support (k : Fin (r + 6)) : k ∈ S.image Prod.fst ↔
      ∃ v : Fin 4, 0 < (S.filter (fun p => p.1.val = k.val ∧ keep v p.2)).card := by
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨v, hv⟩ : ∃ v : Fin 4, keep v p.2 := by
        by_cases h : p.2.val + 3 < c + 6
        · exact ⟨0, by simpa [keep] using h⟩
        · refine ⟨3, ?_⟩
          have := p.2.isLt
          change 3 ≤ p.2.val ∧ p.2.val + (3 - 3) < c + 6
          omega
      exact ⟨v, card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, rfl, hv⟩⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨p, hp⟩ := card_pos.mp hv
      obtain ⟨h, he, _⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨p, h, Fin.ext he⟩
  rw [support, support]
  simp only [hi, hj, paired_rows S hs u]

private def allowed {m c} (S : Grid m c) (G : Gap m) (C : Gap c) (p : Fin m × Fin c) : Prop :=
  (p ∉ S ∧ door G C p) ∨ ∃ q, rankAdj G C p q ∧ (q ∈ S ↔ p ∈ S)

private theorem empty_allowed {m c} (S : Grid m (c + 6)) (G : Gap m) (C : Gap (c + 6))
    {p : Fin m × Fin (c + 6)} (hm : p.1 ∉ S.image Prod.fst) : allowed S G C p := by
  have hem (j : Fin (c + 6)) : (p.1, j) ∉ S := fun h => hm (mem_image.mpr ⟨_, h, rfl⟩)
  have hp : p ∉ S := hem _
  obtain ⟨j, hj⟩ : ∃ j : Fin (c + 6), p.2.val + 1 = j.val ∨ j.val + 1 = p.2.val := by
    by_cases h : p.2.val + 1 < c + 6
    · exact ⟨⟨_, h⟩, Or.inl rfl⟩
    · have := p.2.isLt; exact ⟨⟨p.2.val - 1, by omega⟩, Or.inr (by simp; omega)⟩
  rcases hj with hj | hj
  · by_cases cut : j.castSucc ∈ C
    · have h : j.castSucc = p.2.succ := Fin.ext (by simpa using hj.symm)
      exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr (h ▸ cut)))⟩
    · exact Or.inr ⟨(p.1, j), Or.inl ⟨rfl, Or.inl ⟨hj, cut⟩⟩, iff_of_false (hem _) hp⟩
  · by_cases cut : p.2.castSucc ∈ C
    · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl cut))⟩
    · exact Or.inr ⟨(p.1, j), Or.inl ⟨rfl, Or.inr ⟨hj, cut⟩⟩, iff_of_false (hem _) hp⟩

private theorem row_change {m c} (S : Grid m (c + 6)) (G T : Gap m) (C : Gap (c + 6))
    (i : Fin m) (k : Fin (m + 1)) (hem : i ∉ S.image Prod.fst)
    (he : i.val = k.val ∨ i.val + 1 = k.val)
    (same : ∀ j, j ≠ k → (j ∈ G ↔ j ∈ T)) : Valid S G C → Valid S T C := by
  intro old p
  have empty (j : Fin (c + 6)) : (i, j) ∉ S := fun hm => hem (mem_image.mpr ⟨_, hm, rfl⟩)
  by_cases onrow : p.1 = i
  · apply empty_allowed
    rwa [onrow]
  have near (a : p.1.castSucc = k ∨ p.1.succ = k) : p.1.val + 1 = i.val ∨ i.val + 1 = p.1.val := by
    have hne : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
    rcases a with a | a <;> have hh := congrArg Fin.val a <;>
      simp only [Fin.val_succ, Fin.val_castSucc] at hh <;> omega
  by_cases easy : p ∉ S ∧ (p.1.castSucc = k ∨ p.1.succ = k)
  · obtain ⟨hp, a⟩ := easy
    have ha := near a
    rcases ha with hj | hj
    · by_cases cut : i.castSucc ∈ T
      · have h : i.castSucc = p.1.succ := Fin.ext (by simpa using hj.symm)
        exact Or.inl ⟨hp, Or.inr (Or.inl (h ▸ cut))⟩
      · exact Or.inr ⟨(i, p.2), Or.inr ⟨rfl, Or.inl ⟨hj, cut⟩⟩, iff_of_false (empty _) hp⟩
    · by_cases cut : p.1.castSucc ∈ T
      · exact Or.inl ⟨hp, Or.inl cut⟩
      · exact Or.inr ⟨(i, p.2), Or.inr ⟨rfl, Or.inr ⟨hj, cut⟩⟩, iff_of_false (empty _) hp⟩
  rcases old p with ⟨hp, hg | hg | hg | hg⟩ | ⟨q, hq, hbits⟩
  · exact Or.inl ⟨hp, Or.inl ((same _ (fun heq => easy ⟨hp, Or.inl heq⟩)).mp hg)⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inl ((same _ (fun heq => easy ⟨hp, Or.inr heq⟩)).mp hg))⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inl hg))⟩
  · exact Or.inl ⟨hp, Or.inr (Or.inr (Or.inr hg))⟩
  · refine Or.inr ⟨q, ?_, hbits⟩
    rcases hq with hq | ⟨hh, ht | ht⟩
    · exact Or.inl hq
    · obtain ⟨step, free⟩ := ht
      by_cases hj : q.1.castSucc = k
      · have hpnear : p.1.succ = k := (Fin.ext step).trans hj
        have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q, h, rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h), Or.inr hpnear⟩).elim
      · exact Or.inr ⟨hh, Or.inl ⟨step, fun h => free ((same _ hj).mpr h)⟩⟩
    · obtain ⟨step, free⟩ := ht
      by_cases hj : p.1.castSucc = k
      · have hqrow : q.1 = i := by
          apply Fin.ext
          have hh' := congrArg Fin.val hj
          simp only [Fin.val_castSucc] at hh'
          have hval : p.1.val ≠ i.val := fun h => onrow (Fin.ext h)
          omega
        have absent : q ∉ S := fun h => hem (hqrow ▸ mem_image.mpr ⟨q, h, rfl⟩)
        exact (easy ⟨fun h => absent (hbits.mpr h), Or.inl hj⟩).elim
      · exact Or.inr ⟨hh, Or.inr ⟨step, fun h => free ((same _ hj).mpr h)⟩⟩

private theorem toggle_valid {r c} (S : Grid (r + 6) (c + 6)) (G : Gap (r + 6)) (C : Gap (c + 6))
    (i : Fin (r + 6)) (k : Fin (r + 7)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val + 1 = k.val) :
    Valid S (insert k G) C ↔ Valid S (G.erase k) C :=
  ⟨row_change S _ _ C i k hem h (by intro j hj; simp [hj]),
   row_change S _ _ C i k hem h (by intro j hj; simp [hj])⟩

private def permitted {r c} (S : Grid (r + 6) (c + 6)) (G : Gap (r + 6)) (C : Gap (c + 6)) : ℚ :=
  if BoundaryGap G ∧ BoundaryGap C ∧ Valid S G C then 1 else 0

private theorem boundary_toggle {r} (k : Fin (r + 7)) (lo : 3 ≤ k.val) (hi : k.val ≤ r + 3)
    (G : Gap (r + 6)) : BoundaryGap (insert k G) ↔ BoundaryGap (G.erase k) := by
  have z0 : (0 : Fin (r + 7)) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  have z1 : (1 : Fin (r + 7)) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  have z2 : (b2 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [b2] at this; omega
  have z4 : (e4 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [e4] at this; omega
  have z5 : (e5 r).castSucc ≠ k := by intro h; have := congrArg Fin.val h; simp [e5] at this; omega
  have z6 : Fin.last (r + 6) ≠ k := by intro h; have := congrArg Fin.val h; simp at this; omega
  simp [BoundaryGap, SingleBoundary, z0, z1, z2, z4, z5, z6]

private theorem cut_optional {r c} (S : Grid (r + 6) (c + 6)) (C : Gap (c + 6))
    (i : Fin (r + 6)) (k : Fin (r + 7)) (hem : i ∉ S.image Prod.fst)
    (h : i.val = k.val ∨ i.val + 1 = k.val) (lo : 3 ≤ k.val) (hi : k.val ≤ r + 3) :
    ∀ G : Gap (r + 6), permitted S (insert k G) C = permitted S (G.erase k) C := by
  intro G
  simp only [permitted, toggle_valid S G C i k hem h, boundary_toggle k lo hi G]

private theorem isolated_row_invalid {r c} (S : Grid (r + 6) (c + 6)) (G : Gap (r + 6))
    (C : Gap (c + 6)) (i : Fin (r + 6))
    (hone : (S.filter (fun p => p.1 = i)).card = 1)
    (hup : ∀ j : Fin (r + 6), j.val + 1 = i.val → j ∉ S.image Prod.fst)
    (hdn : ∀ j : Fin (r + 6), i.val + 1 = j.val → j ∉ S.image Prod.fst) :
    ¬ Valid S G C := by
  intro hv
  obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (S.filter (fun p => p.1 = i)).card)
  obtain ⟨hpS, hpi⟩ := mem_filter.mp hp
  rcases hv p with ⟨hnp, _⟩ | ⟨q, hq, hbits⟩
  · exact hnp hpS
  · have hqS : q ∈ S := hbits.mpr hpS
    rcases hq with ⟨hrow, ht | ht⟩ | ⟨_, ht | ht⟩
    · have hne : p ≠ q := by intro he; subst he; omega
      have hqmem : q ∈ S.filter (fun x => x.1 = i) := mem_filter.mpr ⟨hqS, hrow.symm.trans hpi⟩
      have hsub : ({p, q} : Finset _) ⊆ S.filter (fun x => x.1 = i) := by
        simpa [insert_subset_iff] using And.intro hp hqmem
      have h2 := card_le_card hsub
      simp [hne, hone] at h2
    · have hne : p ≠ q := by intro he; subst he; omega
      have hqmem : q ∈ S.filter (fun x => x.1 = i) := mem_filter.mpr ⟨hqS, hrow.symm.trans hpi⟩
      have hsub : ({p, q} : Finset _) ⊆ S.filter (fun x => x.1 = i) := by
        simpa [insert_subset_iff] using And.intro hp hqmem
      have h2 := card_le_card hsub
      simp [hne, hone] at h2
    · exact hdn q.1 (by rw [← hpi]; exact ht.1) (mem_image.mpr ⟨q, hqS, rfl⟩)
    · exact hup q.1 (by rw [← hpi]; exact ht.1) (mem_image.mpr ⟨q, hqS, rfl⟩)

private theorem split_row_change {r c} (S : Grid (r + 6) (c + 6)) (G T : Gap (r + 6))
    (C : Gap (c + 6)) (k : Fin (r + 7)) (hklo : 4 ≤ k.val) (hkhi : k.val ≤ r + 2)
    (hem_lo : ∀ i : Fin (r + 6), i.val < 3 → i ∉ S.image Prod.fst)
    (hem_hi : ∀ i : Fin (r + 6), r + 3 ≤ i.val → i ∉ S.image Prod.fst)
    (huniq : ∀ i : Fin (r + 6), 3 ≤ i.val → i.val < r + 3 →
      (S.filter (fun p => p.1 = i)).card = 1)
    (hsplit : ∀ j : Fin (c + 6), ¬ ((⟨k.val - 1, by omega⟩, j) ∈ S ∧ (⟨k.val, by omega⟩, j) ∈ S))
    (same : ∀ u, u ≠ k → (u ∈ G ↔ u ∈ T)) :
    Valid S G C → Valid S T C := by
  intro hv
  let iL : Fin (r + 6) := ⟨k.val - 1, by omega⟩
  let iR : Fin (r + 6) := ⟨k.val, by omega⟩
  have row_unique {i : Fin (r + 6)} (h1 : 3 ≤ i.val) (h2 : i.val < r + 3)
      {a b : Fin (c + 6)} (ha : (i, a) ∈ S) (hb : (i, b) ∈ S) : a = b := by
    by_contra hne
    have hpne : (i, a) ≠ (i, b) := fun h => hne (congrArg Prod.snd h)
    have hsub : ({(i, a), (i, b)} : Finset _) ⊆ S.filter (fun p => p.1 = i) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, rfl⟩
    have hc := card_le_card hsub
    simp [hpne, huniq i h1 h2] at hc
  have hiL_lo : 3 ≤ iL.val := by dsimp [iL]; omega
  have hiL_hi : iL.val < r + 3 := by dsimp [iL]; omega
  have hiR_lo : 3 ≤ iR.val := by dsimp [iR]; omega
  have hiR_hi : iR.val < r + 3 := by dsimp [iR]; omega
  have hL_pair : ∃ (iLL : Fin (r + 6)), iLL.val + 1 = iL.val ∧ iL.castSucc ∉ T ∧
      ∀ j : Fin (c + 6), (iL, j) ∈ S ↔ (iLL, j) ∈ S := by
    obtain ⟨⟨pL1, pL2⟩, hpL⟩ := card_pos.mp (by rw [huniq iL hiL_lo hiL_hi]; omega)
    obtain ⟨hpLS, hpLi⟩ := mem_filter.mp hpL
    dsimp at hpLi; subst hpLi
    rcases hv (iL, pL2) with ⟨hnp, _⟩ | ⟨⟨q1, q2⟩, hq, hbits⟩
    · exact (hnp hpLS).elim
    · have hqS : (q1, q2) ∈ S := hbits.mpr hpLS
      rcases hq with ⟨hrow, ht⟩ | ⟨hcol, ht | ht⟩
      · dsimp at hrow ht
        subst hrow
        have hne : pL2 ≠ q2 := by
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> intro he <;> subst he <;> omega
        exact (hne (row_unique hiL_lo hiL_hi hpLS hqS)).elim
      · dsimp at hcol ht
        subst hcol
        have hqR : q1 = iR := Fin.ext (by
          have := ht.1; dsimp [iL, iR] at this ⊢; omega)
        subst hqR
        exact (hsplit pL2 ⟨hpLS, hqS⟩).elim
      · dsimp at hcol ht
        subst hcol
        have hqmid : 3 ≤ q1.val ∧ q1.val < r + 3 := by
          have hge3 : 3 ≤ q1.val := by
            by_contra! H
            exact hem_lo q1 H (mem_image.mpr ⟨(q1, pL2), hqS, rfl⟩)
          have := ht.1; dsimp [iL] at this; omega
        have hne_k : iL.castSucc ≠ k := by
          intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc] at this
          dsimp [iL] at this; omega
        have hcutT : iL.castSucc ∉ T := fun hT => ht.2 ((same _ hne_k).mpr hT)
        refine ⟨q1, ht.1, hcutT, fun j => ?_⟩
        constructor
        · intro hj
          have heq := row_unique hiL_lo hiL_hi hj hpLS
          subst heq; exact hqS
        · intro hj
          have heq := row_unique hqmid.1 hqmid.2 hj hqS
          subst heq; exact hpLS
  have hR_pair : ∃ (iRR : Fin (r + 6)), iR.val + 1 = iRR.val ∧ iRR.castSucc ∉ T ∧
      ∀ j : Fin (c + 6), (iR, j) ∈ S ↔ (iRR, j) ∈ S := by
    obtain ⟨⟨pR1, pR2⟩, hpR⟩ := card_pos.mp (by rw [huniq iR hiR_lo hiR_hi]; omega)
    obtain ⟨hpRS, hpRi⟩ := mem_filter.mp hpR
    dsimp at hpRi; subst hpRi
    rcases hv (iR, pR2) with ⟨hnp, _⟩ | ⟨⟨q1, q2⟩, hq, hbits⟩
    · exact (hnp hpRS).elim
    · have hqS : (q1, q2) ∈ S := hbits.mpr hpRS
      rcases hq with ⟨hrow, ht⟩ | ⟨hcol, ht | ht⟩
      · dsimp at hrow ht
        subst hrow
        have hne : pR2 ≠ q2 := by
          rcases ht with ⟨h, _⟩ | ⟨h, _⟩ <;> intro he <;> subst he <;> omega
        exact (hne (row_unique hiR_lo hiR_hi hpRS hqS)).elim
      · dsimp at hcol ht
        subst hcol
        have hqmid : 3 ≤ q1.val ∧ q1.val < r + 3 := by
          have hlt : q1.val < r + 3 := by
            by_contra! H
            exact hem_hi q1 H (mem_image.mpr ⟨(q1, pR2), hqS, rfl⟩)
          have := ht.1; dsimp [iR] at this; omega
        have hne_k : q1.castSucc ≠ k := by
          intro he; have := congrArg Fin.val he; simp only [Fin.val_castSucc] at this
          have hst := ht.1; dsimp [iR] at hst; omega
        have hcutT : q1.castSucc ∉ T := fun hT => ht.2 ((same _ hne_k).mpr hT)
        refine ⟨q1, ht.1, hcutT, fun j => ?_⟩
        constructor
        · intro hj
          have heq := row_unique hiR_lo hiR_hi hj hpRS
          subst heq; exact hqS
        · intro hj
          have heq := row_unique hqmid.1 hqmid.2 hj hqS
          subst heq; exact hpRS
      · dsimp at hcol ht
        subst hcol
        have hqL : q1 = iL := Fin.ext (by
          have := ht.1; dsimp [iL, iR] at this ⊢; omega)
        subst hqL
        exact (hsplit pR2 ⟨hqS, hpRS⟩).elim
  obtain ⟨iLL, hLL_step, hLL_cut, hLL_iff⟩ := hL_pair
  obtain ⟨iRR, hRR_step, hRR_cut, hRR_iff⟩ := hR_pair
  intro p
  by_cases hpL : p.1 = iL
  · refine Or.inr ⟨(iLL, p.2), Or.inr ⟨rfl, Or.inr ⟨by rw [hpL]; exact hLL_step, by simpa [hpL] using hLL_cut⟩⟩, ?_⟩
    have : p = (iL, p.2) := Prod.ext hpL rfl
    rw [this]
    exact (hLL_iff p.2).symm
  by_cases hpR : p.1 = iR
  · refine Or.inr ⟨(iRR, p.2), Or.inr ⟨rfl, Or.inl ⟨by rw [hpR]; exact hRR_step, hRR_cut⟩⟩, ?_⟩
    have : p = (iR, p.2) := Prod.ext hpR rfl
    rw [this]
    exact (hRR_iff p.2).symm
  have hcast : p.1.castSucc ≠ k := by
    intro he; apply hpR; apply Fin.ext
    have := congrArg Fin.val he; simpa [iR] using this
  have hsucc : p.1.succ ≠ k := by
    intro he; apply hpL; apply Fin.ext
    have := congrArg Fin.val he; simp [iL] at this ⊢; omega
  rcases hv p with ⟨hnp, hg | hg | hg | hg⟩ | ⟨q, hq, hbits⟩
  · exact Or.inl ⟨hnp, Or.inl ((same _ hcast).mp hg)⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inl ((same _ hsucc).mp hg))⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inr (Or.inl hg))⟩
  · exact Or.inl ⟨hnp, Or.inr (Or.inr (Or.inr hg))⟩
  · refine Or.inr ⟨q, ?_, hbits⟩
    rcases hq with hq | ⟨hh, ⟨step, free⟩ | ⟨step, free⟩⟩
    · exact Or.inl hq
    · have hqne : q.1.castSucc ≠ k := by
        intro he; apply hsucc; exact (Fin.ext step).trans he
      exact Or.inr ⟨hh, Or.inl ⟨step, fun h => free ((same _ hqne).mpr h)⟩⟩
    · exact Or.inr ⟨hh, Or.inr ⟨step, fun h => free ((same _ hcast).mpr h)⟩⟩

private def OptionalAxis (r : ℕ) (f : Gap (r + 6) → ℚ) : Prop :=
  ∃ free : Gap (r + 6), r + 6 < 12 + free.card ∧ ∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j)

private theorem row_optional {r c : ℕ} (hr : r ≤ 8) (S : Grid (r + 6) (c + 6))
    (hs : S ∈ Shapes r c) (C : Gap (c + 6)) :
    OptionalAxis r (fun G => permitted S G C) := by
  by_cases h6 : r < 6
  · exact ⟨∅, by simp; omega, by simp⟩
  obtain ⟨fill, blocks⟩ := (mem_filter.mp hs).2
  let mid : Finset (Fin (r + 6)) := Icc ⟨3, by omega⟩ ⟨r + 2, by omega⟩
  have hmid_card : mid.card = r := by simp [mid, Fin.card_Icc]
  have hmid_pos : ∀ i ∈ mid, 1 ≤ (S.filter (fun p => p.1 = i)).card := by
    intro i hi
    obtain ⟨hl, hu⟩ := mem_Icc.mp hi
    change 3 ≤ i.val at hl
    change i.val ≤ r + 2 at hu
    obtain ⟨p, hpS, hpi⟩ := mem_image.mp (fill.1 i ⟨hl, by omega⟩)
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpS, hpi⟩⟩
  have hmid_sum : r ≤ ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card := by
    calc r = ∑ _i ∈ mid, 1 := by simp [hmid_card]
      _ ≤ ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card := sum_le_sum hmid_pos
  have hnot_mid (i : Fin (r + 6)) (hi : i.val < 3 ∨ r + 3 ≤ i.val) : i ∉ mid := by
    intro hm
    obtain ⟨hl, hu⟩ := mem_Icc.mp hm
    change 3 ≤ i.val at hl
    change i.val ≤ r + 2 at hu
    omega
  have hA0 : (S.filter (fun p => p.1 = 0)).card + (S.filter (fun p => p.1 = 1)).card +
      (S.filter (fun p => p.1 = b2 r)).card + ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
    let A0 : Finset (Fin (r + 6)) := insert 0 (insert 1 (insert (b2 r) mid))
    have hsum := row_sum_le S blocks 0 A0 (by
      intro i hi
      simp only [A0, mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hm
      · simp [keep]
      · simp [keep]
      · simp [keep, b2]
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hm
        change 3 ≤ i.val at hl; change i.val ≤ r + 2 at hu
        simp [keep]; omega)
    have h01 : (0 : Fin (r + 6)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have h02 : (0 : Fin (r + 6)) ≠ b2 r := by intro h; have := congrArg Fin.val h; simp [b2] at this
    have h12 : (1 : Fin (r + 6)) ≠ b2 r := by intro h; have := congrArg Fin.val h; simp [b2] at this
    have h0m : (0 : Fin (r + 6)) ∉ mid := hnot_mid 0 (by simp)
    have h1m : (1 : Fin (r + 6)) ∉ mid := hnot_mid 1 (by simp)
    have h2m : b2 r ∉ mid := hnot_mid (b2 r) (by simp [b2])
    simpa [A0, sum_insert, h01, h02, h12, h0m, h1m, h2m, add_assoc] using hsum
  have hA3 : (S.filter (fun p => p.1 = e3 r)).card + (S.filter (fun p => p.1 = e4 r)).card +
      (S.filter (fun p => p.1 = e5 r)).card + ∑ i ∈ mid, (S.filter (fun p => p.1 = i)).card ≤ 8 := by
    let A3 : Finset (Fin (r + 6)) := insert (e3 r) (insert (e4 r) (insert (e5 r) mid))
    have hsum := row_sum_le S blocks 3 A3 (by
      intro i hi
      simp only [A3, mem_insert] at hi
      rcases hi with rfl | rfl | rfl | hm
      · simp [keep, e3]
      · simp [keep, e4]
      · simp [keep, e5]
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hm
        change 3 ≤ i.val at hl; change i.val ≤ r + 2 at hu
        simp [keep]; omega)
    have h34 : e3 r ≠ e4 r := by intro h; have := congrArg Fin.val h; simp [e3, e4] at this
    have h35 : e3 r ≠ e5 r := by intro h; have := congrArg Fin.val h; simp [e3, e5] at this
    have h45 : e4 r ≠ e5 r := by intro h; have := congrArg Fin.val h; simp [e4, e5] at this
    have h3m : e3 r ∉ mid := hnot_mid (e3 r) (by simp [e3])
    have h4m : e4 r ∉ mid := hnot_mid (e4 r) (by simp [e4])
    have h5m : e5 r ∉ mid := hnot_mid (e5 r) (by simp [e5])
    simpa [A3, sum_insert, h34, h35, h45, h3m, h4m, h5m, add_assoc] using hsum
  have mem_iff_pos (i : Fin (r + 6)) : i ∈ S.image Prod.fst ↔ 0 < (S.filter (fun p => p.1 = i)).card := by
    rw [card_pos]
    constructor
    · intro h; obtain ⟨p, hp, rfl⟩ := mem_image.mp h; exact ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
    · rintro ⟨p, hp⟩; obtain ⟨hpS, rfl⟩ := mem_filter.mp hp; exact mem_image.mpr ⟨p, hpS, rfl⟩
  let front : Fin (r + 7) := ⟨3, by omega⟩
  let back : Fin (r + 7) := ⟨r + 3, by omega⟩
  have hFront (he : b2 r ∉ S.image Prod.fst) :=
    cut_optional S C (b2 r) front he (Or.inr (by simp [b2, front])) (by simp [front]) (by simp [front])
  have hBack (he : e3 r ∉ S.image Prod.fst) :=
    cut_optional S C (e3 r) back he (Or.inl (by simp [e3, back])) (by simp [back]) (by simp [back])
  have hpair0 := paired_support S blocks 0 (0 : Fin (r + 6)) (e3 r) rfl (by simp [e3])
  have hpair2 := paired_support S blocks 2 (b2 r) (e5 r) (by simp [b2]) (by simp [e5])
  have hZeroOpt (hinv : ∀ G, ¬ Valid S G C) :
      OptionalAxis r (fun G => permitted S G C) := by
    refine ⟨{⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}, ?_, ?_⟩
    · simp; omega
    · intro j _ G; simp [permitted, hinv]
  by_cases hr6 : r = 6
  · by_cases h2 : b2 r ∉ S.image Prod.fst
    · exact ⟨{front}, by simp; omega, by simpa using hFront h2⟩
    by_cases h0 : (0 : Fin (r + 6)) ∉ S.image Prod.fst
    · exact ⟨{back}, by simp; omega, by simpa using hBack (fun he => h0 (hpair0.mpr he))⟩
    have h0' : (0 : Fin (r + 6)) ∈ S.image Prod.fst := Classical.not_not.mp h0
    have h2' : b2 r ∈ S.image Prod.fst := Classical.not_not.mp h2
    have c0 : 0 < (S.filter (fun p => p.1 = 0)).card := (mem_iff_pos 0).mp h0'
    have c2 : 0 < (S.filter (fun p => p.1 = b2 r)).card := (mem_iff_pos (b2 r)).mp h2'
    have c0eq : (S.filter (fun p => p.1 = 0)).card = 1 := by omega
    have c1eq : (S.filter (fun p => p.1 = 1)).card = 0 := by omega
    apply hZeroOpt
    intro G
    apply isolated_row_invalid S G C 0 c0eq
    · intro j hj; simp at hj
    · intro j hj
      have hj1 : j = 1 := Fin.ext (by simp at hj; exact hj.symm)
      subst hj1; rw [mem_iff_pos]; omega
  by_cases hr7 : r = 7
  · by_cases h0 : (0 : Fin (r + 6)) ∈ S.image Prod.fst
    · have c0 : 0 < (S.filter (fun p => p.1 = 0)).card := (mem_iff_pos 0).mp h0
      have c0eq : (S.filter (fun p => p.1 = 0)).card = 1 := by omega
      have c1eq : (S.filter (fun p => p.1 = 1)).card = 0 := by omega
      apply hZeroOpt
      intro G
      apply isolated_row_invalid S G C 0 c0eq
      · intro j hj; simp at hj
      · intro j hj
        have hj1 : j = 1 := Fin.ext (by simp at hj; exact hj.symm)
        subst hj1; rw [mem_iff_pos]; omega
    by_cases h2 : b2 r ∈ S.image Prod.fst
    · have h5 : e5 r ∈ S.image Prod.fst := hpair2.mp h2
      have c5 : 0 < (S.filter (fun p => p.1 = e5 r)).card := (mem_iff_pos (e5 r)).mp h5
      have c5eq : (S.filter (fun p => p.1 = e5 r)).card = 1 := by omega
      have c4eq : (S.filter (fun p => p.1 = e4 r)).card = 0 := by omega
      apply hZeroOpt
      intro G
      apply isolated_row_invalid S G C (e5 r) c5eq
      · intro j hj
        have hj4 : j = e4 r := Fin.ext (by simp [e4, e5] at hj ⊢; omega)
        subst hj4; rw [mem_iff_pos]; omega
      · intro j hj
        have := j.isLt; simp [e5] at hj; omega
    have hfb : front ≠ back := by
      intro h; have := congrArg Fin.val h; dsimp [front, back] at this; omega
    refine ⟨{front, back}, by simp [hfb]; omega, ?_⟩
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hFront h2
    · exact hBack (fun he => h0 (hpair0.mpr he))
  have hr8 : r = 8 := by omega
  have hmid_eq : ∀ i ∈ mid, (S.filter (fun p => p.1 = i)).card = 1 := by
    intro i hi
    have hge := hmid_pos i hi
    have hrest : r - 1 ≤ ∑ j ∈ mid.erase i, (S.filter (fun p => p.1 = j)).card := by
      calc r - 1 = (mid.erase i).card := by rw [card_erase_of_mem hi, hmid_card]
        _ = ∑ _j ∈ mid.erase i, 1 := by simp
        _ ≤ ∑ j ∈ mid.erase i, (S.filter (fun p => p.1 = j)).card :=
          sum_le_sum fun j hj => hmid_pos j (mem_of_mem_erase hj)
    have htot := add_sum_erase mid (fun j => (S.filter (fun p => p.1 = j)).card) hi
    omega
  have hem_lo : ∀ i : Fin (r + 6), i.val < 3 → i ∉ S.image Prod.fst := by
    intro i hi
    rw [mem_iff_pos]
    have : i = 0 ∨ i = 1 ∨ i = b2 r := by
      have := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext (by simp [b2, h])))
    rcases this with rfl | rfl | rfl <;> omega
  have hem_hi : ∀ i : Fin (r + 6), r + 3 ≤ i.val → i ∉ S.image Prod.fst := by
    intro i hi
    rw [mem_iff_pos]
    have : i = e3 r ∨ i = e4 r ∨ i = e5 r := by
      have := i.isLt
      rcases (show i.val = r + 3 ∨ i.val = r + 4 ∨ i.val = r + 5 by omega) with h | h | h
      · exact Or.inl (Fin.ext (by simp [e3, h]))
      · exact Or.inr (Or.inl (Fin.ext (by simp [e4, h])))
      · exact Or.inr (Or.inr (Fin.ext (by simp [e5, h])))
    rcases this with rfl | rfl | rfl <;> omega
  have huniq : ∀ i : Fin (r + 6), 3 ≤ i.val → i.val < r + 3 →
      (S.filter (fun p => p.1 = i)).card = 1 := by
    intro i h1 h2
    exact hmid_eq i (mem_Icc.mpr ⟨h1, by change i.val ≤ r + 2; omega⟩)
  have hsplit_ex : ∃ k : Fin (r + 7), ∃ hklo : 4 ≤ k.val, ∃ hkhi : k.val ≤ r + 2,
      ∀ j : Fin (c + 6), ¬ ((⟨k.val - 1, by omega⟩, j) ∈ S ∧ (⟨k.val, by omega⟩, j) ∈ S) := by
    by_contra! hall
    obtain ⟨p3, hp3⟩ := card_pos.mp (by rw [huniq ⟨3, by omega⟩ (by simp) (by simp; omega)]; omega)
    obtain ⟨hp3S, hp3i⟩ := mem_filter.mp hp3
    let j0 : Fin (c + 6) := p3.2
    have hcol : ∀ t : ℕ, (ht : t < r) → (⟨3 + t, by omega⟩, j0) ∈ S := by
      intro t
      induction t with
      | zero =>
        intro _
        have hp3eq : p3 = (⟨3, by omega⟩, j0) := Prod.ext hp3i rfl
        rwa [← hp3eq]
      | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        obtain ⟨j, hj1, hj2⟩ := hall ⟨4 + t, by omega⟩ (by simp) (by simp; omega)
        have hrow : (⟨3 + t, by omega⟩ : Fin (r + 6)) = ⟨(4 + t) - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← hrow] at hj1
        have hjeq : j = j0 := by
          by_contra hne
          let ri : Fin (r + 6) := ⟨3 + t, by omega⟩
          have hpne : (ri, j) ≠ (ri, j0) := fun h => hne (congrArg Prod.snd h)
          have hsub : ({(ri, j), (ri, j0)} : Finset _) ⊆
              S.filter (fun p => p.1 = ri) := by
            intro x hx
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact mem_filter.mpr ⟨hj1, rfl⟩
            · exact mem_filter.mpr ⟨hprev, rfl⟩
          have hc := card_le_card hsub
          simp [hpne, huniq ri (by simp [ri]) (by simp [ri]; omega)] at hc
        subst hjeq
        have hrow2 : (⟨3 + (t + 1), by omega⟩ : Fin (r + 6)) = ⟨4 + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hrow2]
        exact hj2
    let colPts : Finset (Fin (r + 6) × Fin (c + 6)) :=
      (univ : Finset (Fin r)).image (fun t => (⟨3 + t.val, by omega⟩, j0))
    have hcol_card : colPts.card = r := by
      rw [card_image_of_injective]
      · simp
      · intro a b hab
        apply Fin.ext
        have := congrArg (fun p => p.1.val) hab
        simp at this; omega
    by_cases hj : keep 0 j0
    · have hsub : colPts ⊆ S.filter (fun p => keep 0 p.1 ∧ keep 0 p.2) := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨hcol t.val t.isLt, ⟨by simp [keep]; omega, hj⟩⟩
      have hc := card_le_card hsub
      rw [hcol_card, blocks 0 0] at hc
      omega
    · have hj3 : keep 3 j0 := by
        have := j0.isLt
        simp only [keep, Fin.val_zero, zero_le, true_and, Nat.sub_zero,
          show ((3 : Fin 4) : ℕ) = 3 by decide, Nat.sub_self, Nat.add_zero] at hj ⊢
        omega
      have hsub : colPts ⊆ S.filter (fun p => keep 3 p.1 ∧ keep 3 p.2) := by
        intro p hp
        obtain ⟨t, _, rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨hcol t.val t.isLt, ⟨by simp [keep]; omega, hj3⟩⟩
      have hc := card_le_card hsub
      rw [hcol_card, blocks 3 3] at hc
      omega
  obtain ⟨k, hklo, hkhi, hsplit⟩ := hsplit_ex
  have hk_opt : ∀ G : Gap (r + 6), permitted S (insert k G) C = permitted S (G.erase k) C := by
    intro G
    have hv : Valid S (insert k G) C ↔ Valid S (G.erase k) C :=
      ⟨split_row_change S _ _ C k hklo hkhi hem_lo hem_hi huniq hsplit (by intro u hu; simp [hu]),
       split_row_change S _ _ C k hklo hkhi hem_lo hem_hi huniq hsplit (by intro u hu; simp [hu])⟩
    simp only [permitted, hv, boundary_toggle k (by omega) (by omega) G]
  have hfk : front ≠ k := by intro h; have := congrArg Fin.val h; dsimp [front] at this; omega
  have hfb : front ≠ back := by intro h; have := congrArg Fin.val h; dsimp [front, back] at this; omega
  have hkb : k ≠ back := by intro h; have := congrArg Fin.val h; dsimp [back] at this; omega
  refine ⟨{front, k, back}, by simp [hfk, hfb, hkb]; omega, ?_⟩
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact hFront (hem_lo (b2 r) (by simp [b2]))
  · exact hk_opt
  · exact hBack (hem_hi (e3 r) (by simp [e3]))

/-! Pascal shift and polynomial evaluation from n = 12 onward. -/

private theorem embedWeight_succ {n r : ℕ} (h : r < n) (g : ℕ) :
    embedWeight n r (g + 1) = (n - r - 1).choose g := by
  unfold embedWeight
  by_cases he : r + (g + 1) ≤ n
  · simp [he]
  · simp [he, Nat.choose_eq_zero_of_lt (show n - r - 1 < g by omega)]

private theorem embedWeight_pascal (n r g : ℕ) :
    embedWeight n r g + embedWeight n r (g + 1) = embedWeight (n + 1) r (g + 1) := by
  cases g with
  | zero =>
    simp only [embedWeight, if_true, zero_add, one_ne_zero,
      if_false, Nat.sub_self, Nat.choose_zero_right]
    split_ifs <;> omega
  | succ g =>
    by_cases h : r < n
    · rw [embedWeight_succ h, embedWeight_succ h, embedWeight_succ (by omega : r < n + 1)]
      rw [show n + 1 - r - 1 = (n - r - 1) + 1 by omega, Nat.choose_succ_succ]
    · simp [embedWeight, show ¬ r + (g + 1) ≤ n by omega, show ¬ r + (g + 1 + 1) ≤ n by omega,
        show ¬ r + (g + 1 + 1) ≤ n + 1 by omega]

private theorem basis_pascal (r g : ℕ) :
    basis r g + basis r (g + 1) = (basis r (g + 1)).comp (X + 1) := by
  let e (i : ℕ) : ℚ := ((i + r + 1 : ℕ) : ℚ)
  have hinj : Function.Injective e := by
    intro a b h
    have : a + r + 1 = b + r + 1 := Nat.cast_injective (R := ℚ) h
    omega
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨i, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_add, eval_comp, eval_X, eval_one, e]
  rw [← Nat.cast_add_one, basis_eval (by omega), basis_eval (by omega), basis_eval (by omega)]
  exact_mod_cast embedWeight_pascal (i + r + 1) r g

private theorem shift_optional {α : Type*} [DecidableEq α] {U : Finset α} {j : α}
    (hj : j ∈ U) (f : Finset α → ℚ) (hf : ∀ G, f (insert j G) = f (G.erase j))
    (w v : ℕ → ℚ) (hw : ∀ g, w g + w (g + 1) = v (g + 1)) (offset : ℕ) :
    ∑ G ∈ U.powerset, f G * w (G.card + offset) =
      ∑ G ∈ (U.erase j).powerset, f G * v (G.card + (offset + 1)) := by
  conv_lhs => rw [← insert_erase hj]
  rw [sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  apply sum_congr rfl
  intro G hG
  have hnot : j ∉ G := fun h => (notMem_erase _ _) (mem_powerset.mp hG h)
  rw [hf, erase_eq_of_notMem hnot, card_insert_of_notMem hnot,
    show G.card + 1 + offset = G.card + offset + 1 by omega, ← mul_add, hw]
  rw [Nat.add_assoc]

private theorem axis_compare {α : Type*} [DecidableEq α] (f : Finset α → ℚ)
    (r : ℕ) (free : Finset α) :
    ∀ (U : Finset α) (n offset : ℕ), free ⊆ U → r < n + free.card →
    (∀ j ∈ free, ∀ G, f (insert j G) = f (G.erase j)) →
    (∑ G ∈ U.powerset, f G * (basis r (G.card + offset)).eval (n : ℚ)) =
      ∑ G ∈ U.powerset, f G * (embedWeight n r (G.card + offset) : ℚ) := by
  induction free using Finset.induction_on with
  | empty =>
    intro U n d _ hn _
    have h : r < n := by simpa using hn
    simp only [basis_eval h]
  | @insert j free hj ih =>
    intro U n d hsub hn hinv
    have hjU := hsub (mem_insert_self j free)
    have shiftB (g : ℕ) :
        (basis r g).eval (n : ℚ) + (basis r (g + 1)).eval (n : ℚ) =
          (basis r (g + 1)).eval ((n + 1 : ℕ) : ℚ) := by
      rw [← eval_add, basis_pascal, eval_comp]
      simp
    have shiftW (g : ℕ) :
        (embedWeight n r g : ℚ) + (embedWeight n r (g + 1) : ℚ) =
          (embedWeight (n + 1) r (g + 1) : ℚ) := by
      exact_mod_cast embedWeight_pascal n r g
    rw [shift_optional hjU f (hinv _ (mem_insert_self ..))
      (fun k => (basis r k).eval (n : ℚ)) (fun k => (basis r k).eval ((n + 1 : ℕ) : ℚ)) shiftB d,
      shift_optional hjU f (hinv _ (mem_insert_self ..))
      (fun k => (embedWeight n r k : ℚ)) (fun k => (embedWeight (n + 1) r k : ℚ)) shiftW d]
    apply ih
    · intro i hi
      exact mem_erase.mpr ⟨fun h => hj (h ▸ hi), hsub (mem_insert_of_mem hi)⟩
    · rw [card_insert_of_notMem hj] at hn
      omega
    · intro i hi
      exact hinv i (mem_insert_of_mem hi)

private theorem axis_sum (n r : ℕ) (f : Gap (r + 6) → ℚ) (hn : 12 ≤ n)
    (hopt : OptionalAxis r f) :
    (∑ G : Gap (r + 6), f G * (basis (r + 6) G.card).eval (n : ℚ)) =
      ∑ G : Gap (r + 6), f G * (embedWeight n (r + 6) G.card : ℚ) := by
  obtain ⟨free, hsize, hinv⟩ := hopt
  simpa using axis_compare f (r + 6) free univ n 0 (subset_univ _) (by omega) hinv

private def flipGrid {r c} (S : Grid r c) : Grid c r :=
  S.map (Equiv.prodComm _ _).toEmbedding

private theorem mem_flip {r c} (S : Grid r c) (x : Fin c × Fin r) :
    x ∈ flipGrid S ↔ x.swap ∈ S := by
  change x ∈ S.map (Equiv.prodComm _ _).toEmbedding ↔ _
  rw [Finset.mem_map_equiv]; rfl

private theorem flip_shape {r c : ℕ} {S : Grid (r + 6) (c + 6)} (hs : S ∈ Shapes r c) :
    flipGrid S ∈ Shapes c r := by
  simp only [Shapes, mem_filter, mem_univ, true_and] at hs ⊢
  constructor
  · obtain ⟨hr, hc⟩ := hs.1
    constructor
    · intro j hj
      obtain ⟨q, hq, eq⟩ := mem_image.mp (hc j hj)
      exact mem_image.mpr ⟨q.swap, (mem_flip _ _).mpr hq, eq⟩
    · intro i hi
      obtain ⟨q, hq, eq⟩ := mem_image.mp (hr i hi)
      exact mem_image.mpr ⟨q.swap, (mem_flip _ _).mpr hq, eq⟩
  · intro u v
    rw [flipGrid, filter_map, card_map, ← hs.2 v u]
    congr 1
    ext p
    simp [and_comm]

private theorem flip_valid_one {r c} {S : Grid r c} {R : Gap r} {C : Gap c}
    (h : Valid S R C) : Valid (flipGrid S) C R := by
  intro p
  rcases h p.swap with ⟨hem, hd⟩ | ⟨q, hq, he⟩
  · refine Or.inl ⟨fun hp => hem ((mem_flip _ _).mp hp), ?_⟩
    simpa [door, or_comm, or_left_comm, or_assoc] using hd
  · refine Or.inr ⟨q.swap, ?_, ?_⟩
    · simpa [rankAdj, or_comm] using hq
    · simpa only [mem_flip, Prod.swap_swap] using he

private theorem flip_valid {r c} (S : Grid r c) (R : Gap r) (C : Gap c) :
    Valid (flipGrid S) C R ↔ Valid S R C := by
  have twice : flipGrid (flipGrid S) = S := by ext x; simp only [mem_flip, Prod.swap_swap]
  exact ⟨fun h => twice ▸ flip_valid_one h, flip_valid_one⟩

private def shapeFlag {r c : ℕ} (S : Grid (r + 6) (c + 6)) (R : Gap (r + 6)) (C : Gap (c + 6)) : ℚ :=
  if BoundaryGap R ∧ BoundaryGap C ∧ Valid S R C then 1 else 0

private theorem flip_flag {r c} (S : Grid (r + 6) (c + 6)) (R : Gap (r + 6)) (C : Gap (c + 6)) :
    shapeFlag (flipGrid S) C R = shapeFlag S R C := by
  simp [shapeFlag, flip_valid, and_left_comm]

private theorem combine_axes {r c n : ℕ} (hn : 12 ≤ n)
    (f : Gap (r + 6) → Gap (c + 6) → ℚ)
    (hR : ∀ C, OptionalAxis r (fun R => f R C))
    (hC : ∀ R, OptionalAxis c (f R)) :
    (∑ R, ∑ C, f R C * (basis (r + 6) R.card).eval (n : ℚ) * (basis (c + 6) C.card).eval (n : ℚ)) =
      ∑ R, ∑ C, f R C * (embedWeight n (r + 6) R.card : ℚ) * (embedWeight n (c + 6) C.card : ℚ) := by
  let br (R : Gap (r + 6)) := (basis (r + 6) R.card).eval (n : ℚ)
  let bc (C : Gap (c + 6)) := (basis (c + 6) C.card).eval (n : ℚ)
  let wr (R : Gap (r + 6)) := (embedWeight n (r + 6) R.card : ℚ)
  let wc (C : Gap (c + 6)) := (embedWeight n (c + 6) C.card : ℚ)
  change (∑ R, ∑ C, f R C * br R * bc C) = ∑ R, ∑ C, f R C * wr R * wc C
  calc
    _ = ∑ C, (∑ R, f R C * br R) * bc C := by simp only [sum_mul]; rw [sum_comm]
    _ = ∑ C, (∑ R, f R C * wr R) * bc C := by
      apply sum_congr rfl
      intro C _
      rw [show (∑ R, f R C * br R) = ∑ R, f R C * wr R from axis_sum n r _ hn (hR C)]
    _ = ∑ R, (∑ C, f R C * bc C) * wr R := by
      simp only [sum_mul]
      rw [sum_comm]
      simp only [mul_right_comm]
    _ = ∑ R, (∑ C, f R C * wc C) * wr R := by
      apply sum_congr rfl
      intro R _
      rw [show (∑ C, f R C * bc C) = ∑ C, f R C * wc C from axis_sum n c _ hn (hC R)]
    _ = _ := by simp only [sum_mul, mul_right_comm]

private theorem poly_eval_12 (n : ℕ) (hn : 12 ≤ n) :
    rankPolynomial.eval (n : ℚ) = patternCount n := by
  simp only [rankPolynomial, patternCount, eval_finsetSum, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_mul, Nat.cast_zero]
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro c _
  split <;> rename_i h
  · simp only [eval_finsetSum]
    apply sum_congr rfl; intro S hs
    have hrow : ∀ C, OptionalAxis r.val (fun R => shapeFlag S R C) :=
      fun C => row_optional (by omega) S hs C
    have hcol : ∀ R, OptionalAxis c.val (shapeFlag S R) := by
      intro R
      have h' := row_optional (by omega : c.val ≤ 8) (flipGrid S) (flip_shape hs) R
      have hfun : (fun G => permitted (flipGrid S) G R) = shapeFlag S R := by
        funext G
        simp [shapeFlag, permitted, flip_valid, and_left_comm]
      rwa [hfun] at h'
    have both := combine_axes hn (shapeFlag S) hrow hcol
    simpa only [shapeFlag, ite_mul, one_mul, zero_mul, apply_ite (Polynomial.eval (n : ℚ)),
      eval_mul, eval_zero] using both
  · simp

private theorem quartic_coefficients (P : ℚ[X]) (hd : P.natDegree ≤ 4) : ∀ x : ℚ,
    P.eval x = P.coeff 4 * x ^ 4 + P.coeff 3 * x ^ 3 + P.coeff 2 * x ^ 2 +
      P.coeff 1 * x + P.coeff 0 := by
  intro x
  rw [Polynomial.eval_eq_sum_range' (n := 5) (by omega)]
  simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
  ring

end A146123H1

open A146123H1 in
theorem OMA.solution : OMA.R_oeis_a146123_R1.H1 := by
  let P := rankPolynomial
  refine ⟨P.coeff 4, P.coeff 3, P.coeff 2, P.coeff 1, P.coeff 0, ?_⟩
  intro n hn
  have ha := quartic_coefficients P poly_quartic (n : ℚ)
  change rankPolynomial.eval (n : ℚ) = _ at ha
  rw [poly_eval_12 n hn, ← a_eq_patternCount n (by omega),
    SquareWindows.source_admissible_count hn] at ha
  exact ha
