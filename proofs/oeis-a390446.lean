import OMAStatements.S_oeis_a390446

/-!
A sequence of length k+1 with start m and successive gaps has first sums
of total weight 2*k*m plus a partition into odd parts less than 2*k.
For m = 1, adjoining the odd part 2*k-1 gives the odd partitions of one
less than the original weight. For m ≥ 2, two extra odd parts record k
and m. Varying the larger of these parts gives arbitrarily many images
per input once k and the multiplicity of 1 are sufficiently large.
-/

namespace Proof_S_oeis_a390446

open Multiset
open OMA.S_oeis_a390446

private abbrev OddPart (n : ℕ) := ↥(Nat.Partition.odds n)

private theorem odd_mem {n : ℕ} (p : OddPart n) {i : ℕ} (hi : i ∈ p.val.parts) :
    Odd i := by
  have hp := p.property
  simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
    Finset.mem_univ, true_and] at hp
  exact Nat.not_even_iff_odd.mp (hp i hi)

private def mkOdd {n : ℕ} (s : Multiset ℕ) (hs : s.sum = n)
    (h : ∀ i ∈ s, Odd i) : OddPart n :=
  ⟨⟨s, fun hi => by have := Nat.odd_iff.mp (h _ hi); omega, hs⟩, by
    simpa [Nat.Partition.odds, Nat.Partition.restricted, Nat.not_even_iff_odd] using h⟩

private theorem odd_card (n : ℕ) : Nat.card (OddPart n) = distinctParts n := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.Partition.card_odds_eq_card_distincts]
  rfl

private def walk (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | d :: ds => m :: walk (m + d) ds

private theorem walk_head (m : ℕ) (ds : List ℕ) :
    ∃ tail : List ℕ, walk m ds = m :: tail := by
  cases ds <;> exact ⟨_, rfl⟩

private theorem walk_le (m : ℕ) (ds : List ℕ) : ∀ x ∈ walk m ds, m ≤ x := by
  induction ds generalizing m with
  | nil => simp [walk]
  | cons d ds ih =>
    intro x hx
    simp only [walk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · exact (Nat.le_add_right m d).trans (ih _ _ hx)

private theorem walk_sorted (m : ℕ) (ds : List ℕ) : (walk m ds).Pairwise (· ≤ ·) := by
  induction ds generalizing m with
  | nil => simp [walk]
  | cons d ds ih =>
    exact List.pairwise_cons.mpr
      ⟨fun x hx => (Nat.le_add_right m d).trans (walk_le _ _ x hx), ih _⟩

private theorem exists_walk (m : ℕ) (s : List ℕ) (hs : (m :: s).Pairwise (· ≤ ·)) :
    ∃ ds, walk m ds = m :: s := by
  induction s generalizing m with
  | nil => exact ⟨[], rfl⟩
  | cons b s ih =>
    have hm := (List.pairwise_cons.mp hs).1 b (by simp)
    obtain ⟨ds, hd⟩ := ih b (List.pairwise_cons.mp hs).2
    exact ⟨(b - m) :: ds, by simp [walk, Nat.add_sub_of_le hm, hd]⟩

private def hits (m : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => (2 * m + d) :: hits (m + d) ds

private theorem walk_hits (m : ℕ) (ds : List ℕ) :
    List.zipWith (· + ·) (walk m ds) (walk m ds).tail = hits m ds := by
  induction ds generalizing m with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨tl, ht⟩ := walk_head (m + d) ds
    have he : m + (m + d) = 2 * m + d := by omega
    simpa [walk, hits, ht, he] using ih (m + d)

private theorem hits_le (m : ℕ) (ds : List ℕ) : ∀ x ∈ hits m ds, 2 * m ≤ x := by
  induction ds generalizing m with
  | nil => simp [hits]
  | cons d ds ih =>
    intro x hx
    simp only [hits, List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · have := ih (m + d) x hx
      omega

private theorem hits_sorted (m : ℕ) (ds : List ℕ) : (hits m ds).Pairwise (· ≤ ·) := by
  induction ds generalizing m with
  | nil => simp [hits]
  | cons d ds ih =>
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih _⟩
    have := hits_le (m + d) ds x hx
    omega

private theorem hits_inj (m : ℕ) (xs ys : List ℕ) (h : hits m xs = hits m ys) :
    xs = ys := by
  induction xs generalizing m ys with
  | nil => cases ys <;> simp_all [hits]
  | cons x xs ih =>
    cases ys with
    | nil => simp [hits] at h
    | cons y ys =>
      simp only [hits, List.cons.injEq, add_right_inj] at h
      obtain ⟨hy, h⟩ := h
      subst y
      rw [ih _ _ h]

/-- A gap with r gaps after it contributes 2*r+1 per unit to the total. -/
private def gapParts : List ℕ → Multiset ℕ
  | [] => 0
  | d :: ds => Multiset.replicate d (2 * ds.length + 1) + gapParts ds

private theorem gap_mem (ds : List ℕ) (i : ℕ) (hi : i ∈ gapParts ds) :
    Odd i ∧ i < 2 * ds.length := by
  induction ds with
  | nil => simp [gapParts] at hi
  | cons d ds ih =>
    simp only [gapParts, Multiset.mem_add, Multiset.mem_replicate] at hi
    rcases hi with ⟨_, rfl⟩ | hi
    · exact ⟨⟨ds.length, by omega⟩, by simp; omega⟩
    · exact ⟨(ih hi).1, by simp; have := (ih hi).2; omega⟩

private theorem gap_count_top (d : ℕ) (ds : List ℕ) :
    (gapParts (d :: ds)).count (2 * ds.length + 1) = d := by
  have hz : (gapParts ds).count (2 * ds.length + 1) = 0 :=
    Multiset.count_eq_zero_of_notMem fun hm => by have := (gap_mem ds _ hm).2; omega
  simp [gapParts, hz]

private theorem gap_inj (xs ys : List ℕ) (hl : xs.length = ys.length)
    (h : gapParts xs = gapParts ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hl.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      have hc := congrArg (Multiset.count (2 * xs.length + 1)) h
      rw [gap_count_top, hl, gap_count_top] at hc
      subst y
      simp only [gapParts, hl, add_right_inj] at h
      rw [ih _ hl h]

private theorem gap_exists (k : ℕ) (s : Multiset ℕ)
    (hs : ∀ i ∈ s, Odd i ∧ i < 2 * k) :
    ∃ ds : List ℕ, ds.length = k ∧ gapParts ds = s := by
  induction k generalizing s with
  | zero =>
    have hz : s = 0 := Multiset.eq_zero_of_forall_notMem fun i hi => by
      have := (hs i hi).2
      omega
    exact ⟨[], rfl, hz.symm⟩
  | succ k ih =>
    let top := 2 * k + 1
    let s' := s.filter (· ≠ top)
    have hs' : ∀ i ∈ s', Odd i ∧ i < 2 * k := by
      intro i hi
      have h := Multiset.mem_filter.mp hi
      have hh := hs i h.1
      have := Nat.odd_iff.mp hh.1
      exact ⟨hh.1, by dsimp [top] at h; omega⟩
    obtain ⟨ds, hl, hd⟩ := ih s' hs'
    refine ⟨s.count top :: ds, by simpa using hl, ?_⟩
    rw [gapParts, hl, hd]
    change Multiset.replicate (s.count top) top + s' = s
    ext i
    by_cases he : i = top <;> simp [s', Multiset.count_replicate, he, eq_comm]

private theorem hits_sum (m : ℕ) (ds : List ℕ) :
    (hits m ds).sum = (gapParts ds).sum + 2 * ds.length * m := by
  induction ds generalizing m with
  | nil => simp [hits, gapParts]
  | cons d ds ih =>
    simp [hits, gapParts, ih, Multiset.sum_replicate]
    ring

private structure Datum (n : ℕ) where
  k : ℕ
  m : ℕ
  parts : Multiset ℕ
  hk : 0 < k
  hm : 0 < m
  hparts : ∀ i ∈ parts, Odd i ∧ i < 2 * k
  mass : parts.sum + 2 * k * m = n

private abbrev First (n : ℕ) := {p : Nat.Partition n // IsFirstSums p.parts}

private def firstOfGaps {n m : ℕ} (ds : List ℕ) (hm : 0 < m)
    (hw : (gapParts ds).sum + 2 * ds.length * m = n) : First n :=
  ⟨⟨↑(hits m ds), by
      intro i hi
      have := hits_le m ds i (Multiset.mem_coe.mp hi)
      omega,
    by rw [Multiset.sum_coe, hits_sum, hw]⟩, by
    refine ⟨walk m ds, ?_, walk_sorted _ _, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := walk_head m ds
      simp [ht]
    · exact fun i hi => hm.trans_le (walk_le _ _ _ hi)
    · rw [walk_hits]⟩

private noncomputable def firstOfDatum {n : ℕ} (p : Datum n) : First n :=
  firstOfGaps (Classical.choose (gap_exists _ _ p.hparts)) p.hm (by
    obtain ⟨hl, hp⟩ := Classical.choose_spec (gap_exists _ _ p.hparts)
    rw [hl, hp, p.mass])

private theorem firstOfDatum_surj {n : ℕ} (hn : 0 < n) :
    Function.Surjective (@firstOfDatum n) := by
  intro p
  obtain ⟨s, hs, hsorted, hpos, he⟩ := p.property
  cases s with
  | nil => contradiction
  | cons m s =>
    obtain ⟨ds, hd⟩ := exists_walk m s hsorted
    rw [← hd, walk_hits] at he
    have hw : (gapParts ds).sum + 2 * ds.length * m = n := by
      simpa [Multiset.sum_coe, hits_sum, p.val.parts_sum] using congrArg Multiset.sum he
    have hlen : 0 < ds.length := by
      cases ds <;> simp_all [gapParts]
    let d : Datum n := ⟨ds.length, m, gapParts ds, hlen, hpos _ (by simp), gap_mem ds, hw⟩
    obtain ⟨hl, hp⟩ := Classical.choose_spec (gap_exists _ _ d.hparts)
    have hd' : Classical.choose (gap_exists _ _ d.hparts) = ds := gap_inj _ _ hl hp
    refine ⟨d, Subtype.ext (Nat.Partition.ext ?_)⟩
    change (↑(hits d.m (Classical.choose (gap_exists _ _ d.hparts))) : Multiset ℕ) = p.val.parts
    rwa [hd']


private theorem card_split {α : Type} [Finite α] (p : α → Prop) :
    Nat.card α = Nat.card {x // p x} + Nat.card {x // ¬p x} := by
  classical
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl p)).symm

private theorem card_subtype_le {α : Type} [Finite α] (p : α → Prop) :
    Nat.card {x // p x} ≤ Nat.card α :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

private noncomputable abbrev Q (n : ℕ) := Nat.card (OddPart n)

private theorem repeat_le_of_count {s : Multiset ℕ} {i r : ℕ} (h : r ≤ s.count i) :
    Multiset.replicate r i ≤ s := by
  refine Multiset.le_iff_count.mpr fun j => ?_
  by_cases hj : i = j
  · simpa [hj] using h
  · simp [Multiset.count_replicate, hj]

private theorem count_le_weight {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    p.parts.count i ≤ n := by
  by_cases hi : i ∈ p.parts
  · obtain ⟨t, ht⟩ := exists_add_of_le (repeat_le_of_count (s := p.parts) (i := i) le_rfl)
    have h := congrArg Multiset.sum ht
    have hs : n = p.parts.count i * i + t.sum := by
      simpa [p.parts_sum, Multiset.sum_replicate] using h
    have hi1 : 1 ≤ i := p.parts_pos hi
    have hmul := Nat.mul_le_mul_left (p.parts.count i) hi1
    omega
  · rw [Multiset.count_eq_zero_of_notMem hi]
    exact Nat.zero_le _

private def rankValue {n : ℕ} (p : OddPart n) (i : ℕ) : ℕ :=
  ((p.val.parts.toFinset.sort (· ≤ ·))[i]?).getD 0

private theorem rank_mem {n i : ℕ} {p : OddPart n} (h : rankValue p i ≠ 0) :
    rankValue p i ∈ p.val.parts := by
  classical
  unfold rankValue at *
  cases hx : (p.val.parts.toFinset.sort (· ≤ ·))[i]? with
  | none => simp [hx] at h
  | some x =>
    have hh : x ∈ p.val.parts.toFinset.sort (· ≤ ·) := List.mem_iff_getElem?.mpr ⟨i, hx⟩
    simpa [hx] using hh

private theorem rank_bound {n : ℕ} (p : OddPart n) (i : ℕ) : rankValue p i ≤ n := by
  by_cases h : rankValue p i = 0
  · simp [h]
  · exact p.val.le_of_mem_parts (rank_mem h)

private abbrev Small (D n : ℕ) := {p : OddPart n // p.val.parts.toFinset.card ≤ D}

private def smallCode {D n : ℕ} (p : Small D n) (i : Fin D) :
    Fin (n + 1) × Fin (n + 1) :=
  (⟨rankValue p.val i, Nat.lt_succ_of_le (rank_bound _ _)⟩,
   ⟨p.val.val.parts.count (rankValue p.val i), Nat.lt_succ_of_le (count_le_weight _ _)⟩)

private theorem smallCode_order {D n : ℕ} {p q : Small D n}
    (h : smallCode p = smallCode q) : p.val.val.parts ≤ q.val.val.parts := by
  apply Multiset.le_iff_count.mpr
  intro x
  by_cases hx : x ∈ p.val.val.parts
  · have hxs : x ∈ p.val.val.parts.toFinset.sort (· ≤ ·) := by simpa using hx
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hxs
    have hir : i < D := (hi.trans_le (by simpa using p.property))
    have hxv : rankValue p.val i = x := by
      change ((p.val.val.parts.toFinset.sort (· ≤ ·))[i]?).getD 0 = x
      rw [List.getElem?_eq_getElem hi, Option.getD_some, he]
    have hpair := congrFun h ⟨i, hir⟩
    have hv := congrArg (fun t : Fin (n + 1) × Fin (n + 1) => t.1.val) hpair
    have hc := congrArg (fun t : Fin (n + 1) × Fin (n + 1) => t.2.val) hpair
    change rankValue p.val i = rankValue q.val i at hv
    change p.val.val.parts.count (rankValue p.val i) =
      q.val.val.parts.count (rankValue q.val i) at hc
    rw [← hv, hxv] at hc
    exact hc.le
  · simp [Multiset.count_eq_zero_of_notMem hx]

private theorem small_card_le (D n : ℕ) : Nat.card (Small D n) ≤ (n + 1) ^ (2 * D) := by
  have h := Nat.card_le_card_of_injective (smallCode (D := D) (n := n)) (by
    intro p q hpq
    exact Subtype.ext (Subtype.ext (Nat.Partition.ext
      (le_antisymm (smallCode_order hpq) (smallCode_order hpq.symm)))))
  simpa [Nat.card_fun, Nat.card_prod, Nat.card_fin, pow_mul, pow_two] using h

private def repeatedParts {d r : ℕ} (f : Fin d → Fin (r + 1)) : Multiset ℕ :=
  ∑ i : Fin d, Multiset.replicate (f i).val (2 * i.val + 3)

private theorem repeatedParts_sum {d r : ℕ} (f : Fin d → Fin (r + 1)) :
    (repeatedParts f).sum ≤ (d * (2 * d + 3)) * r := by
  change Multiset.sumAddMonoidHom (repeatedParts f) ≤ _
  rw [repeatedParts, map_sum]
  calc
    _ ≤ ∑ _i : Fin d, r * (2 * d + 3) := by
      apply Finset.sum_le_sum
      intro i _
      change (Multiset.replicate (f i).val (2 * i.val + 3)).sum ≤ _
      rw [Multiset.sum_replicate, nsmul_eq_mul]
      exact Nat.mul_le_mul (Nat.le_of_lt_succ (f i).isLt) (by have := i.isLt; omega)
    _ = _ := by simp; ring

private def repeatedOdd {d r n : ℕ} (hn : d * (2 * d + 3) * r ≤ n)
    (f : Fin d → Fin (r + 1)) : OddPart n :=
  mkOdd (Multiset.replicate (n - (repeatedParts f).sum) 1 + repeatedParts f) (by
    have hh := (repeatedParts_sum f).trans hn
    simp [Multiset.sum_replicate, Nat.sub_add_cancel hh]) (by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · have h1 : x = 1 := (Multiset.mem_replicate.mp hx).2
        subst x
        decide
      · obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp hx
        have he := (Multiset.mem_replicate.mp hi).2
        exact ⟨i.val + 1, by omega⟩)

private theorem repeatedOdd_count {d r n : ℕ} (hn : d * (2 * d + 3) * r ≤ n)
    (f : Fin d → Fin (r + 1)) (i : Fin d) :
    (repeatedOdd hn f).val.parts.count (2 * i.val + 3) = (f i).val := by
  change (Multiset.replicate (n - (repeatedParts f).sum) 1 + repeatedParts f).count
    (2 * i.val + 3) = _
  rw [Multiset.count_add, Multiset.count_replicate, if_neg (by omega), zero_add]
  change Multiset.countAddMonoidHom (2 * i.val + 3) (repeatedParts f) = _
  rw [repeatedParts, map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    change (Multiset.replicate (f j).val (2 * j.val + 3)).count (2 * i.val + 3) = 0
    rw [Multiset.count_replicate, if_neg]
    intro h
    exact hj (Fin.ext (by omega))
  · simp

private theorem repeatedOdd_injective {d r n : ℕ} (hn : d * (2 * d + 3) * r ≤ n) :
    Function.Injective (repeatedOdd hn) := by
  intro f g h
  funext i
  apply Fin.ext
  simpa only [repeatedOdd_count] using
    congrArg (fun p : OddPart n => p.val.parts.count (2 * i.val + 3)) h

/-- Arbitrarily many independent odd multiplicities give superpolynomial growth. -/
private theorem poly_small (D M : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, M * (n + 1) ^ D ≤ Q n := by
  let d := D + 1
  let C := d * (2 * d + 3)
  have hC : 0 < C := Nat.mul_pos (by dsimp [d]; omega) (by omega)
  refine ⟨M * C ^ D * C, fun n hn => ?_⟩
  let r := n / C
  have hr : C * r ≤ n := Nat.mul_div_le _ _
  have hq := Nat.card_le_card_of_injective (repeatedOdd (d := d) (r := r) hr)
    (repeatedOdd_injective hr)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin] at hq
  have hstep : M * C ^ D ≤ r := (Nat.le_div_iff_mul_le hC).mpr hn
  have hn1 : n + 1 ≤ C * (r + 1) := Nat.lt_mul_div_succ _ hC
  calc
    M * (n + 1) ^ D ≤ M * (C * (r + 1)) ^ D :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn1 _)
    _ = (M * C ^ D) * (r + 1) ^ D := by rw [mul_pow, mul_assoc]
    _ ≤ (r + 1) * (r + 1) ^ D := Nat.mul_le_mul_right _ (hstep.trans (Nat.le_succ _))
    _ = (r + 1) ^ d := by simp [d, pow_succ, mul_comm]
    _ ≤ Q n := hq


private abbrev Few (B n : ℕ) := {p : OddPart n // p.val.parts.count 1 < B}

private theorem erase_weight {n : ℕ} (p : OddPart n) {x : ℕ} (hx : x ∈ p.val.parts) :
    x + (p.val.parts.erase x).sum = n := by
  simpa [p.val.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase hx)

private def swapOnes {n : ℕ} (p : OddPart n) (x : ℕ) (hx : x ∈ p.val.parts) : OddPart n :=
  mkOdd (Multiset.replicate x 1 + p.val.parts.erase x) (by
    simpa [Multiset.sum_replicate] using erase_weight p hx) (by
    intro y hy
    rcases Multiset.mem_add.mp hy with hy | hy
    · rcases (Multiset.mem_replicate.mp hy).2 with rfl
      decide
    · exact odd_mem p (Multiset.erase_subset _ _ hy))

private theorem swapOnes_count {n : ℕ} (p : OddPart n) (x : ℕ) (hx : x ∈ p.val.parts) :
    (swapOnes p x hx).val.parts.count 1 =
      p.val.parts.count 1 + (if x = 1 then 0 else x) := by
  have hc := congrArg (Multiset.count 1) (Multiset.cons_erase hx)
  change (Multiset.replicate x 1 + p.val.parts.erase x).count 1 = _
  rw [Multiset.count_add, Multiset.count_replicate, if_pos rfl]
  by_cases he : x = 1 <;> simp [he, eq_comm] at hc ⊢ <;> omega

private theorem swapOnes_recover {n : ℕ} {p q : OddPart n} {x y : ℕ}
    {hx : x ∈ p.val.parts} {hy : y ∈ q.val.parts} (h1 : p.val.parts.count 1 = q.val.parts.count 1)
    (he : swapOnes p x hx = swapOnes q y hy) : p = q ∧ x = y := by
  have hc := congrArg (fun p : OddPart n => p.val.parts.count 1) he
  rw [swapOnes_count, swapOnes_count, h1, add_right_inj] at hc
  have hxp := p.val.parts_pos hx
  have hyp := q.val.parts_pos hy
  have hxy : x = y := by
    by_cases h2 : x = 1 <;> by_cases h3 : y = 1 <;> simp_all
  subst y
  have hp := congrArg (fun p : OddPart n => p.val.parts) he
  change Multiset.replicate x 1 + p.val.parts.erase x =
    Multiset.replicate x 1 + q.val.parts.erase x at hp
  exact ⟨Subtype.ext (Nat.Partition.ext (by
    rw [← Multiset.cons_erase hx, ← Multiset.cons_erase hy, add_left_cancel hp])), rfl⟩

private abbrev ManyFew (B K n : ℕ) :=
  {p : Few B n // K ≤ p.val.val.parts.toFinset.card}

private def picked {B K n : ℕ} (p : ManyFew B K n) (i : Fin K) : ℕ :=
  p.val.val.val.parts.toFinset.orderEmbOfFin rfl (Fin.castLE p.property i)

private theorem picked_mem {B K n : ℕ} (p : ManyFew B K n) (i : Fin K) :
    picked p i ∈ p.val.val.val.parts :=
  Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ rfl _)

private theorem manyFew_card (B K n : ℕ) : K * Nat.card (ManyFew B K n) ≤ (B + 1) * Q n := by
  let f : Fin K × ManyFew B K n → Fin (B + 1) × OddPart n := fun (i, p) =>
    (⟨p.val.val.val.parts.count 1, p.val.property.trans (Nat.lt_succ_self B)⟩,
      swapOnes p.val.val (picked p i) (picked_mem p i))
  have hf : Function.Injective f := by
    rintro ⟨i, p⟩ ⟨j, q⟩ he
    have h1 := congrArg (fun z : Fin (B + 1) × OddPart n => z.1.val) he
    have hs := congrArg Prod.snd he
    obtain ⟨hp, hj⟩ := swapOnes_recover (hx := picked_mem p i) (hy := picked_mem q j) h1 hs
    have hpq : p = q := Subtype.ext (Subtype.ext hp)
    subst q
    have hij : i = j := Fin.castLE_injective _
      ((p.val.val.val.parts.toFinset.orderEmbOfFin rfl).injective hj)
    subst j
    rfl
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hf

/-- Partitions with bounded multiplicity of 1 have vanishing relative cardinality. -/
private theorem few_small (B M : ℕ) : ∃ N : ℕ, ∀ n ≥ N, M * Nat.card (Few B n) ≤ Q n := by
  let K := 2 * M * (B + 1)
  obtain ⟨N, hN⟩ := poly_small (2 * K) (2 * M)
  refine ⟨N, fun n hn => ?_⟩
  let P (p : Few B n) := K ≤ p.val.val.parts.toFinset.card
  rw [card_split P]
  have hlarge : 2 * M * Nat.card (ManyFew B K n) ≤ Q n := by
    have h := manyFew_card B K n
    have hh : (B + 1) * (2 * M * Nat.card (ManyFew B K n)) ≤ (B + 1) * Q n := by
      convert h using 1
      dsimp [K]
      ring
    exact Nat.le_of_mul_le_mul_left hh (Nat.succ_pos _)
  let f : {p : Few B n // ¬ P p} → Small K n := fun p =>
    ⟨p.val.val, Nat.le_of_lt (Nat.lt_of_not_ge p.property)⟩
  have hsmall := (Nat.card_le_card_of_injective f (by
    intro p q hpq
    exact Subtype.ext (Subtype.ext (congrArg (fun r : Small K n => r.val) hpq)))).trans (small_card_le K n)
  have hsmall' := (Nat.mul_le_mul_left (2 * M) hsmall).trans (hN n hn)
  change 2 * M * Nat.card {p : Few B n // P p} ≤ Q n at hlarge
  rw [Nat.mul_add]
  exact (by
    rw [Nat.mul_assoc] at hlarge hsmall'
    omega)

private theorem cons_max_eq {x y : ℕ} {s t : Multiset ℕ}
    (hx : ∀ j ∈ s, j ≤ x) (hy : ∀ j ∈ t, j ≤ y)
    (h : x ::ₘ s = y ::ₘ t) : x = y := by
  have xmem : x ∈ y ::ₘ t := h ▸ Multiset.mem_cons_self x s
  have ymem : y ∈ x ::ₘ s := h.symm ▸ Multiset.mem_cons_self y t
  apply le_antisymm
  · rcases Multiset.mem_cons.mp xmem with he | he
    · exact he.le
    · exact hy _ he
  · rcases Multiset.mem_cons.mp ymem with he | he
    · exact he.le
    · exact hx _ he

private abbrev Base (n : ℕ) := {d : Datum n // d.m = 1}
private abbrev Extra (n : ℕ) := {d : Datum n // 2 ≤ d.m}

private def baseOut {n : ℕ} (p : Base n) : OddPart (n - 1) :=
  mkOdd ((2 * p.val.k - 1) ::ₘ p.val.parts) (by
    have hw := p.val.mass
    rw [p.property, mul_one] at hw
    have hk := p.val.hk
    simp only [Multiset.sum_cons]
    omega) (by
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · have hk := p.val.hk
      exact Nat.odd_iff.mpr (by omega)
    · exact (p.val.hparts _ hx).1)

private theorem baseOut_inj {n : ℕ} : Function.Injective (@baseOut n) := by
  intro p q he
  have he' := congrArg (fun r : OddPart (n - 1) => r.val.parts) he
  change (2 * p.val.k - 1) ::ₘ p.val.parts = (2 * q.val.k - 1) ::ₘ q.val.parts at he'
  have h := cons_max_eq (fun i hi => by have := (p.val.hparts i hi).2; omega)
    (fun i hi => by have := (q.val.hparts i hi).2; omega) he'
  have hk : p.val.k = q.val.k := by have := p.val.hk; have := q.val.hk; omega
  rw [hk] at he'
  have hp := (Multiset.cons_inj_right _).mp he'
  have hm : p.val.m = q.val.m := p.property.trans q.property.symm
  apply Subtype.ext
  cases p with | mk p hp1 =>
    cases q with | mk q hq1 =>
      cases p
      cases q
      simp_all

private theorem baseOut_surj {n : ℕ} (hn : 2 ≤ n) : Function.Surjective (@baseOut n) := by
  intro p
  have hs : p.val.parts.toFinset.Nonempty := by
    by_contra h
    have hz : p.val.parts = 0 := Multiset.eq_zero_of_forall_notMem fun i hi => h ⟨i, by simpa using hi⟩
    have hw := p.val.parts_sum
    simp [hz] at hw
    omega
  let L := p.val.parts.toFinset.max' hs
  have hL : L ∈ p.val.parts := Multiset.mem_toFinset.mp (Finset.max'_mem _ _)
  have hLo := Nat.odd_iff.mp (odd_mem p hL)
  let k := L / 2 + 1
  have hk : 2 * k - 1 = L := by dsimp [k]; omega
  let r := p.val.parts.erase L
  have hp : ∀ x ∈ r, Odd x ∧ x < 2 * k := by
    intro x hx
    have hx' := Multiset.erase_subset _ _ hx
    have hmax : x ≤ L := Finset.le_max' _ _ (Multiset.mem_toFinset.mpr hx')
    exact ⟨odd_mem p hx', by omega⟩
  have hw : r.sum + 2 * k * 1 = n := by
    have h := erase_weight p hL
    change L + r.sum = n - 1 at h
    simp only [mul_one]
    omega
  refine ⟨⟨⟨k, 1, r, by dsimp [k]; omega, by decide, hp, hw⟩, rfl⟩,
    Subtype.ext (Nat.Partition.ext ?_)⟩
  change (2 * k - 1) ::ₘ r = p.val.parts
  rw [hk, Multiset.cons_erase hL]

private theorem base_first_inj {n : ℕ} :
    Function.Injective (fun p : Base n => firstOfDatum p.val) := by
  intro p q h
  let xs := Classical.choose (gap_exists _ _ p.val.hparts)
  let ys := Classical.choose (gap_exists _ _ q.val.hparts)
  have hx : xs.length = p.val.k ∧ gapParts xs = p.val.parts :=
    Classical.choose_spec (gap_exists _ _ p.val.hparts)
  have hy : ys.length = q.val.k ∧ gapParts ys = q.val.parts :=
    Classical.choose_spec (gap_exists _ _ q.val.hparts)
  have he : (↑(hits 1 xs) : Multiset ℕ) = ↑(hits 1 ys) := by
    have he' := congrArg (fun r : First n => r.val.parts) h
    change (↑(hits p.val.m xs) : Multiset ℕ) = ↑(hits q.val.m ys) at he'
    simpa only [p.property, q.property] using he'
  have hxy := hits_inj 1 xs ys <| List.Perm.eq_of_pairwise' (hits_sorted _ _) (hits_sorted _ _)
    (Multiset.coe_eq_coe.mp he)
  have h1 : p.val.k = q.val.k := hx.1.symm.trans ((congrArg List.length hxy).trans hy.1)
  have h2 : p.val.parts = q.val.parts := hx.2.symm.trans ((congrArg gapParts hxy).trans hy.2)
  apply baseOut_inj
  apply Subtype.ext
  apply Nat.Partition.ext
  change (2 * p.val.k - 1) ::ₘ p.val.parts = (2 * q.val.k - 1) ::ₘ q.val.parts
  rw [h1, h2]


private def top {n : ℕ} (p : Extra n) : ℕ := 2 * p.val.k - 1

private def marker {n : ℕ} (p : Extra n) (j : ℕ) : ℕ :=
  2 * (p.val.k * (p.val.m - 1) + j) + 1

private def trim (s : Multiset ℕ) (j : ℕ) := s - Multiset.replicate (2 * j) 1

private theorem trim_add {s : Multiset ℕ} {j : ℕ} (h : 2 * j ≤ s.count 1) :
    trim s j + Multiset.replicate (2 * j) 1 = s :=
  tsub_add_cancel_of_le (repeat_le_of_count h)

private theorem trim_mem {s : Multiset ℕ} {j x : ℕ} (h : x ∈ trim s j) : x ∈ s :=
  Multiset.subset_of_le (tsub_le_self : trim s j ≤ s) h

private theorem marker_gt {n j : ℕ} (p : Extra n) : top p < marker p j := by
  have hm : 1 ≤ p.val.m - 1 := by have := p.property; omega
  have h := Nat.mul_le_mul_left p.val.k hm
  simp only [mul_one] at h
  unfold top marker
  omega

private theorem marker_weight {n j : ℕ} (p : Extra n) :
    marker p j + top p = 2 * p.val.k * p.val.m + 2 * j := by
  have hm : 1 ≤ p.val.m := p.val.hm
  have hmul : 2 * p.val.k * (p.val.m - 1) + 2 * p.val.k = 2 * p.val.k * p.val.m := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
  have hk := p.val.hk
  unfold top marker
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

/-- The two largest parts encode the length, start, and chosen number of pairs of ones. -/
private def extraOut {n : ℕ} (p : Extra n) (j : ℕ)
    (hj : 2 * j ≤ p.val.parts.count 1) : OddPart n :=
  mkOdd (marker p j ::ₘ top p ::ₘ trim p.val.parts j) (by
    have hs := congrArg Multiset.sum (trim_add hj)
    have hs' : (trim p.val.parts j).sum + 2 * j = p.val.parts.sum := by
      simpa [Multiset.sum_replicate] using hs
    have hm := marker_weight (j := j) p
    have hn := p.val.mass
    simp only [Multiset.sum_cons]
    omega) (by
      intro x hx
      simp only [Multiset.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · unfold marker
        exact Nat.odd_iff.mpr (by omega)
      · unfold top
        have hk := p.val.hk
        exact Nat.odd_iff.mpr (by omega)
      · exact (p.val.hparts _ (trim_mem hx)).1)

private theorem extraOut_recover {n j l : ℕ} {p q : Extra n}
    {hj : 2 * j ≤ p.val.parts.count 1} {hl : 2 * l ≤ q.val.parts.count 1}
    (hj' : j < p.val.k) (hl' : l < q.val.k) (h : extraOut p j hj = extraOut q l hl) :
    p = q ∧ j = l := by
  have he := congrArg (fun r : OddPart n => r.val.parts) h
  change marker p j ::ₘ top p ::ₘ trim p.val.parts j =
    marker q l ::ₘ top q ::ₘ trim q.val.parts l at he
  have htop_p (x : ℕ) (hx : x ∈ trim p.val.parts j) : x ≤ top p := by
    have := (p.val.hparts _ (trim_mem hx)).2
    unfold top
    omega
  have htop_q (x : ℕ) (hx : x ∈ trim q.val.parts l) : x ≤ top q := by
    have := (q.val.hparts _ (trim_mem hx)).2
    unfold top
    omega
  have hmark := cons_max_eq
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hh
      · exact (marker_gt p).le
      · exact (htop_p x hh).trans (marker_gt p).le)
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hh
      · exact (marker_gt q).le
      · exact (htop_q x hh).trans (marker_gt q).le) he
  rw [hmark, Multiset.cons_inj_right] at he
  have htop := cons_max_eq htop_p htop_q he
  rw [htop, Multiset.cons_inj_right] at he
  have hk : p.val.k = q.val.k := by
    unfold top at htop
    have := p.val.hk
    have := q.val.hk
    omega
  have hkl : p.val.k * (p.val.m - 1) + j = q.val.k * (q.val.m - 1) + l := by
    unfold marker at hmark
    omega
  rw [← hk] at hkl hl'
  have hjl := congrArg (· % p.val.k) hkl
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hl'] at hjl
  have hml := congrArg (· / p.val.k) hkl
  simp only [add_comm (_ * _) _, Nat.add_mul_div_left _ _ p.val.hk,
    Nat.div_eq_of_lt hj', Nat.div_eq_of_lt hl', zero_add] at hml
  have hm : p.val.m = q.val.m := by
    have := p.property
    have := q.property
    omega
  subst l
  have hp : p.val.parts = q.val.parts := by
    rw [← trim_add hj, ← trim_add hl, he]
  refine ⟨Subtype.ext ?_, rfl⟩
  cases p with | mk p hp1 =>
    cases q with | mk q hq1 =>
      cases p
      cases q
      simp_all

private def extraDefault {n : ℕ} (p : Extra n) : OddPart n :=
  extraOut p 0 (Nat.zero_le _)

private theorem extraDefault_inj {n : ℕ} : Function.Injective (@extraDefault n) := by
  intro p q hpq
  exact (extraOut_recover p.val.hk q.val.hk hpq).1

private instance baseFinite (n : ℕ) : Finite (Base n) :=
  Finite.of_injective baseOut baseOut_inj

private instance extraFinite (n : ℕ) : Finite (Extra n) :=
  Finite.of_injective extraDefault extraDefault_inj

private def extraOfNotBase {n : ℕ} (p : {d : Datum n // ¬ d.m = 1}) : Extra n :=
  ⟨p.val, by have := p.val.hm; have := p.property; omega⟩

private def datumSplit (n : ℕ) : (Base n ⊕ Extra n) ≃ Datum n := by
  classical
  refine (Equiv.sumCongr (Equiv.refl _) ?_).trans (Equiv.sumCompl (fun d : Datum n => d.m = 1))
  exact ⟨fun p => ⟨p.val, by have := p.property; omega⟩,
    extraOfNotBase, fun _ => rfl, fun _ => rfl⟩

private instance datumFinite (n : ℕ) : Finite (Datum n) :=
  Finite.of_surjective (datumSplit n) (datumSplit n).surjective

private theorem datum_card {n : ℕ} :
    Nat.card (Datum n) = Nat.card (Base n) + Nat.card (Extra n) := by
  rw [← Nat.card_sum]
  exact (Nat.card_congr (datumSplit n)).symm

private abbrev Good (K n : ℕ) :=
  {p : Extra n // K ≤ p.val.k ∧ 2 * K ≤ p.val.parts.count 1}

private theorem good_card (K n : ℕ) : K * Nat.card (Good K n) ≤ Q n := by
  let f : Fin K × Good K n → OddPart n := fun (j, p) =>
    extraOut p.val j ((Nat.mul_le_mul_left 2 (Nat.le_of_lt j.isLt)).trans p.property.2)
  have hf : Function.Injective f := by
    rintro ⟨j, p⟩ ⟨l, q⟩ he
    have hp := j.isLt.trans_le p.property.1
    have hq := l.isLt.trans_le q.property.1
    obtain ⟨hpq, hjl⟩ := extraOut_recover hp hq he
    exact Prod.ext (Fin.ext hjl) (Subtype.ext hpq)
  simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hf

private theorem extraDefault_small {n K : ℕ} (p : Extra n) (hk : p.val.k < K) :
    (extraDefault p).val.parts.toFinset.card ≤ 2 * K + 1 := by
  have ht : (extraDefault p).val.parts.toFinset ⊆
      insert (marker p 0) (Finset.range (2 * K)) := by
    intro x hx
    have hx' := Multiset.mem_toFinset.mp hx
    change x ∈ marker p 0 ::ₘ top p ::ₘ trim p.val.parts 0 at hx'
    simp only [Multiset.mem_cons] at hx'
    rw [Finset.mem_insert, Finset.mem_range]
    rcases hx' with rfl | rfl | hx'
    · exact Or.inl rfl
    · right
      unfold top
      omega
    · have := (p.val.hparts _ (trim_mem hx')).2
      exact Or.inr (by omega)
  exact (Finset.card_le_card ht).trans (by simpa using Finset.card_insert_le _ (Finset.range (2 * K)))

private theorem extraDefault_ones {n K : ℕ} (p : Extra n)
    (hc : p.val.parts.count 1 < 2 * K) :
    (extraDefault p).val.parts.count 1 < 2 * K + 2 := by
  change (marker p 0 ::ₘ top p ::ₘ trim p.val.parts 0).count 1 < _
  have ht : top p ≥ 1 := by unfold top; have := p.val.hk; omega
  have hm := marker_gt (j := 0) p
  have hne : 1 ≠ marker p 0 := by omega
  simp only [Multiset.count_cons, hne, if_false, add_zero]
  have he : trim p.val.parts 0 = p.val.parts := by simp [trim]
  rw [he]
  split <;> omega

private theorem extra_small (M : ℕ) : ∃ N : ℕ, ∀ n ≥ N, M * Nat.card (Extra n) ≤ Q n := by
  let K := 3 * M
  obtain ⟨N₁, hN₁⟩ := poly_small (2 * (2 * K + 1)) K
  obtain ⟨N₂, hN₂⟩ := few_small (2 * K + 2) K
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  let P (p : Extra n) := K ≤ p.val.k ∧ 2 * K ≤ p.val.parts.count 1
  let R (p : {p : Extra n // ¬ P p}) := p.val.val.k < K
  rw [card_split P, card_split R, Nat.mul_add, Nat.mul_add]
  have hg := good_card K n
  change K * Nat.card {p : Extra n // P p} ≤ Q n at hg
  let f : {p : {p : Extra n // ¬ P p} // R p} → Small (2 * K + 1) n := fun p =>
    ⟨extraDefault p.val.val, extraDefault_small p.val.val p.property⟩
  have hs := (Nat.card_le_card_of_injective f (by
    intro p q h
    have he : extraDefault p.val.val = extraDefault q.val.val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (extraDefault_inj he)))).trans (small_card_le _ _)
  have hs' := (Nat.mul_le_mul_left K hs).trans (hN₁ n (le_max_left _ _ |>.trans hn))
  let g : {p : {p : Extra n // ¬ P p} // ¬ R p} → Few (2 * K + 2) n := fun p =>
    ⟨extraDefault p.val.val, extraDefault_ones p.val.val (by
      have hR := p.property
      have hP := p.val.property
      dsimp [P, R] at *
      omega)⟩
  have hf := Nat.card_le_card_of_injective g (by
    intro p q h
    have he : extraDefault p.val.val = extraDefault q.val.val := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (extraDefault_inj he)))
  have hf' := (Nat.mul_le_mul_left K hf).trans (hN₂ n (le_max_right _ _ |>.trans hn))
  dsimp [K] at hg hs' hf'
  rw [Nat.mul_assoc] at hg hs' hf'
  omega


private def shiftOne {n : ℕ} (hn : 1 ≤ n) :
    OddPart (n - 1) ≃ {p : OddPart n // ¬ p.val.parts.count 1 < 1} where
  toFun p := ⟨mkOdd (1 ::ₘ p.val.parts) (by
      simp only [Multiset.sum_cons, p.val.parts_sum]
      omega) (by
      intro x hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · decide
      · exact odd_mem p hx), by
        change ¬ (1 ::ₘ p.val.parts).count 1 < 1
        simp⟩
  invFun p := by
    have h1 : 1 ∈ p.val.val.parts := Multiset.count_pos.mp (Nat.le_of_not_gt p.property)
    exact mkOdd (p.val.val.parts.erase 1) (by have h := erase_weight p.val h1; omega)
      (fun _ hx => odd_mem p.val (Multiset.erase_subset _ _ hx))
  left_inv p := Subtype.ext (Nat.Partition.ext (Multiset.erase_cons_head 1 _))
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Nat.Partition.ext
    change 1 ::ₘ p.val.val.parts.erase 1 = p.val.val.parts
    exact Multiset.cons_erase (Multiset.count_pos.mp (Nat.le_of_not_gt p.property))

private theorem q_split {n : ℕ} (hn : 1 ≤ n) :
    Q n = Q (n - 1) + Nat.card (Few 1 n) := by
  change Nat.card (OddPart n) = Nat.card (OddPart (n - 1)) + Nat.card (Few 1 n)
  rw [card_split (fun p : OddPart n => p.val.parts.count 1 < 1),
    ← Nat.card_congr (shiftOne hn), Nat.add_comm]

private theorem count_first (n : ℕ) : Nat.card (First n) = a n :=
  Nat.card_coe_set_eq {p : Nat.Partition n | IsFirstSums p.parts}

private theorem comparison {n : ℕ} (hn : 2 ≤ n) :
    Q n ≤ a n + Nat.card (Few 1 n) ∧ a n ≤ Q n + Nat.card (Extra n) := by
  have hbase := Nat.card_le_card_of_surjective baseOut (baseOut_surj hn)
  have hfirst := Nat.card_le_card_of_injective _ (base_first_inj (n := n))
  rw [count_first] at hfirst
  have hsurj := Nat.card_le_card_of_surjective firstOfDatum (firstOfDatum_surj (n := n) (by omega))
  rw [count_first, datum_card] at hsurj
  have hu := Nat.card_le_card_of_injective baseOut (baseOut_inj (n := n))
  have hq := q_split (n := n) (by omega)
  change Q (n - 1) ≤ Nat.card (Base n) at hbase
  change Nat.card (Base n) ≤ Q (n - 1) at hu
  omega

private theorem q_pos (n : ℕ) : 0 < Q n := by
  let : Nonempty (OddPart n) := ⟨mkOdd (Multiset.replicate n 1) (by simp [Multiset.sum_replicate])
    (by
      intro x hx
      have h1 : x = 1 := (Multiset.mem_replicate.mp hx).2
      subst x
      decide)⟩
  exact Nat.card_pos

private theorem error_lt {M q e : ℕ} {ε : ℝ} (hε : 0 < ε) (hq : 0 < (q : ℝ))
    (hM : 1 / ε < (M : ℝ)) (he : M * e ≤ q) : (e : ℝ) < ε * (q : ℝ) := by
  have hr : (M : ℝ) * (e : ℝ) ≤ (q : ℝ) := by exact_mod_cast he
  have hprod : 1 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
  have h' : (q : ℝ) < (M : ℝ) * (ε * (q : ℝ)) := by
    simpa only [one_mul, mul_assoc] using mul_lt_mul_of_pos_right hprod hq
  exact lt_of_mul_lt_mul_left (hr.trans_lt h') (by positivity)

private theorem conclusion :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => (distinctParts n : ℝ)) := by
  simp only [← odd_card]
  apply (Asymptotics.isEquivalent_iff_tendsto_one
    (Filter.Eventually.of_forall fun n => by exact_mod_cast (q_pos n).ne')).2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N₁, hN₁⟩ := few_small 1 M
  obtain ⟨N₂, hN₂⟩ := extra_small M
  refine ⟨max 2 (max N₁ N₂), fun n hn => ?_⟩
  have hn₂ : 2 ≤ n := (le_max_left _ _).trans hn
  have hn' : max N₁ N₂ ≤ n := (le_max_right _ _).trans hn
  have hq : (0 : ℝ) < Q n := by exact_mod_cast q_pos n
  have hf := error_lt hε hq hM (hN₁ n ((le_max_left _ _).trans hn'))
  have he := error_lt hε hq hM (hN₂ n ((le_max_right _ _).trans hn'))
  obtain ⟨hl, hu⟩ := comparison hn₂
  have hl' : (Q n : ℝ) ≤ (a n : ℝ) + (Nat.card (Few 1 n) : ℝ) := by exact_mod_cast hl
  have hu' : (a n : ℝ) ≤ (Q n : ℝ) + (Nat.card (Extra n) : ℝ) := by exact_mod_cast hu
  rw [Real.dist_eq, abs_lt]
  change -ε < (a n : ℝ) / (Q n : ℝ) - 1 ∧ (a n : ℝ) / (Q n : ℝ) - 1 < ε
  have hlow := (lt_div_iff₀ hq).mpr (show (1 - ε) * (Q n : ℝ) < (a n : ℝ) by
    rw [sub_mul, one_mul]
    linarith only [hl', hf])
  have hhigh := (div_lt_iff₀ hq).mpr (show (a n : ℝ) < (1 + ε) * (Q n : ℝ) by
    rw [add_mul, one_mul]
    linarith only [hu', he])
  exact ⟨by linarith only [hlow], by linarith only [hhigh]⟩

end Proof_S_oeis_a390446

theorem OMA.solution : type_of% @OMA.S_oeis_a390446.main := by
  exact Proof_S_oeis_a390446.conclusion
