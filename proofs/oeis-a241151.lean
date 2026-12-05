import OMAStatements.S_oeis_a241151
import Mathlib

-- Problem: OEIS A241151: the number of distinct vertex degrees in the integer partition graph of n
--   (A241150) equals the partial sum of the row-wise reading of A097806 through its (n-1)-st term.
-- Credit: own proof (lane fresh). No site proof was adapted.
-- Proof:
-- 1. The neighbours of a partition p are the splits of a part value x >= 2 into x - 1 and 1 (one
--    per distinct value) and, when p has a 1, the merges of that 1 with another part value y (one
--    per distinct value of p.erase 1). So, with s = number of distinct part values >= 2 and
--    j = multiplicity of 1, deg p = s, 2 s or 2 s + 1 for j = 0, 1 or j >= 2.
-- 2. Writing T s = 2 + 3 + ... + (s + 1) (= riordanStart s + s), a partition with these
--    statistics exists iff j + T s <= n (s >= 1) or j = n (s = 0). Hence the set of degrees is
--    {2 t : 1 <= t, T t + 1 <= n} union {2 t + 1 : T t + 2 <= n}.
-- 3. Row r >= 1 of A097806 has its two ones at flattened positions T r - 1 and T r, so the partial
--    sum is 1 + #{r >= 1 : T r + 1 <= n} + #{r >= 1 : T r + 2 <= n}, the same count.

open OMA.S_oeis_a241151

namespace A241151Proof

open Multiset

theorem rawSplit_iff (P Q : Multiset ℕ) :
    rawSplit P Q ↔ ∃ x ∈ P, 2 ≤ x ∧ Q = 1 ::ₘ (x - 1) ::ₘ P.erase x := by
  constructor
  · rintro ⟨k, rest, hP, hQ⟩
    refine ⟨k + 2, by simp [hP], by omega, ?_⟩
    rw [hQ, hP, erase_cons_head]
    simp
  · rintro ⟨x, hx, h2, hQ⟩
    refine ⟨x - 2, P.erase x, ?_, ?_⟩
    · rw [show x - 2 + 2 = x by omega, cons_erase hx]
    · rw [hQ, show x - 2 + 1 = x - 1 by omega]

/-- Split one part `x ≥ 2` of `p` into `x - 1` and `1`. -/
def spl {n : ℕ} (p : Nat.Partition n) (x : ℕ) : Nat.Partition n :=
  if h : x ∈ p.parts ∧ 2 ≤ x then
    { parts := 1 ::ₘ (x - 1) ::ₘ p.parts.erase x
      parts_pos := by
        intro i hi
        simp only [mem_cons] at hi
        rcases hi with rfl | rfl | hi
        · norm_num
        · omega
        · exact p.parts_pos (mem_of_mem_erase hi)
      parts_sum := by
        rw [sum_cons, sum_cons]
        have h1 := p.parts_sum
        have h2 := sum_erase h.1
        omega }
  else p

/-- Merge one part `1` of `p` with another part `y`. -/
def mrg {n : ℕ} (p : Nat.Partition n) (y : ℕ) : Nat.Partition n :=
  if h : 1 ∈ p.parts ∧ y ∈ p.parts.erase 1 then
    { parts := (y + 1) ::ₘ (p.parts.erase 1).erase y
      parts_pos := by
        intro i hi
        simp only [mem_cons] at hi
        rcases hi with rfl | hi
        · omega
        · exact p.parts_pos (mem_of_mem_erase (mem_of_mem_erase hi))
      parts_sum := by
        rw [sum_cons]
        have h1 := p.parts_sum
        have h2 := sum_erase h.1
        have h3 := sum_erase h.2
        omega }
  else p

theorem spl_parts {n : ℕ} (p : Nat.Partition n) (x : ℕ) (hx : x ∈ p.parts) (h2 : 2 ≤ x) :
    (spl p x).parts = 1 ::ₘ (x - 1) ::ₘ p.parts.erase x := by
  rw [spl, dif_pos ⟨hx, h2⟩]

theorem mrg_parts {n : ℕ} (p : Nat.Partition n) (y : ℕ) (h1 : 1 ∈ p.parts) (hy : y ∈ p.parts.erase 1) :
    (mrg p y).parts = (y + 1) ::ₘ (p.parts.erase 1).erase y := by
  rw [mrg, dif_pos ⟨h1, hy⟩]

theorem adj_iff {n : ℕ} (p q : Nat.Partition n) : (partitionGraph n).Adj p q ↔
    (∃ x ∈ p.parts, 2 ≤ x ∧ q = spl p x) ∨ (1 ∈ p.parts ∧ ∃ y ∈ p.parts.erase 1, q = mrg p y) := by
  show rawSplit p.parts q.parts ∨ rawSplit q.parts p.parts ↔ _
  rw [rawSplit_iff, rawSplit_iff]
  apply or_congr
  · constructor
    · rintro ⟨x, hx, h2, hq⟩
      exact ⟨x, hx, h2, Nat.Partition.ext (by rw [spl_parts p x hx h2]; exact hq)⟩
    · rintro ⟨x, hx, h2, rfl⟩
      exact ⟨x, hx, h2, spl_parts p x hx h2⟩
  · constructor
    · rintro ⟨x, hx, h2, hp⟩
      have h1 : 1 ∈ p.parts := by rw [hp]; simp
      have he1 : p.parts.erase 1 = (x - 1) ::ₘ q.parts.erase x := by rw [hp, erase_cons_head]
      have hy : x - 1 ∈ p.parts.erase 1 := by rw [he1]; simp
      refine ⟨h1, x - 1, hy, Nat.Partition.ext ?_⟩
      rw [mrg_parts p (x - 1) h1 hy, he1, erase_cons_head, show x - 1 + 1 = x by omega,
        cons_erase hx]
    · rintro ⟨h1, y, hy, rfl⟩
      refine ⟨y + 1, by rw [mrg_parts p y h1 hy]; simp,
        by have := p.parts_pos (mem_of_mem_erase hy); omega, ?_⟩
      rw [mrg_parts p y h1 hy, erase_cons_head, Nat.add_sub_cancel, cons_erase hy, cons_erase h1]

/-- The distinct part values `≥ 2`. -/
def Ssplit {n : ℕ} (p : Nat.Partition n) : Finset ℕ := p.parts.toFinset.filter (fun x => 2 ≤ x)

/-- The values a `1` can merge with. -/
def Smerge {n : ℕ} (p : Nat.Partition n) : Finset ℕ :=
  if 1 ∈ p.parts then (p.parts.erase 1).toFinset else ∅

/-- The neighbours of `p`. -/
def NF {n : ℕ} (p : Nat.Partition n) : Finset (Nat.Partition n) :=
  (Ssplit p).image (spl p) ∪ (Smerge p).image (mrg p)

theorem mem_NF {n : ℕ} (p q : Nat.Partition n) : q ∈ NF p ↔ (partitionGraph n).Adj p q := by
  rw [adj_iff]
  by_cases h1 : 1 ∈ p.parts
  · simp only [NF, Ssplit, Smerge, if_pos h1, Finset.mem_union, Finset.mem_image,
      Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro (⟨x, ⟨hx, h2⟩, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact Or.inl ⟨x, hx, h2, rfl⟩
      · exact Or.inr ⟨h1, y, hy, rfl⟩
    · rintro (⟨x, hx, h2, rfl⟩ | ⟨_, y, hy, rfl⟩)
      · exact Or.inl ⟨x, ⟨hx, h2⟩, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
  · simp only [NF, Ssplit, Smerge, if_neg h1, Finset.image_empty, Finset.union_empty,
      Finset.mem_image, Finset.mem_filter, Multiset.mem_toFinset]
    constructor
    · rintro ⟨x, ⟨hx, h2⟩, rfl⟩
      exact Or.inl ⟨x, hx, h2, rfl⟩
    · rintro (⟨x, hx, h2, rfl⟩ | ⟨h, _⟩)
      · exact ⟨x, ⟨hx, h2⟩, rfl⟩
      · exact absurd h h1

theorem spl_inj {n : ℕ} (p : Nat.Partition n) : Set.InjOn (spl p) (Ssplit p) := by
  intro x hx x' hx' h
  simp only [Ssplit, Finset.coe_filter, Multiset.mem_toFinset, Set.mem_setOf_eq] at hx hx'
  have h' := congrArg Nat.Partition.parts h
  rw [spl_parts p x hx.1 hx.2, spl_parts p x' hx'.1 hx'.2, cons_inj_right] at h'
  by_contra hne
  have hc := congrArg (Multiset.count x) h'
  rw [count_cons, count_cons, count_erase_self, count_erase_of_ne hne] at hc
  have hpos := count_pos.2 hx.1
  split_ifs at hc <;> omega

theorem mrg_inj {n : ℕ} (p : Nat.Partition n) : Set.InjOn (mrg p) (Smerge p) := by
  intro y hy y' hy' h
  by_cases h1 : 1 ∈ p.parts
  · simp only [Smerge, if_pos h1, Finset.mem_coe, Multiset.mem_toFinset] at hy hy'
    have h' := congrArg Nat.Partition.parts h
    rw [mrg_parts p y h1 hy, mrg_parts p y' h1 hy'] at h'
    by_contra hne
    have hc := congrArg (Multiset.count y) h'
    rw [count_cons, count_cons, count_erase_self, count_erase_of_ne hne] at hc
    have hpos := count_pos.2 hy
    split_ifs at hc <;> omega
  · simp [Smerge, if_neg h1] at hy

theorem NF_card {n : ℕ} (p : Nat.Partition n) : (NF p).card = (Ssplit p).card + (Smerge p).card := by
  rw [NF, Finset.card_union_of_disjoint, Finset.card_image_of_injOn (spl_inj p),
    Finset.card_image_of_injOn (mrg_inj p)]
  rw [Finset.disjoint_left]
  intro q hq hq'
  simp only [Finset.mem_image] at hq hq'
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨y, hy, he⟩ := hq'
  simp only [Ssplit, Finset.mem_filter, Multiset.mem_toFinset] at hx
  by_cases h1 : 1 ∈ p.parts
  · simp only [Smerge, if_pos h1, Multiset.mem_toFinset] at hy
    have hc : Multiset.card (mrg p y).parts = Multiset.card (spl p x).parts := by rw [he]
    rw [mrg_parts p y h1 hy, spl_parts p x hx.1 hx.2] at hc
    simp only [card_cons, card_erase_of_mem hy, card_erase_of_mem h1, card_erase_of_mem hx.1,
      Nat.pred_eq_sub_one] at hc
    have := card_pos_iff_exists_mem.2 ⟨1, h1⟩
    omega
  · simp [Smerge, if_neg h1] at hy

theorem Smerge_card {n : ℕ} (p : Nat.Partition n) (h1 : 1 ∈ p.parts) :
    (Smerge p).card = (Ssplit p).card + (if 2 ≤ count 1 p.parts then 1 else 0) := by
  have hset : (Smerge p) = if 2 ≤ count 1 p.parts then insert 1 (Ssplit p) else Ssplit p := by
    ext z
    simp only [Smerge, if_pos h1, Multiset.mem_toFinset]
    have hz : z ∈ p.parts.erase 1 ↔ 0 < count z (p.parts.erase 1) := count_pos.symm
    rw [hz]
    by_cases hz1 : z = 1
    · subst hz1
      rw [count_erase_self]
      split_ifs with h2
      · simp only [Finset.mem_insert, true_or, iff_true]; omega
      · simp only [Ssplit, Finset.mem_filter]; omega
    · rw [count_erase_of_ne hz1, count_pos]
      have hpos : z ∈ p.parts → 1 ≤ z := fun h => p.parts_pos h
      split_ifs
      · simp only [Finset.mem_insert, hz1, false_or, Ssplit, Finset.mem_filter,
          Multiset.mem_toFinset]
        constructor
        · intro h; exact ⟨h, by have := hpos h; omega⟩
        · exact fun h => h.1
      · simp only [Ssplit, Finset.mem_filter, Multiset.mem_toFinset]
        constructor
        · intro h; exact ⟨h, by have := hpos h; omega⟩
        · exact fun h => h.1
  rw [hset]
  split_ifs
  · rw [Finset.card_insert_of_notMem]
    simp [Ssplit]
  · rfl

/-- `T s = 2 + 3 + ... + (s + 1)`. -/
def T (s : ℕ) : ℕ := riordanStart s + s

theorem T_succ (s : ℕ) : T (s + 1) = T s + s + 2 := by
  simp only [T, riordanStart]; ring

theorem T_zero : T 0 = 0 := rfl

theorem T_ge (s : ℕ) : s ≤ T s := by
  simp only [T]; omega

theorem T_add (t d : ℕ) : T t + d * (t + 2) ≤ T (t + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show t + (d + 1) = (t + d) + 1 by ring, T_succ]
    nlinarith

theorem T_le_sum (A : Finset ℕ) (hA : ∀ x ∈ A, 2 ≤ x) : T A.card ≤ A.sum id := by
  induction A using Finset.induction_on_max with
  | empty => simp [T_zero]
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, T_succ]
    have h2 : ∀ x ∈ s, 2 ≤ x := fun x hx => hA x (Finset.mem_insert_of_mem hx)
    have ih' := ih h2
    have hsub : s ⊆ Finset.Ico 2 a := by
      intro x hx
      simp only [Finset.mem_Ico]
      exact ⟨h2 x hx, hlt x hx⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have ha2 : 2 ≤ a := hA a (Finset.mem_insert_self a s)
    simp only [id] at ih' ⊢
    omega

/-- The degree as a function of the two statistics. -/
def val (s j : ℕ) : ℕ := if j = 0 then s else if j = 1 then 2 * s else 2 * s + 1

theorem deg_eq {n : ℕ} (p : Nat.Partition n) :
    graphDegree p = val (Ssplit p).card (count 1 p.parts) := by
  classical
  have hset : (partitionGraph n).neighborSet p = ↑(NF p) := by
    ext q
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, mem_NF]
  have hdeg : graphDegree p = (NF p).card := by
    unfold graphDegree
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, hset,
      Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [hdeg, NF_card, val]
  by_cases h1 : 1 ∈ p.parts
  · rw [Smerge_card p h1]
    have hc := count_pos.2 h1
    split_ifs <;> omega
  · have hc : count 1 p.parts = 0 := count_eq_zero.2 h1
    simp [Smerge, if_neg h1, hc]

theorem stats_bound {n : ℕ} (p : Nat.Partition n) :
    count 1 p.parts + T (Ssplit p).card ≤ n := by
  have hsum : p.parts.sum = ∑ m ∈ p.parts.toFinset, p.parts.count m • m :=
    Finset.sum_multiset_count p.parts
  rw [← Finset.sum_filter_add_sum_filter_not p.parts.toFinset (fun x => 2 ≤ x)] at hsum
  have hone : ∑ m ∈ p.parts.toFinset.filter (fun x => ¬ 2 ≤ x), p.parts.count m • m =
      count 1 p.parts := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b hb hb1
      simp only [Finset.mem_filter, Multiset.mem_toFinset] at hb
      have := p.parts_pos hb.1
      omega
    · intro h
      simp only [Finset.mem_filter, Multiset.mem_toFinset, not_and, not_le] at h
      by_cases h1 : 1 ∈ p.parts
      · have := h h1; omega
      · simp [count_eq_zero.2 h1]
  have hbig : (Ssplit p).sum id ≤
      ∑ m ∈ p.parts.toFinset.filter (fun x => 2 ≤ x), p.parts.count m • m := by
    apply Finset.sum_le_sum
    intro m hm
    simp only [Ssplit, Finset.mem_filter, Multiset.mem_toFinset] at hm
    have := count_pos.2 hm.1
    simp only [id, smul_eq_mul]
    nlinarith
  have hT := T_le_sum (Ssplit p) (fun x hx => (Finset.mem_filter.1 hx).2)
  rw [hone] at hsum
  have := p.parts_sum
  simp only [Ssplit] at hbig hT ⊢
  omega

theorem stats_zero {n : ℕ} (p : Nat.Partition n) (h : (Ssplit p).card = 0) : count 1 p.parts = n := by
  have hsum : p.parts.sum = ∑ m ∈ p.parts.toFinset, p.parts.count m • m :=
    Finset.sum_multiset_count p.parts
  have hall : ∀ m ∈ p.parts.toFinset, m = 1 := by
    intro m hm
    rw [Multiset.mem_toFinset] at hm
    have := p.parts_pos hm
    by_contra hne
    have : m ∈ Ssplit p := by
      simp only [Ssplit, Finset.mem_filter, Multiset.mem_toFinset]; exact ⟨hm, by omega⟩
    rw [Finset.card_eq_zero] at h
    simp [h] at this
  have hall' : ∀ m ∈ p.parts, m = 1 := fun m hm => hall m (Multiset.mem_toFinset.2 hm)
  have hrep := Multiset.eq_replicate_of_mem hall'
  have hs := p.parts_sum
  rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
  rw [hrep, Multiset.count_replicate_self]
  exact hs

theorem sum_map_range (m : ℕ) : ((Multiset.range m).map (· + 2)).sum = T m := by
  induction m with
  | zero => simp [T_zero]
  | succ m ih => rw [Multiset.range_succ, Multiset.map_cons, Multiset.sum_cons, ih, T_succ]; ring

/-- A partition with `j` ones and part values `2, ..., s, R` (`s ≥ 1`). -/
def build (n s j : ℕ) (hs : 1 ≤ s) (h : j + T s ≤ n) : Nat.Partition n where
  parts := Multiset.replicate j 1 + (Multiset.range (s - 1)).map (· + 2) + {n - j - T (s - 1)}
  parts_pos := by
    intro i hi
    have hT : T s = T (s - 1) + (s - 1) + 2 := by
      rw [← T_succ, Nat.sub_add_cancel hs]
    simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_map, Multiset.mem_range,
      Multiset.mem_singleton] at hi
    rcases hi with (⟨_, rfl⟩ | ⟨a, _, rfl⟩) | rfl
    · norm_num
    · omega
    · omega
  parts_sum := by
    have hT : T s = T (s - 1) + (s - 1) + 2 := by
      rw [← T_succ, Nat.sub_add_cancel hs]
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, sum_map_range,
      Multiset.sum_singleton]
    omega

theorem build_count (n s j : ℕ) (hs : 1 ≤ s) (h : j + T s ≤ n) :
    count 1 (build n s j hs h).parts = j := by
  have hT : T s = T (s - 1) + (s - 1) + 2 := by
    rw [← T_succ, Nat.sub_add_cancel hs]
  simp only [build, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_singleton]
  have h0 : count 1 ((Multiset.range (s - 1)).map (· + 2)) = 0 := by
    rw [count_eq_zero]
    simp
  rw [h0]
  split_ifs <;> omega

theorem build_split (n s j : ℕ) (hs : 1 ≤ s) (h : j + T s ≤ n) :
    (Ssplit (build n s j hs h)).card = s := by
  have hT : T s = T (s - 1) + (s - 1) + 2 := by
    rw [← T_succ, Nat.sub_add_cancel hs]
  have hR : s + 1 ≤ n - j - T (s - 1) := by omega
  have hset : Ssplit (build n s j hs h) =
      insert (n - j - T (s - 1)) ((Finset.range (s - 1)).image (· + 2)) := by
    ext z
    simp only [Ssplit, build, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_add,
      Multiset.mem_replicate, Multiset.mem_map, Multiset.mem_range, Multiset.mem_singleton,
      Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨(⟨_, rfl⟩ | h1) | rfl, h2⟩
      · omega
      · exact Or.inr h1
      · exact Or.inl rfl
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact ⟨Or.inr rfl, by omega⟩
      · exact ⟨Or.inl (Or.inr ⟨a, ha, rfl⟩), by omega⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_left_injective 2),
    Finset.card_range]
  · omega
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro a ha he
    omega

/-- The all-ones partition. -/
def ones (n : ℕ) : Nat.Partition n where
  parts := Multiset.replicate n 1
  parts_pos := by
    intro i hi
    rw [Multiset.mem_replicate] at hi
    omega
  parts_sum := by simp

theorem ones_val (n : ℕ) (hn : 2 ≤ n) : graphDegree (ones n) = 1 := by
  rw [deg_eq]
  have hs : (Ssplit (ones n)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Ssplit, ones, Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_replicate] at hz
    omega
  rw [hs]
  simp only [ones, Multiset.count_replicate_self, val]
  split_ifs <;> omega

/-- The degree set. -/
def A1 (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun t => T t + 1 ≤ n)
def A2 (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter (fun t => T t + 2 ≤ n)
def E (n : ℕ) : Finset ℕ := (A1 n).image (fun t => 2 * t) ∪ (A2 n).image (fun t => 2 * t + 1)

theorem range_eq (n : ℕ) (hn : 2 ≤ n) : Set.range (@graphDegree n) = ↑(E n) := by
  ext v
  simp only [Set.mem_range, Finset.mem_coe, E, Finset.mem_union, Finset.mem_image, A1, A2,
    Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨p, rfl⟩
    rw [deg_eq]
    have hb := stats_bound p
    set s := (Ssplit p).card with hs
    set j := count 1 p.parts with hj
    have hz : s = 0 → j = n := fun h0 => stats_zero p h0
    have hTs := T_ge s
    simp only [val]
    split_ifs with h0 h1
    · -- j = 0, so s ≥ 1
      have hs1 : 1 ≤ s := by
        by_contra hc
        have := hz (by omega)
        omega
      obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' s
      · left
        refine ⟨t, ⟨⟨by omega, by have := T_ge t; omega⟩, ?_⟩, by omega⟩
        have := T_add t t
        rw [show t + t = s by omega] at this
        nlinarith
      · right
        refine ⟨t, ⟨by have := T_ge t; omega, ?_⟩, by omega⟩
        have := T_add t (t + 1)
        rw [show t + (t + 1) = s by omega] at this
        nlinarith
    · -- j = 1
      have hs1 : 1 ≤ s := by
        by_contra hc
        have := hz (by omega)
        omega
      left
      exact ⟨s, ⟨⟨hs1, by omega⟩, by omega⟩, rfl⟩
    · right
      exact ⟨s, ⟨by omega, by omega⟩, rfl⟩
  · rintro (⟨t, ⟨⟨ht1, _⟩, hT⟩, rfl⟩ | ⟨t, ⟨_, hT⟩, rfl⟩)
    · refine ⟨build n t 1 ht1 (by omega), ?_⟩
      rw [deg_eq, build_split, build_count]
      simp [val]
    · by_cases ht : t = 0
      · subst ht
        exact ⟨ones n, ones_val n hn⟩
      · refine ⟨build n t 2 (by omega) (by omega), ?_⟩
        rw [deg_eq, build_split, build_count]
        simp [val]

theorem E_card (n : ℕ) : (E n).card = (A1 n).card + (A2 n).card := by
  rw [E, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by omega),
    Finset.card_image_of_injective _ (fun a b h => by omega)]
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [Finset.mem_image] at hv hv'
  obtain ⟨a, _, rfl⟩ := hv
  obtain ⟨b, _, hb⟩ := hv'
  omega

theorem row_zero (n : ℕ) (hn : 2 ≤ n) : riordanRow n 0 = 1 := by
  simp [riordanRow, riordanStart, riordanEntry]
  omega

theorem row_succ (n m : ℕ) : riordanRow n (m + 1) =
    (if T (m + 1) + 1 ≤ n then 1 else 0) + (if T (m + 1) + 2 ≤ n then 1 else 0) := by
  rw [riordanRow, Finset.sum_range_succ, Finset.sum_range_succ]
  have h0 : ∑ c ∈ Finset.range m,
      (if riordanStart (m + 1) + c + 2 ≤ n then riordanEntry (m + 1) c else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    rw [Finset.mem_range] at hc
    have : riordanEntry (m + 1) c = 0 := by
      rw [riordanEntry, if_neg]; omega
    rw [this]; simp
  rw [h0, zero_add]
  have e1 : riordanEntry (m + 1) m = 1 := by rw [riordanEntry, if_pos]; omega
  have e2 : riordanEntry (m + 1) (m + 1) = 1 := by rw [riordanEntry, if_pos]; omega
  rw [e1, e2]
  have t1 : riordanStart (m + 1) + m + 2 = T (m + 1) + 1 := by simp only [T]; omega
  have t2 : riordanStart (m + 1) + (m + 1) + 2 = T (m + 1) + 2 := by simp only [T]
  rw [t1, t2]

theorem rhs_eq (n : ℕ) (hn : 2 ≤ n) : riordanPartialSum n = (A1 n).card + (A2 n).card := by
  have hrow : ∀ r ∈ Finset.Icc 1 n, riordanRow n r =
      (if T r + 1 ≤ n then 1 else 0) + (if T r + 2 ≤ n then 1 else 0) := by
    intro r hr
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by simp only [Finset.mem_Icc] at hr; omega⟩
    exact row_succ n m
  rw [riordanPartialSum, row_zero n hn, Finset.sum_congr rfl hrow, Finset.sum_add_distrib,
    Finset.sum_boole, Finset.sum_boole]
  have hA2 : A2 n = insert 0 ((Finset.Icc 1 n).filter (fun t => T t + 2 ≤ n)) := by
    ext t
    simp only [A2, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases ht : t = 0
      · exact Or.inl ht
      · exact Or.inr ⟨⟨by omega, by omega⟩, h2⟩
    · rintro (rfl | ⟨⟨_, h1⟩, h2⟩)
      · exact ⟨by omega, by simp [T_zero]; omega⟩
      · exact ⟨by omega, h2⟩
  rw [hA2, Finset.card_insert_of_notMem (by simp)]
  simp only [A1, Nat.cast_id]
  ring

end A241151Proof

open A241151Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a241151.main := by
  intro n hn
  rw [range_eq n hn, Set.ncard_coe_finset, E_card, rhs_eq n hn]
