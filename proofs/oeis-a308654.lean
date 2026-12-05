import OMAStatements.S_oeis_a308654

/-!
Proof. Counting the overline choices, T(n,k) is the sum of 2^d(p) over the partitions p of n with
k parts, where d(p) is the number of distinct part sizes. Write n = m + k with m >= 1.

Subtracting one from every part of a partition of m + k with k parts and dropping the parts that
become zero is a bijection onto the partitions of m with at most k parts; its inverse adds one to
every part and appends ones up to k parts. If the image q has exactly k parts there were no ones
and d(p) = d(q). If q has j < k parts, the appended ones add exactly one new part size (the shifted
parts are at least 2), so d(p) = d(q) + 1. Grouping q by its number of parts j, the term j = k gives
T(m,k), the terms 1 <= j < k give 2 T(m,j), and j = 0 contributes nothing since m >= 1.
-/
namespace A308654Aux
open OMA.S_oeis_a308654 Finset

/-- Weight of a partition: number of overline choices. -/
def w {n : ℕ} (p : Nat.Partition n) : ℕ := 2 ^ p.parts.toFinset.card

theorem T_eq (n k : ℕ) :
    T n k = ∑ p ∈ (univ : Finset (Nat.Partition n)).filter (fun p => p.parts.card = k), w p := by
  unfold T overpartitions w
  rw [card_sigma]
  simp [card_powerset]

/-- Add one to every part and append ones up to `k` parts. -/
def up (m k : ℕ) (q : Nat.Partition m) (hq : q.parts.card ≤ k) : Nat.Partition (m + k) where
  parts := q.parts.map (· + 1) + Multiset.replicate (k - q.parts.card) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.1 hi with h | h
    · obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 h; omega
    · rw [Multiset.eq_of_mem_replicate h]; omega
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_map_add]
    simp only [Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one,
      q.parts_sum]
    omega

theorem sum_sub_one (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  have : s.map (fun x => x - 1 + 1) = s.map id := Multiset.map_congr rfl (fun x hx => by
    have := hs x hx; simp; omega)
  have h2 := Multiset.sum_map_add (m := s) (f := fun x => x - 1) (g := fun _ => 1)
  simp only [this, Multiset.map_id, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    mul_one] at h2
  omega

/-- Remove the ones and subtract one from every other part. -/
def down (m k : ℕ) (p : Nat.Partition (m + k)) (hp : p.parts.card = k) : Nat.Partition m where
  parts := (p.parts.filter (1 < ·)).map (· - 1)
  parts_pos := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hi
    have := (Multiset.mem_filter.1 hx).2; omega
  parts_sum := by
    have hsplit := Multiset.filter_add_not (fun x => 1 < x) p.parts
    have hones : p.parts.filter (fun x => ¬ 1 < x) =
        Multiset.replicate (p.parts.filter (fun x => ¬ 1 < x)).card 1 := by
      rw [Multiset.eq_replicate]; refine ⟨rfl, fun b hb => ?_⟩
      have h1 := Multiset.mem_filter.1 hb
      have := p.parts_pos h1.1; omega
    have hsum := p.parts_sum
    have hcard := congrArg Multiset.card hsplit
    rw [← hsplit, Multiset.sum_add, hones, Multiset.sum_replicate] at hsum
    rw [Multiset.card_add, hp] at hcard
    have := sum_sub_one (p.parts.filter (1 < ·)) (fun x hx => by
      have := (Multiset.mem_filter.1 hx).2; omega)
    simp only [smul_eq_mul, mul_one] at hsum
    omega


theorem ones_eq (k : ℕ) {n : ℕ} (p : Nat.Partition n) (hp : p.parts.card = k) :
    p.parts.filter (fun x => ¬ 1 < x) =
      Multiset.replicate (k - (p.parts.filter (1 < ·)).card) 1 := by
  have hcard := congrArg Multiset.card (Multiset.filter_add_not (fun x => 1 < x) p.parts)
  rw [Multiset.card_add, hp] at hcard
  rw [Multiset.eq_replicate]; refine ⟨by omega, fun b hb => ?_⟩
  have h1 := Multiset.mem_filter.1 hb
  have := p.parts_pos h1.1; omega

theorem card_up (m k : ℕ) (q : Nat.Partition m) (hq : q.parts.card ≤ k) :
    (up m k q hq).parts.card = k := by
  simp [up]; omega

theorem card_down (m k : ℕ) (p : Nat.Partition (m + k)) (hp : p.parts.card = k) :
    (down m k p hp).parts.card ≤ k := by
  simp only [down, Multiset.card_map]
  calc _ ≤ p.parts.card := Multiset.card_le_card (Multiset.filter_le _ _)
    _ = k := hp

theorem down_up (m k : ℕ) (q : Nat.Partition m) (hq : q.parts.card ≤ k) :
    down m k (up m k q hq) (card_up m k q hq) = q := by
  ext1
  simp only [down, up, Multiset.filter_add]
  have h1 : (q.parts.map (· + 1)).filter (1 < ·) = q.parts.map (· + 1) := by
    rw [Multiset.filter_eq_self]; intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    have := q.parts_pos hx; omega
  have h2 : (Multiset.replicate (k - q.parts.card) 1).filter (1 < ·) = 0 := by
    rw [Multiset.filter_eq_nil]; intro a ha
    rw [Multiset.eq_of_mem_replicate ha]; omega
  rw [h1, h2, add_zero, Multiset.map_map]
  simp

theorem up_down (m k : ℕ) (p : Nat.Partition (m + k)) (hp : p.parts.card = k) :
    up m k (down m k p hp) (card_down m k p hp) = p := by
  ext1
  simp only [up, down, Multiset.map_map, Multiset.card_map]
  have h1 : ((p.parts.filter (1 < ·)).map ((· + 1) ∘ (· - 1))) = p.parts.filter (1 < ·) := by
    conv_rhs => rw [← Multiset.map_id (p.parts.filter (1 < ·))]
    refine Multiset.map_congr rfl fun x hx => ?_
    have := (Multiset.mem_filter.1 hx).2; simp; omega
  rw [h1, ← ones_eq k p hp, Multiset.filter_add_not]

theorem w_up (m k : ℕ) (q : Nat.Partition m) (hq : q.parts.card ≤ k) :
    w (up m k q hq) = if q.parts.card = k then w q else 2 * w q := by
  unfold w up
  simp only
  rw [Multiset.toFinset_add, Multiset.toFinset_map, Multiset.toFinset_replicate]
  have hinj : Function.Injective (fun x : ℕ => x + 1) := fun a b h => by simpa using h
  split_ifs with h1 h2 h2
  · rw [union_empty, card_image_of_injective _ hinj]
  · omega
  · omega
  · rw [card_union_of_disjoint, card_image_of_injective _ hinj, card_singleton, pow_succ]
    · ring
    · rw [disjoint_singleton_right, mem_image]
      rintro ⟨x, hx, hx1⟩
      have := q.parts_pos (Multiset.mem_toFinset.1 hx); omega


theorem main_sum (m k : ℕ) :
    ∑ p ∈ (univ : Finset (Nat.Partition (m + k))).filter (fun p => p.parts.card = k), w p =
      ∑ q ∈ (univ : Finset (Nat.Partition m)).filter (fun q => q.parts.card ≤ k),
        (if q.parts.card = k then w q else 2 * w q) := by
  symm
  refine sum_bij' (fun q hq => up m k q (mem_filter.1 hq).2)
    (fun p hp => down m k p (mem_filter.1 hp).2) ?_ ?_ ?_ ?_ ?_
  · intro q hq; simp [card_up]
  · intro p hp; simp only [mem_filter, mem_univ, true_and]; exact card_down m k p _
  · intro q hq; exact down_up m k q _
  · intro p hp; exact up_down m k p _
  · intro q hq; rw [w_up]

theorem T_zero (m : ℕ) (hm : 1 ≤ m) : T m 0 = 0 := by
  rw [T_eq, sum_eq_zero]
  intro p hp
  have h0 := (mem_filter.1 hp).2
  have := p.parts_sum
  rw [Multiset.card_eq_zero.1 h0] at this
  simp at this; omega

theorem recur (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    T (m + k) k = T m k + 2 * ∑ j ∈ Ico 1 k, T m j := by
  rw [T_eq, main_sum]
  rw [← sum_fiberwise_of_maps_to (M := ℕ) (t := range (k + 1))
    (g := fun q : Nat.Partition m => q.parts.card)
    (fun q hq => by simp only [mem_range]; have := (mem_filter.1 hq).2; omega)]
  rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < k)]
  have hfib : ∀ j ≤ k, ((univ : Finset (Nat.Partition m)).filter (fun q => q.parts.card ≤ k)).filter
      (fun q => q.parts.card = j) = (univ : Finset (Nat.Partition m)).filter (fun q => q.parts.card = j) := by
    intro j hj; rw [filter_filter]; refine filter_congr fun q _ => ?_; constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have hlow : ∀ j < k, ∑ q ∈ ((univ : Finset (Nat.Partition m)).filter (fun q => q.parts.card ≤ k)).filter
      (fun q => q.parts.card = j), (if q.parts.card = k then w q else 2 * w q) = 2 * T m j := by
    intro j hj
    rw [hfib j hj.le, T_eq, mul_sum]
    refine sum_congr rfl fun q hq => ?_
    have := (mem_filter.1 hq).2
    rw [if_neg (by omega)]
  rw [hlow 0 (by omega), T_zero m hm, mul_zero, zero_add, hfib k le_rfl, T_eq,
    sum_congr rfl (fun j hj => hlow j (mem_Ico.1 hj).2), ← mul_sum, zero_add, add_comm]
  congr 1
  exact sum_congr rfl fun q hq => if_pos (mem_filter.1 hq).2

end A308654Aux

open A308654Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a308654.main := by
  intro n k hk hkn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel]
  exact recur m k (by omega) hk
