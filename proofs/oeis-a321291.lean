import OMAStatements.S_oeis_a321291

/-!
The terms are the products of the twelve odd seeds and powers of two.
For an even target, reduction modulo sixteen forces every summand to be even,
so dividing each base by two preserves representability.

For an odd target above the finite range, one odd seed leaves a quotient
whose residue modulo sixteen is between three and six. The bitset certificate
covers an initial interval of those quotients. Above that interval, a subset of
odd seeds makes it possible to divide by sixteen and apply strong induction.
-/

namespace Proof_S_oeis_a321291

open OMA.S_oeis_a321291 (a next terms)

def seeds : Finset ℕ := {1, 3, 5, 7, 9, 11, 13, 17, 19, 21, 23, 27}

def candidate (x : ℕ) : Prop := ∃ o ∈ seeds, ∃ k : ℕ, x = o * 2 ^ k

def weight (s : Finset ℕ) : ℕ := ∑ x ∈ s, x ^ 4

def pool : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19,
   20, 21, 22, 23, 24, 26, 27, 28, 32, 34, 36, 38, 40, 42, 44, 46, 48, 52, 54]

lemma seed_spec (o : ℕ) (ho : o ∈ seeds) : 0 < o ∧ o % 2 = 1 ∧ o ≤ 27 := by
  simp [seeds] at ho
  rcases ho with h|h|h|h|h|h|h|h|h|h|h|h <;> subst o <;> decide

lemma candidate_pos {x : ℕ} (hx : candidate x) : 0 < x := by
  obtain ⟨o, ho, k, rfl⟩ := hx
  exact Nat.mul_pos (seed_spec o ho).1 (by positivity)

lemma candidate_seed {x : ℕ} (hx : x ∈ seeds) : candidate x :=
  ⟨x, hx, 0, by simp⟩

lemma candidate_double (x : ℕ) : candidate (2 * x) ↔ candidate x := by
  constructor
  · rintro ⟨o, ho, k, hk⟩
    cases k with
    | zero =>
      simp only [pow_zero, mul_one] at hk
      have := (seed_spec o ho).2.1
      omega
    | succ k =>
      refine ⟨o, ho, k, ?_⟩
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (o * 2 ^ k) 2] at hk
      omega
  · rintro ⟨o, ho, k, rfl⟩
    exact ⟨o, ho, k + 1, by rw [pow_succ]; ac_rfl⟩

lemma candidate_odd {x : ℕ} (hx : x % 2 = 1) : candidate x ↔ x ∈ seeds := by
  refine ⟨?_, candidate_seed⟩
  rintro ⟨o, ho, k, rfl⟩
  cases k with
  | zero => simpa using ho
  | succ k =>
    rw [pow_succ, ← Nat.mul_assoc] at hx
    omega

lemma candidate_pool (x : ℕ) (hx : x < 55) : candidate x ↔ x ∈ pool := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases he : x % 2 = 1
    · rw [candidate_odd he]
      interval_cases x <;> first | omega | decide
    · by_cases hz : x = 0
      · subst x
        exact ⟨fun h => by have := candidate_pos h; omega, fun h => by simp [pool] at h⟩
      · have hhalf : x / 2 < x := by omega
        have hEq : 2 * (x / 2) = x := by omega
        have hDouble : candidate x ↔ candidate (x / 2) := by
          simpa only [hEq] using candidate_double (x / 2)
        rw [hDouble, ih (x / 2) hhalf (by omega)]
        interval_cases x <;> first | omega | decide

/- Bit t records whether a subset has fourth-power sum t. -/
def sumBits : List ℕ → ℕ
  | [] => 1
  | x :: xs => let b := sumBits xs; b ||| (b <<< (x ^ 4))

lemma sumBits_spec (xs : List ℕ) (hn : xs.Nodup) (t : ℕ) :
    (sumBits xs).testBit t = true ↔ ∃ s : Finset ℕ, s ⊆ xs.toFinset ∧ weight s = t := by
  induction xs generalizing t with
  | nil =>
    change (2 ^ 0 : ℕ).testBit t = true ↔ _
    rw [Nat.testBit_two_pow]
    simp only [decide_eq_true_eq, List.toFinset_nil]
    constructor
    · rintro rfl
      exact ⟨∅, Finset.Subset.rfl, by simp [weight]⟩
    · rintro ⟨s, hs, rfl⟩
      rw [Finset.subset_empty.mp hs]
      simp [weight]
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    simp only [sumBits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih hn.2, List.toFinset_cons]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨ht, s, hs, hsum⟩)
      · exact ⟨s, hs.trans (Finset.subset_insert _ _), rfl⟩
      · have hxs : x ∉ s := fun h => hn.1 (List.mem_toFinset.mp (hs h))
        refine ⟨insert x s, Finset.insert_subset_insert _ hs, ?_⟩
        unfold weight at *
        rw [Finset.sum_insert hxs, hsum]
        omega
    · rintro ⟨s, hs, rfl⟩
      by_cases hxs : x ∈ s
      · have herase : s.erase x ⊆ xs.toFinset := by
          intro y hy
          rcases Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hy)) with he | hm
          · exact (Finset.ne_of_mem_erase hy he).elim
          · exact hm
        have hsum : x ^ 4 + weight (s.erase x) = weight s := by
          unfold weight
          rw [← Finset.sum_insert (f := fun y : ℕ => y ^ 4) (Finset.notMem_erase x s),
            Finset.insert_erase hxs]
        exact Or.inr ⟨by omega, s.erase x, herase, by omega⟩
      · left
        refine ⟨s, ?_, rfl⟩
        intro y hy
        rcases Finset.mem_insert.mp (hs hy) with rfl | hm
        · exact (hxs hy).elim
        · exact hm

lemma pool_nodup : pool.Nodup := by decide

lemma weight_member {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : x ^ 4 ≤ weight s := by
  exact Finset.single_le_sum (fun (i : ℕ) (_ : i ∈ s) => Nat.zero_le (i ^ 4)) hx

def doubleEmbedding : ℕ ↪ ℕ :=
  ⟨fun x => 2 * x, fun x y h => by
    change 2 * x = 2 * y at h
    omega⟩

lemma double_mem {s : Finset ℕ} {x : ℕ} (hx : x ∈ s.map doubleEmbedding) :
    ∃ y ∈ s, x = 2 * y := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact ⟨y, hy, rfl⟩

lemma weight_double (s : Finset ℕ) : weight (s.map doubleEmbedding) = 16 * weight s := by
  unfold weight
  rw [Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change (2 * x) ^ 4 = 16 * x ^ 4
  ring

lemma weight_union {s t : Finset ℕ} (hst : Disjoint s t) :
    weight (s ∪ t) = weight s + weight t := Finset.sum_union hst

lemma disjoint_double {s t : Finset ℕ} (hs : s ⊆ seeds) :
    Disjoint s (t.map doubleEmbedding) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨y, _, rfl⟩ := double_mem hx'
  have := (seed_spec _ (hs hx)).2.1
  omega

/- Each sixteen-bit block has bits 3 through 6 set. Doubling the block
   count at each step keeps the finite certificate small. -/
def blockMask : ℕ → ℕ
  | 0 => 120
  | k + 1 => let b := blockMask k; b ||| (b <<< (16 * 2 ^ k))

lemma blockMask_bit (k i : ℕ) (hi : i < 16 * 2 ^ k)
    (h₁ : 3 ≤ i % 16) (h₂ : i % 16 ≤ 6) : (blockMask k).testBit i = true := by
  induction k generalizing i with
  | zero =>
    norm_num at hi
    interval_cases i <;> first | omega | decide
  | succ k ih =>
    rw [blockMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [pow_succ] at hi
    by_cases h : i < 16 * 2 ^ k
    · exact Or.inl (ih i h h₁ h₂)
    · right
      refine ⟨by omega, ih (i - 16 * 2 ^ k) (by omega) ?_ ?_⟩ <;> omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma base_mask :
    ((sumBits pool >>> 500000) &&& blockMask 19) = blockMask 19 := by decide +kernel

lemma base_rep (n : ℕ) (hl : 500000 ≤ n) (hu : n < 8888608)
    (h₁ : 3 ≤ n % 16) (h₂ : n % 16 ≤ 6) :
    ∃ s : Finset ℕ, (∀ x ∈ s, candidate x) ∧ weight s = n := by
  have hbit : (blockMask 19).testBit (n - 500000) = true :=
    blockMask_bit 19 _ (by norm_num; omega) (by omega) (by omega)
  have h := congrArg (fun x : ℕ => x.testBit (n - 500000)) base_mask
  rw [Nat.testBit_and, Nat.testBit_shiftRight, hbit, Bool.and_true,
    show 500000 + (n - 500000) = n by omega] at h
  obtain ⟨s, hs, hw⟩ := (sumBits_spec pool pool_nodup n).mp h
  refine ⟨s, fun x hx => ?_, hw⟩
  have hp := List.mem_toFinset.mp (hs hx)
  have hlt : x < 55 := by simp [pool] at hp; omega
  exact (candidate_pool x hlt).mpr hp

/- For each low digit 3 through 6, select subsets of the odd seeds
   whose fourth-power sums realize each possible second digit. -/
def digitSubsets : List (List (Finset ℕ)) :=
  [[{1, 7, 9}, {1, 5, 9}, {3, 5, 7}, {7, 9, 11},
    {5, 9, 11}, {3, 7, 9}, {3, 5, 9}, {5, 7, 9},
    {1, 3, 11}, {1, 7, 11}, {1, 5, 11}, {1, 3, 7},
    {1, 3, 5}, {1, 5, 7}, {3, 7, 11}, {1, 3, 9}],
   [{1, 5, 7, 11}, {1, 3, 11, 13}, {1, 3, 5, 7}, {1, 7, 9, 11},
    {1, 5, 9, 11}, {1, 3, 7, 9}, {1, 3, 5, 9}, {1, 5, 7, 9},
    {3, 7, 9, 11}, {3, 5, 9, 11}, {5, 7, 9, 11}, {3, 5, 7, 13},
    {3, 5, 7, 9}, {5, 9, 11, 13}, {1, 3, 7, 11}, {1, 3, 5, 11}],
   [{1, 5, 7, 9, 13}, {3, 7, 9, 11, 13}, {3, 5, 9, 11, 13}, {5, 7, 9, 11, 13},
    {1, 5, 7, 11, 17}, {1, 3, 5, 7, 11}, {1, 3, 5, 7, 17}, {1, 3, 7, 11, 13},
    {1, 3, 7, 9, 11}, {1, 3, 5, 9, 11}, {1, 5, 7, 9, 11}, {1, 3, 5, 7, 13},
    {1, 3, 5, 7, 9}, {1, 5, 9, 11, 13}, {1, 3, 7, 9, 13}, {3, 5, 7, 9, 11}],
   [{1, 3, 5, 7, 9, 17}, {1, 3, 7, 9, 11, 13}, {1, 3, 5, 9, 11, 13}, {1, 5, 7, 9, 11, 13},
    {1, 5, 7, 9, 13, 17}, {1, 3, 5, 7, 9, 13}, {3, 5, 9, 11, 13, 17}, {5, 7, 9, 11, 13, 17},
    {3, 5, 7, 9, 11, 13}, {1, 3, 5, 7, 11, 17}, {1, 3, 5, 9, 11, 19}, {1, 3, 7, 11, 13, 17},
    {1, 3, 7, 9, 11, 17}, {1, 3, 5, 9, 11, 17}, {1, 3, 5, 7, 11, 13}, {1, 3, 5, 7, 9, 11}]]

def digitSubset (r j : ℕ) : Finset ℕ :=
  ((digitSubsets[r - 3]?).getD [])[j]?.getD ∅

lemma digitSubset_checked : ∀ (r : Fin 4) (j : Fin 16),
    digitSubset (3 + r.val) j.val ⊆ seeds ∧
      weight (digitSubset (3 + r.val) j.val) ≤ 160000 ∧
      weight (digitSubset (3 + r.val) j.val) % 256 = 3 + r.val + 16 * j.val := by
  decide

lemma digitSubset_spec (r j : ℕ) (h₁ : 3 ≤ r) (h₂ : r ≤ 6) (hj : j < 16) :
    digitSubset r j ⊆ seeds ∧ weight (digitSubset r j) ≤ 160000 ∧
      weight (digitSubset r j) % 256 = r + 16 * j := by
  have h := digitSubset_checked ⟨r - 3, by omega⟩ ⟨j, hj⟩
  simpa only [show 3 + (r - 3) = r by omega] using h

lemma large_rep (n : ℕ) (hl : 500000 ≤ n)
    (h₁ : 3 ≤ n % 16) (h₂ : n % 16 ≤ 6) :
    ∃ s : Finset ℕ, (∀ x ∈ s, candidate x) ∧ weight s = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hu : n < 8888608
    · exact base_rep n hl hu h₁ h₂
    · -- The second digit of the seed sum leaves residue three after division.
      let s := digitSubset (n % 16) ((n / 16 + 13) % 16)
      obtain ⟨hs, hw, hmod⟩ := digitSubset_spec (n % 16) ((n / 16 + 13) % 16)
        h₁ h₂ (by omega)
      change s ⊆ seeds at hs
      change weight s ≤ 160000 at hw
      change weight s % 256 = n % 16 + 16 * ((n / 16 + 13) % 16) at hmod
      let q := (n - weight s) / 16
      have hq : n = weight s + 16 * q := by dsimp [q]; omega
      have hqmod : q % 16 = 3 := by omega
      obtain ⟨t, ht, he⟩ := ih q (by omega) (by omega) (by omega) (by omega)
      refine ⟨s ∪ t.map doubleEmbedding, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact candidate_seed (hs hx)
        · obtain ⟨y, hy, rfl⟩ := double_mem hx
          exact (candidate_double y).mpr (ht y hy)
      · rw [weight_union (disjoint_double hs), weight_double, he, ← hq]

/- One odd seed adjusts the next digit of an odd fourth power
   into the range covered by the base-16 induction. -/
def adjustSeed (j : ℕ) : ℕ :=
  ([9, 21, 27, 1, 1, 1, 1, 11, 3, 3, 3, 3, 5, 5, 9, 9] : List ℕ)[j]?.getD 1

lemma adjust_checked : ∀ j : Fin 16,
    adjustSeed j.val ∈ seeds ∧
      3 ≤ (j.val + 16 - (adjustSeed j.val ^ 4 / 16) % 16) % 16 ∧
      (j.val + 16 - (adjustSeed j.val ^ 4 / 16) % 16) % 16 ≤ 6 := by decide

lemma fourth_mod (x : ℕ) : x ^ 4 % 16 = x % 2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 16)]
  have hx : x % 16 < 16 := by omega
  generalize x % 16 = r at *
  interval_cases r <;> decide

def representedBelow (m : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, candidate x ∧ x < m) ∧ weight s = m ^ 4

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma small_bits : ∀ m : Fin 55, m.val % 2 = 1 →
    (sumBits (pool.filter (· < m.val))).testBit (m.val ^ 4) = !decide (m.val ∈ seeds) := by
  decide +kernel

lemma small_odd_cases (m : ℕ) (hm : m < 55) (ho : m % 2 = 1) :
    representedBelow m ↔ m ∉ seeds := by
  have h := small_bits ⟨m, hm⟩ ho
  have h' : (sumBits (pool.filter (· < m))).testBit (m ^ 4) = true ↔ m ∉ seeds := by
    rw [h]
    simp
  rw [sumBits_spec _ (pool_nodup.filter _)] at h'
  rw [← h']
  unfold representedBelow
  refine exists_congr fun s => and_congr_left' ?_
  symm
  constructor
  · intro hs x hx
    have hp := List.mem_filter.mp (List.mem_toFinset.mp (hs hx))
    exact ⟨(candidate_pool x (by have := of_decide_eq_true hp.2; omega)).mpr hp.1,
      of_decide_eq_true hp.2⟩
  · intro hs x hx
    obtain ⟨hc, hlt⟩ := hs x hx
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨(candidate_pool x (by omega)).mp hc, decide_eq_true hlt⟩)

lemma odd_representable (m : ℕ) (ho : m % 2 = 1) (hn : m ∉ seeds) :
    representedBelow m := by
  by_cases hm : m < 55
  · exact (small_odd_cases m hm ho).mpr hn
  · let o := adjustSeed ((m ^ 4 / 16) % 16)
    obtain ⟨hos, h₁, h₂⟩ := adjust_checked ⟨(m ^ 4 / 16) % 16, by omega⟩
    change o ∈ seeds at hos
    change 3 ≤ ((m ^ 4 / 16) % 16 + 16 - (o ^ 4 / 16) % 16) % 16 at h₁
    change ((m ^ 4 / 16) % 16 + 16 - (o ^ 4 / 16) % 16) % 16 ≤ 6 at h₂
    have hop := seed_spec o hos
    have ho₄ : o ^ 4 ≤ 531441 := by
      calc o ^ 4 ≤ 27 ^ 4 := Nat.pow_le_pow_left hop.2.2 _
           _ = 531441 := by decide
    have hm₄ : 9150625 ≤ m ^ 4 := by
      calc 9150625 = 55 ^ 4 := by decide
           _ ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) _
    have ha : m ^ 4 % 16 = 1 := (fourth_mod m).trans ho
    have hb : o ^ 4 % 16 = 1 := (fourth_mod o).trans hop.2.1
    let q := (m ^ 4 - o ^ 4) / 16
    have hq : m ^ 4 = o ^ 4 + 16 * q := by dsimp [q]; omega
    have hqmod : q % 16 = ((m ^ 4 / 16) % 16 + 16 - (o ^ 4 / 16) % 16) % 16 := by
      omega
    obtain ⟨s, hs, hw⟩ := large_rep q (by omega) (by omega) (by omega)
    have hoSub : ({o} : Finset ℕ) ⊆ seeds := Finset.singleton_subset_iff.mpr hos
    have hu : weight ({o} ∪ s.map doubleEmbedding) = m ^ 4 := by
      rw [weight_union (disjoint_double hoSub), weight_double, hw]
      simpa [weight] using hq.symm
    refine ⟨{o} ∪ s.map doubleEmbedding, ?_, hu⟩
    intro x hx
    have hx₄ := weight_member hx
    rw [hu] at hx₄
    rcases Finset.mem_union.mp hx with hx | hx
    · have he := Finset.mem_singleton.mp hx
      exact ⟨he ▸ candidate_seed hos, by omega⟩
    · obtain ⟨y, hy, rfl⟩ := double_mem hx
      refine ⟨(candidate_double y).mpr (hs y hy), ?_⟩
      by_contra! h
      have he := hx₄.antisymm (Nat.pow_le_pow_left h 4)
      have := Nat.pow_left_injective (by decide : (4 : ℕ) ≠ 0) he
      omega


lemma weight_mod (s : Finset ℕ) :
    weight s % 16 = (s.filter (fun x => x % 2 = 1)).card % 16 := by
  unfold weight
  rw [Finset.sum_nat_mod]
  simp_rw [fourth_mod]
  rw [Finset.card_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  split <;> omega

lemma even_represented (m : ℕ) :
    representedBelow (2 * m) ↔ representedBelow m := by
  constructor
  · rintro ⟨s, hs, hw⟩
    let odds := s.filter (fun x => x % 2 = 1)
    have hsub : odds ⊆ seeds := by
      intro x hx
      obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hx
      exact (candidate_odd ho).mp (hs x hm).1
    have hcard : odds.card ≤ 12 :=
      (Finset.card_le_card hsub).trans (by decide)
    have hmod := weight_mod s
    have hz : (2 * m) ^ 4 % 16 = 0 := by rw [fourth_mod]; omega
    rw [hw, hz] at hmod
    change 0 = odds.card % 16 at hmod
    have hnone : odds = ∅ := Finset.card_eq_zero.mp (by omega)
    have heven : ∀ x ∈ s, 2 * (x / 2) = x := by
      intro x hx
      have h : x ∉ odds := by simp [hnone]
      change x ∉ s.filter (fun x => x % 2 = 1) at h
      simp only [Finset.mem_filter, hx, true_and] at h
      omega
    let t := s.image (· / 2)
    have ht : t.map doubleEmbedding = s := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := double_mem hx
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        rwa [heven z hz]
      · intro hx
        exact Finset.mem_map.mpr ⟨x / 2, Finset.mem_image.mpr ⟨x, hx, rfl⟩, heven x hx⟩
    refine ⟨t, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hc, hlt⟩ := hs y hy
      have hh : candidate (2 * (y / 2)) := by rwa [heven y hy]
      exact ⟨(candidate_double _).mp hh, by omega⟩
    · have he := weight_double t
      rw [ht, hw] at he
      rw [mul_pow] at he
      norm_num at he
      omega
  · rintro ⟨s, hs, hw⟩
    refine ⟨s.map doubleEmbedding, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := double_mem hx
      exact ⟨(candidate_double y).mpr (hs y hy).1, by have := (hs y hy).2; omega⟩
    · rw [weight_double, hw, mul_pow]
      rfl

lemma candidate_iff (m : ℕ) (hp : 0 < m) :
    candidate m ↔ ¬ representedBelow m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m % 2 = 1
    · rw [candidate_odd h]
      by_cases hm : m < 55
      · rw [small_odd_cases m hm h, not_not]
      · have hn : m ∉ seeds := fun hs => by have := (seed_spec m hs).2.2; omega
        exact ⟨fun hs => (hn hs).elim, fun hnr => (hnr (odd_representable m h hn)).elim⟩
    · have he : m = 2 * (m / 2) := by omega
      conv_lhs => rw [he, candidate_double]
      conv_rhs => rw [he, even_represented]
      exact ih (m / 2) (by omega) (by omega)

noncomputable def below (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range m).filter candidate

lemma mem_below {x m : ℕ} : x ∈ below m ↔ x < m ∧ candidate x := by
  classical
  simp [below]

lemma below_mono {i j : ℕ} (h : i ≤ j) : below i ⊆ below j := by
  intro x hx
  obtain ⟨hlt, hc⟩ := mem_below.mp hx
  exact mem_below.mpr ⟨hlt.trans_le h, hc⟩

lemma below_succ {m : ℕ} (hm : candidate m) : below (m + 1) = insert m (below m) := by
  ext x
  rw [mem_below, Finset.mem_insert, mem_below]
  constructor
  · rintro ⟨hlt, hc⟩
    by_cases h : x = m
    · exact Or.inl h
    · exact Or.inr ⟨by omega, hc⟩
  · rintro (rfl | ⟨hlt, hc⟩)
    · exact ⟨by omega, hm⟩
    · exact ⟨by omega, hc⟩

lemma next_prefix {l : List ℕ} {p : ℕ} (hl : l.toFinset = below p) :
    candidate (next l) ∧ l.toFinset = below (next l) := by
  -- Compare the greedy choice with the first candidate at or above p.
  let s : Set ℕ := {x | p ≤ x ∧ candidate x}
  let m := sInf s
  have hne : s.Nonempty := by
    refine ⟨2 ^ p, Nat.lt_two_pow_self.le, 1, ?_, p, by simp⟩
    decide
  have hm : m ∈ s := Nat.sInf_mem hne
  obtain ⟨hpm, hmc⟩ := hm
  have hbelow : l.toFinset = below m := by
    rw [hl]
    apply Finset.Subset.antisymm (below_mono hpm)
    intro x hx
    obtain ⟨hlt, hc⟩ := mem_below.mp hx
    refine mem_below.mpr ⟨?_, hc⟩
    by_contra! h
    have hle : m ≤ x := Nat.sInf_le (show x ∈ s from ⟨h, hc⟩)
    omega
  let u : Set ℕ := {x | 0 < x ∧ ∀ t ∈ l.toFinset.powerset, weight t ≠ x ^ 4}
  have hmu : m ∈ u := by
    refine ⟨candidate_pos hmc, ?_⟩
    intro t ht he
    apply (candidate_iff m (candidate_pos hmc)).mp hmc
    refine ⟨t, fun x hx => ?_, he⟩
    have h := Finset.mem_powerset.mp ht hx
    rw [hbelow] at h
    exact (mem_below.mp h).symm
  have he : next l = m := by
    change sInf u = m
    apply Nat.le_antisymm (Nat.sInf_le hmu)
    have hmin : sInf u ∈ u := Nat.sInf_mem ⟨m, hmu⟩
    change 0 < sInf u ∧ ∀ t ∈ l.toFinset.powerset, weight t ≠ (sInf u) ^ 4 at hmin
    by_contra! hlt
    by_cases hc : candidate (sInf u)
    · have hx : sInf u ∈ l.toFinset := by rw [hbelow]; exact mem_below.mpr ⟨hlt, hc⟩
      exact hmin.2 {sInf u} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx))
        (by simp [weight])
    · have hrep : representedBelow (sInf u) := by
        by_contra h
        exact hc ((candidate_iff _ hmin.1).mpr h)
      obtain ⟨t, ht, hw⟩ := hrep
      apply hmin.2 t _ hw
      rw [Finset.mem_powerset, hbelow]
      intro x hx
      obtain ⟨hcx, hltx⟩ := ht x hx
      exact mem_below.mpr ⟨hltx.trans hlt, hcx⟩
  rw [he]
  exact ⟨hmc, hbelow⟩

lemma term_step (n : ℕ) : a (n + 1) = next (terms n) := by
  simp [a, terms]

lemma terms_step (n : ℕ) : (terms (n + 1)).toFinset = insert (a (n + 1)) (terms n).toFinset := by
  rw [term_step, terms, List.toFinset_append]
  simp

lemma terms_invariant (n : ℕ) :
    (terms n).toFinset = below (a n + 1) ∧ (terms n).toFinset.card = n := by
  induction n with
  | zero =>
    constructor
    · ext x
      simp only [terms, List.toFinset_nil, Finset.notMem_empty, mem_below, false_iff]
      change ¬ (x < 1 ∧ candidate x)
      exact fun ⟨hlt, hc⟩ => by have := candidate_pos hc; omega
    · rfl
  | succ n ih =>
    have ⟨hc, hb⟩ := next_prefix ih.1
    rw [← term_step] at hc hb
    constructor
    · rw [terms_step, hb, below_succ hc]
    · have hn : a (n + 1) ∉ (terms n).toFinset := by rw [hb, mem_below]; omega
      rw [terms_step, Finset.card_insert_of_notMem hn, ih.2]

lemma term_rank (n : ℕ) : candidate (a (n + 1)) ∧ (below (a (n + 1))).card = n := by
  have hi := terms_invariant n
  have ⟨hc, hb⟩ := next_prefix hi.1
  rw [← term_step] at hc hb
  exact ⟨hc, hb ▸ hi.2⟩

lemma rank_unique {x y : ℕ} (hx : candidate x) (hy : candidate y)
    (hr : (below x).card = (below y).card) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hsub := below_mono h.le
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨x, mem_below.mpr ⟨h, hx⟩, by simp [mem_below]⟩)
    omega
  · have hsub := below_mono h.le
    have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr
      ⟨y, mem_below.mpr ⟨h, hy⟩, by simp [mem_below]⟩)
    omega

lemma below_double (x : ℕ) (hx : 27 < 2 * x) :
    below (2 * x) = seeds ∪ (below x).map doubleEmbedding := by
  ext y
  constructor
  · intro hy
    obtain ⟨hlt, hc⟩ := mem_below.mp hy
    by_cases ho : y % 2 = 1
    · exact Finset.mem_union_left _ ((candidate_odd ho).mp hc)
    · have he : y = 2 * (y / 2) := by omega
      apply Finset.mem_union_right
      refine Finset.mem_map.mpr ⟨y / 2, mem_below.mpr ⟨by omega, ?_⟩, he.symm⟩
      exact (candidate_double _).mp (he ▸ hc)
  · intro hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact mem_below.mpr ⟨(seed_spec y hy).2.2.trans_lt hx, candidate_seed hy⟩
    · obtain ⟨z, hz, rfl⟩ := double_mem hy
      have ⟨hlt, hc⟩ := mem_below.mp hz
      exact mem_below.mpr ⟨by omega, (candidate_double z).mpr hc⟩

lemma rank_double (x : ℕ) (hx : 27 < 2 * x) :
    (below (2 * x)).card = 12 + (below x).card := by
  rw [below_double x hx, Finset.card_union_of_disjoint (disjoint_double Finset.Subset.rfl),
    Finset.card_map, show seeds.card = 12 by decide]

lemma below_27_card : (below 27).card = 24 := by
  have he : below 27 = (pool.filter (· < 27)).toFinset := by
    ext x
    simp only [mem_below, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨ht, hx⟩ => ⟨(candidate_pool x (by omega)).mp hx, ht⟩,
      fun ⟨hx, ht⟩ => ⟨ht, (candidate_pool x (by omega)).mpr hx⟩⟩
  rw [he]
  decide

lemma recurrence (n : ℕ) (hn : 25 < n) : a n = 2 * a (n - 12) := by
  have hi := term_rank (n - 1)
  have hj := term_rank (n - 13)
  rw [show n - 1 + 1 = n by omega] at hi
  rw [show n - 13 + 1 = n - 12 by omega] at hj
  have ha : 27 < a n := by
    by_contra! h
    have hh := Finset.card_le_card (below_mono h)
    rw [hi.2, below_27_card] at hh
    omega
  have hae : a n = 2 * (a n / 2) := by
    by_contra h
    have ho : a n % 2 = 1 := by omega
    have hs := ((candidate_odd ho).mp hi.1)
    have := (seed_spec _ hs).2.2
    omega
  have hh := rank_double (a n / 2) (by omega)
  rw [← hae] at hh
  have hRank : (below (a n / 2)).card = (below (a (n - 12))).card := by omega
  have hCand : candidate (a n / 2) :=
    (candidate_double _).mp (hae ▸ hi.1)
  rw [rank_unique hCand hj.1 hRank] at hae
  exact hae

end Proof_S_oeis_a321291

theorem OMA.solution : type_of% @OMA.S_oeis_a321291.main := by
  exact Proof_S_oeis_a321291.recurrence
