import OMAStatements.S_oeis_a209862

/-! Rank reversal for binary tree codes, as for the companion entry A209861: the leading ones of a
code record the Hamming weight, and at fixed weight the remaining blocks compare in reverse input
order. So complementing the bits of a row reverses the ranks, i.e. A209861 commutes with A054429.
A209861 is a bijection of the natural numbers, hence its inverse A209862 commutes with A054429
too. -/

namespace RowReflection862
open OMA.S_oeis_a209862

def blocks : List Bool → List Bool
  | [] => []
  | true :: s => false :: blocks s
  | false :: s => false :: true :: blocks s

theorem fold_code (w s : List Bool) :
    w.foldl putBit s = List.replicate (w.count true) true ++ s ++ blocks w := by
  induction w generalizing s with
  | nil => simp [blocks]
  | cons b w ih =>
    cases b <;> simp [List.foldl, ih, putBit, blocks, List.replicate_succ', List.append_assoc]

def suffix (w : List Bool) := blocks w ++ [false]

theorem suffix_head (w : List Bool) : ∃ s, suffix w = false :: s := by
  cases w with
  | nil => exact ⟨[], rfl⟩
  | cons b w => cases b <;> exact ⟨_, rfl⟩

theorem blocks_order (u v : List Bool) (h : u.length = v.length) :
    suffix u < suffix v ↔ v < u := by
  induction u generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; simp
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      obtain ⟨s, hs⟩ := suffix_head u
      obtain ⟨t, ht⟩ := suffix_head v
      have htrue (w : List Bool) : suffix (true :: w) = false :: suffix w := rfl
      have hfalse (w : List Bool) : suffix (false :: w) = false :: true :: suffix w := rfl
      cases b <;> cases c <;>
        simp [htrue, hfalse, List.cons_lt_cons_iff, hs, ht] at he ⊢ <;> tauto

theorem prefix_order (i j : ℕ) (s t : List Bool) :
    List.replicate i true ++ false :: s < List.replicate j true ++ false :: t ↔
      i < j ∨ i = j ∧ s < t := by
  induction i generalizing j with
  | zero => cases j <;> simp [List.replicate_succ, List.cons_lt_cons_iff]
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ, List.cons_lt_cons_iff]
    | succ j => simpa [List.replicate_succ, List.cons_lt_cons_iff] using ih j

theorem tree_order (u v : List Bool) (h : u.length = v.length) :
    treeCode u < treeCode v ↔
      u.count true < v.count true ∨ u.count true = v.count true ∧ v < u := by
  obtain ⟨s, hs⟩ := suffix_head u
  obtain ⟨t, ht⟩ := suffix_head v
  have he := blocks_order u v h
  rw [hs, ht] at he
  simp only [List.cons_lt_cons_iff, lt_self_iff_false, true_and, false_or] at he
  change blocks u ++ [false] = false :: s at hs
  change blocks v ++ [false] = false :: t at ht
  simp only [treeCode, fold_code, List.append_nil, List.append_assoc, hs, ht,
    List.cons_lt_cons_iff, lt_self_iff_false, true_and, false_or, prefix_order, he]

theorem neg_count (w : List Bool) :
    (w.map Bool.not).count true + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp_all <;> omega

theorem neg_order (u v : List Bool) (h : u.length = v.length) :
    u.map Bool.not < v.map Bool.not ↔ v < u := by
  induction u generalizing v with
  | nil => have : v = [] := List.length_eq_zero_iff.mp h.symm; subst v; simp
  | cons b u ih =>
    cases v with
    | nil => simp at h
    | cons c v =>
      have he := ih v (by simpa using h)
      cases b <;> cases c <;> simp_all [List.cons_lt_cons_iff]

theorem reverse_codes (u v : List Bool) (h : u.length = v.length) :
    treeCode (u.map Bool.not) < treeCode (v.map Bool.not) ↔ treeCode v < treeCode u := by
  rw [tree_order (u.map Bool.not) (v.map Bool.not) (by simpa using h),
    tree_order v u h.symm, neg_order v u h.symm]
  have hu := neg_count u
  have hv := neg_count v
  have hlt : (u.map Bool.not).count true < (v.map Bool.not).count true ↔
      v.count true < u.count true := by omega
  have heq : (u.map Bool.not).count true = (v.map Bool.not).count true ↔
      v.count true = u.count true := by omega
  rw [hlt, heq]

def code {k : ℕ} (f : Fin k → Bool) := treeCode (List.ofFn f)

theorem code_injective {k : ℕ} : Function.Injective (@code k) := by
  intro f g h
  apply List.ofFn_injective
  let u := List.ofFn f
  let v := List.ofFn g
  change u = v
  change treeCode u = treeCode v at h
  have len : u.length = v.length := by simp [u, v]
  have h₁ := tree_order u v len
  have h₂ := tree_order v u len.symm
  rw [h] at h₁ h₂
  simp only [lt_self_iff_false, false_iff, not_or] at h₁ h₂
  have wt : u.count true = v.count true := by omega
  exact le_antisymm (le_of_not_gt fun h => h₁.2 ⟨wt, h⟩)
    (le_of_not_gt fun h => h₂.2 ⟨wt.symm, h⟩)

def flip {k : ℕ} : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun f i := !(f i)
  invFun f i := !(f i)
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

theorem flip_order {k : ℕ} (f g : Fin k → Bool) :
    code (flip f) < code (flip g) ↔ code g < code f := by
  simpa [code, List.map_ofFn, flip, Function.comp_def] using
    reverse_codes (List.ofFn f) (List.ofFn g) (by simp)

theorem rank_sum {k : ℕ} (f : Fin k → Bool) :
    rowRank f + rowRank (flip f) + 1 = 2 ^ k := by
  classical
  let all := (Finset.univ : Finset (Fin k → Bool))
  let lt := all.filter (fun g => code g < code f)
  let gt := all.filter (fun g => code f < code g)
  have hf : f ∉ lt := by simp [lt]
  have hrest : all.filter (fun g => ¬ code f < code g) = insert f lt := by
    ext g
    simp only [all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, lt]
    constructor
    · intro hn
      rcases lt_or_eq_of_le (le_of_not_gt hn) with h | h
      · exact Or.inr h
      · exact Or.inl (code_injective h)
    · rintro (rfl | h)
      · exact lt_irrefl _
      · exact not_lt_of_gt h
  have hflip : gt.card = rowRank (flip f) := by
    apply Finset.card_equiv flip
    intro i
    change (i ∈ all.filter (fun g => code f < code g)) ↔
      flip i ∈ Finset.univ.filter (fun g => code g < code (flip f))
    simpa only [all, Finset.mem_filter, Finset.mem_univ, true_and] using (flip_order i f).symm
  have h := Finset.card_filter_add_card_filter_not (s := all) (fun g => code f < code g)
  rw [hrest, Finset.card_insert_of_notMem hf] at h
  change gt.card + (lt.card + 1) = all.card at h
  rw [hflip] at h
  have hall : all.card = 2 ^ k := by simp [all]
  change lt.card + rowRank (flip f) + 1 = 2 ^ k
  omega

/-! Ranks are distinct, so `rowRank` is a bijection of a row onto `0, ..., 2^k - 1`. -/

theorem rank_lt_of_lt {k : ℕ} {f g : Fin k → Bool} (h : code f < code g) :
    rowRank f < rowRank g := by
  unfold rowRank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨f, ?_, ?_⟩
    · simpa [code] using h
    · simp
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact lt_trans hu h

theorem rank_injective {k : ℕ} : Function.Injective (@rowRank k) := by
  intro f g h
  rcases lt_trichotomy (code f) (code g) with hlt | heq | hgt
  · exact absurd h (rank_lt_of_lt hlt).ne
  · exact code_injective heq
  · exact absurd h (rank_lt_of_lt hgt).ne'

theorem rank_lt {k : ℕ} (f : Fin k → Bool) : rowRank f < 2 ^ k := by
  have h := rank_sum f
  omega

theorem bits_injective {k x y : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : bits k x = bits k y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · exact congrFun h ⟨i, hi⟩
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

theorem bits_reflect {k x : ℕ} (hx : x < 2 ^ k) :
    bits k (2 ^ k - 1 - x) = flip (bits k x) := by
  funext i
  have he : 2 ^ k - 1 - x = 2 ^ k - (x + 1) := by omega
  rw [he]
  simpa [bits, flip, i.isLt] using Nat.testBit_two_pow_sub_succ hx i.val

theorem row_surj {k y : ℕ} (hy : y < 2 ^ k) : ∃ x, x < 2 ^ k ∧ rowRank (bits k x) = y := by
  let g : Fin (2 ^ k) → Fin (2 ^ k) := fun x => ⟨rowRank (bits k x.val), rank_lt _⟩
  have hg : Function.Injective g := by
    intro x x' h
    have h1 : rowRank (bits k x.val) = rowRank (bits k x'.val) := congrArg Fin.val h
    exact Fin.ext (bits_injective x.isLt x'.isLt (rank_injective h1))
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hg ⟨y, hy⟩
  exact ⟨x.val, x.isLt, congrArg Fin.val hx⟩

/-! Rows of the natural numbers. -/

theorem log_row {k x : ℕ} (hx : x < 2 ^ k) : Nat.log 2 (2 ^ k + x) = k := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · omega
  · rw [pow_succ]
    omega

theorem row_decomp {n : ℕ} (hn : n ≠ 0) : ∃ k x, x < 2 ^ k ∧ n = 2 ^ k + x := by
  refine ⟨Nat.log 2 n, n - 2 ^ Nat.log 2 n, ?_, ?_⟩
  · have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [Nat.pow_succ] at h1
    omega
  · have h2 := Nat.pow_log_le_self 2 hn
    omega

theorem a209861_row {k x : ℕ} (hx : x < 2 ^ k) :
    a209861 (2 ^ k + x) = 2 ^ k + rowRank (bits k x) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold a209861
  rw [if_neg (by omega), log_row hx, Nat.add_sub_cancel_left]

theorem a054429_row {k x : ℕ} (hx : x < 2 ^ k) :
    a054429 (2 ^ k + x) = 2 ^ k + (2 ^ k - 1 - x) := by
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold a054429
  rw [if_neg (by omega), log_row hx]
  omega

theorem comm (m : ℕ) : a209861 (a054429 m) = a054429 (a209861 m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [a209861, a054429]
  obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m ≠ 0)
  have hx' : 2 ^ k - 1 - x < 2 ^ k := by omega
  have hr := rank_lt (bits k x)
  rw [a054429_row hx, a209861_row hx', a209861_row hx, a054429_row hr, bits_reflect hx]
  have hs := rank_sum (bits k x)
  omega

theorem surj (n : ℕ) : ∃ m, a209861 m = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by simp [a209861]⟩
  obtain ⟨k, y, hy, rfl⟩ := row_decomp (by omega : n ≠ 0)
  obtain ⟨x, hx, hxy⟩ := row_surj hy
  exact ⟨2 ^ k + x, by rw [a209861_row hx, hxy]⟩

theorem a209861_zero : a209861 0 = 0 := by
  simp [a209861]

theorem inj {m m' : ℕ} (h : a209861 m = a209861 m') : m = m' := by
  rcases Nat.eq_zero_or_pos m with rfl | hm <;> rcases Nat.eq_zero_or_pos m' with rfl | hm'
  · rfl
  · obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m' ≠ 0)
    rw [a209861_row hx, a209861_zero] at h
    have := Nat.two_pow_pos k
    omega
  · obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m ≠ 0)
    rw [a209861_row hx, a209861_zero] at h
    have := Nat.two_pow_pos k
    omega
  · obtain ⟨k, x, hx, rfl⟩ := row_decomp (by omega : m ≠ 0)
    obtain ⟨k', x', hx', rfl⟩ := row_decomp (by omega : m' ≠ 0)
    rw [a209861_row hx, a209861_row hx'] at h
    have hk : k = k' := by
      have h1 := log_row (rank_lt (bits k x))
      have h2 := log_row (rank_lt (bits k' x'))
      rw [h] at h1
      omega
    subst hk
    have hr : rowRank (bits k x) = rowRank (bits k x') := by omega
    rw [bits_injective hx hx' (rank_injective hr)]

theorem a_eq {m n : ℕ} (h : a209861 m = n) : a n = m := by
  have hs : {m' : ℕ | a209861 m' = n} = {m} := by
    ext m'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h' => inj (h'.trans h.symm), fun h' => h' ▸ h⟩
  unfold a
  rw [hs, csInf_singleton]

end RowReflection862

open OMA.S_oeis_a209862 in
theorem OMA.solution : type_of% @OMA.S_oeis_a209862.main := by
  intro n
  obtain ⟨m, rfl⟩ := RowReflection862.surj n
  have h1 : a (a209861 m) = m := RowReflection862.a_eq rfl
  have h2 : a (a209861 (a054429 m)) = a054429 m := RowReflection862.a_eq rfl
  rw [← RowReflection862.comm m, h2, h1]
