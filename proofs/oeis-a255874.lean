import OMAStatements.S_oeis_a255874
-- Credit: @LordMike. Shortened from the proof by @ceejcake.
open Finset Nat


/-!
Split the subsets of `{c, ..., M-1}` by their least element. With `V c` (resp. `W c`) the number
of subsets of `{c, ..., M-1}` containing `c` whose largest gap is at most `k` (resp. exactly `k`),
removing the least element gives linear recursions for `V` and `W`, and `T(n, k)` is the sum of
`W c` over `c`. Solving them for `k = 1`, `k = 2` and for `2k > n` gives the three claims.
-/

namespace A255874Proof

open OMA.S_oeis_a255874

private theorem maxGap_singleton (c : ℕ) : maxGap (insert c ∅) = 0 := by
  unfold maxGap
  rw [insert_empty, sort_singleton]
  rfl

private theorem maxGap_insert2 (c d : ℕ) (t : Finset ℕ) (hcd : c < d) (ht : ∀ x ∈ t, d < x) :
    maxGap (insert c (insert d t)) = max (d - c) (maxGap (insert d t)) := by
  unfold maxGap
  have h1 : ∀ b ∈ insert d t, c ≤ b := by
    intro b hb
    rcases mem_insert.1 hb with rfl | hb
    · omega
    · have := ht b hb
      omega
  have h2 : c ∉ insert d t := by
    intro hb
    have := h1 c hb
    rcases mem_insert.1 hb with h | hb
    · omega
    · have := ht c hb
      omega
  have h3 : ∀ b ∈ t, d ≤ b := fun b hb => le_of_lt (ht b hb)
  have h4 : d ∉ t := fun hb => lt_irrefl d (ht d hb)
  rw [sort_insert (· ≤ ·) h1 h2, sort_insert (· ≤ ·) h3 h4]
  rfl

private theorem split_min (F : Finset ℕ → ℕ) : ∀ m c M : ℕ, c + m = M →
    ∑ t ∈ (Ico c M).powerset, F t =
      F ∅ + ∑ b ∈ Ico c M, ∑ t ∈ (Ico (b + 1) M).powerset, F (insert b t)
  | 0, c, M, h => by
    subst h
    simp
  | m + 1, c, M, h => by
    have hlt : c < M := by omega
    rw [← insert_Ico_add_one_left_eq_Ico hlt, sum_powerset_insert (by simp),
      sum_insert (by simp), split_min F m (c + 1) M (by omega)]
    ring

private theorem mg_bound (M : ℕ) (t : Finset ℕ) : ∀ c : ℕ, (∀ x ∈ t, c < x ∧ x < M) → c < M →
    maxGap (insert c t) + c ≤ M - 1 := by
  induction t using induction_on_min with
  | empty =>
    intro c _ hc
    rw [maxGap_singleton]
    omega
  | insert a s has ih =>
    intro c hx hc
    have hca := hx a (mem_insert_self a s)
    rw [maxGap_insert2 c a s hca.1 has]
    have := ih a (fun x hxs => ⟨has x hxs, (hx x (mem_insert_of_mem hxs)).2⟩) hca.2
    have := max_le (show a - c ≤ M - 1 - c by omega) (show maxGap (insert a s) ≤ M - 1 - c by omega)
    omega

private def V (k M c : ℕ) : ℕ :=
  ∑ t ∈ (Ico (c + 1) M).powerset, if maxGap (insert c t) ≤ k then 1 else 0

private def W (k M c : ℕ) : ℕ :=
  ∑ t ∈ (Ico (c + 1) M).powerset, if maxGap (insert c t) = k then 1 else 0

private theorem ite_max_le (a b k : ℕ) :
    (if max a b ≤ k then 1 else 0 : ℕ) = if a ≤ k then (if b ≤ k then 1 else 0) else 0 := by
  simp only [max_le_iff]
  split_ifs <;> omega

private theorem ite_max_eq (a b k : ℕ) :
    (if max a b = k then 1 else 0 : ℕ) =
      if a = k then (if b ≤ k then 1 else 0) else if a < k then (if b = k then 1 else 0) else 0 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    split_ifs <;> omega
  · rw [max_eq_left h]
    split_ifs <;> omega

private theorem V_rec (k M c : ℕ) (hc : c + 1 ≤ M) :
    V k M c = 1 + ∑ d ∈ Ico (c + 1) M, if d - c ≤ k then V k M d else 0 := by
  unfold V
  rw [split_min _ (M - (c + 1)) (c + 1) M (by omega), maxGap_singleton, if_pos (zero_le k)]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [mem_Ico] at hd
  have : ∀ t ∈ (Ico (d + 1) M).powerset,
      (if maxGap (insert c (insert d t)) ≤ k then 1 else 0 : ℕ) =
        if d - c ≤ k then (if maxGap (insert d t) ≤ k then 1 else 0) else 0 := by
    intro t ht
    rw [mem_powerset] at ht
    rw [maxGap_insert2 c d t (by omega) (fun x hx => (mem_Ico.1 (ht hx)).1), ite_max_le]
  rw [sum_congr rfl this]
  split_ifs
  · rfl
  · simp

private theorem W_rec (k M c : ℕ) (hc : c + 1 ≤ M) (hk : 1 ≤ k) :
    W k M c = ∑ d ∈ Ico (c + 1) M,
      if d - c = k then V k M d else if d - c < k then W k M d else 0 := by
  unfold W V
  rw [split_min _ (M - (c + 1)) (c + 1) M (by omega), maxGap_singleton, if_neg (by omega),
    zero_add]
  apply sum_congr rfl
  intro d hd
  rw [mem_Ico] at hd
  have : ∀ t ∈ (Ico (d + 1) M).powerset,
      (if maxGap (insert c (insert d t)) = k then 1 else 0 : ℕ) =
        if d - c = k then (if maxGap (insert d t) ≤ k then 1 else 0)
        else if d - c < k then (if maxGap (insert d t) = k then 1 else 0) else 0 := by
    intro t ht
    rw [mem_powerset] at ht
    rw [maxGap_insert2 c d t (by omega) (fun x hx => (mem_Ico.1 (ht hx)).1), ite_max_eq]
  rw [sum_congr rfl this]
  split_ifs
  · rfl
  · rfl
  · simp

private theorem T_eq (n k : ℕ) (hk : 1 ≤ k) :
    T n k = ∑ c ∈ Ico 1 (n + 2), W k (n + 2) c := by
  unfold T W
  rw [card_filter, show Icc 1 (n + 1) = Ico 1 (n + 2) by ext x; simp; omega,
    split_min _ (n + 1) 1 (n + 2) (by omega)]
  rw [if_neg (by simp), zero_add]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro t ht
  rw [mem_powerset] at ht
  by_cases h0 : t = ∅
  · subst h0
    rw [maxGap_singleton, if_neg (by omega), if_neg (by omega)]
  · have hct : c ∉ t := fun h => by
      have := mem_Ico.1 (ht h)
      omega
    have hcard : 1 < (insert c t).card := by
      rw [card_insert_of_notMem hct]
      have := nonempty_iff_ne_empty.2 h0
      have := card_pos.2 this
      omega
    simp only [hcard, true_and]

private theorem V_full (k M c : ℕ) (hc : c < M) (hk : M - 1 - c ≤ k) :
    V k M c = 2 ^ (M - 1 - c) := by
  unfold V
  rw [sum_congr rfl (g := fun _ => 1)]
  · rw [sum_const, card_powerset, card_Ico, smul_eq_mul, mul_one]
    congr 1
    omega
  · intro t ht
    rw [mem_powerset] at ht
    have := mg_bound M t c (fun x hx => by have := mem_Ico.1 (ht hx); omega) hc
    rw [if_pos (by omega)]

private theorem W_zero (k M c : ℕ) (hk : 1 ≤ k) (h : M ≤ c + k) : W k M c = 0 := by
  unfold W
  apply sum_eq_zero
  intro t ht
  rw [mem_powerset] at ht
  rw [if_neg]
  by_cases hcM : c < M
  · have := mg_bound M t c (fun x hx => by have := mem_Ico.1 (ht hx); omega) hcM
    omega
  · have : t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have := mem_Ico.1 (ht hx)
      omega
    subst this
    rw [maxGap_singleton]
    omega

/-! ### The limiting tail -/

private theorem W_tail (k M c : ℕ) (hk : 1 ≤ k) (hc : 1 ≤ c) (hcM : c + k + 1 ≤ M)
    (hM : M ≤ 2 * k + 1) :
    W k M c = 2 ^ (M - 1 - c - k) + ∑ d ∈ Ico (c + 1) M, W k M d := by
  rw [W_rec k M c (by omega) hk]
  have : ∀ d ∈ Ico (c + 1) M,
      (if d - c = k then V k M d else if d - c < k then W k M d else 0) =
        (if d = c + k then 2 ^ (M - 1 - c - k) else 0) + W k M d := by
    intro d hd
    rw [mem_Ico] at hd
    by_cases h1 : d - c = k
    · have hd' : d = c + k := by omega
      rw [if_pos h1, if_pos hd', V_full k M d (by omega) (by omega), W_zero k M d hk (by omega)]
      subst hd'
      congr 1
      omega
    · rw [if_neg h1, if_neg (show ¬ d = c + k by omega), zero_add]
      by_cases h2 : d - c < k
      · rw [if_pos h2]
      · rw [if_neg h2, W_zero k M d hk (by omega)]
  rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq',
    if_pos (mem_Ico.2 ⟨by omega, by omega⟩)]

private theorem S_tail (k M : ℕ) (hk : 1 ≤ k) (hM : M ≤ 2 * k + 1) : ∀ m c : ℕ,
    c + k + m + 1 = M → 1 ≤ c → ∑ d ∈ Ico c M, W k M d = (m + 1) * 2 ^ m
  | 0, c, h, hc => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W_tail k M c hk hc (by omega) hM]
    have : ∑ d ∈ Ico (c + 1) M, W k M d = 0 :=
      sum_eq_zero (fun d hd => W_zero k M d hk (by have := mem_Ico.1 hd; omega))
    rw [this, show M - 1 - c - k = 0 by omega]
    rfl
  | m + 1, c, h, hc => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W_tail k M c hk hc (by omega) hM,
      S_tail k M hk hM m (c + 1) (by omega) (by omega), show M - 1 - c - k = m + 1 by omega]
    ring

private theorem tail (j : ℕ) : ∀ n : ℕ, 2 * j + 1 ≤ n → T n (n - j) = a001787 (j + 1) := by
  intro n hn
  rw [T_eq n (n - j) (by omega), S_tail (n - j) (n + 2) (by omega) (by omega) j 1 (by omega) le_rfl]
  unfold a001787
  rw [Nat.add_sub_cancel]

/-! ### Column 1 -/

private theorem V1 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M → V 1 M c = r + 1
  | 0, c, h => by
    rw [V_rec 1 M c (by omega), show c + 1 = M by omega, Ico_self, sum_empty]
    norm_num
  | r + 1, c, h => by
    rw [V_rec 1 M c (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      if_pos (by omega), V1 M r (c + 1) (by omega)]
    have : ∑ d ∈ Ico (c + 1 + 1) M, (if d - c ≤ 1 then V 1 M d else 0) = 0 :=
      sum_eq_zero (fun d hd => by
        rw [if_neg]
        have := mem_Ico.1 hd
        omega)
    rw [this]
    ring

private theorem W1 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M → W 1 M c = r
  | 0, c, _ => W_zero 1 M c le_rfl (by omega)
  | r + 1, c, h => by
    rw [W_rec 1 M c (by omega) le_rfl, sum_eq_sum_Ico_succ_bot (by omega),
      if_pos (by omega), V1 M r (c + 1) (by omega)]
    have : ∑ d ∈ Ico (c + 1 + 1) M,
        (if d - c = 1 then V 1 M d else if d - c < 1 then W 1 M d else 0) = 0 :=
      sum_eq_zero (fun d hd => by
        have := mem_Ico.1 hd
        rw [if_neg (by omega), if_neg (by omega)])
    rw [this, add_zero]

private theorem S1 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M →
    (∑ d ∈ Ico c M, W 1 M d) * 2 = r * (r + 1)
  | 0, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W1 M 0 c (by omega),
      show c + 1 = M by omega, Ico_self, sum_empty]
    norm_num
  | r + 1, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W1 M (r + 1) c h, add_mul,
      S1 M r (c + 1) (by omega)]
    ring

private theorem col1 (n : ℕ) (_hn : 1 ≤ n) : T n 1 = a000217 n := by
  have h := S1 (n + 2) n 1 (by omega)
  rw [← T_eq n 1 le_rfl] at h
  unfold a000217
  exact (Nat.div_eq_of_eq_mul_left (by norm_num) h.symm).symm

/-! ### Column 2 -/

private theorem fib_sum (m : ℕ) : partialSums fib m + 1 = fib (m + 2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold partialSums at ih ⊢
    rw [sum_range_succ]
    have h2 : fib (m + 1 + 2) = fib (m + 1) + fib (m + 2) := fib_add_two
    omega

private theorem ps_succ (f : ℕ → ℕ) (m : ℕ) : partialSums f (m + 1) = partialSums f m + f (m + 1) :=
  sum_range_succ _ _

private theorem ps_zero (f : ℕ → ℕ) : partialSums f 0 = f 0 := by
  simp [partialSums]

private theorem V2 (M : ℕ) : ∀ r c : ℕ, c + r + 1 = M → V 2 M c = partialSums fib (r + 1)
  | 0, c, h => by
    rw [V_rec 2 M c (by omega), show c + 1 = M by omega, Ico_self, sum_empty]
    rfl
  | 1, c, h => by
    rw [V_rec 2 M c (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      if_pos (by omega), V2 M 0 (c + 1) (by omega), show c + 1 + 1 = M by omega, Ico_self,
      sum_empty]
    rfl
  | r + 2, c, h => by
    rw [V_rec 2 M c (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      sum_eq_sum_Ico_succ_bot (by omega), if_pos (by omega), if_pos (by omega),
      V2 M (r + 1) (c + 1) (by omega), V2 M r (c + 1 + 1) (by omega)]
    have : ∑ d ∈ Ico (c + 1 + 1 + 1) M, (if d - c ≤ 2 then V 2 M d else 0) = 0 :=
      sum_eq_zero (fun d hd => by
        rw [if_neg]
        have := mem_Ico.1 hd
        omega)
    rw [this, add_zero]
    have e1 : partialSums fib (r + 2 + 1) =
        partialSums fib (r + 1 + 1) + fib (r + 1 + 2) := ps_succ _ (r + 2)
    have e2 := fib_sum (r + 1)
    omega

private theorem W2 (M : ℕ) : ∀ r c : ℕ, c + r + 2 = M →
    W 2 M c = partialSums (partialSums fib) r
  | 0, c, h => by
    rw [W_rec 2 M c (by omega) (by norm_num), sum_eq_sum_Ico_succ_bot (by omega),
      if_neg (by omega), if_pos (by omega), W_zero 2 M (c + 1) (by norm_num) (by omega),
      show c + 1 + 1 = M by omega, Ico_self, sum_empty]
    simp [partialSums]
  | r + 1, c, h => by
    rw [W_rec 2 M c (by omega) (by norm_num), sum_eq_sum_Ico_succ_bot (by omega),
      sum_eq_sum_Ico_succ_bot (by omega), if_neg (by omega), if_pos (by omega),
      if_pos (by omega), W2 M r (c + 1) (by omega), V2 M r (c + 1 + 1) (by omega)]
    have : ∑ d ∈ Ico (c + 1 + 1 + 1) M,
        (if d - c = 2 then V 2 M d else if d - c < 2 then W 2 M d else 0) = 0 :=
      sum_eq_zero (fun d hd => by
        have := mem_Ico.1 hd
        rw [if_neg (by omega), if_neg (by omega)])
    rw [this, add_zero, ps_succ (partialSums fib) r]

private theorem S2 (M : ℕ) : ∀ r c : ℕ, c + r + 2 = M →
    ∑ d ∈ Ico c M, W 2 M d = a014162 r
  | 0, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega),
      W2 M 0 c (by omega), W_zero 2 M (c + 1) (by norm_num) (by omega),
      show c + 1 + 1 = M by omega, Ico_self, sum_empty]
    simp [a014162, partialSums]
  | r + 1, c, h => by
    rw [sum_eq_sum_Ico_succ_bot (by omega), W2 M (r + 1) c h, S2 M r (c + 1) (by omega)]
    unfold a014162
    rw [ps_succ (partialSums (partialSums fib)) r]
    ring

private theorem col2 (n : ℕ) (_hn : 2 ≤ n) : T n 2 = a014162 (n - 1) := by
  rw [T_eq n 2 (by norm_num), S2 (n + 2) (n - 1) 1 (by omega)]

end A255874Proof

open A255874Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a255874.main :=
  ⟨col1, col2, fun j => ⟨2 * j + 1, tail j⟩⟩
