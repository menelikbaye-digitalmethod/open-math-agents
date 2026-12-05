import OMAStatements.S_oeis_a368281
import Mathlib

namespace OMA.P_oeis_a368281

open OMA.S_oeis_a368281

/-!
## Part 1: Properties of `sigma` and `word`
-/

private lemma sigma_is01 (n c : ℕ) : ∀ x ∈ sigma n c, x = 0 ∨ x = 1 := by
  intro x hx
  unfold sigma at hx
  split_ifs at hx
  · rw [List.mem_replicate] at hx; exact Or.inr hx.2
  · rw [List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma word_is01 (n m : ℕ) : ∀ x ∈ word n m, x = 0 ∨ x = 1 := by
  induction m with
  | zero =>
    intro x hx
    simp only [word, List.mem_singleton] at hx
    exact Or.inr hx
  | succ m ih =>
    intro x hx
    simp only [word, List.mem_flatMap] at hx
    rcases hx with ⟨c, _, hc⟩
    exact sigma_is01 n c x hc

private lemma sigma_length (n c : ℕ) (hc : c = 0 ∨ c = 1) :
    (sigma n c).length = n + c := by
  unfold sigma
  rcases hc with rfl | rfl <;> simp

private lemma sigma_sum (n c : ℕ) : (sigma n c).sum = n := by
  unfold sigma
  split_ifs <;> simp [List.sum_replicate]

private lemma flatMap_sigma_length (n : ℕ) (L : List ℕ) (h01 : ∀ x ∈ L, x = 0 ∨ x = 1) :
    (L.flatMap (sigma n)).length = n * L.length + L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ha : a = 0 ∨ a = 1 := h01 a (List.mem_cons_self ..)
    have ht : ∀ x ∈ t, x = 0 ∨ x = 1 := fun x hx => h01 x (List.mem_cons_of_mem a hx)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.sum_cons,
      sigma_length n a ha, ih ht]
    ring

private lemma flatMap_sigma_sum (n : ℕ) (L : List ℕ) :
    (L.flatMap (sigma n)).sum = n * L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.sum_append, List.length_cons, sigma_sum, ih]
    ring

private lemma flatMap_isPrefix {α β : Type*} (f : α → List β) {l₁ l₂ : List α}
    (h : l₁ <+: l₂) : l₁.flatMap f <+: l₂.flatMap f := by
  rcases h with ⟨t, rfl⟩
  exact ⟨t.flatMap f, by rw [List.flatMap_append]⟩

private lemma word_isPrefix_succ (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    word n m <+: word n (m + 1) := by
  induction m with
  | zero =>
    simp only [word, List.flatMap_cons, List.flatMap_nil, List.append_nil, sigma]
    rw [if_neg (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨List.replicate k 1 ++ [0], by simp [List.replicate_succ]⟩
  | succ m ih =>
    exact flatMap_isPrefix (sigma n) ih

private lemma word_isPrefix_le (n : ℕ) (hn : 1 ≤ n) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    word n m₁ <+: word n m₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (word_isPrefix_succ n hn _)

private lemma word_head_one (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    ∃ t, word n m = 1 :: t := by
  have hp := word_isPrefix_le n hn (Nat.zero_le m)
  rcases hp with ⟨t, ht⟩
  exact ⟨t, by simpa [word] using ht.symm⟩

private lemma word_length_ge (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    m + 1 ≤ (word n m).length := by
  induction m with
  | zero => simp [word]
  | succ m ih =>
    rw [word, flatMap_sigma_length n _ (word_is01 n m)]
    obtain ⟨t, ht⟩ := word_head_one n hn m
    have hsum : 1 ≤ (word n m).sum := by rw [ht]; simp
    have hmul : (word n m).length ≤ n * (word n m).length := Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma list_getD_of_isPrefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₂.getD i 0 = l₁.getD i 0 := by
  rcases h with ⟨t, rfl⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma list_take_of_isPrefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {k : ℕ} (hk : k ≤ l₁.length) :
    l₂.take k = l₁.take k := by
  rcases h with ⟨t, rfl⟩
  rw [List.take_append_of_le_length hk]

private lemma word_getD_eq (n : ℕ) (hn : 1 ≤ n) {m₁ m₂ i : ℕ} (hm : m₁ ≤ m₂) (hi : i < (word n m₁).length) :
    (word n m₂).getD i 0 = (word n m₁).getD i 0 :=
  list_getD_of_isPrefix (word_isPrefix_le n hn hm) hi

private lemma T_eq_word_getD (n : ℕ) (hn : 1 ≤ n) {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    T n j = (word n m).getD (j - 1) 0 := by
  unfold T
  have hlt : j - 1 < (word n j).length := by have := word_length_ge n hn j; omega
  exact (word_getD_eq n hn hjm hlt).symm

private lemma take_succ_sum (L : List ℕ) (k : ℕ) (hk : k < L.length) :
    (L.take (k + 1)).sum = (L.take k).sum + L.getD k 0 := by
  have htake : L.take (k + 1) = L.take k ++ [L[k]] := List.take_succ_eq_append_getElem hk
  rw [htake, List.sum_append, List.sum_singleton, List.getD_eq_getElem _ _ hk]

private lemma sum_T_eq_take_sum (n : ℕ) (hn : 1 ≤ n) (k m : ℕ) (hkm : k ≤ m) :
    (∑ j ∈ Finset.Icc 1 k, T n j) = ((word n m).take k).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm, ih (by omega)]
    rw [T_eq_word_getD n hn (by omega) hkm]
    have hlt : k < (word n m).length := by have := word_length_ge n hn m; omega
    rw [take_succ_sum (word n m) k hlt]
    simp

/-!
## Part 2: Exact prefix decomposition of `L.flatMap (sigma n)`
-/

private lemma flatMap_take_decomp (n : ℕ) (hn : 1 ≤ n) :
    ∀ (L : List ℕ) (k : ℕ), 1 ≤ k → k ≤ (L.flatMap (sigma n)).length →
      ∃ m t : ℕ, m < L.length ∧ 1 ≤ t ∧ t ≤ (sigma n (L.getD m 0)).length ∧
        k = ((L.take m).flatMap (sigma n)).length + t ∧
        (L.flatMap (sigma n)).take k =
          (L.take m).flatMap (sigma n) ++ (sigma n (L.getD m 0)).take t ∧
        (L.flatMap (sigma n)).take (k - 1) =
          (L.take m).flatMap (sigma n) ++ (sigma n (L.getD m 0)).take (t - 1) := by
  intro L
  induction L with
  | nil =>
    intro k hk1 hkle
    simp at hkle; omega
  | cons a L' ih =>
    intro k hk1 hkle
    simp only [List.flatMap_cons, List.length_append] at hkle
    by_cases hka : k ≤ (sigma n a).length
    · refine ⟨0, k, by simp, hk1, by simpa using hka, by simp, ?_, ?_⟩
      · simp only [List.take_zero, List.flatMap_nil, List.nil_append, List.flatMap_cons,
          List.getD_cons_zero]
        exact List.take_append_of_le_length hka
      · simp only [List.take_zero, List.flatMap_nil, List.nil_append, List.flatMap_cons,
          List.getD_cons_zero]
        exact List.take_append_of_le_length (by omega)
    · have hk'1 : 1 ≤ k - (sigma n a).length := by omega
      have hk'le : k - (sigma n a).length ≤ (L'.flatMap (sigma n)).length := by omega
      obtain ⟨m, t, hm, ht1, htle, hkeq, htk, htk1⟩ := ih (k - (sigma n a).length) hk'1 hk'le
      refine ⟨m + 1, t, by simp; omega, ht1, by simpa using htle, ?_, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]
        omega
      · simp only [List.take_succ_cons, List.flatMap_cons, List.getD_cons_succ]
        rw [List.take_append, List.take_of_length_le (by omega), List.append_assoc, htk]
      · simp only [List.take_succ_cons, List.flatMap_cons, List.getD_cons_succ]
        have hsub : k - 1 - (sigma n a).length = k - (sigma n a).length - 1 := by omega
        rw [List.take_append, List.take_of_length_le (by omega), List.append_assoc, hsub, htk1]

private lemma sigma_take_sum_le (n c t : ℕ) (ht : t ≤ n) :
    ((sigma n c).take t).sum = t := by
  unfold sigma
  split_ifs
  · rw [List.take_replicate, Nat.min_eq_left ht, List.sum_replicate]; simp
  · rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
      Nat.min_eq_left ht, List.sum_replicate]; simp

private lemma sigma_take_sum_succ (n : ℕ) :
    ((sigma n 1).take (n + 1)).sum = n := by
  have hlen : (sigma n 1).length = n + 1 := sigma_length n 1 (Or.inr rfl)
  rw [List.take_of_length_le (by omega), sigma_sum]

/-- The partial sum `S n k = ∑_{j=1}^k T n j` satisfies the Hofstadter-like recurrence
`S n k = k - S n (S n (k - 1) / n)` for all `n ≥ 1` and `k ≥ 1`! -/
private lemma sum_T_recurrence (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ Finset.Icc 1 k, T n j) =
      k - (∑ j ∈ Finset.Icc 1 ((∑ j ∈ Finset.Icc 1 (k - 1), T n j) / n), T n j) := by
  let L := word n k
  have h01 : ∀ x ∈ L, x = 0 ∨ x = 1 := word_is01 n k
  have hflat : L.flatMap (sigma n) = word n (k + 1) := rfl
  have hkle : k ≤ (L.flatMap (sigma n)).length := by
    rw [hflat]; have := word_length_ge n hn (k + 1); omega
  obtain ⟨m, t, hm_lt, ht1, htle, hkeq, htk, htk1⟩ := flatMap_take_decomp n hn L k hk hkle
  have h01_take : ∀ x ∈ L.take m, x = 0 ∨ x = 1 := fun x hx => h01 x (List.mem_of_mem_take hx)
  have hlen_take : (L.take m).length = m := List.length_take_of_le (by omega)
  have hflat_len : ((L.take m).flatMap (sigma n)).length = n * m + (L.take m).sum := by
    rw [flatMap_sigma_length n _ h01_take, hlen_take]
  have hflat_sum : ((L.take m).flatMap (sigma n)).sum = n * m := by
    rw [flatMap_sigma_sum, hlen_take]
  have hSk : (∑ j ∈ Finset.Icc 1 k, T n j) = n * m + ((sigma n (L.getD m 0)).take t).sum := by
    rw [sum_T_eq_take_sum n hn k (k + 1) (by omega), ← hflat, htk, List.sum_append, hflat_sum]
  have hSk1 : (∑ j ∈ Finset.Icc 1 (k - 1), T n j) = n * m + ((sigma n (L.getD m 0)).take (t - 1)).sum := by
    rw [sum_T_eq_take_sum n hn (k - 1) (k + 1) (by omega), ← hflat, htk1, List.sum_append, hflat_sum]
  have hk_val : k = n * m + (L.take m).sum + t := by omega
  have hm_le_k : m ≤ k := by
    have : m ≤ n * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hc01 : L.getD m 0 = 0 ∨ L.getD m 0 = 1 := by
    rw [List.getD_eq_getElem _ _ hm_lt]
    exact h01 _ (List.getElem_mem hm_lt)
  have hSm : (∑ j ∈ Finset.Icc 1 m, T n j) = (L.take m).sum :=
    sum_T_eq_take_sum n hn m k hm_le_k
  by_cases htn : t ≤ n
  · have hs1 : ((sigma n (L.getD m 0)).take t).sum = t := sigma_take_sum_le n _ t htn
    have hs2 : ((sigma n (L.getD m 0)).take (t - 1)).sum = t - 1 := sigma_take_sum_le n _ (t - 1) (by omega)
    have hdiv : (∑ j ∈ Finset.Icc 1 (k - 1), T n j) / n = m := by
      rw [hSk1, hs2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv, hSm, hSk, hs1, hk_val]
    omega
  · have hclen := sigma_length n (L.getD m 0) hc01
    have hc1 : L.getD m 0 = 1 := by rcases hc01 with h | h <;> omega
    have ht_eq : t = n + 1 := by omega
    have hs1 : ((sigma n (L.getD m 0)).take t).sum = n := by rw [hc1, ht_eq]; exact sigma_take_sum_succ n
    have hs2 : ((sigma n (L.getD m 0)).take (t - 1)).sum = n := by
      have : t - 1 = n := by omega
      rw [this]; exact sigma_take_sum_le n _ n le_rfl
    have hdiv : (∑ j ∈ Finset.Icc 1 (k - 1), T n j) / n = m + 1 := by
      rw [hSk1, hs2, show n * m + n = n * (m + 1) by ring, Nat.mul_div_cancel_left _ (by omega)]
    have hm1_le_k : m + 1 ≤ k := by
      have : m ≤ n * m := Nat.le_mul_of_pos_left m (by omega)
      omega
    have hSm1 : (∑ j ∈ Finset.Icc 1 (m + 1), T n j) = (L.take m).sum + 1 := by
      rw [sum_T_eq_take_sum n hn (m + 1) k hm1_le_k, take_succ_sum L m hm_lt, hc1]
    rw [hdiv, hSm1, hSk, hs1, hk_val, ht_eq]
    omega

/-!
## Part 3: Properties of `bSeq` / `b` and strong induction
-/

private lemma bSeq_length (n k : ℕ) : (bSeq n k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bSeq, ih]

private lemma bSeq_getD_le (n : ℕ) : ∀ {j k : ℕ}, j ≤ k → (bSeq n k).getD j 0 = b n j := by
  intro j k hjk
  induction k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rfl
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm; rfl
    · unfold bSeq
      have hle : j ≤ m := by omega
      have hlt : j < (bSeq n m).length := by rw [bSeq_length]; omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using ih hle

private lemma b_zero (n : ℕ) : b n 0 = 0 := rfl

private lemma b_le_self (n : ℕ) : ∀ k : ℕ, b n k ≤ k := by
  intro k
  cases k with
  | zero => simp [b, bSeq]
  | succ k =>
    unfold b bSeq
    have hlen : (bSeq n k).length = k + 1 := bSeq_length n k
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (bSeq n k).length ≤ k + 1),
      hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    omega

private lemma b_succ (n : ℕ) (hn : 1 ≤ n) (k : ℕ) :
    b n (k + 1) = (k + 1) - b n (b n k / n) := by
  unfold b
  simp only [bSeq]
  have hlen : (bSeq n k).length = k + 1 := bSeq_length n k
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega : (bSeq n k).length ≤ k + 1),
    hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  change (k + 1) - (bSeq n k).getD (b n k / n) 0 = (k + 1) - b n (b n k / n)
  have hle : b n k / n ≤ k := le_trans (Nat.div_le_self _ _) (b_le_self n k)
  rw [bSeq_getD_le n hle]

private lemma proof_main : type_of% @OMA.S_oeis_a368281.main := by
  intro n hn k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [b_zero]
    | succ k =>
      rw [sum_T_recurrence n hn (k + 1) (by omega), Nat.add_sub_cancel, b_succ n hn k]
      have hprev : (∑ j ∈ Finset.Icc 1 k, T n j) = b n k := ih k (by omega)
      rw [hprev]
      have hlt : b n k / n < k + 1 := by
        have := Nat.div_le_self (b n k) n
        have := b_le_self n k
        omega
      rw [ih (b n k / n) hlt]

end OMA.P_oeis_a368281

theorem OMA.solution : type_of% @OMA.S_oeis_a368281.main :=
  OMA.P_oeis_a368281.proof_main
