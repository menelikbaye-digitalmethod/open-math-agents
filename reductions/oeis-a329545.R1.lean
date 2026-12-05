import OMAStatements.S_oeis_a329545
import Mathlib

-- Reduction oeis-a329545.R1 of A329545: After a(1) = 1, add the even terms and subtract the odd ones, the result must always be a palindrome. This is the lexicographicall
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined. From a running total `t ≥ 0`, the palindrome
  `P = 1 + 10^(K+1)` (for `t` odd) or `P = 2 + 2 * 10^(K+1)` (for `t` even), with `K` large,
  gives the admissible new even term `P - t` (`pal_d`, `adm_nonempty`);
* the invariant (`inv`) is: no repetitions, positive entries, total `≥ 0` and a palindrome;
* every term is a difference of two palindromes, namely the totals before and after it, so the
  image avoids A104444 (Rémy Sigrist's remark in A329544). Together with positivity and
  injectivity this gives `Set.MapsTo` and `Set.InjOn`.
Surjectivity is split at 100. `H1`: every `m ≤ 100` occurs; all of them occur among the first 181
terms, and the least element of A104444 is 1020. `H2`: every `m > 100` outside A104444 occurs,
which is the open part.
-/

namespace OMA.R_oeis_a329545_R1

open OMA.S_oeis_a329545

/-- The finite range of the permutation claim: every `m` in `[1, 100]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 100 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The open tail of the permutation claim: every `m > 100` outside A104444 occurs. -/
def H2 : Prop := ∀ m : ℕ, 100 < m → m ∉ A104444 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- `d + 10^(k+1) * d` is a palindrome for a nonzero digit `d`. -/
theorem pal_d {d k : ℕ} (hd0 : 0 < d) (hd : d < 10) : Pal (d + 10 ^ (k + 1) * d) := by
  unfold Pal
  have h1 : Nat.digits 10 (10 ^ k * d) = List.replicate k 0 ++ [d] := by
    rw [Nat.digits_base_pow_mul (by norm_num) hd0, Nat.digits_of_lt 10 d (by omega) hd]
  have h2 : Nat.digits 10 (d + 10 ^ (k + 1) * d) = d :: (List.replicate k 0 ++ [d]) := by
    have e : d + 10 ^ (k + 1) * d = d + 10 * (10 ^ k * d) := by ring
    rw [e, Nat.digits_add 10 (by norm_num) d _ hd (Or.inl (by omega)), h1]
  rw [h2]
  simp [List.reverse_append, List.reverse_replicate]

theorem total_cons (v : ℕ) {l : List ℕ} (hl : l ≠ []) : total (v :: l) = total l + signed v := by
  unfold total
  rw [List.dropLast_cons_of_ne_nil hl, List.map_cons, List.sum_cons]
  ring

/-- From a nonnegative total there is always an admissible new term. -/
theorem adm_nonempty (l : List ℕ) (hT : 0 ≤ total l) :
    {v : ℕ | 0 < v ∧ v ∉ l ∧ 0 ≤ total l + signed v ∧
      Pal (total l + signed v).toNat}.Nonempty := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ, total l = t := ⟨(total l).toNat, (Int.toNat_of_nonneg hT).symm⟩
  set K := t + l.sum + 1 with hK
  have hKlt : K < 10 ^ K := Nat.lt_pow_self (by norm_num)
  have hpow : 10 ^ (K + 1) = 10 * 10 ^ K := by ring
  obtain ⟨P, hPal, hPpar, hPbig⟩ : ∃ P : ℕ, Pal P ∧ P % 2 = t % 2 ∧ t + l.sum + 1 < P := by
    rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨2 + 10 ^ (K + 1) * 2, pal_d (by norm_num) (by norm_num), ?_, ?_⟩
      · rw [hpow]; omega
      · rw [hpow]; omega
    · refine ⟨1 + 10 ^ (K + 1) * 1, pal_d (by norm_num) (by norm_num), ?_, ?_⟩
      · rw [hpow]; omega
      · rw [hpow]; omega
  have hev : (P - t) % 2 = 0 := by omega
  have hsum : (t : ℤ) + ((P - t : ℕ) : ℤ) = (P : ℤ) := by
    push_cast [show t ≤ P by omega]
    ring
  refine ⟨P - t, ?_, ?_, ?_, ?_⟩
  · omega
  · intro hmem
    have := List.le_sum_of_mem hmem
    omega
  · unfold signed
    rw [if_pos hev, ht, hsum]
    positivity
  · unfold signed
    rw [if_pos hev, ht, hsum, Int.toNat_natCast]
    exact hPal

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

/-- The step: the new term is positive, new, and keeps the total a nonnegative palindrome. -/
theorem next_spec (l : List ℕ) (hT : 0 ≤ total l) :
    0 < next l ∧ next l ∉ l ∧ 0 ≤ total l + signed (next l) ∧
      Pal (total l + signed (next l)).toNat :=
  Nat.sInf_mem (adm_nonempty l hT)

/-- The invariant of the walk. -/
theorem inv (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 0 < z) ∧ terms k ≠ [] ∧
    0 ≤ total (terms k) ∧ Pal (total (terms k)).toNat := by
  induction k with
  | zero =>
    refine ⟨by simp [terms], by simp [terms], by simp [terms], ?_, ?_⟩
    · simp [terms, total]
    · simp [terms, total, Pal]
  | succ k ih =>
    obtain ⟨hnd, hpos, hne, hT, hP⟩ := ih
    have hs := next_spec (terms k) hT
    rw [terms_succ]
    refine ⟨List.nodup_cons.mpr ⟨hs.2.1, hnd⟩, ?_, List.cons_ne_nil _ _, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hs.1
      · exact hpos z hz
    · rw [total_cons _ hne]
      exact hs.2.2.1
    · rw [total_cons _ hne]
      exact hs.2.2.2

theorem a_one : a 1 = 1 := rfl

theorem a_succ_succ (k : ℕ) : a (k + 2) = next (terms k) := rfl

/-- `a i` lies in `terms k` for `1 ≤ i ≤ k + 1`. -/
theorem a_mem {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k + 1) : a i ∈ terms k := by
  induction k with
  | zero =>
    have : i = 1 := by omega
    subst this
    simp [a_one, terms]
  | succ k ih =>
    rw [terms_succ]
    rcases Nat.lt_or_ge i (k + 2) with h | h
    · exact List.mem_cons_of_mem _ (ih (by omega))
    · have : i = k + 2 := by omega
      subst this
      rw [a_succ_succ]
      exact List.mem_cons_self

theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n :=
  (inv (n - 1)).2.1 _ (a_mem hn (by omega))

/-- Every term is a difference of two palindromes. -/
theorem a_not_A104444 {n : ℕ} (hn : 1 ≤ n) : a n ∉ A104444 := by
  intro hA
  apply hA
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    exact ⟨1, 0, by simp [Pal], by simp [Pal], by rw [a_one]⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_succ_succ]
    obtain ⟨_, _, _, hT, hP⟩ := inv k
    have hs := next_spec (terms k) hT
    set v := next (terms k)
    set T := total (terms k)
    rcases Nat.even_or_odd v with hv | hv
    · have hv2 : v % 2 = 0 := Nat.even_iff.mp hv
      have hsg : signed v = (v : ℤ) := by unfold signed; rw [if_pos hv2]
      have h3 := hs.2.2.2
      rw [hsg] at h3
      refine ⟨(T + v).toNat, T.toNat, h3, hP, ?_⟩
      omega
    · have hv2 : ¬ v % 2 = 0 := by rw [Nat.odd_iff] at hv; omega
      have hsg : signed v = -(v : ℤ) := by unfold signed; rw [if_neg hv2]
      have h2 := hs.2.2.1
      have h3 := hs.2.2.2
      rw [hsg] at h2 h3
      refine ⟨T.toNat, (T + -(v : ℤ)).toNat, hP, h3, ?_⟩
      omega

theorem a_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hij | hji
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    have hm := a_mem hi (show i ≤ k + 1 by omega)
    rw [h, a_succ_succ] at hm
    exact (next_spec (terms k) (inv k).2.2.2.1).2.1 hm
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
    have hm := a_mem hj (show j ≤ k + 1 by omega)
    rw [← h, a_succ_succ] at hm
    exact (next_spec (terms k) (inv k).2.2.2.1).2.1 hm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329545.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact ⟨a_pos hn, a_not_A104444 hn⟩
  · intro i hi j hj h
    exact a_inj hi hj h
  · intro m hm
    obtain ⟨hm0, hmA⟩ := hm
    rcases Nat.lt_or_ge 100 m with h | h
    · obtain ⟨n, hn, e⟩ := h2 m h hmA
      exact ⟨n, hn, e⟩
    · obtain ⟨n, hn, e⟩ := h1 m hm0 h
      exact ⟨n, hn, e⟩

end OMA.R_oeis_a329545_R1
