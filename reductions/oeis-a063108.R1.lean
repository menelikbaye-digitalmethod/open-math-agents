import OMAStatements.S_oeis_a063108

/-!
At the first crossing of `10^k`, a starting value below it enters with an offset
at most `9^k`. The map is unchanged on offsets inside the leading-one block.
A common orbit point below `10^k` for starts at most `N`, with `9^k ≤ N`,
therefore gives a common point below `2 * 10^k` for starts at most `10^k + N`.
Since `8 * 9^k ≤ 10^k` for `k ≥ 20`, a single finite starting range suffices.
The hypotheses partition that range at `10^19` and have the same meeting bound.
-/

-- Credit: @samyycX

namespace OMA.R_oeis_a063108_R1

open OMA.S_oeis_a063108

/-- The lower portion of the finite base range. -/
def H1 : Prop := ∀ s : ℕ, s < 10 ^ 19 →
  ∃ i j : ℕ, step^[i] s = step^[j] 1 ∧ step^[i] s < 10 ^ 20

/-- The upper portion of the finite base range. -/
def H2 : Prop := ∀ s : ℕ, 10 ^ 19 ≤ s → s ≤ 9 ^ 20 →
  ∃ i j : ℕ, step^[i] s = step^[j] 1 ∧ step^[i] s < 10 ^ 20

lemma step_strict (s : ℕ) : s < step s := by
  have hprod : 0 < prodNonzeroDigits s := by
    unfold prodNonzeroDigits
    apply List.prod_pos
    intro d hd
    exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.mp hd).2)
  unfold step
  omega

lemma prod_bound_list (digits : List ℕ) (h : ∀ d ∈ digits, d ≤ 9) :
    (digits.filter (· ≠ 0)).prod ≤ 9 ^ digits.length := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have hds := ih fun x hx => h x (by simp [hx])
    by_cases hz : d = 0
    · subst d
      simp [pow_succ] at hds ⊢
      omega
    · simp only [List.filter_cons, ne_eq, hz, not_false_eq_true, decide_true, ↓reduceIte,
        List.prod_cons, List.length_cons, pow_succ]
      simpa [mul_comm] using Nat.mul_le_mul hd hds

lemma step_bound {k s : ℕ} (hs : s < 10 ^ k) : step s ≤ s + 9 ^ k := by
  have hlen : (Nat.digits 10 s).length ≤ k :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) s).2 hs
  have hp := prod_bound_list (Nat.digits 10 s) (fun _ hd =>
    Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < (10 : ℕ)) hd))
  exact Nat.add_le_add_left (hp.trans (Nat.pow_le_pow_right (by decide) hlen)) s

lemma step_shift {k s : ℕ} (hs : s < 10 ^ k) :
    step (10 ^ k + s) = 10 ^ k + step s := by
  have hlen : (Nat.digits 10 s).length ≤ k :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) s).2 hs
  have hd := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := k - (Nat.digits 10 s).length) (m := 1) (n := s)
    (by decide) (by decide)
  rw [Nat.add_sub_of_le hlen, mul_one, add_comm s] at hd
  have h₁ : Nat.digits 10 1 = [1] := by decide
  have hzero (j : ℕ) : (List.replicate j (0 : ℕ)).filter (· ≠ 0) = [] := by simp
  simp only [step, prodNonzeroDigits, ← hd, List.filter_append, List.prod_append, h₁, hzero,
    List.prod_nil, List.filter_cons, List.filter_nil]
  simp [add_assoc]

lemma iterate_ge (i s : ℕ) : s + i ≤ step^[i] s := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := step_strict (step^[i] s)
    omega

lemma first_entry {k N s : ℕ} (hN : 9 ^ k ≤ N) (hs : s ≤ 10 ^ k + N) :
    ∃ i r, r ≤ N ∧ step^[i] s = 10 ^ k + r := by
  classical
  let B := 10 ^ k
  let P := fun i => B ≤ step^[i] s
  have hex : ∃ i, P i := ⟨B, by dsimp [P]; have := iterate_ge B s; omega⟩
  let i := Nat.find hex
  have hlo : B ≤ step^[i] s := Nat.find_spec hex
  have hhi : step^[i] s ≤ B + N := by
    cases hi : i with
    | zero => simpa [B, hi] using hs
    | succ j =>
      have hj : j < Nat.find hex := by change j < i; omega
      have hbefore : step^[j] s < B := Nat.lt_of_not_ge (Nat.find_min hex hj)
      rw [Function.iterate_succ_apply']
      have hbound := step_bound hbefore
      omega
  exact ⟨i, step^[i] s - B, by omega, by omega⟩

lemma iterate_shift {k i s : ℕ} (h : step^[i] s < 10 ^ k) :
    step^[i] (10 ^ k + s) = 10 ^ k + step^[i] s := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [Function.iterate_succ_apply'] at h ⊢
    have hbefore := (step_strict (step^[i] s)).trans h
    rw [ih hbefore, step_shift hbefore]

lemma grow {k N L : ℕ} (hN : 9 ^ k ≤ N) (hL : L < 10 ^ k)
    (h : ∃ u ≤ L, ∀ s ≤ N, ∃ i, step^[i] s = u) :
    ∃ u ≤ 10 ^ k + L, ∀ s ≤ 10 ^ k + N, ∃ i, step^[i] s = u := by
  obtain ⟨u, hu, hreach⟩ := h
  refine ⟨10 ^ k + u, by omega, ?_⟩
  intro s hs
  obtain ⟨i, r, hr, hi⟩ := first_entry hN hs
  obtain ⟨j, hj⟩ := hreach r hr
  refine ⟨j + i, ?_⟩
  rw [Function.iterate_add_apply, hi, iterate_shift (by omega : step^[j] r < 10 ^ k), hj]

lemma base_ratio (j : ℕ) : 8 * 9 ^ (20 + j) ≤ (10 : ℕ) ^ (20 + j) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    change 8 * 9 ^ (20 + j + 1) ≤ 10 ^ (20 + j + 1)
    rw [pow_succ, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right 9 ih).trans (Nat.mul_le_mul_left _ (by decide))

lemma expandFromBase
    (base : ∃ u ≤ 10 ^ 20 - 1, ∀ s ≤ 9 ^ 20, ∃ i, step^[i] s = u) (j : ℕ) :
    ∃ N L, 9 ^ (20 + j) ≤ N ∧ L < 10 ^ (20 + j) ∧
      ∃ u ≤ L, ∀ s ≤ N, ∃ i, step^[i] s = u := by
  induction j with
  | zero => exact ⟨9 ^ 20, 10 ^ 20 - 1, le_rfl, by decide, base⟩
  | succ j ih =>
    obtain ⟨N, L, hN, hL, h⟩ := ih
    have hR := base_ratio j
    refine ⟨10 ^ (20 + j) + N, 10 ^ (20 + j) + L, ?_, ?_, grow hN hL h⟩
    · change 9 ^ (20 + j + 1) ≤ _
      rw [pow_succ]
      omega
    · change _ < 10 ^ (20 + j + 1)
      rw [pow_succ]
      omega

lemma baseCommon (h1 : H1) (h2 : H2) :
    ∃ u ≤ 10 ^ 20 - 1, ∀ s ≤ 9 ^ 20, ∃ i, step^[i] s = u := by
  classical
  let J := (Finset.range (10 ^ 20)).filter (fun j => step^[j] 1 < 10 ^ 20)
  have hJ : J.Nonempty := ⟨0, by norm_num [J]⟩
  let top := J.max' hJ
  have htop : step^[top] 1 < 10 ^ 20 := (Finset.mem_filter.mp (J.max'_mem hJ)).2
  refine ⟨step^[top] 1, by omega, ?_⟩
  intro s hs
  obtain ⟨i, j, hij, hi⟩ := if h : s < 10 ^ 19 then h1 s h else h2 s (by omega) hs
  have hjv : step^[j] 1 < 10 ^ 20 := hij ▸ hi
  have hj : j ∈ J := by
    have hle := iterate_ge j 1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hjv⟩
  have hjtop : j ≤ top := J.le_max' j hj
  refine ⟨(top - j) + i, ?_⟩
  rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply, Nat.sub_add_cancel hjtop]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a063108.main := by
  intro h1 h2
  have base := baseCommon h1 h2
  intro s _
  obtain ⟨N, L, hN, _, u, _, hreach⟩ := expandFromBase base s
  have hs : s ≤ 9 ^ (20 + s) := by
    have hpow : s < 9 ^ s := Nat.lt_pow_self (by decide)
    exact hpow.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨i, hi⟩ := hreach s (hs.trans hN)
  obtain ⟨j, hj⟩ := hreach 1 ((by positivity : 0 < 9 ^ (20 + s)).trans_le hN)
  refine ⟨i, j + 1, by omega, ?_⟩
  simpa [a, hi] using hj.symm

end OMA.R_oeis_a063108_R1
