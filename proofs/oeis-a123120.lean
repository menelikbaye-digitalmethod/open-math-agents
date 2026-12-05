import OMAStatements.S_oeis_a123120
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic

open scoped BigOperators

namespace OMA.P_oeis_a123120

open OMA.S_oeis_a123120

private lemma isSumPosSquares_of_list {n m : ℕ} (L : List ℕ) (hlen : L.length = n)
    (hpos : ∀ x ∈ L, 0 < x) (hsum : (L.map (fun x => x ^ 2)).sum = m) :
    IsSumPosSquares n m := by
  refine ⟨fun i => L[i.val]'(by omega), fun i => hpos _ (List.getElem_mem _), ?_⟩
  rw [← hsum]
  subst hlen
  clear hsum
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    congr 1
    exact ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))

private lemma isSumPosSquares_succ_of {n m : ℕ} (h : IsSumPosSquares n m) :
    IsSumPosSquares (n + 1) (m + 1) := by
  rcases h with ⟨f, hpos, hsum⟩
  refine ⟨Fin.cons 1 f, ?_, ?_⟩
  · intro i
    refine Fin.cases (by simp) (fun j => hpos j) i
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_pow, hsum, add_comm]

/-- Forward direction: `m - n` is a sum of terms `(x_i)^2 - 1 ∈ {0, 3, 8, 15, ...}`, so it cannot
lie in `{1, 2, 4, 5, 7, 10, 13}`. -/
private lemma isSumPosSquares_mp {n m : ℕ} (h : IsSumPosSquares n m) :
    n ≤ m ∧ m ≠ n + 1 ∧ m ≠ n + 2 ∧ m ≠ n + 4 ∧ m ≠ n + 5 ∧
    m ≠ n + 7 ∧ m ≠ n + 10 ∧ m ≠ n + 13 := by
  rcases h with ⟨f, hpos, hsum⟩
  have hge1 : ∀ i : Fin n, 1 ≤ (f i) ^ 2 := fun i => by
    have := hpos i; nlinarith
  have hnm : n ≤ m := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, (f i) ^ 2 := Finset.sum_le_sum (fun i _ => hge1 i)
      _ = m := hsum
  have hdiff : ∑ i : Fin n, ((f i) ^ 2 - 1) = m - n := by
    have hadd : (∑ i : Fin n, ((f i) ^ 2 - 1)) + n = m := by
      calc (∑ i : Fin n, ((f i) ^ 2 - 1)) + n
          = (∑ i : Fin n, ((f i) ^ 2 - 1)) + ∑ _i : Fin n, 1 := by simp
        _ = ∑ i : Fin n, ((f i) ^ 2 - 1 + 1) := by rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin n, (f i) ^ 2 := Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (hge1 i))
        _ = m := hsum
    omega
  have hnot_bad : ∀ k ∈ ({1, 2, 4, 5, 7, 10, 13} : Finset ℕ), m ≠ n + k := by
    intro k hk heq
    have hk_le : k ≤ 13 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      omega
    have hsum_k : ∑ i : Fin n, ((f i) ^ 2 - 1) = k := by omega
    have hbound : ∀ i : Fin n, f i ≤ 3 := by
      intro i
      have hterm : (f i) ^ 2 - 1 ≤ k := by
        rw [← hsum_k]
        exact Finset.single_le_sum (f := fun j : Fin n => (f j) ^ 2 - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      by_contra hgt
      have h4 : 4 ≤ f i := by omega
      have h16 : 16 ≤ (f i) ^ 2 := by nlinarith
      omega
    have hterm_eq : ∀ i : Fin n, (f i) ^ 2 - 1 =
        (if f i = 2 then 3 else 0) + (if f i = 3 then 8 else 0) := by
      intro i
      have h1 := hpos i
      have h3 := hbound i
      interval_cases (f i) <;> norm_num
    have h38 : k = 3 * (Finset.univ.filter (fun i : Fin n => f i = 2)).card +
        8 * (Finset.univ.filter (fun i : Fin n => f i = 3)).card := by
      rw [← hsum_k]
      calc ∑ i : Fin n, ((f i) ^ 2 - 1)
          = ∑ i : Fin n, ((if f i = 2 then 3 else 0) + (if f i = 3 then 8 else 0)) :=
              Finset.sum_congr rfl (fun i _ => hterm_eq i)
        _ = (∑ i : Fin n, if f i = 2 then 3 else 0) + (∑ i : Fin n, if f i = 3 then 8 else 0) :=
              Finset.sum_add_distrib
        _ = 3 * (Finset.univ.filter (fun i : Fin n => f i = 2)).card +
              8 * (Finset.univ.filter (fun i : Fin n => f i = 3)).card := by
              simp only [Finset.sum_ite, Finset.sum_const, smul_eq_mul]
              ring
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  exact ⟨hnm,
    hnot_bad 1 (by decide), hnot_bad 2 (by decide), hnot_bad 4 (by decide),
    hnot_bad 5 (by decide), hnot_bad 7 (by decide), hnot_bad 10 (by decide),
    hnot_bad 13 (by decide)⟩

/-- Any integer `m ≥ 51` is a sum of 6 positive squares, by combining `Nat.sum_four_squares (m - 50)`
with decompositions of `50` into 2, 3, 4, or 5 positive squares. -/
private lemma isSumPosSquares_six_ge_51 {m : ℕ} (hm : 51 ≤ m) : IsSumPosSquares 6 m := by
  obtain ⟨a, b, c, d, habcd⟩ := Nat.sum_four_squares (m - 50)
  let raw : List ℕ := [a, b, c, d]
  let nz : List ℕ := raw.filter (fun x => decide (0 < x))
  have hnz_pos : ∀ x ∈ nz, 0 < x := by
    intro x hx
    rw [List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  have hnz_sum : (nz.map (fun x => x ^ 2)).sum = m - 50 := by
    have hraw : (raw.map (fun x => x ^ 2)).sum = m - 50 := by
      simp only [raw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      linarith
    have hfilt : ∀ L : List ℕ, ((L.filter (fun x => decide (0 < x))).map (fun x => x ^ 2)).sum =
        (L.map (fun x => x ^ 2)).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hx : 0 < x
        · simp [hx, ih]
        · have hx0 : x = 0 := by omega
          simp [hx0, ih]
    rw [hfilt raw, hraw]
  have hnz_le4 : nz.length ≤ 4 := le_trans (List.length_filter_le _ _) (by simp [raw])
  have hnz_pos_len : 1 ≤ nz.length := by
    by_contra h0
    have hnil : nz = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil] at hnz_sum
    simp at hnz_sum
    omega
  have hpad : ∃ pad : List ℕ, pad.length = 6 - nz.length ∧ (∀ x ∈ pad, 0 < x) ∧
      (pad.map (fun x => x ^ 2)).sum = 50 := by
    have hcases : nz.length = 1 ∨ nz.length = 2 ∨ nz.length = 3 ∨ nz.length = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · exact ⟨[5, 4, 2, 2, 1], by simp [h1], by decide, by decide⟩
    · exact ⟨[6, 3, 2, 1], by simp [h2], by decide, by decide⟩
    · exact ⟨[5, 4, 3], by simp [h3], by decide, by decide⟩
    · exact ⟨[7, 1], by simp [h4], by decide, by decide⟩
  obtain ⟨pad, hplen, hppos, hpsum⟩ := hpad
  refine isSumPosSquares_of_list (nz ++ pad) (by simp [hplen]; omega) ?_ ?_
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact hnz_pos x h
    · exact hppos x h
  · simp only [List.map_append, List.sum_append, hnz_sum, hpsum]
    omega

/-- Explicit 6-positive-square witnesses for `m ∈ [6..50] \ {7, 8, 10, 11, 13, 16, 19}`. -/
private def witness6 (m : ℕ) : List ℕ :=
  match m with
  | 6 => [1, 1, 1, 1, 1, 1]
  | 9 => [2, 1, 1, 1, 1, 1]
  | 12 => [2, 2, 1, 1, 1, 1]
  | 14 => [3, 1, 1, 1, 1, 1]
  | 15 => [2, 2, 2, 1, 1, 1]
  | 17 => [3, 2, 1, 1, 1, 1]
  | 18 => [2, 2, 2, 2, 1, 1]
  | 20 => [3, 2, 2, 1, 1, 1]
  | 21 => [2, 2, 2, 2, 2, 1]
  | 22 => [3, 3, 1, 1, 1, 1]
  | 23 => [3, 2, 2, 2, 1, 1]
  | 24 => [2, 2, 2, 2, 2, 2]
  | 25 => [3, 3, 2, 1, 1, 1]
  | 26 => [3, 2, 2, 2, 2, 1]
  | 27 => [4, 2, 2, 1, 1, 1]
  | 28 => [3, 3, 2, 2, 1, 1]
  | 29 => [3, 2, 2, 2, 2, 2]
  | 30 => [3, 3, 3, 1, 1, 1]
  | 31 => [3, 3, 2, 2, 2, 1]
  | 32 => [4, 3, 2, 1, 1, 1]
  | 33 => [3, 3, 3, 2, 1, 1]
  | 34 => [3, 3, 2, 2, 2, 2]
  | 35 => [4, 3, 2, 2, 1, 1]
  | 36 => [3, 3, 3, 2, 2, 1]
  | 37 => [4, 3, 3, 1, 1, 1]
  | 38 => [3, 3, 3, 3, 1, 1]
  | 39 => [3, 3, 3, 2, 2, 2]
  | 40 => [4, 3, 3, 2, 1, 1]
  | 41 => [3, 3, 3, 3, 2, 1]
  | 42 => [4, 4, 2, 2, 1, 1]
  | 43 => [4, 3, 3, 2, 2, 1]
  | 44 => [3, 3, 3, 3, 2, 2]
  | 45 => [4, 3, 3, 3, 1, 1]
  | 46 => [3, 3, 3, 3, 3, 1]
  | 47 => [4, 4, 3, 2, 1, 1]
  | 48 => [4, 3, 3, 3, 2, 1]
  | 49 => [3, 3, 3, 3, 3, 2]
  | 50 => [4, 4, 3, 2, 2, 1]
  | _ => [1, 1, 1, 1, 1, 1]

private lemma witness6_ok :
    ∀ m ∈ Finset.Icc 6 50,
      m ≠ 7 → m ≠ 8 → m ≠ 10 → m ≠ 11 → m ≠ 13 → m ≠ 16 → m ≠ 19 →
        (witness6 m).length = 6 ∧ (∀ x ∈ witness6 m, 0 < x) ∧
        ((witness6 m).map (fun x => x ^ 2)).sum = m := by
  decide

private lemma isSumPosSquares_six {m : ℕ} (hm : 6 ≤ m)
    (h7 : m ≠ 7) (h8 : m ≠ 8) (h10 : m ≠ 10) (h11 : m ≠ 11)
    (h13 : m ≠ 13) (h16 : m ≠ 16) (h19 : m ≠ 19) :
    IsSumPosSquares 6 m := by
  by_cases h50 : m ≤ 50
  · obtain ⟨hlen, hpos, hsum⟩ :=
      witness6_ok m (Finset.mem_Icc.mpr ⟨hm, h50⟩) h7 h8 h10 h11 h13 h16 h19
    exact isSumPosSquares_of_list (witness6 m) hlen hpos hsum
  · exact isSumPosSquares_six_ge_51 (by omega)

private lemma isSumPosSquares_mpr :
    ∀ n : ℕ, 6 ≤ n → ∀ m : ℕ,
      n ≤ m → m ≠ n + 1 → m ≠ n + 2 → m ≠ n + 4 → m ≠ n + 5 →
      m ≠ n + 7 → m ≠ n + 10 → m ≠ n + 13 → IsSumPosSquares n m := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    intro m hm h1 h2 h4 h5 h7 h10 h13
    by_cases hk5 : k = 5
    · subst hk5
      exact isSumPosSquares_six hm h1 h2 h4 h5 h7 h10 h13
    · have hk6 : 6 ≤ k := by omega
      have hprev : IsSumPosSquares k (m - 1) :=
        ih hk6 (m - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hsucc := isSumPosSquares_succ_of hprev
      rwa [Nat.sub_add_cancel (by omega)] at hsucc

private lemma prove_main :
    ∀ n : ℕ, 6 ≤ n → ∀ m : ℕ, 1 ≤ m →
      (IsSumPosSquares n m ↔
        n ≤ m ∧ m ≠ n + 1 ∧ m ≠ n + 2 ∧ m ≠ n + 4 ∧ m ≠ n + 5 ∧
        m ≠ n + 7 ∧ m ≠ n + 10 ∧ m ≠ n + 13) := by
  intro n hn m _
  constructor
  · exact isSumPosSquares_mp
  · rintro ⟨hm, h1, h2, h4, h5, h7, h10, h13⟩
    exact isSumPosSquares_mpr n hn m hm h1 h2 h4 h5 h7 h10 h13

end OMA.P_oeis_a123120

theorem OMA.solution : type_of% @OMA.S_oeis_a123120.main :=
  OMA.P_oeis_a123120.prove_main
