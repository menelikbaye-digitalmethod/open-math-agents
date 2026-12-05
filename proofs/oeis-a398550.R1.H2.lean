import OMAReductions.R_oeis_a398550_R1
import Mathlib

/-!
# Upper bound for denominators in weighted unit-fraction equations (OEIS A398550)

We prove `OMA.R_oeis_a398550_R1.H2`: for every `n ≥ 4` and every admissible tuple `x : Fin n → ℕ`
(distinct positive integers with `∑ i, (i + 1) / x i = n`), every entry satisfies
`x i ≤ greedyMaximum n`.

The proof establishes a weighted Curtiss-Soundararajan bound via Abel summation and the elementary
inequality `t ≤ exp (t - 1)`. Given any index `r` with weight `w = r + 1`, we sort the remaining
`n - 1` terms `a_0 ≥ a_1 ≥ ... ≥ a_{n-2}` and compare their prefix sums against a telescoping
greedy reference sequence `c_j = v_j / u_j` for the remaining weights `{1, ..., n} \ {w}` (with
`u_0 = 1`, `u_1 = n + 1` for `w ≤ n - 2`, `u_1 = n - 1` for `w = n`, and `u_1 = n / 2 + 1` for
`w = n - 1`). Induction on the prefix length shows `n - ∑_{i ≠ r} (i + 1) / x i ≥ 1 / Q_{n-1}`,
giving `x r ≤ w * Q_{n-1} ≤ greedyMaximum n`.
-/

open OMA.S_oeis_a398550

namespace A398550H2Proof

private def step (q w : ℕ) : ℕ := q * (w * q + 1)

private def foldStep (q : ℕ) (ws : List ℕ) : ℕ := ws.foldl step q

private lemma foldStep_pos {q : ℕ} (hq : 0 < q) (ws : List ℕ) : 0 < foldStep q ws := by
  induction ws generalizing q with
  | nil => exact hq
  | cons w rest ih =>
    unfold foldStep at *
    simp only [List.foldl_cons]
    exact ih (Nat.mul_pos hq (Nat.succ_pos _))

private lemma foldStep_mono {q1 q2 : ℕ} (hq : q1 ≤ q2) (ws : List ℕ) :
    foldStep q1 ws ≤ foldStep q2 ws := by
  induction ws generalizing q1 q2 with
  | nil => exact hq
  | cons w rest ih =>
    unfold foldStep at *
    simp only [List.foldl_cons]
    refine ih (Nat.mul_le_mul hq ?_)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left w hq) 1

private lemma prod_le_one_of_sum_lt {k : ℕ} (f : ℕ → ℝ)
    (hfpos : ∀ i < k, 0 < f i)
    (hsum : ∑ i ∈ Finset.range k, f i < (k : ℝ)) :
    ∏ i ∈ Finset.range k, f i < 1 := by
  have hle : ∏ i ∈ Finset.range k, f i ≤ ∏ i ∈ Finset.range k, Real.exp (f i - 1) := by
    refine Finset.prod_le_prod (fun i hi => le_of_lt (hfpos i (Finset.mem_range.1 hi))) ?_
    intro i _
    linarith [Real.add_one_le_exp (f i - 1)]
  rw [← Real.exp_sum] at hle
  have hexp_neg : ∑ i ∈ Finset.range k, (f i - 1) < 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  calc ∏ i ∈ Finset.range k, f i
      ≤ Real.exp (∑ i ∈ Finset.range k, (f i - 1)) := hle
    _ < Real.exp 0 := Real.exp_lt_exp.2 hexp_neg
    _ = 1 := Real.exp_zero

private lemma abel_identity (k : ℕ) (hk : 1 ≤ k) (a c : ℕ → ℝ) :
    ∑ i ∈ Finset.range k, (a i - c i) / a i =
      (∑ i ∈ Finset.range k, (a i - c i)) / a (k - 1) +
      ∑ r ∈ Finset.range (k - 1),
        (∑ i ∈ Finset.range (r + 1), (a i - c i)) * (1 / a r - 1 / a (r + 1)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      have ihm := ih (by omega)
      rw [Finset.sum_range_succ, ihm]
      have hsub : m' + 1 + 1 - 1 = m' + 1 := by omega
      have hsub2 : m' + 1 - 1 = m' := by omega
      rw [hsub, hsub2]
      rw [Finset.sum_range_succ (f := fun i => a i - c i) (m' + 1)]
      rw [Finset.sum_range_succ (f := fun r =>
        (∑ i ∈ Finset.range (r + 1), (a i - c i)) * (1 / a r - 1 / a (r + 1))) m']
      ring

private lemma abel_sum_lt {k : ℕ} (hk : 1 ≤ k) (a c : ℕ → ℝ)
    (hapos : ∀ i < k, 0 < a i)
    (hadec : ∀ i, i + 1 < k → a (i + 1) ≤ a i)
    (hpref : ∀ r, 1 ≤ r → r < k →
      ∑ i ∈ Finset.range r, a i ≤ ∑ i ∈ Finset.range r, c i)
    (hgt : ∑ i ∈ Finset.range k, c i < ∑ i ∈ Finset.range k, a i) :
    ∑ i ∈ Finset.range k, c i / a i < (k : ℝ) := by
  have hpos : 0 < ∑ i ∈ Finset.range k, (a i - c i) / a i := by
    rw [abel_identity k hk a c]
    have hlast : 0 < (∑ i ∈ Finset.range k, (a i - c i)) / a (k - 1) := by
      apply div_pos
      · rw [Finset.sum_sub_distrib]; linarith
      · exact hapos (k - 1) (by omega)
    have hrest : 0 ≤ ∑ r ∈ Finset.range (k - 1),
        (∑ i ∈ Finset.range (r + 1), (a i - c i)) * (1 / a r - 1 / a (r + 1)) := by
      refine Finset.sum_nonneg fun r hr => ?_
      rw [Finset.mem_range] at hr
      have hSr : ∑ i ∈ Finset.range (r + 1), (a i - c i) ≤ 0 := by
        rw [Finset.sum_sub_distrib]
        linarith [hpref (r + 1) (by omega) (by omega)]
      have hdiff : 1 / a r - 1 / a (r + 1) ≤ 0 := by
        have h1 : 0 < a (r + 1) := hapos (r + 1) (by omega)
        have h2 : a (r + 1) ≤ a r := hadec r (by omega)
        have hle : 1 / a r ≤ 1 / a (r + 1) := one_div_le_one_div_of_le h1 h2
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos hSr hdiff
    linarith
  have hrew : ∑ i ∈ Finset.range k, (a i - c i) / a i =
      (k : ℝ) - ∑ i ∈ Finset.range k, c i / a i := by
    have hterm : ∀ i ∈ Finset.range k, (a i - c i) / a i = 1 - c i / a i := by
      intro i hi
      have ha : a i ≠ 0 := ne_of_gt (hapos i (Finset.mem_range.1 hi))
      rw [sub_div, div_self ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
  linarith

private lemma nat_gap_ge_inv_prod {n k : ℕ} (w d : ℕ → ℕ)
    (hdpos : ∀ i < k, 0 < d i)
    (hlt : ∑ i ∈ Finset.range k, (w i : ℚ) / (d i : ℚ) < (n : ℚ)) :
    (1 : ℚ) / ((∏ i ∈ Finset.range k, d i : ℕ) : ℚ) ≤
      (n : ℚ) - ∑ i ∈ Finset.range k, (w i : ℚ) / (d i : ℚ) := by
  set D : ℕ := ∏ i ∈ Finset.range k, d i
  have hDpos : 0 < D := Finset.prod_pos fun i hi => hdpos i (Finset.mem_range.1 hi)
  have hDposQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.2 hDpos
  have hdiv : ∀ i ∈ Finset.range k, d i ∣ D := fun i hi => Finset.dvd_prod_of_mem d hi
  have hmul_sum : (D : ℚ) * ∑ i ∈ Finset.range k, (w i : ℚ) / (d i : ℚ) =
      ((∑ i ∈ Finset.range k, w i * (D / d i) : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hdne : (d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (hdpos i (Finset.mem_range.1 hi)))
    have hmul_div : (d i : ℚ) * ((D / d i : ℕ) : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdiv i hi)
    rw [Nat.cast_mul]
    field_simp [hdne]
    nlinarith [hmul_div]
  set S : ℕ := ∑ i ∈ Finset.range k, w i * (D / d i)
  have hSlt : S < n * D := by
    have h1 : (S : ℚ) < (n : ℚ) * (D : ℚ) := by
      rw [← hmul_sum, mul_comm (n : ℚ) (D : ℚ)]
      exact mul_lt_mul_of_pos_left hlt hDposQ
    exact_mod_cast h1
  have hge1 : (1 : ℚ) ≤ (D : ℚ) * ((n : ℚ) - ∑ i ∈ Finset.range k, (w i : ℚ) / (d i : ℚ)) := by
    rw [mul_sub, hmul_sum, mul_comm (D : ℚ) (n : ℚ)]
    have : (S : ℚ) + 1 ≤ ((n * D : ℕ) : ℚ) := by exact_mod_cast hSlt
    rw [Nat.cast_mul] at this
    linarith
  rw [div_le_iff₀ hDposQ]
  linarith

private lemma master_step {n k : ℕ} (hk : 1 ≤ k) (w d v u : ℕ → ℕ)
    (hwpos : ∀ i < k, 0 < w i)
    (hdpos : ∀ i < k, 0 < d i)
    (hvpos : ∀ i < k, 0 < v i)
    (hupos : ∀ i < k, 0 < u i)
    (hadec : ∀ i, i + 1 < k → (w (i + 1) : ℚ) / (d (i + 1) : ℚ) ≤ (w i : ℚ) / (d i : ℚ))
    (htele : ∑ i ∈ Finset.range k, (v i : ℚ) / (u i : ℚ) =
      (n : ℚ) - 1 / ((∏ i ∈ Finset.range k, u i : ℕ) : ℚ))
    (hpref : ∀ r, 1 ≤ r → r < k →
      ∑ i ∈ Finset.range r, (w i : ℚ) / (d i : ℚ) ≤
        ∑ i ∈ Finset.range r, (v i : ℚ) / (u i : ℚ))
    (hprod_w : ∏ i ∈ Finset.range k, w i ≤ ∏ i ∈ Finset.range k, v i)
    (hlt : ∑ i ∈ Finset.range k, (w i : ℚ) / (d i : ℚ) < (n : ℚ)) :
    ∑ i ∈ Finset.range k, (w i : ℚ) / (d i : ℚ) ≤
      (n : ℚ) - 1 / ((∏ i ∈ Finset.range k, u i : ℕ) : ℚ) := by
  by_contra hnot
  push Not at hnot
  have hgtQ : ∑ i ∈ Finset.range k, (v i : ℚ) / (u i : ℚ) <
      ∑ i ∈ Finset.range k, (w i : ℚ) / (d i : ℚ) := by
    rw [htele]; exact hnot
  let a : ℕ → ℝ := fun i => (w i : ℝ) / (d i : ℝ)
  let c : ℕ → ℝ := fun i => (v i : ℝ) / (u i : ℝ)
  have hapos : ∀ i < k, 0 < a i := fun i hi =>
    div_pos (Nat.cast_pos.2 (hwpos i hi)) (Nat.cast_pos.2 (hdpos i hi))
  have hcpos : ∀ i < k, 0 < c i := fun i hi =>
    div_pos (Nat.cast_pos.2 (hvpos i hi)) (Nat.cast_pos.2 (hupos i hi))
  have hadecR : ∀ i, i + 1 < k → a (i + 1) ≤ a i := by
    intro i hi
    have hq := (Rat.cast_le (K := ℝ)).2 (hadec i hi)
    simpa [a] using hq
  have hprefR : ∀ r, 1 ≤ r → r < k →
      ∑ i ∈ Finset.range r, a i ≤ ∑ i ∈ Finset.range r, c i := by
    intro r hr1 hrk
    have hq := (Rat.cast_le (K := ℝ)).2 (hpref r hr1 hrk)
    simpa [a, c] using hq
  have hgtR : ∑ i ∈ Finset.range k, c i < ∑ i ∈ Finset.range k, a i := by
    have hq := (Rat.cast_lt (K := ℝ)).2 hgtQ
    simpa [a, c] using hq
  have hsum_lt : ∑ i ∈ Finset.range k, c i / a i < (k : ℝ) :=
    abel_sum_lt hk a c hapos hadecR hprefR hgtR
  have hprod_lt : ∏ i ∈ Finset.range k, c i / a i < 1 :=
    prod_le_one_of_sum_lt (fun i => c i / a i)
      (fun i hi => div_pos (hcpos i hi) (hapos i hi)) hsum_lt
  rw [Finset.prod_div_distrib] at hprod_lt
  have hpa_pos : 0 < ∏ i ∈ Finset.range k, a i :=
    Finset.prod_pos fun i hi => hapos i (Finset.mem_range.1 hi)
  have hpc_lt_pa : ∏ i ∈ Finset.range k, c i < ∏ i ∈ Finset.range k, a i :=
    (div_lt_one hpa_pos).1 hprod_lt
  have hpc_eq : ∏ i ∈ Finset.range k, c i =
      ((∏ i ∈ Finset.range k, v i : ℕ) : ℝ) / ((∏ i ∈ Finset.range k, u i : ℕ) : ℝ) := by
    simp only [c, Finset.prod_div_distrib, Nat.cast_prod]
  have hpa_eq : ∏ i ∈ Finset.range k, a i =
      ((∏ i ∈ Finset.range k, w i : ℕ) : ℝ) / ((∏ i ∈ Finset.range k, d i : ℕ) : ℝ) := by
    simp only [a, Finset.prod_div_distrib, Nat.cast_prod]
  rw [hpc_eq, hpa_eq] at hpc_lt_pa
  have hDpos : 0 < ∏ i ∈ Finset.range k, d i :=
    Finset.prod_pos fun i hi => hdpos i (Finset.mem_range.1 hi)
  have hUpos : 0 < ∏ i ∈ Finset.range k, u i :=
    Finset.prod_pos fun i hi => hupos i (Finset.mem_range.1 hi)
  have hVpos : 0 < ∏ i ∈ Finset.range k, v i :=
    Finset.prod_pos fun i hi => hvpos i (Finset.mem_range.1 hi)
  have hWleV : ((∏ i ∈ Finset.range k, w i : ℕ) : ℝ) ≤ ((∏ i ∈ Finset.range k, v i : ℕ) : ℝ) :=
    Nat.cast_le.2 hprod_w
  have hDltU_R : ((∏ i ∈ Finset.range k, d i : ℕ) : ℝ) < ((∏ i ∈ Finset.range k, u i : ℕ) : ℝ) := by
    have h1 : ((∏ i ∈ Finset.range k, v i : ℕ) : ℝ) / ((∏ i ∈ Finset.range k, u i : ℕ) : ℝ) <
        ((∏ i ∈ Finset.range k, v i : ℕ) : ℝ) / ((∏ i ∈ Finset.range k, d i : ℕ) : ℝ) :=
      lt_of_lt_of_le hpc_lt_pa (div_le_div_of_nonneg_right hWleV (Nat.cast_nonneg _))
    have hVposR : (0 : ℝ) < ((∏ i ∈ Finset.range k, v i : ℕ) : ℝ) := Nat.cast_pos.2 hVpos
    have hDposR : (0 : ℝ) < ((∏ i ∈ Finset.range k, d i : ℕ) : ℝ) := Nat.cast_pos.2 hDpos
    have hUposR : (0 : ℝ) < ((∏ i ∈ Finset.range k, u i : ℕ) : ℝ) := Nat.cast_pos.2 hUpos
    rw [div_lt_div_iff₀ hUposR hDposR] at h1
    nlinarith
  have hDltU : ∏ i ∈ Finset.range k, d i < ∏ i ∈ Finset.range k, u i := Nat.cast_lt.1 hDltU_R
  have hgap := nat_gap_ge_inv_prod w d hdpos hlt
  have hinv : (1 : ℚ) / ((∏ i ∈ Finset.range k, u i : ℕ) : ℚ) <
      (1 : ℚ) / ((∏ i ∈ Finset.range k, d i : ℕ) : ℚ) := by
    exact one_div_lt_one_div_of_lt (Nat.cast_pos.2 hDpos) (Nat.cast_lt.2 hDltU)
  linarith

private lemma prod_subset_le_take_prod {L : List ℕ} (hnd : L.Nodup)
    (hsort : L.Pairwise (· ≥ ·)) :
    ∀ (S : Finset ℕ), (∀ x ∈ S, x ∈ L) → ∏ x ∈ S, x ≤ (L.take S.card).prod := by
  induction L with
  | nil =>
    intro S hS
    have hE : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      exact List.not_mem_nil (hS x hx)
    subst hE
    simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hsort
    intro S hS
    by_cases hcard : S.card = 0
    · rw [Finset.card_eq_zero.1 hcard]
      simp
    · have hne : S.Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero hcard)
      by_cases ha : a ∈ S
      · let S' := S.erase a
        have hS'sub : ∀ x ∈ S', x ∈ rest := by
          intro x hx
          have hmem := hS x (Finset.mem_of_mem_erase hx)
          rcases List.mem_cons.1 hmem with rfl | hrest
          · exact absurd rfl (Finset.ne_of_mem_erase hx)
          · exact hrest
        have hcard' : S.card = S'.card + 1 := (Finset.card_erase_add_one ha).symm
        rw [← Finset.mul_prod_erase S (fun x => x) ha, hcard', List.take_succ_cons, List.prod_cons]
        exact Nat.mul_le_mul_left a (ih hnd.2 hsort.2 S' hS'sub)
      · obtain ⟨b, hb⟩ := hne
        have hbrest : b ∈ rest := by
          rcases List.mem_cons.1 (hS b hb) with rfl | hrest
          · exact absurd hb ha
          · exact hrest
        have hba : b ≤ a := hsort.1 b hbrest
        let S' := S.erase b
        have hS'sub : ∀ x ∈ S', x ∈ rest := by
          intro x hx
          rcases List.mem_cons.1 (hS x (Finset.mem_of_mem_erase hx)) with rfl | hrest
          · exact absurd (Finset.mem_of_mem_erase hx) ha
          · exact hrest
        have hcard' : S.card = S'.card + 1 := (Finset.card_erase_add_one hb).symm
        rw [← Finset.mul_prod_erase S (fun x => x) hb, hcard', List.take_succ_cons, List.prod_cons]
        exact Nat.mul_le_mul hba (ih hnd.2 hsort.2 S' hS'sub)

private lemma greedy_chain_tele (n v0 v1 u1 : ℕ) (ws : List ℕ)
    (hu1pos : 0 < u1)
    (hinit : (v0 : ℚ) + (v1 : ℚ) / (u1 : ℚ) = (n : ℚ) - 1 / (u1 : ℚ)) :
    let v : ℕ → ℕ := fun i => match i with
      | 0 => v0
      | 1 => v1
      | j + 2 => ws.getD j 1
    let Q : ℕ → ℕ := fun r => match r with
      | 0 => 1
      | 1 => 1
      | j + 2 => foldStep u1 (ws.take j)
    let u : ℕ → ℕ := fun i => match i with
      | 0 => 1
      | 1 => u1
      | j + 2 => (ws.getD j 1) * (foldStep u1 (ws.take j)) + 1
    (∀ r, 2 ≤ r → r ≤ ws.length + 2 →
      ∏ i ∈ Finset.range r, u i = Q r) ∧
    (∀ r, 2 ≤ r → r ≤ ws.length + 2 →
      ∑ i ∈ Finset.range r, (v i : ℚ) / (u i : ℚ) = (n : ℚ) - 1 / (Q r : ℚ)) := by
  intro v Q u
  have hQstep : ∀ j, j < ws.length →
      Q (j + 3) = Q (j + 2) * u (j + 2) := by
    intro j hj
    simp only [Q, u, foldStep]
    rw [List.take_succ_eq_append_getElem hj, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hget : ws.getD j 1 = ws[j] := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hget]
    rfl
  constructor
  · intro r hr2 hrle
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
    induction j with
    | zero =>
      simp [Finset.prod_range_succ, u, Q, foldStep]
    | succ j ih =>
      rw [Finset.prod_range_succ, ih (by omega) (by omega)]
      exact (hQstep j (by omega)).symm
  · intro r hr2 hrle
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
    induction j with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        v, u, Q, foldStep, List.take_zero, List.foldl_nil, Nat.cast_one, div_one]
      exact hinit
    | succ j ih =>
      rw [Finset.sum_range_succ, ih (by omega) (by omega), hQstep j (by omega)]
      have hQpos : (0 : ℚ) < (Q (j + 2) : ℚ) := by
        exact Nat.cast_pos.2 (foldStep_pos hu1pos _)
      have hupos : (0 : ℚ) < (u (j + 2) : ℚ) := by
        have : 0 < u (j + 2) := by simp only [u]; omega
        exact Nat.cast_pos.2 this
      have hu_eq : (u (j + 2) : ℚ) = (v (j + 2) : ℚ) * (Q (j + 2) : ℚ) + 1 := by
        simp only [u, v, Q]; push_cast; ring
      rw [Nat.cast_mul]
      have hQne : (Q (j + 2) : ℚ) ≠ 0 := ne_of_gt hQpos
      have hune : (u (j + 2) : ℚ) ≠ 0 := ne_of_gt hupos
      field_simp [hQne, hune]
      nlinarith [hu_eq]

private lemma run_induction {n : ℕ} (v0 v1 u1 : ℕ) (ws : List ℕ) (w d : ℕ → ℕ)
    (hu1pos : 0 < u1) (hv0pos : 0 < v0) (hv1pos : 0 < v1)
    (hws_pos : ∀ x ∈ ws, 0 < x)
    (hinit : (v0 : ℚ) + (v1 : ℚ) / (u1 : ℚ) = (n : ℚ) - 1 / (u1 : ℚ))
    (hwpos : ∀ i < ws.length + 2, 0 < w i)
    (hdpos : ∀ i < ws.length + 2, 0 < d i)
    (hadec : ∀ i, i + 1 < ws.length + 2 →
      (w (i + 1) : ℚ) / (d (i + 1) : ℚ) ≤ (w i : ℚ) / (d i : ℚ))
    (hbase1 : (w 0 : ℚ) / (d 0 : ℚ) ≤ (v0 : ℚ))
    (hbase2 : (w 0 : ℚ) / (d 0 : ℚ) + (w 1 : ℚ) / (d 1 : ℚ) ≤ (n : ℚ) - 1 / (u1 : ℚ))
    (hprod_le : ∀ r, 3 ≤ r → r ≤ ws.length + 2 →
      ∏ i ∈ Finset.range r, w i ≤ v0 * v1 * (ws.take (r - 2)).prod)
    (hlt : ∑ i ∈ Finset.range (ws.length + 2), (w i : ℚ) / (d i : ℚ) < (n : ℚ)) :
    ∑ i ∈ Finset.range (ws.length + 2), (w i : ℚ) / (d i : ℚ) ≤
      (n : ℚ) - 1 / (foldStep u1 ws : ℚ) := by
  let v : ℕ → ℕ := fun i => match i with
    | 0 => v0
    | 1 => v1
    | j + 2 => ws.getD j 1
  let u : ℕ → ℕ := fun i => match i with
    | 0 => 1
    | 1 => u1
    | j + 2 => (ws.getD j 1) * (foldStep u1 (ws.take j)) + 1
  obtain ⟨hQprod, hQtele⟩ := greedy_chain_tele n v0 v1 u1 ws hu1pos hinit
  have hvpos : ∀ i < ws.length + 2, 0 < v i := by
    intro i hi
    match i with
    | 0 => exact hv0pos
    | 1 => exact hv1pos
    | j + 2 =>
      simp only [v, List.getD_eq_getElem?_getD]
      have hj : j < ws.length := by omega
      simp only [List.getElem?_eq_getElem hj, Option.getD_some]
      exact hws_pos _ (List.getElem_mem hj)
  have hupos : ∀ i < ws.length + 2, 0 < u i := by
    intro i hi
    match i with
    | 0 => exact Nat.one_pos
    | 1 => exact hu1pos
    | j + 2 => simp only [u]; omega
  have hv_prod : ∀ r, 2 ≤ r → r ≤ ws.length + 2 →
      ∏ i ∈ Finset.range r, v i = v0 * v1 * (ws.take (r - 2)).prod := by
    intro r hr2 hrle
    obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
    induction j with
    | zero => simp [Finset.prod_range_succ, v]
    | succ j ih =>
      rw [Finset.prod_range_succ, ih (by omega) (by omega)]
      have hsub1 : j + 1 + 2 - 2 = j + 1 := by omega
      have hsub2 : j + 2 - 2 = j := by omega
      rw [hsub1, hsub2, List.take_succ_eq_append_getElem (by omega), List.prod_append,
        List.prod_singleton]
      have hget : v (j + 2) = ws[j] := by
        simp [v, List.getD_eq_getElem?_getD, show j < ws.length by omega]
      rw [hget]
      ring
  have hmain : ∀ r, 1 ≤ r → r ≤ ws.length + 2 →
      ∑ i ∈ Finset.range r, (w i : ℚ) / (d i : ℚ) ≤
        ∑ i ∈ Finset.range r, (v i : ℚ) / (u i : ℚ) := by
    intro r hr1 hrle
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr_eq1 : r = 1
      · subst hr_eq1
        simp [v, u, hbase1]
      · by_cases hr_eq2 : r = 2
        · subst hr_eq2
          have ht2 := hQtele 2 (by omega) (by omega)
          rw [ht2]
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
          simpa [foldStep] using hbase2
        · have hr3 : 3 ≤ r := by omega
          have hsub_lt : ∑ i ∈ Finset.range r, (w i : ℚ) / (d i : ℚ) < (n : ℚ) := by
            have hle : ∑ i ∈ Finset.range r, (w i : ℚ) / (d i : ℚ) ≤
                ∑ i ∈ Finset.range (ws.length + 2), (w i : ℚ) / (d i : ℚ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hrle) fun i _ _ => ?_
              exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            linarith
          have htele_r : ∑ i ∈ Finset.range r, (v i : ℚ) / (u i : ℚ) =
              (n : ℚ) - 1 / ((∏ i ∈ Finset.range r, u i : ℕ) : ℚ) := by
            rw [hQprod r (by omega) hrle]
            exact hQtele r (by omega) hrle
          have hstep := master_step (n := n) (k := r) (by omega) w d v u
            (fun i hi => hwpos i (by omega))
            (fun i hi => hdpos i (by omega))
            (fun i hi => hvpos i (by omega))
            (fun i hi => hupos i (by omega))
            (fun i hi => hadec i (by omega))
            htele_r
            (fun s hs1 hsr => ih s hsr hs1 (by omega))
            (by rw [hv_prod r (by omega) hrle]; exact hprod_le r hr3 hrle)
            hsub_lt
          rw [htele_r]
          exact hstep
  have hfinal := hmain (ws.length + 2) (by omega) le_rfl
  have htele_all := hQtele (ws.length + 2) (by omega) le_rfl
  rw [htele_all] at hfinal
  simpa [List.take_length] using hfinal

private def descRange (hi lo : ℕ) : List ℕ :=
  if lo ≤ hi then ((List.range (hi + 1 - lo)).reverse.map (fun i => i + lo)) else []

private lemma descRange_length {hi lo : ℕ} (h : lo ≤ hi) :
    (descRange hi lo).length = hi + 1 - lo := by
  simp [descRange, h]

private lemma descRange_mem {hi lo x : ℕ} :
    x ∈ descRange hi lo ↔ lo ≤ x ∧ x ≤ hi := by
  unfold descRange
  split_ifs with h
  · simp only [List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨i, hi', rfl⟩; omega
    · rintro ⟨h1, h2⟩; exact ⟨x - lo, by omega, by omega⟩
  · simp only [List.not_mem_nil, false_iff]; omega

private lemma descRange_nodup (hi lo : ℕ) : (descRange hi lo).Nodup := by
  unfold descRange
  split_ifs
  · exact List.Nodup.map (fun _ _ h => by omega) (List.nodup_reverse.2 List.nodup_range)
  · exact List.nodup_nil

private lemma descRange_pairwise_gt (hi lo : ℕ) : (descRange hi lo).Pairwise (· > ·) := by
  unfold descRange
  split_ifs with h
  · rw [List.pairwise_map, List.pairwise_reverse]
    have hp : (List.range (hi + 1 - lo)).Pairwise (· < ·) := List.pairwise_lt_range
    exact hp.imp fun {a b} hlt => by omega
  · exact List.Pairwise.nil

private lemma descRange_pairwise (hi lo : ℕ) : (descRange hi lo).Pairwise (· ≥ ·) :=
  (descRange_pairwise_gt hi lo).imp fun h => le_of_lt h

private lemma pairwise_gt_append {A B : List ℕ}
    (hA : A.Pairwise (· > ·)) (hB : B.Pairwise (· > ·))
    (hAB : ∀ x ∈ A, ∀ y ∈ B, y < x) : (A ++ B).Pairwise (· > ·) :=
  List.pairwise_append.2 ⟨hA, hB, fun x hx y hy => hAB x hx y hy⟩

private lemma descRange_succ {hi lo : ℕ} (h : lo ≤ hi + 1) :
    descRange (hi + 1) lo = (hi + 1) :: descRange hi lo := by
  by_cases hlt : lo ≤ hi
  · unfold descRange
    rw [if_pos h, if_pos hlt]
    have hsub : hi + 1 + 1 - lo = (hi + 1 - lo) + 1 := by omega
    rw [hsub, List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    congr 1
    omega
  · have heq : lo = hi + 1 := by omega
    subst heq
    unfold descRange
    rw [if_pos le_rfl, if_neg (by omega)]
    simp

private lemma descRange_eq_core (n : ℕ) (hn : 4 ≤ n) :
    ((List.range (n - 4)).reverse.map (fun i => i + 3)) = descRange (n - 2) 3 := by
  by_cases h4 : n = 4
  · subst h4; simp [descRange]
  · unfold descRange
    rw [if_pos (by omega), show n - 2 + 1 - 3 = n - 4 by omega]

private lemma descRange_split {hi mid lo : ℕ} (hlo : 1 ≤ lo) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    descRange hi lo = descRange hi (mid + 1) ++ [mid] ++ descRange (mid - 1) lo := by
  induction hi with
  | zero => omega
  | succ hi' ih =>
    by_cases heq : mid = hi' + 1
    · subst heq
      rw [descRange_succ h1]
      simp [descRange, show ¬ (hi' + 1 + 1 ≤ hi' + 1) by omega]
    · rw [descRange_succ (by omega), descRange_succ (by omega), ih (by omega)]
      simp

private lemma shifted_bound (w : ℕ) (hw : 4 ≤ w) :
    ∀ (m A B : ℕ), 2 ≤ m → m ≤ w → 1 ≤ A → A ≤ B → 2 ≤ B →
      2 * w * A ≤ (2 * m + 1) * B →
      w * step (foldStep A (descRange (m - 1) 2)) 1 ≤
        2 * step (foldStep B (descRange m 3)) 1 := by
  intro m
  induction m with
  | zero => intro _ _ hm; omega
  | succ m' ih =>
    intro A B hm hmw hA hAB hB2 hratio
    by_cases hm2 : m' + 1 = 2
    · have : m' = 1 := by omega
      subst this
      simp only [show 1 + 1 - 1 = 1 by omega, descRange, show ¬ (2 ≤ 1) by omega,
        show ¬ (3 ≤ 2) by omega, ↓reduceIte, foldStep, List.foldl_nil, step, one_mul]
      have h1 : 2 * w * A ≤ 5 * B := by omega
      have h2 : 8 * A ≤ 5 * B := by nlinarith
      nlinarith
    · have hm'2 : 2 ≤ m' := by omega
      have hd1 : descRange m' 2 = m' :: descRange (m' - 1) 2 := by
        have := descRange_succ (hi := m' - 1) (lo := 2) (by omega)
        rwa [show m' - 1 + 1 = m' by omega] at this
      have hd2 : descRange (m' + 1) 3 = (m' + 1) :: descRange m' 3 := by
        exact descRange_succ (by omega)
      rw [show m' + 1 - 1 = m' by omega, hd1, hd2]
      simp only [foldStep, List.foldl_cons]
      have hA1 : 1 ≤ step A m' := by
        unfold step
        exact Nat.mul_pos hA (Nat.succ_pos _)
      have hA1B1 : step A m' ≤ step B (m' + 1) := by
        unfold step
        exact Nat.mul_le_mul hAB (by nlinarith)
      have hB1 : 2 ≤ step B (m' + 1) := by
        unfold step
        have hpos : 1 ≤ (m' + 1) * B + 1 := by omega
        exact le_trans (by omega : 2 ≤ B * 1) (Nat.mul_le_mul_left B hpos)
      have hratio1 : 2 * w * step A m' ≤ (2 * m' + 1) * step B (m' + 1) := by
        unfold step
        have hstep1 : (2 * w * A) * (m' * A + 1) ≤ ((2 * (m' + 1) + 1) * B) * (m' * B + 1) :=
          Nat.mul_le_mul hratio (by nlinarith)
        have hstep2 : (2 * (m' + 1) + 1) * (m' * B + 1) ≤ (2 * m' + 1) * ((m' + 1) * B + 1) := by
          nlinarith
        calc 2 * w * (A * (m' * A + 1))
            = (2 * w * A) * (m' * A + 1) := by ring
          _ ≤ ((2 * (m' + 1) + 1) * B) * (m' * B + 1) := hstep1
          _ = B * ((2 * (m' + 1) + 1) * (m' * B + 1)) := by ring
          _ ≤ B * ((2 * m' + 1) * ((m' + 1) * B + 1)) := Nat.mul_le_mul_left B hstep2
          _ = (2 * m' + 1) * (B * ((m' + 1) * B + 1)) := by ring
      exact ih (step A m') (step B (m' + 1)) hm'2 (by omega) hA1 hA1B1 hB1 hratio1

private lemma bound_mid (n w : ℕ) (hn : 4 ≤ n) (hw3 : 3 ≤ w) (hwn : w ≤ n - 2) :
    w * foldStep (n + 1) (descRange (n - 2) (w + 1) ++ descRange (w - 1) 2 ++ [1]) ≤
      greedyMaximum n := by
  unfold greedyMaximum
  rw [descRange_eq_core n hn]
  have hsplit : descRange (n - 2) 3 =
      descRange (n - 2) (w + 1) ++ [w] ++ descRange (w - 1) 3 :=
    descRange_split (by omega) hw3 hwn
  rw [hsplit]
  change w * foldStep (n + 1) (descRange (n - 2) (w + 1) ++ descRange (w - 1) 2 ++ [1]) ≤
    2 * foldStep (n + 1) (descRange (n - 2) (w + 1) ++ [w] ++ descRange (w - 1) 3 ++ [1])
  simp only [foldStep, List.foldl_append, List.foldl_cons, List.foldl_nil]
  set q := (descRange (n - 2) (w + 1)).foldl step (n + 1)
  have hq : 1 ≤ q := foldStep_pos (by omega) _
  by_cases hw3eq : w = 3
  · subst hw3eq
    have hd2 : descRange (3 - 1) 2 = [2] := by decide
    have hd3 : descRange (3 - 1) 3 = [] := by decide
    rw [hd2, hd3]
    simp only [List.foldl_cons, List.foldl_nil, step, one_mul]
    have hq2 : q ≤ q ^ 2 := by nlinarith
    have hq4 : q ^ 2 ≤ q ^ 4 := by nlinarith
    have hdiff : 3 * (q * (2 * q + 1) * (q * (2 * q + 1) + 1)) + (q ^ 4 + q ^ 4) ≤
        2 * (q * (3 * q + 1) * (q * (3 * q + 1) + 1)) + q ^ 2 + q := by
      have hlhs : 3 * (q * (2 * q + 1) * (q * (2 * q + 1) + 1)) =
          12 * q ^ 4 + 12 * q ^ 3 + 9 * q ^ 2 + 3 * q := by ring
      have hrhs : 2 * (q * (3 * q + 1) * (q * (3 * q + 1) + 1)) =
          18 * q ^ 4 + 12 * q ^ 3 + 8 * q ^ 2 + 2 * q := by ring
      rw [hlhs, hrhs]
      omega
    omega
  · have hw4 : 4 ≤ w := by omega
    have hd_lhs : descRange (w - 1) 2 = (w - 1) :: descRange (w - 2) 2 := by
      have := descRange_succ (hi := w - 2) (lo := 2) (by omega)
      rwa [show w - 2 + 1 = w - 1 by omega] at this
    rw [hd_lhs, List.foldl_cons]
    have hwm1 : 3 ≤ w - 1 := by omega
    have hA1 : 1 ≤ step q (w - 1) := by
      unfold step
      exact Nat.mul_pos hq (Nat.succ_pos _)
    have hA1B1 : step q (w - 1) ≤ step q w := by
      unfold step
      exact Nat.mul_le_mul_left q (Nat.add_le_add_right (Nat.mul_le_mul_right q (by omega)) 1)
    have hB2 : 2 ≤ step q w := by
      unfold step
      have hpos : 2 ≤ w * q + 1 := by nlinarith
      exact le_trans (by omega : 2 ≤ 1 * 2) (Nat.mul_le_mul hq hpos)
    have hratio : 2 * w * step q (w - 1) ≤ (2 * (w - 1) + 1) * step q w := by
      unfold step
      have h1 : 2 * (w - 1) + 1 = 2 * w - 1 := by omega
      rw [h1]
      have hinner : 2 * w * ((w - 1) * q + 1) ≤ (2 * w - 1) * (w * q + 1) := by
        zify [show 1 ≤ w by omega, show 1 ≤ 2 * w by omega]
        nlinarith
      calc 2 * w * (q * ((w - 1) * q + 1))
          = q * (2 * w * ((w - 1) * q + 1)) := by ring
        _ ≤ q * ((2 * w - 1) * (w * q + 1)) := Nat.mul_le_mul_left q hinner
        _ = (2 * w - 1) * (q * (w * q + 1)) := by ring
    have hmid := shifted_bound w hw4 (w - 1) (step q (w - 1)) (step q w)
      (by omega) (by omega) hA1 hA1B1 hB2 hratio
    rwa [show w - 1 - 1 = w - 2 by omega] at hmid

private lemma bound_top (n : ℕ) (hn : 4 ≤ n) :
    n * foldStep (n - 1) (descRange (n - 3) 2 ++ [1]) ≤ greedyMaximum n := by
  unfold greedyMaximum
  rw [descRange_eq_core n hn]
  change n * foldStep (n - 1) (descRange (n - 3) 2 ++ [1]) ≤
    2 * foldStep (n + 1) (descRange (n - 2) 3 ++ [1])
  simp only [foldStep, List.foldl_append, List.foldl_cons, List.foldl_nil]
  by_cases hn4 : n = 4
  · subst hn4
    simp [descRange, step]
  · have hn5 : 5 ≤ n := by omega
    have hratio : 2 * n * (n - 1) ≤ (2 * (n - 2) + 1) * (n + 1) := by
      zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
      nlinarith
    have hmid := shifted_bound n hn (n - 2) (n - 1) (n + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) hratio
    rwa [show n - 2 - 1 = n - 3 by omega] at hmid

private lemma base2_std {n : ℕ} (hn : 4 ≤ n) {w0 w1 d0 d1 : ℕ}
    (hw0 : 1 ≤ w0) (hw0n : w0 ≤ n) (hw1 : 1 ≤ w1) (hw1n : w1 ≤ n)
    (hd0 : 1 ≤ d0) (hd1 : 1 ≤ d1) (hdne : d0 ≠ d1)
    (hlt : (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) < (n : ℚ)) :
    (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
  have hd0Q : (0 : ℚ) < (d0 : ℚ) := Nat.cast_pos.2 (by omega)
  have hd1Q : (0 : ℚ) < (d1 : ℚ) := Nat.cast_pos.2 (by omega)
  have hn1Q : (0 : ℚ) < ((n + 1 : ℕ) : ℚ) := Nat.cast_pos.2 (by omega)
  by_cases h1 : d0 = 1 ∨ d1 = 1
  · have hcase : ∀ a b e : ℕ, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → 2 ≤ e →
        (a : ℚ) + (b : ℚ) / (e : ℚ) < (n : ℚ) →
        (a : ℚ) + (b : ℚ) / (e : ℚ) ≤ (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
      intro a b e ha han hb hbn he hlt'
      have heQ : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.2 (by omega)
      have ha_lt : a < n := by
        have hpos : (0 : ℚ) < (b : ℚ) / (e : ℚ) := div_pos (Nat.cast_pos.2 (by omega)) heQ
        have : (a : ℚ) < (n : ℚ) := by linarith
        exact_mod_cast this
      set m := n - a
      have hm1 : 1 ≤ m := by omega
      have hbm : b < m * e := by
        have hma : (m : ℚ) = (n : ℚ) - (a : ℚ) := by
          rw [Nat.cast_sub (by omega)]
        have : (b : ℚ) / (e : ℚ) < (m : ℚ) := by linarith
        have h1 : (b : ℚ) < (m : ℚ) * (e : ℚ) := (div_lt_iff₀ heQ).1 this
        exact_mod_cast h1
      have hgap : (1 : ℚ) / (e : ℚ) ≤ (m : ℚ) - (b : ℚ) / (e : ℚ) := by
        rw [div_le_iff₀ heQ]
        have : (b : ℚ) + 1 ≤ (m : ℚ) * (e : ℚ) := by exact_mod_cast hbm
        field_simp [ne_of_gt heQ]
        linarith
      by_cases he_le : e ≤ n + 1
      · have hinv : (1 : ℚ) / ((n + 1 : ℕ) : ℚ) ≤ 1 / (e : ℚ) :=
          one_div_le_one_div_of_le heQ (Nat.cast_le.2 he_le)
        have hma : (m : ℚ) = (n : ℚ) - (a : ℚ) := by
          have : m + a = n := by omega
          have : (m : ℚ) + (a : ℚ) = (n : ℚ) := by exact_mod_cast this
          linarith
        linarith
      · have hbe : (b : ℚ) / (e : ℚ) ≤ (n : ℚ) / ((n + 1 : ℕ) : ℚ) := by
          have h1 : (b : ℚ) ≤ (n : ℚ) := Nat.cast_le.2 hbn
          have h2 : ((n + 1 : ℕ) : ℚ) ≤ (e : ℚ) := Nat.cast_le.2 (by omega)
          calc (b : ℚ) / (e : ℚ) ≤ (n : ℚ) / (e : ℚ) := div_le_div_of_nonneg_right h1 (le_of_lt heQ)
            _ ≤ (n : ℚ) / ((n + 1 : ℕ) : ℚ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn1Q h2
        have hfrac : (n : ℚ) / ((n + 1 : ℕ) : ℚ) = 1 - 1 / ((n + 1 : ℕ) : ℚ) := by
          field_simp [ne_of_gt hn1Q]
          push_cast; ring
        have ha_le : (a : ℚ) ≤ (n : ℚ) - 1 := by
          have : a + 1 ≤ n := by omega
          have : (a : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast this
          linarith
        linarith
    rcases h1 with rfl | rfl
    · simp only [Nat.cast_one, div_one] at hlt ⊢
      exact hcase w0 w1 d1 hw0 hw0n hw1 hw1n (by omega) hlt
    · simp only [Nat.cast_one, div_one] at hlt ⊢
      rw [add_comm] at hlt ⊢
      exact hcase w1 w0 d0 hw1 hw1n hw0 hw0n (by omega) hlt
  · push Not at h1
    have hge : (2 ≤ d0 ∧ 3 ≤ d1) ∨ (3 ≤ d0 ∧ 2 ≤ d1) := by omega
    have hbound : (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 2 + (n : ℚ) / 3 := by
      rcases hge with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : (w0 : ℚ) / (d0 : ℚ) ≤ (n : ℚ) / 2 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw0n) (by norm_num) (by exact_mod_cast ha)
        have h2 : (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 3 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw1n) (by norm_num) (by exact_mod_cast hb)
        linarith
      · have h1 : (w0 : ℚ) / (d0 : ℚ) ≤ (n : ℚ) / 3 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw0n) (by norm_num) (by exact_mod_cast ha)
        have h2 : (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 2 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw1n) (by norm_num) (by exact_mod_cast hb)
        linarith
    have hn4Q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hcmp : (n : ℚ) / 2 + (n : ℚ) / 3 ≤ (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      have h1 : (n : ℚ) - ((n : ℚ) / 2 + (n : ℚ) / 3) = (n : ℚ) / 6 := by ring
      rw [h1, div_le_div_iff₀ hn1Q (by norm_num)]
      push_cast
      nlinarith
    linarith

private lemma base2_omit_n {n : ℕ} (hn : 4 ≤ n) {w0 w1 d0 d1 : ℕ}
    (hw0 : 1 ≤ w0) (hw0n : w0 ≤ n - 1) (hw1 : 1 ≤ w1) (hw1n : w1 ≤ n - 1) (hwne : w0 ≠ w1)
    (hd0 : 1 ≤ d0) (hd1 : 1 ≤ d1) (hdne : d0 ≠ d1)
    (hlt : (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) < (n : ℚ)) :
    (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) - 1 / ((n - 1 : ℕ) : ℚ) := by
  have hn1Q : (0 : ℚ) < ((n - 1 : ℕ) : ℚ) := Nat.cast_pos.2 (by omega)
  by_cases h1 : d0 = 1 ∨ d1 = 1
  · have hcase : ∀ a b e : ℕ, 1 ≤ a → a ≤ n - 1 → 1 ≤ b → b ≤ n - 1 → a ≠ b → 2 ≤ e →
        (a : ℚ) + (b : ℚ) / (e : ℚ) < (n : ℚ) →
        (a : ℚ) + (b : ℚ) / (e : ℚ) ≤ (n : ℚ) - 1 / ((n - 1 : ℕ) : ℚ) := by
      intro a b e ha han hb hbn hab he hlt'
      have heQ : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.2 (by omega)
      by_cases ha_top : a = n - 1
      · subst ha_top
        have hb_le : b ≤ n - 2 := by omega
        have he_ge : b + 1 ≤ e := by
          have : (b : ℚ) / (e : ℚ) < 1 := by
            have : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            linarith
          have : (b : ℚ) < (e : ℚ) := (div_lt_one heQ).1 this
          have : b < e := by exact_mod_cast this
          omega
        have hbe : (b : ℚ) / (e : ℚ) ≤ ((n - 2 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) := by
          have h1 : (b : ℚ) / (e : ℚ) ≤ (b : ℚ) / ((b + 1 : ℕ) : ℚ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.2 (by omega))
              (Nat.cast_le.2 he_ge)
          have h2 : (b : ℚ) / ((b + 1 : ℕ) : ℚ) ≤ ((n - 2 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.2 (by omega)) hn1Q]
            have hle1 : (b : ℚ) ≤ ((n - 2 : ℕ) : ℚ) := Nat.cast_le.2 hb_le
            have hnm : ((n - 1 : ℕ) : ℚ) = ((n - 2 : ℕ) : ℚ) + 1 := by
              exact_mod_cast (by omega : n - 1 = (n - 2) + 1)
            push_cast
            nlinarith
          linarith
        have hsum : ((n - 1 : ℕ) : ℚ) + ((n - 2 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) =
            (n : ℚ) - 1 / ((n - 1 : ℕ) : ℚ) := by
          have hnm1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have hnm2 : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
            rw [Nat.cast_sub (by omega)]; simp
          rw [hnm1, hnm2]
          field_simp [show (n : ℚ) - 1 ≠ 0 by linarith [show (4 : ℚ) ≤ n by exact_mod_cast hn]]
          ring
        linarith
      · have ha_le : a ≤ n - 2 := by omega
        set m := n - a
        have hm2 : 2 ≤ m := by omega
        by_cases he_le : e ≤ n - 1
        · have hbm : b < m * e := by
            have hma : (m : ℚ) = (n : ℚ) - (a : ℚ) := by
              rw [Nat.cast_sub (by omega)]
            have h1 : (b : ℚ) / (e : ℚ) < (m : ℚ) := by linarith
            have h2 : (b : ℚ) < (m : ℚ) * (e : ℚ) := (div_lt_iff₀ heQ).1 h1
            exact_mod_cast h2
          have hgap : (1 : ℚ) / (e : ℚ) ≤ (m : ℚ) - (b : ℚ) / (e : ℚ) := by
            rw [div_le_iff₀ heQ]
            have : (b : ℚ) + 1 ≤ (m : ℚ) * (e : ℚ) := by exact_mod_cast hbm
            field_simp [ne_of_gt heQ]
            linarith
          have hinv : (1 : ℚ) / ((n - 1 : ℕ) : ℚ) ≤ 1 / (e : ℚ) :=
            one_div_le_one_div_of_le heQ (Nat.cast_le.2 he_le)
          have hma : (m : ℚ) = (n : ℚ) - (a : ℚ) := by rw [Nat.cast_sub (by omega)]
          linarith
        · have hbe : (b : ℚ) / (e : ℚ) ≤ 1 := by
            rw [div_le_one heQ]
            exact Nat.cast_le.2 (by omega)
          have haQ : (a : ℚ) ≤ (n : ℚ) - 2 := by
            have : a + 2 ≤ n := by omega
            have : (a : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast this
            linarith
          have hinv1 : (1 : ℚ) / ((n - 1 : ℕ) : ℚ) ≤ 1 := by
            rw [div_le_one hn1Q]
            exact_mod_cast (by omega : 1 ≤ n - 1)
          linarith
    rcases h1 with rfl | rfl
    · simp only [Nat.cast_one, div_one] at hlt ⊢
      exact hcase w0 w1 d1 hw0 hw0n hw1 hw1n hwne (by omega) hlt
    · simp only [Nat.cast_one, div_one] at hlt ⊢
      rw [add_comm] at hlt ⊢
      exact hcase w1 w0 d0 hw1 hw1n hw0 hw0n hwne.symm (by omega) hlt
  · push Not at h1
    have hge : (2 ≤ d0 ∧ 3 ≤ d1) ∨ (3 ≤ d0 ∧ 2 ≤ d1) := by omega
    have hbound : (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 2 + (n : ℚ) / 3 := by
      rcases hge with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : (w0 : ℚ) / (d0 : ℚ) ≤ (n : ℚ) / 2 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)) (by norm_num) (by exact_mod_cast ha)
        have h2 : (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 3 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)) (by norm_num) (by exact_mod_cast hb)
        linarith
      · have h1 : (w0 : ℚ) / (d0 : ℚ) ≤ (n : ℚ) / 3 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)) (by norm_num) (by exact_mod_cast ha)
        have h2 : (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 2 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (by omega)) (by norm_num) (by exact_mod_cast hb)
        linarith
    have hn4Q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hcmp : (n : ℚ) / 2 + (n : ℚ) / 3 ≤ (n : ℚ) - 1 / ((n - 1 : ℕ) : ℚ) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      have h1 : (n : ℚ) - ((n : ℚ) / 2 + (n : ℚ) / 3) = (n : ℚ) / 6 := by ring
      rw [h1, div_le_div_iff₀ hn1Q (by norm_num), Nat.cast_sub (by omega)]
      simp only [Nat.cast_one]
      nlinarith
    linarith

private lemma base2_omit_n1 {n : ℕ} (hn : 4 ≤ n) {w0 w1 d0 d1 : ℕ}
    (hw0 : 1 ≤ w0) (hw0n : w0 ≤ n) (hw0ne : w0 ≠ n - 1)
    (hw1 : 1 ≤ w1) (hw1n : w1 ≤ n) (hw1ne : w1 ≠ n - 1)
    (hd0 : 1 ≤ d0) (hd1 : 1 ≤ d1) (hdne : d0 ≠ d1)
    (hlt : (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) < (n : ℚ)) :
    (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) - 1 / ((n / 2 + 1 : ℕ) : ℚ) := by
  set b2 := n / 2 + 1
  have hb2Q : (0 : ℚ) < (b2 : ℚ) := Nat.cast_pos.2 (by omega)
  by_cases h1 : d0 = 1 ∨ d1 = 1
  · have hcase : ∀ a b e : ℕ, 1 ≤ a → a ≤ n → a ≠ n - 1 → 1 ≤ b → b ≤ n → 2 ≤ e →
        (a : ℚ) + (b : ℚ) / (e : ℚ) < (n : ℚ) →
        (a : ℚ) + (b : ℚ) / (e : ℚ) ≤ (n : ℚ) - 1 / (b2 : ℚ) := by
      intro a b e ha han hane hb hbn he hlt'
      have heQ : (0 : ℚ) < (e : ℚ) := Nat.cast_pos.2 (by omega)
      have ha_lt : a < n := by
        have hpos : (0 : ℚ) < (b : ℚ) / (e : ℚ) := div_pos (Nat.cast_pos.2 (by omega)) heQ
        have : (a : ℚ) < (n : ℚ) := by linarith
        exact_mod_cast this
      have ha_le : a ≤ n - 2 := by omega
      set m := n - a
      have hm2 : 2 ≤ m := by omega
      by_cases he_le : e ≤ b2
      · have hbm : b < m * e := by
          have hma : (m : ℚ) = (n : ℚ) - (a : ℚ) := by rw [Nat.cast_sub (by omega)]
          have h1 : (b : ℚ) / (e : ℚ) < (m : ℚ) := by linarith
          have h2 : (b : ℚ) < (m : ℚ) * (e : ℚ) := (div_lt_iff₀ heQ).1 h1
          exact_mod_cast h2
        have hgap : (1 : ℚ) / (e : ℚ) ≤ (m : ℚ) - (b : ℚ) / (e : ℚ) := by
          rw [div_le_iff₀ heQ]
          have : (b : ℚ) + 1 ≤ (m : ℚ) * (e : ℚ) := by exact_mod_cast hbm
          field_simp [ne_of_gt heQ]
          linarith
        have hinv : (1 : ℚ) / (b2 : ℚ) ≤ 1 / (e : ℚ) :=
          one_div_le_one_div_of_le heQ (Nat.cast_le.2 he_le)
        have hma : (m : ℚ) = (n : ℚ) - (a : ℚ) := by rw [Nat.cast_sub (by omega)]
        linarith
      · have hbe : (b : ℚ) / (e : ℚ) ≤ (n : ℚ) / (b2 : ℚ) := by
          calc (b : ℚ) / (e : ℚ) ≤ (n : ℚ) / (e : ℚ) :=
                div_le_div_of_nonneg_right (Nat.cast_le.2 hbn) (le_of_lt heQ)
            _ ≤ (n : ℚ) / (b2 : ℚ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb2Q (Nat.cast_le.2 (by omega))
        have hnb2 : (n : ℚ) / (b2 : ℚ) ≤ 2 - 1 / (b2 : ℚ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hb2Q]
          have : n + 1 ≤ 2 * b2 := by omega
          exact_mod_cast this
        have haQ : (a : ℚ) ≤ (n : ℚ) - 2 := by
          have : a + 2 ≤ n := by omega
          have : (a : ℚ) + 2 ≤ (n : ℚ) := by exact_mod_cast this
          linarith
        linarith
    rcases h1 with rfl | rfl
    · simp only [Nat.cast_one, div_one] at hlt ⊢
      exact hcase w0 w1 d1 hw0 hw0n hw0ne hw1 hw1n (by omega) hlt
    · simp only [Nat.cast_one, div_one] at hlt ⊢
      rw [add_comm] at hlt ⊢
      exact hcase w1 w0 d0 hw1 hw1n hw1ne hw0 hw0n (by omega) hlt
  · push Not at h1
    have hge : (2 ≤ d0 ∧ 3 ≤ d1) ∨ (3 ≤ d0 ∧ 2 ≤ d1) := by omega
    have hbound : (w0 : ℚ) / (d0 : ℚ) + (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 2 + (n : ℚ) / 3 := by
      rcases hge with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1 : (w0 : ℚ) / (d0 : ℚ) ≤ (n : ℚ) / 2 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw0n) (by norm_num) (by exact_mod_cast ha)
        have h2 : (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 3 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw1n) (by norm_num) (by exact_mod_cast hb)
        linarith
      · have h1 : (w0 : ℚ) / (d0 : ℚ) ≤ (n : ℚ) / 3 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw0n) (by norm_num) (by exact_mod_cast ha)
        have h2 : (w1 : ℚ) / (d1 : ℚ) ≤ (n : ℚ) / 2 :=
          div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hw1n) (by norm_num) (by exact_mod_cast hb)
        linarith
    have hb2_ge : (3 : ℚ) ≤ (b2 : ℚ) := by exact_mod_cast (by omega : 3 ≤ b2)
    have hn4Q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hcmp : (n : ℚ) / 2 + (n : ℚ) / 3 ≤ (n : ℚ) - 1 / (b2 : ℚ) := by
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      have h1 : (n : ℚ) - ((n : ℚ) / 2 + (n : ℚ) / 3) = (n : ℚ) / 6 := by ring
      rw [h1, div_le_div_iff₀ hb2Q (by norm_num)]
      nlinarith
    linarith

private lemma sorted_indices {n : ℕ} (x : Fin n → ℕ) (r : Fin n) :
    ∃ f : ℕ → Fin n,
      (∀ i < n - 1, f i ≠ r) ∧
      (∀ i < n - 1, ∀ j < n - 1, f i = f j → i = j) ∧
      (∀ i, i + 1 < n - 1 →
        (((f (i + 1)).val + 1 : ℕ) : ℚ) / (x (f (i + 1)) : ℚ) ≤
          (((f i).val + 1 : ℕ) : ℚ) / (x (f i) : ℚ)) ∧
      (∑ i ∈ Finset.range (n - 1), (((f i).val + 1 : ℕ) : ℚ) / (x (f i) : ℚ) =
        ∑ j ∈ Finset.univ.erase r, ((j.val + 1 : ℕ) : ℚ) / (x j : ℚ)) := by
  let S : Finset (Fin n) := Finset.univ.erase r
  let score : Fin n → ℚ := fun j => ((j.val + 1 : ℕ) : ℚ) / (x j : ℚ)
  let L : List (Fin n) := S.toList.mergeSort (fun a b => decide (score b ≤ score a))
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList _
  have hlen : L.length = n - 1 := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin]
  have hnd : L.Nodup := hperm.nodup_iff.2 S.nodup_toList
  have hpair : L.Pairwise (fun a b => score b ≤ score a) := by
    have hp := List.pairwise_mergeSort (le := fun a b => decide (score b ≤ score a))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; linarith)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      S.toList
    exact hp.imp fun h => by simpa using h
  let f : ℕ → Fin n := fun i => if h : i < L.length then L[i] else r
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < L.length := by omega
    simp only [f, dif_pos hi']
    have hmem : L[i] ∈ S := Finset.mem_toList.1 (hperm.subset (List.getElem_mem hi'))
    exact Finset.ne_of_mem_erase hmem
  · intro i hi j hj heq
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    simp only [f, dif_pos hi', dif_pos hj'] at heq
    exact (List.Nodup.getElem_inj_iff hnd).1 heq
  · intro i hi
    have hi1 : i < L.length := by omega
    have hi2 : i + 1 < L.length := by omega
    simp only [f, dif_pos hi1, dif_pos hi2]
    exact (List.pairwise_iff_getElem.1 hpair) i (i + 1) hi1 hi2 (by omega)
  · have hsum_list : (L.map score).sum = ∑ j ∈ S, score j := by
      rw [(hperm.map score).sum_eq]
      change ((S.toList : Multiset (Fin n)).map score).sum = _
      rw [Finset.coe_toList]
      rfl
    rw [← hsum_list, ← hlen]
    have hsum_range : ∀ (M : List (Fin n)),
        ∑ i ∈ Finset.range M.length, score (if h : i < M.length then M[i] else r) =
          (M.map score).sum := by
      intro M
      rw [← Fin.sum_univ_eq_sum_range (fun i => score (if h : i < M.length then M[i] else r)) M.length]
      have h1 : ∀ i : Fin M.length,
          score (if h : (i : ℕ) < M.length then M[(i : ℕ)] else r) = score M[i.val] := by
        intro i; rw [dif_pos i.isLt]
      simp_rw [h1]
      exact (List.sum_ofFn (f := fun i : Fin M.length => score M[i.val])).symm.trans (by
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp)
    exact hsum_range L

end A398550H2Proof

theorem OMA.solution : OMA.R_oeis_a398550_R1.H2 := by
  intro n hn m hm
  rcases hm with ⟨x, ⟨hinj, hpos, hsum⟩, r, rfl⟩
  obtain ⟨f, hne_r, hfinj, hfdec, hfsum⟩ := A398550H2Proof.sorted_indices x r
  let w : ℕ → ℕ := fun i => (f i).val + 1
  let d : ℕ → ℕ := fun i => x (f i)
  have hwpos : ∀ i < n - 1, 0 < w i := fun i _ => Nat.succ_pos _
  have hdpos : ∀ i < n - 1, 0 < d i := fun i _ => hpos (f i)
  have hwn : ∀ i < n - 1, w i ≤ n := fun i _ => (f i).isLt
  have hwne_r : ∀ i < n - 1, w i ≠ r.val + 1 := by
    intro i hi heq
    dsimp only [w] at heq
    exact hne_r i hi (Fin.ext (by omega))
  have hwinj : ∀ i < n - 1, ∀ j < n - 1, w i = w j → i = j := by
    intro i hi j hj heq
    dsimp only [w] at heq
    exact hfinj i hi j hj (Fin.ext (by omega))
  have hdinj : ∀ i < n - 1, ∀ j < n - 1, d i = d j → i = j := by
    intro i hi j hj heq
    exact hfinj i hi j hj (hinj heq)
  have hsum_rem : ∑ i ∈ Finset.range (n - 1), (w i : ℚ) / (d i : ℚ) =
      (n : ℚ) - ((r.val + 1 : ℕ) : ℚ) / (x r : ℚ) := by
    rw [hfsum]
    have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin n => ((j.val + 1 : ℕ) : ℚ) / (x j : ℚ))
      (Finset.mem_univ r)
    linarith
  have hlt : ∑ i ∈ Finset.range (n - 1), (w i : ℚ) / (d i : ℚ) < (n : ℚ) := by
    rw [hsum_rem]
    have : (0 : ℚ) < ((r.val + 1 : ℕ) : ℚ) / (x r : ℚ) :=
      div_pos (Nat.cast_pos.2 (Nat.succ_pos _)) (Nat.cast_pos.2 (hpos r))
    linarith
  have hfinish : ∀ Q : ℕ, 0 < Q →
      ∑ i ∈ Finset.range (n - 1), (w i : ℚ) / (d i : ℚ) ≤ (n : ℚ) - 1 / (Q : ℚ) →
      (r.val + 1) * Q ≤ greedyMaximum n → x r ≤ greedyMaximum n := by
    intro Q hQ hle hmul
    rw [hsum_rem] at hle
    have h1 : (1 : ℚ) / (Q : ℚ) ≤ ((r.val + 1 : ℕ) : ℚ) / (x r : ℚ) := by linarith
    rw [div_le_div_iff₀ (Nat.cast_pos.2 hQ) (Nat.cast_pos.2 (hpos r))] at h1
    have h2 : x r ≤ (r.val + 1) * Q := by
      have : (x r : ℚ) ≤ ((r.val + 1 : ℕ) : ℚ) * (Q : ℚ) := by linarith
      exact_mod_cast this
    exact le_trans h2 hmul
  have hbase1_std : (w 0 : ℚ) / (d 0 : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
    have hd0 : 1 ≤ d 0 := hdpos 0 (by omega)
    by_cases h1 : d 0 = 1
    · rw [h1, Nat.cast_one, div_one]
      have hwlt : w 0 < n := by
        have hle : (w 0 : ℚ) / (d 0 : ℚ) ≤ ∑ i ∈ Finset.range (n - 1), (w i : ℚ) / (d i : ℚ) := by
          refine Finset.single_le_sum (f := fun i => (w i : ℚ) / (d i : ℚ))
            (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Finset.mem_range.2 (by omega))
        rw [h1, Nat.cast_one, div_one] at hle
        exact_mod_cast (lt_of_le_of_lt hle hlt)
      exact Nat.cast_le.2 (by omega)
    · have hd2 : 2 ≤ d 0 := by omega
      have hle1 : (w 0 : ℚ) / (d 0 : ℚ) ≤ (n : ℚ) / 2 :=
        div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (hwn 0 (by omega))) (by norm_num)
          (by exact_mod_cast hd2)
      have hn4Q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      linarith
  have hprod_from_list : ∀ (L : List ℕ), L.Nodup → L.Pairwise (· ≥ ·) →
      (∀ i < n - 1, w i ∈ L) →
      ∀ r, r ≤ n - 1 → ∏ i ∈ Finset.range r, w i ≤ (L.take r).prod := by
    intro L hnd hsort hmem r hr
    let S := (Finset.range r).image w
    have hinj_r : Set.InjOn w (Finset.range r) := by
      intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact hwinj i (by omega) j (by omega) heq
    have hcard : S.card = r := by
      rw [Finset.card_image_of_injOn hinj_r, Finset.card_range]
    have hprod_eq : ∏ i ∈ Finset.range r, w i = ∏ x ∈ S, x :=
      (Finset.prod_image (f := fun x : ℕ => x) hinj_r).symm
    rw [hprod_eq, ← hcard]
    refine A398550H2Proof.prod_subset_le_take_prod hnd hsort S fun x hx => ?_
    rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
    exact hmem i (by have := Finset.mem_range.1 hi; omega)
  have hlt2 : (w 0 : ℚ) / (d 0 : ℚ) + (w 1 : ℚ) / (d 1 : ℚ) < (n : ℚ) := by
    have hle : ∑ i ∈ Finset.range 2, (w i : ℚ) / (d i : ℚ) ≤
        ∑ i ∈ Finset.range (n - 1), (w i : ℚ) / (d i : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at hle
    linarith
  have hL_ok : ∀ (a b : ℕ) (ws : List ℕ), ws.Pairwise (· > ·) →
      (∀ x ∈ ws, x < b) → b < a →
      (a :: b :: ws).Nodup ∧ (a :: b :: ws).Pairwise (· ≥ ·) := by
    intro a b ws hws hltb hba
    have hgt : (a :: b :: ws).Pairwise (· > ·) :=
      List.pairwise_cons.2 ⟨fun x hx => by
        rcases List.mem_cons.1 hx with rfl | h'
        · omega
        · have := hltb x h'; omega,
        List.pairwise_cons.2 ⟨fun x hx => hltb x hx, hws⟩⟩
    exact ⟨hgt.imp fun h => ne_of_gt h, hgt.imp fun h => le_of_lt h⟩
  set rw_val := r.val + 1
  have hrw_le : rw_val ≤ n := r.isLt
  have hinit_std : ((n - 1 : ℕ) : ℚ) + (n : ℚ) / ((n + 1 : ℕ) : ℚ) =
      (n : ℚ) - 1 / ((n + 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hn1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp [hn1]
    push_cast; ring
  by_cases h1 : rw_val = 1
  · let ws := A398550H2Proof.descRange (n - 2) 3 ++ [2]
    have hwslen : ws.length + 2 = n - 1 := by
      simp only [ws, List.length_append, List.length_singleton]
      by_cases h4 : n = 4
      · subst h4; simp [A398550H2Proof.descRange]
      · rw [A398550H2Proof.descRange_length (by omega)]; omega
    have hrun := A398550H2Proof.run_induction (n := n) (n - 1) n (n + 1) ws w d
      (by omega) (by omega) (by omega)
      (by intro x hx; simp only [ws, List.mem_append, List.mem_singleton,
            A398550H2Proof.descRange_mem] at hx; omega)
      hinit_std
      (by rw [hwslen]; exact hwpos) (by rw [hwslen]; exact hdpos)
      (by rw [hwslen]; exact hfdec) hbase1_std
      (A398550H2Proof.base2_std hn (hwpos 0 (by omega)) (hwn 0 (by omega))
        (hwpos 1 (by omega)) (hwn 1 (by omega))
        (hdpos 0 (by omega)) (hdpos 1 (by omega))
        (fun h => absurd (hdinj 0 (by omega) 1 (by omega) h) (by omega)) hlt2)
      (by
        intro s hs3 hsle
        have hws_gt : ws.Pairwise (· > ·) :=
          A398550H2Proof.pairwise_gt_append (A398550H2Proof.descRange_pairwise_gt _ _)
            (List.pairwise_singleton _ _) (fun x hx y hy => by
              rw [A398550H2Proof.descRange_mem] at hx; rw [List.mem_singleton] at hy; omega)
        obtain ⟨hLnd, hLpair⟩ := hL_ok n (n - 1) ws hws_gt
          (fun x hx => by
            simp only [ws, List.mem_append, List.mem_singleton, A398550H2Proof.descRange_mem] at hx
            omega) (by omega)
        have hL := hprod_from_list (n :: (n - 1) :: ws) hLnd hLpair
          (fun i hi => by
            simp only [ws, List.mem_cons, List.mem_append,
              A398550H2Proof.descRange_mem]
            have := hwpos i hi; have := hwn i hi; have := hwne_r i hi
            omega)
          s (by omega)
        obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
        simp only [List.take_succ_cons, List.prod_cons] at hL
        have hsub : j + 2 - 2 = j := by omega
        rw [hsub]
        linarith [show n * ((n - 1) * (ws.take j).prod) = (n - 1) * n * (ws.take j).prod by ring])
      (by rw [hwslen]; exact hlt)
    rw [hwslen] at hrun
    refine hfinish (A398550H2Proof.foldStep (n + 1) ws)
      (A398550H2Proof.foldStep_pos (by omega) ws) hrun ?_
    rw [h1, one_mul]
    unfold greedyMaximum
    rw [A398550H2Proof.descRange_eq_core n hn]
    change A398550H2Proof.foldStep (n + 1) (A398550H2Proof.descRange (n - 2) 3 ++ [2]) ≤
      2 * A398550H2Proof.foldStep (n + 1) (A398550H2Proof.descRange (n - 2) 3 ++ [1])
    simp only [A398550H2Proof.foldStep, List.foldl_append, List.foldl_cons, List.foldl_nil,
      A398550H2Proof.step]
    nlinarith
  · by_cases h2 : rw_val = 2
    · let ws := A398550H2Proof.descRange (n - 2) 3 ++ [1]
      have hwslen : ws.length + 2 = n - 1 := by
        simp only [ws, List.length_append, List.length_singleton]
        by_cases h4 : n = 4
        · subst h4; simp [A398550H2Proof.descRange]
        · rw [A398550H2Proof.descRange_length (by omega)]; omega
      have hrun := A398550H2Proof.run_induction (n := n) (n - 1) n (n + 1) ws w d
        (by omega) (by omega) (by omega)
        (by intro x hx; simp only [ws, List.mem_append, List.mem_singleton,
              A398550H2Proof.descRange_mem] at hx; omega)
        hinit_std
        (by rw [hwslen]; exact hwpos) (by rw [hwslen]; exact hdpos)
        (by rw [hwslen]; exact hfdec) hbase1_std
        (A398550H2Proof.base2_std hn (hwpos 0 (by omega)) (hwn 0 (by omega))
          (hwpos 1 (by omega)) (hwn 1 (by omega))
          (hdpos 0 (by omega)) (hdpos 1 (by omega))
          (fun h => absurd (hdinj 0 (by omega) 1 (by omega) h) (by omega)) hlt2)
        (by
          intro s hs3 hsle
          have hws_gt : ws.Pairwise (· > ·) :=
            A398550H2Proof.pairwise_gt_append (A398550H2Proof.descRange_pairwise_gt _ _)
              (List.pairwise_singleton _ _) (fun x hx y hy => by
                rw [A398550H2Proof.descRange_mem] at hx; rw [List.mem_singleton] at hy; omega)
          obtain ⟨hLnd, hLpair⟩ := hL_ok n (n - 1) ws hws_gt
            (fun x hx => by
              simp only [ws, List.mem_append, List.mem_singleton, A398550H2Proof.descRange_mem] at hx
              omega) (by omega)
          have hL := hprod_from_list (n :: (n - 1) :: ws) hLnd hLpair
            (fun i hi => by
              simp only [ws, List.mem_cons, List.mem_append,
                A398550H2Proof.descRange_mem]
              have := hwpos i hi; have := hwn i hi; have := hwne_r i hi
              omega)
            s (by omega)
          obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
          simp only [List.take_succ_cons, List.prod_cons] at hL
          have hsub : j + 2 - 2 = j := by omega
          rw [hsub]
          linarith [show n * ((n - 1) * (ws.take j).prod) = (n - 1) * n * (ws.take j).prod by ring])
        (by rw [hwslen]; exact hlt)
      rw [hwslen] at hrun
      refine hfinish (A398550H2Proof.foldStep (n + 1) ws)
        (A398550H2Proof.foldStep_pos (by omega) ws) hrun ?_
      rw [h2]
      unfold greedyMaximum
      rw [A398550H2Proof.descRange_eq_core n hn]
      exact le_rfl
    · by_cases hn_eq : rw_val = n
      · let ws := A398550H2Proof.descRange (n - 3) 2 ++ [1]
        have hwslen : ws.length + 2 = n - 1 := by
          simp only [ws, List.length_append, List.length_singleton]
          by_cases h4 : n = 4
          · subst h4; simp [A398550H2Proof.descRange]
          · rw [A398550H2Proof.descRange_length (by omega)]; omega
        have hinit_n : ((n - 1 : ℕ) : ℚ) + ((n - 2 : ℕ) : ℚ) / ((n - 1 : ℕ) : ℚ) =
            (n : ℚ) - 1 / ((n - 1 : ℕ) : ℚ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hne : (n : ℚ) - 1 ≠ 0 := by
            have : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
            linarith
          field_simp [hne]
          push_cast; ring
        have hrun := A398550H2Proof.run_induction (n := n) (n - 1) (n - 2) (n - 1) ws w d
          (by omega) (by omega) (by omega)
          (by intro x hx; simp only [ws, List.mem_append, List.mem_singleton,
                A398550H2Proof.descRange_mem] at hx; omega)
          hinit_n
          (by rw [hwslen]; exact hwpos) (by rw [hwslen]; exact hdpos)
          (by rw [hwslen]; exact hfdec) hbase1_std
          (A398550H2Proof.base2_omit_n hn (hwpos 0 (by omega))
            (by have := hwn 0 (by omega); have := hwne_r 0 (by omega); omega)
            (hwpos 1 (by omega))
            (by have := hwn 1 (by omega); have := hwne_r 1 (by omega); omega)
            (fun h => absurd (hwinj 0 (by omega) 1 (by omega) h) (by omega))
            (hdpos 0 (by omega)) (hdpos 1 (by omega))
            (fun h => absurd (hdinj 0 (by omega) 1 (by omega) h) (by omega)) hlt2)
          (by
            intro s hs3 hsle
            have hws_gt : ws.Pairwise (· > ·) :=
              A398550H2Proof.pairwise_gt_append (A398550H2Proof.descRange_pairwise_gt _ _)
                (List.pairwise_singleton _ _) (fun x hx y hy => by
                  rw [A398550H2Proof.descRange_mem] at hx; rw [List.mem_singleton] at hy; omega)
            obtain ⟨hLnd, hLpair⟩ := hL_ok (n - 1) (n - 2) ws hws_gt
              (fun x hx => by
                simp only [ws, List.mem_append, List.mem_singleton, A398550H2Proof.descRange_mem] at hx
                omega) (by omega)
            have hL := hprod_from_list ((n - 1) :: (n - 2) :: ws) hLnd hLpair
              (fun i hi => by
                simp only [ws, List.mem_cons, List.mem_append,
                  A398550H2Proof.descRange_mem]
                have := hwpos i hi; have := hwn i hi; have := hwne_r i hi
                omega)
              s (by omega)
            obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
            simp only [List.take_succ_cons, List.prod_cons] at hL
            have hsub : j + 2 - 2 = j := by omega
            rw [hsub]
            linarith [show (n - 1) * ((n - 2) * (ws.take j).prod) =
              (n - 1) * (n - 2) * (ws.take j).prod by ring])
          (by rw [hwslen]; exact hlt)
        rw [hwslen] at hrun
        refine hfinish (A398550H2Proof.foldStep (n - 1) ws)
          (A398550H2Proof.foldStep_pos (by omega) ws) hrun ?_
        rw [hn_eq]
        exact A398550H2Proof.bound_top n hn
      · by_cases hn1_eq : rw_val = n - 1
        · set b2 := n / 2 + 1
          let ws := A398550H2Proof.descRange (n - 3) 2 ++ [1]
          have hwslen : ws.length + 2 = n - 1 := by
            simp only [ws, List.length_append, List.length_singleton]
            by_cases h4 : n = 4
            · subst h4; simp [A398550H2Proof.descRange]
            · rw [A398550H2Proof.descRange_length (by omega)]; omega
          have hinit_n1 : ((n - 2 : ℕ) : ℚ) + ((2 * b2 - 1 : ℕ) : ℚ) / (b2 : ℚ) =
              (n : ℚ) - 1 / (b2 : ℚ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have hb2ne : (b2 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
            field_simp [hb2ne]
            push_cast; ring
          have hbase1_n1 : (w 0 : ℚ) / (d 0 : ℚ) ≤ ((n - 2 : ℕ) : ℚ) := by
            by_cases hd1 : d 0 = 1
            · rw [hd1, Nat.cast_one, div_one]
              have hwlt : w 0 < n := by
                have hle : (w 0 : ℚ) / (d 0 : ℚ) ≤
                    ∑ i ∈ Finset.range (n - 1), (w i : ℚ) / (d i : ℚ) :=
                  Finset.single_le_sum (f := fun i => (w i : ℚ) / (d i : ℚ))
                    (fun i _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                    (Finset.mem_range.2 (by omega))
                rw [hd1, Nat.cast_one, div_one] at hle
                exact_mod_cast (lt_of_le_of_lt hle hlt)
              have hne : w 0 ≠ n - 1 := by have := hwne_r 0 (by omega); omega
              exact Nat.cast_le.2 (by omega)
            · have hd2 : 2 ≤ d 0 := by have := hdpos 0 (by omega); omega
              have hle1 : (w 0 : ℚ) / (d 0 : ℚ) ≤ (n : ℚ) / 2 :=
                div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.2 (hwn 0 (by omega))) (by norm_num)
                  (by exact_mod_cast hd2)
              have hn4Q : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
              rw [Nat.cast_sub (by omega)]
              push_cast; linarith
          have hrun := A398550H2Proof.run_induction (n := n) (n - 2) (2 * b2 - 1) b2 ws w d
            (by omega) (by omega) (by omega)
            (by intro x hx; simp only [ws, List.mem_append, List.mem_singleton,
                  A398550H2Proof.descRange_mem] at hx; omega)
            hinit_n1
            (by rw [hwslen]; exact hwpos) (by rw [hwslen]; exact hdpos)
            (by rw [hwslen]; exact hfdec) hbase1_n1
            (A398550H2Proof.base2_omit_n1 hn (hwpos 0 (by omega)) (hwn 0 (by omega))
              (by have := hwne_r 0 (by omega); omega)
              (hwpos 1 (by omega)) (hwn 1 (by omega))
              (by have := hwne_r 1 (by omega); omega)
              (hdpos 0 (by omega)) (hdpos 1 (by omega))
              (fun h => absurd (hdinj 0 (by omega) 1 (by omega) h) (by omega)) hlt2)
            (by
              intro s hs3 hsle
              have hws_gt : ws.Pairwise (· > ·) :=
                A398550H2Proof.pairwise_gt_append (A398550H2Proof.descRange_pairwise_gt _ _)
                  (List.pairwise_singleton _ _) (fun x hx y hy => by
                    rw [A398550H2Proof.descRange_mem] at hx; rw [List.mem_singleton] at hy; omega)
              obtain ⟨hLnd, hLpair⟩ := hL_ok n (n - 2) ws hws_gt
                (fun x hx => by
                  simp only [ws, List.mem_append, List.mem_singleton, A398550H2Proof.descRange_mem] at hx
                  omega) (by omega)
              have hL := hprod_from_list (n :: (n - 2) :: ws) hLnd hLpair
                (fun i hi => by
                  simp only [ws, List.mem_cons, List.mem_append,
                    A398550H2Proof.descRange_mem]
                  have := hwpos i hi; have := hwn i hi; have := hwne_r i hi
                  omega)
                s (by omega)
              obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
              simp only [List.take_succ_cons, List.prod_cons] at hL
              have hsub : j + 2 - 2 = j := by omega
              rw [hsub]
              have hle_b2 : n ≤ 2 * b2 - 1 := by omega
              calc ∏ i ∈ Finset.range (j + 2), w i
                  ≤ n * ((n - 2) * (ws.take j).prod) := hL
                _ = (n - 2) * n * (ws.take j).prod := by ring
                _ ≤ (n - 2) * (2 * b2 - 1) * (ws.take j).prod :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hle_b2))
            (by rw [hwslen]; exact hlt)
          rw [hwslen] at hrun
          refine hfinish (A398550H2Proof.foldStep b2 ws)
            (A398550H2Proof.foldStep_pos (by omega) ws) hrun ?_
          have hb2_le : b2 ≤ n - 1 := by omega
          calc (r.val + 1) * A398550H2Proof.foldStep b2 ws
              ≤ n * A398550H2Proof.foldStep (n - 1) ws :=
                Nat.mul_le_mul hrw_le (A398550H2Proof.foldStep_mono hb2_le ws)
            _ ≤ greedyMaximum n := A398550H2Proof.bound_top n hn
        · have hw3 : 3 ≤ rw_val := by omega
          have hwn2 : rw_val ≤ n - 2 := by omega
          let ws := A398550H2Proof.descRange (n - 2) (rw_val + 1) ++
            A398550H2Proof.descRange (rw_val - 1) 2 ++ [1]
          have hwslen : ws.length + 2 = n - 1 := by
            simp only [ws, List.length_append, List.length_singleton]
            by_cases hhi : rw_val + 1 ≤ n - 2
            · rw [A398550H2Proof.descRange_length hhi,
                A398550H2Proof.descRange_length (by omega)]
              omega
            · have : A398550H2Proof.descRange (n - 2) (rw_val + 1) = [] := by
                simp [A398550H2Proof.descRange, hhi]
              rw [this, List.length_nil, A398550H2Proof.descRange_length (by omega)]
              omega
          have hrun := A398550H2Proof.run_induction (n := n) (n - 1) n (n + 1) ws w d
            (by omega) (by omega) (by omega)
            (by intro x hx; simp only [ws, List.mem_append, List.mem_singleton,
                  A398550H2Proof.descRange_mem] at hx; omega)
            hinit_std
            (by rw [hwslen]; exact hwpos) (by rw [hwslen]; exact hdpos)
            (by rw [hwslen]; exact hfdec) hbase1_std
            (A398550H2Proof.base2_std hn (hwpos 0 (by omega)) (hwn 0 (by omega))
              (hwpos 1 (by omega)) (hwn 1 (by omega))
              (hdpos 0 (by omega)) (hdpos 1 (by omega))
              (fun h => absurd (hdinj 0 (by omega) 1 (by omega) h) (by omega)) hlt2)
            (by
              intro s hs3 hsle
              have hws_gt : ws.Pairwise (· > ·) :=
                A398550H2Proof.pairwise_gt_append
                  (A398550H2Proof.pairwise_gt_append
                    (A398550H2Proof.descRange_pairwise_gt _ _)
                    (A398550H2Proof.descRange_pairwise_gt _ _)
                    (fun x hx y hy => by
                      rw [A398550H2Proof.descRange_mem] at hx hy; omega))
                  (List.pairwise_singleton _ _)
                  (fun x hx y hy => by
                    simp only [List.mem_append, A398550H2Proof.descRange_mem] at hx
                    rw [List.mem_singleton] at hy
                    omega)
              obtain ⟨hLnd, hLpair⟩ := hL_ok n (n - 1) ws hws_gt
                (fun x hx => by
                  simp only [ws, List.mem_append, List.mem_singleton, A398550H2Proof.descRange_mem] at hx
                  omega) (by omega)
              have hL := hprod_from_list (n :: (n - 1) :: ws) hLnd hLpair
                (fun i hi => by
                  simp only [ws, List.mem_cons, List.mem_append,
                    A398550H2Proof.descRange_mem]
                  have := hwpos i hi; have := hwn i hi; have := hwne_r i hi
                  omega)
                s (by omega)
              obtain ⟨j, rfl⟩ : ∃ j, s = j + 2 := ⟨s - 2, by omega⟩
              simp only [List.take_succ_cons, List.prod_cons] at hL
              have hsub : j + 2 - 2 = j := by omega
              rw [hsub]
              linarith [show n * ((n - 1) * (ws.take j).prod) =
                (n - 1) * n * (ws.take j).prod by ring])
            (by rw [hwslen]; exact hlt)
          rw [hwslen] at hrun
          refine hfinish (A398550H2Proof.foldStep (n + 1) ws)
            (A398550H2Proof.foldStep_pos (by omega) ws) hrun ?_
          exact A398550H2Proof.bound_mid n rw_val hn hw3 hwn2
