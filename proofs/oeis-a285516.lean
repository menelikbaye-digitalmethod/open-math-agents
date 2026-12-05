import OMAStatements.S_oeis_a285516
import Mathlib

namespace OMA.A285516Proof

open OMA.S_oeis_a285516

private noncomputable def r : ℝ := (3 + Real.sqrt 5) / 2
private noncomputable def α : ℝ := Real.sqrt 5 - 1

private lemma sqrt5_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < 5 := by norm_num
  have := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num)] at this

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : (5 : ℝ) < 3 ^ 2 := by norm_num
  have := Real.sqrt_lt_sqrt (by norm_num) h
  rwa [Real.sqrt_sq (by norm_num)] at this

private lemma alpha_pos : 0 < α := by
  unfold α; linarith [sqrt5_gt_two]

private lemma alpha_sq_lt_two : α ^ 2 < 2 := by
  unfold α
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [sqrt5_gt_two]

private lemma r_gt_two : 2 < r := by
  unfold r; linarith [sqrt5_gt_two]

private lemma r_lt_three : r < 3 := by
  unfold r; linarith [sqrt5_lt_three]

private lemma thirteen_alpha_ge : 16 ≤ 13 * α := by
  unfold α
  have h1 : (29 : ℝ) ^ 2 < (13 * Real.sqrt 5) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : (29 : ℝ) < 13 * Real.sqrt 5 := by
    nlinarith [Real.sqrt_nonneg 5]
  linarith

private lemma morph_append (u v : List Bool) : morph (u ++ v) = morph u ++ morph v := by
  simp [morph, List.flatMap_append]

private lemma morph_prefix {u v : List Bool} (h : u <+: v) : morph u <+: morph v := by
  rcases h with ⟨t, rfl⟩
  exact ⟨morph t, (morph_append u t).symm⟩

private lemma morph_iter_prefix (k : ℕ) {u v : List Bool} (h : u <+: v) :
    morph^[k] u <+: morph^[k] v := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact morph_prefix ih

private lemma evenWord_prefix_succ (k : ℕ) : evenWord k <+: evenWord (k + 1) := by
  unfold evenWord
  have hbase : [false] <+: morph^[2] [false] :=
    ⟨[true, false, true, false, true, false, true], rfl⟩
  have hiter := morph_iter_prefix (2 * k) hbase
  rw [← Function.iterate_add_apply] at hiter
  rwa [show 2 * k + 2 = 2 * (k + 1) by omega] at hiter

private lemma evenWord_prefix_of_le {a b : ℕ} (hab : a ≤ b) : evenWord a <+: evenWord b := by
  induction hab with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (evenWord_prefix_succ _)

private lemma length_morph_le_four_mul (w : List Bool) : (morph w).length ≤ 4 * w.length := by
  induction w with
  | nil => simp [morph]
  | cons x xs ih =>
    cases x <;> simp [morph, morphStep] at ih ⊢ <;> omega

private lemma length_morph_two_ge_eight (w : List Bool) :
    8 * w.length ≤ (morph^[2] w).length := by
  induction w with
  | nil => simp [morph]
  | cons x xs ih =>
    have hcons : morph^[2] (x :: xs) = morph^[2] [x] ++ morph^[2] xs := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
      rw [show x :: xs = [x] ++ xs from rfl, morph_append, morph_append]
    rw [hcons, List.length_append]
    cases x
    · have h0 : (morph^[2] [false]).length = 8 := by decide
      rw [h0]; simp only [List.length_cons]; omega
    · have h1 : (morph^[2] [true]).length = 12 := by decide
      rw [h1]; simp only [List.length_cons]; omega

private lemma length_evenWord_ge (k : ℕ) : 8 ^ k ≤ (evenWord k).length := by
  induction k with
  | zero => simp [evenWord]
  | succ k ih =>
    unfold evenWord at ih ⊢
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
    have h8 := length_morph_two_ge_eight (morph^[2 * k] [false])
    calc 8 ^ (k + 1) = 8 * 8 ^ k := by ring
      _ ≤ 8 * (morph^[2 * k] [false]).length := Nat.mul_le_mul_left 8 ih
      _ ≤ _ := h8

private lemma length_evenWord_le (k : ℕ) : (evenWord k).length ≤ 16 ^ k := by
  induction k with
  | zero => simp [evenWord]
  | succ k ih =>
    unfold evenWord at ih ⊢
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h1 := length_morph_le_four_mul (morph (morph^[2 * k] [false]))
    have h2 := length_morph_le_four_mul (morph^[2 * k] [false])
    calc (morph (morph (morph^[2 * k] [false]))).length
        ≤ 4 * (morph (morph^[2 * k] [false])).length := h1
      _ ≤ 4 * (4 * (morph^[2 * k] [false]).length) := Nat.mul_le_mul_left 4 h2
      _ ≤ 4 * (4 * 16 ^ k) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 4 ih)
      _ = 16 ^ (k + 1) := by ring

private lemma length_evenWord_gt (i : ℕ) : i < (evenWord (i + 1)).length := by
  have h2 : i < 8 ^ (i + 1) := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      have hpos : 0 < 8 ^ (i + 1) := by positivity
      calc i + 1 ≤ 8 ^ (i + 1) := ih
        _ < 8 * 8 ^ (i + 1) := by omega
        _ = 8 ^ (i + 1 + 1) := by ring
  have h1 := length_evenWord_ge (i + 1)
  omega

private lemma a285515_eq_getD {i k : ℕ} (hi : i < (evenWord k).length) :
    a285515 i = (evenWord k).getD i false := by
  unfold a285515
  rcases le_total k (i + 1) with hle | hle
  · rcases evenWord_prefix_of_le hle with ⟨t, ht⟩
    rw [← ht]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hi]
  · rcases evenWord_prefix_of_le hle with ⟨t, ht⟩
    have hi' := length_evenWord_gt i
    rw [← ht]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left hi']

private lemma take_evenWord_eq_map (m k : ℕ) (hm : m ≤ (evenWord k).length) :
    (evenWord k).take m = (List.range m).map a285515 := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hm]
  · intro i hi1 hi2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    have hi : i < (evenWord k).length := lt_of_lt_of_le (by simp at hi2; exact hi2) hm
    rw [a285515_eq_getD hi, List.getD_eq_getElem _ _ hi]

private lemma countP_range_eq_take (m k : ℕ) (hm : m ≤ (evenWord k).length) :
    (List.range m).countP (fun i => !a285515 i) = ((evenWord k).take m).countP (fun b => !b) := by
  rw [take_evenWord_eq_map m k hm, List.countP_map]
  rfl

/-- Discrepancy `D(u) = |u| - r * (#0 in u)`. -/
private noncomputable def D (u : List Bool) : ℝ :=
  (u.length : ℝ) - r * (u.countP (fun b => !b) : ℝ)

private lemma D_append (u v : List Bool) : D (u ++ v) = D u + D v := by
  unfold D
  simp only [List.length_append, List.countP_append, Nat.cast_add]
  ring

private lemma D_morph (u : List Bool) : D (morph u) = -α * D u := by
  induction u with
  | nil => simp [D, morph]
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, morph_append, D_append, D_append, ih]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    cases x
    · have h1 : D (morph [false]) = 2 := by simp [D, morph, morphStep]
      have h2 : D [false] = 1 - r := by simp [D]
      rw [h1, h2]; unfold r α; nlinarith [hsq]
    · have h1 : D (morph [true]) = 4 - 2 * r := by simp [D, morph, morphStep]; ring
      have h2 : D [true] = 1 := by simp [D]
      rw [h1, h2]; unfold r α; nlinarith [hsq]

private lemma abs_D_proper_prefix_step (x : Bool) {S : List Bool}
    (hpref : S <+: morphStep x) (hlen : S.length < (morphStep x).length) : |D S| ≤ 3 := by
  have hr2 := r_gt_two
  have hr3 := r_lt_three
  have hs3 := sqrt5_lt_three
  have hs2 := sqrt5_gt_two
  cases x
  · -- morphStep false = [true, true]
    rcases hpref with ⟨t, ht⟩
    cases S with
    | nil => simp [D]
    | cons a l =>
      cases l with
      | nil =>
        have ha : a = true := by simpa [morphStep] using congrArg List.head? ht
        subst ha
        have hD : D [true] = 1 := by simp [D]
        rw [hD]; norm_num
      | cons b l' =>
        simp [morphStep] at hlen
  · -- morphStep true = [false, true, false, true]
    rcases hpref with ⟨t, ht⟩
    cases S with
    | nil => simp [D]
    | cons a l1 =>
      have ha : a = false := by simpa [morphStep] using congrArg List.head? ht
      subst ha
      cases l1 with
      | nil =>
        have hD : D [false] = 1 - r := by simp [D]
        rw [hD, abs_le]; constructor <;> linarith
      | cons b l2 =>
        have hb : b = true := by
          have ht1 := congrArg List.tail ht
          simpa [morphStep] using congrArg List.head? ht1
        subst hb
        cases l2 with
        | nil =>
          have hD : D [false, true] = 2 - r := by simp [D]
          rw [hD, abs_le]; constructor <;> linarith
        | cons c l3 =>
          have hc : c = false := by
            have ht2 := congrArg (List.tail ∘ List.tail) ht
            simpa [morphStep] using congrArg List.head? ht2
          subst hc
          cases l3 with
          | nil =>
            have hD : D [false, true, false] = 3 - 2 * r := by simp [D]; ring
            rw [hD, abs_le]; unfold r; constructor <;> linarith
          | cons d l4 =>
            simp [morphStep] at hlen; omega

private lemma prefix_morph_decomp {P w : List Bool} (hP : P <+: morph w) :
    ∃ Q S : List Bool, Q <+: w ∧ |D S| ≤ 3 ∧ P = morph Q ++ S := by
  induction w generalizing P with
  | nil =>
    simp [morph] at hP
    subst hP
    exact ⟨[], [], List.prefix_refl _, by simp [D], by simp [morph]⟩
  | cons x xs ih =>
    rw [show morph (x :: xs) = morphStep x ++ morph xs from rfl] at hP
    rcases hP with ⟨t, ht⟩
    by_cases hlt : P.length < (morphStep x).length
    · have hpref : P <+: morphStep x := by
        refine ⟨(morphStep x).drop P.length, ?_⟩
        have hPeq : (morphStep x).take P.length = P := by
          have h1 := congrArg (List.take P.length) ht
          rw [List.take_left] at h1
          rw [List.take_append_of_le_length (by omega)] at h1
          exact h1.symm
        conv_rhs => rw [← List.take_append_drop P.length (morphStep x), hPeq]
      exact ⟨[], P, List.nil_prefix, abs_D_proper_prefix_step x hpref hlt, by simp [morph]⟩
    · have hge : (morphStep x).length ≤ P.length := Nat.le_of_not_lt hlt
      have h1 : P.take (morphStep x).length = morphStep x := by
        have := congrArg (List.take (morphStep x).length) ht
        rw [List.take_append_of_le_length hge, List.take_left] at this
        exact this
      have hdrop_pref : P.drop (morphStep x).length <+: morph xs := by
        refine ⟨t, ?_⟩
        have := congrArg (List.drop (morphStep x).length) ht
        rw [List.drop_append_of_le_length hge, List.drop_left] at this
        exact this
      obtain ⟨Q', S, hQ', hSD, hPdrop⟩ := ih hdrop_pref
      refine ⟨x :: Q', S, List.cons_prefix_cons.mpr ⟨rfl, hQ'⟩, hSD, ?_⟩
      calc P = P.take (morphStep x).length ++ P.drop (morphStep x).length :=
            (List.take_append_drop _ _).symm
        _ = morphStep x ++ (morph Q' ++ S) := by rw [h1, hPdrop]
        _ = morph (x :: Q') ++ S := by
            rw [show morph (x :: Q') = morphStep x ++ morph Q' from rfl, List.append_assoc]

private lemma abs_D_prefix_iter (k : ℕ) (c : Bool) (P : List Bool) (hP : P <+: morph^[k] [c]) :
    |D P| ≤ 16 * α ^ k - 13 := by
  induction k generalizing P with
  | zero =>
    simp only [Function.iterate_zero_apply, pow_zero, mul_one] at hP ⊢
    have hr2 := r_gt_two
    have hr3 := r_lt_three
    rcases hP with ⟨t, ht⟩
    cases P with
    | nil => simp [D]; norm_num
    | cons a l =>
      cases l with
      | nil =>
        have ha : a = c := by simpa using congrArg List.head? ht
        subst ha
        cases a
        · have hD : D [false] = 1 - r := by simp [D]
          rw [hD, abs_le]; constructor <;> linarith
        · have hD : D [true] = 1 := by simp [D]
          rw [hD]; norm_num
      | cons b l' =>
        have hlen := congrArg List.length ht
        simp at hlen
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hP
    obtain ⟨Q, S, hQ, hSD, rfl⟩ := prefix_morph_decomp hP
    have hQD := ih Q hQ
    have hαpos := alpha_pos
    have h13 := thirteen_alpha_ge
    rw [D_append, D_morph]
    calc |(-α * D Q) + D S|
        ≤ |-α * D Q| + |D S| := abs_add_le _ _
      _ = α * |D Q| + |D S| := by rw [abs_mul, abs_neg, abs_of_pos hαpos]
      _ ≤ α * (16 * α ^ k - 13) + 3 := by nlinarith [hQD, hSD]
      _ = 16 * α ^ (k + 1) - 13 * α + 3 := by rw [pow_succ']; ring
      _ ≤ 16 * α ^ (k + 1) - 13 := by linarith

private lemma discrepancy_bound (m k : ℕ) (hm : m ≤ (evenWord k).length) :
    |(m : ℝ) - r * ((List.range m).countP (fun i => !a285515 i) : ℝ)| ≤ 16 * (2 : ℝ) ^ k := by
  have hpref : (evenWord k).take m <+: morph^[2 * k] [false] := List.take_prefix m (evenWord k)
  have hD := abs_D_prefix_iter (2 * k) false ((evenWord k).take m) hpref
  rw [D, List.length_take, Nat.min_eq_left hm, ← countP_range_eq_take m k hm] at hD
  have hα2 : α ^ (2 * k) ≤ (2 : ℝ) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg α) (le_of_lt alpha_sq_lt_two) k
  linarith

private lemma countP_range_succ (m : ℕ) :
    (List.range (m + 1)).countP (fun i => !a285515 i) =
      (List.range m).countP (fun i => !a285515 i) + if !a285515 m then 1 else 0 := by
  rw [List.range_succ, List.countP_append]
  simp only [List.countP_cons, List.countP_nil]
  split_ifs <;> omega

private lemma exists_countP_eq (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ (List.range m).countP (fun i => !a285515 i) = n := by
  -- First show countP grows past n at some M
  have hgrow : ∃ M : ℕ, n ≤ (List.range M).countP (fun i => !a285515 i) := by
    -- Pick k large enough that 8^k - 16 * 2^k >= 3 * n
    have hpow : ∃ k : ℕ, 3 * n + 16 * 2 ^ k ≤ 8 ^ k := by
      refine ⟨n + 4, ?_⟩
      have h1 : ∀ t : ℕ, 3 * t + 16 * 2 ^ (t + 4) ≤ 8 ^ (t + 4) := by
        intro t
        induction t with
        | zero => norm_num
        | succ t ih =>
          have hpos : 1 ≤ 2 ^ (t + 4) := Nat.one_le_pow _ 2 (by norm_num)
          have e1 : 2 ^ (t + 1 + 4) = 2 * 2 ^ (t + 4) := by ring
          have e2 : 8 ^ (t + 1 + 4) = 8 * 8 ^ (t + 4) := by ring
          omega
      exact h1 n
    obtain ⟨k, hk⟩ := hpow
    refine ⟨(evenWord k).length, ?_⟩
    have hd := discrepancy_bound (evenWord k).length k le_rfl
    have hge := length_evenWord_ge k
    have hr3 := r_lt_three
    have h1 : ((evenWord k).length : ℝ) - r * ((List.range (evenWord k).length).countP
        (fun i => !a285515 i) : ℝ) ≤ 16 * (2 : ℝ) ^ k := (abs_le.mp hd).2
    have h2 : (8 : ℝ) ^ k ≤ ((evenWord k).length : ℝ) := by exact_mod_cast hge
    have h3 : (3 * (n : ℝ)) + 16 * (2 : ℝ) ^ k ≤ (8 : ℝ) ^ k := by exact_mod_cast hk
    have h4 : 3 * (n : ℝ) ≤ r * ((List.range (evenWord k).length).countP
        (fun i => !a285515 i) : ℝ) := by linarith
    have h5 : (n : ℝ) ≤ ((List.range (evenWord k).length).countP (fun i => !a285515 i) : ℝ) := by
      have hc0 : (0 : ℝ) ≤ ((List.range (evenWord k).length).countP (fun i => !a285515 i) : ℝ) :=
        Nat.cast_nonneg _
      nlinarith
    exact_mod_cast h5
  obtain ⟨M, hM⟩ := hgrow
  -- Discrete IVT from 0 to M
  have hivt : ∀ M : ℕ, n ≤ (List.range M).countP (fun i => !a285515 i) →
      ∃ m : ℕ, 1 ≤ m ∧ (List.range m).countP (fun i => !a285515 i) = n := by
    intro M
    induction M with
    | zero => simp; omega
    | succ M ih =>
      intro hle
      by_cases hprev : n ≤ (List.range M).countP (fun i => !a285515 i)
      · exact ih hprev
      · have hstep := countP_range_succ M
        have heq : (List.range (M + 1)).countP (fun i => !a285515 i) = n := by
          split_ifs at hstep <;> omega
        exact ⟨M + 1, by omega, heq⟩
  exact hivt M hM

private lemma a285516_spec {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ a285516 n ∧ (List.range (a285516 n)).countP (fun i => !a285515 i) = n := by
  have hne : n ≠ 0 := by omega
  unfold a285516
  rw [if_neg hne]
  exact Nat.sInf_mem (exists_countP_eq n hn)

private lemma exists_level (m : ℕ) : ∃ k : ℕ, m ≤ (evenWord k).length :=
  ⟨m + 1, le_of_lt (length_evenWord_gt m)⟩

private lemma bound_ratio {n K : ℕ} (hK : 4 ≤ K) (hn : 16 ^ K < n) :
    |(a285516 n : ℝ) / (n : ℝ) - r| ≤ 192 / (4 : ℝ) ^ (K - 1) := by
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 16 ^ K := Nat.one_le_pow K 16 (by norm_num)
    omega
  obtain ⟨hm1, hcnt⟩ := a285516_spec hn1
  set m := a285516 n
  classical
  set k := Nat.find (exists_level m)
  have hle_k : m ≤ (evenWord k).length := Nat.find_spec (exists_level m)
  have hn_le_m : n ≤ m := by
    rw [← hcnt]
    exact (List.countP_le_length).trans (by simp)
  have hk_ge : K ≤ k := by
    by_contra hlt
    have hlt' : k < K := by omega
    have h1 := length_evenWord_le k
    have h2 : 16 ^ k ≤ 16 ^ K := Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt')
    omega
  have hk_pos : 1 ≤ k := by omega
  have hgt_prev : (evenWord (k - 1)).length < m := by
    have hnot := Nat.find_min (exists_level m) (by omega : k - 1 < k)
    omega
  have hm_ge : (8 : ℝ) ^ (k - 1) ≤ (m : ℝ) := by
    have h8 := length_evenWord_ge (k - 1)
    exact_mod_cast (le_of_lt (lt_of_le_of_lt h8 hgt_prev))
  have hdisc : |(m : ℝ) - r * (n : ℝ)| ≤ 32 * (2 : ℝ) ^ (k - 1) := by
    have h0 := discrepancy_bound m k hle_k
    rw [hcnt] at h0
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk_pos]
    linarith
  have h32_le : 32 * (2 : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) * (8 : ℝ) ^ (k - 1) := by
    have hge3 : 3 ≤ k - 1 := by omega
    obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + 3 := ⟨k - 4, by omega⟩
    rw [ht]
    have hpow : (2 : ℝ) ^ t ≤ (8 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
    have e1 : (2 : ℝ) ^ (t + 3) = 8 * (2 : ℝ) ^ t := by ring
    have e2 : (8 : ℝ) ^ (t + 3) = 512 * (8 : ℝ) ^ t := by ring
    rw [e1, e2]; linarith
  have hrn_ge : (1 / 2 : ℝ) * (8 : ℝ) ^ (k - 1) ≤ r * (n : ℝ) := by
    have h1 : (m : ℝ) - r * (n : ℝ) ≤ 32 * (2 : ℝ) ^ (k - 1) := (abs_le.mp hdisc).2
    linarith
  have hn_ge : (1 / 6 : ℝ) * (8 : ℝ) ^ (k - 1) ≤ (n : ℝ) := by
    have hr3 := r_lt_three
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hratio : |(m : ℝ) / (n : ℝ) - r| = |(m : ℝ) - r * (n : ℝ)| / (n : ℝ) := by
    rw [show (m : ℝ) / (n : ℝ) - r = ((m : ℝ) - r * (n : ℝ)) / (n : ℝ) by
      field_simp [ne_of_gt hn_pos], abs_div, abs_of_pos hn_pos]
  rw [hratio]
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ (k - 1) := pow_pos (by norm_num) _
  have hstep1 : |(m : ℝ) - r * (n : ℝ)| / (n : ℝ) ≤
      (32 * (2 : ℝ) ^ (k - 1)) / ((1 / 6 : ℝ) * (8 : ℝ) ^ (k - 1)) := by
    exact div_le_div₀ (by positivity) hdisc (by positivity) hn_ge
  have hstep2 : (32 * (2 : ℝ) ^ (k - 1)) / ((1 / 6 : ℝ) * (8 : ℝ) ^ (k - 1)) =
      192 / (4 : ℝ) ^ (k - 1) := by
    have h8eq : (8 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (k - 1) := by
      rw [← mul_pow]; norm_num
    have h2ne : (2 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h4ne : (4 : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [h8eq]
    field_simp [h2ne, h4ne]
    ring
  have hstep3 : 192 / (4 : ℝ) ^ (k - 1) ≤ 192 / (4 : ℝ) ^ (K - 1) := by
    have h4le : (4 : ℝ) ^ (K - 1) ≤ (4 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (by norm_num) _) h4le
  linarith

theorem solve :
    Filter.Tendsto (fun n : ℕ => (a285516 n : ℝ) / (n : ℝ))
      Filter.atTop (nhds ((3 + Real.sqrt 5) / 2)) := by
  change Filter.Tendsto (fun n : ℕ => (a285516 n : ℝ) / (n : ℝ)) Filter.atTop (nhds r)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Filter.Tendsto (fun k : ℕ => (192 : ℝ) / (4 : ℝ) ^ k) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ => ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := hinv.const_mul (192 : ℝ)
    simp only [mul_zero] at hmul
    refine hmul.congr fun k => ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K0, hK0⟩ := htend ε hε
  set K := max K0 3 + 1
  have hK4 : 4 ≤ K := by omega
  have hKlt : (192 : ℝ) / (4 : ℝ) ^ (K - 1) < ε := by
    have h1 := hK0 (K - 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    exact h1
  refine ⟨16 ^ K + 1, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hb := bound_ratio hK4 (by omega : 16 ^ K < n)
  linarith

end OMA.A285516Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a285516.main :=
  OMA.A285516Proof.solve
