import OMAStatements.S_oeis_a286809

-- Problem: A286809: Positions of 1 in A286807; complement of A286808.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Everything up to the section on letters 1 is reused, unchanged, from the merged proof
proofs/oeis-a286808.lean on main (positions of 0 in the same word): the iterates are
00 (10)^0 1 (10)^1 1 (10)^3 1 ... (blocks alt(2^k - 1)), and the generic limit lemma. The rest is
the same counting argument for the letters 1: over the first N letters of the word, N minus twice
the number of letters 1 lies between -(log2 N + 1) and 2, so |a(n) - 2n| <= log2(8n + 8) + 2. -/

namespace OMA.S_oeis_a286809

open Filter Topology





/-! ### Generic limit lemma -/

lemma tendsto_log_div (K C : ℝ) :
    Tendsto (fun n : ℕ => (K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have h1 : Tendsto (fun n : ℕ => Real.log (n : ℝ) / n) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : ∀ᶠ n : ℕ in atTop, (K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ) =
      (K / Real.log 2) * (Real.log (n : ℝ) / n) + (K * Real.log 8 / Real.log 2 + C) * (1 / n) +
      (K * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) * (1 / n) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    have hsplit : Real.log (8 * n + 8) = Real.log 8 + Real.log n + Real.log (1 + 1 / n) := by
      rw [← Real.log_mul (by norm_num) (by linarith), ← Real.log_mul (by positivity)
        (by positivity)]
      congr 1
      field_simp
    unfold Real.logb
    rw [hsplit]
    field_simp
    ring
  have h3 : Tendsto (fun n : ℕ => K * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) atTop
      (𝓝 (K * Real.log (1 + 0) / Real.log 2)) := by
    apply Tendsto.div_const
    apply Tendsto.const_mul
    apply Tendsto.log _ (by norm_num)
    exact tendsto_const_nhds.add h2
  have hlim : Tendsto (fun n : ℕ => (K / Real.log 2) * (Real.log (n : ℝ) / n) +
      (K * Real.log 8 / Real.log 2 + C) * (1 / n) +
      (K * Real.log (1 + 1 / (n : ℝ)) / Real.log 2) * (1 / n)) atTop (𝓝 0) := by
    have := ((h1.const_mul (K / Real.log 2)).add
      (h2.const_mul (K * Real.log 8 / Real.log 2 + C))).add (h3.mul h2)
    simpa using this
  exact hlim.congr' (hb.mono fun n h => h.symm)

lemma lim_of_bound {f : ℕ → ℕ} {p q K C : ℝ} (hq : 0 < q)
    (h : ∀ n : ℕ, 1 ≤ n → |q * (f n : ℝ) - p * n| ≤ K * Real.logb 2 (8 * n + 8) + C) :
    Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 (p / q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ n : ℕ in atTop, ‖(f n : ℝ) / n - p / q‖ ≤
      (1 / q) * ((K * Real.logb 2 (8 * n + 8) + C) / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, show (f n : ℝ) / n - p / q = (q * f n - p * n) / (q * n) by
      field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q * n),
      div_le_iff₀ (by positivity)]
    have := h n hn
    calc |q * (f n : ℝ) - p * n| ≤ K * Real.logb 2 (8 * n + 8) + C := this
      _ = 1 / q * ((K * Real.logb 2 (8 * n + 8) + C) / n) * (q * n) := by field_simp
  have hlim := (tendsto_log_div K C).const_mul (1 / q)
  rw [mul_zero] at hlim
  exact squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) hb hlim

/-! ### The iterates -/

/-- alt(m) = (10)^m 1. -/
def alt : ℕ → List ℕ
  | 0 => [1]
  | m + 1 => 1 :: 0 :: alt m

lemma alt_head (m : ℕ) : ∃ r, alt m = 1 :: r := by
  cases m with
  | zero => exact ⟨[], rfl⟩
  | succ m => exact ⟨0 :: alt m, rfl⟩

lemma step_alt (m : ℕ) (v : List ℕ) : step (alt m ++ v) = alt (2 * m + 1) ++ step v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨r, hr⟩ := alt_head m
    have h1 : alt (m + 1) ++ v = 1 :: 0 :: 1 :: (r ++ v) := by
      rw [show alt (m + 1) = 1 :: 0 :: alt m from rfl, hr]
      rfl
    have h2 : step (1 :: 0 :: 1 :: (r ++ v)) = 1 :: 0 :: 1 :: 0 :: step (1 :: (r ++ v)) := rfl
    have h3 : alt m ++ v = 1 :: (r ++ v) := by rw [hr]; rfl
    rw [h1, h2, ← h3, ih, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring]
    rfl

/-- The blocks alt(2^k - 1), alt(2^(k+1) - 1), ..., n of them, concatenated. -/
def C (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => alt (2 ^ k - 1) ++ C (k + 1) n

lemma step_C (k n : ℕ) : step (C k n) = C (k + 1) n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [show C k (n + 1) = alt (2 ^ k - 1) ++ C (k + 1) n from rfl, step_alt, ih,
      show C (k + 1) (n + 1) = alt (2 ^ (k + 1) - 1) ++ C (k + 1 + 1) n from rfl]
    have := Nat.one_le_two_pow (n := k)
    have h : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      rw [pow_succ]
      omega
    rw [h]

lemma iter_eq (n : ℕ) : iter n = [0, 0] ++ C 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1) = step (iter n) from rfl, ih]
    show 0 :: 0 :: 1 :: step (C 0 n) = [0, 0] ++ C 0 (n + 1)
    rw [step_C]
    rfl

lemma alt_length (m : ℕ) : (alt m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show alt (m + 1) = 1 :: 0 :: alt m from rfl, List.length_cons, List.length_cons, ih]
    ring

lemma C_length (k n : ℕ) : (C k n).length + n + 2 ^ (k + 1) = 2 ^ (k + n + 1) := by
  induction n generalizing k with
  | zero => simp [C]
  | succ n ih =>
    have h := ih (k + 1)
    have h1 : (C k (n + 1)).length = 2 * (2 ^ k - 1) + 1 + (C (k + 1) n).length := by
      rw [show C k (n + 1) = alt (2 ^ k - 1) ++ C (k + 1) n from rfl, List.length_append,
        alt_length]
    have h2 := Nat.one_le_two_pow (n := k)
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    have e3 : 2 ^ (k + (n + 1) + 1) = 2 ^ (k + 1 + n + 1) := by ring_nf
    omega

lemma iter_length (n : ℕ) : (iter n).length + n = 2 ^ (n + 1) := by
  have h := C_length 0 n
  rw [iter_eq, List.length_append]
  simp only [List.length_cons, List.length_nil, zero_add] at h ⊢
  omega

lemma lt_iter_length (i : ℕ) : i < (iter (i + 1)).length := by
  have h1 := iter_length (i + 1)
  have h2 : i < 2 ^ i := Nat.lt_two_pow_self
  have h3 : 2 ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
  omega

lemma C_prefix (k n : ℕ) : C k n <+: C k (n + 1) := by
  induction n generalizing k with
  | zero => exact List.nil_prefix
  | succ n ih =>
    show alt (2 ^ k - 1) ++ C (k + 1) n <+: alt (2 ^ k - 1) ++ C (k + 1) (n + 1)
    exact (List.prefix_append_right_inj _).mpr (ih (k + 1))

/-- Each iterate is a prefix of the later ones. -/
lemma iter_prefix {m n : ℕ} (h : m ≤ n) : iter m <+: iter n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    refine ih.trans ?_
    rw [iter_eq, iter_eq]
    exact (List.prefix_append_right_inj _).mpr (C_prefix 0 n)

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma W_eq (n i : ℕ) (hi : i < (iter n).length) : W i = (iter n).getD i 0 := by
  unfold W
  rcases le_total (i + 1) n with h | h
  · exact getD_prefix (iter_prefix h) (lt_iter_length i)
  · exact (getD_prefix (iter_prefix h) hi).symm

/-! ### Counting letters 1 -/

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma O_succ (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma O_eq (n N : ℕ) (hN : N ≤ (iter n).length) : O N = ((iter n).take N).count 1 := by
  induction N with
  | zero => simp [O]
  | succ N ih =>
    have hN' : N < (iter n).length := by omega
    have hW : W N = (iter n)[N] := by rw [W_eq n N hN', List.getD_eq_getElem _ _ hN']
    rw [O_succ, ih (by omega), List.take_add_one, List.getElem?_eq_getElem hN', List.count_append,
      hW]
    simp [List.count_singleton]

/-- The excess of the length of L over twice its number of letters 1. -/
def el (L : List ℕ) : ℤ := (L.length : ℤ) - 2 * (L.count 1 : ℤ)

lemma el_append (l₁ l₂ : List ℕ) : el (l₁ ++ l₂) = el l₁ + el l₂ := by
  simp only [el, List.length_append, List.count_append]
  push_cast
  ring

lemma el_cons_one (l : List ℕ) : el (1 :: l) = el l - 1 := by
  rw [show 1 :: l = [1] ++ l from rfl, el_append]
  norm_num [el]
  ring

lemma el_cons_zero (l : List ℕ) : el (0 :: l) = el l + 1 := by
  rw [show 0 :: l = [0] ++ l from rfl, el_append]
  norm_num [el]
  ring

lemma alt_el (m : ℕ) : el (alt m) = -1 := by
  induction m with
  | zero => norm_num [el, alt]
  | succ m ih =>
    rw [show alt (m + 1) = 1 :: 0 :: alt m from rfl, el_cons_one, el_cons_zero, ih]
    ring

lemma alt_take_el (m t : ℕ) (ht : t ≤ 2 * m + 1) :
    -1 ≤ el ((alt m).take t) ∧ el ((alt m).take t) ≤ 0 := by
  induction m generalizing t with
  | zero =>
    interval_cases t <;> norm_num [el, alt]
  | succ m ih =>
    rcases t with _ | _ | t
    · norm_num [el]
    · norm_num [el, alt]
    · have h := ih t (by omega)
      have e : (alt (m + 1)).take (t + 1 + 1) = 1 :: 0 :: (alt m).take t := rfl
      rw [e, el_cons_one, el_cons_zero]
      constructor <;> linarith [h.1, h.2]

lemma C_take_el (k n t : ℕ) (ht : t ≤ (C k n).length) :
    -(n : ℤ) ≤ el ((C k n).take t) ∧ el ((C k n).take t) ≤ 0 := by
  induction n generalizing k t with
  | zero => simp [C, el]
  | succ n ih =>
    have e : C k (n + 1) = alt (2 ^ k - 1) ++ C (k + 1) n := rfl
    rw [e, List.length_append] at ht
    rw [e, List.take_append, el_append]
    rcases le_or_gt t (alt (2 ^ k - 1)).length with h | h
    · rw [Nat.sub_eq_zero_of_le h, List.take_zero]
      have := alt_take_el (2 ^ k - 1) t (by rw [alt_length] at h; exact h)
      have h0 : el [] = 0 := by simp [el]
      rw [h0]
      push_cast
      constructor <;> linarith [this.1, this.2]
    · rw [List.take_of_length_le h.le, alt_el]
      have := ih (k + 1) (t - (alt (2 ^ k - 1)).length) (by omega)
      push_cast
      constructor <;> linarith [this.1, this.2]

/-- Over the first N letters of W, with N at most the length of iterate n. -/
lemma O_bound_gen (n N : ℕ) (hN : N ≤ (iter n).length) :
    -(n : ℤ) ≤ (N : ℤ) - 2 * O N ∧ (N : ℤ) - 2 * O N ≤ 2 := by
  have hd : (N : ℤ) - 2 * O N = el ((iter n).take N) := by
    rw [el, O_eq n N hN, List.length_take, min_eq_left hN]
  have hlen : N - [0, 0].length ≤ (C 0 n).length := by
    rw [iter_eq, List.length_append] at hN
    omega
  rw [hd, iter_eq, List.take_append, el_append]
  have hC := C_take_el 0 n _ hlen
  have h00 : 0 ≤ el (List.take N [0, 0]) ∧ el (List.take N [0, 0]) ≤ 2 := by
    rcases (show N = 0 ∨ N = 1 ∨ 2 ≤ N by omega) with h | h | h
    · subst h
      norm_num [el]
    · subst h
      norm_num [el]
    · rw [List.take_of_length_le (by simpa using h)]
      norm_num [el]
  constructor <;> linarith [hC.1, hC.2, h00.1, h00.2]

lemma O_bound (N : ℕ) :
    -((Nat.log 2 N : ℤ) + 1) ≤ (N : ℤ) - 2 * O N ∧ (N : ℤ) - 2 * O N ≤ 2 := by
  have hlen : N ≤ (iter (Nat.log 2 N + 1)).length := by
    have h1 := iter_length (Nat.log 2 N + 1)
    have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
    have h3 : 2 ^ (Nat.log 2 N + 1 + 1) = 2 * 2 ^ (Nat.log 2 N).succ := by
      rw [Nat.succ_eq_add_one]
      ring
    have h4 : Nat.log 2 N < 2 ^ Nat.log 2 N := Nat.lt_two_pow_self
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · omega
    · have h5 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
      omega
  have h := O_bound_gen (Nat.log 2 N + 1) N hlen
  push_cast at h
  exact h

lemma ones_infinite : (setOf (fun i => W i = 1)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hconst : ∀ j, O (B + 1 + j) = O (B + 1) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have hno : ¬ W (B + 1 + j) = 1 := fun h => by
        have := hB h
        omega
      rw [show B + 1 + (j + 1) = B + 1 + j + 1 by ring, O_succ, if_neg hno, ih, add_zero]
  have hc := hconst (2 * O (B + 1) + 2)
  have hb := (O_bound (B + 1 + (2 * O (B + 1) + 2))).2
  rw [hc] at hb
  push_cast at hb
  omega

/-! ### The bounds -/

/-- From the count at the position of the n-th letter 1. -/
lemma a_props {n : ℕ} (hn : 1 ≤ n) :
    ((a n : ℕ) : ℤ) - 2 * n ≤ 2 ∧ -((Nat.log 2 (a n) : ℤ) + 1) ≤ ((a n : ℕ) : ℤ) - 2 * n := by
  set p := Nat.nth (fun i => W i = 1) (n - 1) with hp
  have hOp : O p = n - 1 := Nat.count_nth_of_infinite ones_infinite (n - 1)
  have hWp : W p = 1 := Nat.nth_mem_of_infinite ones_infinite (n - 1)
  have hO1 : O (p + 1) = n := by
    rw [O_succ, if_pos hWp, hOp]
    omega
  have ha : a n = p + 1 := rfl
  have hb := O_bound (p + 1)
  rw [hO1] at hb
  rw [ha]
  push_cast at hb ⊢
  constructor <;> linarith [hb.1, hb.2]

lemma a_one : a 1 = 3 := by
  have hc : Nat.count (fun i => W i = 1) 2 = 0 := by decide
  have hW : W 2 = 1 := by decide
  have h := Nat.nth_count (p := fun i => W i = 1) (n := 2) hW
  rw [hc] at h
  show Nat.nth (fun i => W i = 1) (1 - 1) + 1 = 3
  (rw [Nat.sub_self, h]) <;> rfl

lemma a_lt (n : ℕ) (hn : 1 ≤ n) : a n < 4 * n := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with h | h
  · subst h
    rw [a_one]
    norm_num
  · have := (a_props hn).1
    omega

/-- |a(n) - 2n| <= log2(8n + 8) + 2. -/
lemma a_bound {n : ℕ} (hn : 1 ≤ n) :
    |1 * (a n : ℝ) - 2 * n| ≤ 1 * Real.logb 2 (8 * n + 8) + 2 := by
  obtain ⟨h1, h2⟩ := a_props hn
  have hle : a n ≤ 8 * n + 8 := by omega
  have hlog : Nat.log 2 (a n) ≤ Nat.log 2 (8 * n + 8) := Nat.log_mono_right hle
  have hint : |((a n : ℕ) : ℤ) - 2 * n| ≤ Nat.log 2 (8 * n + 8) + 2 := by
    rw [abs_le]
    constructor <;> omega
  have hlogR : (Nat.log 2 (8 * n + 8) : ℝ) ≤ Real.logb 2 (8 * n + 8) := by
    calc (Nat.log 2 (8 * n + 8) : ℝ) ≤ Real.logb 2 ((8 * n + 8 : ℕ) : ℝ) :=
          Real.natLog_le_logb _ _
      _ = Real.logb 2 (8 * n + 8) := by push_cast; ring
  rw [abs_le] at hint
  have h1a : -((Nat.log 2 (8 * n + 8) : ℝ) + 2) ≤ (a n : ℝ) - 2 * (n : ℝ) := by
    exact_mod_cast hint.1
  have h1b : (a n : ℝ) - 2 * (n : ℝ) ≤ (Nat.log 2 (8 * n + 8) : ℝ) + 2 := by
    exact_mod_cast hint.2
  rw [abs_le]
  constructor <;> linarith

/-- Kimberling's conjecture: a(n)/n -> 2, and -2 < 2 - a(n)/n < 3 for n >= 1. -/
theorem conjecture : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 2) ∧
    ∀ n : ℕ, 1 ≤ n → -2 < 2 - (a n : ℝ) / n ∧ 2 - (a n : ℝ) / n < 3 := by
  refine ⟨?_, fun n hn => ?_⟩
  · have := lim_of_bound (f := a) (p := 2) (q := 1) (K := 1) (C := 2) (by norm_num)
      fun n hn => a_bound hn
    rw [div_one] at this
    exact this
  · have hlt := a_lt n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hlt' : (a n : ℝ) < 4 * n := by exact_mod_cast hlt
    have h4 : (a n : ℝ) / n < 4 := by
      rw [div_lt_iff₀ hn']
      linarith
    have h0 : 0 ≤ (a n : ℝ) / n := by positivity
    constructor <;> linarith

end OMA.S_oeis_a286809

theorem OMA.solution : type_of% @OMA.S_oeis_a286809.main :=
  OMA.S_oeis_a286809.conjecture
