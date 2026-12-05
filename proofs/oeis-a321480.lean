import OMAStatements.S_oeis_a321480

open OMA.S_oeis_a321480 (a noz)

private def stripped (l : List ℕ) : ℕ :=
  Nat.ofDigits 10 (l.filter (fun d => d ≠ 0))

private theorem stripped_cons_zero (l : List ℕ) : stripped (0 :: l) = stripped l := by
  unfold stripped
  rw [List.filter_cons_of_neg (by decide)]

private theorem stripped_cons_ne (d : ℕ) (l : List ℕ) (hd : d ≠ 0) :
    stripped (d :: l) = d + 10 * stripped l := by
  unfold stripped
  rw [List.filter_cons_of_pos (p := fun e : ℕ => decide (e ≠ 0)) (decide_eq_true hd),
    Nat.ofDigits_cons]

-- The additive margin lets the contraction survive a further nonzero low digit.
private theorem stripped_bound (l : List ℕ) (h : ∀ d ∈ l, d < 10) :
    stripped l = Nat.ofDigits 10 l ∨ 5 * stripped l + 4 ≤ Nat.ofDigits 10 l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons d l ih =>
    have hd := h d (by simp)
    specialize ih (fun e he => h e (by simp [he]))
    have hl : stripped l ≤ Nat.ofDigits 10 l := by omega
    by_cases hz : d = 0
    · subst d
      rw [stripped_cons_zero, Nat.ofDigits_cons, Nat.zero_add]
      omega
    · rw [stripped_cons_ne d l hz, Nat.ofDigits_cons]
      omega

private theorem noz_bound (m : ℕ) : noz m = m ∨ 5 * noz m + 4 ≤ m := by
  simpa only [stripped, noz, Nat.ofDigits_digits] using
    stripped_bound (Nat.digits 10 m) (fun d hd => Nat.digits_lt_base (by decide) hd)

private theorem noz_le (m : ℕ) : noz m ≤ m := by
  have := noz_bound m
  omega

private theorem noz_lt_of_tens_zero {m : ℕ} (hm : 100 ≤ m) (hz : m % 100 < 10) :
    noz m < m := by
  have e : m / 10 % 10 = 0 := by omega
  have hd : m / 10 ≠ 0 := by omega
  have hp : noz (m / 100) ≤ m / 100 := noz_le _
  have div : m / 10 / 10 = m / 100 := by omega
  change stripped (Nat.digits 10 m) < m
  rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : m ≠ 0),
    Nat.digits_eq_cons_digits_div (by decide) hd, e, div]
  by_cases hu : m % 10 = 0
  · rw [hu, stripped_cons_zero, stripped_cons_zero]
    change noz (m / 100) < m
    omega
  · rw [stripped_cons_ne _ _ hu, stripped_cons_zero]
    change m % 10 + 10 * noz (m / 100) < m
    omega

private def total (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => total k t + (k - t)

private def steps (k : ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | t + 1 => noz (k - t + steps k x t)

private theorem total_le (k t : ℕ) : total k t ≤ t * k := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [total, Nat.succ_mul]
    omega

private theorem total_double (k t : ℕ) (ht : t ≤ k) :
    2 * total k t + t * t = 2 * k * t + t := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    specialize ih (by omega)
    have hsub : k - t + t = k := by omega
    rw [total]
    calc
      2 * (total k t + (k - t)) + (t + 1) * (t + 1) =
          (2 * total k t + t * t) + 2 * (k - t + t) + 1 := by ring
      _ = 2 * k * (t + 1) + (t + 1) := by rw [ih, hsub]; ring

private theorem steps_bound (k x t : ℕ) :
    steps k x t = x + total k t ∨ 5 * steps k x t ≤ x + 5 * total k t := by
  induction t with
  | zero => exact Or.inl (by simp [steps, total])
  | succ t ih =>
    have h := noz_bound (k - t + steps k x t)
    simp only [steps, total]
    omega

private theorem steps_le (k x t : ℕ) : steps k x t ≤ x + total k t := by
  have := steps_bound k x t
  omega

-- Equality with the ordinary sum at a later time forces equality at each earlier time.
private theorem steps_eq_earlier (k x s t : ℕ) (hst : s ≤ t)
    (h : steps k x t = x + total k t) : steps k x s = x + total k s := by
  induction t with
  | zero => simpa [show s = 0 by omega] using h
  | succ t ih =>
    by_cases he : s = t + 1
    · simpa [he] using h
    apply ih (by omega)
    have hle := steps_le k x t
    have hn := noz_le (k - t + steps k x t)
    simp only [steps, total] at h
    omega

-- After aligning the next addend to a multiple of five, every twenty
-- additions advance the ordinary sum by ten modulo one hundred.
private theorem tens_zero_time (k x : ℕ) (hk : 205 ≤ k) :
    ∃ t, 0 < t ∧ t ≤ 205 ∧ (x + total k t) % 100 < 10 := by
  let r := k % 5
  let q := k / 5
  let j := 10 - (x + total k r) % 100 / 10
  have hkr : k = r + 5 * q := by dsimp [r, q]; omega
  have hr : r < 5 := by dsimp [r]; omega
  have hj : 0 < j ∧ j ≤ 10 := by dsimp [j]; omega
  let t := r + 20 * j
  have ht : 0 < t ∧ t ≤ 205 := by dsimp [t]; omega
  refine ⟨t, ht.1, ht.2, ?_⟩
  have hq : 2 * j ≤ q := by omega
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hq
  have H := total_double k t (by omega)
  have R := total_double k r (by omega)
  have he : 2 * total k t = 2 * total k r + 20 * j + 200 * (j * p) := by
    have e : 2 * k * t + t + r * r =
        (2 * k * r + r) + t * t + 20 * j + 200 * (j * p) := by
      dsimp [t]
      rw [hkr, hp]
      ring
    omega
  have he' : total k t = total k r + 10 * j + 100 * (j * p) := by omega
  rw [he']
  dsimp [j]
  omega

private theorem block_bound (k x : ℕ) (hk : 205 ≤ k) (hx : 100 ≤ x) :
    5 * steps k x 205 ≤ x + 5 * total k 205 := by
  rcases steps_bound k x 205 with he | hb
  · obtain ⟨t, ht0, ht, hz⟩ := tens_zero_time k x hk
    cases t with
    | zero => omega
    | succ t =>
      have hnext := steps_eq_earlier k x (t + 1) 205 ht he
      have hprev := steps_eq_earlier k x t 205 (by omega) he
      rw [steps, hprev, total, show k - t + (x + total k t) =
        x + (total k t + (k - t)) by omega] at hnext
      have hlt := noz_lt_of_tens_zero (by omega : 100 ≤ x + total k (t + 1)) hz
      rw [total] at hlt
      exact False.elim (hlt.ne hnext)
  · exact hb

private def finish : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => finish k (noz (k + 1 + x))

private theorem finish_split (k x t : ℕ) (ht : t ≤ k) :
    finish k x = finish (k - t) (steps k x t) := by
  induction t with
  | zero => simp [steps]
  | succ t ih =>
    rw [ih (by omega)]
    have e : k - t = (k - (t + 1)) + 1 := by omega
    conv_lhs => rw [e, finish, ← e]
    rfl

private theorem finish_bound (k x : ℕ) (hx : x ≤ 1000 * (k + 205)) :
    finish k x ≤ 500000 := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases hk : k < 205
    · rw [finish_split k x k le_rfl]
      simp only [Nat.sub_self, finish]
      have h := steps_le k x k
      have hs := total_le k k
      have hkk := Nat.mul_le_mul hk.le hk.le
      omega
    · rw [finish_split k x 205 (by omega)]
      apply ih (k - 205) (by omega)
      have hs := total_le k 205
      by_cases hsmall : x < 100
      · have h := steps_le k x 205
        omega
      · have h := block_bound k x (by omega) (by omega)
        omega

private theorem steps_eq_fold (k x t : ℕ) :
    steps k x t =
      (List.range t).foldl (fun acc i => noz (k - i + acc)) x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [steps, List.range_succ, List.foldl_append, ← ih]; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a321480.main := by
  refine ⟨500000, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [a, hn]
  · rw [a, if_neg hn, ← steps_eq_fold, ← show finish (n - 1) n =
      steps (n - 1) n (n - 1) by
        simpa [finish] using finish_split (n - 1) n (n - 1) le_rfl]
    exact finish_bound (n - 1) n (by omega)
