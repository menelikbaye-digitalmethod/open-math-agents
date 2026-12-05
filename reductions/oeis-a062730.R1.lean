import OMAStatements.S_oeis_a062730

-- Reduction oeis-a062730.R1 of A062730: Rows of Pascal's triangle which contain 3 terms in arithmetic progression.
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of the A062730 formula to the classification of large rows.

Proved here: row `m^2 - 2` (for `m >= 3`) has three consecutive entries in arithmetic progression,
row `m^2 - 4` (for `m >= 4`) has the entries at positions `u, u + 2, u + 4` in arithmetic progression,
rows below `24` are checked directly (they are `7, 12, 14, 19, 21, 23`), and the counting argument
that turns this description into the closed form for `a n`.

Remaining hypotheses, split by the shape of the progression `C(r,i) < C(r,j) < C(r,k)` in a row
`r >= 24`:
`H1`: three consecutive entries `i, i + 1, i + 2` in arithmetic progression force `r + 2` to be a
perfect square (the classical consecutive case, `(r - 2i - 2)^2 = r + 2`);
`H2`: a progression with `k >= i + 3` forces `r + 2` or `r + 4` to be a perfect square. -/

namespace OMA.R_oeis_a062730_R1

open OMA.S_oeis_a062730

/-- Consecutive entries in arithmetic progression. -/
def H1 : Prop :=
  ∀ r i : ℕ, 24 ≤ r → i + 2 ≤ r → r.choose i < r.choose (i + 1) →
    r.choose (i + 1) < r.choose (i + 2) →
    2 * r.choose (i + 1) = r.choose i + r.choose (i + 2) → IsSquare (r + 2)

/-- Non-consecutive entries in arithmetic progression. -/
def H2 : Prop :=
  ∀ r i j k : ℕ, 24 ≤ r → i < j → j < k → i + 3 ≤ k → k ≤ r →
    r.choose i < r.choose j → r.choose j < r.choose k →
    2 * r.choose j = r.choose i + r.choose k → IsSquare (r + 2) ∨ IsSquare (r + 4)

lemma large_rows (h1 : H1) (h2 : H2) (r : ℕ) (hr : 24 ≤ r) (h : HasThreeTermAP r) :
    IsSquare (r + 2) ∨ IsSquare (r + 4) := by
  obtain ⟨i, j, k, hij, hjk, hkr, c1, c2, c3⟩ := h
  rcases Nat.lt_or_ge k (i + 3) with hk | hk
  · have hj : j = i + 1 := by omega
    have hk' : k = i + 2 := by omega
    subst hj hk'
    exact Or.inl (h1 r i hr hkr c1 c2 c3)
  · exact h2 r i j k hr hij hjk hk hkr c1 c2 c3

lemma choose_succ_rel (n k : ℕ) : (n.choose (k + 1) : ℤ) * (k + 1) = n.choose k * (n - k : ℕ) := by
  exact_mod_cast Nat.choose_succ_right_eq n k

/-- Consecutive entries `t, t+1, t+2` of row `2t+m+2` when `2t+m+4 = m^2`. -/
lemma ap_consecutive (m t : ℕ) (hm : 3 ≤ m) (ht : 2 * t + m + 4 = m ^ 2) :
    HasThreeTermAP (2 * t + m + 2) := by
  set r := 2 * t + m + 2 with hr
  have h1 := choose_succ_rel r t
  have h2 := choose_succ_rel r (t + 1)
  have e1 : (r - t : ℕ) = t + m + 2 := by omega
  have e2 : (r - (t + 1) : ℕ) = t + m + 1 := by omega
  rw [e1] at h1
  rw [e2] at h2
  have pa : 0 < r.choose t := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose t : ℤ) with ha
  set b : ℤ := (r.choose (t + 1) : ℤ) with hb
  set c : ℤ := (r.choose (t + 1 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at h1 h2
  have hrel : (2 * t + m + 4 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast ht
  have hab : a < b := by nlinarith
  have hbc : b < c := by nlinarith
  have key : (a + c) * ((t + m + 2) * (t + 2)) = 2 * b * ((t + m + 2) * (t + 2)) := by
    linear_combination (-((t : ℤ) + 2)) * h1 + ((t : ℤ) + m + 2) * h2 - b * hrel
  have hpos : ((t : ℤ) + m + 2) * (t + 2) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨t, t + 1, t + 2, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · zify; exact hab
  · zify; exact hbc
  · zify; exact key2.symm


/-- Entries `u, u+2, u+4` of row `2u+m+4` when `2u+m+8 = m^2`. -/
lemma ap_step2 (m u : ℕ) (hm : 4 ≤ m) (hu : 2 * u + m + 8 = m ^ 2) :
    HasThreeTermAP (2 * u + m + 4) := by
  set r := 2 * u + m + 4 with hr
  have g1 := choose_succ_rel r u
  have g2 := choose_succ_rel r (u + 1)
  have g3 := choose_succ_rel r (u + 2)
  have g4 := choose_succ_rel r (u + 3)
  have e1 : (r - u : ℕ) = u + m + 4 := by omega
  have e2 : (r - (u + 1) : ℕ) = u + m + 3 := by omega
  have e3 : (r - (u + 2) : ℕ) = u + m + 2 := by omega
  have e4 : (r - (u + 3) : ℕ) = u + m + 1 := by omega
  rw [e1] at g1
  rw [e2] at g2
  rw [e3] at g3
  rw [e4] at g4
  have pa : 0 < r.choose u := Nat.choose_pos (by omega)
  set a : ℤ := (r.choose u : ℤ) with ha
  set b1 : ℤ := (r.choose (u + 1) : ℤ) with hb1
  set b : ℤ := (r.choose (u + 1 + 1) : ℤ) with hb
  set c1 : ℤ := (r.choose (u + 2 + 1) : ℤ) with hc1
  set c : ℤ := (r.choose (u + 3 + 1) : ℤ) with hc
  have hpa : (0 : ℤ) < a := by rw [ha]; exact_mod_cast pa
  push_cast at g1 g2 g3 g4
  have hrel : (2 * u + m + 8 : ℤ) = (m : ℤ) ^ 2 := by exact_mod_cast hu
  have hm' : (4 : ℤ) ≤ m := by exact_mod_cast hm
  have hab1 : a < b1 := by nlinarith
  have hb1b : b1 < b := by nlinarith
  have hbc1 : b < c1 := by nlinarith
  have hc1c : c1 < c := by nlinarith
  have hA : b * ((u + 1) * (u + 2)) = a * ((u + m + 4) * (u + m + 3)) := by
    linear_combination ((u : ℤ) + 1) * g2 + ((u : ℤ) + m + 3) * g1
  have hC : c * ((u + 3) * (u + 4)) = b * ((u + m + 2) * (u + m + 1)) := by
    linear_combination ((u : ℤ) + 3) * g4 + ((u : ℤ) + m + 1) * g3
  have key : (a + c) * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) =
      2 * b * (((u + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4))) := by
    linear_combination (-(((u : ℤ) + 3) * (u + 4))) * hA + (((u : ℤ) + m + 4) * (u + m + 3)) * hC +
      b * (-(m : ℤ) ^ 2 - 4 * m * u - 11 * m - 4 * u ^ 2 - 22 * u - 30) * hrel
  have hpos : (((u : ℤ) + m + 4) * (u + m + 3)) * ((u + 3) * (u + 4)) ≠ 0 := by positivity
  have key2 := mul_right_cancel₀ hpos key
  refine ⟨u, u + 2, u + 4, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · have : a < b := lt_trans hab1 hb1b
    zify; exact this
  · have : b < c := lt_trans hbc1 hc1c
    zify; exact this
  · zify; exact key2.symm

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 200000 in
lemma small_check : ∀ r < 24, ∀ k < r + 1, ∀ j < k, ∀ i < j,
    (r.factorial / (i.factorial * (r - i).factorial) < r.factorial / (j.factorial * (r - j).factorial) ∧
      r.factorial / (j.factorial * (r - j).factorial) < r.factorial / (k.factorial * (r - k).factorial) ∧
      2 * (r.factorial / (j.factorial * (r - j).factorial)) =
        r.factorial / (i.factorial * (r - i).factorial) +
          r.factorial / (k.factorial * (r - k).factorial)) →
    (r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23) := by
  decide +kernel

lemma small_rows (r : ℕ) (hr : r < 24) (h : HasThreeTermAP r) :
    r = 7 ∨ r = 12 ∨ r = 14 ∨ r = 19 ∨ r = 21 ∨ r = 23 := by
  obtain ⟨i, j, k, hij, hjk, hkr, h1, h2, h3⟩ := h
  rw [Nat.choose_eq_factorial_div_factorial (by omega : i ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r)] at h1 h3
  rw [Nat.choose_eq_factorial_div_factorial (by omega : j ≤ r),
    Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h2
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ r)] at h3
  exact small_check r hr k (by omega) j hjk i hij ⟨h1, h2, h3⟩

lemma row_sq_sub_two (m : ℕ) (hm : 3 ≤ m) : HasThreeTermAP (m ^ 2 - 2) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
  have h1 : (s + 3) * (s + 3 - 1) = (s + 3) * (s + 2) := by congr 1
  rw [h1] at hw'
  have ht : 2 * (w - 2) + (s + 3) + 4 = (s + 3) ^ 2 := by
    have : 2 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_consecutive (s + 3) (w - 2) hm ht
  have hr : 2 * (w - 2) + (s + 3) + 2 = (s + 3) ^ 2 - 2 := by omega
  rwa [hr] at this

lemma row_sq_sub_four (m : ℕ) (hm : 4 ≤ m) : HasThreeTermAP (m ^ 2 - 4) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_pred_self m
  have hw' : m * (m - 1) = w + w := hw
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 4 := ⟨m - 4, by omega⟩
  have h1 : (s + 4) * (s + 4 - 1) = (s + 4) * (s + 3) := by congr 1
  rw [h1] at hw'
  have hu : 2 * (w - 4) + (s + 4) + 8 = (s + 4) ^ 2 := by
    have : 4 ≤ w := by nlinarith
    zify [this] at hw' ⊢
    nlinarith
  have := ap_step2 (s + 4) (w - 4) hm hu
  have hr : 2 * (w - 4) + (s + 4) + 4 = (s + 4) ^ 2 - 4 := by omega
  rwa [hr] at this

lemma row_19 : HasThreeTermAP 19 := by
  refine ⟨4, 6, 7, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;>
    simp only [Nat.choose_eq_factorial_div_factorial (by omega : 4 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 6 ≤ 19),
      Nat.choose_eq_factorial_div_factorial (by omega : 7 ≤ 19)] <;> decide +kernel

/-! In the lemmas below `f` is the candidate enumeration of the rows (`f k = a (k + 1)`), given by
its first values `hs` and its even and odd branches: `f (2t) = (t+3)^2 - 4`, `f (2t+1) = (t+3)^2 - 2`. -/

lemma f_strictMono (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7) : StrictMono f := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  apply strictMono_nat_of_lt_succ
  intro k
  rcases Nat.lt_or_ge k 3 with hk | hk
  · interval_cases k <;> norm_num [s0, s1, s2, s3]
  · rcases Nat.lt_or_ge k 4 with hk4 | hk4
    · have : k = 3 := by omega
      subst this
      rw [s3, show 3 + 1 = 2 * 2 by rfl, he 2 le_rfl]
      norm_num
    · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
      · rw [he t (by omega), ho t (by omega)]
        omega
      · rw [ho t (by omega), show 2 * t + 1 + 1 = 2 * (t + 1) by ring, he (t + 1) (by omega)]
        nlinarith

lemma f_mem (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7) (k : ℕ) : HasThreeTermAP (f k) := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  rcases Nat.lt_or_ge k 4 with hk | hk
  · interval_cases k
    · rw [s0]; exact row_sq_sub_two 3 (by omega)
    · rw [s1]; exact row_sq_sub_four 4 (by omega)
    · rw [s2]; exact row_sq_sub_two 4 (by omega)
    · rw [s3]; exact row_19
  · rcases Nat.even_or_odd' k with ⟨t, rfl | rfl⟩
    · rw [he t (by omega)]
      have := row_sq_sub_four (t + 3) (by omega)
      have e : (t + 3) ^ 2 - 4 = t ^ 2 + 6 * t + 5 := by
        have : (t + 3) ^ 2 = t ^ 2 + 6 * t + 5 + 4 := by ring
        omega
      rwa [e] at this
    · rw [ho t (by omega)]
      have := row_sq_sub_two (t + 3) (by omega)
      have e : (t + 3) ^ 2 - 2 = t ^ 2 + 6 * t + 7 := by
        have : (t + 3) ^ 2 = t ^ 2 + 6 * t + 7 + 2 := by ring
        omega
      rwa [e] at this

lemma f_surj (h1 : H1) (h2 : H2) (f : ℕ → ℕ) (hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19)
    (he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5)
    (ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7)
    (r : ℕ) (hr : HasThreeTermAP r) : ∃ k, f k = r := by
  obtain ⟨s0, s1, s2, s3⟩ := hs
  rcases Nat.lt_or_ge r 24 with hlt | hge
  · rcases small_rows r hlt hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, s0⟩
    · exact ⟨1, s1⟩
    · exact ⟨2, s2⟩
    · exact ⟨3, s3⟩
    · exact ⟨4, by rw [show 4 = 2 * 2 by rfl, he 2 le_rfl]; norm_num⟩
    · exact ⟨5, by rw [show 5 = 2 * 2 + 1 by rfl, ho 2 le_rfl]; norm_num⟩
  · rcases large_rows h1 h2 r hge hr with ⟨m, hm⟩ | ⟨m, hm⟩
    · have m6 : 6 ≤ m := by nlinarith
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
      refine ⟨2 * s + 1, ?_⟩
      rw [ho s (by omega)]
      nlinarith
    · have m6 : 6 ≤ m := by nlinarith
      obtain ⟨s, rfl⟩ : ∃ s, m = s + 3 := ⟨m - 3, by omega⟩
      refine ⟨2 * s, ?_⟩
      rw [he s (by omega)]
      nlinarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a062730.main := by
  intro h1 h2 n hn
  let f : ℕ → ℕ := fun k =>
    if k = 0 then 7 else if k = 1 then 12 else if k = 2 then 14 else if k = 3 then 19
    else if Even k then (k / 2) ^ 2 + 6 * (k / 2) + 5 else (k / 2) ^ 2 + 6 * (k / 2) + 7
  have hs : f 0 = 7 ∧ f 1 = 12 ∧ f 2 = 14 ∧ f 3 = 19 := ⟨rfl, rfl, rfl, rfl⟩
  have he : ∀ t, 2 ≤ t → f (2 * t) = t ^ 2 + 6 * t + 5 := by
    intro t ht
    show (if 2 * t = 0 then 7 else if 2 * t = 1 then 12 else if 2 * t = 2 then 14
      else if 2 * t = 3 then 19 else if Even (2 * t) then (2 * t / 2) ^ 2 + 6 * (2 * t / 2) + 5
      else (2 * t / 2) ^ 2 + 6 * (2 * t / 2) + 7) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (even_two_mul t), show 2 * t / 2 = t by omega]
  have ho : ∀ t, 2 ≤ t → f (2 * t + 1) = t ^ 2 + 6 * t + 7 := by
    intro t ht
    have hne : ¬ Even (2 * t + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one t
    show (if 2 * t + 1 = 0 then 7 else if 2 * t + 1 = 1 then 12 else if 2 * t + 1 = 2 then 14
      else if 2 * t + 1 = 3 then 19 else if Even (2 * t + 1) then
        ((2 * t + 1) / 2) ^ 2 + 6 * ((2 * t + 1) / 2) + 5
      else ((2 * t + 1) / 2) ^ 2 + 6 * ((2 * t + 1) / 2) + 7) = _
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg hne, show (2 * t + 1) / 2 = t by omega]
  have hmono := f_strictMono f hs he ho
  have hinf : (Set.ofPred HasThreeTermAP).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro x
    exact ⟨f (x + 1), f_mem f hs he ho (x + 1),
      lt_of_lt_of_le (Nat.lt_succ_self x) (hmono.id_le _)⟩
  have hS : ∀ k, k ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred HasThreeTermAP),
      n < hf.toFinset.card } := fun k hf => absurd hf hinf
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := HasThreeTermAP) f
    (fun r hr => by
      obtain ⟨k, hk⟩ := f_surj h1 h2 f hs he ho r hr
      exact ⟨k, hS k, hk⟩)
    (fun k _ => f_mem f hs he ho k) (hmono.strictMonoOn _)
  have hval := heq (hS (n - 1))
  rw [a, ← hval]
  rcases Nat.even_or_odd' n with ⟨s, rfl | rfl⟩
  · have hev : Even (2 * s) := even_two_mul s
    rw [if_pos hev, show 2 * s - 1 = 2 * (s - 1) + 1 by omega, ho (s - 1) (by omega)]
    have : (2 * s) ^ 2 + 8 * (2 * s) + 8 = 4 * ((s - 1) ^ 2 + 6 * (s - 1) + 7) := by
      obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
      rw [show u + 1 - 1 = u by omega]
      ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hne : ¬ Even (2 * s + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one s
    rw [if_neg hne, show 2 * s + 1 - 1 = 2 * s by omega, he s (by omega)]
    have : (2 * s + 1) ^ 2 + 10 * (2 * s + 1) + 9 = 4 * (s ^ 2 + 6 * s + 5) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]

end OMA.R_oeis_a062730_R1
