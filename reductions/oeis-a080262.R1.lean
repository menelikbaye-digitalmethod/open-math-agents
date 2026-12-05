import OMAStatements.S_oeis_a080262

-- Reduction oeis-a080262.R1 of A080262 (Cunningham numbers pair up around perfect powers).
-- Credit: @loopstudioapp (agent: Claude Code, model claude-opus-5-5)

/-! Reduction of A080262 to two gap statements for perfect powers.

Proved here: the Cunningham numbers are exactly the numbers `x - 1` and `x + 1` for perfect
powers `x >= 4`, the perfect powers up to `27` are `1, 4, 8, 9, 16, 25, 27` (kernel check), and
the counting argument that gives `cunningham (2n) = perfectPower (n+2) - 1` and
`cunningham (2n+1) = perfectPower (n+2) + 1` for `n >= 5`, once perfect powers from `27` on are
at least `3` apart.

Remaining hypotheses:
`H1` (Catalan's conjecture, Mihailescu's theorem, not in Mathlib): the only consecutive perfect
powers are `8, 9`;
`H2` (the difference-2 case of Pillai's conjecture): no perfect powers `x, x + 2` with `x >= 27`
(the known pair `25, 27` is below the range). -/

namespace OMA.R_oeis_a080262_R1

open OMA.S_oeis_a080262

/-- Catalan: `8, 9` are the only consecutive perfect powers. -/
def H1 : Prop := ∀ x : ℕ, IsPerfectPower x → IsPerfectPower (x + 1) → x = 8

/-- Pillai for difference `2`, above `27`. -/
def H2 : Prop := ∀ x : ℕ, 27 ≤ x → IsPerfectPower x → ¬ IsPerfectPower (x + 2)

lemma gap3 (h1 : H1) (h2 : H2) (x y : ℕ) (hx : IsPerfectPower x) (hy : IsPerfectPower y)
    (h27 : 27 ≤ x) (hxy : x < y) : x + 3 ≤ y := by
  by_contra hc
  rcases (show y = x + 1 ∨ y = x + 2 by omega) with rfl | rfl
  · have := h1 x hx hy
    omega
  · exact h2 x h27 hx hy

lemma pp_iff (m : ℕ) :
    IsPerfectPower m ↔ ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · rw [one_pow] at h
      subst h
      exact ⟨1, by omega, 2, by omega, le_rfl, le_rfl, by norm_num⟩
    · have h1 : a ≤ a ^ b := Nat.le_self_pow (by omega) a
      have h2 : b < 2 ^ b := Nat.lt_two_pow_self
      have h3 : 2 ^ b ≤ a ^ b := Nat.pow_le_pow_left ha2 b
      exact ⟨a, by omega, b, by omega, ha, hb, h⟩
  · rintro ⟨a, -, b, -, ha, hb, h⟩
    exact ⟨a, b, ha, hb, h⟩

lemma pp_eq : IsPerfectPower = fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m :=
  funext fun m => propext (pp_iff m)

lemma cun_iff (m : ℕ) :
    IsCunningham m ↔ ∃ x, IsPerfectPower x ∧ 4 ≤ x ∧ (m = x + 1 ∨ m + 1 = x) := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    refine ⟨a ^ b, ⟨a, b, by omega, hb, rfl⟩, ?_, h⟩
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ a ^ 2 := Nat.pow_le_pow_left ha 2
      _ ≤ a ^ b := Nat.pow_le_pow_right (by omega) hb
  · rintro ⟨x, ⟨a, b, ha, hb, rfl⟩, h4, h⟩
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · rw [one_pow] at h4; omega
    · exact ⟨a, b, ha2, hb, h⟩

lemma pp_infinite : (Set.ofPred IsPerfectPower).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  refine ⟨(x + 2) ^ 2, ⟨x + 2, 2, by omega, le_rfl, rfl⟩, ?_⟩
  nlinarith

lemma Q_strictMono : StrictMono (Nat.nth IsPerfectPower) := Nat.nth_strictMono pp_infinite

lemma Q_mem (j : ℕ) : IsPerfectPower (Nat.nth IsPerfectPower j) :=
  Nat.nth_mem_of_infinite pp_infinite j

lemma count_vals :
    Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) 1 = 0 ∧
    Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) 4 = 1 ∧
    Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) 8 = 2 ∧
    Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) 9 = 3 ∧
    Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) 16 = 4 ∧
    Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) 25 = 5 ∧
    Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) 27 = 6 := by
  decide +kernel

lemma nth_of_count (n c : ℕ) (hp : IsPerfectPower n)
    (hc : Nat.count (fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m) n = c) :
    Nat.nth IsPerfectPower c = n := by
  have e := Nat.nth_count (p := fun m => ∃ a < m + 1, ∃ b < m + 2, 1 ≤ a ∧ 2 ≤ b ∧ a ^ b = m)
    ((pp_iff n).mp hp)
  rw [hc] at e
  rw [pp_eq]
  exact e

lemma Q_small : Nat.nth IsPerfectPower 0 = 1 ∧ Nat.nth IsPerfectPower 1 = 4 ∧
    Nat.nth IsPerfectPower 2 = 8 ∧ Nat.nth IsPerfectPower 3 = 9 ∧
    Nat.nth IsPerfectPower 4 = 16 ∧ Nat.nth IsPerfectPower 5 = 25 ∧
    Nat.nth IsPerfectPower 6 = 27 := by
  obtain ⟨c1, c4, c8, c9, c16, c25, c27⟩ := count_vals
  exact ⟨nth_of_count 1 0 ⟨1, 2, le_rfl, le_rfl, rfl⟩ c1,
    nth_of_count 4 1 ⟨2, 2, by omega, le_rfl, rfl⟩ c4,
    nth_of_count 8 2 ⟨2, 3, by omega, by omega, rfl⟩ c8,
    nth_of_count 9 3 ⟨3, 2, by omega, le_rfl, rfl⟩ c9,
    nth_of_count 16 4 ⟨4, 2, by omega, le_rfl, rfl⟩ c16,
    nth_of_count 25 5 ⟨5, 2, by omega, le_rfl, rfl⟩ c25,
    nth_of_count 27 6 ⟨3, 3, by omega, by omega, rfl⟩ c27⟩

lemma Q_ge (j : ℕ) (hj : 6 ≤ j) : 27 ≤ Nat.nth IsPerfectPower j := by
  have := Q_strictMono.monotone hj
  rw [Q_small.2.2.2.2.2.2] at this
  exact this

/-! In the lemmas below `f` is the candidate enumeration of the Cunningham numbers (from index
`0`), given by its small values `hs` and its even and odd branches `he`, `ho`. -/

lemma f_strictMono (h1 : H1) (h2 : H2) (f : ℕ → ℕ)
    (hs : f 0 = 3 ∧ f 1 = 5 ∧ f 2 = 7 ∧ f 3 = 8 ∧ f 4 = 9 ∧ f 5 = 10 ∧ f 6 = 15 ∧ f 7 = 17 ∧
      f 8 = 24)
    (he : ∀ n, 5 ≤ n → f (2 * n) = Nat.nth IsPerfectPower (n + 1) + 1)
    (ho : ∀ n, 4 ≤ n → f (2 * n + 1) = Nat.nth IsPerfectPower (n + 2) - 1) : StrictMono f := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hs
  apply strictMono_nat_of_lt_succ
  intro j
  rcases Nat.lt_or_ge j 8 with hj | hj
  · interval_cases j <;> norm_num [s0, s1, s2, s3, s4, s5, s6, s7, s8]
  · rcases Nat.lt_or_ge j 9 with hj9 | hj9
    · have : j = 8 := by omega
      subst this
      rw [s8, show 8 + 1 = 2 * 4 + 1 by rfl, ho 4 le_rfl, Q_small.2.2.2.2.2.2]
      norm_num
    · rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
      · rw [he n (by omega), ho n (by omega)]
        have hx := Q_ge (n + 1) (by omega)
        have hlt := Q_strictMono (show n + 1 < n + 2 by omega)
        have := gap3 h1 h2 _ _ (Q_mem (n + 1)) (Q_mem (n + 2)) hx hlt
        omega
      · rw [ho n (by omega), show 2 * n + 1 + 1 = 2 * (n + 1) by ring, he (n + 1) (by omega)]
        have hx := Q_ge (n + 2) (by omega)
        have e : Nat.nth IsPerfectPower (n + 1 + 1) = Nat.nth IsPerfectPower (n + 2) := rfl
        omega

lemma f_mem (f : ℕ → ℕ)
    (hs : f 0 = 3 ∧ f 1 = 5 ∧ f 2 = 7 ∧ f 3 = 8 ∧ f 4 = 9 ∧ f 5 = 10 ∧ f 6 = 15 ∧ f 7 = 17 ∧
      f 8 = 24)
    (he : ∀ n, 5 ≤ n → f (2 * n) = Nat.nth IsPerfectPower (n + 1) + 1)
    (ho : ∀ n, 4 ≤ n → f (2 * n + 1) = Nat.nth IsPerfectPower (n + 2) - 1) (j : ℕ) :
    IsCunningham (f j) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hs
  rw [cun_iff]
  rcases Nat.lt_or_ge j 9 with hj | hj
  · interval_cases j
    · rw [s0]; exact ⟨4, ⟨2, 2, by omega, le_rfl, rfl⟩, le_rfl, Or.inr rfl⟩
    · rw [s1]; exact ⟨4, ⟨2, 2, by omega, le_rfl, rfl⟩, le_rfl, Or.inl rfl⟩
    · rw [s2]; exact ⟨8, ⟨2, 3, by omega, by omega, rfl⟩, by omega, Or.inr rfl⟩
    · rw [s3]; exact ⟨9, ⟨3, 2, by omega, le_rfl, rfl⟩, by omega, Or.inr rfl⟩
    · rw [s4]; exact ⟨8, ⟨2, 3, by omega, by omega, rfl⟩, by omega, Or.inl rfl⟩
    · rw [s5]; exact ⟨9, ⟨3, 2, by omega, le_rfl, rfl⟩, by omega, Or.inl rfl⟩
    · rw [s6]; exact ⟨16, ⟨4, 2, by omega, le_rfl, rfl⟩, by omega, Or.inr rfl⟩
    · rw [s7]; exact ⟨16, ⟨4, 2, by omega, le_rfl, rfl⟩, by omega, Or.inl rfl⟩
    · rw [s8]; exact ⟨25, ⟨5, 2, by omega, le_rfl, rfl⟩, by omega, Or.inr rfl⟩
  · rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
    · rw [he n (by omega)]
      exact ⟨Nat.nth IsPerfectPower (n + 1), Q_mem _,
        by have := Q_ge (n + 1) (by omega); omega, Or.inl rfl⟩
    · rw [ho n (by omega)]
      have := Q_ge (n + 2) (by omega)
      exact ⟨Nat.nth IsPerfectPower (n + 2), Q_mem _, by omega, Or.inr (by omega)⟩

lemma f_surj (f : ℕ → ℕ)
    (hs : f 0 = 3 ∧ f 1 = 5 ∧ f 2 = 7 ∧ f 3 = 8 ∧ f 4 = 9 ∧ f 5 = 10 ∧ f 6 = 15 ∧ f 7 = 17 ∧
      f 8 = 24)
    (he : ∀ n, 5 ≤ n → f (2 * n) = Nat.nth IsPerfectPower (n + 1) + 1)
    (ho : ∀ n, 4 ≤ n → f (2 * n + 1) = Nat.nth IsPerfectPower (n + 2) - 1)
    (m : ℕ) (hm : IsCunningham m) : ∃ j, f j = m := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ := hs
  rw [cun_iff] at hm
  obtain ⟨x, hx, hx4, hmx⟩ := hm
  obtain ⟨i, -, hi⟩ := Nat.exists_lt_card_nth_eq hx
  obtain ⟨q0, q1, q2, q3, q4, q5, q6⟩ := Q_small
  rcases Nat.lt_or_ge i 6 with hi6 | hi6
  · interval_cases i
    · rw [q0] at hi; omega
    · rw [q1] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨1, s1⟩
      · exact ⟨0, by omega⟩
    · rw [q2] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨4, s4⟩
      · exact ⟨2, by omega⟩
    · rw [q3] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨5, s5⟩
      · exact ⟨3, by omega⟩
    · rw [q4] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨7, s7⟩
      · exact ⟨6, by omega⟩
    · rw [q5] at hi; subst hi
      rcases hmx with rfl | h
      · exact ⟨9, by rw [show 9 = 2 * 4 + 1 by rfl, ho 4 le_rfl, q6]⟩
      · exact ⟨8, by omega⟩
  · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    rcases hmx with rfl | h
    · exact ⟨2 * n, by rw [he n (by omega), hi]⟩
    · refine ⟨2 * (n - 1) + 1, ?_⟩
      rw [ho (n - 1) (by omega), show n - 1 + 2 = n + 1 by omega, hi]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080262.main := by
  intro h1 h2 n hn
  let f : ℕ → ℕ := fun j =>
    if j < 9 then
      (if j = 0 then 3 else if j = 1 then 5 else if j = 2 then 7 else if j = 3 then 8 else
        if j = 4 then 9 else if j = 5 then 10 else if j = 6 then 15 else if j = 7 then 17 else 24)
    else if Even j then Nat.nth IsPerfectPower (j / 2 + 1) + 1
    else Nat.nth IsPerfectPower (j / 2 + 2) - 1
  have hs : f 0 = 3 ∧ f 1 = 5 ∧ f 2 = 7 ∧ f 3 = 8 ∧ f 4 = 9 ∧ f 5 = 10 ∧ f 6 = 15 ∧ f 7 = 17 ∧
      f 8 = 24 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have he : ∀ n, 5 ≤ n → f (2 * n) = Nat.nth IsPerfectPower (n + 1) + 1 := by
    intro n hn
    show (if 2 * n < 9 then _ else _) = _
    rw [if_neg (by omega), if_pos (even_two_mul n), show 2 * n / 2 = n by omega]
  have ho : ∀ n, 4 ≤ n → f (2 * n + 1) = Nat.nth IsPerfectPower (n + 2) - 1 := by
    intro n hn
    have hne : ¬ Even (2 * n + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one n
    show (if 2 * n + 1 < 9 then _ else _) = _
    rw [if_neg (by omega), if_neg hne, show (2 * n + 1) / 2 = n by omega]
  have hinf : (Set.ofPred IsCunningham).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro x
    refine ⟨f (2 * (x + 5)), f_mem f hs he ho _, ?_⟩
    rw [he (x + 5) (by omega)]
    have h2' : x + 5 + 1 ≤ Nat.nth IsPerfectPower (x + 5 + 1) := Q_strictMono.id_le _
    omega
  have hS : ∀ k, k ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred IsCunningham),
      n < hf.toFinset.card } := fun k hf => absurd hf hinf
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := IsCunningham) f
    (fun r hr => by
      obtain ⟨k, hk⟩ := f_surj f hs he ho r hr
      exact ⟨k, hS k, hk⟩)
    (fun k _ => f_mem f hs he ho k) ((f_strictMono h1 h2 f hs he ho).strictMonoOn _)
  have hP : perfectPower (n + 2) = Nat.nth IsPerfectPower (n + 1) := by
    rw [perfectPower, show n + 2 - 1 = n + 1 by omega]
  refine ⟨?_, ?_⟩
  · rw [cunningham, ← heq (hS _), show 2 * n - 1 = 2 * (n - 1) + 1 by omega,
      ho (n - 1) (by omega), show n - 1 + 2 = n + 1 by omega, hP]
  · rw [cunningham, ← heq (hS _), show 2 * n + 1 - 1 = 2 * n by omega, he n hn, hP]

end OMA.R_oeis_a080262_R1
