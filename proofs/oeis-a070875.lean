import OMAStatements.S_oeis_a070875

-- Problem: A070875: binary expansion is 1x100...0 where x = 0 or 1.
-- Upstream: formal-conjectures statements/oeis-a070875.lean:0 (declaration OMA.S_oeis_a070875.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write e(m) = A(m) - s(m). The recurrences give e(2n) = e(n) and
e(2n+1) = e(n) + e(n+1) + A(n-1) for n >= 1, and A(m) >= 1 for m >= 1. By strong induction,
e(m) >= 0, and e(m) = 0 exactly for m = 0, 2^j, 3*2^j. For odd m = 2n+1 with n >= 2,
e(m) = 1 forces e(n) = e(n+1) = 0, i.e. n and n+1 are both of that form, so n = 2 or 3 and
m = 5 or 7; doubling (e(2n) = e(n)) then gives exactly the numbers 5*2^k and 7*2^k. -/

namespace A070875Aux

/-- The numbers 0, 2^j and 3*2^j. -/
def Z (m : ℕ) : Prop := m = 0 ∨ ∃ j : ℕ, m = 2 ^ j ∨ m = 3 * 2 ^ j

/-- The terms of A070875. -/
def W (m : ℕ) : Prop := ∃ x k : ℕ, x ≤ 1 ∧ m = (5 + 2 * x) * 2 ^ k

theorem Zdouble (n : ℕ) (hn : 1 ≤ n) : Z (2 * n) ↔ Z n := by
  unfold Z
  constructor
  · rintro (h | ⟨j, h | h⟩)
    · omega
    · right
      cases j with
      | zero =>
        simp only [pow_zero] at h
        omega
      | succ j =>
        refine ⟨j, Or.inl ?_⟩
        rw [pow_succ] at h
        omega
    · right
      cases j with
      | zero =>
        simp only [pow_zero, mul_one] at h
        omega
      | succ j =>
        refine ⟨j, Or.inr ?_⟩
        rw [pow_succ] at h
        omega
  · rintro (h | ⟨j, h | h⟩)
    · omega
    · right
      refine ⟨j + 1, Or.inl ?_⟩
      rw [pow_succ]
      omega
    · right
      refine ⟨j + 1, Or.inr ?_⟩
      rw [pow_succ]
      omega

theorem Zodd (n : ℕ) (h : Z (2 * n + 1)) : n ≤ 1 := by
  unfold Z at h
  rcases h with h | ⟨j, h | h⟩
  · omega
  · cases j with
    | zero =>
      simp only [pow_zero] at h
      omega
    | succ j =>
      rw [pow_succ] at h
      omega
  · cases j with
    | zero =>
      simp only [pow_zero, mul_one] at h
      omega
    | succ j =>
      rw [pow_succ] at h
      omega

theorem Zconsec (n : ℕ) (hz : Z n) (hz' : Z (n + 1)) (hn : 2 ≤ n) : n = 2 ∨ n = 3 := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have := Zodd t hz'
    omega
  · have := Zodd t hz
    omega

theorem Wdouble (n : ℕ) : W (2 * n) ↔ W n := by
  unfold W
  constructor
  · rintro ⟨x, k, hx, h⟩
    cases k with
    | zero =>
      rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp only [pow_zero] at h <;> omega
    | succ k =>
      refine ⟨x, k, hx, ?_⟩
      have h2 : 2 * n = 2 * ((5 + 2 * x) * 2 ^ k) := by
        rw [h, pow_succ]
        ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2
  · rintro ⟨x, k, hx, h⟩
    refine ⟨x, k + 1, hx, ?_⟩
    rw [h, pow_succ]
    ring

theorem Wodd (n : ℕ) (h : W (2 * n + 1)) : n = 2 ∨ n = 3 := by
  obtain ⟨x, k, hx, h⟩ := h
  cases k with
  | zero =>
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> simp only [pow_zero] at h <;> omega
  | succ k =>
    rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rw [pow_succ] at h <;> omega

theorem W0 : ¬ W 0 := by
  rintro ⟨x, k, hx, h⟩
  have : 0 < (5 + 2 * x) * 2 ^ k := by positivity
  omega

/-- The difference A(m) - s(m). -/
def E (A s : ℕ → ℕ) (m : ℕ) : ℤ := (A m : ℤ) - (s m : ℤ)

section

variable (A s : ℕ → ℕ)
    (hA0 : A 0 = 0) (hA1 : A 1 = 1)
    (hAe : ∀ n : ℕ, A (2 * n) = A n)
    (hAo : ∀ n : ℕ, 1 ≤ n → A (2 * n + 1) = A (n - 1) + A n + A (n + 1))
    (hs0 : s 0 = 0) (hs1 : s 1 = 1)
    (hse : ∀ n : ℕ, s (2 * n) = s n)
    (hso : ∀ n : ℕ, s (2 * n + 1) = s n + s (n + 1))

include hA1 hAe hAo in
theorem Apos (m : ℕ) : 1 ≤ m → 1 ≤ A m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rw [hAe]
      exact ih n (by omega) (by omega)
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp [hA1]
      · rw [hAo n hpos]
        have := ih n (by omega) hpos
        omega

include hAe hse in
theorem Ee (n : ℕ) : E A s (2 * n) = E A s n := by
  unfold E
  rw [hAe, hse]

include hAo hso in
theorem Eo (n : ℕ) (hn : 1 ≤ n) :
    E A s (2 * n + 1) = E A s n + E A s (n + 1) + (A (n - 1) : ℤ) := by
  unfold E
  rw [hAo n hn, hso]
  push_cast
  ring

include hA0 hA1 hAe hAo hs0 hs1 hse hso in
theorem Enonneg (m : ℕ) : 0 ≤ E A s m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp [E, hA0, hs0]
      · rw [Ee A s hAe hse]
        exact ih n (by omega)
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp [E, hA1, hs1]
      · rw [Eo A s hAo hso n hpos]
        have h1 := ih n (by omega)
        have h2 := ih (n + 1) (by omega)
        have h3 : (0 : ℤ) ≤ (A (n - 1) : ℤ) := by positivity
        linarith

include hA0 hA1 hAe hAo hs0 hs1 hse hso in
theorem Ezero (m : ℕ) : E A s m = 0 ↔ Z m := by
  have a2 : A 2 = 1 := by
    have h := hAe 1
    norm_num at h
    rw [h, hA1]
  have s2 : s 2 = 1 := by
    have h := hse 1
    norm_num at h
    rw [h, hs1]
  have a3 : A 3 = 2 := by
    have h := hAo 1 le_rfl
    norm_num at h
    rw [h, hA0, hA1, a2]
  have s3 : s 3 = 2 := by
    have h := hso 1
    norm_num at h
    rw [h, hs1, s2]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        constructor
        · intro _
          exact Or.inl rfl
        · intro _
          simp [E, hA0, hs0]
      · rw [Ee A s hAe hse, Zdouble n hpos]
        exact ih n (by omega)
    · rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · constructor
          · intro _
            exact Or.inr ⟨0, Or.inl rfl⟩
          · intro _
            simp [E, hA1, hs1]
        · constructor
          · intro _
            exact Or.inr ⟨0, Or.inr rfl⟩
          · intro _
            simp [E, a3, s3]
      · have hpos : 1 ≤ n := by omega
        rw [Eo A s hAo hso n hpos]
        have h1 := Enonneg A s hA0 hA1 hAe hAo hs0 hs1 hse hso n
        have h2 := Enonneg A s hA0 hA1 hAe hAo hs0 hs1 hse hso (n + 1)
        have h3 := Apos A hA1 hAe hAo (n - 1) (by omega)
        have h3' : (1 : ℤ) ≤ (A (n - 1) : ℤ) := by exact_mod_cast h3
        constructor
        · intro h
          linarith
        · intro h
          have := Zodd n h
          omega

include hA0 hA1 hAe hAo hs0 hs1 hse hso in
theorem Eone (m : ℕ) : E A s m = 1 ↔ W m := by
  have a2 : A 2 = 1 := by
    have h := hAe 1
    norm_num at h
    rw [h, hA1]
  have s2 : s 2 = 1 := by
    have h := hse 1
    norm_num at h
    rw [h, hs1]
  have a3 : A 3 = 2 := by
    have h := hAo 1 le_rfl
    norm_num at h
    rw [h, hA0, hA1, a2]
  have s3 : s 3 = 2 := by
    have h := hso 1
    norm_num at h
    rw [h, hs1, s2]
  have a4 : A 4 = 1 := by
    have h := hAe 2
    norm_num at h
    rw [h, a2]
  have s4 : s 4 = 1 := by
    have h := hse 2
    norm_num at h
    rw [h, s2]
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        constructor
        · intro h
          simp [E, hA0, hs0] at h
        · intro h
          exact absurd (by simpa using h) W0
      · rw [Ee A s hAe hse, Wdouble n]
        exact ih n (by omega)
    · rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n
        · constructor
          · intro h
            simp [E, hA1, hs1] at h
          · intro h
            have := Wodd 0 h
            omega
        · constructor
          · intro h
            simp [E, a3, s3] at h
          · intro h
            have := Wodd 1 h
            omega
      · have hpos : 1 ≤ n := by omega
        rw [Eo A s hAo hso n hpos]
        have h1 := Enonneg A s hA0 hA1 hAe hAo hs0 hs1 hse hso n
        have h2 := Enonneg A s hA0 hA1 hAe hAo hs0 hs1 hse hso (n + 1)
        have h3 := Apos A hA1 hAe hAo (n - 1) (by omega)
        have h3' : (1 : ℤ) ≤ (A (n - 1) : ℤ) := by exact_mod_cast h3
        constructor
        · intro h
          have e1 : E A s n = 0 := by linarith
          have e2 : E A s (n + 1) = 0 := by linarith
          have z1 := (Ezero A s hA0 hA1 hAe hAo hs0 hs1 hse hso n).mp e1
          have z2 := (Ezero A s hA0 hA1 hAe hAo hs0 hs1 hse hso (n + 1)).mp e2
          rcases Zconsec n z1 z2 hn with rfl | rfl
          · exact ⟨0, 0, by norm_num, by norm_num⟩
          · exact ⟨1, 0, by norm_num, by norm_num⟩
        · intro h
          rcases Wodd n h with rfl | rfl
          · simp [E, hA1, a2, a3, s2, s3]
          · simp [E, a2, a3, a4, s3, s4]

end

end A070875Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a070875.main := by
  intro A s hA0 hA1 hAe hAo hs0 hs1 hse hso m
  exact A070875Aux.Eone A s hA0 hA1 hAe hAo hs0 hs1 hse hso m
