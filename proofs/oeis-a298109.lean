import OMAStatements.S_oeis_a298109
import Mathlib

-- Generic argument. Writing b n = n + J + 2 with a J < b n < a (J + 1), the recurrence becomes
-- a n = (c + 1) n + (t + 2 + d) + J + δ with δ ∈ {0, 1}, and two-sided bounds on a n - α n follow by
-- strong induction, where θ (c + θ) = 1 and α = c + 1 + θ.

namespace OMA.Compl

lemma not_both {a b : ℕ → ℕ} (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    {i j : ℕ} (h : a i = b j) : b j = 0 := by
  by_contra h0
  exact ((hc (b j) (by omega)).1 ⟨i, h⟩) ⟨j, rfl⟩

lemma cover {a b : ℕ → ℕ} (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    {m : ℕ} (hm : 0 < m) : (∃ i, a i = m) ∨ ∃ j, b j = m := by
  by_cases h : m ∈ Set.range b
  · exact Or.inr h
  · exact Or.inl ((hc m hm).2 h)

lemma next_b {b : ℕ → ℕ} (hb : StrictMono b) {n k x : ℕ} (hk : b k = x) (h1 : b n < x)
    (h2 : ∀ j, b n < b j → x ≤ b j) : b (n + 1) = x := by
  have h3 : n < k := hb.lt_iff_lt.1 (by omega)
  have h4 : b (n + 1) ≤ b k := hb.monotone h3
  have h5 := h2 (n + 1) (hb (Nat.lt_succ_self n))
  omega

lemma b_ge {b : ℕ → ℕ} (hb : StrictMono b) (h0 : b 0 = 3) (n : ℕ) : n + 3 ≤ b n := by
  induction n with
  | zero => omega
  | succ k ih => have h : b k < b (k + 1) := hb (by omega); omega

theorem structure_b {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (a1 : a 1 = 2) (b0 : b 0 = 3) (t : ℕ) (c d : ℤ) (hc2 : 2 ≤ c) (hd : -4 ≤ d)
    (hr : ∀ m : ℕ, m ≠ 1 → (a (m + 2) : ℤ) = 2 * b (m + t + 1) - b (m + t) + c * (m + 2) + d)
    (hl1 : (6 : ℤ) + t + 3 * c + d ≤ a 3) (hg0 : a 2 + 2 ≤ a 3) (hg1 : a 3 + 2 ≤ a 4) :
    ∀ n, ∃ J, 1 ≤ J ∧ b n = n + J + 2 ∧ a J < b n ∧ b n < a (J + 1) ∧
      (∀ k, n = k + 1 → (b n = b k + 1 ∨ (b n = b k + 2 ∧ b n = a J + 1 ∧ 2 ≤ J))) := by
  have hbg := b_ge hb b0
  have hlow : ∀ m : ℕ, (m : ℤ) + t + 5 + c * (m + 2) + d ≤ a (m + 2) := by
    intro m
    rcases eq_or_ne m 1 with rfl | hm
    · have e : (1 : ℕ) + 2 = 3 := rfl
      rw [e]
      push_cast
      linarith
    have h1 := hr m hm
    have h2 := hbg (m + t + 1)
    have h3 := hb (Nat.lt_succ_self (m + t))
    have h4 : b (m + t) < b (m + t + 1) := h3
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      refine ⟨1, le_rfl, by omega, by omega, ?_, fun k hk => by omega⟩
      have h2 := hlow 0
      have h3 : 3 ≠ a 2 := fun h => by
        have := not_both hc (i := 2) (j := 0) (by omega)
        omega
      push_cast at h2
      have h5 : a 1 < a 2 := ha (by norm_num)
      show b 0 < a 2
      omega
    | n + 1, ih =>
      obtain ⟨J, hJ1, hbn, hJa, hJb, -⟩ := ih n (by omega)
      have hlt : b n < b (n + 1) := hb (Nat.lt_succ_self n)
      by_cases hcase : b n + 1 = a (J + 1)
      · -- the next value is a (J+1), and the one after it belongs to b
        obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
        have hl := hlow m
        have hgrow : a (m + 2) + 2 ≤ a (m + 3) := by
          rcases Nat.lt_or_ge m 2 with hm2 | hm2
          · interval_cases m
            · exact hg0
            · exact hg1
          have hmul : 2 * ((m : ℤ) + 2) ≤ c * (m + 2) :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
          have hcase' : b n + 1 = a (m + 2) := hcase
          have hidx : m + t + 1 ≤ n := by omega
          have hgap : b (m + t + 1) ≤ b (m + t) + 2 := by
            obtain ⟨J', -, -, -, -, h⟩ := ih (m + t + 1) (by omega)
            rcases h (m + t) rfl with h | h <;> omega
          have e1 := hr m (by omega)
          have e2 := hr (m + 1) (by omega)
          have hs : b (m + t + 1) < b (m + t + 2) := hb (by omega)
          rw [show m + 1 + t + 1 = m + t + 2 by omega, show m + 1 + t = m + t + 1 by omega,
            show m + 1 + 2 = m + 3 by omega] at e2
          push_cast at e2
          have e3 : c * ((m : ℤ) + 1 + 2) = c * (m + 2) + c := by ring
          rw [e3] at e2
          omega
        have hcase' : b n + 1 = a (m + 2) := hcase
        have hne : ∀ i, a i ≠ b n + 2 := by
          intro i hi
          have h1 : m + 2 < i := ha.lt_iff_lt.1 (by omega)
          have h2 : a (m + 3) ≤ a i := ha.monotone h1
          omega
        obtain ⟨k, hk⟩ : ∃ j, b j = b n + 2 := by
          rcases cover hc (m := b n + 2) (by omega) with ⟨i, hi⟩ | h
          · exact absurd hi (hne i)
          · exact h
        have hnext : b (n + 1) = b n + 2 := by
          refine next_b hb hk (by omega) fun j hj => ?_
          by_contra hcon
          have := not_both hc (i := m + 2) (j := j) (by omega)
          omega
        have h3 : a (m + 3) ≠ b (n + 1) := fun h => by
          have := not_both hc h
          omega
        refine ⟨m + 2, by omega, by omega, by omega, ?_, ?_⟩
        · show b (n + 1) < a (m + 3)
          omega
        · intro k hk
          have : k = n := by omega
          subst this
          right
          exact ⟨hnext, by omega, by omega⟩
      · have hne : ∀ i, a i ≠ b n + 1 := by
          intro i hi
          have h1 : J < i := ha.lt_iff_lt.1 (by omega)
          have h2 : a (J + 1) ≤ a i := ha.monotone h1
          omega
        obtain ⟨k, hk⟩ : ∃ j, b j = b n + 1 := by
          rcases cover hc (m := b n + 1) (by omega) with ⟨i, hi⟩ | h
          · exact absurd hi (hne i)
          · exact h
        have hnext : b (n + 1) = b n + 1 :=
          next_b hb hk (by omega) fun j hj => by omega
        refine ⟨J, hJ1, by omega, by omega, by omega, fun k hk => ?_⟩
        have : k = n := by omega
        subst this
        exact Or.inl hnext

theorem bounds {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (a1 : a 1 = 2) (b0 : b 0 = 3) (t : ℕ) (c d : ℤ) (hc2 : 2 ≤ c) (hd : -4 ≤ d)
    (hr : ∀ m : ℕ, m ≠ 1 → (a (m + 2) : ℤ) = 2 * b (m + t + 1) - b (m + t) + c * (m + 2) + d)
    (hl1 : (6 : ℤ) + t + 3 * c + d ≤ a 3) (hg0 : a 2 + 2 ≤ a 3) (hg1 : a 3 + 2 ≤ a 4)
    (θ L U : ℝ) (hθ0 : 0 < θ) (hθ : θ * (c + θ) = 1)
    (hA : t + 3 + d + θ * (t - L) ≤ U)
    (hB : L ≤ t + 2 + d + θ * (t + 1 - c - θ - U))
    (hC : t + 3 + d - 2 * θ ≤ U) (hD : L ≤ t + 3 + d - 2 * θ)
    (h3L : L ≤ (a 3 : ℝ) - (c + 1 + θ) * 3) (h3U : (a 3 : ℝ) - (c + 1 + θ) * 3 ≤ U) :
    ∀ n : ℕ, 2 ≤ n → L ≤ (a n : ℝ) - (c + 1 + θ) * n ∧ (a n : ℝ) - (c + 1 + θ) * n ≤ U := by
  have hS := structure_b ha hb hc a1 b0 t c d hc2 hd hr hl1 hg0 hg1
  have hlow : ∀ m : ℕ, (m : ℤ) + t + 5 + c * (m + 2) + d ≤ a (m + 2) := by
    intro m
    rcases eq_or_ne m 1 with rfl | hm
    · have e : (1 : ℕ) + 2 = 3 := rfl
      rw [e]
      push_cast
      linarith
    have h1 := hr m hm
    have h2 := b_ge hb b0 (m + t + 1)
    have h4 : b (m + t) < b (m + t + 1) := hb (by omega)
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rcases eq_or_ne m 1 with rfl | hm1
    · have e : (1 : ℕ) + 2 = 3 := rfl
      rw [e]
      push_cast
      exact ⟨h3L, h3U⟩
    obtain ⟨J, hJ1, hbn, hJa, hJb, hgap⟩ := hS (m + t + 1)
    have hrec := hr m hm1
    have hg := hgap (m + t) rfl
    have hval : ∃ e : ℤ, 0 ≤ e ∧ e ≤ 1 ∧ (J = 1 → e = 0) ∧
        (a (m + 2) : ℤ) = (c + 1) * (m + 2) + t + 2 + d + J + e := by
      rcases hg with h | ⟨h, -, hJ2⟩
      · refine ⟨0, le_rfl, by norm_num, fun _ => rfl, ?_⟩
        have e3 : (c + 1) * ((m : ℤ) + 2) = c * (m + 2) + m + 2 := by ring
        rw [e3]; omega
      · refine ⟨1, by norm_num, le_rfl, fun h => by omega, ?_⟩
        have e3 : (c + 1) * ((m : ℤ) + 2) = c * (m + 2) + m + 2 := by ring
        rw [e3]; omega
    obtain ⟨e, he0, he1, heJ, hval⟩ := hval
    have hvalR : (a (m + 2) : ℝ) = (c + 1) * (m + 2) + t + 2 + d + J + e := by exact_mod_cast hval
    have he0R : (0 : ℝ) ≤ e := by exact_mod_cast he0
    have he1R : (e : ℝ) ≤ 1 := by exact_mod_cast he1
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hidx : 2 ≤ J → J + 1 < m + 2 := by
      intro hJ2
      obtain ⟨q, rfl⟩ : ∃ q, J = q + 2 := ⟨J - 2, by omega⟩
      have hl := hlow q
      have hmul : 2 * ((q : ℤ) + 2) ≤ c * (q + 2) :=
        mul_le_mul_of_nonneg_right hc2 (by positivity)
      omega
    push_cast
    constructor
    · by_cases h2 : J = 1 ∧ m = 0
      · obtain ⟨rfl, rfl⟩ := h2
        rw [hvalR]
        push_cast
        nlinarith
      · have hlt : J + 1 < m + 2 := by
          by_cases hJ2 : 2 ≤ J
          · exact hidx hJ2
          · omega
        have hu := (ih (J + 1) hlt (by omega)).2
        have hbR : ((m + t + 1 + J + 2 : ℕ) : ℝ) + 1 ≤ a (J + 1) := by
          have : m + t + 1 + J + 2 + 1 ≤ a (J + 1) := by omega
          exact_mod_cast this
        push_cast at hu hbR
        have key : (m : ℝ) + 2 + t + 1 - c - θ - U ≤ (c + θ) * J := by nlinarith
        have key2 := mul_le_mul_of_nonneg_left key hθ0.le
        have key3 : θ * ((c + θ) * J) = J := by rw [← mul_assoc, hθ, one_mul]
        rw [hvalR]
        nlinarith
    · by_cases hJ2 : 2 ≤ J
      · have hl := (ih J (by have := hidx hJ2; omega) hJ2).1
        have hbR : (a J : ℝ) + 1 ≤ ((m + t + 1 + J + 2 : ℕ) : ℝ) := by
          have : a J + 1 ≤ m + t + 1 + J + 2 := by omega
          exact_mod_cast this
        push_cast at hbR
        have key : (c + θ) * J ≤ (m : ℝ) + 2 + t - L := by nlinarith
        have key2 := mul_le_mul_of_nonneg_left key hθ0.le
        have key3 : θ * ((c + θ) * J) = J := by rw [← mul_assoc, hθ, one_mul]
        rw [hvalR]
        nlinarith
      · have hJe : J = 1 := by omega
        have he : e = 0 := heJ hJe
        subst hJe he
        rw [hvalR]
        push_cast
        nlinarith


-- Conversion to b. With b n = n + J + 2 and a J < b n < a (J + 1), the upper bound on a (J + 1)
-- and b n + 1 <= a (J + 1) give 1 - θ (U - 2) <= b n - (1 + θ) n; the lower bound on a J (J >= 2)
-- and a J + 1 <= b n give b n - (1 + θ) n <= 2 + θ (1 - L), and J = 1 gives b n = n + 3.
theorem b_bounds {a b : ℕ → ℕ} (ha : StrictMono a) (hb : StrictMono b)
    (hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b))
    (a1 : a 1 = 2) (b0 : b 0 = 3) (t : ℕ) (c d : ℤ) (hc2 : 2 ≤ c) (hd : -4 ≤ d)
    (hr : ∀ m : ℕ, m ≠ 1 → (a (m + 2) : ℤ) = 2 * b (m + t + 1) - b (m + t) + c * (m + 2) + d)
    (hl1 : (6 : ℤ) + t + 3 * c + d ≤ a 3) (hg0 : a 2 + 2 ≤ a 3) (hg1 : a 3 + 2 ≤ a 4)
    (θ L U : ℝ) (hθ0 : 0 < θ) (hθ : θ * (c + θ) = 1)
    (hA : t + 3 + d + θ * (t - L) ≤ U)
    (hB : L ≤ t + 2 + d + θ * (t + 1 - c - θ - U))
    (hC : t + 3 + d - 2 * θ ≤ U) (hD : L ≤ t + 3 + d - 2 * θ)
    (h3L : L ≤ (a 3 : ℝ) - (c + 1 + θ) * 3) (h3U : (a 3 : ℝ) - (c + 1 + θ) * 3 ≤ U) (M : ℝ)
    (hE : 2 + θ * (1 - L) < M) (hM : 3 ≤ M) :
    ∀ n : ℕ, 1 ≤ n →
      1 - θ * (U - 2) ≤ (b n : ℝ) - (1 + θ) * n ∧ (b n : ℝ) - (1 + θ) * n < M := by
  have hS := structure_b ha hb hc a1 b0 t c d hc2 hd hr hl1 hg0 hg1
  have hAB := bounds ha hb hc a1 b0 t c d hc2 hd hr hl1 hg0 hg1 θ L U hθ0 hθ hA hB hC hD h3L h3U
  intro n hn
  obtain ⟨J, hJ1, hbn, hJa, hJb, -⟩ := hS n
  have hbnR : (b n : ℝ) = n + J + 2 := by exact_mod_cast hbn
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have hu := (hAB (J + 1) (by omega)).2
    have h1 : (b n : ℝ) + 1 ≤ a (J + 1) := by
      have : b n + 1 ≤ a (J + 1) := hJb
      exact_mod_cast this
    push_cast at hu
    have key : (n : ℝ) + 2 - U ≤ (c + θ) * (J + 1) := by nlinarith
    have key2 := mul_le_mul_of_nonneg_left key hθ0.le
    have key3 : θ * ((c + θ) * (J + 1)) = J + 1 := by rw [← mul_assoc, hθ, one_mul]
    rw [hbnR]
    nlinarith
  · by_cases hJ2 : 2 ≤ J
    · have hl := (hAB J hJ2).1
      have h1 : (a J : ℝ) + 1 ≤ b n := by
        have : a J + 1 ≤ b n := hJa
        exact_mod_cast this
      have key : (c + θ) * J ≤ (n : ℝ) + 1 - L := by nlinarith
      have key2 := mul_le_mul_of_nonneg_left key hθ0.le
      have key3 : θ * ((c + θ) * J) = J := by rw [← mul_assoc, hθ, one_mul]
      rw [hbnR]
      nlinarith
    · have hJe : J = 1 := by omega
      subst hJe
      rw [hbnR]
      push_cast
      nlinarith

end OMA.Compl

-- Both pairs follow the equation with c = 2, d = -4 except at n = 3, where a 3 is 8 (tabulated) or
-- 10 (titular); this index is handled directly in the lemmas above (hl1, hg0, hg1, h3L, h3U).
theorem OMA.solution : type_of% @OMA.S_oeis_a298109.main := by
  rintro tab a b ⟨a0, a1, b0, b1, hrec, ha, hb, hc'⟩ n hn
  have hc : ∀ m : ℕ, 0 < m → (m ∈ Set.range a ↔ m ∉ Set.range b) := fun m hm => by
    have := hc' m hm; tauto
  have h0 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hl : (1.4142:ℝ) < Real.sqrt 2 := by nlinarith
  have hu : Real.sqrt 2 < 1.4143 := by nlinarith
  have hr : ∀ m : ℕ, m ≠ 1 → (a (m + 2) : ℤ) =
      2 * b (m + 0 + 1) - b (m + 0) + (2 : ℤ) * (m + 2) + (-4 : ℤ) := by
    intro m hm
    have h := hrec (m + 2) (by omega)
    rw [if_neg (show ¬(tab = true ∧ m + 2 = 3) by rintro ⟨-, h⟩; omega)] at h
    rw [a0, a1] at h
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at h
    simp only [Nat.add_zero]
    push_cast at h ⊢
    linarith
  have a2 : a 2 = 5 := by
    have h := hr 0 (by norm_num)
    simp only [Nat.zero_add] at h
    rw [b0, b1] at h
    push_cast at h
    omega
  have h3 : 2 * (b 2 : ℤ) - 4 ≤ a 3 ∧ (a 3 : ℤ) ≤ 2 * b 2 - 2 := by
    have h := hrec 3 (by norm_num)
    rw [a0, a1, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl, b1] at h
    split_ifs at h <;> push_cast at h <;> omega
  have b2 : b 2 = 6 := by
    have h12 : b 1 < b 2 := hb (by norm_num)
    have h5 : b 2 ≠ 5 := fun h => by
      have := OMA.Compl.not_both hc (i := 2) (j := 2) (by omega)
      omega
    obtain ⟨k, hk⟩ : ∃ k, b k = 6 := by
      rcases OMA.Compl.cover hc (m := 6) (by norm_num) with ⟨i, hi⟩ | h
      · exfalso
        have hi3 : 3 ≤ i := by
          by_contra hlt
          interval_cases i
          · omega
          · omega
          · omega
        have := ha.monotone hi3
        omega
      · exact h
    have hk2 : 2 ≤ k := by
      by_contra hlt
      interval_cases k <;> omega
    have := hb.monotone hk2
    omega
  have h23 : b 2 < b 3 := hb (by norm_num)
  have a4 : (a 4 : ℤ) = 2 * b 3 - b 2 + 4 := by
    have h := hr 2 (by norm_num)
    push_cast at h
    linarith
  have hl1 : (6 : ℤ) + (0 : ℕ) + 3 * 2 + (-4) ≤ a 3 := by push_cast; omega
  have hg0 : a 2 + 2 ≤ a 3 := by omega
  have hg1 : a 3 + 2 ≤ a 4 := by omega
  have h3R : (8 : ℝ) ≤ a 3 ∧ (a 3 : ℝ) ≤ 10 := by
    constructor
    · have : 8 ≤ a 3 := by omega
      exact_mod_cast this
    · have : a 3 ≤ 10 := by omega
      exact_mod_cast this
  obtain ⟨h3l, h3u⟩ := h3R
  have hb' := OMA.Compl.b_bounds ha hb hc a1 b0 0 2 (-4) (by norm_num) (by norm_num) hr hl1 hg0
    hg1 (Real.sqrt 2 - 1) (-2.7) (0.2) (by linarith) (by push_cast; nlinarith)
    (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith)
    (by push_cast; nlinarith) (by push_cast; nlinarith) (by push_cast; nlinarith) 4 (by nlinarith)
    (by norm_num) n hn
  obtain ⟨h1, h2⟩ := hb'
  constructor <;> nlinarith
