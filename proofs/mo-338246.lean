import OMAStatements.S_mo_338246
import Mathlib

open OMA.S_mo_338246

theorem OMA.mo338246_sq_le : ∀ n, 4 ≤ n → n * n ≤ 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 4 with h | h
    · interval_cases k <;> first | omega | norm_num
    · have := ih h
      rw [pow_succ]
      nlinarith

theorem OMA.mo338246_eight : ∀ k, 6 ≤ k → 8 * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_ge j 6 with h | h
    · interval_cases j <;> first | omega | norm_num
    · have := ih h
      rw [pow_succ]
      omega

theorem OMA.mo338246_add (f g : ℕ → ℕ)
    (hf : (∃ c N, ∀ n, N ≤ n → f n = c) ∨ (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → f n = a * n + b) ∨
      (∃ N, ∀ n, N ≤ n → n * n ≤ f n))
    (hg : (∃ c N, ∀ n, N ≤ n → g n = c) ∨ (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → g n = a * n + b) ∨
      (∃ N, ∀ n, N ≤ n → n * n ≤ g n)) :
    (∃ c N, ∀ n, N ≤ n → f n + g n = c) ∨
    (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → f n + g n = a * n + b) ∨
    (∃ N, ∀ n, N ≤ n → n * n ≤ f n + g n) := by
  rcases hf with ⟨c1, N1, h1⟩ | ⟨a1, b1, N1, ha1, h1⟩ | ⟨N1, h1⟩
  · rcases hg with ⟨c2, N2, h2⟩ | ⟨a2, b2, N2, ha2, h2⟩ | ⟨N2, h2⟩
    · exact Or.inl ⟨c1 + c2, max N1 N2, fun n hn => by
        rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]⟩
    · exact Or.inr (Or.inl ⟨a2, b2 + c1, max N1 N2, ha2, fun n hn => by
        rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]; ring⟩)
    · exact Or.inr (Or.inr ⟨N2, fun n hn => le_trans (h2 n hn) (Nat.le_add_left _ _)⟩)
  · rcases hg with ⟨c2, N2, h2⟩ | ⟨a2, b2, N2, ha2, h2⟩ | ⟨N2, h2⟩
    · exact Or.inr (Or.inl ⟨a1, b1 + c2, max N1 N2, ha1, fun n hn => by
        rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]; ring⟩)
    · exact Or.inr (Or.inl ⟨a1 + a2, b1 + b2, max N1 N2, by omega, fun n hn => by
        rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]; ring⟩)
    · exact Or.inr (Or.inr ⟨N2, fun n hn => le_trans (h2 n hn) (Nat.le_add_left _ _)⟩)
  · exact Or.inr (Or.inr ⟨N1, fun n hn => le_trans (h1 n hn) (Nat.le_add_right _ _)⟩)

theorem OMA.mo338246_mul (f g : ℕ → ℕ)
    (hf : (∃ c N, ∀ n, N ≤ n → f n = c) ∨ (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → f n = a * n + b) ∨
      (∃ N, ∀ n, N ≤ n → n * n ≤ f n))
    (hg : (∃ c N, ∀ n, N ≤ n → g n = c) ∨ (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → g n = a * n + b) ∨
      (∃ N, ∀ n, N ≤ n → n * n ≤ g n)) :
    (∃ c N, ∀ n, N ≤ n → f n * g n = c) ∨
    (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → f n * g n = a * n + b) ∨
    (∃ N, ∀ n, N ≤ n → n * n ≤ f n * g n) := by
  have bigf : ∀ N1, (∀ n, N1 ≤ n → n * n ≤ f n) → ∀ n, N1 ≤ n → 1 ≤ n → 1 ≤ f n :=
    fun N1 h1 n hn hn1 => le_trans (Nat.mul_le_mul hn1 hn1) (h1 n hn)
  have bigg : ∀ N2, (∀ n, N2 ≤ n → n * n ≤ g n) → ∀ n, N2 ≤ n → 1 ≤ n → 1 ≤ g n :=
    fun N2 h2 n hn hn1 => le_trans (Nat.mul_le_mul hn1 hn1) (h2 n hn)
  rcases hf with ⟨c1, N1, h1⟩ | ⟨a1, b1, N1, ha1, h1⟩ | ⟨N1, h1⟩ <;>
  rcases hg with ⟨c2, N2, h2⟩ | ⟨a2, b2, N2, ha2, h2⟩ | ⟨N2, h2⟩
  · exact Or.inl ⟨c1 * c2, max N1 N2, fun n hn => by
      rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]⟩
  · rcases Nat.eq_zero_or_pos c1 with hc | hc
    · exact Or.inl ⟨0, max N1 N2, fun n hn => by rw [h1 n (le_of_max_le_left hn), hc, zero_mul]⟩
    · exact Or.inr (Or.inl ⟨c1 * a2, c1 * b2, max N1 N2, Nat.mul_le_mul hc ha2, fun n hn => by
        rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]; ring⟩)
  · rcases Nat.eq_zero_or_pos c1 with hc | hc
    · exact Or.inl ⟨0, max N1 N2, fun n hn => by rw [h1 n (le_of_max_le_left hn), hc, zero_mul]⟩
    · exact Or.inr (Or.inr ⟨max N1 N2, fun n hn => by
        rw [h1 n (le_of_max_le_left hn)]
        calc n * n ≤ g n := h2 n (le_of_max_le_right hn)
          _ = 1 * g n := (one_mul _).symm
          _ ≤ c1 * g n := Nat.mul_le_mul_right _ hc⟩)
  · rcases Nat.eq_zero_or_pos c2 with hc | hc
    · exact Or.inl ⟨0, max N1 N2, fun n hn => by rw [h2 n (le_of_max_le_right hn), hc, mul_zero]⟩
    · exact Or.inr (Or.inl ⟨a1 * c2, b1 * c2, max N1 N2, Nat.mul_le_mul ha1 hc, fun n hn => by
        rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]; ring⟩)
  · exact Or.inr (Or.inr ⟨max N1 N2, fun n hn => by
      rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]
      have e1 : n ≤ a1 * n + b1 := by nlinarith
      have e2 : n ≤ a2 * n + b2 := by nlinarith
      exact Nat.mul_le_mul e1 e2⟩)
  · exact Or.inr (Or.inr ⟨max (max N1 N2) 1, fun n hn => by
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
      have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
      have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
      rw [h1 n hn1]
      have e1 : 1 ≤ a1 * n + b1 := by nlinarith
      calc n * n ≤ g n := h2 n hn2
        _ = 1 * g n := (one_mul _).symm
        _ ≤ (a1 * n + b1) * g n := Nat.mul_le_mul_right _ e1⟩)
  · rcases Nat.eq_zero_or_pos c2 with hc | hc
    · exact Or.inl ⟨0, max N1 N2, fun n hn => by rw [h2 n (le_of_max_le_right hn), hc, mul_zero]⟩
    · exact Or.inr (Or.inr ⟨max N1 N2, fun n hn => by
        rw [h2 n (le_of_max_le_right hn)]
        calc n * n ≤ f n := h1 n (le_of_max_le_left hn)
          _ = f n * 1 := (mul_one _).symm
          _ ≤ f n * c2 := Nat.mul_le_mul_left _ hc⟩)
  · exact Or.inr (Or.inr ⟨max (max N1 N2) 1, fun n hn => by
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
      have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
      have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
      rw [h2 n hn2]
      have e1 : 1 ≤ a2 * n + b2 := by nlinarith
      calc n * n ≤ f n := h1 n hn1
        _ = f n * 1 := (mul_one _).symm
        _ ≤ f n * (a2 * n + b2) := Nat.mul_le_mul_left _ e1⟩)
  · exact Or.inr (Or.inr ⟨max (max N1 N2) 1, fun n hn => by
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
      have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
      have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
      calc n * n ≤ f n := h1 n hn1
        _ = f n * 1 := (mul_one _).symm
        _ ≤ f n * g n := Nat.mul_le_mul_left _ (bigg N2 h2 n hn2 hn3)⟩)

theorem OMA.mo338246_pow (f g : ℕ → ℕ)
    (hf : (∃ c N, ∀ n, N ≤ n → f n = c) ∨ (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → f n = a * n + b) ∨
      (∃ N, ∀ n, N ≤ n → n * n ≤ f n))
    (hg : (∃ c N, ∀ n, N ≤ n → g n = c) ∨ (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → g n = a * n + b) ∨
      (∃ N, ∀ n, N ≤ n → n * n ≤ g n)) :
    (∃ c N, ∀ n, N ≤ n → f n ^ g n = c) ∨
    (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → f n ^ g n = a * n + b) ∨
    (∃ N, ∀ n, N ≤ n → n * n ≤ f n ^ g n) := by
  rcases hg with ⟨c2, N2, h2⟩ | hgbig
  · rcases Nat.eq_zero_or_pos c2 with hc | hc
    · exact Or.inl ⟨1, N2, fun n hn => by rw [h2 n hn, hc, pow_zero]⟩
    · rcases hf with ⟨c1, N1, h1⟩ | ⟨a1, b1, N1, ha1, h1⟩ | ⟨N1, h1⟩
      · exact Or.inl ⟨c1 ^ c2, max N1 N2, fun n hn => by
          rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)]⟩
      · rcases Nat.lt_or_ge c2 2 with hc2 | hc2
        · have hc1 : c2 = 1 := by omega
          exact Or.inr (Or.inl ⟨a1, b1, max N1 N2, ha1, fun n hn => by
            rw [h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn), hc1, pow_one]⟩)
        · exact Or.inr (Or.inr ⟨max (max N1 N2) 1, fun n hn => by
            have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
            have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
            have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
            rw [h1 n hn1, h2 n hn2]
            have e1 : n ≤ a1 * n + b1 := by nlinarith
            have e2 : 1 ≤ a1 * n + b1 := by omega
            calc n * n ≤ (a1 * n + b1) * (a1 * n + b1) := Nat.mul_le_mul e1 e1
              _ = (a1 * n + b1) ^ 2 := by ring
              _ ≤ (a1 * n + b1) ^ c2 := Nat.pow_le_pow_right e2 hc2⟩)
      · exact Or.inr (Or.inr ⟨max (max N1 N2) 1, fun n hn => by
          have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
          have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
          have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
          rw [h2 n hn2]
          have h1' := h1 n hn1
          have hf1 : 1 ≤ f n := le_trans (Nat.mul_le_mul hn3 hn3) h1'
          calc n * n ≤ f n := h1'
            _ = f n ^ 1 := (pow_one _).symm
            _ ≤ f n ^ c2 := Nat.pow_le_pow_right hf1 hc⟩)
  · obtain ⟨N2, h2⟩ : ∃ N, ∀ n, N ≤ n → n ≤ g n := by
      rcases hgbig with ⟨a2, b2, N2, ha2, h2⟩ | ⟨N2, h2⟩
      · exact ⟨N2, fun n hn => by rw [h2 n hn]; nlinarith⟩
      · exact ⟨N2, fun n hn => le_trans (Nat.le_mul_self n) (h2 n hn)⟩
    have key : ∀ n, 4 ≤ n → N2 ≤ n → ∀ x, 2 ≤ x → n * n ≤ x ^ g n := by
      intro n hn4 hn2 x hx
      calc n * n ≤ 2 ^ n := OMA.mo338246_sq_le n hn4
        _ ≤ 2 ^ g n := Nat.pow_le_pow_right (by norm_num) (h2 n hn2)
        _ ≤ x ^ g n := Nat.pow_le_pow_left hx _
    rcases hf with ⟨c1, N1, h1⟩ | hfbig
    · rcases Nat.lt_or_ge c1 2 with hc1 | hc1
      · interval_cases c1
        · exact Or.inl ⟨0, max (max N1 N2) 1, fun n hn => by
            have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
            have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
            have hn3 : 1 ≤ n := le_trans (le_max_right _ _) hn
            rw [h1 n hn1]
            have := h2 n hn2
            exact zero_pow (by omega)⟩
        · exact Or.inl ⟨1, N1, fun n hn => by rw [h1 n hn, one_pow]⟩
      · exact Or.inr (Or.inr ⟨max (max N1 N2) 4, fun n hn => by
          have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
          have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
          have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
          rw [h1 n hn1]; exact key n hn4 hn2 c1 hc1⟩)
    · obtain ⟨N1, h1⟩ : ∃ N, ∀ n, N ≤ n → n ≤ f n := by
        rcases hfbig with ⟨a1, b1, N1, ha1, h1⟩ | ⟨N1, h1⟩
        · exact ⟨N1, fun n hn => by rw [h1 n hn]; nlinarith⟩
        · exact ⟨N1, fun n hn => le_trans (Nat.le_mul_self n) (h1 n hn)⟩
      exact Or.inr (Or.inr ⟨max (max N1 N2) 4, fun n hn => by
          have hn1 : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
          have hn2 : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
          have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
          exact key n hn4 hn2 (f n) (by have := h1 n hn1; omega)⟩)

theorem OMA.mo338246_classify (e : Expr) :
    (∃ c N, ∀ n, N ≤ n → e.eval n = c) ∨
    (∃ a b N, 1 ≤ a ∧ ∀ n, N ≤ n → e.eval n = a * n + b) ∨
    (∃ N, ∀ n, N ≤ n → n * n ≤ e.eval n) := by
  induction e with
  | zero => exact Or.inl ⟨0, 0, fun n _ => rfl⟩
  | one => exact Or.inl ⟨1, 0, fun n _ => rfl⟩
  | input => exact Or.inr (Or.inl ⟨1, 0, 0, le_refl _, fun n _ => by simp [Expr.eval]⟩)
  | add a b iha ihb => exact OMA.mo338246_add _ _ iha ihb
  | mul a b iha ihb => exact OMA.mo338246_mul _ _ iha ihb
  | pow a b iha ihb => exact OMA.mo338246_pow _ _ iha ihb

theorem OMA.solution : type_of% @OMA.S_mo_338246.main := by
  rintro ⟨e, extras, hfin, hrange⟩
  have hprime : ∀ p, p.Prime → ∃ n, e.eval n = p := by
    intro p hp
    have : p ∈ Set.range e.eval := by rw [hrange]; exact Or.inl hp
    exact this
  have hextra : ∀ n, ¬ (e.eval n).Prime → e.eval n ∈ extras := by
    intro n hn
    have : e.eval n ∈ Set.range e.eval := ⟨n, rfl⟩
    rw [hrange] at this
    rcases this with h | h
    · exact absurd h hn
    · exact h
  rcases OMA.mo338246_classify e with ⟨c, N, h⟩ | ⟨a, b, N, ha, h⟩ | ⟨N, h⟩
  · apply Nat.infinite_setOfPred_prime
    apply Set.Finite.subset (((Finset.range N).image e.eval ∪ {c} : Finset ℕ).finite_toSet)
    intro p hp
    obtain ⟨n, hn⟩ := hprime p hp
    rw [Finset.coe_union, Finset.coe_image, Finset.coe_singleton, Finset.coe_range]
    rcases Nat.lt_or_ge n N with hlt | hge
    · exact Or.inl ⟨n, hlt, hn⟩
    · right
      rw [← hn, h n hge]
      exact Set.mem_singleton c
  · rcases Nat.lt_or_ge (a + b) 2 with hab | hab
    · have ha1 : a = 1 := by omega
      have hb0 : b = 0 := by omega
      have hinj : Function.Injective (fun k => e.eval (2 * (k + N + 2))) := by
        intro k1 k2 hk
        simp only at hk
        rw [h _ (by omega), h _ (by omega), ha1, hb0] at hk
        omega
      apply Set.infinite_range_of_injective hinj
      apply hfin.subset
      rintro _ ⟨k, rfl⟩
      apply hextra
      rw [h _ (by omega), ha1, hb0, one_mul, add_zero]
      exact Nat.not_prime_mul (by omega) (by omega)
    · have hN : ∀ k, N ≤ 1 + (k + N + 1) * (a + b) := by
        intro k; nlinarith
      have hinj : Function.Injective (fun k => e.eval (1 + (k + N + 1) * (a + b))) := by
        intro k1 k2 hk
        simp only at hk
        rw [h _ (hN k1), h _ (hN k2)] at hk
        have h1 : a * (1 + (k1 + N + 1) * (a + b)) = a * (1 + (k2 + N + 1) * (a + b)) := by
          omega
        have h2 := Nat.eq_of_mul_eq_mul_left (by omega) h1
        have h3 : (k1 + N + 1) * (a + b) = (k2 + N + 1) * (a + b) := by omega
        have h4 := Nat.eq_of_mul_eq_mul_right (by omega) h3
        omega
      apply Set.infinite_range_of_injective hinj
      apply hfin.subset
      rintro _ ⟨k, rfl⟩
      apply hextra
      rw [h _ (hN k)]
      rw [show a * (1 + (k + N + 1) * (a + b)) + b = (a + b) * (1 + a * (k + N + 1)) by ring]
      have hpos : 0 < a * (k + N + 1) := Nat.mul_pos (by omega) (by omega)
      exact Nat.not_prime_mul (by omega) (by omega)
  · have hk6 : 6 ≤ N + 6 := by omega
    have hP := OMA.mo338246_eight (N + 6) hk6
    have hcount : Nat.primeCounting (2 ^ (2 * (N + 6))) ≤ N + 2 ^ (N + 6) + 1 := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      calc (Nat.primesLE (2 ^ (2 * (N + 6)))).card
          ≤ ((Finset.range (N + 2 ^ (N + 6) + 1)).image e.eval).card := by
            apply Finset.card_le_card
            intro p hp
            have hp' := Nat.mem_primesLE.1 hp
            obtain ⟨n, hn⟩ := hprime p hp'.2
            rw [Finset.mem_image]
            refine ⟨n, ?_, hn⟩
            rw [Finset.mem_range]
            rcases Nat.lt_or_ge n N with hlt | hge
            · omega
            · have h2 : n * n ≤ 2 ^ (N + 6) * 2 ^ (N + 6) := by
                calc n * n ≤ e.eval n := h n hge
                  _ = p := hn
                  _ ≤ 2 ^ (2 * (N + 6)) := hp'.1
                  _ = 2 ^ (N + 6) * 2 ^ (N + 6) := by rw [two_mul, pow_add]
              have : n ≤ 2 ^ (N + 6) := Nat.mul_self_le_mul_self_iff.1 h2
              omega
        _ ≤ (Finset.range (N + 2 ^ (N + 6) + 1)).card := Finset.card_image_le
        _ = N + 2 ^ (N + 6) + 1 := Finset.card_range _
    have hcheb := Chebyshev.pi_ge (2 ^ (2 * (N + 6)))
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hX : ((2 ^ (2 * (N + 6)) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * (N + 6)) := by push_cast; ring
    have hlogX : Real.log ((2 ^ (2 * (N + 6)) : ℕ) : ℝ) = (2 * ((N : ℝ) + 6)) * Real.log 2 := by
      rw [hX, Real.log_pow]; push_cast; ring
    have hX1 : ((2 ^ (2 * (N + 6)) : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (2 * (N + 6) + 1) := by
      rw [hX, pow_succ]
      have : (1 : ℝ) ≤ 2 ^ (2 * (N + 6)) := one_le_pow₀ (by norm_num)
      linarith
    have hlogX1 : Real.log (((2 ^ (2 * (N + 6)) : ℕ) : ℝ) + 1)
        ≤ (2 * ((N : ℝ) + 6) + 1) * Real.log 2 := by
      calc Real.log (((2 ^ (2 * (N + 6)) : ℕ) : ℝ) + 1)
          ≤ Real.log ((2 : ℝ) ^ (2 * (N + 6) + 1)) := Real.log_le_log (by positivity) hX1
        _ = (2 * ((N : ℝ) + 6) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hpos : 0 < Real.log ((2 ^ (2 * (N + 6)) : ℕ) : ℝ) := by
      rw [hlogX]; positivity
    rw [div_le_iff₀ hpos, hlogX] at hcheb
    generalize hpi : Nat.primeCounting (2 ^ (2 * (N + 6))) = PI at hcheb hcount
    have hmain : ((2 ^ (2 * (N + 6)) : ℕ) : ℝ)
        ≤ (PI : ℝ) * (2 * ((N : ℝ) + 6)) + (2 * ((N : ℝ) + 6) + 1) := by
      generalize hXg : ((2 ^ (2 * (N + 6)) : ℕ) : ℝ) = XR at hcheb hlogX1 ⊢
      generalize hLg : Real.log (XR + 1) = LX at hcheb hlogX1
      have h' : (XR - (2 * ((N : ℝ) + 6) + 1)) * Real.log 2
          ≤ ((PI : ℝ) * (2 * ((N : ℝ) + 6))) * Real.log 2 := by
        linarith
      have := le_of_mul_le_mul_right h' hlog2
      linarith
    have hnat : 2 ^ (2 * (N + 6)) ≤ PI * (2 * (N + 6)) + (2 * (N + 6) + 1) := by
      exact_mod_cast hmain
    rw [two_mul (N + 6), pow_add] at hnat
    generalize hPg : 2 ^ (N + 6) = P at hnat hcount hP
    have h3 : PI * (2 * (N + 6)) ≤ (N + P + 1) * (2 * (N + 6)) := Nat.mul_le_mul_right _ hcount
    have h4 : 8 * (N + 6) * P ≤ P * P := Nat.mul_le_mul_right _ hP
    have h5 : 8 * (N + 6) * (8 * (N + 6)) ≤ 8 * (N + 6) * P := Nat.mul_le_mul_left _ hP
    nlinarith
