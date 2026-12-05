import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace VlasovBootstrapStep
open Set

variable {E : Type} [SeminormedAddCommGroup E]

def Jp (W : ℝ → E) (τ M A P L c : ℝ) : Prop :=
  ∀ (n : ℕ) (a b : ℝ), 0 ≤ a → a ≤ b → b ≤ τ →
    (∀ t ∈ Icc a b, Real.sqrt (1 + ‖W t‖ ^ 2) ∈ Icc ((2:ℝ) ^ n / 8) (8 * 2 ^ n)) →
    ‖W b - W a‖ ≤ (M * P * Real.sqrt (b - a) + A * (b - a) * (P ^ 2 * L / 2 ^ n)) / c

lemma small (C K δ x : ℝ) (hC : 0 ≤ C) (hK : 0 < K) (hδ : δ = (K / (2 * (C + 1))) ^ 2)
    (hx : 0 ≤ x) (hxδ : x ≤ δ) : C * x ≤ K / 2 * Real.sqrt x := by
  have hs : Real.sqrt x ≤ K / (2 * (C + 1)) := by
    rw [Real.sqrt_le_left (by positivity), ← hδ]; exact hxδ
  have hs0 := Real.sqrt_nonneg x
  have hxx : x = Real.sqrt x * Real.sqrt x := (Real.mul_self_sqrt hx).symm
  have h1 : C * Real.sqrt x ≤ K / 2 := by
    calc C * Real.sqrt x ≤ C * (K / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hs hC
      _ = K / 2 * (C / (C + 1)) := by field_simp
      _ ≤ K / 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by linarith)]; linarith
      _ = K / 2 := mul_one _
  calc C * x = (C * Real.sqrt x) * Real.sqrt x := by rw [mul_assoc, ← hxx]
    _ ≤ K / 2 * Real.sqrt x := mul_le_mul_of_nonneg_right h1 hs0

theorem boot {α : Type} (V : α → ℝ → E) (K : Set α) (T M A P L C : ℝ)
    (hT : 0 ≤ T) (hM : 0 < M) (hA : 0 ≤ A) (hP : 0 < P) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hLip : ∀ z ∈ K, ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ‖V z b - V z a‖ ≤ C * |b - a|)
    (hboot : ∀ τ ∈ Icc 0 T, (∀ z ∈ K, Jp (V z) τ M A P L 1) → ∀ z ∈ K, Jp (V z) τ M A P L 2) :
    ∀ z ∈ K, Jp (V z) T M A P L 1 := by
  set δ := (M * P / (2 * (C + 1))) ^ 2 with hδ
  have hMP : 0 < M * P := mul_pos hM hP
  have hδpos : 0 < δ := by positivity
  let G := fun τ : ℝ => ∀ z ∈ K, Jp (V z) τ M A P L 1
  have mono : ∀ τ τ', τ' ≤ τ → G τ → G τ' := by
    intro τ τ' h hG z hz n a b ha hab hb hband
    exact hG z hz n a b ha hab (hb.trans h) hband
  have base : G 0 := by
    intro z hz n a b ha hab hb _
    have h1 : a = 0 := by linarith
    have h2 : b = 0 := by linarith
    subst h1 h2
    simp
  have step : ∀ τ ∈ Icc 0 T, G τ → G (min (τ + δ) T) := by
    intro τ hτ hG z hz n a b ha hab hb hband
    have h2 := hboot τ hτ hG z hz
    have hbT : b ≤ T := hb.trans (min_le_right _ _)
    have hbδ : b ≤ τ + δ := hb.trans (min_le_left _ _)
    have hY : 0 ≤ P ^ 2 * L / 2 ^ n := by positivity
    have hs := Real.sqrt_nonneg (b - a)
    have hAY : 0 ≤ A * (b - a) * (P ^ 2 * L / 2 ^ n) :=
      mul_nonneg (mul_nonneg hA (by linarith)) hY
    by_cases hbτ : b ≤ τ
    · exact hG z hz n a b ha hab hbτ hband
    rw [not_le] at hbτ
    rw [div_one]
    by_cases haτ : a ≤ τ
    · have e0 := norm_sub_le_norm_sub_add_norm_sub (V z b) (V z τ) (V z a)
      have e1 := hLip z hz τ hτ b ⟨by linarith, hbT⟩
      rw [abs_of_nonneg (by linarith)] at e1
      have e2 := h2 n a τ ha haτ le_rfl (fun t ht => hband t ⟨ht.1, ht.2.trans hbτ.le⟩)
      have e3 := small C (M * P) δ (b - τ) hC hMP hδ (by linarith) (by linarith)
      have e4 : Real.sqrt (b - τ) ≤ Real.sqrt (b - a) := Real.sqrt_le_sqrt (by linarith)
      have e5 : Real.sqrt (τ - a) ≤ Real.sqrt (b - a) := Real.sqrt_le_sqrt (by linarith)
      have e6 : M * P * Real.sqrt (τ - a) ≤ M * P * Real.sqrt (b - a) :=
        mul_le_mul_of_nonneg_left e5 hMP.le
      have e7 : A * (τ - a) * (P ^ 2 * L / 2 ^ n) ≤ A * (b - a) * (P ^ 2 * L / 2 ^ n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) hY
      have e8 : M * P / 2 * Real.sqrt (b - τ) ≤ M * P / 2 * Real.sqrt (b - a) :=
        mul_le_mul_of_nonneg_left e4 (by positivity)
      linarith
    · rw [not_le] at haτ
      have e1 := hLip z hz a ⟨ha, hab.trans hbT⟩ b ⟨by linarith, hbT⟩
      rw [abs_of_nonneg (by linarith)] at e1
      have e3 := small C (M * P) δ (b - a) hC hMP hδ (by linarith) (by linarith)
      have e9 : 0 ≤ M * P * Real.sqrt (b - a) := mul_nonneg hMP.le hs
      linarith
  have iter : ∀ k : ℕ, G (min (k * δ) T) := by
    intro k
    induction k with
    | zero => simpa [min_eq_left hT] using base
    | succ k ih =>
      have hk : 0 ≤ (k : ℝ) * δ := by positivity
      have h := step (min (k * δ) T) ⟨le_min hk hT, min_le_right _ _⟩ ih
      apply mono _ _ _ h
      refine le_min ?_ (min_le_right _ _)
      rw [← min_add_add_right]
      push_cast
      exact min_le_min (by linarith) (by linarith)
  obtain ⟨k, hk⟩ := exists_nat_ge (T / δ)
  have hkT : T ≤ k * δ := by rwa [div_le_iff₀ hδpos] at hk
  have := iter k
  rwa [min_eq_right hkT] at this

end VlasovBootstrapStep

theorem OMA.solution :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro α V K T M A P L C _ _ hT hM hA hP hL hC hLip hboot
  exact VlasovBootstrapStep.boot V K T M A P L C hT hM hA hP hL hC hLip hboot
