import OMAStatements.S_mo_121302
import Mathlib

private theorem step_bound (p q u v a b M : ℝ)
    (ha : |p| ≤ a) (hb : |q| ≤ b) (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |p * u + q * v| ≤ (a + b) * M := by
  have h1 : |p| * |u| ≤ a * M := mul_le_mul ha hu (abs_nonneg _) ((abs_nonneg _).trans ha)
  have h2 : |q| * |v| ≤ b * M := mul_le_mul hb hv (abs_nonneg _) ((abs_nonneg _).trans hb)
  calc
    _ ≤ |p * u| + |q * v| := abs_add_le _ _
    _ = |p| * |u| + |q| * |v| := by simp only [abs_mul]
    _ ≤ a * M + b * M := add_le_add h1 h2
    _ = _ := by ring

private theorem affine_bound (p q x a b : ℝ) (hx : |x| ≤ 1)
    (ha : |p| ≤ a) (hb : |q| ≤ b) : |p + q * x| ≤ a + b := by
  have h := step_bound p q 1 x a b 1 ha hb (by norm_num) hx
  simpa using h

theorem OMA.solution : type_of% @OMA.S_mo_121302.main := by
  intro A B C At Bt Ct g₀ g₁ a₁ gt₀ gt₁ at₁ ε J Jt hε hc hg₀ hg₁ ha₁ hinit hJ hJt
  let M := max |g₀| (|g₁| + |a₁|)
  let K := fun k => max (1 : ℝ) (|A k| + |B k| + |C k|)
  let P := fun n => M * OMA.S_mo_121302.gain A B C n
  let F := fun n : ℕ => (1 + ε) ^ (n + 1) - 1
  have hK (k : ℕ) : 1 ≤ K k := le_max_left _ _
  have hP0 : P 0 = M := by simp [P, OMA.S_mo_121302.gain]
  have hPs (n : ℕ) : P (n+1) = K n * P n := by
    simp only [P, OMA.S_mo_121302.gain, Finset.prod_range_succ, K]
    ring
  have hF0 : F 0 = ε := by simp [F]
  have hFs (n : ℕ) : F (n+1) = (1+ε) * F n + ε := by
    simp only [F, pow_succ ((1 : ℝ) + ε) (n+1)]
    ring
  have hpair (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) :
      (|J n x| ≤ P n ∧ |J (n+1) x| ≤ P n) ∧
      (|J n x - Jt n x| ≤ F n * P n ∧ |J (n+1) x - Jt (n+1) x| ≤ F n * P n) := by
    have hx' : |x| ≤ 1 := abs_le.mpr hx
    induction n with
    | zero =>
      obtain ⟨h0,h1,ht0,ht1⟩ := hinit x
      simp only [hP0, hF0, h0, h1, ht0, ht1]
      refine ⟨⟨le_max_left _ _, ?_⟩, ⟨?_, ?_⟩⟩
      · have h := affine_bound a₁ g₁ x |a₁| |g₁| hx' le_rfl le_rfl
        have hm : |g₁| + |a₁| ≤ M := le_max_right _ _
        simpa only [add_comm] using h.trans (by linarith)
      · rw [abs_sub_comm]
        exact hg₀.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hε)
      · rw [show (g₁ * x + a₁) - (gt₁ * x + at₁) = (a₁ - at₁) + (g₁ - gt₁) * x by ring]
        have ha : |a₁-at₁| ≤ ε * |a₁| := by rwa [abs_sub_comm]
        have hb : |g₁-gt₁| ≤ ε * |g₁| := by rwa [abs_sub_comm]
        refine (affine_bound (a₁-at₁) (g₁-gt₁) x (ε * |a₁|) (ε * |g₁|) hx' ha hb).trans ?_
        have hm := mul_le_mul_of_nonneg_left (le_max_right |g₀| (|g₁| + |a₁|)) hε
        dsimp [M]
        nlinarith only [hm]
    | succ n ih =>
      obtain ⟨⟨hu,hv⟩,⟨heu,hev⟩⟩ := ih
      have hp := (abs_nonneg _).trans hu
      have he := (abs_nonneg _).trans heu
      obtain ⟨ha,hb,hc'⟩ := hc n
      have h₁ : |A n + B n * x| ≤ |A n| + |B n| := affine_bound _ _ _ _ _ hx' le_rfl le_rfl
      have h₂ : |(At n + Bt n * x) - (A n + B n * x)| ≤ ε * (|A n| + |B n|) := by
        rw [show (At n + Bt n * x) - (A n + B n * x) = (At n - A n) + (Bt n - B n) * x by ring, mul_add]
        exact affine_bound _ _ _ _ _ hx' ha hb
      have ht₁ : |At n + Bt n * x| ≤ (1+ε) * (|A n| + |B n|) := by
        have h := abs_sub_le (At n + Bt n*x) (A n + B n*x) 0
        simp only [sub_zero] at h
        linarith only [h, h₁, h₂]
      have ht₂ : |Ct n| ≤ (1+ε) * |C n| := by
        have h := abs_sub_le (Ct n) (C n) 0
        simp only [sub_zero] at h
        linarith only [h, hc']
      have hsum : |A n| + |B n| + |C n| ≤ K n := le_max_right _ _
      have hε1 : 0 ≤ 1 + ε := by linarith
      have hdata : |(A n + B n*x) * J (n+1) x + C n * J n x| ≤ K n * P n :=
        (step_bound _ _ _ _ _ _ _ h₁ le_rfl hv hu).trans (mul_le_mul_of_nonneg_right hsum hp)
      have herr : |(At n + Bt n*x) * (J (n+1) x - Jt (n+1) x) +
          Ct n * (J n x - Jt n x)| ≤ (1+ε) * K n * (F n * P n) := by
        refine (step_bound _ _ _ _ _ _ _ ht₁ ht₂ hev heu).trans ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hε1) he
      have hpert : |((A n + B n*x) - (At n + Bt n*x)) * J (n+1) x +
          (C n - Ct n) * J n x| ≤ ε * K n * P n := by
        have h₃ : |(A n + B n*x) - (At n + Bt n*x)| ≤ ε * (|A n| + |B n|) := by rwa [abs_sub_comm]
        have h₄ : |C n - Ct n| ≤ ε * |C n| := by rwa [abs_sub_comm]
        refine (step_bound _ _ _ _ _ _ _ h₃ h₄ hv hu).trans ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hε) hp
      rw [hPs, hFs]
      refine ⟨⟨hv.trans ?_, ?_⟩, ⟨hev.trans ?_, ?_⟩⟩
      · simpa using mul_le_mul_of_nonneg_right (hK n) hp
      · exact (hJ n x).symm ▸ hdata
      · have haux : 1 ≤ (1+ε) * K n := by
          have := mul_le_mul_of_nonneg_left (hK n) hε1
          linarith
        have h := mul_le_mul_of_nonneg_right haux he
        have h' : 0 ≤ ε * K n * P n := by have := hK n; positivity
        nlinarith only [h,h']
      · rw [hJ n x, hJt n x]
        have heq : (A n + B n*x) * J (n+1) x + C n * J n x -
            ((At n + Bt n*x) * Jt (n+1) x + Ct n * Jt n x) =
            ((At n + Bt n*x) * (J (n+1) x - Jt (n+1) x) + Ct n * (J n x - Jt n x)) +
            (((A n + B n*x) - (At n + Bt n*x)) * J (n+1) x + (C n - Ct n) * J n x) := by ring
        rw [heq]
        linarith only [abs_add_le ((At n + Bt n*x) * (J (n+1) x - Jt (n+1) x) + Ct n * (J n x - Jt n x)) (((A n + B n*x) - (At n + Bt n*x)) * J (n+1) x + (C n - Ct n) * J n x), herr, hpert]
  intro n
  change (∀ x, x ∈ Set.Icc (-1 : ℝ) 1 → _ ≤ F n * P n) ∧ _
  refine ⟨fun x hx => max_le (hpair x hx n).2.1 (hpair x hx n).2.2, ?_⟩
  intro m hm
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) : |J m x - Jt m x| ≤ F n * P n := by
    rcases hm with rfl | rfl
    · exact (hpair x hx m).2.1
    · exact (hpair x hx n).2.2
  have hcont (U : ℕ → ℝ → ℝ) (u v w : ℝ) (D E G : ℕ → ℝ)
      (h0 : ∀ x, U 0 x = u) (h1 : ∀ x, U 1 x = v * x + w)
      (hrec : ∀ k x, U (k+2) x = (D k + E k*x) * U (k+1) x + G k * U k x) :
      ∀ k, Continuous (U k) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa only [show U 0 = fun _ => u from funext h0] using (continuous_const : Continuous (fun _ : ℝ => u))
    | one =>
      rw [show U 1 = fun x => v*x+w from funext h1]
      fun_prop
    | more k ih₀ ih₁ =>
      rw [show U (k+2) = fun x => (D k + E k*x) * U (k+1) x + G k * U k x from funext (hrec k)]
      fun_prop
  have hj := hcont J g₀ g₁ a₁ A B C (fun x => (hinit x).1) (fun x => (hinit x).2.1) hJ m
  have hjt := hcont Jt gt₀ gt₁ at₁ At Bt Ct (fun x => (hinit x).2.2.1) (fun x => (hinit x).2.2.2) hJt m
  have hi : Continuous (fun x => (J m x - Jt m x)^2) := (hj.sub hjt).pow 2
  have hle (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      (J m x - Jt m x)^2 ≤ (F n * P n)^2 := by
    rw [← sq_abs (J m x - Jt m x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpoint x hx) _
  change (∫ x in (-1 : ℝ)..1, (J m x - Jt m x)^2) ≤ 2 * (F n * P n)^2
  calc
    _ ≤ ∫ _ in (-1 : ℝ)..1, (F n * P n)^2 :=
      intervalIntegral.integral_mono_on (by norm_num) (hi.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hle
    _ = _ := by rw [intervalIntegral.integral_const]; norm_num [smul_eq_mul]
