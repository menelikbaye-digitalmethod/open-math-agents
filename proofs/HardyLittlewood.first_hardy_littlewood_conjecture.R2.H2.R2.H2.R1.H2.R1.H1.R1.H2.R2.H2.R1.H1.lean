import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `HardyLittlewood...R2.H2.R1.H1` (exact 2D discrete Fourier inversion on `Ioc 0 N`)

We prove discrete orthogonality of `(N + 1)`-st roots of unity on `Finset.Ioc 0 N`, evaluate the
single and double Fourier sums on `Finset.range (N + 1)`, and remove the `ξ₁ = 0` and `ξ₂ = 0`
boundary terms by inclusion-exclusion.
-/

namespace OMA.HardyLittlewoodFourierInversionH1

private noncomputable def e (N ξ n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))

private lemma conj_e (N ξ n : ℕ) :
    starRingEnd ℂ (e N ξ n) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
  dsimp only [e]
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma e_add (N ξ₁ ξ₂ c : ℕ) :
    starRingEnd ℂ (e N (ξ₁ + ξ₂) c) =
      starRingEnd ℂ (e N ξ₁ c) * starRingEnd ℂ (e N ξ₂ c) := by
  rw [← map_mul]
  congr 1
  dsimp only [e]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma orthog (N a b : ℕ) (ha : a ∈ Finset.Ioc 0 N) (hb : b ∈ Finset.Ioc 0 N) :
    ∑ ξ ∈ Finset.range (N + 1), e N ξ a * starRingEnd ℂ (e N ξ b) =
      if a = b then ((N + 1 : ℕ) : ℂ) else 0 := by
  let z : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ))
  have hpow_term : ∀ ξ : ℕ, e N ξ a * starRingEnd ℂ (e N ξ b) = z ^ ξ := by
    intro ξ
    rw [conj_e]
    dsimp only [e, z]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow_term]
  by_cases hab : a = b
  · subst hab
    have hz1 : z = 1 := by simp [z]
    simp [hz1]
  · have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    have hz : z ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 : ℂ) * Real.pi * Complex.I *
              ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ))
            = 2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) /
                ((N + 1 : ℕ) : ℂ) := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by ring
      have hmulC : (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) = ((m * ((N + 1 : ℕ) : ℤ) : ℤ) : ℂ) := by
        rw [Int.cast_mul, Int.cast_natCast]
        exact (div_eq_iff hN1).mp hdiv
      have hmulZ : (a : ℤ) - (b : ℤ) = m * ((N + 1 : ℕ) : ℤ) := Int.cast_injective hmulC
      have ha' := Finset.mem_Ioc.mp ha
      have hb' := Finset.mem_Ioc.mp hb
      have hNcast : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; rfl
      rw [hNcast] at hmulZ
      have ha0 : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha'.1
      have haN : (a : ℤ) ≤ (N : ℤ) := by exact_mod_cast ha'.2
      have hb0 : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb'.1
      have hbN : (b : ℤ) ≤ (N : ℤ) := by exact_mod_cast hb'.2
      rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
      · nlinarith
      · omega
      · nlinarith
    have hpow : z ^ (N + 1) = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg :
          ((N + 1 : ℕ) : ℂ) *
            (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((N + 1 : ℕ) : ℂ) *
              (2 * Real.pi * Complex.I * (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) / ((N + 1 : ℕ) : ℂ))
            = (((N + 1 : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
                ((((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by ring
          _ = (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
              rw [div_self hN1, one_mul]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    rw [if_neg hab, geom_sum_eq hz (N + 1), hpow, sub_self, zero_div]

private lemma fourier_eval (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 N)
    (f : ℕ → ℝ) (c : ℕ) (hc : c ∈ S) :
    ∑ ξ ∈ Finset.range (N + 1),
      (∑ a ∈ S, (f a : ℂ) * e N ξ a) * starRingEnd ℂ (e N ξ c) =
    ((N + 1 : ℕ) : ℂ) * (f c : ℂ) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  have hterm : ∀ a ∈ S,
      ∑ ξ ∈ Finset.range (N + 1), (f a : ℂ) * (e N ξ a * starRingEnd ℂ (e N ξ c)) =
        if a = c then (f a : ℂ) * ((N + 1 : ℕ) : ℂ) else 0 := by
    intro a ha
    rw [← Finset.mul_sum, orthog N a c (hS ha) (hS hc)]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single c]
  · simp [mul_comm]
  · intro a _ hac
    simp [hac]
  · intro h
    exact (h hc).elim

private lemma inner_sum (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 N) (f g : ℕ → ℝ) :
    ∑ ξ ∈ Finset.range (N + 1),
      (∑ a ∈ S, (f a : ℂ) * e N ξ a) * starRingEnd ℂ (∑ c ∈ S, (g c : ℂ) * e N ξ c) =
    ((N + 1 : ℕ) : ℂ) * ∑ c ∈ S, ((f c * g c : ℝ) : ℂ) := by
  have hstep : ∀ ξ : ℕ,
      (∑ a ∈ S, (f a : ℂ) * e N ξ a) * starRingEnd ℂ (∑ c ∈ S, (g c : ℂ) * e N ξ c) =
        ∑ c ∈ S, (g c : ℂ) * ((∑ a ∈ S, (f a : ℂ) * e N ξ a) * starRingEnd ℂ (e N ξ c)) := by
    intro ξ
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hstep]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [← Finset.mul_sum, fourier_eval N S hS f c hc, Complex.ofReal_mul]
  ring

private lemma full_double_sum (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 0 N)
    (f₁ f₂ f₃ : ℕ → ℝ) :
    ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
      (∑ a ∈ S, (f₁ a : ℂ) * e N ξ₁ a) * (∑ b ∈ S, (f₂ b : ℂ) * e N ξ₂ b) *
        starRingEnd ℂ (∑ c ∈ S, (f₃ c : ℂ) * e N (ξ₁ + ξ₂) c) =
    ((N + 1 : ℕ) : ℂ) ^ 2 * ∑ c ∈ S, ((f₁ c * f₂ c * f₃ c : ℝ) : ℂ) := by
  have hstep : ∀ ξ₁ ξ₂ : ℕ,
      (∑ a ∈ S, (f₁ a : ℂ) * e N ξ₁ a) * (∑ b ∈ S, (f₂ b : ℂ) * e N ξ₂ b) *
        starRingEnd ℂ (∑ c ∈ S, (f₃ c : ℂ) * e N (ξ₁ + ξ₂) c) =
        ∑ c ∈ S, (f₃ c : ℂ) *
          ((∑ a ∈ S, (f₁ a : ℂ) * e N ξ₁ a) * starRingEnd ℂ (e N ξ₁ c)) *
          ((∑ b ∈ S, (f₂ b : ℂ) * e N ξ₂ b) * starRingEnd ℂ (e N ξ₂ c)) := by
    intro ξ₁ ξ₂
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, Complex.conj_ofReal, e_add]
    ring
  simp_rw [hstep]
  have hswap : ∀ ξ₁ : ℕ,
      ∑ ξ₂ ∈ Finset.range (N + 1), ∑ c ∈ S, (f₃ c : ℂ) *
        ((∑ a ∈ S, (f₁ a : ℂ) * e N ξ₁ a) * starRingEnd ℂ (e N ξ₁ c)) *
        ((∑ b ∈ S, (f₂ b : ℂ) * e N ξ₂ b) * starRingEnd ℂ (e N ξ₂ c)) =
      ∑ c ∈ S, (f₃ c : ℂ) *
        ((∑ a ∈ S, (f₁ a : ℂ) * e N ξ₁ a) * starRingEnd ℂ (e N ξ₁ c)) *
        ∑ ξ₂ ∈ Finset.range (N + 1),
          ((∑ b ∈ S, (f₂ b : ℂ) * e N ξ₂ b) * starRingEnd ℂ (e N ξ₂ c)) := by
    intro ξ₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc => ?_
  simp_rw [fourier_eval N S hS f₂ c hc]
  have hpull :
      ∑ ξ₁ ∈ Finset.range (N + 1),
        (f₃ c : ℂ) * ((∑ a ∈ S, (f₁ a : ℂ) * e N ξ₁ a) * starRingEnd ℂ (e N ξ₁ c)) *
          (((N + 1 : ℕ) : ℂ) * (f₂ c : ℂ)) =
      (f₃ c : ℂ) * (((N + 1 : ℕ) : ℂ) * (f₂ c : ℂ)) *
        ∑ ξ₁ ∈ Finset.range (N + 1),
          ((∑ a ∈ S, (f₁ a : ℂ) * e N ξ₁ a) * starRingEnd ℂ (e N ξ₁ c)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ₁ _ => by ring
  rw [hpull, fourier_eval N S hS f₁ c hc, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

private lemma sum_Ico_one (N : ℕ) (g : ℕ → ℂ) :
    ∑ ξ ∈ Finset.Ico 1 (N + 1), g ξ = (∑ ξ ∈ Finset.range (N + 1), g ξ) - g 0 := by
  have hset : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Ico 1 (N + 1) := by simp
  rw [hset, Finset.sum_insert h0]
  ring

end OMA.HardyLittlewoodFourierInversionH1

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro N S hS f₁ f₂ f₃ F
  have hF0 : ∀ f : ℕ → ℝ, F f 0 = ∑ n ∈ S, (f n : ℂ) := by
    intro f
    refine Finset.sum_congr rfl fun n _ => ?_
    simp
  have hF0_conj : starRingEnd ℂ (F f₃ 0) = ∑ n ∈ S, (f₃ n : ℂ) := by
    rw [hF0 f₃, map_sum]
    exact Finset.sum_congr rfl fun n _ => Complex.conj_ofReal _
  simp_rw [OMA.HardyLittlewoodFourierInversionH1.sum_Ico_one N]
  rw [Finset.sum_sub_distrib]
  have hfull :
      ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
        F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂)) =
      ((N + 1 : ℕ) : ℂ) ^ 2 * ∑ c ∈ S, ((f₁ c * f₂ c * f₃ c : ℝ) : ℂ) :=
    OMA.HardyLittlewoodFourierInversionH1.full_double_sum N S hS f₁ f₂ f₃
  have hrow :
      ∑ ξ₂ ∈ Finset.range (N + 1), F f₁ 0 * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (0 + ξ₂)) =
      ((N + 1 : ℕ) : ℂ) * (∑ n ∈ S, (f₁ n : ℂ)) * ∑ c ∈ S, ((f₂ c * f₃ c : ℝ) : ℂ) := by
    have hre : ∀ ξ₂ : ℕ,
        F f₁ 0 * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (0 + ξ₂)) =
          F f₁ 0 * (F f₂ ξ₂ * starRingEnd ℂ (F f₃ ξ₂)) := by
      intro ξ₂
      rw [Nat.zero_add, mul_assoc]
    simp_rw [hre]
    rw [← Finset.mul_sum, hF0 f₁,
      show ∑ i ∈ Finset.range (N + 1), F f₂ i * starRingEnd ℂ (F f₃ i) =
          ((N + 1 : ℕ) : ℂ) * ∑ c ∈ S, ((f₂ c * f₃ c : ℝ) : ℂ) from
        OMA.HardyLittlewoodFourierInversionH1.inner_sum N S hS f₂ f₃]
    ring
  have hcol :
      ∑ ξ₁ ∈ Finset.range (N + 1), F f₁ ξ₁ * F f₂ 0 * starRingEnd ℂ (F f₃ (ξ₁ + 0)) =
      ((N + 1 : ℕ) : ℂ) * (∑ n ∈ S, (f₂ n : ℂ)) * ∑ c ∈ S, ((f₁ c * f₃ c : ℝ) : ℂ) := by
    have hre : ∀ ξ₁ : ℕ,
        F f₁ ξ₁ * F f₂ 0 * starRingEnd ℂ (F f₃ (ξ₁ + 0)) =
          F f₂ 0 * (F f₁ ξ₁ * starRingEnd ℂ (F f₃ ξ₁)) := by
      intro ξ₁
      rw [Nat.add_zero]
      ring
    simp_rw [hre]
    rw [← Finset.mul_sum, hF0 f₂,
      show ∑ i ∈ Finset.range (N + 1), F f₁ i * starRingEnd ℂ (F f₃ i) =
          ((N + 1 : ℕ) : ℂ) * ∑ c ∈ S, ((f₁ c * f₃ c : ℝ) : ℂ) from
        OMA.HardyLittlewoodFourierInversionH1.inner_sum N S hS f₁ f₃]
    ring
  have h00 :
      F f₁ 0 * F f₂ 0 * starRingEnd ℂ (F f₃ (0 + 0)) =
      (∑ n ∈ S, (f₁ n : ℂ)) * (∑ n ∈ S, (f₂ n : ℂ)) * (∑ n ∈ S, (f₃ n : ℂ)) := by
    rw [Nat.add_zero, hF0 f₁, hF0 f₂, hF0_conj]
  rw [hfull, hrow, hcol, h00]
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_sum]
  ring
