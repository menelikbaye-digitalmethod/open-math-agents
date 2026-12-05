import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R1

open Real

/-- A summable moment of the cardinalities of progression-free dyadic blocks. -/
def H1 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 →
    ∃ B : ℕ → ℕ, Summable (fun j : ℕ => (B j : ℝ) * ((j+1 : ℝ)^δ / 2^j)) ∧
      ∀ j (T : Finset ℕ), (T : Set ℕ).IsAPOfLengthFree k →
        (∀ n ∈ T, Nat.log 2 (n+1) = j) → T.card ≤ B j

/-- Analytic estimate for the discrete increment on a dyadic block. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ,
    let j := Nat.log 2 (n+1)
    log ((n+1 : ℕ) : ℝ)^(1+δ) - log (n : ℝ)^(1+δ) ≤ D * ((j+1 : ℝ)^δ / 2^j)

/-- The analytic child holds unconditionally with D = 2(1+δ). -/
lemma analytic_estimate : H2 := by
  intro δ hδ
  refine ⟨2*(1+δ), by positivity, fun n => ?_⟩
  let j := Nat.log 2 (n+1)
  change log (↑(n+1) : ℝ) ^ (1+δ) - log (n : ℝ) ^ (1+δ) ≤
    2*(1+δ)*(((j:ℝ)+1)^δ / 2^j)
  by_cases hz : n = 0
  · subst n
    simp [Real.zero_rpow (by linarith : 1+δ ≠ 0)]
    positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : 0 < (n:ℝ) := by linarith
  have hlo : (2:ℝ)^j ≤ (n:ℝ)+1 := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hhi : (n:ℝ)+1 ≤ (2:ℝ)^(j+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1)).le
  have logBound : log ((n:ℝ)+1) ≤ (j:ℝ)+1 := by
    calc
      _ ≤ log ((2:ℝ)^(j+1)) := Real.log_le_log (by positivity) hhi
      _ = ((j:ℝ)+1) * log 2 := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ ((j:ℝ)+1) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
      _ = _ := mul_one _
  let F := fun x : ℝ => log x ^ (1+δ)
  let G := fun x : ℝ => ((1+δ)*log x ^ δ) * x⁻¹
  have der (x : ℝ) (hx : 0 < x) : HasDerivAt F (G x) x := by
    have d := (Real.hasDerivAt_rpow_const (x := log x) (p := 1+δ) (Or.inr (by linarith))).comp x
      (Real.hasDerivAt_log hx.ne')
    simpa [F,G,Function.comp_def,show 1+δ-1 = δ by ring] using d
  obtain ⟨x,hx,eq⟩ := exists_hasDerivAt_eq_slope F G (a := (n:ℝ)) (b := (n:ℝ)+1)
    (by linarith) (fun y hy => (der y (hpos.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => der y (hpos.trans hy.1))
  have xpos := hpos.trans hx.1
  have hlog : log x ^ δ ≤ ((j:ℝ)+1)^δ :=
    Real.rpow_le_rpow (Real.log_nonneg (hn.trans hx.1.le))
      ((Real.log_le_log xpos hx.2.le).trans logBound) hδ.le
  have invBound : x⁻¹ ≤ 2 / (2:ℝ)^j := by
    rw [inv_eq_one_div, div_le_div_iff₀ xpos (by positivity)]
    linarith [hx.1]
  simp only [add_sub_cancel_left, div_one] at eq
  push_cast
  change F ((n:ℝ)+1) - F n ≤ _
  rw [← eq]
  calc
    G x ≤ ((1+δ)*(((j:ℝ)+1)^δ))*(2 / (2:ℝ)^j) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlog (by linarith)) invBound
        (inv_nonneg.mpr xpos.le) (by positivity)
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1.H1 := by
  rintro ⟨δ,hδ,blocks⟩ estimate
  obtain ⟨D,hD,bound⟩ := estimate δ hδ
  refine ⟨δ,hδ,fun k hk hm => ?_⟩
  obtain ⟨B,hs,hB⟩ := blocks k hk hm
  let w (j : ℕ) : ℝ := ((j+1 : ℝ)^δ / 2^j)
  let level (n : ℕ) := Nat.log 2 (n+1)
  refine ⟨D * ∑' j, (B j : ℝ) * w j, fun A free => ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (fun n => Finset.mem_image_of_mem level (s := A))]
  calc
    _ ≤ ∑ j ∈ A.image level, D * ((B j : ℝ) * w j) := by
      apply Finset.sum_le_sum
      intro j _
      let T := A.filter fun n => level n = j
      have count := hB j T (fun U hU => free U (fun x hx => (Finset.mem_filter.mp (hU hx)).1))
        (fun n hn => (Finset.mem_filter.mp hn).2)
      calc
        _ ≤ ∑ _n ∈ T, D * w j := Finset.sum_le_sum fun n hn => by
          have e : level n = j := (Finset.mem_filter.mp hn).2
          simpa only [← e, w, level] using bound n
        _ = (T.card : ℝ) * (D * w j) := by simp
        _ ≤ (B j : ℝ) * (D * w j) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast count)
          dsimp [w]
          positivity
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun j _ => by positivity)) hD

/-- Only the summable progression-free block bound remains. -/
theorem of_blocks (blocks : H1) : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1.H1 :=
  main blocks analytic_estimate

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R1
