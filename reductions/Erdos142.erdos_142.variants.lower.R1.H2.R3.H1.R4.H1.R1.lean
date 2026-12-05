import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1 of step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1
-- Credit: @liban-codes

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1

/-- A twofold density increment for a four-free set in which no starting point
belongs to too many triples as their left endpoint. -/
def H1 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (T : Finset ℕ), 2 ≤ N → T ⊆ Finset.Icc 1 N →
      (T : Set ℕ).IsAPOfLengthFree 4 → 0 < T.card →
      (∀ x ∈ T, N * ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ T ∧ x + 2*d ∈ T)).card ≤ 16 * T.card^2) →
      let F := Real.exp (A * Real.log (2 * (N : ℝ) / T.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d*j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        2 * ((T.card : ℝ) / N) * M ≤
          (((Finset.Icc 1 M).filter (fun j => a + d*j ∈ T)).card : ℝ)

/-- A density increment in the complementary high-count regime, measured by
the total number of nonconstant increasing three-term progressions. -/
def H2 : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 → 0 < S.card →
      S.card^3 < N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
        (fun d => x + d ∈ S ∧ x + 2*d ∈ S)).card →
      let F := Real.exp (A * Real.log (4 * (N : ℝ) / S.card) ^ B)
      F ≤ N → ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
        (∀ j ∈ Finset.Icc 1 M, a + d*j ∈ Finset.Icc 1 N) ∧ (N : ℝ) / F ≤ M ∧
        (3 / 2 : ℝ) * ((S.card : ℝ) / N) * M ≤
          (((Finset.Icc 1 M).filter (fun j => a + d*j ∈ S)).card : ℝ)

/-- Removing left endpoints with more than four times the reference degree
discards at most one quarter of the points. Degrees can only decrease on restriction. -/
lemma prune (N : ℕ) (S : Finset ℕ) (hs : 0 < S.card)
    (h : N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
      (fun d => x + d ∈ S ∧ x + 2*d ∈ S)).card ≤ S.card^3) :
    ∃ T ⊆ S, 3 * S.card ≤ 4 * T.card ∧ ∀ x ∈ T,
      N * ((Finset.Icc 1 N).filter (fun d => x + d ∈ T ∧ x + 2*d ∈ T)).card ≤
        16 * T.card^2 := by
  classical
  let deg (x : ℕ) := ((Finset.Icc 1 N).filter (fun d => x + d ∈ S ∧ x + 2*d ∈ S)).card
  let good (x : ℕ) := N * deg x ≤ 4 * S.card^2
  let T := S.filter good
  let U := S.filter (fun x => ¬ good x)
  have hU : U ⊆ S := Finset.filter_subset _ _
  have hbudget : U.card * (4 * S.card^2) ≤ S.card^3 := calc
    _ = ∑ _x ∈ U, 4 * S.card^2 := by simp
    _ ≤ ∑ x ∈ U, N * deg x := Finset.sum_le_sum fun x hx =>
      (lt_of_not_ge (Finset.mem_filter.mp hx).2).le
    _ ≤ ∑ x ∈ S, N * deg x := Finset.sum_le_sum_of_subset hU
    _ = N * ∑ x ∈ S, deg x := (Finset.mul_sum ..).symm
    _ ≤ _ := h
  have hquarter : 4 * U.card ≤ S.card := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < S.card^2)
    nlinarith only [hbudget]
  have hpartition : T.card + U.card = S.card := Finset.card_filter_add_card_filter_not good
  have hsize : 3 * S.card ≤ 4 * T.card := by omega
  have htwice : S.card ≤ 2 * T.card := by omega
  have hT : T ⊆ S := Finset.filter_subset _ _
  refine ⟨T, hT, hsize, fun x hx => ?_⟩
  have hd : ((Finset.Icc 1 N).filter (fun d => x + d ∈ T ∧ x + 2*d ∈ T)).card ≤ deg x := by
    apply Finset.card_le_card
    intro d hd
    obtain ⟨hi,h1,h2⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_filter.mpr ⟨hi,hT h1,hT h2⟩
  have hdeg : N * deg x ≤ 4 * S.card^2 := (Finset.mem_filter.mp hx).2
  calc
    _ ≤ N * deg x := Nat.mul_le_mul_left _ hd
    _ ≤ 4 * S.card^2 := hdeg
    _ ≤ 4 * (2 * T.card)^2 := by gcongr
    _ = _ := by ring

lemma cost_mono {a b x A B X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (haA : a ≤ A) (hbB : b ≤ B) (hxX : x ≤ X) (hX : 1 ≤ X) :
    Real.exp (a * x^b) ≤ Real.exp (A * X^B) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul haA ((Real.rpow_le_rpow hx hxX hb).trans
    (Real.rpow_le_rpow_of_exponent_le hX hbB)) (Real.rpow_nonneg hx _) (ha.trans haA)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4.H1 := by
  classical
  rintro ⟨a₁,b₁,ha₁,hb₁,h₁⟩ ⟨a₂,b₂,ha₂,hb₂,h₂⟩
  refine ⟨max a₁ a₂, max b₁ b₂, 1/2, ha₁.trans (le_max_left ..),
    hb₁.trans (le_max_left ..), by norm_num, ?_⟩
  intro N S hN hS hfree hs hscale
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsp : (0 : ℝ) < S.card := by exact_mod_cast hs
  have hsN : S.card ≤ N := (Finset.card_le_card hS).trans (by simp)
  have hsNr : (S.card : ℝ) ≤ N := by exact_mod_cast hsN
  let X := Real.log (4 * (N : ℝ) / S.card)
  have hratio : (4 : ℝ) ≤ 4 * (N : ℝ) / S.card := (le_div_iff₀ hsp).mpr (by linarith)
  have hX : 1 ≤ X := (Real.le_log_iff_exp_le (by positivity)).mpr
    ((by linarith [Real.exp_one_lt_three] : Real.exp 1 ≤ 4).trans hratio)
  by_cases hrich : S.card^3 < N * ∑ x ∈ S, ((Finset.Icc 1 N).filter
      (fun d => x + d ∈ S ∧ x + 2*d ∈ S)).card
  · have hc := cost_mono (by linarith : 0 ≤ a₂) (by linarith : 0 ≤ b₂)
      (by linarith : 0 ≤ X) (le_max_right a₁ a₂) (le_max_right b₁ b₂) le_rfl hX
    obtain ⟨a,d,M,hd,hM,hj,hlen,hinc⟩ := h₂ N S hN hS hfree hs hrich (hc.trans hscale)
    refine ⟨a,d,M,hd,hM,hj,(div_le_div_of_nonneg_left hn.le (Real.exp_pos _) hc).trans hlen, ?_⟩
    simpa only [show (1 + 1/2 : ℝ) = 3/2 by norm_num] using hinc
  · obtain ⟨T, hTS, hsize, hdeg⟩ := prune N S hs (le_of_not_gt hrich)
    have ht : 0 < T.card := by omega
    have htp : (0 : ℝ) < T.card := by exact_mod_cast ht
    have hsizeR : 3 * (S.card : ℝ) ≤ 4 * (T.card : ℝ) := by exact_mod_cast hsize
    have htN : (T.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_card hTS).trans hsN
    have hr : 1 ≤ 2 * (N : ℝ) / T.card := (le_div_iff₀ htp).mpr (by linarith)
    have hratio' : 2 * (N : ℝ) / T.card ≤ 4 * (N : ℝ) / S.card := by
      apply (div_le_div_iff₀ htp hsp).mpr
      nlinarith [mul_le_mul_of_nonneg_left (show (S.card : ℝ) ≤ 2 * T.card by linarith) hn.le]
    have hc := cost_mono (by linarith : 0 ≤ a₁) (by linarith : 0 ≤ b₁)
      (Real.log_nonneg hr) (le_max_left a₁ a₂) (le_max_left b₁ b₂)
      (Real.log_le_log (by positivity) hratio') hX
    have htfree : (T : Set ℕ).IsAPOfLengthFree 4 := fun t htt => hfree t (fun x hx => hTS (htt hx))
    obtain ⟨a,d,M,hd,hM,hj,hlen,hinc⟩ :=
      h₁ N T hN (hTS.trans hS) htfree ht hdeg (hc.trans hscale)
    refine ⟨a,d,M,hd,hM,hj,(div_le_div_of_nonneg_left hn.le (Real.exp_pos _) hc).trans hlen, ?_⟩
    have hsub : ((Finset.Icc 1 M).filter (fun j => a + d*j ∈ T)) ⊆
        ((Finset.Icc 1 M).filter (fun j => a + d*j ∈ S)) := by
      intro j hj'
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj').1, hTS (Finset.mem_filter.mp hj').2⟩
    have hcoef : (1 + 1/2 : ℝ) * S.card ≤ 2 * T.card := by linarith
    calc
      _ = (((1 + 1/2 : ℝ) * S.card) / N) * M := by ring
      _ ≤ ((2 * (T.card : ℝ)) / N) * M := by gcongr
      _ = 2 * ((T.card : ℝ) / N) * M := by ring
      _ ≤ _ := hinc.trans (by exact_mod_cast Finset.card_le_card hsub)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1
