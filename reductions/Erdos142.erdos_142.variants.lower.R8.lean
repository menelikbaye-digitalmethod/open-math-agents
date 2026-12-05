import FormalConjectures.ErdosProblems.«142»

/-!
# Reduction Erdos142.erdos_142.variants.lower.R8

A new split of Erdős problem 142 (lower), distinct from R1 (power saving for k=3 and
separately for each k>=4), R2 (divergent reciprocal blocks) and R3 (dyadic densities).

A non-trivial arithmetic progression of length k+1 has its first k terms a non-trivial
progression of length k. Hence any k-progression-free set is (k+1)-progression-free and
`r (k+1) N <= r k N`: the extremal function is antitone in the progression length. The whole
theorem therefore reduces to the three-term case (Roth, quantitatively Kelley-Meka) plus
this monotonicity, with the degenerate length k=2 settled by an elementary counting bound.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R8

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- The three-term bound: r_3(N) = o(N / log N) (Roth; quantitative form by Kelley-Meka). -/
def H1 : Prop :=
  (fun N : ℕ => (r 3 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / (N : ℝ).log)

/-- Antitonicity of the extremal size in the progression length: for k >= 4,
every k-progression-free set is 3-progression-free, so r_k(N) <= r_3(N). -/
def H2 : Prop :=
  ∀ k N : ℕ, 4 ≤ k → r k N ≤ r 3 N

lemma card_bound_two (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro A hA hAP
    have hEmpty : A = ∅ := Set.subset_empty_iff.mp (by simpa using hA)
    exact (Set.not_isAPOfLength_empty (by decide) (hEmpty ▸ hAP)).elim
  · rintro m ⟨A, _, hA, rfl⟩
    by_contra! hLarge
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hLarge
    have hf (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) : False := by
      have hSub : ({x, y} : Set ℕ) ⊆ (A : Set ℕ) := by
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact hx
        · exact hy
      have hTwo := hA _ hSub (Nat.isAPOfLength_pair hxy)
      exact (by decide : ¬ ((2 : ℕ) : ℕ∞) ≤ 1) hTwo
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hf a b ha hb hlt
    · exact hf b a hb ha hgt

lemma two_littleO :
    (fun N : ℕ => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / (N : ℝ).log) := by
  have hT : Tendsto (fun N : ℕ => log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [hT.eventually (gt_mem_nhds hc), eventually_gt_atTop (1 : ℕ)] with N hN hLarge
  have hOne : 1 < (N : ℝ) := by exact_mod_cast hLarge
  have hPos : 0 < log (N : ℝ) := log_pos hOne
  have hNat : 0 < (N : ℝ) := zero_lt_one.trans hOne
  have hcard : (r 2 N : ℝ) ≤ 1 := by exact_mod_cast card_bound_two N
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  apply hcard.trans
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hPos).mpr
  simpa using ((div_lt_iff₀ hNat).mp hN).le

theorem main : H1 → H2 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro hThree hMono k hk
  by_cases hk2 : k = 2
  · subst k
    exact two_littleO
  by_cases hk3 : k = 3
  · subst k
    exact hThree
  · have hk4 : 4 ≤ k := by omega
    dsimp [H1] at hThree
    rw [isLittleO_iff] at hThree ⊢
    intro c hc
    filter_upwards [hThree (c := c) hc] with N hN
    have hk_le : (r k N : ℝ) ≤ (r 3 N : ℝ) := by
      exact_mod_cast hMono k N hk4
    have hnorm : ‖(r k N : ℝ)‖ ≤ ‖(r 3 N : ℝ)‖ := by
      simpa [Real.norm_of_nonneg (by positivity : 0 ≤ (r k N : ℝ)),
        Real.norm_of_nonneg (by positivity : 0 ≤ (r 3 N : ℝ))] using hk_le
    exact hnorm.trans hN

end OMA.R_Erdos142_erdos_142_variants_lower_R8
