import FormalConjectures.ErdosProblems.«142»

/-!
# Reduction Erdos142.erdos_142.variants.lower.R31

A fresh decomposition of the known logarithmic little-o bound for the extremal
cardinality `r k N`. Unlike the power-saving splits (R1, R5, R8), the reciprocal
and progression splits (R2), the window-mass split (R3), the single dyadic
weighted split (R9) or the residue-class splits (R10, R11), here the real
analytic content is split according to the *parity of the progression length*:
H1 carries the weighted dyadic decay for even lengths k >= 4, H2 the same decay
for odd lengths k >= 3, and H3 is the structural monotonicity in the interval
length. The transfer from powers of two to every length, and the elementary
length-two bound, are proved below.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31

open Asymptotics Erdos142 Filter Real
open scoped Topology

/-- Weighted dyadic densities tend to zero for every even progression length at least four. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 →
    Tendsto (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)

/-- Weighted dyadic densities tend to zero for every odd progression length at least three. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 1 →
    Tendsto (fun j : ℕ => (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)

/-- The extremal cardinality is monotone in the interval length. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → Monotone (r k)

/-- A set free of two-term progressions has at most one element. -/
lemma r_two_le_one (N : ℕ) : r 2 N ≤ 1 := by
  unfold r Set.IsAPOfLengthFree.maxCard
  apply csSup_le
  · refine ⟨0, ∅, by simp, ?_, Finset.card_empty⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by decide) hAP).elim
  · rintro m ⟨S, -, hfree, rfl⟩
    by_contra! hc
    obtain ⟨a, ha, b, hb, hne⟩ := Finset.one_lt_card.mp hc
    have noPair {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : False := by
      have hs : ({x, y} : Set ℕ) ⊆ (S : Set ℕ) :=
        Set.insert_subset_iff.mpr ⟨hx, Set.singleton_subset_iff.mpr hy⟩
      exact (by decide : ¬ (2 : ℕ∞) ≤ 1) (hfree _ hs (Nat.isAPOfLength_pair hxy))
    exact (lt_or_gt_of_ne hne).elim (noPair ha hb) (noPair hb ha)

/-- The elementary two-term case. -/
lemma two_littleO :
    (fun N => (r 2 N : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  have hlog :
      Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hc : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun N : ℕ => N / (N : ℝ).log) := by
    apply isLittleO_of_tendsto'
    · filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
      have hp : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      exact fun h => (div_pos (zero_lt_one.trans hp) (Real.log_pos hp)).ne' h |>.elim
    · simpa only [one_div, inv_div] using hlog
  apply IsBigO.trans_isLittleO _ hc
  apply IsBigO.of_bound 1
  exact Eventually.of_forall fun N => by simpa using (show (r 2 N : ℝ) ≤ 1 by
    exact_mod_cast r_two_le_one N)

/-- Weighted decay on powers of two transfers to the logarithmic scale. -/
lemma littleO_of_powers_of_two (f : ℕ → ℕ) (hmono : Monotone f)
    (hd : Tendsto (fun j : ℕ => (j : ℝ) * ((f (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) atTop (𝓝 0)) :
    (fun N => (f N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) / log (N : ℝ)) := by
  rw [isLittleO_iff]
  intro ε hε
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hconst : 0 < ε / (2 * log 2) := by positivity
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hconst))
  filter_upwards [eventually_ge_atTop (2 ^ J), eventually_gt_atTop (1 : ℕ)] with N hlarge hN
  let m := Nat.log 2 N + 1
  have hm : J ≤ m := (Nat.le_log_of_pow_le (by decide) hlarge).trans (Nat.le_succ _)
  have hdy := (hJ m hm).le
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have hupper : N ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hupperR : (N : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hupper
  have hceil : (2 : ℝ) ^ m ≤ 2 * N := by
    have hfloor := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    dsimp [m]
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast hfloor
  have hfn : (f N : ℝ) ≤ (f (2 ^ m) : ℝ) := by exact_mod_cast hmono hupper
  have hlogN : log (N : ℝ) ≤ (m : ℝ) * log 2 := by
    simpa only [log_pow] using log_le_log hNpos hupperR
  have hpos : 0 < (2 : ℝ) ^ m := by positivity
  have hscale : 0 < 2 * log 2 := by positivity
  change (m : ℝ) * ((f (2 ^ m) : ℝ) / (2 : ℝ) ^ m) ≤ ε / (2 * log 2) at hdy
  rw [← mul_div_assoc] at hdy
  have hproduct := (div_le_div_iff₀ hpos hscale).mp hdy
  have hcap : (f (2 ^ m) : ℝ) * ((m : ℝ) * log 2) ≤ ε * N := by
    nlinarith only [hproduct, mul_le_mul_of_nonneg_left hceil hε.le]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_div_assoc]
  apply (le_div_iff₀ hNlog).mpr
  calc
    (f N : ℝ) * log (N : ℝ) ≤ (f (2 ^ m) : ℝ) * ((m : ℝ) * log 2) := by gcongr
    _ ≤ ε * N := hcap

theorem main : H1 → H2 → H3 → type_of% @Erdos142.erdos_142.variants.lower := by
  intro h1 h2 h3 k hk
  rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk'
  · exact two_littleO
  · have hk3 : 3 ≤ k := by omega
    have hpar : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hpar with hk0 | hk1
    · exact littleO_of_powers_of_two (r k) (h3 k hk3) (h1 k hk3 hk0)
    · exact littleO_of_powers_of_two (r k) (h3 k hk3) (h2 k hk3 hk1)

end OMA.R_Erdos142_erdos_142_variants_lower_R31
