import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4
-- Credit: @perturbedmuffin
-- Halving r k (2M) <= 2 r k M makes the dyadic density antitone; comparing with the block from j to 2j of the
-- convergent series bounds a_m m^(1+eps); dyadic interpolation then absorbs the constant in (log N)^(eps/2).

namespace DyadicInterp

open Filter

/-- The empty set contains no nontrivial progression. -/
theorem empty_free (k : ℕ) : ((∅ : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hap
  have ht' : t = ∅ := by simpa using ht
  subst ht'
  by_contra hk
  exact Set.not_isAPOfLength_empty (zero_lt_one.trans (not_le.mp hk)) hap

/-- Every admissible cardinality for the interval from 1 to N is at most N. -/
theorem bdd (k N : ℕ) : BddAbove {n | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, -, rfl⟩
  simpa using Finset.card_le_card hS

theorem card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  exact le_csSup (bdd k N) ⟨S, hS, hf, rfl⟩

theorem r_le_of_forall {k N B : ℕ}
    (h : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ B) :
    Erdos142.r k N ≤ B := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  refine csSup_le ⟨0, ∅, Finset.empty_subset _, empty_free k, rfl⟩ ?_
  rintro n ⟨S, hS, hf, rfl⟩
  exact h S hS hf

theorem r_mono (k : ℕ) {N M : ℕ} (h : N ≤ M) : Erdos142.r k N ≤ Erdos142.r k M :=
  r_le_of_forall fun _ hS hf => card_le_r (hS.trans (Finset.Icc_subset_Icc_right h)) hf

/-- Dyadic interpolation: a bound on the dyadic grid with a constant gives the bound on all intervals,
the constant being absorbed by half of the extra power of the logarithm. -/
theorem interp (k : ℕ) (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C)
    (hev : ∀ᶠ j : ℕ in atTop,
      (Erdos142.r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)) :
    ∀ᶠ N : ℕ in atTop,
      (Erdos142.r k N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε / 2) := by
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp hev
  have hlarge : ∀ᶠ N : ℕ in atTop, 2 * C ≤ Real.log (N : ℝ) ^ (ε / 2) :=
    ((tendsto_rpow_atTop (half_pos hε)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop (2 * C)
  filter_upwards [eventually_ge_atTop (2 ^ j0), eventually_ge_atTop 3, hlarge] with N hN1 hN3 hNl
  have hNpos : 0 < N := by omega
  obtain ⟨j, hjge, hlt, hle⟩ : ∃ j : ℕ, j0 ≤ j ∧ N < 2 ^ j ∧ 2 ^ j ≤ 2 * N := by
    refine ⟨Nat.log 2 N + 1, ?_, Nat.lt_pow_succ_log_self (by norm_num) N, ?_⟩
    · have h := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hN1
      omega
    · have h := Nat.pow_log_le_self 2 hNpos.ne'
      rw [pow_succ]
      linarith
  have h1 := hj0 j hjge
  have hmono : (Erdos142.r k N : ℝ) ≤ (Erdos142.r k (2 ^ j) : ℝ) := by
    exact_mod_cast r_mono k hlt.le
  have hNr : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hxpos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hjnn : (0 : ℝ) ≤ (j : ℝ) := by positivity
  have hxj : Real.log (N : ℝ) ≤ (j : ℝ) := by
    have h2 : (N : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast hlt
    have h3 := Real.log_lt_log (by linarith) h2
    rw [Real.log_pow] at h3
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hlog2 hjnn]
  have hjpos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le hxpos hxj
  have hpow : Real.log (N : ℝ) ^ (1 + ε) ≤ (j : ℝ) ^ (1 + ε) :=
    Real.rpow_le_rpow hxpos.le hxj (by linarith)
  have hsplit : Real.log (N : ℝ) ^ (1 + ε)
      = Real.log (N : ℝ) ^ (1 + ε / 2) * Real.log (N : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hxpos]
    congr 1
    ring
  have hA : 0 < Real.log (N : ℝ) ^ (1 + ε / 2) := Real.rpow_pos_of_pos hxpos _
  have hX : 0 < Real.log (N : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hxpos _
  have hJ : 0 < (j : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos hjpos _
  have h2j : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by exact_mod_cast hle
  have hr0 : (0 : ℝ) ≤ (Erdos142.r k N : ℝ) := by positivity
  have h1' : (Erdos142.r k (2 ^ j) : ℝ) * (j : ℝ) ^ (1 + ε) ≤ C * (2 : ℝ) ^ j :=
    (le_div_iff₀ hJ).mp h1
  have e1 : (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ (1 + ε) ≤ C * (2 * (N : ℝ)) := by
    calc (Erdos142.r k N : ℝ) * Real.log (N : ℝ) ^ (1 + ε)
        ≤ (Erdos142.r k (2 ^ j) : ℝ) * (j : ℝ) ^ (1 + ε) :=
          mul_le_mul hmono hpow hX.le (by positivity)
      _ ≤ C * (2 : ℝ) ^ j := h1'
      _ ≤ C * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left h2j hC.le
  rw [hsplit] at e1
  rw [le_div_iff₀ hA]
  by_contra hcon
  have hcon' := mul_lt_mul_of_pos_left (not_le.mp hcon) hC
  nlinarith [mul_nonneg (mul_nonneg hr0 hA.le) (sub_nonneg.mpr hNl)]

end DyadicInterp

namespace DyadicInterp

open Filter

/-- A set whose shift by M lies in a progression-free set is progression-free. -/
theorem free_of_shift {S S' : Set ℕ} {l : ℕ∞} (M : ℕ) (hS : S.IsAPOfLengthFree l)
    (h : ∀ x ∈ S', x + M ∈ S) : S'.IsAPOfLengthFree l := by
  intro t ht hap
  refine hS ((fun x => x + M) '' t) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h x (ht hx)
  · obtain ⟨a, d, hc, he⟩ := hap
    refine ⟨a + M, d, ?_, ?_⟩
    · have hinj : Function.Injective (fun x : ℕ => x + M) := fun x y hxy => Nat.add_right_cancel hxy
      have hc' : t.encard = l := hc
      show ((fun x => x + M) '' t).encard = l
      rw [hinj.encard_image, hc']
    · rw [he]
      ext y
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, add_right_comm _ _ _⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, add_right_comm _ _ _⟩

/-- Halving: a progression-free subset of the interval up to 2M splits into two pieces that fit in
the interval up to M, the upper one after a shift. -/
theorem r_double (k M : ℕ) : Erdos142.r k (2 * M) ≤ 2 * Erdos142.r k M := by
  classical
  refine r_le_of_forall fun S hS hf => ?_
  have h1 : (S.filter (fun x => x ≤ M)).card ≤ Erdos142.r k M := by
    apply card_le_r
    · intro x hx
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
    · exact fun t ht hap =>
        hf t (ht.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hap
  have h2 : ((S.filter (fun x => M < x)).image (fun x => x - M)).card ≤ Erdos142.r k M := by
    apply card_le_r
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have hI := Finset.mem_Icc.mp (hS hxS)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · refine free_of_shift M hf ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
      have e : x - M + M = x := by omega
      rw [e]
      exact Finset.mem_coe.mpr hxS
  have h3 : ((S.filter (fun x => M < x)).image (fun x => x - M)).card
      = (S.filter (fun x => M < x)).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' : M < x := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hy' : M < y := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hxy' : x - M = y - M := hxy
    omega
  have h4 : S.card ≤ (S.filter (fun x => x ≤ M)).card + (S.filter (fun x => M < x)).card := by
    calc S.card ≤ ((S.filter (fun x => x ≤ M)) ∪ (S.filter (fun x => M < x))).card := by
          apply Finset.card_le_card
          intro x hx
          rcases le_or_gt x M with h | h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, h⟩)
      _ ≤ _ := Finset.card_union_le _ _
  omega

/-- The dyadic density is antitone. -/
theorem dens_antitone (k : ℕ) :
    Antitone (fun j : ℕ => (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) := by
  apply antitone_nat_of_succ_le
  intro j
  have h : Erdos142.r k (2 ^ (j + 1)) ≤ 2 * Erdos142.r k (2 ^ j) := by
    rw [pow_succ, mul_comm]
    exact r_double k (2 ^ j)
  have h' : (Erdos142.r k (2 ^ (j + 1)) : ℝ) ≤ 2 * (Erdos142.r k (2 ^ j) : ℝ) := by
    exact_mod_cast h
  have hp : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  show (Erdos142.r k (2 ^ (j + 1)) : ℝ) / (2 : ℝ) ^ (j + 1) ≤ (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1))]
  have e : (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j * (2 : ℝ) ^ (j + 1)
      = 2 * (Erdos142.r k (2 ^ j) : ℝ) := by
    rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ hp.ne', mul_comm]
  rw [e]
  exact h'

/-- Olivier type condensation with a weight: for an antitone nonnegative sequence, summability of
j^ε a_j forces a_m m^(1+ε) to stay bounded (by comparing with the block from j to 2j). -/
theorem olivier (a : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) (ha0 : ∀ j, 0 ≤ a j) (hanti : Antitone a)
    (hs : Summable (fun j : ℕ => (j : ℝ) ^ ε * a j)) :
    ∀ᶠ m : ℕ in atTop, a m * (m : ℝ) ^ (1 + ε) ≤ (3 : ℝ) ^ (1 + ε) := by
  obtain ⟨s, hs'⟩ := (summable_iff_vanishing_norm.mp hs) 1 one_pos
  rw [eventually_atTop]
  refine ⟨2 * (s.sup id + 1) + 2, fun m hm => ?_⟩
  obtain ⟨j, hj1, hj2, hj3⟩ : ∃ j : ℕ, s.sup id < j ∧ 2 * j ≤ m ∧ m ≤ 3 * j :=
    ⟨m / 2, by omega, by omega, by omega⟩
  have hdisj : Disjoint (Finset.Ico j (2 * j)) s := by
    rw [Finset.disjoint_left]
    intro i hi his
    have h1 : i ≤ s.sup id := Finset.le_sup (f := id) his
    have h2 := (Finset.mem_Ico.mp hi).1
    omega
  have hsum := hs' (Finset.Ico j (2 * j)) hdisj
  rw [Real.norm_eq_abs] at hsum
  have hsum' : ∑ i ∈ Finset.Ico j (2 * j), (i : ℝ) ^ ε * a i < 1 :=
    lt_of_le_of_lt (le_abs_self _) hsum
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hjε : (0 : ℝ) ≤ (j : ℝ) ^ ε := (Real.rpow_pos_of_pos hjpos _).le
  have hlow : (j : ℝ) * ((j : ℝ) ^ ε * a (2 * j))
      ≤ ∑ i ∈ Finset.Ico j (2 * j), (i : ℝ) ^ ε * a i := by
    have hcard : (Finset.Ico j (2 * j)).card = j := by
      rw [Nat.card_Ico]
      omega
    calc (j : ℝ) * ((j : ℝ) ^ ε * a (2 * j))
        = ∑ _i ∈ Finset.Ico j (2 * j), (j : ℝ) ^ ε * a (2 * j) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Ico j (2 * j), (i : ℝ) ^ ε * a i := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
          have g1 : (j : ℝ) ^ ε ≤ (i : ℝ) ^ ε :=
            Real.rpow_le_rpow hjpos.le (by exact_mod_cast hi1) hε.le
          have g2 : a (2 * j) ≤ a i := hanti hi2.le
          exact mul_le_mul g1 g2 (ha0 _) (Real.rpow_nonneg (Nat.cast_nonneg i) ε)
  have hm3 : (m : ℝ) ≤ 3 * (j : ℝ) := by exact_mod_cast hj3
  have hmpow : (m : ℝ) ^ (1 + ε) ≤ (3 : ℝ) ^ (1 + ε) * ((j : ℝ) * (j : ℝ) ^ ε) := by
    calc (m : ℝ) ^ (1 + ε) ≤ (3 * (j : ℝ)) ^ (1 + ε) :=
          Real.rpow_le_rpow (Nat.cast_nonneg m) hm3 (by linarith)
      _ = (3 : ℝ) ^ (1 + ε) * (j : ℝ) ^ (1 + ε) := Real.mul_rpow (by norm_num) hjpos.le
      _ = (3 : ℝ) ^ (1 + ε) * ((j : ℝ) * (j : ℝ) ^ ε) := by
          rw [Real.rpow_add hjpos, Real.rpow_one]
  have ham : a m ≤ a (2 * j) := hanti hj2
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by norm_num) _
  calc a m * (m : ℝ) ^ (1 + ε)
      ≤ a (2 * j) * ((3 : ℝ) ^ (1 + ε) * ((j : ℝ) * (j : ℝ) ^ ε)) :=
        mul_le_mul ham hmpow (Real.rpow_nonneg (Nat.cast_nonneg m) _) (ha0 _)
    _ = (3 : ℝ) ^ (1 + ε) * ((j : ℝ) * ((j : ℝ) ^ ε * a (2 * j))) := by ring
    _ ≤ (3 : ℝ) ^ (1 + ε) * 1 := mul_le_mul_of_nonneg_left (by linarith) h3pos.le
    _ = (3 : ℝ) ^ (1 + ε) := mul_one _

end DyadicInterp

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4.H1 := by
  intro k ε hε hs
  refine DyadicInterp.interp k ε ((3 : ℝ) ^ (1 + ε)) hε (Real.rpow_pos_of_pos (by norm_num) _) ?_
  have hol := DyadicInterp.olivier (fun j : ℕ => (Erdos142.r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) ε hε
    (fun j => by positivity) (DyadicInterp.dens_antitone k) hs
  filter_upwards [hol, Filter.eventually_gt_atTop 0] with m hm hm0
  have hmpos : (0 : ℝ) < (m : ℝ) ^ (1 + ε) := Real.rpow_pos_of_pos (by exact_mod_cast hm0) _
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hm' : (Erdos142.r k (2 ^ m) : ℝ) / (2 : ℝ) ^ m * (m : ℝ) ^ (1 + ε) ≤ (3 : ℝ) ^ (1 + ε) := hm
  rw [le_div_iff₀ hmpos]
  have h5 := mul_le_mul_of_nonneg_right hm' h2.le
  have e : (Erdos142.r k (2 ^ m) : ℝ) / (2 : ℝ) ^ m * (m : ℝ) ^ (1 + ε) * (2 : ℝ) ^ m
      = (Erdos142.r k (2 ^ m) : ℝ) * (m : ℝ) ^ (1 + ε) := by
    rw [mul_right_comm, div_mul_cancel₀ _ h2.ne']
  rw [e] at h5
  exact h5
