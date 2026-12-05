import OMAStatements.S_arxiv_2412_11062
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Disproof of the Erdős similarity problem in the large (Question 5.5 of arXiv:2412.11062)

For any `p ∈ [0, 1)`, we construct a closed, symmetric set `E ⊆ ℝ` whose Lebesgue measure in
every unit interval `[k, k + 1]` (`k : ℤ`) is at least `p`, yet `E` contains no nontrivial affine
copy `{x + t * 2^(n + 1) | n : ℕ}` (`t ≠ 0`).

The construction builds pairwise separated bounded open sets `U_s ⊆ (R_s, M_s)` (with `3 ≤ R_s`
and `M_s + 3 = R_{s+1}`), each avoiding every affine copy with `1/(s+1) ≤ t ≤ s+1` and
`|x| ≤ s+1` while meeting every unit interval in measure at most `1 - p`. Within each stage `s`,
we use a finite discrete-grid averaging argument (replacing continuous random phase shifts with
uniformly spaced shifts `a / m`) together with the linear elimination identity
`r_i * y_0 - (r_i - 1) * y_i = x`.
-/

namespace ErdosSimilarityLarge

open MeasureTheory Filter Set
open scoped Topology

/-- Distance from a real number `u` to the nearest integer, realized explicitly via `⌊u + 1/2⌋`. -/
noncomputable def distInt (u : ℝ) : ℝ :=
  |u - (⌊u + (1 : ℝ) / 2⌋ : ℝ)|

lemma distInt_nonneg (u : ℝ) : 0 ≤ distInt u :=
  abs_nonneg _

lemma distInt_le_half (u : ℝ) : distInt u ≤ (1 : ℝ) / 2 := by
  unfold distInt
  have h1 : (⌊u + (1 : ℝ) / 2⌋ : ℝ) ≤ u + (1 : ℝ) / 2 := Int.floor_le _
  have h2 : u + (1 : ℝ) / 2 < (⌊u + (1 : ℝ) / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

lemma distInt_le_abs_sub (u : ℝ) (n : ℤ) : distInt u ≤ |u - (n : ℝ)| := by
  set k : ℤ := ⌊u + (1 : ℝ) / 2⌋
  have h1 : (k : ℝ) ≤ u + (1 : ℝ) / 2 := Int.floor_le _
  have h2 : u + (1 : ℝ) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hhalf : distInt u ≤ (1 : ℝ) / 2 := distInt_le_half u
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · have hle : (n : ℝ) ≤ (k : ℝ) - 1 := by exact_mod_cast (Int.le_sub_one_of_lt hlt)
    have hge : (1 : ℝ) / 2 ≤ u - (n : ℝ) := by linarith
    exact hhalf.trans (hge.trans (le_abs_self _))
  · exact le_rfl
  · have hge : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (Int.add_one_le_of_lt hgt)
    have hge' : (1 : ℝ) / 2 ≤ (n : ℝ) - u := by linarith
    have habs : (n : ℝ) - u ≤ |u - (n : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact hhalf.trans (hge'.trans habs)

lemma distInt_add_le (u v : ℝ) : distInt (u + v) ≤ distInt u + distInt v := by
  calc
    distInt (u + v)
        ≤ |(u + v) - (((⌊u + (1 : ℝ) / 2⌋ + ⌊v + (1 : ℝ) / 2⌋ : ℤ) : ℝ))| :=
          distInt_le_abs_sub _ _
    _ = |(u - (⌊u + (1 : ℝ) / 2⌋ : ℝ)) + (v - (⌊v + (1 : ℝ) / 2⌋ : ℝ))| := by
          push_cast; ring_nf
    _ ≤ |u - (⌊u + (1 : ℝ) / 2⌋ : ℝ)| + |v - (⌊v + (1 : ℝ) / 2⌋ : ℝ)| :=
          abs_add_le _ _
    _ = distInt u + distInt v := rfl

lemma distInt_neg (u : ℝ) : distInt (-u) = distInt u := by
  have hle : ∀ w : ℝ, distInt (-w) ≤ distInt w := fun w => by
    calc
      distInt (-w) ≤ |-w - (((-⌊w + (1 : ℝ) / 2⌋ : ℤ) : ℝ))| := distInt_le_abs_sub _ _
      _ = |-(w - (⌊w + (1 : ℝ) / 2⌋ : ℝ))| := by push_cast; ring_nf
      _ = distInt w := abs_neg _
  exact le_antisymm (hle u) (by simpa using hle (-u))

lemma distInt_sub_le (u v : ℝ) : distInt (u - v) ≤ distInt u + distInt v := by
  rw [sub_eq_add_neg]
  exact (distInt_add_le u (-v)).trans (by rw [distInt_neg])

lemma abs_distInt_sub_le (u v : ℝ) : |distInt u - distInt v| ≤ |u - v| := by
  have h0 : distInt (u - v) ≤ |u - v| := by
    simpa using distInt_le_abs_sub (u - v) 0
  have h1 : distInt u - distInt v ≤ |u - v| := by
    have := distInt_add_le v (u - v)
    rw [add_sub_cancel] at this
    linarith
  have h2 : distInt v - distInt u ≤ |u - v| := by
    have := distInt_add_le u (v - u)
    rw [add_sub_cancel] at this
    have hsym : distInt (v - u) = distInt (u - v) := by
      rw [← neg_sub u v, distInt_neg]
    linarith
  rw [abs_le]
  exact ⟨by linarith, h1⟩

lemma continuous_distInt : Continuous distInt := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact (abs_distInt_sub_le y x).trans_lt hy

/-- Every real number lies within `< 1/m` modulo `1` of some grid point `a / m` (`a : Fin m`). -/
lemma exists_fin_distInt_lt (m : ℕ) (hm : 0 < m) (z : ℝ) :
    ∃ a : Fin m, distInt (z - (a : ℝ) / (m : ℝ)) < (1 : ℝ) / (m : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  set q : ℤ := ⌊(m : ℝ) * z⌋
  set r : ℤ := q % (m : ℤ)
  set k : ℤ := q / (m : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg q hmZ.ne'
  have hrlt : r < (m : ℤ) := Int.emod_lt_of_pos q hmZ
  have ha_lt : r.toNat < m := by omega
  refine ⟨⟨r.toNat, ha_lt⟩, ?_⟩
  have hr_eq : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  have hdiv : (m : ℤ) * k + r = q := by
    have := Int.emod_add_mul_ediv q (m : ℤ)
    linarith
  have hq_real : (q : ℝ) = (m : ℝ) * (k : ℝ) + ((r.toNat : ℕ) : ℝ) := by
    have : (q : ℤ) = (m : ℤ) * k + ((r.toNat : ℕ) : ℤ) := by rw [hr_eq]; exact hdiv.symm
    exact_mod_cast this
  have hfl1 : (q : ℝ) ≤ (m : ℝ) * z := Int.floor_le _
  have hfl2 : (m : ℝ) * z < (q : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_nonneg : 0 ≤ z - ((r.toNat : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) := by
    have : (0 : ℝ) ≤ ((m : ℝ) * z - (q : ℝ)) / (m : ℝ) := div_nonneg (by linarith) hmR.le
    have heq : ((m : ℝ) * z - (q : ℝ)) / (m : ℝ) =
        z - ((r.toNat : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) := by
      rw [hq_real]
      field_simp [hmR.ne']
      ring
    linarith
  have hdiff_lt : z - ((r.toNat : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) < (1 : ℝ) / (m : ℝ) := by
    have : ((m : ℝ) * z - (q : ℝ)) / (m : ℝ) < (1 : ℝ) / (m : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hmR
    have heq : ((m : ℝ) * z - (q : ℝ)) / (m : ℝ) =
        z - ((r.toNat : ℕ) : ℝ) / (m : ℝ) - (k : ℝ) := by
      rw [hq_real]
      field_simp [hmR.ne']
      ring
    linarith
  have habs : |z - ((r.toNat : ℕ) : ℝ) / (m : ℝ) - (k : ℝ)| < (1 : ℝ) / (m : ℝ) := by
    rw [abs_of_nonneg hdiff_nonneg]
    exact hdiff_lt
  exact (distInt_le_abs_sub _ k).trans_lt habs

/-- The bad set `U_0(θ)` in the discrete-grid averaging step. -/
def badSet {k : ℕ} (I0 : Set ℝ) (L : ℝ) (r : Fin k → ℝ) (m J : ℕ) (θ : Fin k → Fin m) : Set ℝ :=
  ⋃ j : Fin J,
    I0 ∩ ⋂ i : Fin k,
      {y : ℝ | (1 : ℝ) / (m : ℝ) <
        distInt (L * r i * y - ((θ i : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ))}

lemma isOpen_badSet {k : ℕ} {I0 : Set ℝ} (hI0 : IsOpen I0)
    (L : ℝ) (r : Fin k → ℝ) (m J : ℕ) (θ : Fin k → Fin m) :
    IsOpen (badSet I0 L r m J θ) := by
  refine isOpen_iUnion fun j => hI0.inter (isOpen_iInter_of_finite fun i => ?_)
  refine isOpen_lt continuous_const ?_
  refine continuous_distInt.comp ?_
  exact (((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const)

/-- Finite discrete-grid averaging: there exists a grid phase vector `θ : Fin k → Fin m`
making `volume (badSet I0 L r m J θ)` strictly smaller than `δ / 4`. -/
lemma exists_grid_theta_small_volume {k m J : ℕ} (hm : 0 < m)
    {a b L δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (r : Fin k → ℝ)
    (hsmall : (J : ℝ) * (((m - 1 : ℕ) : ℝ) ^ k) * (b - a) < ((m : ℝ) ^ k) * (δ / 4)) :
    ∃ θ : Fin k → Fin m, volume (badSet (Set.Ioo a b) L r m J θ) < ENNReal.ofReal (δ / 4) := by
  classical
  set I0 : Set ℝ := Set.Ioo a b
  have hI0_open : IsOpen I0 := isOpen_Ioo
  have hI0_meas : MeasurableSet I0 := hI0_open.measurableSet
  set S : Fin J → (Fin k → Fin m) → Set ℝ := fun j θ =>
    I0 ∩ ⋂ i : Fin k,
      {y : ℝ | (1 : ℝ) / (m : ℝ) <
        distInt (L * r i * y - ((θ i : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ))}
  have hS_open : ∀ j θ, IsOpen (S j θ) := fun j θ => by
    refine hI0_open.inter (isOpen_iInter_of_finite fun i => ?_)
    refine isOpen_lt continuous_const (continuous_distInt.comp ?_)
    exact (((continuous_const.mul continuous_id).sub continuous_const).sub continuous_const)
  have hS_meas : ∀ j θ, MeasurableSet (S j θ) := fun j θ => (hS_open j θ).measurableSet
  -- For each fixed `j`, bound `∑ θ, volume (S j θ)` by `(m - 1)^k * volume I0`.
  have hsum_j : ∀ j : Fin J,
      ∑ θ : Fin k → Fin m, volume (S j θ) ≤ (((m - 1) ^ k : ℕ) : ENNReal) * volume I0 := by
    intro j
    have hrewrite : ∀ θ : Fin k → Fin m,
        volume (S j θ) = ∫⁻ y, (S j θ).indicator (1 : ℝ → ENNReal) y ∂volume := fun θ =>
      (lintegral_indicator_one (hS_meas j θ)).symm
    simp_rw [hrewrite]
    rw [← lintegral_finsetSum (s := (Finset.univ : Finset (Fin k → Fin m)))
      (f := fun θ y => (S j θ).indicator (1 : ℝ → ENNReal) y)
      (fun θ _ => measurable_const.indicator (hS_meas j θ))]
    have hpt : ∀ y : ℝ,
        ∑ θ : Fin k → Fin m, (S j θ).indicator (1 : ℝ → ENNReal) y ≤
          I0.indicator (fun _ => (((m - 1) ^ k : ℕ) : ENNReal)) y := by
      intro y
      by_cases hy : y ∈ I0
      · rw [Set.indicator_of_mem hy]
        let P : Fin k → Fin m → Prop := fun i c =>
          (1 : ℝ) / (m : ℝ) <
            distInt (L * r i * y - ((c : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ))
        have hmem_iff : ∀ θ : Fin k → Fin m, y ∈ S j θ ↔ ∀ i : Fin k, P i (θ i) := by
          intro θ
          simp only [S, P, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, hy, true_and]
        have hsum_eq :
            ∑ θ : Fin k → Fin m, (S j θ).indicator (1 : ℝ → ENNReal) y =
              ((Finset.univ.filter (fun θ : Fin k → Fin m => ∀ i : Fin k, P i (θ i))).card :
                ENNReal) := by
          calc
            ∑ θ : Fin k → Fin m, (S j θ).indicator (1 : ℝ → ENNReal) y
                = ∑ θ : Fin k → Fin m, if ∀ i : Fin k, P i (θ i) then (1 : ENNReal) else 0 := by
                  refine Finset.sum_congr rfl fun θ _ => ?_
                  by_cases hθ : y ∈ S j θ
                  · rw [Set.indicator_of_mem hθ, Pi.one_apply, if_pos ((hmem_iff θ).mp hθ)]
                  · rw [Set.indicator_of_notMem hθ, if_neg (mt (hmem_iff θ).mpr hθ)]
            _ = ((Finset.univ.filter (fun θ : Fin k → Fin m => ∀ i : Fin k, P i (θ i))).card :
                  ENNReal) := by
                  simp [Finset.sum_boole]
        rw [hsum_eq]
        have hfilter_eq :
            Finset.univ.filter (fun θ : Fin k → Fin m => ∀ i : Fin k, P i (θ i)) =
              Fintype.piFinset (fun i : Fin k => Finset.univ.filter (fun c : Fin m => P i c)) := by
          ext θ
          simp [Fintype.mem_piFinset]
        rw [hfilter_eq, Fintype.card_piFinset]
        have hcard_i : ∀ i : Fin k, (Finset.univ.filter (fun c : Fin m => P i c)).card ≤ m - 1 := by
          intro i
          obtain ⟨c0, hc0⟩ := exists_fin_distInt_lt m hm (L * r i * y - ((j : ℕ) : ℝ) / (J : ℝ))
          have hnot : ¬ P i c0 := by
            intro hP
            dsimp only [P] at hP
            have heq :
                L * r i * y - ((c0 : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ) =
                  L * r i * y - ((j : ℕ) : ℝ) / (J : ℝ) - ((c0 : ℕ) : ℝ) / (m : ℝ) := by ring
            rw [heq] at hP
            exact lt_asymm hc0 hP
          have hsub : Finset.univ.filter (fun c : Fin m => P i c) ⊆ Finset.univ.erase c0 := by
            intro c hc
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ c⟩
            intro hcc0
            subst hcc0
            exact hnot (Finset.mem_filter.mp hc).2
          calc
            (Finset.univ.filter (fun c : Fin m => P i c)).card
                ≤ (Finset.univ.erase c0).card := Finset.card_le_card hsub
            _ = m - 1 := by simp [Finset.card_erase_of_mem]
        have hprod_le :
            (∏ i : Fin k, (Finset.univ.filter (fun c : Fin m => P i c)).card) ≤ (m - 1) ^ k := by
          calc
            ∏ i : Fin k, (Finset.univ.filter (fun c : Fin m => P i c)).card
                ≤ ∏ _i : Fin k, (m - 1) := Finset.prod_le_prod' fun i _ => hcard_i i
            _ = (m - 1) ^ k := by simp
        exact_mod_cast hprod_le
      · rw [Set.indicator_of_notMem hy]
        have hzero : ∀ θ : Fin k → Fin m, (S j θ).indicator (1 : ℝ → ENNReal) y = 0 := fun θ =>
          Set.indicator_of_notMem (fun h => hy h.1) _
        simp [hzero]
    calc
      ∫⁻ y, ∑ θ : Fin k → Fin m, (S j θ).indicator (1 : ℝ → ENNReal) y ∂volume
          ≤ ∫⁻ y, I0.indicator (fun _ => (((m - 1) ^ k : ℕ) : ENNReal)) y ∂volume :=
            lintegral_mono hpt
      _ = (((m - 1) ^ k : ℕ) : ENNReal) * volume I0 :=
            lintegral_indicator_const hI0_meas _
  -- Sum over all `θ` and swap sums over `θ` and `j`.
  have hsum_total :
      ∑ θ : Fin k → Fin m, volume (badSet I0 L r m J θ) ≤
        (J : ENNReal) * (((m - 1) ^ k : ℕ) : ENNReal) * volume I0 := by
    calc
      ∑ θ : Fin k → Fin m, volume (badSet I0 L r m J θ)
          ≤ ∑ θ : Fin k → Fin m, ∑ j : Fin J, volume (S j θ) := by
            refine Finset.sum_le_sum fun θ _ => ?_
            exact measure_iUnion_fintype_le volume (fun j => S j θ)
      _ = ∑ j : Fin J, ∑ θ : Fin k → Fin m, volume (S j θ) := Finset.sum_comm
      _ ≤ ∑ _j : Fin J, (((m - 1) ^ k : ℕ) : ENNReal) * volume I0 :=
            Finset.sum_le_sum fun j _ => hsum_j j
      _ = (J : ENNReal) * (((m - 1) ^ k : ℕ) : ENNReal) * volume I0 := by
            simp [mul_assoc]
  -- Compare with `m^k * ENNReal.ofReal (δ / 4)`.
  have hstrict :
      (J : ENNReal) * (((m - 1) ^ k : ℕ) : ENNReal) * volume I0 <
        ((m ^ k : ℕ) : ENNReal) * ENNReal.ofReal (δ / 4) := by
    have hvolI0 : volume I0 = ENNReal.ofReal (b - a) := Real.volume_Ioo
    rw [hvolI0]
    have h1 :
        (J : ENNReal) * (((m - 1) ^ k : ℕ) : ENNReal) * ENNReal.ofReal (b - a) =
          ENNReal.ofReal ((J : ℝ) * (((m - 1 : ℕ) : ℝ) ^ k) * (b - a)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp [ENNReal.ofReal_natCast]
    have h2 :
        ((m ^ k : ℕ) : ENNReal) * ENNReal.ofReal (δ / 4) =
          ENNReal.ofReal (((m : ℝ) ^ k) * (δ / 4)) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      simp [ENNReal.ofReal_natCast]
    rw [h1, h2]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsmall
  -- Pigeonhole: not every `θ` can have volume `≥ ENNReal.ofReal (δ / 4)`.
  by_contra! hall
  have hge :
      ((m ^ k : ℕ) : ENNReal) * ENNReal.ofReal (δ / 4) ≤
        ∑ θ : Fin k → Fin m, volume (badSet I0 L r m J θ) := by
    calc
      ((m ^ k : ℕ) : ENNReal) * ENNReal.ofReal (δ / 4)
          = ∑ _θ : Fin k → Fin m, ENNReal.ofReal (δ / 4) := by
            simp [Fintype.card_fin]
      _ ≤ ∑ θ : Fin k → Fin m, volume (badSet I0 L r m J θ) :=
            Finset.sum_le_sum fun θ _ => hall θ
  exact (hge.trans hsum_total).not_gt hstrict

/-- Measure bound on a single periodic open strip `{y | distInt (α * y - φ) < 2 * h}`
intersected with any unit interval `[z, z + 1]`. -/
lemma volume_strip_inter_unit (α φ h z : ℝ) (hα : 4 ≤ α) (hh0 : 0 < h) (hh1 : 2 * h < 1) :
    volume ({y : ℝ | distInt (α * y - φ) < 2 * h} ∩ Set.Icc z (z + 1)) ≤
      ENNReal.ofReal (8 * h) := by
  have hα0 : 0 < α := by linarith
  set qLo : ℤ := ⌊α * z - φ⌋ - 1
  set qHi : ℤ := ⌊α * z - φ + α⌋ + 1
  have hqle : qLo ≤ qHi := by
    have : ⌊α * z - φ⌋ ≤ ⌊α * z - φ + α⌋ := Int.floor_mono (by linarith)
    omega
  have hsub :
      {y : ℝ | distInt (α * y - φ) < 2 * h} ∩ Set.Icc z (z + 1) ⊆
        ⋃ q ∈ Finset.Icc qLo qHi,
          Set.Ioo (((q : ℝ) + φ - 2 * h) / α) (((q : ℝ) + φ + 2 * h) / α) := by
    intro y ⟨hyDist, hyz1, hyz2⟩
    set q : ℤ := ⌊α * y - φ + (1 : ℝ) / 2⌋
    have habs : |α * y - φ - (q : ℝ)| < 2 * h := hyDist
    rw [abs_lt] at habs
    have hq_gt : (qLo : ℝ) < (q : ℝ) := by
      have hfl : (⌊α * z - φ⌋ : ℝ) ≤ α * z - φ := Int.floor_le _
      have hmul : α * z ≤ α * y := mul_le_mul_of_nonneg_left hyz1 hα0.le
      have hcast : (qLo : ℝ) = (⌊α * z - φ⌋ : ℝ) - 1 := by simp [qLo]
      linarith
    have hq_lt : (q : ℝ) < (qHi : ℝ) + 1 := by
      have hfl : α * z - φ + α < (⌊α * z - φ + α⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : α * y ≤ α * (z + 1) := mul_le_mul_of_nonneg_left hyz2 hα0.le
      have hcast : (qHi : ℝ) = (⌊α * z - φ + α⌋ : ℝ) + 1 := by simp [qHi]
      linarith
    have hq_mem : q ∈ Finset.Icc qLo qHi := by
      rw [Finset.mem_Icc]
      constructor
      · exact_mod_cast hq_gt.le
      · have : q < qHi + 1 := by exact_mod_cast hq_lt
        omega
    refine Set.mem_iUnion₂.mpr ⟨q, hq_mem, ?_⟩
    rw [Set.mem_Ioo, div_lt_iff₀ hα0, lt_div_iff₀ hα0]
    constructor <;> linarith
  have hcard_real : ((Finset.Icc qLo qHi).card : ℝ) ≤ α + 4 := by
    have hcardZ : ((Finset.Icc qLo qHi).card : ℤ) = qHi + 1 - qLo := by
      rw [Int.card_Icc]
      exact Int.toNat_of_nonneg (by omega)
    have hcardR : ((Finset.Icc qLo qHi).card : ℝ) = (qHi : ℝ) + 1 - (qLo : ℝ) := by
      exact_mod_cast hcardZ
    rw [hcardR]
    have h1 : (⌊α * z - φ + α⌋ : ℝ) ≤ α * z - φ + α := Int.floor_le _
    have h2 : α * z - φ < (⌊α * z - φ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo : (qLo : ℝ) = (⌊α * z - φ⌋ : ℝ) - 1 := by simp [qLo]
    have hhi : (qHi : ℝ) = (⌊α * z - φ + α⌋ : ℝ) + 1 := by simp [qHi]
    linarith
  have hlen : ∀ q : ℤ,
      volume (Set.Ioo (((q : ℝ) + φ - 2 * h) / α) (((q : ℝ) + φ + 2 * h) / α)) =
        ENNReal.ofReal (4 * h / α) := fun q => by
    rw [Real.volume_Ioo]
    congr 1
    field_simp [hα0.ne']
    ring
  calc
    volume ({y : ℝ | distInt (α * y - φ) < 2 * h} ∩ Set.Icc z (z + 1))
        ≤ volume (⋃ q ∈ Finset.Icc qLo qHi,
            Set.Ioo (((q : ℝ) + φ - 2 * h) / α) (((q : ℝ) + φ + 2 * h) / α)) :=
          measure_mono hsub
    _ ≤ ∑ q ∈ Finset.Icc qLo qHi,
          volume (Set.Ioo (((q : ℝ) + φ - 2 * h) / α) (((q : ℝ) + φ + 2 * h) / α)) :=
          measure_biUnion_finset_le _ _
    _ = ((Finset.Icc qLo qHi).card : ENNReal) * ENNReal.ofReal (4 * h / α) := by
          simp [hlen]
    _ = ENNReal.ofReal (((Finset.Icc qLo qHi).card : ℝ) * (4 * h / α)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (8 * h) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : ((Finset.Icc qLo qHi).card : ℝ) * (4 * h / α) ≤ (α + 4) * (4 * h / α) :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
          have h2 : (α + 4) * (4 * h / α) = 4 * h + 16 * h / α := by
            field_simp [hα0.ne']
            ring
          have h3 : 16 * h / α ≤ 4 * h := by
            rw [div_le_iff₀ hα0]
            have h4h : 0 ≤ 4 * h := by positivity
            have hmul : 4 * h * 4 ≤ 4 * h * α := mul_le_mul_of_nonneg_left hα h4h
            linarith
          linarith

/-- Helper: `2^(n+1)` exceeds any prescribed real bound `B`. -/
lemma exists_pow_two_gt (B : ℝ) : ∃ n : ℕ, B < (2 : ℝ) ^ (n + 1) := by
  set N : ℕ := Nat.ceil (max B 0) + 1
  refine ⟨N, ?_⟩
  have h1 : B ≤ (N : ℝ) := by
    have hle : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
    have hB : B ≤ max B 0 := le_max_left _ _
    have : (Nat.ceil (max B 0) : ℝ) ≤ (N : ℝ) := by simp [N]
    linarith
  have h2 : (N : ℝ) < (2 : ℝ) ^ N := by
    have : N < 2 ^ N := Nat.lt_two_pow_self
    exact_mod_cast this
  have h3 : (2 : ℝ) ^ N < (2 : ℝ) ^ (N + 1) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [pow_succ (2 : ℝ) N]
    linarith
  linarith

/-- A single stage covering all affine copies with `1/(s+1) ≤ t ≤ s+1` and `|x| ≤ s+1`. -/
structure Stage (δ : ℝ) (s : ℕ) (R : ℝ) where
  M : ℝ
  U : Set ℝ
  hRM : R < M
  hOpen : IsOpen U
  hSub : U ⊆ Set.Ioo R M
  hVol : ∀ z : ℝ, volume (U ∩ Set.Icc z (z + 1)) ≤ ENNReal.ofReal δ
  hHit : ∀ x t : ℝ, (1 : ℝ) / ((s : ℝ) + 1) ≤ t → t ≤ (s : ℝ) + 1 → |x| ≤ (s : ℝ) + 1 →
    ∃ n : ℕ, x + t * (2 : ℝ) ^ (n + 1) ∈ U

/-- Local lemma: for every `δ > 0`, `s : ℕ`, and `R ≥ 3`, there exists a valid `Stage δ s R`. -/
lemma exists_stage {δ : ℝ} (hδ : 0 < δ) (s : ℕ) (R : ℝ) (_hR : 3 ≤ R) :
    Nonempty (Stage δ s R) := by
  set c : ℝ := (1 : ℝ) / ((s : ℝ) + 1)
  set C : ℝ := (s : ℝ) + 1
  set T : ℝ := (s : ℝ) + 1
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hc0 : 0 < c := by positivity
  have hC0 : 0 < C := by positivity
  have hcC : c ≤ C := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hs1]
  -- Choose grid resolution `m` so `8 / m < δ` and `2 / m < 1`, and set `J = m + 1`.
  set m : ℕ := Nat.ceil (16 / δ) + 3
  have hm_pos : 0 < m := by omega
  have hm_ge3 : (3 : ℝ) ≤ (m : ℝ) := by
    have : 3 ≤ m := by omega
    exact_mod_cast this
  have hm_gt : 16 / δ < (m : ℝ) := by
    have hceil : 16 / δ ≤ (Nat.ceil (16 / δ) : ℝ) := Nat.le_ceil _
    have : (m : ℝ) = (Nat.ceil (16 / δ) : ℝ) + 3 := by simp [m]
    linarith
  set h : ℝ := (1 : ℝ) / (m : ℝ)
  have hh0 : 0 < h := by positivity
  have hh_bound : 8 * h < δ := by
    have hmul : 16 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm_gt
    have : 8 * h = 8 / (m : ℝ) := by dsimp [h]; ring
    rw [this, div_lt_iff₀ (by positivity)]
    linarith
  have hh_small : 2 * h < 1 := by
    have : 2 * h = 2 / (m : ℝ) := by dsimp [h]; ring
    rw [this, div_lt_one (by positivity)]
    linarith
  set J : ℕ := m + 1
  have hJ_pos : 0 < J := by omega
  have hJ_lt_h : (1 : ℝ) / (J : ℝ) < h := by
    have : (m : ℝ) < (J : ℝ) := by simp [J]
    exact one_div_lt_one_div_of_lt (by positivity) this
  -- Choose `n0` so `I(n0) ⊆ (R, ∞)`.
  obtain ⟨n0, hn0⟩ := exists_pow_two_gt ((R + T + 1) / c)
  have hn0_gt : R < c * (2 : ℝ) ^ (n0 + 1) - T - 1 := by
    have : R + T + 1 < c * (2 : ℝ) ^ (n0 + 1) := by
      have := (div_lt_iff₀ hc0).mp hn0
      linarith
    linarith
  set a0 : ℝ := (2 : ℝ) ^ (n0 + 1)
  have ha0_pos : 0 < a0 := by positivity
  set lo0 : ℝ := c * a0 - T - 1
  set hi0 : ℝ := C * a0 + T + 1
  have hlo0_lt_hi0 : lo0 < hi0 := by
    have : c * a0 ≤ C * a0 := mul_le_mul_of_nonneg_right hcC ha0_pos.le
    linarith
  -- Choose `k ≥ 1` so that `J * ((m - 1) / m)^k * (hi0 - lo0) < δ / 4`.
  have hratio_nonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by positivity
  have hratio_lt1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    have : m - 1 < m := by omega
    exact_mod_cast this
  have htend : Tendsto (fun k : ℕ => (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt1
  have htarget_pos : 0 < (δ / 4) / ((J : ℝ) * (hi0 - lo0)) := by
    have hlen : 0 < hi0 - lo0 := sub_pos.mpr hlo0_lt_hi0
    have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
    positivity
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) _ htarget_pos
  set k : ℕ := max K 1
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)
  have hpow_lt : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ k < (δ / 4) / ((J : ℝ) * (hi0 - lo0)) := by
    have := hK k (le_max_left K 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hratio_nonneg k)] at this
    exact this
  have hsmall_k : (J : ℝ) * (((m - 1 : ℕ) : ℝ) ^ k) * (hi0 - lo0) < ((m : ℝ) ^ k) * (δ / 4) := by
    have hJR : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ_pos
    have hlen : 0 < hi0 - lo0 := sub_pos.mpr hlo0_lt_hi0
    have hm_pow : (0 : ℝ) < (m : ℝ) ^ k := by positivity
    have h1 : (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ k * ((J : ℝ) * (hi0 - lo0)) < δ / 4 :=
      (lt_div_iff₀ (mul_pos hJR hlen)).mp hpow_lt
    rw [div_pow] at h1
    have h2 : (((m - 1 : ℕ) : ℝ) ^ k) * ((J : ℝ) * (hi0 - lo0)) / ((m : ℝ) ^ k) < δ / 4 := by
      simpa [div_mul_eq_mul_div] using h1
    have h3 := (div_lt_iff₀ hm_pow).mp h2
    linarith
  -- Construct strictly increasing indices `idx 0 = n0, idx 1, ..., idx k` with `I(idx j)` separated by > 2.
  have hnext : ∀ n : ℕ, ∃ n' : ℕ,
      n < n' ∧ C * (2 : ℝ) ^ (n + 1) + T + 1 + 2 < c * (2 : ℝ) ^ (n' + 1) - T - 1 := by
    intro n
    obtain ⟨n1, hn1⟩ := exists_pow_two_gt ((C * (2 : ℝ) ^ (n + 1) + 2 * T + 4) / c)
    refine ⟨max (n + 1) n1, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), ?_⟩
    have hpow_le : (2 : ℝ) ^ (n1 + 1) ≤ (2 : ℝ) ^ (max (n + 1) n1 + 1) := by
      exact pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (le_max_right _ _) 1)
    have h1 : C * (2 : ℝ) ^ (n + 1) + 2 * T + 4 < c * (2 : ℝ) ^ (n1 + 1) := by
      have := (div_lt_iff₀ hc0).mp hn1
      linarith
    have h2 : c * (2 : ℝ) ^ (n1 + 1) ≤ c * (2 : ℝ) ^ (max (n + 1) n1 + 1) :=
      mul_le_mul_of_nonneg_left hpow_le hc0.le
    linarith
  let idx : ℕ → ℕ := Nat.rec n0 (fun _ prev => Classical.choose (hnext prev))
  have hidx_zero : idx 0 = n0 := rfl
  have hidx_step : ∀ j : ℕ,
      idx j < idx (j + 1) ∧
        C * (2 : ℝ) ^ (idx j + 1) + T + 1 + 2 < c * (2 : ℝ) ^ (idx (j + 1) + 1) - T - 1 :=
    fun j => Classical.choose_spec (hnext (idx j))
  have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun j => (hidx_step j).1
  have hidx_sep : ∀ {i j : ℕ}, i < j →
      C * (2 : ℝ) ^ (idx i + 1) + T + 1 + 2 < c * (2 : ℝ) ^ (idx j + 1) - T - 1 := by
    intro i j hij
    have hle : i + 1 ≤ j := hij
    have hmono : idx (i + 1) ≤ idx j := hidx_strict.monotone hle
    have hpow : (2 : ℝ) ^ (idx (i + 1) + 1) ≤ (2 : ℝ) ^ (idx j + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hmono 1)
    have hmul : c * (2 : ℝ) ^ (idx (i + 1) + 1) ≤ c * (2 : ℝ) ^ (idx j + 1) :=
      mul_le_mul_of_nonneg_left hpow hc0.le
    linarith [(hidx_step i).2]
  -- Define `r_i` for `i : Fin k`, corresponding to `idx (i + 1)`.
  let aval : ℕ → ℝ := fun j => (2 : ℝ) ^ (idx j + 1)
  have haval_pos : ∀ j : ℕ, 0 < aval j := fun j => by positivity
  have haval_strict : StrictMono aval := fun i j hij =>
    pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right (hidx_strict hij) 1)
  let r : Fin k → ℝ := fun i => aval (i.val + 1) / (aval (i.val + 1) - aval 0)
  have hr_sub_one : ∀ i : Fin k, r i - 1 = aval 0 / (aval (i.val + 1) - aval 0) := by
    intro i
    have hden : 0 < aval (i.val + 1) - aval 0 :=
      sub_pos.mpr (haval_strict (Nat.succ_pos i.val))
    dsimp [r]
    field_simp [hden.ne']
    ring
  have hr_sub_pos : ∀ i : Fin k, 0 < r i - 1 := by
    intro i
    rw [hr_sub_one i]
    have hden : 0 < aval (i.val + 1) - aval 0 :=
      sub_pos.mpr (haval_strict (Nat.succ_pos i.val))
    exact div_pos (haval_pos 0) hden
  -- Pick `L > 0` so `L * (r i - 1) ≥ 4` for all `i : Fin k`.
  have hlast_pos : 0 < aval k - aval 0 := sub_pos.mpr (haval_strict hk_pos)
  set L : ℝ := 4 * (aval k - aval 0) / aval 0
  have hL_pos : 0 < L := by
    have := haval_pos 0
    positivity
  have hL_ge4 : ∀ i : Fin k, 4 ≤ L * (r i - 1) := by
    intro i
    rw [hr_sub_one i]
    have hden_pos : 0 < aval (i.val + 1) - aval 0 :=
      sub_pos.mpr (haval_strict (Nat.succ_pos i.val))
    have hden_le : aval (i.val + 1) - aval 0 ≤ aval k - aval 0 := by
      have : aval (i.val + 1) ≤ aval k := haval_strict.monotone i.isLt
      linarith
    have hcalc : L * (aval 0 / (aval (i.val + 1) - aval 0)) =
        4 * ((aval k - aval 0) / (aval (i.val + 1) - aval 0)) := by
      dsimp [L]
      have h0 : aval 0 ≠ 0 := (haval_pos 0).ne'
      field_simp [h0, hden_pos.ne']
    rw [hcalc]
    have hge1 : 1 ≤ (aval k - aval 0) / (aval (i.val + 1) - aval 0) :=
      (one_le_div hden_pos).mpr hden_le
    linarith
  -- Choose `θ : Fin k → Fin m` via discrete-grid averaging.
  obtain ⟨θ, hθ⟩ := exists_grid_theta_small_volume (L := L) hm_pos hlo0_lt_hi0.le hδ r hsmall_k
  -- Define `I j`, `U0`, `Ui`, `U`, and upper bound `M`.
  let I : ℕ → Set ℝ := fun j => Set.Ioo (c * aval j - T - 1) (C * aval j + T + 1)
  have ha0_eq : aval 0 = a0 := rfl
  have hI0_eq : I 0 = Set.Ioo lo0 hi0 := rfl
  let U0 : Set ℝ := badSet (I 0) L r m J θ
  let Ui : Fin k → Set ℝ := fun i =>
    I (i.val + 1) ∩ {y : ℝ | distInt (L * (r i - 1) * y - ((θ i : ℕ) : ℝ) / (m : ℝ)) < 2 * h}
  let U : Set ℝ := U0 ∪ ⋃ i : Fin k, Ui i
  set M : ℝ := C * aval k + T + 1
  have hRM : R < M := by
    have h1 : lo0 < hi0 := hlo0_lt_hi0
    have h2 : aval 0 ≤ aval k := haval_strict.monotone (Nat.zero_le k)
    have h3 : C * aval 0 ≤ C * aval k := mul_le_mul_of_nonneg_left h2 hC0.le
    rw [ha0_eq] at h3
    linarith [hn0_gt]
  have hU_open : IsOpen U := by
    refine (isOpen_badSet isOpen_Ioo L r m J θ).union (isOpen_iUnion fun i => ?_)
    refine isOpen_Ioo.inter (isOpen_lt (continuous_distInt.comp ?_) continuous_const)
    exact (continuous_const.mul continuous_id).sub continuous_const
  have hI_sub : ∀ j ≤ k, I j ⊆ Set.Ioo R M := by
    intro j hj y ⟨hy1, hy2⟩
    have h1 : aval 0 ≤ aval j := haval_strict.monotone (Nat.zero_le j)
    have h2 : aval j ≤ aval k := haval_strict.monotone hj
    have hlo : c * aval 0 ≤ c * aval j := mul_le_mul_of_nonneg_left h1 hc0.le
    have hhi : C * aval j ≤ C * aval k := mul_le_mul_of_nonneg_left h2 hC0.le
    rw [ha0_eq] at hlo
    exact ⟨by linarith [hn0_gt], by linarith⟩
  have hU0_sub_I0 : U0 ⊆ I 0 := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨_, hyI, _⟩
    exact hyI
  have hU_sub : U ⊆ Set.Ioo R M := by
    intro y hy
    rcases hy with hy0 | hyi
    · exact hI_sub 0 (Nat.zero_le k) (hU0_sub_I0 hy0)
    · rcases Set.mem_iUnion.mp hyi with ⟨i, hyi⟩
      exact hI_sub (i.val + 1) i.isLt hyi.1
  -- Separation: no unit interval `[z, z+1]` meets two distinct `I j`.
  have hI_disj : ∀ z : ℝ, ∀ j1 j2 : ℕ, j1 ≠ j2 →
      ∀ y1 ∈ I j1 ∩ Set.Icc z (z + 1), ∀ y2 ∈ I j2 ∩ Set.Icc z (z + 1), False := by
    intro z j1 j2 hne y1 ⟨hy1I, hy1z1, hy1z2⟩ y2 ⟨hy2I, hy2z1, hy2z2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep := hidx_sep hlt
      have : y1 < C * aval j1 + T + 1 := hy1I.2
      have : c * aval j2 - T - 1 < y2 := hy2I.1
      linarith
    · have hsep := hidx_sep hgt
      have : y2 < C * aval j2 + T + 1 := hy2I.2
      have : c * aval j1 - T - 1 < y1 := hy1I.1
      linarith
  -- Measure bound on `U ∩ [z, z + 1]`.
  have hU_vol : ∀ z : ℝ, volume (U ∩ Set.Icc z (z + 1)) ≤ ENNReal.ofReal δ := by
    intro z
    by_cases hne : (U ∩ Set.Icc z (z + 1)).Nonempty
    · obtain ⟨w, hwU, hwZ⟩ := hne
      rcases hwU with hw0 | hwi
      · -- Only `U0` can meet `[z, z+1]`.
        have hsub0 : U ∩ Set.Icc z (z + 1) ⊆ U0 := by
          intro y ⟨hyU, hyZ⟩
          rcases hyU with hy0 | hyi
          · exact hy0
          · rcases Set.mem_iUnion.mp hyi with ⟨i, hyi⟩
            exact False.elim (hI_disj z 0 (i.val + 1) (Nat.succ_ne_zero i.val).symm
              w ⟨hU0_sub_I0 hw0, hwZ⟩ y ⟨hyi.1, hyZ⟩)
        calc
          volume (U ∩ Set.Icc z (z + 1)) ≤ volume U0 := measure_mono hsub0
          _ ≤ ENNReal.ofReal (δ / 4) := hθ.le
          _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
      · -- Only `Ui i0` can meet `[z, z+1]`.
        rcases Set.mem_iUnion.mp hwi with ⟨i0, hwi0⟩
        have hsubi : U ∩ Set.Icc z (z + 1) ⊆
            {y : ℝ | distInt (L * (r i0 - 1) * y - ((θ i0 : ℕ) : ℝ) / (m : ℝ)) < 2 * h} ∩
              Set.Icc z (z + 1) := by
          intro y ⟨hyU, hyZ⟩
          rcases hyU with hy0 | hyi
          · exact False.elim (hI_disj z (i0.val + 1) 0 (Nat.succ_ne_zero i0.val)
              w ⟨hwi0.1, hwZ⟩ y ⟨hU0_sub_I0 hy0, hyZ⟩)
          · rcases Set.mem_iUnion.mp hyi with ⟨i, hyi⟩
            have hii0 : i = i0 := by
              by_contra hne_i
              have hne_idx : i0.val + 1 ≠ i.val + 1 := by
                intro heq
                exact hne_i (Fin.ext (by omega))
              exact hI_disj z (i0.val + 1) (i.val + 1) hne_idx
                w ⟨hwi0.1, hwZ⟩ y ⟨hyi.1, hyZ⟩
            subst hii0
            exact ⟨hyi.2, hyZ⟩
        calc
          volume (U ∩ Set.Icc z (z + 1))
              ≤ volume ({y : ℝ |
                  distInt (L * (r i0 - 1) * y - ((θ i0 : ℕ) : ℝ) / (m : ℝ)) < 2 * h} ∩
                    Set.Icc z (z + 1)) := measure_mono hsubi
          _ ≤ ENNReal.ofReal (8 * h) :=
                volume_strip_inter_unit (L * (r i0 - 1)) (((θ i0 : ℕ) : ℝ) / (m : ℝ)) h z
                  (hL_ge4 i0) hh0 hh_small
          _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal hh_bound.le
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  -- Hitting property for `c ≤ t ≤ C` and `|x| ≤ T`.
  have hU_hit : ∀ x t : ℝ, c ≤ t → t ≤ C → |x| ≤ T →
      ∃ n : ℕ, x + t * (2 : ℝ) ^ (n + 1) ∈ U := by
    intro x t hct htC hxT
    have hmem_I : ∀ j : ℕ, x + t * aval j ∈ I j := by
      intro j
      have hx1 : -T ≤ x := (abs_le.mp hxT).1
      have hx2 : x ≤ T := (abs_le.mp hxT).2
      have h1 : c * aval j ≤ t * aval j := mul_le_mul_of_nonneg_right hct (haval_pos j).le
      have h2 : t * aval j ≤ C * aval j := mul_le_mul_of_nonneg_right htC (haval_pos j).le
      exact ⟨by linarith, by linarith⟩
    set y0 : ℝ := x + t * aval 0
    by_cases hy0 : y0 ∈ U0
    · exact ⟨idx 0, Or.inl hy0⟩
    · -- Choose `j : Fin J` approximating `L * x` modulo 1 to within `< 1/J < h`.
      obtain ⟨j, hj⟩ := exists_fin_distInt_lt J hJ_pos (L * x)
      -- Since `y0 ∈ I 0` and `y0 ∉ U0`, some `i : Fin k` violates the strict `> h` condition.
      have hex_i : ∃ i : Fin k,
          distInt (L * r i * y0 - ((θ i : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ)) ≤ h := by
        by_contra! hall
        apply hy0
        exact Set.mem_iUnion.mpr ⟨j, hmem_I 0, Set.mem_iInter.mpr hall⟩
      obtain ⟨i, hi⟩ := hex_i
      set yi : ℝ := x + t * aval (i.val + 1)
      -- Key elimination identity: `r i * y0 - (r i - 1) * yi = x`.
      have hkey : r i * y0 - (r i - 1) * yi = x := by
        have hden : (aval (i.val + 1) - aval 0) ≠ 0 :=
          (sub_pos.mpr (haval_strict (Nat.succ_pos i.val))).ne'
        dsimp [r, y0, yi]
        field_simp [hden]
        ring
      have hrewrite :
          L * (r i - 1) * yi - ((θ i : ℕ) : ℝ) / (m : ℝ) =
            (L * r i * y0 - ((θ i : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ)) -
              (L * x - ((j : ℕ) : ℝ) / (J : ℝ)) := by
        have : L * (r i * y0 - (r i - 1) * yi) = L * x := congrArg (L * ·) hkey
        linarith
      have hdist_lt :
          distInt (L * (r i - 1) * yi - ((θ i : ℕ) : ℝ) / (m : ℝ)) < 2 * h := by
        rw [hrewrite]
        calc
          distInt ((L * r i * y0 - ((θ i : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ)) -
              (L * x - ((j : ℕ) : ℝ) / (J : ℝ)))
              ≤ distInt (L * r i * y0 - ((θ i : ℕ) : ℝ) / (m : ℝ) - ((j : ℕ) : ℝ) / (J : ℝ)) +
                  distInt (L * x - ((j : ℕ) : ℝ) / (J : ℝ)) := distInt_sub_le _ _
          _ < h + (1 : ℝ) / (J : ℝ) := add_lt_add_of_le_of_lt hi hj
          _ < 2 * h := by linarith [hJ_lt_h]
      refine ⟨idx (i.val + 1), Or.inr (Set.mem_iUnion.mpr ⟨i, hmem_I (i.val + 1), hdist_lt⟩)⟩
  exact ⟨⟨M, U, hRM, hU_open, hU_sub, hU_vol, hU_hit⟩⟩

/-- Negation preserves Lebesgue measure of preimages on `ℝ`. -/
lemma volume_preimage_neg (S : Set ℝ) : volume ((fun y : ℝ => -y) ⁻¹' S) = volume S := by
  have hfn : (fun y : ℝ => -y) = (fun y : ℝ => (-1 : ℝ) * y) := by
    ext y
    ring
  rw [hfn, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0) S]
  norm_num

/-- Main construction: for any `p ∈ [0, 1)`, there is a closed set `E ⊆ ℝ` with density at least
`p` in every integer unit interval `[k, k+1]` containing no nontrivial affine copy of
`{2^(n+1) | n : ℕ}`. -/
lemma exists_large_avoiding (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ E : Set ℝ,
      OMA.S_arxiv_2412_11062.IsLargeAtDensity p E ∧
        ∀ x t : ℝ, t ≠ 0 → ∃ n : ℕ, x + t * (2 : ℝ) ^ (n + 1) ∉ E := by
  set δ : ℝ := 1 - p
  have hδ : 0 < δ := sub_pos.mpr hp1
  let pickStage : ∀ (s : ℕ) (R : ℝ), 3 ≤ R → Stage δ s R :=
    fun s R hR => Classical.choice (exists_stage hδ s R hR)
  -- Recursively define `R_seq s ≥ 3` with `R_seq (s + 1) = M_seq s + 3`.
  let Rseq : ℕ → {r : ℝ // 3 ≤ r} :=
    Nat.rec ⟨3, le_rfl⟩ (fun s prev =>
      let st := pickStage s prev.1 prev.2
      ⟨st.M + 3, by linarith [st.hRM, prev.2]⟩)
  let stSeq : ∀ s : ℕ, Stage δ s (Rseq s).1 :=
    fun s => pickStage s (Rseq s).1 (Rseq s).2
  have hR_step : ∀ s : ℕ, (Rseq (s + 1)).1 = (stSeq s).M + 3 := fun _ => rfl
  have hR_mono : ∀ {i j : ℕ}, i < j → (stSeq i).M + 3 ≤ (Rseq j).1 := by
    intro i j hij
    have hle : ∀ d : ℕ, (stSeq i).M + 3 ≤ (Rseq (i + 1 + d)).1 := by
      intro d
      induction d with
      | zero => rw [add_zero, hR_step]
      | succ d ih =>
        have hstep : (Rseq (i + 1 + d)).1 < (Rseq (i + 1 + d + 1)).1 := by
          rw [hR_step]
          linarith [(stSeq (i + 1 + d)).hRM]
        rw [← add_assoc]
        linarith
    have hj : j = i + 1 + (j - (i + 1)) := by omega
    rw [hj]
    exact hle (j - (i + 1))
  let Upos : ℕ → Set ℝ := fun s => (stSeq s).U
  let Uneg : ℕ → Set ℝ := fun s => (fun y : ℝ => -y) ⁻¹' (stSeq s).U
  let U : Set ℝ := ⋃ s : ℕ, (Upos s ∪ Uneg s)
  let E : Set ℝ := Uᶜ
  have hU_open : IsOpen U :=
    isOpen_iUnion fun s => (stSeq s).hOpen.union ((stSeq s).hOpen.preimage continuous_neg)
  have hE_meas : NullMeasurableSet E volume :=
    hU_open.isClosed_compl.measurableSet.nullMeasurableSet
  -- Pairwise separation of `Upos s` and `Uneg t` by distance `> 2`.
  have hUpos_pos : ∀ s : ℕ, ∀ y ∈ Upos s, 3 < y := fun s y hy =>
    lt_of_le_of_lt (Rseq s).2 ((stSeq s).hSub hy).1
  have hUneg_neg : ∀ s : ℕ, ∀ y ∈ Uneg s, y < -3 := fun s y hy => by
    have : 3 < -y := hUpos_pos s (-y) hy
    linarith
  have hUpos_disj : ∀ z : ℝ, ∀ s1 s2 : ℕ, s1 ≠ s2 →
      ∀ y1 ∈ Upos s1 ∩ Set.Icc z (z + 1), ∀ y2 ∈ Upos s2 ∩ Set.Icc z (z + 1), False := by
    intro z s1 s2 hne y1 ⟨hy1, hy1z1, hy1z2⟩ y2 ⟨hy2, hy2z1, hy2z2⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep := hR_mono hlt
      have h1 : y1 < (stSeq s1).M := ((stSeq s1).hSub hy1).2
      have h2 : (Rseq s2).1 < y2 := ((stSeq s2).hSub hy2).1
      linarith
    · have hsep := hR_mono hgt
      have h1 : y2 < (stSeq s2).M := ((stSeq s2).hSub hy2).2
      have h2 : (Rseq s1).1 < y1 := ((stSeq s1).hSub hy1).1
      linarith
  have hUneg_disj : ∀ z : ℝ, ∀ s1 s2 : ℕ, s1 ≠ s2 →
      ∀ y1 ∈ Uneg s1 ∩ Set.Icc z (z + 1), ∀ y2 ∈ Uneg s2 ∩ Set.Icc z (z + 1), False := by
    intro z s1 s2 hne y1 ⟨hy1, hy1z1, hy1z2⟩ y2 ⟨hy2, hy2z1, hy2z2⟩
    exact hUpos_disj (-(z + 1)) s1 s2 hne
      (-y1) ⟨hy1, by linarith, by linarith⟩
      (-y2) ⟨hy2, by linarith, by linarith⟩
  -- For any `z : ℝ`, `U ∩ [z, z + 1]` has volume `≤ ENNReal.ofReal δ`.
  have hU_vol : ∀ z : ℝ, volume (U ∩ Set.Icc z (z + 1)) ≤ ENNReal.ofReal δ := by
    intro z
    by_cases hne : (U ∩ Set.Icc z (z + 1)).Nonempty
    · obtain ⟨w, hwU, hwZ⟩ := hne
      rcases Set.mem_iUnion.mp hwU with ⟨s0, hws0 | hws0⟩
      · have hsub : U ∩ Set.Icc z (z + 1) ⊆ Upos s0 ∩ Set.Icc z (z + 1) := by
          intro y ⟨hyU, hyZ⟩
          rcases Set.mem_iUnion.mp hyU with ⟨s, hys | hys⟩
          · by_cases hs : s = s0
            · subst hs; exact ⟨hys, hyZ⟩
            · exact False.elim (hUpos_disj z s0 s (Ne.symm hs) w ⟨hws0, hwZ⟩ y ⟨hys, hyZ⟩)
          · have h1 : 3 < w := hUpos_pos s0 w hws0
            have h2 : y < -3 := hUneg_neg s y hys
            linarith [hwZ.1, hwZ.2, hyZ.1, hyZ.2]
        exact (measure_mono hsub).trans ((stSeq s0).hVol z)
      · have hsub : U ∩ Set.Icc z (z + 1) ⊆ Uneg s0 ∩ Set.Icc z (z + 1) := by
          intro y ⟨hyU, hyZ⟩
          rcases Set.mem_iUnion.mp hyU with ⟨s, hys | hys⟩
          · have h1 : w < -3 := hUneg_neg s0 w hws0
            have h2 : 3 < y := hUpos_pos s y hys
            linarith [hwZ.1, hwZ.2, hyZ.1, hyZ.2]
          · by_cases hs : s = s0
            · subst hs; exact ⟨hys, hyZ⟩
            · exact False.elim (hUneg_disj z s0 s (Ne.symm hs) w ⟨hws0, hwZ⟩ y ⟨hys, hyZ⟩)
        have hneg_eq :
            Uneg s0 ∩ Set.Icc z (z + 1) =
              (fun y : ℝ => -y) ⁻¹' (Upos s0 ∩ Set.Icc (-(z + 1)) (-(z + 1) + 1)) := by
          ext y
          simp only [Uneg, Upos, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
          constructor
          · rintro ⟨hy, hz1, hz2⟩; exact ⟨hy, by linarith, by linarith⟩
          · rintro ⟨hy, hz1, hz2⟩; exact ⟨hy, by linarith, by linarith⟩
        calc
          volume (U ∩ Set.Icc z (z + 1))
              ≤ volume (Uneg s0 ∩ Set.Icc z (z + 1)) := measure_mono hsub
          _ = volume ((fun y : ℝ => -y) ⁻¹' (Upos s0 ∩ Set.Icc (-(z + 1)) (-(z + 1) + 1))) := by
                rw [hneg_eq]
          _ = volume (Upos s0 ∩ Set.Icc (-(z + 1)) (-(z + 1) + 1)) := volume_preimage_neg _
          _ ≤ ENNReal.ofReal δ := (stSeq s0).hVol (-(z + 1))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
      exact zero_le
  -- Deduce `IsLargeAtDensity p E`.
  have hE_large : OMA.S_arxiv_2412_11062.IsLargeAtDensity p E := by
    refine ⟨hE_meas, fun k => ?_⟩
    have hcov :
        Set.Icc (k : ℝ) ((k : ℝ) + 1) ⊆
          (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) ∪ (U ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      intro y hy
      by_cases hyU : y ∈ U
      · exact Or.inr ⟨hyU, hy⟩
      · exact Or.inl ⟨hyU, hy⟩
    have h1 : (1 : ENNReal) ≤
        volume (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) +
          volume (U ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) := by
      have hvol1 : volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) = 1 := by
        rw [Real.volume_Icc]
        simp
      rw [← hvol1]
      exact (measure_mono hcov).trans (measure_union_le _ _)
    have h2 : ENNReal.ofReal p + ENNReal.ofReal δ = 1 := by
      rw [← ENNReal.ofReal_add hp0 hδ.le]
      have : p + δ = 1 := by simp [δ]
      rw [this, ENNReal.ofReal_one]
    have h3 : ENNReal.ofReal p + ENNReal.ofReal δ ≤
        volume (E ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) + ENNReal.ofReal δ := by
      rw [h2]
      exact h1.trans (add_le_add le_rfl (hU_vol (k : ℝ)))
    exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top h3
  -- Deduce avoidance of every nontrivial affine copy `{x + t * 2^(n+1) | n : ℕ}`.
  refine ⟨E, hE_large, fun x t ht => ?_⟩
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · -- Negative dilation: reflect to positive dilation `-t > 0`.
    set t' : ℝ := -t
    have ht'_pos : 0 < t' := neg_pos.mpr ht_neg
    set s : ℕ := Nat.ceil (max (1 / t') (max t' |-x|))
    have hs_ge : max (1 / t') (max t' |-x|) ≤ (s : ℝ) + 1 := by
      have := Nat.le_ceil (max (1 / t') (max t' |-x|))
      linarith
    have h1 : (1 : ℝ) / ((s : ℝ) + 1) ≤ t' := by
      have hle : 1 / t' ≤ (s : ℝ) + 1 := (le_max_left _ _).trans hs_ge
      have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hs0]
      have := (div_le_iff₀ ht'_pos).mp hle
      linarith
    have h2 : t' ≤ (s : ℝ) + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge
    have h3 : |-x| ≤ (s : ℝ) + 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hs_ge
    obtain ⟨n, hn⟩ := (stSeq s).hHit (-x) t' h1 h2 h3
    refine ⟨n, fun hmem => hmem ?_⟩
    refine Set.mem_iUnion.mpr ⟨s, Or.inr ?_⟩
    have hneg_eq : -(x + t * (2 : ℝ) ^ (n + 1)) = (-x) + t' * (2 : ℝ) ^ (n + 1) := by
      dsimp [t']; ring
    show -(x + t * (2 : ℝ) ^ (n + 1)) ∈ (stSeq s).U
    rw [hneg_eq]
    exact hn
  · -- Positive dilation `t > 0`.
    set s : ℕ := Nat.ceil (max (1 / t) (max t |x|))
    have hs_ge : max (1 / t) (max t |x|) ≤ (s : ℝ) + 1 := by
      have := Nat.le_ceil (max (1 / t) (max t |x|))
      linarith
    have h1 : (1 : ℝ) / ((s : ℝ) + 1) ≤ t := by
      have hle : 1 / t ≤ (s : ℝ) + 1 := (le_max_left _ _).trans hs_ge
      have hs0 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hs0]
      have := (div_le_iff₀ ht_pos).mp hle
      linarith
    have h2 : t ≤ (s : ℝ) + 1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge
    have h3 : |x| ≤ (s : ℝ) + 1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hs_ge
    obtain ⟨n, hn⟩ := (stSeq s).hHit x t h1 h2 h3
    exact ⟨n, fun hmem => hmem (Set.mem_iUnion.mpr ⟨s, Or.inl hn⟩)⟩

end ErdosSimilarityLarge

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2412_11062.main) := by
  rintro ⟨p, hp0, hp1, hmain⟩
  obtain ⟨E, hElarge, hEavoid⟩ := ErdosSimilarityLarge.exists_large_avoiding p hp0 hp1
  obtain ⟨x, t, ht, hcopy⟩ := hmain E hElarge
  obtain ⟨n, hn⟩ := hEavoid x t ht
  exact hn (hcopy n)
