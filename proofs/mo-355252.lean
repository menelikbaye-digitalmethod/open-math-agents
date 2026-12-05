import OMAStatements.S_mo_355252
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.P_mo_355252

lemma nat_ineq (N m : ℕ) : (N + 1) ^ (m + 1) ≤ N ^ (m + 1) + (m + 1) * (N + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : N ^ (m + 1) ≤ (N + 1) ^ (m + 1) := Nat.pow_le_pow_left (Nat.le_succ N) _
    calc (N + 1) ^ (m + 1 + 1) = (N + 1) * (N + 1) ^ (m + 1) := by ring
      _ ≤ (N + 1) * (N ^ (m + 1) + (m + 1) * (N + 1) ^ m) := Nat.mul_le_mul_left _ ih
      _ = N ^ (m + 1 + 1) + N ^ (m + 1) + (m + 1) * (N + 1) ^ (m + 1) := by ring
      _ ≤ N ^ (m + 1 + 1) + (m + 1 + 1) * (N + 1) ^ (m + 1) := by
        have : (m + 1 + 1) * (N + 1) ^ (m + 1)
            = (m + 1) * (N + 1) ^ (m + 1) + (N + 1) ^ (m + 1) := by ring
        linarith

/-- counting inequality: card^(m+1) is at most (m+1) times the sum over j of
(number of elements of weight at most that of j)^m -/
lemma comb {ι : Type} (w : ι → ℝ≥0∞) (m : ℕ) : ∀ (n : ℕ) (T : Finset ι), T.card = n →
    T.card ^ (m + 1) ≤ (m + 1) * ∑ j ∈ T, (T.filter (fun k => w k ≤ w j)).card ^ m := by
  classical
  intro n
  induction n with
  | zero =>
    intro T hT
    simp [Finset.card_eq_zero.mp hT]
  | succ n ih =>
    intro T hT
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image T w hne
    have hc : (T.erase j0).card = n := by rw [Finset.card_erase_of_mem hj0]; omega
    have ih' := ih (T.erase j0) hc
    have hfull : T.filter (fun k => w k ≤ w j0) = T := Finset.filter_true_of_mem hmax
    have hsum : ∑ j ∈ T.erase j0, ((T.erase j0).filter (fun k => w k ≤ w j)).card ^ m
        ≤ ∑ j ∈ T.erase j0, (T.filter (fun k => w k ≤ w j)).card ^ m := by
      apply Finset.sum_le_sum
      intro j _
      apply Nat.pow_le_pow_left
      apply Finset.card_le_card
      exact Finset.filter_subset_filter _ (Finset.erase_subset _ _)
    rw [← Finset.add_sum_erase T _ hj0, hfull, hT]
    rw [hc] at ih'
    have h1 := nat_ineq n m
    have h2 := Nat.mul_le_mul_left (m + 1) hsum
    rw [mul_add]
    linarith

open Classical in
/-- number of intervals through x of length at most L -/
noncomputable def h {ι : Type} (I : ι → Set ℝ) (L : ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∑' j, if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0

open Classical in
lemma pl {ι : Type} (I : ι → Set ℝ) (L : ℝ≥0∞) (x : ℝ) (m : ℕ) :
    h I L x ^ (m + 1) ≤ (m + 1) * ∑' j,
      (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0) * h I (volume (I j)) x ^ m := by
  set S : Set ι := {j | volume (I j) ≤ L ∧ x ∈ I j} with hS
  have hge : ∀ j ∈ S, 1 ≤ h I (volume (I j)) x := by
    intro j hj
    refine le_trans ?_ (ENNReal.le_tsum j)
    rw [if_pos ⟨le_rfl, hj.2⟩]
  have hterm : ∀ j, (if (volume (I j) ≤ L ∧ x ∈ I j) then (1 : ℝ≥0∞) else 0)
      ≤ (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0) * h I (volume (I j)) x ^ m := by
    intro j
    split_ifs with hj
    · rw [one_mul]; exact one_le_pow₀ (hge j hj)
    · simp
  by_cases htop : h I L x = ⊤
  · have : (∑' j, (if (volume (I j) ≤ L ∧ x ∈ I j) then (1 : ℝ≥0∞) else 0)
        * h I (volume (I j)) x ^ m) = ⊤ := by
      rw [eq_top_iff, ← htop]
      exact ENNReal.tsum_le_tsum hterm
    rw [this, ENNReal.mul_top (by positivity)]
    exact le_top
  · have hfin : S.Finite := by
      by_contra hinf
      apply htop
      have : Infinite S := Set.infinite_coe_iff.mpr hinf
      have h1 : h I L x = ∑' j : S, (1 : ℝ≥0∞) := by
        unfold h
        rw [tsum_subtype S (fun _ => (1 : ℝ≥0∞))]
        congr 1
        ext j
        simp [Set.indicator, hS]
      rw [h1]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    set T := hfin.toFinset with hT
    have hcard : h I L x = (T.card : ℝ≥0∞) := by
      unfold h
      rw [tsum_eq_sum (s := T)]
      · rw [Finset.sum_ite_of_true]
        · simp
        · intro j hj
          exact hfin.mem_toFinset.mp hj
      · intro j hj
        rw [if_neg]
        intro hj'
        exact hj (hfin.mem_toFinset.mpr hj')
    have hlow : ∀ j ∈ T, ((T.filter (fun k => volume (I k) ≤ volume (I j))).card : ℝ≥0∞)
        ≤ h I (volume (I j)) x := by
      intro j hj
      unfold h
      calc ((T.filter (fun k => volume (I k) ≤ volume (I j))).card : ℝ≥0∞)
          = ∑ k ∈ T.filter (fun k => volume (I k) ≤ volume (I j)),
              (if (volume (I k) ≤ volume (I j) ∧ x ∈ I k) then (1 : ℝ≥0∞) else 0) := by
            rw [Finset.sum_ite_of_true]
            · simp
            · intro k hk
              rw [Finset.mem_filter] at hk
              exact ⟨hk.2, (hfin.mem_toFinset.mp hk.1).2⟩
        _ ≤ _ := ENNReal.sum_le_tsum _
    rw [hcard]
    have hc := comb (fun k => volume (I k)) m T.card T rfl
    calc (T.card : ℝ≥0∞) ^ (m + 1) = ((T.card ^ (m + 1) : ℕ) : ℝ≥0∞) := by push_cast; rfl
      _ ≤ (((m + 1) * ∑ j ∈ T,
            (T.filter (fun k => volume (I k) ≤ volume (I j))).card ^ m : ℕ) : ℝ≥0∞) := by
          exact_mod_cast hc
      _ = (m + 1) * ∑ j ∈ T,
            ((T.filter (fun k => volume (I k) ≤ volume (I j))).card : ℝ≥0∞) ^ m := by
          push_cast; rfl
      _ ≤ (m + 1) * ∑ j ∈ T, h I (volume (I j)) x ^ m := by
          gcongr with j hj
          exact hlow j hj
      _ = (m + 1) * ∑ j ∈ T, (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0)
            * h I (volume (I j)) x ^ m := by
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          have hj' : volume (I j) ≤ L ∧ x ∈ I j := hfin.mem_toFinset.mp hj
          rw [if_pos hj', one_mul]
      _ ≤ _ := by
          gcongr
          exact ENNReal.sum_le_tsum _

/-- two points of an order connected set are no further apart than its length -/
lemma geo {s : Set ℝ} (hs : s.OrdConnected) {y z : ℝ} (hy : y ∈ s) (hz : z ∈ s) :
    ENNReal.ofReal |y - z| ≤ volume s := by
  rcases le_total y z with hyz | hyz
  · have : Set.Icc y z ⊆ s := hs.out hy hz
    calc ENNReal.ofReal |y - z| = volume (Set.Icc y z) := by
          rw [Real.volume_Icc, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyz)]
      _ ≤ volume s := measure_mono this
  · have : Set.Icc z y ⊆ s := hs.out hz hy
    calc ENNReal.ofReal |y - z| = volume (Set.Icc z y) := by
          rw [Real.volume_Icc, abs_of_nonneg (sub_nonneg.mpr hyz)]
      _ ≤ volume s := measure_mono this

section
variable {ι : Type} (I : ι → Set ℝ)

open Classical in
lemma cnt (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1 ∧ 0 < volume (I i))
    (K : ℝ) (hp : ∀ a b : ℝ, a < b →
      (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K * (b - a))) :
    Countable ι := by
  have h1 := hp 0 1 one_pos
  have h2 : (∑' i, volume (I i)) ≠ ⊤ := by
    have : (∑' i, volume (I i)) = ∑' i, if I i ⊆ Set.Icc 0 1 then volume (I i) else 0 := by
      congr 1
      ext i
      rw [if_pos (hI i).2.1]
    rw [this]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
  have h3 := Summable.countable_support_ennreal h2
  have h4 : Function.support (fun i => volume (I i)) = Set.univ := by
    ext i
    simp [(hI i).2.2.ne']
  rw [h4] at h3
  exact Set.countable_univ_iff.mp h3

open Classical in
lemma ind_meas (hm : ∀ i, MeasurableSet (I i)) (L : ℝ≥0∞) (j : ι) :
    Measurable (fun x => if (volume (I j) ≤ L ∧ x ∈ I j) then (1 : ℝ≥0∞) else 0) := by
  by_cases hj : volume (I j) ≤ L
  · simp only [hj, true_and]
    exact Measurable.ite (hm j) measurable_const measurable_const
  · simp only [hj, false_and, if_false]
    exact measurable_const

lemma h_meas [Countable ι] (hm : ∀ i, MeasurableSet (I i)) (L : ℝ≥0∞) :
    Measurable (h I L) := by
  unfold h
  exact Measurable.ennreal_tsum fun j => ind_meas I hm L j

open Classical in
lemma term_le [Countable ι] (hm : ∀ i, MeasurableSet (I i)) (L : ℝ≥0∞) (j : ι) (m : ℕ)
    (s : Set ℝ) :
    ∫⁻ x in s, (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0) * h I (volume (I j)) x ^ m
      ≤ ∫⁻ x in I j, h I (volume (I j)) x ^ m := by
  calc ∫⁻ x in s, (if (volume (I j) ≤ L ∧ x ∈ I j) then 1 else 0) * h I (volume (I j)) x ^ m
      ≤ ∫⁻ x, (I j).indicator (fun x => h I (volume (I j)) x ^ m) x := by
        refine le_trans (setLIntegral_le_lintegral _ _) (lintegral_mono fun x => ?_)
        by_cases hx : x ∈ I j
        · rw [Set.indicator_of_mem hx]
          split_ifs <;> simp
        · simp [hx]
    _ = ∫⁻ x in I j, h I (volume (I j)) x ^ m := lintegral_indicator (hm j) _

open Classical in
lemma int_bound [Countable ι]
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1 ∧ 0 < volume (I i))
    (K : ℝ) (hK : 0 < K) (hp : ∀ a b : ℝ, a < b →
      (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K * (b - a)))
    (m : ℕ) : ∀ i, ∫⁻ x in I i, h I (volume (I i)) x ^ m
      ≤ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m * volume (I i) := by
  have hm : ∀ i, MeasurableSet (I i) := fun i => (hI i).1.measurableSet
  induction m with
  | zero => intro i; simp
  | succ m ih =>
    intro i
    have hℓtop : volume (I i) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤) (measure_mono (hI i).2.1)
    obtain ⟨z0, hz0⟩ : (I i).Nonempty := nonempty_of_measure_ne_zero (hI i).2.2.ne'
    have hpos := ENNReal.toReal_pos (hI i).2.2.ne' hℓtop
    set l : ℝ := (volume (I i)).toReal with hl
    have hab : z0 - 2 * l < z0 + 2 * l := by linarith
    have hterm : ∀ j, ∫⁻ x in I i, (if (volume (I j) ≤ volume (I i) ∧ x ∈ I j) then 1 else 0)
          * h I (volume (I j)) x ^ m
        ≤ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
          (if I j ⊆ Set.Icc (z0 - 2 * l) (z0 + 2 * l) then volume (I j) else 0) := by
      intro j
      by_cases hsub : I j ⊆ Set.Icc (z0 - 2 * l) (z0 + 2 * l)
      · rw [if_pos hsub]
        exact le_trans (term_le I hm _ j m _) (ih j)
      · rw [if_neg hsub, mul_zero]
        apply le_of_eq
        apply setLIntegral_eq_zero (hm i)
        intro x hx
        simp only [Pi.zero_apply]
        rw [if_neg, zero_mul]
        rintro ⟨hle, hxj⟩
        apply hsub
        intro y hy
        have h1 := geo (hI j).1 hy hxj
        have h2 := geo (hI i).1 hx hz0
        have h1' : |y - x| ≤ l := (ENNReal.ofReal_le_iff_le_toReal hℓtop).mp (h1.trans hle)
        have h2' : |x - z0| ≤ l := (ENNReal.ofReal_le_iff_le_toReal hℓtop).mp h2
        rw [abs_le] at h1' h2'
        constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]
    calc ∫⁻ x in I i, h I (volume (I i)) x ^ (m + 1)
        ≤ ∫⁻ x in I i, (m + 1) * ∑' j, (if (volume (I j) ≤ volume (I i) ∧ x ∈ I j) then 1 else 0)
            * h I (volume (I j)) x ^ m := lintegral_mono fun x => pl I _ x m
      _ = (m + 1) * ∑' j, ∫⁻ x in I i, (if (volume (I j) ≤ volume (I i) ∧ x ∈ I j) then 1 else 0)
            * h I (volume (I j)) x ^ m := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum]
          intro j
          exact ((ind_meas I hm _ j).mul ((h_meas I hm _).pow_const m)).aemeasurable
      _ ≤ (m + 1) * ∑' j, (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            (if I j ⊆ Set.Icc (z0 - 2 * l) (z0 + 2 * l) then volume (I j) else 0) := by
          gcongr with j
          exact hterm j
      _ = (m + 1) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            ∑' j, (if I j ⊆ Set.Icc (z0 - 2 * l) (z0 + 2 * l) then volume (I j) else 0)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ (m + 1) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            ENNReal.ofReal (K * ((z0 + 2 * l) - (z0 - 2 * l)))) := by
          gcongr
          exact hp _ _ hab
      _ = ((m + 1).factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ (m + 1) * volume (I i) := by
          have e : ENNReal.ofReal (K * ((z0 + 2 * l) - (z0 - 2 * l)))
              = ENNReal.ofReal (4 * K) * volume (I i) := by
            have : K * ((z0 + 2 * l) - (z0 - 2 * l)) = 4 * K * l := by ring
            rw [this, ENNReal.ofReal_mul (by positivity), hl, ENNReal.ofReal_toReal hℓtop]
          rw [e, Nat.factorial_succ]
          push_cast
          ring

open Classical in
lemma tot [Countable ι]
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1 ∧ 0 < volume (I i))
    (K : ℝ) (hK : 0 < K) (hp : ∀ a b : ℝ, a < b →
      (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K * (b - a)))
    (m : ℕ) : ∫⁻ x in Set.Icc (0 : ℝ) 1, h I ⊤ x ^ m
      ≤ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m * (1 + ENNReal.ofReal K) := by
  have hm : ∀ i, MeasurableSet (I i) := fun i => (hI i).1.measurableSet
  rcases m with _ | m
  · simp
  · have hterm : ∀ j, ∫⁻ x in Set.Icc (0 : ℝ) 1, (if (volume (I j) ≤ ⊤ ∧ x ∈ I j) then 1 else 0)
          * h I (volume (I j)) x ^ m
        ≤ (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
          (if I j ⊆ Set.Icc (0 : ℝ) 1 then volume (I j) else 0) := by
      intro j
      rw [if_pos (hI j).2.1]
      exact le_trans (term_le I hm _ j m _) (int_bound I hI K hK hp m j)
    calc ∫⁻ x in Set.Icc (0 : ℝ) 1, h I ⊤ x ^ (m + 1)
        ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, (m + 1) * ∑' j, (if (volume (I j) ≤ ⊤ ∧ x ∈ I j) then 1 else 0)
            * h I (volume (I j)) x ^ m := lintegral_mono fun x => pl I _ x m
      _ = (m + 1) * ∑' j, ∫⁻ x in Set.Icc (0 : ℝ) 1, (if (volume (I j) ≤ ⊤ ∧ x ∈ I j) then 1 else 0)
            * h I (volume (I j)) x ^ m := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum]
          intro j
          exact ((ind_meas I hm _ j).mul ((h_meas I hm _).pow_const m)).aemeasurable
      _ ≤ (m + 1) * ∑' j, (m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            (if I j ⊆ Set.Icc (0 : ℝ) 1 then volume (I j) else 0) := by
          gcongr with j
          exact hterm j
      _ = (m + 1) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            ∑' j, (if I j ⊆ Set.Icc (0 : ℝ) 1 then volume (I j) else 0)) := by
          rw [ENNReal.tsum_mul_left]
      _ ≤ (m + 1) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
            ENNReal.ofReal (K * (1 - 0))) := by
          gcongr
          exact hp _ _ one_pos
      _ ≤ ((m + 1).factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ (m + 1)
            * (1 + ENNReal.ofReal K) := by
          have e : ENNReal.ofReal (K * (1 - 0))
              ≤ ENNReal.ofReal (4 * K) * (1 + ENNReal.ofReal K) := by
            calc ENNReal.ofReal (K * (1 - 0)) ≤ ENNReal.ofReal (4 * K) :=
                  ENNReal.ofReal_le_ofReal (by linarith)
              _ ≤ ENNReal.ofReal (4 * K) * (1 + ENNReal.ofReal K) := by
                  conv_lhs => rw [← mul_one (ENNReal.ofReal (4 * K))]
                  gcongr
                  exact le_self_add
          calc (m + 1) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
                ENNReal.ofReal (K * (1 - 0)))
              ≤ (m + 1) * ((m.factorial : ℝ≥0∞) * ENNReal.ofReal (4 * K) ^ m *
                (ENNReal.ofReal (4 * K) * (1 + ENNReal.ofReal K))) := by gcongr
            _ = _ := by
              rw [Nat.factorial_succ]
              push_cast
              ring

open Classical in
lemma final (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1 ∧ 0 < volume (I i))
    (K : ℝ) (hK : 0 < K) (hp : ∀ a b : ℝ, a < b →
      (∑' i, if I i ⊆ Set.Icc a b then volume (I i) else 0) ≤ ENNReal.ofReal (K * (b - a))) :
    (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∑' i, if x ∈ I i then (1 : ℝ≥0∞) else 0) < ⊤) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → p < ⊤ →
      MemLp (fun x => (∑' i, if x ∈ I i then (1 : ℝ≥0∞) else 0).toReal) p
        (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      volume {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ ∑' i, if x ∈ I i then (1 : ℝ≥0∞) else 0} ≤
        ENNReal.ofReal (C * Real.exp (-c * (n : ℝ))) := by
  haveI := cnt I hI K hp
  have hm : ∀ i, MeasurableSet (I i) := fun i => (hI i).1.measurableSet
  have hf : (fun x => ∑' i, if x ∈ I i then (1 : ℝ≥0∞) else 0) = h I ⊤ := by
    funext x
    simp [h]
  have hf' : ∀ x, (∑' i, if x ∈ I i then (1 : ℝ≥0∞) else 0) = h I ⊤ x := fun x => congrFun hf x
  simp only [hf']
  have hmeas := h_meas I hm ⊤
  have M := tot I hI K hK hp
  have Mtop : ∀ m, ∫⁻ x in Set.Icc (0 : ℝ) 1, h I ⊤ x ^ m ≠ ⊤ := fun m =>
    ne_top_of_le_ne_top (by
      apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) (by simp)) (M m)
  refine ⟨?_, ?_, ?_⟩
  · have := Mtop 1
    simp only [pow_one] at this
    exact ae_lt_top hmeas this
  · intro p hp1 hptop
    set m : ℕ := ⌈p.toReal⌉₊ with hmdef
    have hpm : p ≤ (m : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hptop.ne, ← ENNReal.ofReal_natCast m]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at hpm
      have : (1 : ℝ≥0∞) ≤ 0 := hp1.trans (by simpa using hpm)
      simp at this
    refine MemLp.mono_exponent (q := (m : ℝ≥0∞)) ?_ hpm
    refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simpa using hm0) (by simp)]
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (Mtop m).lt_top
    simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
    gcongr
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  · have hc8 : (0 : ℝ) < 1 / (8 * K) := by positivity
    refine ⟨1 / (8 * K), 2 * (1 + K), hc8, by positivity, fun n => ?_⟩
    set c : ℝ := 1 / (8 * K) with hc
    set E : ℝ → ℝ≥0∞ := fun x =>
      ∑' m : ℕ, ENNReal.ofReal (c ^ m / m.factorial) * h I ⊤ x ^ m with hE
    have hEmeas : Measurable E :=
      Measurable.ennreal_tsum fun m => (hmeas.pow_const m).const_mul _
    have e1 : (1 + ENNReal.ofReal K) = ENNReal.ofReal (1 + K) := by
      rw [ENNReal.ofReal_add zero_le_one hK.le, ENNReal.ofReal_one]
    have hEint : ∫⁻ x in Set.Icc (0 : ℝ) 1, E x ≤ ENNReal.ofReal (2 * (1 + K)) := by
      simp only [hE]
      rw [lintegral_tsum (fun m => ((hmeas.pow_const m).const_mul _).aemeasurable)]
      calc ∑' m : ℕ, ∫⁻ x in Set.Icc (0 : ℝ) 1,
              ENNReal.ofReal (c ^ m / m.factorial) * h I ⊤ x ^ m
          ≤ ∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ m * (1 + K)) := by
            apply ENNReal.tsum_le_tsum
            intro m
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            calc ENNReal.ofReal (c ^ m / m.factorial) * ∫⁻ x in Set.Icc (0 : ℝ) 1, h I ⊤ x ^ m
                ≤ ENNReal.ofReal (c ^ m / m.factorial) * ((m.factorial : ℝ≥0∞)
                    * ENNReal.ofReal (4 * K) ^ m * (1 + ENNReal.ofReal K)) := by
                  gcongr
                  exact M m
              _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m * (1 + K)) := by
                rw [e1, ← ENNReal.ofReal_natCast (m.factorial),
                  ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have h12 : c * (4 * K) = 1 / 2 := by
                  rw [hc]
                  field_simp
                  ring
                have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
                calc c ^ m / m.factorial * (m.factorial * (4 * K) ^ m * (1 + K))
                    = (c * (4 * K)) ^ m * (1 + K) := by
                      field_simp
                      ring
                  _ = _ := by rw [h12]
        _ = ENNReal.ofReal (∑' m : ℕ, (1 / 2 : ℝ) ^ m * (1 + K)) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
              (summable_geometric_two.mul_right _)]
        _ = ENNReal.ofReal (2 * (1 + K)) := by rw [tsum_mul_right, tsum_geometric_two]
    have hsub : {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ h I ⊤ x}
        ⊆ {x | ENNReal.ofReal (Real.exp (c * n)) ≤ E x} ∩ Set.Icc 0 1 := by
      intro x hx
      refine ⟨?_, hx.1⟩
      show ENNReal.ofReal (Real.exp (c * n)) ≤ E x
      have hsum : Summable (fun m : ℕ => c ^ m / m.factorial * (n : ℝ) ^ m) := by
        have := Real.summable_pow_div_factorial (c * n)
        convert this using 1
        ext m
        rw [mul_pow]
        ring
      have hexp : Real.exp (c * n) = ∑' m : ℕ, c ^ m / m.factorial * (n : ℝ) ^ m := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
        simp only
        congr 1
        ext m
        rw [smul_eq_mul, mul_pow]
        field_simp
      rw [hexp, ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
      apply ENNReal.tsum_le_tsum
      intro m
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast]
      gcongr
      exact hx.2
    calc volume {x ∈ Set.Icc (0 : ℝ) 1 | (n : ℝ≥0∞) ≤ h I ⊤ x}
        ≤ volume ({x | ENNReal.ofReal (Real.exp (c * n)) ≤ E x} ∩ Set.Icc 0 1) :=
          measure_mono hsub
      _ = (volume.restrict (Set.Icc (0 : ℝ) 1)) {x | ENNReal.ofReal (Real.exp (c * n)) ≤ E x} :=
          (Measure.restrict_apply (measurableSet_le measurable_const hEmeas)).symm
      _ ≤ (∫⁻ x in Set.Icc (0 : ℝ) 1, E x) / ENNReal.ofReal (Real.exp (c * n)) :=
          meas_ge_le_lintegral_div hEmeas.aemeasurable
            (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 * (1 + K)) / ENNReal.ofReal (Real.exp (c * n)) := by
          gcongr
      _ = ENNReal.ofReal (2 * (1 + K) * Real.exp (-c * n)) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
          congr 1
          rw [neg_mul, Real.exp_neg]
          ring

end

end OMA.P_mo_355252

theorem OMA.solution : type_of% @OMA.S_mo_355252.main := by
  intro ι I hI hpack
  obtain ⟨K, hK, hp⟩ := hpack
  exact OMA.P_mo_355252.final I hI K hK hp
