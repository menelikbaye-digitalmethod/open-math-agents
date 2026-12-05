import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib


-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1.H1: hypothesis H1 of reduction Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H4.R1
-- Credit: @carterleffen

/-! # The standard boundary coefficient -/


namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.PairedDeficitPositivity

open Filter Set
open scoped Topology

theorem mass_lower_bound {b : ℝ → ℝ} {l u m : ℝ} (hl : 0 < l) (hlu : l ≤ u)
    (hc : ContinuousOn b (Icc l u)) (hbl : m ≤ b l)
    (hd : ∀ t ∈ Ioo l u, ∃ v, HasDerivAt (fun s => s * b s) v t ∧ m ≤ v) :
    m ≤ b u := by
  have hcM : ContinuousOn (fun s => s * b s) (Icc l u) := continuousOn_id.mul hc
  have hdM : DifferentiableOn ℝ (fun s => s * b s) (interior (Icc l u)) := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, _⟩ := hd t ht
    exact hv.differentiableAt.differentiableWithinAt
  have hder : ∀ t ∈ interior (Icc l u), m ≤ deriv (fun s => s * b s) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨v, hv, hm⟩ := hd t ht
    simpa only [hv.deriv] using hm
  have h := (convex_Icc l u).mul_sub_le_image_sub_of_le_deriv hcM hdM hder
    l ⟨le_rfl, hlu⟩ u ⟨hlu, le_rfl⟩ hlu
  have hbase : l * m ≤ l * b l := mul_le_mul_of_nonneg_left hbl hl.le
  have hu : 0 < u := lt_of_lt_of_le hl hlu
  nlinarith

theorem feedback_lower_bound_upto {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    (n : ℕ) : ∀ s ∈ Icc r (r + 1 + n), m ≤ b s := by
  induction n with
  | zero => simpa using hi
  | succ n ih =>
    intro s hs
    by_cases hsn : s ≤ r + 1 + n
    · exact ih s ⟨hs.1, hsn⟩
    · have hbase : r + 1 + n < s := lt_of_not_ge hsn
      apply mass_lower_bound (l := r + 1 + n) (by positivity) hbase.le
      · exact hc.mono (fun t ht => by change r ≤ t; linarith [ht.1])
      · exact ih _ ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], le_rfl⟩
      · intro t ht
        obtain ⟨v, hv, hvb⟩ := hd t (by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n])
        refine ⟨v, hv, le_trans (ih (t - 1) ⟨?_, ?_⟩) hvb⟩
        · linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
        · push_cast at hs
          linarith [ht.2, hs.2]

theorem feedback_lower_bound {b : ℝ → ℝ} {r m : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r))
    (hi : ∀ s ∈ Icc r (r + 1), m ≤ b s)
    (hd : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v)
    {s : ℝ} (hs : r ≤ s) : m ≤ b s := by
  obtain ⟨n, hn⟩ := exists_nat_ge (s - r - 1)
  exact feedback_lower_bound_upto hr hc hi hd n s ⟨hs, by linarith⟩

theorem feedback_not_tendsto_zero {b d : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hc : ContinuousOn b (Ici r)) (hz : b r = 0)
    (hi : ∀ s ∈ Ioc r (r + 1), 0 < b s)
    (hp : ∀ s, r < s → 0 < d s)
    (hd : ∀ s, r + 1 < s →
      HasDerivAt (fun t => t * b t) (b (s - 1) + d (s - 1)) s) :
    ¬ Tendsto b atTop (𝓝 0) := by
  have hder : ∀ s, r + 1 < s →
      ∃ v, HasDerivAt (fun t => t * b t) v s ∧ b (s - 1) ≤ v := by
    intro s hs
    exact ⟨_, hd s hs, by linarith [hp (s - 1) (by linarith)]⟩
  have hn : ∀ s, r ≤ s → 0 ≤ b s := by
    apply fun s hs => feedback_lower_bound hr hc ?_ hder hs
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hz]
    · exact (hi s ⟨h, hs.2⟩).le
  have hpos : ∀ s ∈ Icc (r + 1) (r + 2), 0 < b s := by
    intro s hs
    have hmono : StrictMonoOn (fun t => t * b t) (Icc (r + 1) s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hd t ht.1).deriv]
      exact add_pos_of_nonneg_of_pos (hn _ (by linarith [ht.1])) (hp _ (by linarith [ht.1]))
    have hmass : (r + 1) * b (r + 1) ≤ s * b s :=
      hmono.monotoneOn ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    have hfirst : 0 < b (r + 1) := hi _ ⟨by linarith, le_rfl⟩
    have hstart : 0 < (r + 1) * b (r + 1) := mul_pos (by linarith) hfirst
    have hspos : 0 < s := by linarith [hs.1]
    nlinarith
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_forall_le'
    (hc.mono (by intro t ht; change r ≤ t; linarith [ht.1])) hpos
  have htail : ∀ s, r + 1 ≤ s → m ≤ b s := by
    intro s hs
    apply feedback_lower_bound (r := r + 1) (by linarith)
      (hc.mono (by intro t ht; change r ≤ t; exact le_trans (by linarith) ht)) ?_ ?_ hs
    · simpa only [add_assoc, one_add_one_eq_two] using hmin
    · intro t ht
      exact hder t (by linarith)
  intro hlim
  have hevent : ∀ᶠ s in atTop, b s < m := (tendsto_order.mp hlim).2 m hm
  obtain ⟨s, hs, hsm⟩ := (hevent.and (eventually_ge_atTop (r + 1))).exists
  exact (not_lt_of_ge (htail s hsm)) hs

theorem first_zero_of_nonpos {z : ℝ → ℝ} (hc : ContinuousOn z (Ici 1))
    (hi : ∀ s ∈ Icc 1 2, 0 < z s) {S : ℝ} (hS : 1 ≤ S) (hzS : z S ≤ 0) :
    ∃ r, 2 < r ∧ z r = 0 ∧ ∀ s ∈ Ico 1 r, 0 < z s := by
  have h2 : 0 < z 2 := hi _ ⟨by norm_num, le_rfl⟩
  have hS2 : 2 < S := by
    by_contra h
    exact (not_lt_of_ge hzS) (hi S ⟨hS, le_of_not_gt h⟩)
  let Z : Set ℝ := Icc 2 S ∩ z ⁻¹' {0}
  have hcont : ContinuousOn z (Icc 2 S) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
  have hcompact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' hS2.le hcont ⟨hzS, h2.le⟩
  have hne : Z.Nonempty := ⟨t, ht, hzt⟩
  obtain ⟨r, hr⟩ := hcompact.exists_isLeast hne
  have hr2 : 2 ≤ r := hr.1.1.1
  have hrS : r ≤ S := hr.1.1.2
  have hzr : z r = 0 := hr.1.2
  have hr2' : 2 < r := lt_of_le_of_ne hr2 (by intro h; subst r; linarith)
  refine ⟨r, hr2', hzr, ?_⟩
  intro s hs
  by_cases hs2 : s ≤ 2
  · exact hi s ⟨hs.1, hs2⟩
  · by_contra h
    have hz : z s ≤ 0 := le_of_not_gt h
    have hcs : ContinuousOn z (Icc 2 s) := hc.mono (by intro t ht; change 1 ≤ t; linarith [ht.1])
    obtain ⟨t, ht, hzt⟩ := intermediate_value_Icc' (le_of_not_ge hs2) hcs ⟨hz, h2.le⟩
    have htr : r ≤ t := hr.2 ⟨⟨ht.1, by linarith [ht.2, hs.2]⟩, hzt⟩
    linarith [ht.2, hs.2]

theorem no_first_zero {a c : ℝ → ℝ} {r : ℝ} (hr : 2 < r)
    (ha : ContinuousOn a (Ici 1)) (har : a r = 0)
    (hcprev : ∀ s ∈ Ico 1 r, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hd : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hlim : Tendsto a atTop (𝓝 0)) : False := by
  let b : ℝ → ℝ := fun s => -a s
  have hbc : ContinuousOn b (Ici r) := ha.neg.mono (by intro t ht; change 1 ≤ t; exact le_trans (by linarith) ht)
  have hbder : ∀ s, 2 < s → HasDerivAt (fun t => t * b t) (c (s - 1)) s := by
    intro s hs
    convert! (hd s hs).neg using 1 <;> simp [b]
    rfl
  have hbi : ∀ s ∈ Ioc r (r + 1), 0 < b s := by
    intro s hs
    have hm : StrictMonoOn (fun t => t * b t) (Icc r s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (continuousOn_id.mul (hbc.mono (fun _ ht => ht.1)))
      intro t ht
      rw [interior_Icc] at ht
      change 0 < deriv (fun t => t * b t) t
      rw [(hbder t (by linarith [ht.1])).deriv]
      exact hcprev _ ⟨by linarith [ht.1], by linarith [ht.2, hs.2]⟩
    have hmass := hm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    have hbr : b r = 0 := by simp [b, har]
    change r * b r < s * b s at hmass
    rw [hbr, mul_zero] at hmass
    exact (mul_pos_iff_of_pos_left (by linarith [hs.1] : 0 < s)).mp hmass
  apply feedback_not_tendsto_zero (d := fun s => a s + c s) (by linarith) hbc
    (by simp [b, har]) hbi (fun s hs => hsum s (by linarith)) ?_
  · simpa only [b, neg_zero] using hlim.neg
  · intro s hs
    convert! hbder s (by linarith) using 1
    dsimp [b]
    ring

theorem paired_pos {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Ici 1)) (hc : ContinuousOn c (Ici 1))
    (hai : ∀ s ∈ Icc 1 2, 0 < a s) (hci : ∀ s ∈ Icc 1 2, 0 < c s)
    (hsum : ∀ s, 1 ≤ s → 0 < a s + c s)
    (hda : ∀ s, 2 < s → HasDerivAt (fun t => t * a t) (-c (s - 1)) s)
    (hdc : ∀ s, 2 < s → HasDerivAt (fun t => t * c t) (-a (s - 1)) s)
    (hla : Tendsto a atTop (𝓝 0)) (hlc : Tendsto c atTop (𝓝 0)) :
    ∀ s, 1 ≤ s → 0 < a s ∧ 0 < c s := by
  intro S hS
  by_contra h
  have hbad : min (a S) (c S) ≤ 0 := by
    exact le_of_not_gt (fun hpos => h (lt_min_iff.mp hpos))
  obtain ⟨r, hr, hzero, hpre⟩ := first_zero_of_nonpos (ha.inf hc)
    (fun s hs => lt_min (hai s hs) (hci s hs)) hS hbad
  by_cases harc : a r ≤ c r
  · have har : a r = 0 := by simpa only [min_eq_left harc] using hzero
    exact no_first_zero hr ha har (fun s hs => (lt_min_iff.mp (hpre s hs)).2) hsum hda hla
  · have hcr : c r = 0 := by simpa only [min_eq_right (le_of_not_ge harc)] using hzero
    exact no_first_zero hr hc hcr (fun s hs => (lt_min_iff.mp (hpre s hs)).1)
      (fun s hs => by simpa only [add_comm] using hsum s hs) hdc hlc

end NumberTheoryLean.PairedDeficitPositivity

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open scoped BigOperators

namespace ErdosAverageCertificates

def PairwiseCoprime (A : Finset ℕ) : Prop :=
  (A : Set ℕ).Pairwise Nat.Coprime

def Admissible (n : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Ico 1 n ∧ PairwiseCoprime A

def shiftedWeightQ (n : ℕ) (A : Finset ℕ) : ℚ :=
  ∑ a ∈ A, 1 / ((n - a : ℕ) : ℚ)

noncomputable def admissibleSets (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.Ico 1 n).powerset.filter (Admissible n)

@[simp]
theorem mem_admissibleSets {n : ℕ} {A : Finset ℕ} :
    A ∈ admissibleSets n ↔ Admissible n A := by
  simp [admissibleSets, Admissible]

@[simp]
theorem empty_admissible (n : ℕ) : Admissible n ∅ := by
  simp [Admissible, PairwiseCoprime]

theorem admissibleSets_nonempty (n : ℕ) : (admissibleSets n).Nonempty :=
  ⟨∅, by simp⟩

noncomputable def attainableWeights (n : ℕ) : Finset ℚ := by
  classical
  exact (admissibleSets n).image (shiftedWeightQ n)

theorem attainableWeights_nonempty (n : ℕ) : (attainableWeights n).Nonempty := by
  refine ⟨0, ?_⟩
  refine Finset.mem_image.mpr ⟨∅, ?_, ?_⟩
  · exact mem_admissibleSets.mpr (empty_admissible n)
  · simp [shiftedWeightQ]

noncomputable def extremalQ (n : ℕ) : ℚ :=
  (attainableWeights n).max' (attainableWeights_nonempty n)

noncomputable def extremal (n : ℕ) : ℝ :=
  extremalQ n

theorem exists_extremizer (n : ℕ) :
    ∃ A : Finset ℕ, Admissible n A ∧ shiftedWeightQ n A = extremalQ n := by
  have hmax : extremalQ n ∈ attainableWeights n := by
    exact Finset.max'_mem _ _
  obtain ⟨A, hA, hw⟩ := Finset.mem_image.mp hmax
  exact ⟨A, mem_admissibleSets.mp hA, hw⟩

theorem shiftedWeightQ_le_extremalQ {n : ℕ} {A : Finset ℕ}
    (hA : Admissible n A) : shiftedWeightQ n A ≤ extremalQ n := by
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨A, mem_admissibleSets.mpr hA, rfl⟩

def IsRough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

@[simp]
theorem one_isRough (y : ℕ) : IsRough 1 y :=
  Or.inl rfl

theorem isRough_of_minFac_lt {m y : ℕ} (h : y < m.minFac) :
    IsRough m y := by
  right
  intro p hp hpm
  exact h.trans_le (Nat.minFac_le_of_dvd hp.two_le hpm)

theorem minFac_lt_of_isRough {m y : ℕ} (hm : m ≠ 1) (h : IsRough m y) :
    y < m.minFac := by
  rcases h with h_one | h_divisors
  · exact (hm h_one).elim
  exact h_divisors m.minFac (Nat.minFac_prime hm) (Nat.minFac_dvd m)

theorem isRough_iff_minFac {m y : ℕ} (hm : m ≠ 1) :
    IsRough m y ↔ y < m.minFac :=
  ⟨minFac_lt_of_isRough hm, isRough_of_minFac_lt⟩

noncomputable def roughCount (x y : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 x).filter fun m ↦ IsRough m y).card

noncomputable def selfRoughSet (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter fun a ↦ IsRough a (n - a)

noncomputable def selfRoughSumQ (n : ℕ) : ℚ :=
  shiftedWeightQ n (selfRoughSet n)

end ErdosAverageCertificates

end

section

open scoped BigOperators

namespace ErdosAverageCertificates

noncomputable section

noncomputable def roughSet (x y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 x).filter fun m ↦ IsRough m y

@[simp]
theorem mem_roughSet {x y m : ℕ} :
    m ∈ roughSet x y ↔ 1 ≤ m ∧ m ≤ x ∧ IsRough m y := by
  classical
  simp [roughSet, and_assoc]

theorem roughCount_eq_card (x y : ℕ) :
    roughCount x y = (roughSet x y).card := by
  rfl

noncomputable def roughLayer (x y z : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ y < m.minFac ∧ m.minFac ≤ z

@[simp]
theorem mem_roughLayer {x y z m : ℕ} :
    m ∈ roughLayer x y z ↔
      2 ≤ m ∧ m ≤ x ∧ y < m.minFac ∧ m.minFac ≤ z := by
  classical
  simp [roughLayer, and_assoc]

noncomputable def leastPrimeFiber (x p : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 x).filter fun m ↦ m.minFac = p

@[simp]
theorem mem_leastPrimeFiber {x p m : ℕ} :
    m ∈ leastPrimeFiber x p ↔ 2 ≤ m ∧ m ≤ x ∧ m.minFac = p := by
  classical
  simp [leastPrimeFiber, and_assoc]

def layerPrimes (y z : ℕ) : Finset ℕ :=
  (Finset.Ioc y z).filter Nat.Prime

@[simp]
theorem mem_layerPrimes {y z p : ℕ} :
    p ∈ layerPrimes y z ↔ y < p ∧ p ≤ z ∧ p.Prime := by
  simp [layerPrimes, and_assoc]

theorem minFac_mul_eq_left_of_prime_of_rough {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) (hrough : IsRough k (p - 1)) :
    (p * k).minFac = p := by
  have hprod : p * k ≠ 1 := by
    have hpk : 2 * 1 ≤ p * k := Nat.mul_le_mul hp.two_le hk
    have : 2 ≤ p * k := by simpa using hpk
    omega
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p k)
  · have hqprime : (p * k).minFac.Prime := Nat.minFac_prime hprod
    have hqdiv : (p * k).minFac ∣ p * k := Nat.minFac_dvd (p * k)
    rcases hqprime.dvd_mul.mp hqdiv with hqp | hqk
    · exact le_of_eq (Nat.prime_dvd_prime_iff_eq hqprime hp |>.mp hqp).symm
    · rcases hrough with hk_one | hk_divisors
      · subst k
        simpa using (le_of_eq hp.minFac_eq.symm)
      · have := hk_divisors (p * k).minFac hqprime hqk
        omega

theorem rough_of_minFac_eq_prime {m p : ℕ}
    (_hm : 2 ≤ m) (_hp : p.Prime) (hmin : m.minFac = p) :
    IsRough (m / p) (p - 1) := by
  right
  intro q hq hqdiv
  have hpdiv : p ∣ m := by simpa [hmin] using Nat.minFac_dvd m
  have hrecover : p * (m / p) = m := Nat.mul_div_cancel' hpdiv
  have hqdivm : q ∣ m := by
    rw [← hrecover]
    exact dvd_mul_of_dvd_right hqdiv p
  have hle : p ≤ q := by
    rw [← hmin]
    exact Nat.minFac_le_of_dvd hq.two_le hqdivm
  have hq2 : 2 ≤ q := hq.two_le
  omega

theorem card_leastPrimeFiber_eq_roughCount {x p : ℕ} (hp : p.Prime) :
    (leastPrimeFiber x p).card = roughCount (x / p) (p - 1) := by
  rw [roughCount_eq_card]
  symm
  apply Finset.card_bij (fun k _ ↦ p * k)
  · intro k hk
    rw [mem_leastPrimeFiber]
    have hk' := mem_roughSet.mp hk
    refine ⟨?_, ?_, minFac_mul_eq_left_of_prime_of_rough hp hk'.1 hk'.2.2⟩
    · have hpk : 2 * 1 ≤ p * k := Nat.mul_le_mul hp.two_le hk'.1
      simpa using hpk
    · have hmul : k * p ≤ x :=
        (Nat.le_div_iff_mul_le hp.pos).mp hk'.2.1
      simpa [mul_comm] using hmul
  · intro k₁ hk₁ k₂ hk₂ hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  · intro m hm
    have hm' := mem_leastPrimeFiber.mp hm
    have hpdiv : p ∣ m := by
      simpa [hm'.2.2] using Nat.minFac_dvd m
    refine ⟨m / p, ?_, ?_⟩
    · rw [mem_roughSet]
      refine ⟨?_, Nat.div_le_div_right hm'.2.1,
        rough_of_minFac_eq_prime hm'.1 hp hm'.2.2⟩
      exact Nat.div_pos (by
        rw [← hm'.2.2]
        exact Nat.minFac_le (by omega)) hp.pos
    · exact Nat.mul_div_cancel' hpdiv

theorem roughSet_eq_union_layer {x y z : ℕ} (hyz : y ≤ z) :
    roughSet x y = roughSet x z ∪ roughLayer x y z := by
  classical
  ext m
  by_cases hm1 : m = 1
  · subst m
    simp
  have hmrough_y : IsRough m y ↔ y < m.minFac := isRough_iff_minFac hm1
  have hmrough_z : IsRough m z ↔ z < m.minFac := isRough_iff_minFac hm1
  by_cases hmx : 1 ≤ m ∧ m ≤ x
  · have hm2 : 2 ≤ m := by omega
    simp only [mem_roughSet, Finset.mem_union, mem_roughLayer, hmrough_y,
      hmrough_z, hmx.1, hmx.2, hm2, true_and]
    omega
  · simp only [mem_roughSet, Finset.mem_union, mem_roughLayer, hmrough_y,
      hmrough_z]
    omega

theorem roughSet_disjoint_layer (x y z : ℕ) :
    Disjoint (roughSet x z) (roughLayer x y z) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmrough hmlayer
  have hm1 : m ≠ 1 := by
    have := (mem_roughLayer.mp hmlayer).1
    omega
  have hzlt : z < m.minFac :=
    (isRough_iff_minFac hm1).mp (mem_roughSet.mp hmrough).2.2
  exact (not_lt_of_ge (mem_roughLayer.mp hmlayer).2.2.2) hzlt

theorem roughCount_eq_add_layer {x y z : ℕ} (hyz : y ≤ z) :
    roughCount x y = roughCount x z + (roughLayer x y z).card := by
  simp only [roughCount_eq_card, roughSet_eq_union_layer hyz,
    Finset.card_union_of_disjoint (roughSet_disjoint_layer x y z)]

theorem roughLayer_mapsTo_layerPrimes {x y z : ℕ} :
    (roughLayer x y z : Set ℕ).MapsTo Nat.minFac (layerPrimes y z) := by
  intro m hm
  have hm' := mem_roughLayer.mp hm
  exact mem_layerPrimes.mpr
    ⟨hm'.2.2.1, hm'.2.2.2, Nat.minFac_prime (by omega)⟩

theorem roughLayer_fiber_eq {x y z p : ℕ} (hp : p ∈ layerPrimes y z) :
    {m ∈ roughLayer x y z | m.minFac = p} = leastPrimeFiber x p := by
  classical
  ext m
  have hp' := mem_layerPrimes.mp hp
  simp only [Finset.mem_filter, mem_roughLayer, mem_leastPrimeFiber]
  constructor
  · rintro ⟨⟨hm2, hmx, -, -⟩, hmin⟩
    exact ⟨hm2, hmx, hmin⟩
  · rintro ⟨hm2, hmx, hmin⟩
    exact ⟨⟨hm2, hmx, hmin ▸ hp'.1, hmin ▸ hp'.2.1⟩, hmin⟩

theorem card_roughLayer_eq_sum_roughCount (x y z : ℕ) :
    (roughLayer x y z).card =
      ∑ p ∈ layerPrimes y z, roughCount (x / p) (p - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise roughLayer_mapsTo_layerPrimes]
  apply Finset.sum_congr rfl
  intro p hp
  rw [roughLayer_fiber_eq hp, card_leastPrimeFiber_eq_roughCount
    (mem_layerPrimes.mp hp).2.2]

theorem roughCount_buchstab_recursion {x y z : ℕ} (hyz : y ≤ z) :
    roughCount x y = roughCount x z +
      ∑ p ∈ layerPrimes y z, roughCount (x / p) (p - 1) := by
  rw [roughCount_eq_add_layer hyz, card_roughLayer_eq_sum_roughCount]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI


/-
This file has been adapted from an external source.
An attribution header has been generated because the source file did not contain a copyright header.
The applicable license information is stated below.
-/

/-
Generated attribution header: the source file did not contain a copyright header.
This file is adapted from PrimeNumberTheoremAnd.IEANTN.PVIdentity.
Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/c39a751132c88b6e8080b74c74023fd95b3d8be0/PrimeNumberTheoremAnd/IEANTN/PVIdentity.lean
License: Apache License 2.0.

This code has been modified.
-/


namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology Finset
open scoped NNReal ENNReal

lemma integral_exp_div_neg_eq {ε : ℝ} (hε : 0 < ε) :
    ∫ u in (-1/ε)..(-ε), exp u / u = -(∫ t in ε..(1/ε), exp (-t) / t) := by
  have _ := hε
  have h_subst : ∫ u in (-1 / ε)..(-ε), Real.exp u / u = ∫ t in (ε : ℝ)..1 / ε, Real.exp (-t) / (-t) := by
    have h_sub : ∀ a b : ℝ, ∫ u in a..b, Real.exp u / u = ∫ t in (-b)..(-a), Real.exp (-t) / (-t) := by
      norm_num [ ← intervalIntegral.integral_comp_neg ]
    grind;
  simpa [ div_neg ] using h_subst

lemma integral_exp_div_split {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, exp u / u = (∫ u in a..b, (exp u - 1) / u) + (log b - log a) := by
  simp +decide [ sub_div ];
  rw [ intervalIntegral.integral_sub ];
  · rw [ integral_inv_of_pos, Real.log_div ] <;> linarith;
  · exact ContinuousOn.intervalIntegrable ( by exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id <| by linarith [ Set.mem_Icc.mp <| by simpa [ hab ] using hu ] ) ..;
  · apply_rules [ ContinuousOn.intervalIntegrable ];
    exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.inv₀ continuousAt_id ( by cases Set.mem_uIcc.mp hx <;> linarith )

lemma integrableOn_one_sub_exp_neg_div :
    IntegrableOn (fun t => (1 - exp (-t)) / t) (Ioc 0 1) := by

  have h_bound : ∀ t ∈ Set.Ioc 0 1, (1 - Real.exp (-t)) / t ≤ 1 := by
    exact fun t ht => by rw [ div_le_iff₀ ht.1 ] ; linarith [ Real.add_one_le_exp ( -t ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun t => 1, by norm_num, by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( measurable_const.sub ( Real.continuous_exp.measurable.comp ( measurable_neg ) ) ) measurable_id' ), Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun t ht => by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ ht.1, ht.2 ] ) ht.1.le ) ] ; exact h_bound t ht ]

lemma integrableOn_exp_neg_div_Ioi :
    IntegrableOn (fun t => exp (-t) / t) (Ioi 1) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 1) := by
    exact MeasureTheory.IntegrableOn.mono_set ( by exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero ) ) ( Set.Ioi_subset_Ioi zero_le_one );
  refine' h_integrable.mono' _ _;
  · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( ContinuousAt.rexp ( continuousAt_id.neg ) ) continuousAt_id ( by linarith [ ht.out ] ) ) ) measurableSet_Ioi;
  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ) ] ; exact div_le_self ( Real.exp_pos _ |> le_of_lt ) ( by linarith [ hx.out ] ) ;

lemma integrableOn_exp_sub_one_div {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun u => (exp u - 1) / u) (Ioc 0 y) := by
  have _ := hy
  have h_bounded : ∀ u ∈ Set.Ioc 0 y, |(Real.exp u - 1) / u| ≤ Real.exp y := by
    norm_num [ abs_div ];
    intro u hu huy; rw [ abs_of_nonneg ( sub_nonneg_of_le ( Real.one_le_exp hu.le ) ), abs_of_nonneg hu.le ] ; rw [ div_le_iff₀ hu ] ; nlinarith [ Real.exp_pos u, Real.exp_le_exp.2 huy, Real.exp_neg u, mul_inv_cancel₀ ( ne_of_gt ( Real.exp_pos u ) ), Real.add_one_le_exp u, Real.add_one_le_exp ( -u ) ] ;
  refine' MeasureTheory.Integrable.mono' _ _ _;
  exacts [ fun u => Real.exp y, by norm_num, by exact Measurable.aestronglyMeasurable ( by exact Measurable.div ( Real.continuous_exp.measurable.sub measurable_const ) measurable_id' ), Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun u hu => h_bounded u hu ]

lemma tendsto_integral_one_sub_exp_neg_div :
    Tendsto (fun ε => ∫ t in ε..1, (1 - exp (-t)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t)) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => (1 - Real.exp (-t)) / t) (Set.Ioc 0 1) := by
    exact integrableOn_one_sub_exp_neg_div;

  have h_cont : ContinuousOn (fun ε => ∫ t in (ε)..1, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
    have h_cont : ContinuousOn (fun ε => ∫ t in (1 : ℝ)..ε, (1 - Real.exp (-t)) / t) (Set.Icc 0 1) := by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ] <;> aesop;
    exact ContinuousOn.congr ( h_cont.fun_neg ) fun x hx => by rw [ ← intervalIntegral.integral_symm ] ;
  have := h_cont 0 ( by norm_num );
  convert this.tendsto.mono_left _ using 2 ; norm_num [ Set.Ioi_subset_Ici_self ];
  exact nhdsWithin_mono _ <| Set.Ioi_subset_Ici_self

lemma tendsto_integral_exp_neg_div_Ioi :
    Tendsto (fun ε => ∫ t in (1:ℝ)..(1/ε), exp (-t) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in Ioi (1:ℝ), exp (-t) / t)) := by

  simp at * ; have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) / t) (Set.Ioi 1) := by
    exact integrableOn_exp_neg_div_Ioi;
  apply_rules [ MeasureTheory.intervalIntegral_tendsto_integral_Ioi ];
  norm_num [ Filter.Tendsto ]

lemma tendsto_integral_exp_sub_one_div {y : ℝ} (hy : 0 < y) :
    Tendsto (fun ε => ∫ u in ε..y, (exp u - 1) / u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in (0:ℝ)..y, (exp u - 1) / u)) := by

  have h_integrable : MeasureTheory.IntegrableOn (fun u => (Real.exp u - 1) / u) (Set.Ioc 0 y) := by
    exact integrableOn_exp_sub_one_div hy;

  obtain ⟨M, hM⟩ : ∃ M > y, True := by
    exact ⟨ y + 1, by linarith, trivial ⟩;

  have h_cont : ContinuousOn (fun ε => ∫ u in ε..y, (Real.exp u - 1) / u) (Set.Icc 0 M) := by
    have h_integrable_M : MeasureTheory.IntegrableOn (fun u => (Real.exp u - 1) / u) (Set.Ioc 0 M) := by
      have h_integrable_M : MeasureTheory.IntegrableOn (fun u => (Real.exp u - 1) / u) (Set.Ioc y M) := by
        exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( ContinuousAt.sub ( Real.continuous_exp.continuousAt ) continuousAt_const ) continuousAt_id <| by linarith [ hu.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
      convert h_integrable.union h_integrable_M using 1 ; rw [ Set.Ioc_union_Ioc_eq_Ioc ] <;> linarith;
    have h_cont : ContinuousOn (fun ε => ∫ u in (y)..ε, (Real.exp u - 1) / u) (Set.Icc 0 M) := by
      intro ε hε; apply_rules [ intervalIntegral.continuousWithinAt_primitive ] ; aesop;
      rw [ min_eq_right hy.le, max_eq_right hM.1.le ] ; rw [ intervalIntegrable_iff_integrableOn_Ioc_of_le ( by linarith ) ] ; aesop;
    exact ContinuousOn.congr ( h_cont.fun_neg ) fun x hx => by rw [ ← intervalIntegral.integral_symm ] ;
  have := h_cont 0 ⟨ by norm_num, by linarith ⟩;
  convert this.tendsto.mono_left _ using 2;
  norm_num [ nhdsWithin, Filter.mem_inf_principal ];
  exact Filter.eventually_of_mem ( Iio_mem_nhds <| show 0 < M by linarith ) fun x hx => fun hx' => ⟨ le_of_lt hx', le_of_lt hx ⟩

lemma eulerMascheroni_eq_integral :
    eulerMascheroniConstant =
      (∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t := by

  have h_gamma_deriv : Real.eulerMascheroniConstant = -∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by
    have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t := by

      have h_gamma_deriv : deriv Real.Gamma 1 = ∫ t in Set.Ioi 0, t^0 * Real.exp (-t) * Real.log t := by
        have h_def : ∀ s > 0, Real.Gamma s = ∫ t in Set.Ioi 0, t^(s-1) * Real.exp (-t) := by
          exact fun s hs => by rw [ Real.Gamma_eq_integral hs ] ; congr; ext; ring;

        have h_dominated : Filter.Tendsto (fun h => ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ t in Set.Ioi 0, Real.log t * Real.exp (-t))) := by

          have h_dominate : ∀ h ∈ Set.Ioo 0 1, ∀ t ∈ Set.Ioi 0, abs ((t^h - 1) / h * Real.exp (-t)) ≤ abs (Real.log t) * Real.exp (-t) * (t + 1) := by
            intros h hh t ht
            have h_abs : abs ((t^h - 1) / h) ≤ abs (Real.log t) * (t + 1) := by

              obtain ⟨c, hc⟩ : ∃ c ∈ Set.Ioo 0 h, t^h - 1 = h * t^c * Real.log t := by

                have h_mean_value : ∃ c ∈ Set.Ioo 0 h, deriv (fun x => t^x) c = (t^h - 1) / h := by
                  have := exists_deriv_eq_slope ( f := fun x => t ^ x ) hh.1;
                  simpa using this ( continuousOn_of_forall_continuousAt fun x hx => by exact ContinuousAt.rpow continuousAt_const continuousAt_id <| Or.inl <| by linarith [ ht.out ] ) ( fun x hx => by exact DifferentiableAt.differentiableWithinAt <| by exact DifferentiableAt.rpow ( differentiableAt_const _ ) differentiableAt_id <| by linarith [ ht.out ] );
                norm_num [ Real.rpow_def_of_pos ht, mul_assoc, mul_comm, mul_left_comm ] at *;
                exact h_mean_value.imp fun x hx => ⟨ hx.1, by rw [ hx.2, mul_div_cancel₀ _ hh.1.ne' ] ⟩;
              by_cases h_zero : h = 0 <;> simp_all +decide [ abs_mul, mul_assoc, mul_comm ];
              by_cases h₂ : t ≤ 1;
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_one ht.le h₂ ( by linarith ) ) ( by linarith ) ) ( abs_nonneg _ );
              · exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.rpow_nonneg ht.le _ ) ] ; exact le_trans ( Real.rpow_le_rpow_of_exponent_le ( by linarith ) ( show c ≤ 1 by linarith ) ) ( by norm_num ) ) ( abs_nonneg _ );
            rw [ abs_mul, abs_of_nonneg ( Real.exp_pos _ |> LT.lt.le ) ] ; nlinarith [ Real.exp_pos ( -t ) ];

          have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * (t + 1)) (Set.Ioi 0) := by
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t) * t) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 0) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * abs (Real.log t)) (Set.Ioc 0 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.log t) (Set.Ioc 0 1) := by
                      exact Continuous.integrableOn_Ioc ( Real.continuous_mul_log );
                    refine' h_integrable.norm.congr _;
                    filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le ] ;
                  refine' h_integrable.mono' _ _;
                  · exact MeasureTheory.AEStronglyMeasurable.mul ( MeasureTheory.AEStronglyMeasurable.mul ( measurable_id.aestronglyMeasurable ) ( Real.continuous_exp.comp_aestronglyMeasurable ( measurable_neg.aestronglyMeasurable ) ) ) ( Real.measurable_log.norm.aestronglyMeasurable );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ht.1.le ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_right ( mul_le_of_le_one_right ht.1.le ( Real.exp_le_one_iff.mpr ( neg_nonpos.mpr ht.1.le ) ) ) ( abs_nonneg _ ) ;
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * abs (Real.log t)) (Set.Ioi 1) := by
                  have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t) * t) (Set.Ioi 1) := by
                    have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t^2 * Real.exp (-t)) (Set.Ioi 1) := by
                      have h_gamma : ∫ t in Set.Ioi 0, t^2 * Real.exp (-t) = Real.Gamma 3 := by
                        rw [ h_def ] <;> norm_num;
                      exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_gamma; rw [ MeasureTheory.integral_undef h_gamma ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                    exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
                  refine' h_integrable.mono' _ _;
                  · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( measurable_id.mul ( Real.continuous_exp.measurable.comp measurable_neg ) ) ( Real.measurable_log.norm ) );
                  · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( mul_nonneg ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ( abs_nonneg _ ) ) ] ; exact mul_le_mul_of_nonneg_left ( by rw [ abs_of_nonneg ( Real.log_nonneg ( by linarith [ ht.out ] ) ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( mul_nonneg ( by linarith [ ht.out ] ) ( Real.exp_nonneg _ ) ) ;
                convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => t * Real.exp ( -t ) * |log t| ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
              exact h_integrable.congr_fun ( fun x hx => by ring ) measurableSet_Ioi;
            have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 0) := by
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioc 0 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t)) (Set.Ioc 0 1) := by
                  have h_integrable : ∫ t in Set.Ioc 0 1, abs (Real.log t) = 1 := by
                    rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => abs_of_nonpos ( Real.log_nonpos hx.1.le hx.2 ), ← intervalIntegral.integral_of_le ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; norm_num );
                refine' h_integrable.mono' _ _;
                · exact MeasureTheory.AEStronglyMeasurable.mul ( h_integrable.aestronglyMeasurable ) ( Continuous.aestronglyMeasurable ( by continuity ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with t ht using by simpa [ abs_mul ] using mul_le_mul_of_nonneg_left ( Real.exp_le_one_iff.mpr <| neg_nonpos.mpr ht.1.le ) <| abs_nonneg <| Real.log t;
              have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => abs (Real.log t) * Real.exp (-t)) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun t : ℝ => t * Real.exp (-t)) (Set.Ioi 1) := by
                  have := @integral_rpow_mul_exp_neg_rpow 1;
                  specialize @this 1 ; norm_num at this;
                  exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by exact ( by exact ( by exact ( by exact ( by exact by contrapose! this; rw [ MeasureTheory.integral_undef this ] ; norm_num ) ) ) ) ) ) ( Set.Ioi_subset_Ioi zero_le_one );
                refine' h_integrable.mono' _ _;
                · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Real.measurable_log.norm ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
                · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_of_nonneg ( by positivity ) ] ; exact mul_le_mul_of_nonneg_right ( by rw [ abs_of_nonneg ( Real.log_nonneg ht.out.le ) ] ; exact le_trans ( Real.log_le_sub_one_of_pos ( by linarith [ ht.out ] ) ) ( by linarith [ ht.out ] ) ) ( by positivity ) ;
              convert MeasureTheory.IntegrableOn.union ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioc 0 1 ) volume› ‹IntegrableOn ( fun t : ℝ => |Real.log t| * Real.exp ( -t ) ) ( Set.Ioi 1 ) volume› using 1 ; norm_num;
            simp_all +decide [ mul_add ];
            exact MeasureTheory.Integrable.add ‹_› ‹_›;
          refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
          refine' fun t => |Real.log t| * Real.exp ( -t ) * ( t + 1 );
          · filter_upwards [ self_mem_nhdsWithin ] with n hn using Measurable.aestronglyMeasurable ( by exact Measurable.mul ( Measurable.div_const ( by exact Measurable.sub ( measurable_id.pow_const _ ) measurable_const ) _ ) ( Real.continuous_exp.measurable.comp measurable_neg ) );
          · filter_upwards [ Ioo_mem_nhdsGT zero_lt_one ] with h hh using Filter.eventually_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) fun t ht => h_dominate h hh t ht;
          · exact h_integrable;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;
            refine' Filter.Tendsto.mul _ tendsto_const_nhds;
            simpa [ div_eq_inv_mul, Real.rpow_def_of_pos ht ] using HasDerivAt.tendsto_slope_zero_right ( HasDerivAt.sub ( HasDerivAt.exp ( HasDerivAt.const_mul ( Real.log t ) ( hasDerivAt_id 0 ) ) ) ( hasDerivAt_const 0 1 ) );

        have h_deriv : Filter.Tendsto (fun h => (Real.Gamma (1 + h) - Real.Gamma 1) / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv Real.Gamma 1)) := by
          have h_deriv : HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1 := by
            exact DifferentiableAt.hasDerivAt ( Real.differentiableAt_Gamma fun m => by linarith );
          simpa [ div_eq_inv_mul ] using h_deriv.tendsto_slope_zero_right;

        have h_gamma_def : ∀ h > 0, (Real.Gamma (1 + h) - Real.Gamma 1) / h = ∫ t in Set.Ioi 0, (t^h - 1) / h * Real.exp (-t) := by
          intro h hh; rw [ h_def ( 1 + h ) ( by linarith ), h_def 1 zero_lt_one ] ; simp +decide [ sub_mul, div_mul_eq_mul_div, MeasureTheory.integral_div ] ;
          rw [ MeasureTheory.integral_sub ] <;> norm_num [ integral_exp_Iic ];
          · have := @integral_rpow_mul_exp_neg_rpow 1;
            exact ( by have := @this h ( by norm_num ) ( by linarith ) ; exact ( by contrapose! this; rw [ MeasureTheory.integral_undef ( by aesop ) ] ; positivity ) );
          · exact MeasureTheory.integrable_of_integral_eq_one ( by simpa using integral_exp_neg_Ioi_zero );
        simpa [ mul_assoc, mul_comm, mul_left_comm ] using tendsto_nhds_unique h_deriv ( h_dominated.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => h_gamma_def x hx ▸ rfl );
      aesop;
    rw [ ← h_gamma_deriv, Real.eulerMascheroniConstant_eq_neg_deriv ];

  have h_split : ∫ t in Set.Ioi 0, Real.exp (-t) * Real.log t = (∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t) + (∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t) := by
    rw [ ← MeasureTheory.setIntegral_union ] <;> norm_num;
    · have h_integrable : MeasureTheory.IntegrableOn (fun t => Real.log t) (Set.Ioc 0 1) := by
        rw [ ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one ];
        norm_num +zetaDelta at *;
      refine' h_integrable.norm.mono' _ _;
      · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) h_integrable.aestronglyMeasurable;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ norm_mul, Real.norm_of_nonneg ( Real.exp_pos _ |> le_of_lt ) ] ; exact mul_le_of_le_one_left ( norm_nonneg _ ) ( Real.exp_le_one_iff.mpr <| by linarith [ hx.1, hx.2 ] ) ;
    ·
      have h_conv : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Set.Ioi 1) := by
        have h_integrable : ∫ t in Set.Ioi 0, Real.exp (-t) * t = Real.Gamma 2 := by
          rw [ Real.Gamma_eq_integral ] <;> norm_num;
        exact MeasureTheory.IntegrableOn.mono_set ( by exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity ) ) ( Set.Ioi_subset_Ioi zero_le_one );
      refine' h_conv.mono' _ _;
      · exact ContinuousOn.aestronglyMeasurable ( fun t ht => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.mul ( ContinuousAt.rexp ( continuousAt_id.neg ) ) ( Real.continuousAt_log ( by linarith [ ht.out ] ) ) ) ) measurableSet_Ioi;
      · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht using by rw [ Real.norm_eq_abs, abs_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg ht.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans ht.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;

  have h_log_zero_one : ∫ t in Set.Ioc 0 1, Real.exp (-t) * Real.log t = -∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s := by
    have h_log_zero_one : ∀ t ∈ Set.Ioc 0 1, Real.log t = -∫ s in t..1, 1 / s := by
      intro t ht; rw [ integral_one_div_of_pos ] <;> aesop;
    rw [ ← MeasureTheory.integral_neg ] ; exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ h_log_zero_one x hx ] ; simp +decide [ div_eq_mul_inv, mul_comm ] ;

  have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ s in Set.Ioc 0 1, ∫ t in Set.Ioc 0 s, Real.exp (-t) / s := by
    have h_fubini : ∫ t in Set.Ioc 0 1, ∫ s in t..1, Real.exp (-t) / s = ∫ t in Set.Ioc 0 1, ∫ s in Set.Ioc 0 1, (if t ≤ s then Real.exp (-t) / s else 0) := by
      refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => _;
      rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      rw [ intervalIntegral.integral_of_le ht.2 ];
      rw [ ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
      grind;
    rw [ h_fubini, ← MeasureTheory.integral_integral_swap ];
    · norm_num [ ← MeasureTheory.integral_indicator, Set.indicator_apply ];
      grind +splitImp;
    · rw [ MeasureTheory.integrable_prod_iff ];
      · field_simp;
        constructor;
        · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
          refine' MeasureTheory.Integrable.indicator _ _;
          · exact Continuous.integrableOn_Ioc ( by exact Continuous.div_const ( Real.continuous_exp.comp <| ContinuousNeg.continuous_neg ) _ );
          · exact measurableSet_Iic;
        · refine' MeasureTheory.Integrable.congr _ _;
          use fun x => ∫ y in Set.Ioc 0 x, Real.exp ( -y ) / x;
          ·
            have h_inner : ∀ x ∈ Set.Ioc 0 1, ∫ y in Set.Ioc 0 x, Real.exp (-y) / x = (1 - Real.exp (-x)) / x := by
              intro x hx; rw [ ← intervalIntegral.integral_of_le hx.1.le ] ; norm_num [ intervalIntegral.integral_comp_neg ] ;
            rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioc ) fun x hx => h_inner x hx ) ];
            refine' MeasureTheory.Integrable.mono' _ _ _;
            refine' fun x => 1;
            · norm_num;
            · exact ContinuousOn.aestronglyMeasurable ( fun x hx => ContinuousAt.continuousWithinAt ( by exact ContinuousAt.div ( continuousAt_const.sub ( Real.continuous_exp.continuousAt.comp ( ContinuousAt.neg continuousAt_id ) ) ) continuousAt_id ( ne_of_gt hx.1 ) ) ) measurableSet_Ioc;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx using by rw [ Real.norm_of_nonneg ( div_nonneg ( sub_nonneg.2 <| Real.exp_le_one_iff.2 <| by linarith [ hx.1, hx.2 ] ) hx.1.le ) ] ; exact div_le_one_of_le₀ ( by linarith [ hx.1, hx.2, Real.add_one_le_exp ( -x ) ] ) hx.1.le;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioc ] with x hx;
            rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
            congr with y ; split_ifs <;> norm_num;
            · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) hx.1.le ) ];
            · grind +revert;
            · grind;
            · aesop;
      · exact Measurable.aestronglyMeasurable ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) ( by exact Measurable.div ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_snd ) ) measurable_fst ) measurable_const );

  have h_log_one_infty : ∫ t in Set.Ioi 1, Real.exp (-t) * Real.log t = ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s := by
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
    norm_num [ div_eq_mul_inv, ht.out.le ];

  have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi s, Real.exp (-t) / s := by
    have h_fubini_one_infty : ∫ t in Set.Ioi 1, ∫ s in (1 : ℝ)..t, Real.exp (-t) / s = ∫ s in Set.Ioi 1, ∫ t in Set.Ioi 1, Real.exp (-t) / s * (if s ≤ t then 1 else 0) := by
      rw [ ← MeasureTheory.integral_integral_swap ];
      · refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => _;
        rw [ intervalIntegral.integral_of_le ht.out.le, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        rw [ ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
        simp only [ ← ite_and ];
      · rw [ MeasureTheory.integrable_prod_iff ];
        · constructor;
          · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with t ht;

            have h_integrable : MeasureTheory.IntegrableOn (fun y => Real.exp (-t) / y) (Set.Ioc 1 t) := by
              exact ContinuousOn.integrableOn_Icc ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ hx.1 ] ) |> fun h => h.mono_set <| Set.Ioc_subset_Icc_self;
            rw [ ← MeasureTheory.integrable_indicator_iff ( measurableSet_Ioc ) ] at h_integrable;
            rw [ MeasureTheory.integrable_congr ];
            convert h_integrable.restrict;
            filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with y hy using by rw [ Set.indicator_apply ] ; aesop;
          · refine' MeasureTheory.Integrable.congr _ _;
            use fun x => ∫ y in Set.Ioc 1 x, Real.exp ( -x ) / y;
            ·
              have h_inner : ∀ x ∈ Set.Ioi 1, ∫ y in Set.Ioc 1 x, Real.exp (-x) / y = Real.exp (-x) * Real.log x := by
                intro x hx; rw [ ← intervalIntegral.integral_of_le hx.out.le ] ; norm_num [ div_eq_mul_inv, hx.out.le ] ;
              rw [ MeasureTheory.integrable_congr ( Filter.eventuallyEq_of_mem ( MeasureTheory.ae_restrict_mem measurableSet_Ioi ) h_inner ) ];
              have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 1) := by
                have h_integrable : MeasureTheory.IntegrableOn (fun x => Real.exp (-x) * x) (Set.Ioi 0) := by
                  have h_integrable : ∫ x in Set.Ioi 0, Real.exp (-x) * x = Real.Gamma 2 := by
                    rw [ Real.Gamma_eq_integral ] <;> norm_num;
                  exact ( by contrapose! h_integrable; rw [ MeasureTheory.integral_undef h_integrable ] ; positivity );
                exact h_integrable.mono_set <| Set.Ioi_subset_Ioi zero_le_one;
              refine' h_integrable.mono' _ _;
              · exact MeasureTheory.AEStronglyMeasurable.mul ( Continuous.aestronglyMeasurable ( by continuity ) ) ( Real.measurable_log.aestronglyMeasurable );
              · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx using by rw [ Real.norm_of_nonneg ( mul_nonneg ( Real.exp_pos _ |> le_of_lt ) ( Real.log_nonneg hx.out.le ) ) ] ; exact mul_le_mul_of_nonneg_left ( le_trans ( Real.log_le_sub_one_of_pos ( zero_lt_one.trans hx.out ) ) ( by linarith ) ) ( Real.exp_pos _ |> le_of_lt ) ;
            · filter_upwards [ MeasureTheory.ae_restrict_mem measurableSet_Ioi ] with x hx;
              rw [ ← MeasureTheory.integral_indicator, ← MeasureTheory.integral_indicator ] <;> norm_num [ Set.indicator ];
              congr with y ; split_ifs <;> norm_num;
              · rw [ abs_of_nonneg ( div_nonneg ( Real.exp_nonneg _ ) ( by linarith ) ) ];
              · linarith;
              · grind +revert;
              · grind +qlia;
        · exact Measurable.aestronglyMeasurable ( by exact Measurable.mul ( by exact Measurable.mul ( Real.continuous_exp.measurable.comp ( measurable_neg.comp measurable_fst ) ) ( measurable_snd.inv ) ) ( by exact Measurable.ite ( measurableSet_le measurable_snd measurable_fst ) measurable_const measurable_const ) );
    rw [ h_fubini_one_infty ];
    refine' MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun s hs => _;
    rw [ ← MeasureTheory.integral_indicator ( measurableSet_Ioi ), ← MeasureTheory.integral_indicator ( measurableSet_Ioi ) ];
    simp +decide [ Set.indicator ];
    rw [ ← MeasureTheory.integral_congr_ae ];
    filter_upwards [ MeasureTheory.measure_eq_zero_iff_ae_notMem.mp ( MeasureTheory.measure_singleton s ) ] with x hx using by split_ifs <;> cases lt_or_gt_of_ne hx <;> linarith [ hs.out ] ;
  simp_all +decide [ div_eq_mul_inv, ← intervalIntegral.integral_of_le zero_le_one ];
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; norm_num [ MeasureTheory.integral_mul_const, integral_exp_neg_Ioi ] ; ring_nf;
  norm_num [ integral_exp_Iic, ← intervalIntegral.integral_of_le zero_le_one ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ] ; rw [ MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [ ← intervalIntegral.integral_of_le hx.1.le ] ] ; norm_num [ intervalIntegral.integral_comp_neg ] ; ring_nf;
  rw [ intervalIntegral.integral_of_le zero_le_one ]

lemma pv_rewrite {y ε : ℝ} (hy : 0 < y) (hε : 0 < ε) (hε1 : ε < 1) (hεy : ε < y) :
    (∫ u in (-1/ε)..(-ε), exp u / u) + (∫ u in ε..y, exp u / u) =
    (∫ t in ε..1, (1 - exp (-t)) / t) - (∫ t in (1:ℝ)..(1/ε), exp (-t) / t) +
    (∫ u in ε..y, (exp u - 1) / u) + log y := by
  have _ := hy
  have h1 : ∫ u in (-1 / ε)..(-ε), Real.exp u / u = -(∫ t in ε..1 / ε, Real.exp (-t) / t) := by
    exact integral_exp_div_neg_eq hε
  have h2 : ∫ u in ε..y, Real.exp u / u = (∫ v in ε..y, ((Real.exp v) - 1) / v) + Real.log y - Real.log ε := by
    rw [ intervalIntegral.integral_eq_sub_of_hasDerivAt ];
    rotate_right;
    use fun x => ∫ u in ε..x, ( Real.exp u - 1 ) / u + 1 / u;
    · rw [ intervalIntegral.integral_add ] <;> norm_num [ hε, hεy.le ];
      · rw [ Real.log_div ] <;> linarith;
      · apply_rules [ ContinuousOn.intervalIntegrable ];
        exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( ContinuousAt.sub ( Real.continuous_exp.continuousAt ) continuousAt_const ) continuousAt_id ( by cases Set.mem_uIcc.mp hu <;> linarith );
      · exact ContinuousOn.intervalIntegrable ( by exact continuousOn_of_forall_continuousAt fun x hx => ContinuousAt.div continuousAt_const continuousAt_id <| by linarith [ Set.mem_Icc.mp <| by simpa [ hε.le, hεy.le ] using hx ] ) ..;
    · intro x hx; convert HasDerivAt.congr_of_eventuallyEq _ ?_ using 1;
      use fun x => ∫ u in ε..x, Real.exp u / u;
      · apply_rules [ intervalIntegral.integral_hasDerivAt_right ];
        · apply_rules [ ContinuousOn.intervalIntegrable ];
          exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id ( by cases Set.mem_uIcc.mp hu <;> cases Set.mem_uIcc.mp hx <;> linarith );
        · exact Measurable.stronglyMeasurable ( by exact Measurable.mul ( Real.continuous_exp.measurable ) ( measurable_id.inv ) ) |> fun h => h.stronglyMeasurableAtFilter;
        · exact ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id ( by cases Set.mem_uIcc.mp hx <;> linarith );
      · filter_upwards [ lt_mem_nhds ( show x > 0 by cases Set.mem_uIcc.mp hx <;> linarith ) ] with u hu using by refine' intervalIntegral.integral_congr fun v hv => _ ; rw [ sub_div, sub_add_cancel ] ;
    · apply_rules [ ContinuousOn.intervalIntegrable ];
      exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.div ( Real.continuous_exp.continuousAt ) continuousAt_id ( by cases Set.mem_uIcc.mp hu <;> linarith );
  rw [ h1, h2 ] ; ring_nf;
  rw [ intervalIntegral.integral_add ] <;> norm_num ; ring_nf;
  · rw [ integral_inv_of_pos, show ( ∫ u in ( ε : ℝ )..ε⁻¹, Real.exp ( -u ) * u⁻¹ ) = ( ∫ u in ( ε : ℝ )..1, Real.exp ( -u ) * u⁻¹ ) + ( ∫ u in ( 1 : ℝ )..ε⁻¹, Real.exp ( -u ) * u⁻¹ ) from ?_ ] <;> norm_num [ hε, hε1, hεy ] ; ring;
    rw [ intervalIntegral.integral_add_adjacent_intervals ] <;> apply_rules [ ContinuousOn.intervalIntegrable ] <;> exact continuousOn_of_forall_continuousAt fun u hu => ContinuousAt.mul ( ContinuousAt.rexp <| ContinuousAt.neg <| continuousAt_id ) <| ContinuousAt.inv₀ continuousAt_id <| by cases Set.mem_uIcc.mp hu <;> nlinarith [ inv_mul_cancel₀ hε.ne' ] ;
  · apply_rules [ ContinuousOn.intervalIntegrable ];
    exact continuousOn_of_forall_continuousAt fun t ht => ContinuousAt.neg ( ContinuousAt.mul ( Real.continuous_exp.continuousAt.comp <| ContinuousAt.neg continuousAt_id ) <| ContinuousAt.inv₀ continuousAt_id <| by cases Set.mem_uIcc.mp ht <;> linarith );
  · exact Or.inr <| Set.notMem_uIcc_of_lt hε zero_lt_one

theorem pv_exp_div_eq_gamma_add_log_add_integral {y : ℝ} (hy : 0 < y) :
    lim ((𝓝[>] (0 : ℝ)).map (fun ε =>
      (∫ u in (-1/ε)..(-ε), exp u / u) + ∫ u in ε..y, exp u / u)) =
    eulerMascheroniConstant + log y + ∫ u in (0 : ℝ)..y, ((exp u - 1) / u) := by

  apply lim_eq

  rw [show eulerMascheroniConstant + log y + ∫ u in (0 : ℝ)..y, ((exp u - 1) / u) =
    ((∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t) +
    (∫ u in (0:ℝ)..y, (exp u - 1) / u) + log y by
      rw [← eulerMascheroni_eq_integral]; ring]

  have h_rw : Tendsto
    (fun ε => (∫ t in ε..1, (1 - exp (-t)) / t) - (∫ t in (1:ℝ)..(1/ε), exp (-t) / t) +
      (∫ u in ε..y, (exp u - 1) / u) + log y)
    (𝓝[>] (0 : ℝ))
    (𝓝 (((∫ t in (0:ℝ)..1, (1 - exp (-t)) / t) - ∫ t in Ioi (1:ℝ), exp (-t) / t) +
      (∫ u in (0:ℝ)..y, (exp u - 1) / u) + log y)) := by
    exact ((tendsto_integral_one_sub_exp_neg_div.sub tendsto_integral_exp_neg_div_Ioi).add
      (tendsto_integral_exp_sub_one_div hy)).add tendsto_const_nhds

  apply h_rw.congr'
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min y 1 := by
    apply nhdsWithin_le_nhds
    exact Iio_mem_nhds (lt_min hy one_pos)
  filter_upwards [this, self_mem_nhdsWithin] with ε hε hε_pos
  exact (pv_rewrite hy hε_pos (lt_of_lt_of_le hε (min_le_right _ _))
    (lt_of_lt_of_le hε (min_le_left _ _))).symm

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology
open scoped Interval

namespace ErdosAverageCertificates

noncomputable section

theorem exponentialIntegral_log_limit :
    Tendsto
      (fun s : ℝ ↦ Real.log s +
        ∫ t in Set.Ioi s, Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.eulerMascheroniConstant)) := by
  have hbase := tendsto_integral_one_sub_exp_neg_div
  have htail : Tendsto
      (fun _s : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t)) :=
    tendsto_const_nhds
  have hlim := hbase.neg.add htail
  have htarget :
      -(∫ t in (0 : ℝ)..1, (1 - Real.exp (-t)) / t) +
          ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) / t =
        -Real.eulerMascheroniConstant := by
    rw [eulerMascheroni_eq_integral]
    ring
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
      with s hs0 hs1
  have hs : 0 < s := hs0
  have hsle : s ≤ 1 := hs1.le
  have hfinite : IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-t) / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div
    · exact (continuous_exp.comp continuous_neg).continuousOn
    · exact continuousOn_id
    · intro t ht
      have ht' := Set.mem_uIcc.mp ht
      rcases ht' with ht' | ht'
      · change t ≠ 0
        linarith
      · change t ≠ 0
        linarith
  have hone : IntervalIntegrable (fun t : ℝ ↦ 1 / t) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht
    have ht' := Set.mem_uIcc.mp ht
    rcases ht' with ht' | ht'
    · change t ≠ 0
      linarith
    · change t ≠ 0
      linarith
  have hsplitSet : Set.Ioi s = Set.Ioc s 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi hsle).symm
  have hdisj : Disjoint (Set.Ioc s 1) (Set.Ioi 1) :=
    Set.Ioc_disjoint_Ioi_same
  have htailInt : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioi 1) :=
    integrableOn_exp_neg_div_Ioi
  have hfiniteOn : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t) / t) (Set.Ioc s 1) := by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le hsle]
  rw [hsplitSet, setIntegral_union hdisj measurableSet_Ioi hfiniteOn htailInt]
  have hlog : (∫ t in s..1, (1 : ℝ) / t) = -Real.log s := by
    simp_rw [one_div]
    rw [integral_inv_of_pos hs one_pos]
    rw [Real.log_div one_ne_zero hs.ne']
    simp
  have hsub :
      (∫ t in s..1, (1 - Real.exp (-t)) / t) =
        (∫ t in s..1, (1 : ℝ) / t) -
          ∫ t in s..1, Real.exp (-t) / t := by
    rw [← intervalIntegral.integral_sub hone hfinite]
    congr 1
    funext t
    ring
  rw [hsub, hlog]
  rw [← intervalIntegral.integral_of_le hsle]
  ring

theorem exponentialIntegral_exp_limit :
    Tendsto
      (fun s : ℝ ↦ s * Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
  have h := (continuous_exp.tendsto
    (-Real.eulerMascheroniConstant)).comp exponentialIntegral_log_limit
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log s +
      ∫ t in Set.Ioi s, Real.exp (-t) / t) = _
  rw [Real.exp_add, Real.exp_log hs]

theorem laplace_final_value_of_tendsto
    (f : ℝ → ℝ) (L C : ℝ)
    (hf : Measurable f) (hC : 0 ≤ C)
    (hbound : ∀ u : ℝ, 1 ≤ u → |f u| ≤ C)
    (hlim : Tendsto f atTop (nhds L)) :
    Tendsto
      (fun s : ℝ ↦ s * ∫ u in Set.Ioi 1, f u * Real.exp (-s * u))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦
    (Set.Ioi s).indicator (fun t ↦ f (t / s) * Real.exp (-t)) t
  let G : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ L * Real.exp (-t)) t
  let B : ℝ → ℝ := fun t ↦
    (Set.Ioi (0 : ℝ)).indicator (fun t ↦ C * Real.exp (-t)) t
  have hBint : Integrable B := by
    have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Set.Ioi 0) :=
      integrableOn_exp_neg_Ioi 0
    have hmul : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-t)) (Set.Ioi 0) :=
      hexp.const_mul C
    simpa [B, integrable_indicator_iff measurableSet_Ioi] using hmul
  have hFmeas : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      AEStronglyMeasurable (F s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt hs
    have hcomp : Measurable (fun t : ℝ ↦ f (t / s)) :=
      hf.comp (measurable_id.div_const s)
    have hprod : Measurable (fun t : ℝ ↦
        f (t / s) * Real.exp (-t)) :=
      hcomp.mul ((continuous_exp.comp continuous_neg).measurable)
    exact hprod.aestronglyMeasurable.indicator measurableSet_Ioi
  have hFbound : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ᵐ t : ℝ, ‖F s t‖ ≤ B t := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards with t
    by_cases hst : s < t
    · have hs0 : 0 < s := hs
      have ht0 : 0 < t := hs0.trans hst
      have hratio : 1 ≤ t / s := by
        rw [le_div_iff₀ hs0]
        simpa using hst.le
      have hfC := hbound (t / s) hratio
      have hstmem : t ∈ Set.Ioi s := hst
      have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_mem hstmem, Set.indicator_of_mem htmem]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right hfC (Real.exp_pos _).le
    · have hnot : t ∉ Set.Ioi s := hst
      change ‖(Set.Ioi s).indicator
          (fun v ↦ f (v / s) * Real.exp (-v)) t‖ ≤
        (Set.Ioi 0).indicator (fun v ↦ C * Real.exp (-v)) t
      rw [Set.indicator_of_notMem hnot, norm_zero]
      by_cases ht0 : 0 < t
      · have htmem : t ∈ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_mem htmem]
        positivity
      · have htmem : t ∉ Set.Ioi (0 : ℝ) := ht0
        rw [Set.indicator_of_notMem htmem]
  have hFlim : ∀ᵐ t : ℝ,
      Tendsto (fun s : ℝ ↦ F s t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (G t)) := by
    filter_upwards with t
    by_cases ht : 0 < t
    · have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s < t :=
        nhdsWithin_le_nhds (Iio_mem_nhds ht)
      have hratio : Tendsto (fun s : ℝ ↦ t / s)
          (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.pos_mul_atTop ht tendsto_inv_nhdsGT_zero
      have hfpart := hlim.comp hratio
      have hconst : Tendsto (fun _s : ℝ ↦ Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-t))) :=
        tendsto_const_nhds
      have hprod := hfpart.mul hconst
      have hprod' : Tendsto
          (fun s : ℝ ↦ f (t / s) * Real.exp (-t))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (L * Real.exp (-t))) := hprod
      have hG : G t = L * Real.exp (-t) := by simp [G, ht]
      rw [hG]
      apply hprod'.congr'
      filter_upwards [hevent] with s hst
      simp [F, hst]
    · have ht0 : t ≤ 0 := le_of_not_gt ht
      have hevent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s :=
        self_mem_nhdsWithin
      have hzero : Tendsto (fun _s : ℝ ↦ (0 : ℝ))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_const_nhds
      have hzero' : G t = 0 := by simp [G, ht]
      rw [hzero']
      apply hzero.congr'
      filter_upwards [hevent] with s hs
      have hnot : ¬s < t := by linarith
      simp [F, hnot]
  have hint := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    B hFmeas hFbound hBint hFlim
  have hGint : (∫ t : ℝ, G t) = L := by
    have hGset : (∫ t : ℝ, G t) =
        ∫ t in Set.Ioi (0 : ℝ), L * Real.exp (-t) := by
      rw [← integral_indicator measurableSet_Ioi]
    rw [hGset, integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  rw [hGint] at hint
  refine hint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  have hsne : s ≠ 0 := hs0.ne'
  have hscale := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ f (t / s) * Real.exp (-t)) 1 hs0
  have hscale' :
      (∫ u in Set.Ioi (1 : ℝ), f u * Real.exp (-s * u)) =
        s⁻¹ * ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    simpa [hsne, smul_eq_mul] using hscale
  have hFset : (∫ t : ℝ, F s t) =
      ∫ t in Set.Ioi s, f (t / s) * Real.exp (-t) := by
    rw [← integral_indicator measurableSet_Ioi]
  rw [hFset]
  rw [hscale']
  simp [hsne]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Real Set MeasureTheory Filter Topology

namespace ErdosAverageCertificates

noncomputable section

theorem laplace_ode_solution
    {F : ℝ → ℝ}
    (hF : DifferentiableOn ℝ F (Set.Ioi 0))
    (hpos : ∀ s : ℝ, 0 < s → 0 < 1 + F s)
    (hode : ∀ s : ℝ, 0 < s →
      s * deriv F s + Real.exp (-s) * (1 + F s) = 0)
    (hinfty : Tendsto F atTop (nhds 0)) :
    ∀ s : ℝ, 0 < s →
      1 + F s = Real.exp
        (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  intro s hs
  have hlogDeriv : ∀ x ∈ Set.Ici s,
      HasDerivAt (fun y : ℝ ↦ Real.log (1 + F y))
        (-Real.exp (-x) / x) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hs hx
    have hFx : DifferentiableAt ℝ F x :=
      hF.differentiableAt (Ioi_mem_nhds hx0)
    have hinner : HasDerivAt (fun y : ℝ ↦ 1 + F y) (deriv F x) x :=
      hFx.hasDerivAt.const_add 1
    have hlog := (Real.hasDerivAt_log (hpos x hx0).ne').comp x hinner
    have hxne : x ≠ 0 := hx0.ne'
    have hHne : 1 + F x ≠ 0 := (hpos x hx0).ne'
    have hratio : (1 + F x)⁻¹ * deriv F x = -Real.exp (-x) / x := by
      rw [inv_mul_eq_div]
      field_simp [hxne, hHne]
      nlinarith [hode x hx0]
    exact hlog.congr_deriv hratio
  have hlogLim : Tendsto (fun x : ℝ ↦ Real.log (1 + F x))
      atTop (nhds 0) := by
    have hinner : Tendsto (fun x : ℝ ↦ 1 + F x) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.add hinfty)
    change Tendsto (Real.log ∘ fun x : ℝ ↦ 1 + F x) atTop (nhds 0)
    simpa only [Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hinner
  have hneg : ∀ x ∈ Set.Ioi s, -Real.exp (-x) / x ≤ 0 := by
    intro x hx
    have hx0 : 0 < x := hs.trans hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hx0.le
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonpos'
    hlogDeriv hneg hlogLim
  have hlogEq : Real.log (1 + F s) =
      ∫ t in Set.Ioi s, Real.exp (-t) / t := by
    have hrewrite : (fun x : ℝ ↦ -Real.exp (-x) / x) =
        fun x : ℝ ↦ -(Real.exp (-x) / x) := by
      funext x
      ring
    rw [hrewrite, integral_neg] at hint
    linarith
  rw [← hlogEq, Real.exp_log (hpos s hs)]

end

end ErdosAverageCertificates

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.DelayConstruction

open MeasureTheory Filter
open scoped Topology

noncomputable def kernel (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) / max 1 t

theorem kernel_continuous {f : ℝ → ℝ} (hf : Continuous f) : Continuous (kernel f) := by
  apply Continuous.div (hf.comp (continuous_id.sub continuous_const)) (continuous_const.max continuous_id)
  intro t
  change max (1 : ℝ) t ≠ 0
  have h := le_max_left (1 : ℝ) t
  linarith

noncomputable def stepApprox (σ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun u => 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t

theorem stepApprox_continuous (σ : ℝ) (n : ℕ) : Continuous (stepApprox σ n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
      have hk := kernel_continuous ih
      have hInt : Continuous (fun u : ℝ => ∫ t in (1 : ℝ)..u, kernel (stepApprox σ n) t) :=
        (intervalIntegral.differentiable_integral_of_continuous hk).continuous
      exact continuous_const.add (continuous_const.mul (hInt.comp (continuous_const.max continuous_id)))

theorem stepApprox_initial (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ 1) : stepApprox σ n u = 1 := by
  cases n <;> simp [stepApprox, max_eq_left hu]

theorem stepApprox_succ_stable (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    stepApprox σ (n + 1) u = stepApprox σ n u := by
  induction n generalizing u with
  | zero => simp only [Nat.cast_zero, zero_add] at hu; simp [stepApprox, max_eq_left hu]
  | succ n ih =>
      change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ (n + 1)) t) =
        1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t)
      apply congrArg (fun I : ℝ => 1 + σ * I)
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
      have hmax : max 1 u ≤ (n : ℝ) + 2 := by
        apply max_le
        · have hn0 := Nat.cast_nonneg (α := ℝ) n
          linarith
        · push_cast at hu
          linarith
      have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
      unfold kernel
      rw [ih htbound]

theorem stepApprox_stable (σ : ℝ) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) + 1) : stepApprox σ m u = stepApprox σ n u := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      rw [stepApprox_succ_stable σ m, ih]
      have hcast : (n : ℝ) ≤ m := by exact_mod_cast hm
      linarith

noncomputable def delay (σ u : ℝ) : ℝ := stepApprox σ ⌈u⌉₊ u

theorem delay_eq_stepApprox (σ : ℝ) (n : ℕ) {u : ℝ} (hu : u ≤ (n : ℝ) + 1) :
    delay σ u = stepApprox σ n u := by
  unfold delay
  have hceil : u ≤ (⌈u⌉₊ : ℝ) + 1 := by have h := Nat.le_ceil u; linarith
  rcases le_total n ⌈u⌉₊ with h | h
  · exact stepApprox_stable σ h hu
  · exact (stepApprox_stable σ h hceil).symm

theorem delay_continuous (σ : ℝ) : Continuous (delay σ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let n := ⌈u⌉₊ + 1
  have hu : u < (n : ℝ) + 1 := by have h := Nat.le_ceil u; dsimp [n]; push_cast; linarith
  have heq : delay σ =ᶠ[𝓝 u] stepApprox σ n := by
    filter_upwards [Iio_mem_nhds hu] with x hx
    exact delay_eq_stepApprox σ n hx.le
  exact (continuousAt_congr heq).mpr (stepApprox_continuous σ n).continuousAt

theorem delay_initial (σ : ℝ) {u : ℝ} (hu : u ≤ 1) : delay σ u = 1 := by
  rw [delay_eq_stepApprox σ 0 (by simpa using hu)]
  rfl

theorem delay_integral (σ u : ℝ) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..max 1 u, kernel (delay σ) t := by
  let n := ⌈u⌉₊
  have hu : u ≤ (n : ℝ) := Nat.le_ceil u
  rw [delay_eq_stepApprox σ (n + 1) (by push_cast; linarith)]
  change 1 + σ * (∫ t in (1 : ℝ)..max 1 u, kernel (stepApprox σ n) t) = _
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (le_max_left (1 : ℝ) u)] at ht
  have hmax : max 1 u ≤ (n : ℝ) + 1 := max_le (by have hn0 := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith)
  have htbound : t - 1 ≤ (n : ℝ) + 1 := by linarith [ht.2]
  unfold kernel
  rw [delay_eq_stepApprox σ n htbound]

theorem delay_integral_of_one_le (σ : ℝ) {u : ℝ} (hu : 1 ≤ u) :
    delay σ u = 1 + σ * ∫ t in (1 : ℝ)..u, delay σ (t - 1) / t := by
  rw [delay_integral σ u, max_eq_right hu]
  apply congrArg (fun I : ℝ => 1 + σ * I)
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  simp only [kernel, max_eq_right ht.1]

theorem delay_hasDerivAt (σ : ℝ) {u : ℝ} (hu : 1 < u) :
    HasDerivAt (delay σ) (σ * delay σ (u - 1) / u) u := by
  have hk := kernel_continuous (delay_continuous σ)
  have hInt := intervalIntegral.integral_hasDerivAt_right (hk.intervalIntegrable 1 u)
    hk.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuousAt
  have hPrim := (hInt.const_mul σ).const_add 1
  have heq : delay σ =ᶠ[𝓝 u] (fun x => 1 + σ * ∫ t in (1 : ℝ)..x, kernel (delay σ) t) := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    rw [delay_integral σ x, max_eq_right hx.le]
  have hD := hPrim.congr_of_eventuallyEq heq
  simpa only [kernel, max_eq_right hu.le, mul_div_assoc] using hD

end NumberTheoryLean.DelayConstruction

end

section

namespace NumberTheoryLean.DelayUniqueness

theorem shifted_unique_upto (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    (n : ℕ) : ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 → F u = G u := by
  induction n with
  | zero =>
      intro u hu1 hu2
      have hu : u ≤ 2 := by simpa only [Nat.cast_zero, zero_add] using hu2
      rw [hFinit u hu1 hu, hGinit u hu1 hu]
  | succ n ih =>
      intro u hu1 hun
      by_cases hu2 : u ≤ 2
      · rw [hFinit u hu1 hu2, hGinit u hu1 hu2]
      · have hu : 2 < u := lt_of_not_ge hu2
        rw [hFrec u hu, hGrec u hu]
        apply congrArg (fun I : ℝ => 1 + σ * I)
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
        change F t / t = G t / t
        rw [ih t ht.1 (by push_cast at hun; linarith [ht.2])]

theorem shifted_unique (σ : ℝ) (F G : ℝ → ℝ)
    (hFinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → F u = 1)
    (hGinit : ∀ u : ℝ, 1 ≤ u → u ≤ 2 → G u = 1)
    (hFrec : ∀ u : ℝ, 2 < u → F u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, F t / t)
    (hGrec : ∀ u : ℝ, 2 < u → G u = 1 + σ * ∫ t in (1 : ℝ)..u - 1, G t / t)
    {u : ℝ} (hu : 1 ≤ u) : F u = G u := by
  apply shifted_unique_upto σ F G hFinit hGinit hFrec hGrec ⌈u⌉₊ u hu
  have h := Nat.le_ceil u
  linarith

end NumberTheoryLean.DelayUniqueness

end

section

namespace NumberTheoryLean.Dickman

open MeasureTheory Filter
open scoped Topology

noncomputable def rho : ℝ → ℝ := DelayConstruction.delay (-1)

theorem rho_continuous : Continuous rho := DelayConstruction.delay_continuous (-1)

theorem rho_initial {u : ℝ} (hu : u ≤ 1) : rho u = 1 := DelayConstruction.delay_initial (-1) hu

theorem rho_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt rho (-rho (u - 1) / u) u := by
  simpa only [rho, neg_one_mul] using DelayConstruction.delay_hasDerivAt (-1) hu

theorem rho_delay_equation {u : ℝ} (hu : 1 < u) : u * deriv rho u = -rho (u - 1) := by
  rw [(rho_hasDerivAt hu).deriv]
  field_simp

theorem rho_integral {u : ℝ} (hu : 1 ≤ u) :
    rho u = 1 - ∫ t in (1 : ℝ)..u, rho (t - 1) / t := by
  simpa only [rho, neg_one_mul, sub_eq_add_neg] using DelayConstruction.delay_integral_of_one_le (-1) hu

theorem rho_first_interval {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) : rho u = 1 - Real.log u := by
  rw [rho_integral hu1]
  have hInt : (∫ t in (1 : ℝ)..u, rho (t - 1) / t) = ∫ t in (1 : ℝ)..u, 1 / t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu1] at ht
    change rho (t - 1) / t = 1 / t
    rw [rho_initial (by linarith [ht.2])]
  rw [hInt, integral_one_div_of_pos (by norm_num) (by linarith), div_one]

noncomputable def primitive (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, rho t

theorem primitive_continuous : Continuous primitive :=
  (intervalIntegral.differentiable_integral_of_continuous rho_continuous).continuous

theorem primitive_hasDerivAt (u : ℝ) : HasDerivAt primitive (rho u) u :=
  intervalIntegral.integral_hasDerivAt_right (rho_continuous.intervalIntegrable 0 u)
    rho_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter rho_continuous.continuousAt

noncomputable def identityDifference (u : ℝ) : ℝ := u * rho u - (primitive u - primitive (u - 1))

theorem identityDifference_continuous : Continuous identityDifference :=
  (continuous_id.mul rho_continuous).sub (primitive_continuous.sub
    (primitive_continuous.comp (continuous_id.sub continuous_const)))

theorem identityDifference_hasDerivAt {u : ℝ} (hu : 1 < u) :
    HasDerivAt identityDifference 0 u := by
  have hProd := (hasDerivAt_id u).mul (rho_hasDerivAt hu)
  have hShift := (primitive_hasDerivAt (u - 1)).comp u ((hasDerivAt_id u).sub_const 1)
  have hDiff := hProd.sub ((primitive_hasDerivAt u).sub hShift)
  have hvalue : (1 * rho u + id u * (-rho (u - 1) / u) - (rho u - rho (u - 1) * 1)) = 0 := by
    dsimp only [id_eq]
    field_simp
    ring
  rw [hvalue] at hDiff
  convert! hDiff using 1

theorem identityDifference_one : identityDifference 1 = 0 := by
  have hp1 : primitive 1 = 1 := by
    unfold primitive
    calc
      (∫ t in (0 : ℝ)..1, rho t) = ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact rho_initial ht.2
      _ = 1 := by simp
  have hp0 : primitive 0 = 0 := by simp [primitive]
  simp only [identityDifference, rho_initial (le_refl 1), one_mul, sub_self, hp1, hp0, sub_zero]

theorem rho_unit_integral {u : ℝ} (hu : 1 ≤ u) :
    u * rho u = ∫ t in u - 1..u, rho t := by
  have hzero : identityDifference u = 0 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
      identityDifference_continuous.continuousOn
      (fun x hx => identityDifference_hasDerivAt hx.1)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 1 u)
    simpa only [intervalIntegral.integral_zero, identityDifference_one, sub_zero] using hFTC.symm
  have hInt := intervalIntegral.integral_add_adjacent_intervals
    (rho_continuous.intervalIntegrable (μ := volume) 0 (u - 1)) (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  change primitive (u - 1) + (∫ t in u - 1..u, rho t) = primitive u at hInt
  unfold identityDifference at hzero
  linarith

theorem rho_antitone_segment (b : ℝ)
    (hprev : ∀ t : ℝ, 0 ≤ t → t ≤ b - 1 → 0 ≤ rho t) : AntitoneOn rho (Set.Icc 1 b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 1 b) rho_continuous.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    exact (rho_hasDerivAt hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(rho_hasDerivAt hx.1).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hprev (x - 1) (by linarith [hx.1])
      (by linarith [hx.2]))) (by linarith [hx.1])

theorem rho_nonneg_upto (n : ℕ) : ∀ u : ℝ, 0 ≤ u → u ≤ (n : ℝ) + 1 → 0 ≤ rho u := by
  induction n with
  | zero =>
      intro u _ hu
      rw [rho_initial (by simpa only [Nat.cast_zero, zero_add] using hu)]
      norm_num
  | succ n ih =>
      intro u hu0 hu
      have hub : u ≤ (n : ℝ) + 2 := by push_cast at hu; linarith
      have hmono : AntitoneOn rho (Set.Icc 1 ((n : ℝ) + 2)) :=
        rho_antitone_segment _ (fun t ht0 htb => ih t ht0 (by linarith))
      by_cases hu1 : u ≤ 1
      · rw [rho_initial hu1]; norm_num
      · have hu1' : 1 < u := lt_of_not_ge hu1
        have hpoint : ∀ t ∈ Set.Icc (u - 1) u, rho u ≤ rho t := by
          intro t ht
          by_cases ht1 : 1 ≤ t
          · exact hmono ⟨ht1, ht.2.trans hub⟩ ⟨hu1'.le, hub⟩ ht.2
          · rw [rho_initial (le_of_not_ge ht1)]
            have h := hmono ⟨le_rfl, by linarith⟩ ⟨hu1'.le, hub⟩ hu1'.le
            simpa only [rho_initial (le_refl 1)] using h
        have hint := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho u) volume (u - 1) u)
          (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u) hpoint
        have hconst : (∫ _t in u - 1..u, rho u) = rho u := by simp
        rw [hconst, ← rho_unit_integral hu1'.le] at hint
        have hprod : 0 ≤ (u - 1) * rho u := by nlinarith
        exact nonneg_of_mul_nonneg_right hprod (by linarith)

theorem rho_nonneg (u : ℝ) : 0 ≤ rho u := by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]; norm_num
  · apply rho_nonneg_upto ⌈u⌉₊ u (by linarith)
    have h := Nat.le_ceil u
    linarith

theorem rho_antitone : Antitone rho := by
  intro x y hxy
  by_cases hy : y ≤ 1
  · rw [rho_initial hy, rho_initial (hxy.trans hy)]
  · have hy1 : 1 < y := lt_of_not_ge hy
    have hmono := rho_antitone_segment y (fun t _ _ => rho_nonneg t)
    by_cases hx : x ≤ 1
    · rw [rho_initial hx]
      have h := hmono ⟨le_rfl, hy1.le⟩ ⟨hy1.le, le_rfl⟩ hy1.le
      simpa only [rho_initial (le_refl 1)] using h
    · exact hmono ⟨le_of_not_ge hx, hxy⟩ ⟨hy1.le, le_rfl⟩ hxy

theorem rho_half_step {u : ℝ} (hu : 1 ≤ u) : rho (u - 1 / 2) ≤ 2 * u * rho u := by
  have hconst := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u - 1 / 2)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1 / 2)) volume (u - 1) (u - 1 / 2))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) (u - 1 / 2))
    (fun t ht => rho_antitone ht.2)
  have hvalue : (∫ _t in u - 1..u - 1 / 2, rho (u - 1 / 2)) = (1 / 2 : ℝ) * rho (u - 1 / 2) := by
    rw [intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  rw [hvalue] at hconst
  have hsub := intervalIntegral.integral_mono_interval (μ := volume)
    (a := u - 1) (b := u - 1 / 2) (c := u - 1) (d := u)
    le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall (fun t => rho_nonneg t))
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
  rw [← rho_unit_integral hu] at hsub
  nlinarith

theorem rho_lower_comparison {u : ℝ} (hu : 2 ≤ u) : rho (u - 1) ≤ 4 * u ^ 2 * rho u := by
  have h1 := rho_half_step (u := u) (by linarith)
  have h2 := rho_half_step (u := u - 1 / 2) (by linarith)
  have harg : u - 1 / 2 - 1 / 2 = u - 1 := by ring
  rw [harg] at h2
  calc
    rho (u - 1) ≤ 2 * (u - 1 / 2) * rho (u - 1 / 2) := h2
    _ ≤ 2 * (u - 1 / 2) * (2 * u * rho u) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (4 * u * (u - 1 / 2)) * rho u := by ring
    _ ≤ 4 * u ^ 2 * rho u := mul_le_mul_of_nonneg_right (by nlinarith) (rho_nonneg u)

theorem rho_pos_initial {u : ℝ} (hu : u ≤ 2) : 0 < rho u := by
  by_cases hu1 : u ≤ 1
  · rw [rho_initial hu1]; norm_num
  · have hu1' : 1 < u := lt_of_not_ge hu1
    rw [rho_first_interval hu1'.le hu]
    have hlog2 : Real.log 2 < 1 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
      simpa only [Real.log_exp] using h
    have hlogu := Real.log_le_log (show 0 < u by linarith) hu
    linarith

theorem rho_pos_upto (n : ℕ) : ∀ u : ℝ, u ≤ (n : ℝ) + 2 → 0 < rho u := by
  induction n with
  | zero => intro u hu; exact rho_pos_initial (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      by_cases hu2 : u ≤ 2
      · exact rho_pos_initial hu2
      · have hu2' : 2 < u := lt_of_not_ge hu2
        have hprev : 0 < rho (u - 1) := ih (u - 1) (by push_cast at hu; linarith)
        have hbound := rho_lower_comparison hu2'.le
        by_contra hnot
        have hnonpos : rho u ≤ 0 := le_of_not_gt hnot
        have hprod := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * u ^ 2 by positivity) hnonpos
        linarith

theorem rho_pos (u : ℝ) : 0 < rho u := by
  apply rho_pos_upto ⌈u⌉₊ u
  have h := Nat.le_ceil u
  linarith

theorem rho_upper_comparison {u : ℝ} (hu : 1 ≤ u) : u * rho u ≤ rho (u - 1) := by
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => rho (u - 1)) volume (u - 1) u)
    (fun t ht => rho_antitone ht.1)
  have hconst : (∫ _t in u - 1..u, rho (u - 1)) = rho (u - 1) := by simp
  rw [hconst, ← rho_unit_integral hu] at hInt
  exact hInt

theorem rho_ratio_bounds {u : ℝ} (hu : 2 ≤ u) :
    1 / (4 * u ^ 2) ≤ rho u / rho (u - 1) ∧ rho u / rho (u - 1) ≤ 1 / u := by
  have hprev : 0 < rho (u - 1) := rho_pos _
  have hu0 : 0 < u := by linarith
  constructor
  · apply (div_le_div_iff₀ (show 0 < 4 * u ^ 2 by positivity) hprev).mpr
    have h := rho_lower_comparison hu
    nlinarith
  · apply (div_le_div_iff₀ hprev hu0).mpr
    have h := rho_upper_comparison (u := u) (by linarith)
    nlinarith

end NumberTheoryLean.Dickman

end

section

namespace NumberTheoryLean.DickmanDecay

open MeasureTheory Filter
open scoped Topology
open Dickman

noncomputable def hazard (u : ℝ) : ℝ := rho (u - 1) / (u * rho u)

theorem hazard_eq_neg_deriv {u : ℝ} (hu : 1 < u) : hazard u = -deriv rho u / rho u := by
  rw [(rho_hasDerivAt hu).deriv]
  unfold hazard
  field_simp

theorem hazard_ge_one {u : ℝ} (hu : 2 ≤ u) : 1 ≤ hazard u := by
  unfold hazard
  apply (le_div_iff₀ (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  simpa only [one_mul] using rho_upper_comparison (u := u) (by linarith)

theorem deriv_le_of_hazard {u rate : ℝ} (hu : 1 < u) (hrate : rate ≤ hazard u) :
    deriv rho u ≤ -rate * rho u := by
  rw [hazard_eq_neg_deriv hu] at hrate
  have h := (le_div_iff₀ (rho_pos u)).mp hrate
  linarith

theorem rho_exponential_comparison (T rate a b : ℝ) (hT : 2 ≤ T)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (ha : T ≤ a) (hab : a ≤ b) :
    rho b ≤ rho a * Real.exp (-rate * (b - a)) := by
  let H : ℝ → ℝ := fun t => Real.exp (rate * t) * rho t
  have hCont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul rho_continuous
  have hDeriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt H (Real.exp (rate * t) * (deriv rho t + rate * rho t)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hExp := ((hasDerivAt_id t).const_mul rate).exp
    have hRho := (rho_hasDerivAt ht1).differentiableAt.hasDerivAt
    have hProd := hExp.mul hRho
    convert! hProd using 1
    simp only [id_eq, mul_one]
    ring
  have hMono : AntitoneOn H (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hCont.continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (hDeriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hDeriv t ht).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      have hd := deriv_le_of_hazard (u := t) (rate := rate) (by linarith [ht.1]) (htail t (by linarith [ht.1]))
      linarith
  have hHb : H b ≤ H a := hMono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hQ : rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := by
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    dsimp [H] at hHb
    nlinarith
  calc
    rho b ≤ Real.exp (rate * a) * rho a / Real.exp (rate * b) := hQ
    _ = rho a * (Real.exp (rate * a) / Real.exp (rate * b)) := by ring
    _ = rho a * Real.exp (-rate * (b - a)) := by rw [← Real.exp_sub]; congr 1; congr 1; ring

theorem unit_exponential_integral (rate u : ℝ) (hrate : rate ≠ 0) :
    (∫ t in u - 1..u, Real.exp (-rate * (t - (u - 1)))) = (1 - Real.exp (-rate)) / rate := by
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => Real.exp (-rate * t)) (u - 1)]
  simp only [sub_self, sub_sub_cancel]
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hrate), integral_exp]
  simp only [mul_zero, mul_one, Real.exp_zero, smul_eq_mul]
  field_simp
  ring

theorem hazard_bootstrap (T rate u : ℝ) (hT : 2 ≤ T) (hrate : 0 < rate)
    (htail : ∀ t : ℝ, T ≤ t → rate ≤ hazard t) (hu : T + 1 ≤ u) :
    rate / (1 - Real.exp (-rate)) ≤ hazard u := by
  have hu1 : 1 ≤ u := by linarith
  have hcomp : ∀ t ∈ Set.Icc (u - 1) u,
      rho t ≤ rho (u - 1) * Real.exp (-rate * (t - (u - 1))) := by
    intro t ht
    exact rho_exponential_comparison T rate (u - 1) t hT htail (by linarith) ht.1
  have hCont : Continuous (fun t : ℝ => rho (u - 1) * Real.exp (-rate * (t - (u - 1)))) := by fun_prop
  have hInt := intervalIntegral.integral_mono_on (by linarith : u - 1 ≤ u)
    (rho_continuous.intervalIntegrable (μ := volume) (u - 1) u)
    (hCont.intervalIntegrable (μ := volume) (u - 1) u) hcomp
  rw [← rho_unit_integral hu1, intervalIntegral.integral_const_mul,
    unit_exponential_integral rate u (ne_of_gt hrate)] at hInt
  have he : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  unfold hazard
  apply (div_le_div_iff₀ he (mul_pos (show 0 < u by linarith) (rho_pos u))).mpr
  rw [← mul_div_assoc] at hInt
  have hmul := (le_div_iff₀ hrate).mp hInt
  nlinarith

theorem bootstrap_uniform_gain (L rate : ℝ) (hrate1 : 1 ≤ rate) (hrateL : rate ≤ L) :
    rate + Real.exp (-L) ≤ rate / (1 - Real.exp (-rate)) := by
  have hrate0 : 0 < rate := by linarith
  have he0 : 0 < Real.exp (-rate) := Real.exp_pos _
  have hd0 : 0 < Real.exp (-L) := Real.exp_pos _
  have hle : Real.exp (-L) ≤ Real.exp (-rate) := Real.exp_le_exp.mpr (by linarith)
  have hden : 0 < 1 - Real.exp (-rate) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply (le_div_iff₀ hden).mpr
  nlinarith [mul_nonneg (show 0 ≤ rate - 1 by linarith) he0.le, mul_nonneg hd0.le he0.le]

theorem hazard_step_bound (L : ℝ) (hL : 1 ≤ L) (n : ℕ) :
    ∀ u : ℝ, (n : ℝ) + 2 ≤ u →
      min L (1 + (n : ℝ) * Real.exp (-L)) ≤ hazard u := by
  induction n with
  | zero =>
      intro u hu
      simp only [Nat.cast_zero, zero_mul, add_zero, min_eq_right hL]
      exact hazard_ge_one (by simpa only [Nat.cast_zero, zero_add] using hu)
  | succ n ih =>
      intro u hu
      let d := Real.exp (-L)
      let rate := min L (1 + (n : ℝ) * d)
      have hd : 0 < d := Real.exp_pos _
      have hr1 : 1 ≤ rate := le_min hL (by have hn := Nat.cast_nonneg (α := ℝ) n; nlinarith)
      have hrL : rate ≤ L := min_le_left _ _
      have htail : ∀ t : ℝ, (n : ℝ) + 2 ≤ t → rate ≤ hazard t := fun t ht => ih t ht
      have hboost := hazard_bootstrap ((n : ℝ) + 2) rate u
        (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith) htail
        (by push_cast at hu; linarith)
      have hgain := bootstrap_uniform_gain L rate hr1 hrL
      have hstep : min L (1 + ((n + 1 : ℕ) : ℝ) * d) ≤ rate + d := by
        by_cases hcase : L ≤ 1 + (n : ℝ) * d
        · have hr : rate = L := min_eq_left hcase
          rw [hr]
          exact (min_le_left _ _).trans (by linarith)
        · have hr : rate = 1 + (n : ℝ) * d := min_eq_right (le_of_not_ge hcase)
          rw [hr]
          have hm := min_le_right L (1 + ((n + 1 : ℕ) : ℝ) * d)
          push_cast at hm ⊢
          linarith
      exact hstep.trans (hgain.trans hboost)

theorem exists_hazard_tail (rate : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → rate ≤ hazard u := by
  let L := max 1 rate
  let d := Real.exp (-L)
  have hL : 1 ≤ L := le_max_left _ _
  have hd : 0 < d := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_ge ((L - 1) / d)
  have hreach : L ≤ 1 + (n : ℝ) * d := by
    have h := (div_le_iff₀ hd).mp hn
    linarith
  refine ⟨(n : ℝ) + 2, by have h := Nat.cast_nonneg (α := ℝ) n; linarith, ?_⟩
  intro u hu
  have h := hazard_step_bound L hL n u hu
  rw [min_eq_left hreach] at h
  exact (le_max_right 1 rate).trans h

theorem negative_logDeriv_tail (rate : ℝ) :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u → rate ≤ -deriv rho u / rho u := by
  obtain ⟨T, hT, htail⟩ := exists_hazard_tail rate
  refine ⟨T, hT, ?_⟩
  intro u hu
  rw [← hazard_eq_neg_deriv (by linarith : 1 < u)]
  exact htail u hu

theorem hazard_tendsto_atTop : Tendsto hazard atTop atTop := by
  apply tendsto_atTop.mpr
  intro rate
  obtain ⟨T, _, htail⟩ := exists_hazard_tail rate
  exact eventually_atTop.mpr ⟨T, htail⟩

theorem rho_exponential_majorant (rate : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, 2 ≤ T ∧ ∀ u : ℝ, T ≤ u →
      rho u ≤ C * Real.exp (-rate * u) := by
  obtain ⟨T, hT, htail⟩ := exists_hazard_tail rate
  refine ⟨rho T * Real.exp (rate * T), mul_pos (rho_pos T) (Real.exp_pos _), T, hT, ?_⟩
  intro u hu
  have h := rho_exponential_comparison T rate T u hT htail le_rfl hu
  have heq : Real.exp (-rate * (u - T)) = Real.exp (rate * T) * Real.exp (-rate * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq] at h
  simpa only [mul_assoc] using h

theorem rho_faster_than_exponential (rate : ℝ) :
    Tendsto (fun u : ℝ => Real.exp (rate * u) * rho u) atTop (𝓝 0) := by
  obtain ⟨C, hC, T, _, hbound⟩ := rho_exponential_majorant (rate + 1)
  have hUpper : (fun u : ℝ => Real.exp (rate * u) * rho u) ≤ᶠ[atTop]
      (fun u => C * Real.exp (-u)) := by
    apply eventually_atTop.mpr
    refine ⟨T, ?_⟩
    intro u hu
    have h := mul_le_mul_of_nonneg_left (hbound u hu) (Real.exp_pos (rate * u)).le
    have heq : Real.exp (rate * u) * (C * Real.exp (-(rate + 1) * u)) = C * Real.exp (-u) := by
      calc
        _ = C * (Real.exp (rate * u) * Real.exp (-(rate + 1) * u)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 1; congr 1; ring
    rw [heq] at h
    exact h
  have hLower : (0 : ℝ → ℝ) ≤ᶠ[atTop] (fun u : ℝ => Real.exp (rate * u) * rho u) :=
    Filter.Eventually.of_forall (fun u => mul_nonneg (Real.exp_pos _).le (rho_nonneg u))
  have hLimit : Tendsto (fun u : ℝ => C * Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C
  exact squeeze_zero' hLower hUpper hLimit

theorem rho_tendsto_zero : Tendsto rho atTop (𝓝 0) := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using rho_faster_than_exponential 0

end NumberTheoryLean.DickmanDecay

end

section

namespace NumberTheoryLean.DickmanFiniteDecay

open Dickman

theorem rho_le_one (u : ℝ) : rho u ≤ 1 := by
  by_cases hu : u ≤ 1
  · rw [rho_initial hu]
  · have h := rho_antitone (le_of_lt (lt_of_not_ge hu))
    simpa only [rho_initial (le_refl (1:ℝ))] using h

theorem rho_step_power {t u : ℝ} (ht : 1 ≤ t) (htu : t ≤ u) (n : ℕ) :
    t^n*rho (u+(n:ℝ)) ≤ rho u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
    have hh := rho_upper_comparison (u := u+(n:ℝ)+1) (by linarith)
    have hs : t*rho (u+(n:ℝ)+1) ≤ rho (u+(n:ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right (show t ≤ u+(n:ℝ)+1 by linarith)
        (rho_nonneg (u+(n:ℝ)+1))
      simp only [add_sub_cancel_right] at hh
      exact hm.trans hh
    have hmul := mul_le_mul_of_nonneg_left hs (pow_nonneg (by linarith : 0 ≤ t) n)
    push_cast
    rw [pow_succ]
    simpa only [add_assoc,mul_assoc] using hmul.trans ih

theorem rho_half_power {u : ℝ} (hu : 2 ≤ u) :
    rho u ≤ 1/(u/2)^⌊u/2⌋₊ := by
  have hu0 : 0 < u := by linarith
  have hf := Nat.floor_le (by linarith : 0 ≤ u/2)
  have hh := rho_step_power (t := u/2) (u := u-(⌊u/2⌋₊:ℝ))
    (by linarith) (by linarith) ⌊u/2⌋₊
  simp only [sub_add_cancel] at hh
  apply (le_div_iff₀ (pow_pos (by linarith : 0 < u/2) _)).mpr
  rw [mul_comm]
  exact hh.trans (rho_le_one _)

theorem rho_log_decay {u : ℝ} (hu : 8 ≤ u) :
    rho u ≤ Real.exp (-(1/16:ℝ)*u*Real.log (u+2)) := by
  have hu0 : 0 < u := by linarith
  have ht0 : 0 < u/2 := by linarith
  have hn : u/4 ≤ (⌊u/2⌋₊:ℝ) := by
    have hf := Nat.lt_floor_add_one (u/2)
    linarith
  have hl0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have hlh : Real.log u/2 ≤ Real.log (u/2) := by
    have hm := Real.log_le_log hu0 (show u ≤ (u/2)^2 by nlinarith)
    rw [Real.log_pow] at hm
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  have hl2 : Real.log (u+2) ≤ 2*Real.log u := by
    have hm := Real.log_le_log (show 0 < u+2 by linarith) (show u+2 ≤ u^2 by nlinarith)
    simpa only [Real.log_pow,Nat.cast_ofNat] using hm
  have hpow : (1/16:ℝ)*u*Real.log (u+2) ≤ (⌊u/2⌋₊:ℝ)*Real.log (u/2) := by
    have hm := mul_le_mul hn hlh (by linarith : 0 ≤ Real.log u/2) (Nat.cast_nonneg ⌊u/2⌋₊)
    nlinarith [mul_le_mul_of_nonneg_left hl2 hu0.le]
  calc
    _ ≤ 1/(u/2)^⌊u/2⌋₊ := rho_half_power (by linarith)
    _ = Real.exp (-(⌊u/2⌋₊:ℝ)*Real.log (u/2)) := by
      rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log ht0]
      exact one_div _
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

end NumberTheoryLean.DickmanFiniteDecay

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.LinearSieveFunctions

open MeasureTheory Filter
open scoped Topology

noncomputable def plus : ℝ → ℝ := DelayConstruction.delay 1

theorem plus_continuous : Continuous plus := DelayConstruction.delay_continuous 1

theorem plus_initial {u : ℝ} (hu : u ≤ 1) : plus u = 1 := DelayConstruction.delay_initial 1 hu

noncomputable def f (A s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)

noncomputable def F (A s : ℝ) : ℝ :=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)

noncomputable def startingExtension (A s : ℝ) : ℝ := A * Real.log (s - 1) / s

theorem f_initial (A : ℝ) {s : ℝ} (hs : s ≤ 2) : f A s = 0 := by simp only [f, if_pos hs]

theorem f_eq_difference (A s : ℝ) :
    f A s = A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s) := by
  by_cases hs : s ≤ 2
  · rw [f_initial A hs, plus_initial (by linarith), Dickman.rho_initial (by linarith)]
    simp
  · simp only [f, if_neg hs]

theorem plus_add_rho_initial {u : ℝ} (hu : u ≤ 2) : plus u + Dickman.rho u = 2 := by
  change DelayConstruction.delay 1 u + DelayConstruction.delay (-1) u = 2
  rw [DelayConstruction.delay_eq_stepApprox 1 1 (by norm_num; exact hu),
    DelayConstruction.delay_eq_stepApprox (-1) 1 (by norm_num; exact hu)]
  simp only [DelayConstruction.stepApprox, DelayConstruction.kernel, one_mul, neg_one_mul]
  ring

theorem mass_f (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * f A s = (A / 2) * (plus (s - 1) - Dickman.rho (s - 1)) := by
  rw [f_eq_difference]
  field_simp

theorem mass_F (A : ℝ) {s : ℝ} (hs : s ≠ 0) :
    s * F A s = (A / 2) * (plus (s - 1) + Dickman.rho (s - 1)) := by
  unfold F
  field_simp

theorem F_initial (A : ℝ) {s : ℝ} (hs0 : 0 < s) (hs3 : s ≤ 3) : F A s = A / s := by
  unfold F
  rw [plus_add_rho_initial (by linarith)]
  field_simp

theorem f_continuousAt_of_ne_zero (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (f A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).sub
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  have hraw : ContinuousAt (fun x : ℝ => A * (plus (x - 1) - Dickman.rho (x - 1)) / (2 * x)) s :=
    hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (by exact mul_ne_zero (by norm_num) hs)
  exact (continuousAt_congr (Filter.Eventually.of_forall (f_eq_difference A))).mpr hraw

theorem f_continuous (A : ℝ) : Continuous (f A) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 0
  · subst s
    have heq : f A =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 2)] with x hx
      exact f_initial A hx.le
    exact (continuousAt_congr heq).mpr continuous_const.continuousAt
  · exact f_continuousAt_of_ne_zero A hs

theorem F_continuousAt (A : ℝ) {s : ℝ} (hs : s ≠ 0) : ContinuousAt (F A) s := by
  have hnum : Continuous (fun x : ℝ => A * (plus (x - 1) + Dickman.rho (x - 1))) :=
    continuous_const.mul ((plus_continuous.comp (continuous_id.sub continuous_const)).add
      (Dickman.rho_continuous.comp (continuous_id.sub continuous_const)))
  exact hnum.continuousAt.div (continuous_const.mul continuous_id).continuousAt (mul_ne_zero (by norm_num) hs)

theorem gap_identity (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s - f A s = A * Dickman.rho (s - 1) / s := by
  rw [f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

theorem mass_f_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * f A x) (F A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.sub hrShift).const_mul (A / 2)
  have heq : (fun x => x * f A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) - Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_f A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  unfold F
  field_simp
  ring

theorem mass_F_hasDerivAt (A : ℝ) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun x => x * F A x) (f A (s - 1)) s := by
  have hp : HasDerivAt plus (plus (s - 1 - 1) / (s - 1)) (s - 1) := by
    simpa only [plus, one_mul] using DelayConstruction.delay_hasDerivAt 1 (u := s - 1) (by linarith)
  have hpShift := hp.comp s ((hasDerivAt_id s).sub_const 1)
  have hrShift := (Dickman.rho_hasDerivAt (u := s - 1) (by linarith)).comp s ((hasDerivAt_id s).sub_const 1)
  have hraw := (hpShift.add hrShift).const_mul (A / 2)
  have heq : (fun x => x * F A x) =ᶠ[𝓝 s]
      (fun x => (A / 2) * (plus (x - 1) + Dickman.rho (x - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 0 < s by linarith)] with x hx
    exact mass_F A (ne_of_gt hx)
  have hd := hraw.congr_of_eventuallyEq heq
  convert! hd using 1
  rw [f_eq_difference]
  field_simp
  ring

theorem F_continuousOn (A : ℝ) : ContinuousOn (F A) (Set.Ioi 0) := by
  intro s hs
  exact (F_continuousAt A (ne_of_gt hs)).continuousWithinAt

theorem mass_F_initial (A : ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs3 : s ≤ 3) : s * F A s = A := by
  rw [F_initial A (by linarith) hs3]
  field_simp

theorem mass_f_integral (A : ℝ) {s : ℝ} (hs : 2 ≤ s) :
    s * f A s = ∫ t in (2 : ℝ)..s, F A (t - 1) := by
  have hInt : IntervalIntegrable (fun t : ℝ => F A (t - 1)) volume 2 s := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    have hF := F_continuousAt A (s := t - 1) (by linarith [ht.1])
    have hshift : ContinuousAt (fun x : ℝ => x - 1) t := (continuous_id.sub continuous_const).continuousAt
    exact (hF.comp (f := fun x : ℝ => x - 1) (x := t) hshift).continuousWithinAt
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
    (continuous_id.mul (f_continuous A)).continuousOn
    (fun t ht => mass_f_hasDerivAt A ht.1) hInt
  simpa only [Pi.mul_apply, id_eq, f_initial A (le_refl 2), mul_zero, sub_zero] using hFTC.symm

theorem mass_F_integral (A : ℝ) {s : ℝ} (hs : 3 ≤ s) :
    s * F A s = A + ∫ t in (3 : ℝ)..s, f A (t - 1) := by
  have hcont : ContinuousOn (fun t : ℝ => t * F A t) (Set.Icc 3 s) := by
    intro t ht
    exact (continuousAt_id.mul (F_continuousAt A (by linarith [ht.1]))).continuousWithinAt
  have hshift : Continuous (fun x : ℝ => x - 1) := continuous_id.sub continuous_const
  have hInt : IntervalIntegrable (fun t : ℝ => f A (t - 1)) volume 3 s :=
    ((f_continuous A).comp hshift).intervalIntegrable 3 s
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont
    (fun t ht => mass_F_hasDerivAt A (by linarith [ht.1])) hInt
  rw [mass_F_initial A (s := 3) (by norm_num) (le_refl 3)] at hFTC
  linarith

theorem f_first_formula (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    f A s = A * Real.log (s - 1) / s := by
  have hMass := mass_f_integral A hs2
  have hInt : (∫ t in (2 : ℝ)..s, F A (t - 1)) = A * Real.log (s - 1) := by
    calc
      (∫ t in (2 : ℝ)..s, F A (t - 1)) = ∫ t in (2 : ℝ)..s, A / (t - 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs2] at ht
        change F A (t - 1) = A / (t - 1)
        exact F_initial A (by linarith [ht.1]) (by linarith [ht.2])
      _ = ∫ t in (1 : ℝ)..s - 1, A / t := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
          intervalIntegral.integral_comp_sub_right (fun t : ℝ => A / t) 1 (a := 2) (b := s)
      _ = A * ∫ t in (1 : ℝ)..s - 1, 1 / t := by
        simp only [div_eq_mul_inv, one_mul, intervalIntegral.integral_const_mul]
      _ = _ := by rw [integral_one_div_of_pos (by norm_num) (by linarith), div_one]
  rw [hInt] at hMass
  apply (eq_div_iff (show s ≠ 0 by linarith)).mpr
  nlinarith

theorem startingExtension_eq_f (A : ℝ) {s : ℝ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    startingExtension A s = f A s := (f_first_formula A hs2 hs4).symm

theorem gap_pos {A s : ℝ} (hA : 0 < A) (hs : 1 ≤ s) : 0 < F A s - f A s := by
  rw [gap_identity A hs]
  exact div_pos (mul_pos hA (Dickman.rho_pos _)) (by linarith)

end NumberTheoryLean.LinearSieveFunctions

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open scoped Interval
open MeasureTheory
open Filter

namespace ErdosAverageCertificates

noncomputable section

noncomputable def buchstabStage : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, u =>
      if u ≤ 2 then 1
      else 1 + ∫ t in 1..u - 1, buchstabStage n t / t

@[simp] theorem buchstabStage_zero (u : ℝ) : buchstabStage 0 u = 1 := rfl

theorem buchstabStage_succ_eq_one {n : ℕ} {u : ℝ} (hu : u ≤ 2) :
    buchstabStage (n + 1) u = 1 := by
  simp [buchstabStage, hu]

theorem buchstabStage_succ_eq_integral {n : ℕ} {u : ℝ} (hu : 2 < u) :
    buchstabStage (n + 1) u =
      1 + ∫ t in 1..u - 1, buchstabStage n t / t := by
  rw [buchstabStage, if_neg (not_le_of_gt hu)]

theorem buchstabStage_succ_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabStage (n + 1) u = buchstabStage n u := by
  induction n generalizing u with
  | zero =>
      have hu2 : u ≤ 2 := by simpa using hun
      simp [buchstabStage, hu2]
  | succ n ih =>
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabStage_succ_eq_integral hu2',
          buchstabStage_succ_eq_integral hu2']
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
          simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
        have htupper : t ≤ n + 2 := by
          norm_num at hun ⊢
          linarith [ht'.2]
        change buchstabStage (n + 1) t / t = buchstabStage n t / t
        rw [ih ht'.1 htupper]

theorem buchstabStage_eq_of_le {m n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hum : u ≤ m + 2) (hmn : m ≤ n) :
    buchstabStage n u = buchstabStage m u := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      have hun : u ≤ n + 2 := by
        exact hum.trans (by exact_mod_cast Nat.add_le_add_right hmn 2)
      rw [buchstabStage_succ_eq_stage hu1 hun, ih]

noncomputable def buchstabAux (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabStage ⌈u⌉₊ u

noncomputable def buchstabFunction (u : ℝ) : ℝ :=
  if u < 1 then 0 else buchstabAux u / u

theorem buchstabAux_eq_stage {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabAux u = buchstabStage n u := by
  rw [buchstabAux, if_neg (not_lt_of_ge hu1)]
  let k : ℕ := max ⌈u⌉₊ n
  have huceil : u ≤ (⌈u⌉₊ : ℝ) + 2 :=
    (Nat.le_ceil u).trans (by norm_num)
  have hceilk : ⌈u⌉₊ ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  calc
    buchstabStage ⌈u⌉₊ u = buchstabStage k u :=
      (buchstabStage_eq_of_le hu1 huceil hceilk).symm
    _ = buchstabStage n u := buchstabStage_eq_of_le hu1 hun hnk

theorem buchstabFunction_eq_aux_div {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u = buchstabAux u / u := by
  rw [buchstabFunction, if_neg (not_lt_of_ge hu)]

theorem buchstabFunction_eq_stage_div {n : ℕ} {u : ℝ}
    (hu1 : 1 ≤ u) (hun : u ≤ n + 2) :
    buchstabFunction u = buchstabStage n u / u := by
  rw [buchstabFunction_eq_aux_div hu1, buchstabAux_eq_stage hu1 hun]

theorem buchstabAux_eq_one {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabAux u = 1 := by
  simpa using buchstabAux_eq_stage (n := 0) hu1 (by simpa using hu2)

theorem buchstabFunction_eq_inv {u : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    buchstabFunction u = u⁻¹ := by
  rw [buchstabFunction_eq_aux_div hu1, buchstabAux_eq_one hu1 hu2]
  exact one_div u

theorem mul_buchstabFunction {u : ℝ} (hu : 1 ≤ u) :
    u * buchstabFunction u = buchstabAux u := by
  rw [buchstabFunction_eq_aux_div hu]
  field_simp [show u ≠ 0 by linarith]

theorem buchstabAux_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    buchstabAux u = 1 + ∫ t in 1..u - 1, buchstabFunction t := by
  let n : ℕ := ⌈u⌉₊
  have hu1 : 1 ≤ u := by linarith
  have hun : u ≤ ((n + 1 : ℕ) : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    norm_num at hceil ⊢
    linarith
  rw [buchstabAux_eq_stage hu1 hun,
    buchstabStage_succ_eq_integral hu]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  have htn : t ≤ (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith [ht'.2]
  change buchstabStage n t / t = buchstabFunction t
  rw [← buchstabAux_eq_stage ht'.1 htn,
    ← buchstabFunction_eq_aux_div ht'.1]

theorem mul_buchstabFunction_eq_one_add_integral {u : ℝ} (hu : 2 < u) :
    u * buchstabFunction u =
      1 + ∫ t in 1..u - 1, buchstabFunction t := by
  rw [mul_buchstabFunction (by linarith), buchstabAux_eq_one_add_integral hu]

private noncomputable def buchstabStageIntegrand (n : ℕ) (t : ℝ) : ℝ :=
  buchstabStage n (max t 1) / max t 1

private theorem integral_buchstabStageIntegrand_eq {n : ℕ} {u : ℝ}
    (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabStageIntegrand n t) =
      ∫ t in 1..u - 1, buchstabStage n t / t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabStageIntegrand, max_eq_left ht'.1]

private theorem continuous_buchstabStage : ∀ n : ℕ,
    Continuous (buchstabStage n)
  | 0 => by exact continuous_const
  | n + 1 => by
      have hstage := continuous_buchstabStage n
      have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
        continuous_id.max continuous_const
      have hmax0 : ∀ t : ℝ, max t 1 ≠ 0 := fun t ↦ by
        have : (1 : ℝ) ≤ max t 1 := le_max_right _ _
        linarith
      have hint : Continuous (buchstabStageIntegrand n) := by
        unfold buchstabStageIntegrand
        exact (hstage.comp hmax).div hmax (hmax0)
      have hright : Continuous (fun u : ℝ ↦
          1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t) := by
        have hprimitive : Continuous (fun v : ℝ ↦
            ∫ t in 1..v, buchstabStageIntegrand n t) :=
          (intervalIntegral.differentiable_integral_of_continuous hint).continuous
        exact continuous_const.add
          (hprimitive.comp (continuous_id.sub continuous_const))
      rw [show buchstabStage (n + 1) = fun u : ℝ ↦
          if u ≤ 2 then 1
          else 1 + ∫ t in 1..u - 1, buchstabStageIntegrand n t by
        funext u
        by_cases hu : u ≤ 2
        · simp [buchstabStage, hu]
        · rw [buchstabStage, if_neg hu,
            integral_buchstabStageIntegrand_eq (le_of_not_ge hu)]
          simp [hu] ]
      apply continuous_if_le continuous_id continuous_const
      · exact continuous_const.continuousOn
      · exact hright.continuousOn
      · rintro u rfl
        norm_num

theorem continuousOn_buchstabAux : ContinuousOn buchstabAux (Set.Ici 1) := by
  intro u hu
  let n : ℕ := ⌈u⌉₊
  have huBound : u < (n : ℝ) + 2 := by
    dsimp [n]
    have hceil := Nat.le_ceil u
    linarith
  have hlocal : ∀ᶠ v in nhdsWithin u (Set.Ici (1 : ℝ)),
      buchstabAux v = buchstabStage n v := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds huBound),
      eventually_mem_nhdsWithin] with v hvBound hv1
    exact buchstabAux_eq_stage hv1 hvBound.le
  exact (continuous_buchstabStage n).continuousAt.continuousWithinAt.congr_of_eventuallyEq
    hlocal (buchstabAux_eq_stage hu huBound.le)

theorem continuousOn_buchstabFunction :
    ContinuousOn buchstabFunction (Set.Ici 1) := by
  have hdiv : ContinuousOn (fun u ↦ buchstabAux u / u) (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabAux.div continuousOn_id fun u hu ↦ by
      change 1 ≤ u at hu
      linarith
  exact hdiv.congr fun u hu ↦ buchstabFunction_eq_aux_div hu

private noncomputable def buchstabContinuousExtension (t : ℝ) : ℝ :=
  buchstabFunction (max t 1)

private theorem continuous_buchstabContinuousExtension :
    Continuous buchstabContinuousExtension := by
  have hmax : Continuous (fun t : ℝ ↦ max t 1) :=
    continuous_id.max continuous_const
  unfold buchstabContinuousExtension
  simpa only [Function.comp_def] using
    continuousOn_buchstabFunction.comp_continuous hmax
      (fun t ↦ le_max_right t 1)

private theorem integral_buchstabContinuousExtension_eq {u : ℝ} (hu : 2 ≤ u) :
    (∫ t in 1..u - 1, buchstabContinuousExtension t) =
      ∫ t in 1..u - 1, buchstabFunction t := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Set.Icc (1 : ℝ) (u - 1) := by
    simpa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] using ht
  simp [buchstabContinuousExtension, max_eq_left ht'.1]

theorem hasDerivAt_buchstabAux {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabAux (buchstabFunction (u - 1)) u := by
  have hext := continuous_buchstabContinuousExtension
  have hprim := intervalIntegral.integral_hasDerivAt_right
    (a := (1 : ℝ)) (b := u - 1)
    (hext.intervalIntegrable _ _)
    hext.aestronglyMeasurable.stronglyMeasurableAtFilter hext.continuousAt
  have hcomp := hprim.comp u ((hasDerivAt_id u).sub_const 1)
  have hright : HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1)) u := by
    have h := hcomp.const_add 1
    change HasDerivAt
      (fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t)
      (buchstabContinuousExtension (u - 1) * 1) u at h
    simpa only [mul_one] using h
  have heq : buchstabAux =ᶠ[nhds u]
      fun v : ℝ ↦ 1 + ∫ t in 1..v - 1, buchstabContinuousExtension t := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [buchstabAux_eq_one_add_integral hv,
      integral_buchstabContinuousExtension_eq hv.le]
  have h := hright.congr_of_eventuallyEq heq
  simpa [buchstabContinuousExtension, max_eq_left (by linarith : (1 : ℝ) ≤ u - 1)] using h

theorem hasDerivAt_mul_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt (fun v ↦ v * buchstabFunction v)
      (buchstabFunction (u - 1)) u := by
  have heq : (fun v : ℝ ↦ v * buchstabFunction v) =ᶠ[nhds u] buchstabAux := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact mul_buchstabFunction hv.le
  exact (hasDerivAt_buchstabAux hu).congr_of_eventuallyEq heq

theorem hasDerivAt_buchstabFunction {u : ℝ} (hu : 2 < u) :
    HasDerivAt buchstabFunction
      ((buchstabFunction (u - 1) - buchstabFunction u) / u) u := by
  have hu0 : u ≠ 0 := by linarith
  have hquot := (hasDerivAt_buchstabAux hu).div (hasDerivAt_id u) hu0
  have hEq : ∀ᶠ v in nhds u, buchstabFunction v = buchstabAux v / v := by
    filter_upwards [Ioi_mem_nhds (show 1 < u by linarith)] with v hv
    exact buchstabFunction_eq_aux_div hv.le
  have h := hquot.congr_of_eventuallyEq hEq
  apply h.congr_deriv
  dsimp only [id_eq, one_mul]
  rw [← mul_buchstabFunction (show 1 ≤ u by linarith)]
  field_simp

private theorem buchstabStage_nonneg : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    0 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

private theorem buchstabStage_one_le : ∀ n : ℕ, ∀ {u : ℝ}, 1 ≤ u →
    1 ≤ buchstabStage n u
  | 0, _, _ => by simp [buchstabStage]
  | n + 1, u, hu => by
      by_cases hu2 : u ≤ 2
      · simp [buchstabStage, hu2]
      · rw [buchstabStage_succ_eq_integral (lt_of_not_ge hu2)]
        have hInt : 0 ≤ ∫ t in 1..u - 1, buchstabStage n t / t := by
          apply intervalIntegral.integral_nonneg (by linarith)
          intro t ht
          have ht1 : 1 ≤ t := by linarith [ht.1]
          exact div_nonneg (buchstabStage_nonneg n ht1) (by linarith)
        linarith

theorem buchstabAux_one_le {u : ℝ} (hu : 1 ≤ u) :
    1 ≤ buchstabAux u := by
  rw [buchstabAux_eq_stage (n := ⌈u⌉₊) hu
    ((Nat.le_ceil u).trans (by norm_num))]
  exact buchstabStage_one_le _ hu

theorem buchstabFunction_nonneg {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ buchstabFunction u := by
  rw [buchstabFunction_eq_aux_div hu]
  exact div_nonneg (buchstabAux_one_le hu |>.trans' zero_le_one) (by linarith)

theorem inv_le_buchstabFunction {u : ℝ} (hu : 1 ≤ u) :
    u⁻¹ ≤ buchstabFunction u := by
  rw [buchstabFunction_eq_aux_div hu, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (buchstabAux_one_le hu) (by linarith)

private theorem buchstabFunction_le_one_induction : ∀ n : ℕ,
    ∀ {u : ℝ}, 1 ≤ u → u ≤ n + 2 → buchstabFunction u ≤ 1
  | 0, u, hu1, hu2 => by
      rw [buchstabFunction_eq_inv hu1 (by simpa using hu2)]
      exact inv_le_one_of_one_le₀ hu1
  | n + 1, u, hu1, huN => by
      by_cases hu2 : u ≤ 2
      · rw [buchstabFunction_eq_inv hu1 hu2]
        exact inv_le_one_of_one_le₀ hu1
      · have hu2' : 2 < u := lt_of_not_ge hu2
        rw [buchstabFunction_eq_aux_div hu1,
          buchstabAux_eq_one_add_integral hu2']
        rw [div_le_iff₀ (by linarith : 0 < u)]
        have hInt : (∫ t in 1..u - 1, buchstabFunction t) ≤ u - 2 := by
          have hcont : ContinuousOn buchstabFunction (Set.Icc (1 : ℝ) (u - 1)) :=
            continuousOn_buchstabFunction.mono (by
              intro t ht
              exact ht.1)
          calc
            (∫ t in 1..u - 1, buchstabFunction t) ≤
                ∫ _t in 1..u - 1, (1 : ℝ) := by
              apply intervalIntegral.integral_mono_on (by linarith)
              · exact ContinuousOn.intervalIntegrable (by
                  rwa [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)])
              · exact continuousOn_const.intervalIntegrable
              · intro t ht
                have ht1 : 1 ≤ t := ht.1
                have htu : t ≤ n + 2 := by
                  norm_num at huN ⊢
                  linarith [ht.2]
                exact buchstabFunction_le_one_induction n ht1 htu
            _ = u - 2 := by simp; ring
        linarith

theorem buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    buchstabFunction u ≤ 1 := by
  let n : ℕ := ⌈u⌉₊
  apply buchstabFunction_le_one_induction n hu
  dsimp [n]
  exact (Nat.le_ceil u).trans (by norm_num)

theorem abs_buchstabFunction_le_one {u : ℝ} (hu : 1 ≤ u) :
    |buchstabFunction u| ≤ 1 := by
  rw [abs_of_nonneg (buchstabFunction_nonneg hu)]
  exact buchstabFunction_le_one hu

theorem norm_deriv_mul_buchstabFunction_le_one {u : ℝ} (hu : 2 < u) :
    ‖deriv (fun v ↦ v * buchstabFunction v) u‖ ≤ 1 := by
  rw [(hasDerivAt_mul_buchstabFunction hu).deriv]
  simpa only [Real.norm_eq_abs] using
    abs_buchstabFunction_le_one (show 1 ≤ u - 1 by linarith)

theorem abs_deriv_buchstabFunction_le_two_div {u : ℝ} (hu : 2 < u) :
    |deriv buchstabFunction u| ≤ 2 / u := by
  rw [(hasDerivAt_buchstabFunction hu).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have hnum : |buchstabFunction (u - 1) - buchstabFunction u| ≤ 2 := by
    calc
      |buchstabFunction (u - 1) - buchstabFunction u| ≤
          |buchstabFunction (u - 1)| + |buchstabFunction u| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add
        (abs_buchstabFunction_le_one (by linarith))
        (abs_buchstabFunction_le_one (by linarith))
      _ = 2 := by norm_num
  exact div_le_div_of_nonneg_right hnum (by linarith)

theorem abs_buchstabFunction_sub_shift_le_two_div {u : ℝ} (hu : 3 < u) :
    |buchstabFunction u - buchstabFunction (u - 1)| ≤ 2 / (u - 1) := by
  have hdiff : ∀ x ∈ Set.Icc (u - 1) u,
      DifferentiableAt ℝ buchstabFunction x := by
    intro x hx
    exact (hasDerivAt_buchstabFunction (by linarith [hx.1])).differentiableAt
  have hbound : ∀ x ∈ Set.Icc (u - 1) u,
      ‖deriv buchstabFunction x‖ ≤ 2 / (u - 1) := by
    intro x hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / x :=
        abs_deriv_buchstabFunction_le_two_div (by linarith [hx.1])
      _ ≤ 2 / (u - 1) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have hmv := (convex_Icc (u - 1) u).norm_image_sub_le_of_norm_deriv_le
    hdiff hbound (Set.left_mem_Icc.mpr (by linarith))
      (Set.right_mem_Icc.mpr (by linarith))
  simpa only [show u - (u - 1) = 1 by ring, norm_one, mul_one, Real.norm_eq_abs] using hmv

theorem abs_deriv_buchstabFunction_le_two_div_mul_sub_one {u : ℝ}
    (hu : 3 < u) :
    |deriv buchstabFunction u| ≤ 2 / (u * (u - 1)) := by
  rw [(hasDerivAt_buchstabFunction (by linarith)).deriv, abs_div,
    abs_of_pos (by linarith : 0 < u)]
  have h := abs_buchstabFunction_sub_shift_le_two_div hu
  rw [abs_sub_comm] at h
  calc
    |buchstabFunction (u - 1) - buchstabFunction u| / u ≤
        (2 / (u - 1)) / u :=
      div_le_div_of_nonneg_right h (by linarith)
    _ = 2 / (u * (u - 1)) := by
      field_simp [show u ≠ 0 by linarith, show u - 1 ≠ 0 by linarith]

theorem continuousOn_deriv_buchstabFunction :
    ContinuousOn (deriv buchstabFunction) (Set.Ioi 2) := by
  have hω : ContinuousOn buchstabFunction (Set.Ioi (2 : ℝ)) :=
    continuousOn_buchstabFunction.mono (Set.Ioi_subset_Ici_self.trans
      (Set.Ici_subset_Ici.mpr (by norm_num)))
  have hshift : ContinuousOn (fun u : ℝ ↦ buchstabFunction (u - 1))
      (Set.Ioi 2) := by
    apply continuousOn_buchstabFunction.comp
      (continuousOn_id.sub continuousOn_const)
    intro u hu
    change 1 ≤ u - 1
    linarith [Set.mem_Ioi.mp hu]
  have hformula : ContinuousOn
      (fun u : ℝ ↦ (buchstabFunction (u - 1) - buchstabFunction u) / u)
      (Set.Ioi 2) :=
    (hshift.sub hω).div continuousOn_id fun u hu ↦ by
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
  exact hformula.congr fun u hu ↦
    (hasDerivAt_buchstabFunction (Set.mem_Ioi.mp hu)).deriv

theorem integrableOn_deriv_buchstabFunction :
    IntegrableOn (deriv buchstabFunction) (Set.Ioi 3) := by
  have hmodel : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (3 : ℝ))
      (m := (-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · exact (continuousOn_deriv_buchstabFunction.mono
      (Set.Ioi_subset_Ioi (by norm_num))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs]
    calc
      |deriv buchstabFunction x| ≤ 2 / (x * (x - 1)) :=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one hx3
      _ ≤ 2 / ((x - 1) * (x - 1)) := by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ) := by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv, zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]

noncomputable def buchstabLimit : ℝ :=
  limUnder atTop buchstabFunction

theorem tendsto_buchstabFunction_atTop :
    Tendsto buchstabFunction atTop (nhds buchstabLimit) := by
  exact tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (a := (3 : ℝ))
    (fun x hx ↦ ((hasDerivAt_buchstabFunction
      (by linarith [Set.mem_Ioi.mp hx])).differentiableAt).hasDerivAt)
    integrableOn_deriv_buchstabFunction

theorem buchstabLimit_nonneg : 0 ≤ buchstabLimit := by
  apply ge_of_tendsto tendsto_buchstabFunction_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  exact buchstabFunction_nonneg hu

theorem buchstabLimit_le_one : buchstabLimit ≤ 1 := by
  apply le_of_tendsto tendsto_buchstabFunction_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  exact buchstabFunction_le_one hu

theorem abs_buchstabFunction_sub_le_two_div_sub_one {u v : ℝ}
    (hu : 3 < u) (huv : u ≤ v) :
    |buchstabFunction v - buchstabFunction u| ≤ 2 / (u - 1) := by
  let g : ℝ → ℝ := fun t ↦ 2 / ((t - 1) * (t - 1))
  let G : ℝ → ℝ := fun t ↦ -2 / (t - 1)
  have hderivCont : ContinuousOn (deriv buchstabFunction) (Set.Icc u v) :=
    continuousOn_deriv_buchstabFunction.mono (by
      intro t ht
      exact Set.mem_Ioi.mpr (by linarith [ht.1]))
  have hderivInt : IntervalIntegrable (deriv buchstabFunction) volume u v := by
    rw [← Set.uIcc_of_le huv] at hderivCont
    exact hderivCont.intervalIntegrable
  have hFTC : (∫ t in u..v, deriv buchstabFunction t) =
      buchstabFunction v - buchstabFunction u := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      have ht' : t ∈ Set.Icc u v := by simpa [Set.uIcc_of_le huv] using ht
      exact ((hasDerivAt_buchstabFunction
        (by linarith [ht'.1])).differentiableAt).hasDerivAt
    · exact hderivInt
  have hgCont : ContinuousOn g (Set.Icc u v) := by
    unfold g
    apply continuousOn_const.div
      ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))
    intro t ht
    change (t - 1) * (t - 1) ≠ 0
    exact mul_ne_zero (by linarith [ht.1]) (by linarith [ht.1])
  have hgInt : IntervalIntegrable g volume u v := by
    rw [← Set.uIcc_of_le huv] at hgCont
    exact hgCont.intervalIntegrable
  have hmono : (∫ t in u..v, |deriv buchstabFunction t|) ≤
      ∫ t in u..v, g t := by
    apply intervalIntegral.integral_mono_on huv hderivInt.norm hgInt
    intro t ht
    have ht3 : 3 < t := by linarith [ht.1]
    calc
      |deriv buchstabFunction t| ≤ 2 / (t * (t - 1)) :=
        abs_deriv_buchstabFunction_le_two_div_mul_sub_one ht3
      _ ≤ 2 / ((t - 1) * (t - 1)) := by
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      _ = g t := rfl
  have hGderiv : ∀ t ∈ Set.uIcc u v, HasDerivAt G (g t) t := by
    intro t ht
    have ht' : t ∈ Set.Icc u v := by simpa [Set.uIcc_of_le huv] using ht
    have ht0 : t - 1 ≠ 0 := by linarith [ht'.1]
    dsimp only [G, g]
    have h := (hasDerivAt_const t (-2 : ℝ)).div
      ((hasDerivAt_id t).sub_const 1) ht0
    have hfun : HasDerivAt (fun x : ℝ ↦ -2 / (x - 1))
        ((0 * (t - 1) - -2 * 1) / (t - 1) ^ 2) t := by
      apply h.congr_of_eventuallyEq
      filter_upwards with x
      rfl
    apply hfun.congr_deriv
    norm_num [pow_two]
  have hgEval : (∫ t in u..v, g t) = G v - G u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hgInt
  calc
    |buchstabFunction v - buchstabFunction u| =
        |∫ t in u..v, deriv buchstabFunction t| := by rw [hFTC]
    _ ≤ ∫ t in u..v, |deriv buchstabFunction t| :=
      intervalIntegral.abs_integral_le_integral_abs huv
    _ ≤ ∫ t in u..v, g t := hmono
    _ = G v - G u := hgEval
    _ ≤ 2 / (u - 1) := by
      dsimp [G]
      have hv : 0 ≤ 2 / (v - 1) := div_nonneg (by norm_num) (by linarith)
      calc
        -2 / (v - 1) - -2 / (u - 1) =
            2 / (u - 1) - 2 / (v - 1) := by ring
        _ ≤ 2 / (u - 1) := sub_le_self _ hv

theorem abs_buchstabFunction_sub_limit_le_two_div_sub_one {u : ℝ}
    (hu : 3 < u) :
    |buchstabFunction u - buchstabLimit| ≤ 2 / (u - 1) := by
  have ht : Tendsto (fun v : ℝ ↦
      |buchstabFunction v - buchstabFunction u|) atTop
      (nhds |buchstabLimit - buchstabFunction u|) :=
    (tendsto_buchstabFunction_atTop.sub tendsto_const_nhds).abs
  have hle : |buchstabLimit - buchstabFunction u| ≤ 2 / (u - 1) := by
    apply le_of_tendsto ht
    filter_upwards [eventually_ge_atTop u] with v hv
    exact abs_buchstabFunction_sub_le_two_div_sub_one hu hv
  simpa only [abs_sub_comm] using hle

theorem integrableOn_buchstabFunction_sub_limit_div :
    IntegrableOn (fun u : ℝ ↦
      (buchstabFunction u - buchstabLimit) / u) (Set.Ioi 3) := by
  have hmodel : IntegrableOn
      (fun x : ℝ ↦ 2 * (x + (-1)) ^ (-2 : ℝ)) (Set.Ioi 3) :=
    (integrableOn_add_rpow_Ioi_of_lt (a := (-2 : ℝ)) (c := (3 : ℝ))
      (m := (-1 : ℝ)) (by norm_num) (by norm_num)).const_mul 2
  apply hmodel.mono'
  · have hω : ContinuousOn buchstabFunction (Set.Ioi (3 : ℝ)) :=
      continuousOn_buchstabFunction.mono (by
        intro u hu
        exact Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hu]))
    have hcont : ContinuousOn (fun u : ℝ ↦
        (buchstabFunction u - buchstabLimit) / u) (Set.Ioi 3) := by
      apply (hω.sub continuousOn_const).div continuousOn_id
      intro u hu
      change u ≠ 0
      exact ne_of_gt (by linarith [Set.mem_Ioi.mp hu])
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx3 : 3 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < x)]
    calc
      |buchstabFunction x - buchstabLimit| / x ≤
          (2 / (x - 1)) / x :=
        div_le_div_of_nonneg_right
          (abs_buchstabFunction_sub_limit_le_two_div_sub_one hx3)
          (by linarith)
      _ ≤ 2 / ((x - 1) * (x - 1)) := by
        rw [div_div]
        exact div_le_div_of_nonneg_left (by norm_num)
          (mul_pos (by linarith) (by linarith))
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      _ = 2 * (x + (-1)) ^ (-2 : ℝ) := by
        rw [show x + (-1) = x - 1 by ring,
          show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
          Real.rpow_intCast]
        norm_num [div_eq_mul_inv, zpow_neg]
        field_simp [show x - 1 ≠ 0 by linarith]

noncomputable def buchstabLaplace (s : ℝ) : ℝ :=
  ∫ u in Set.Ioi (1 : ℝ), buchstabFunction u * Real.exp (-s * u)

theorem measurable_buchstabFunction : Measurable buchstabFunction := by
  have hlow : ContinuousOn buchstabFunction (Set.Iio (1 : ℝ)) := by
    have hz : ∀ u ∈ Set.Iio (1 : ℝ), buchstabFunction u = 0 := by
      intro u hu
      rw [buchstabFunction, if_pos (Set.mem_Iio.mp hu)]
    exact continuousOn_const.congr fun u hu ↦ hz u hu
  have hhigh : ContinuousOn buchstabFunction (Set.Ici (1 : ℝ)) :=
    continuousOn_buchstabFunction
  have hpiece : buchstabFunction = (Set.Ici (1 : ℝ)).piecewise
      buchstabFunction (fun _ ↦ 0) := by
    funext u
    by_cases hu : 1 ≤ u
    · simp [hu]
    · simp [Set.piecewise, hu, buchstabFunction, lt_of_not_ge hu]
  rw [hpiece]
  exact hhigh.measurable_piecewise
    (continuousOn_const.mono (by
      intro u hu
      exact Set.mem_Iio.mpr (lt_of_not_ge hu))) measurableSet_Ici

theorem integrableOn_buchstabLaplace_integrand {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 1) :=
    exp_neg_integrableOn_Ioi 1 hs
  apply hexp.mono'
  · have hprod : Measurable (fun u : ℝ ↦
        buchstabFunction u * Real.exp (-s * u)) :=
      measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hprod.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)

private theorem integrableOn_id_mul_exp_neg_mul {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦ u * Real.exp (-s * u)) (Set.Ioi 1) := by
  let f : ℝ → ℝ := fun t ↦ Real.exp (-t) * t
  have hf : IntegrableOn f (Set.Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := (2 : ℝ)) (by norm_num)
    convert h using 1
    funext u
    norm_num [f, Real.rpow_one, mul_comm]
  have hcomp : IntegrableOn (fun u : ℝ ↦ f (s * u)) (Set.Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff f 0 hs).mpr (by simpa using hf)
  have hscaled : IntegrableOn (fun u : ℝ ↦ s⁻¹ * f (s * u)) (Set.Ioi 0) :=
    Integrable.const_mul hcomp s⁻¹
  have htarget : IntegrableOn (fun u : ℝ ↦
      u * Real.exp (-s * u)) (Set.Ioi 0) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [f]
    field_simp [hs.ne']
  exact htarget.mono_set (Set.Ioi_subset_Ioi (by norm_num))

private theorem integrableOn_buchstabLaplace_deriv_integrand {s : ℝ}
    (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      -u * buchstabFunction u * Real.exp (-s * u)) (Set.Ioi 1) := by
  have hmodel := integrableOn_id_mul_exp_neg_mul hs
  apply hmodel.mono'
  · have hm : Measurable (fun u : ℝ ↦
        -u * buchstabFunction u * Real.exp (-s * u)) :=
      (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_neg, abs_of_pos (by linarith : 0 < u)]
    calc
      u * |buchstabFunction u| * Real.exp (-s * u) ≤
          u * 1 * Real.exp (-s * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ = u * Real.exp (-s * u) := by ring

theorem hasDerivAt_buchstabLaplace {s : ℝ} (hs : 0 < s) :
    HasDerivAt buchstabLaplace
      (∫ u in Set.Ioi (1 : ℝ),
        -(u * buchstabFunction u * Real.exp (-s * u))) s := by
  let P : ℝ → ℝ → ℝ := fun x u ↦
    buchstabFunction u * Real.exp (-x * u)
  let P' : ℝ → ℝ → ℝ := fun x u ↦
    -u * buchstabFunction u * Real.exp (-x * u)
  let b : ℝ → ℝ := fun u ↦
    u * Real.exp (-(s / 2) * u)
  have hsHalf : 0 < s / 2 := by linarith
  have hnhds : Set.Ioi (s / 2) ∈ nhds s := Ioi_mem_nhds (by linarith)
  have hPmeas : ∀ᶠ x in nhds s,
      AEStronglyMeasurable (P x) (volume.restrict (Set.Ioi 1)) := by
    filter_upwards with x
    have hm : Measurable (P x) := by
      unfold P
      exact measurable_buchstabFunction.mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -x * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hPint : Integrable (P s) (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn (P s) (Set.Ioi 1)
    simpa [P] using integrableOn_buchstabLaplace_integrand hs
  have hP'meas : AEStronglyMeasurable (P' s)
      (volume.restrict (Set.Ioi 1)) := by
    have hm : Measurable (P' s) := by
      unfold P'
      exact (measurable_id.neg.mul measurable_buchstabFunction).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  have hbint : Integrable b (volume.restrict (Set.Ioi 1)) := by
    change IntegrableOn b (Set.Ioi 1)
    simpa [b] using integrableOn_id_mul_exp_neg_mul hsHalf
  have hbound : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), ‖P' x u‖ ≤ b u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro x hx
    have hu1 : 1 ≤ u := (Set.mem_Ioi.mp hu).le
    have hu0 : 0 ≤ u := zero_le_one.trans hu1
    have hexp : Real.exp (-x * u) ≤ Real.exp (-(s / 2) * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
    dsimp [P', b]
    calc
      u * |buchstabFunction u| * Real.exp (-x * u) ≤
          u * 1 * Real.exp (-x * u) := by
        gcongr
        exact abs_buchstabFunction_le_one hu1
      _ ≤ u * Real.exp (-(s / 2) * u) := by
        simpa using mul_le_mul_of_nonneg_left hexp hu0
  have hdiff : ∀ᵐ u ∂(volume.restrict (Set.Ioi 1)),
      ∀ x ∈ Set.Ioi (s / 2), HasDerivAt (P · u) (P' x u) x := by
    filter_upwards with u
    intro x hx
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y * u))
        (-u * Real.exp (-x * u)) x := by
      have hinner : HasDerivAt (fun y : ℝ ↦ -y * u) (-u) x := by
        simpa [mul_neg, neg_mul] using (hasDerivAt_id x).mul_const (-u)
      apply hinner.exp.congr_deriv
      ring
    dsimp [P, P']
    have hc := hexp.const_mul (buchstabFunction u)
    apply hc.congr_deriv
    ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := P) (x₀ := s) (s := Set.Ioi (s / 2)) (bound := b)
    hnhds hPmeas hPint hP'meas hbound hbint hdiff
  change HasDerivAt
    (fun n : ℝ ↦ ∫ u in Set.Ioi (1 : ℝ),
      buchstabFunction u * Real.exp (-n * u))
    (∫ u in Set.Ioi (1 : ℝ),
      -(u * buchstabFunction u * Real.exp (-s * u))) s
  simpa [P, P'] using hmain.2

theorem differentiableOn_buchstabLaplace :
    DifferentiableOn ℝ buchstabLaplace (Set.Ioi 0) := by
  intro s hs
  exact DifferentiableAt.differentiableWithinAt
    (hasDerivAt_buchstabLaplace (Set.mem_Ioi.mp hs)).differentiableAt

private theorem integrableOn_buchstabShift_mul_exp {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2) := by
  have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u)) (Set.Ioi 2) :=
    exp_neg_integrableOn_Ioi 2 hs
  apply hexp.mono'
  · have hm : Measurable (fun u : ℝ ↦
        buchstabFunction (u - 1) * Real.exp (-s * u)) :=
      (measurable_buchstabFunction.comp
        (measurable_id.sub measurable_const)).mul
        ((Real.continuous_exp.comp
          (show Continuous (fun u : ℝ ↦ -s * u) from
            continuous_const.mul continuous_id)).measurable)
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : 1 ≤ u - 1 := by linarith [Set.mem_Ioi.mp hu]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (abs_buchstabFunction_le_one hu1)

private theorem integrableOn_mul_buchstab_mul_exp_deriv {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2) := by
  have hbase := integrableOn_buchstabLaplace_deriv_integrand hs
  have hscaled : IntegrableOn (fun u : ℝ ↦
      s * (-u * buchstabFunction u * Real.exp (-s * u))) (Set.Ioi 1) :=
    Integrable.const_mul hbase s
  have hcongr : IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 1) := by
    apply hscaled.congr_fun _ measurableSet_Ioi
    intro u hu
    ring
  exact hcongr.mono_set (Set.Ioi_subset_Ioi (by norm_num))

theorem integral_mul_buchstab_mul_exp_Ioi_two {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (2 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      Real.exp (-s * 2) / s +
        (1 / s) * ∫ u in Set.Ioi (2 : ℝ),
          buchstabFunction (u - 1) * Real.exp (-s * u) := by
  let g : ℝ → ℝ := fun u ↦ u * buchstabFunction u
  let g' : ℝ → ℝ := fun u ↦ buchstabFunction (u - 1)
  let e : ℝ → ℝ := fun u ↦ Real.exp (-s * u)
  let e' : ℝ → ℝ := fun u ↦ -s * Real.exp (-s * u)
  have hg : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    exact hasDerivAt_mul_buchstabFunction (Set.mem_Ioi.mp hu)
  have he : ∀ u ∈ Set.Ioi (2 : ℝ), HasDerivAt e (e' u) u := by
    intro u hu
    dsimp [e, e']
    have hinner : HasDerivAt (fun x : ℝ ↦ -s * x) (-s) u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul (-s)
    apply hinner.exp.congr_deriv
    ring
  have hge' : IntegrableOn (g * e') (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      (u * buchstabFunction u) * (-s * Real.exp (-s * u))) (Set.Ioi 2)
    exact integrableOn_mul_buchstab_mul_exp_deriv hs
  have hg'e : IntegrableOn (g' * e) (Set.Ioi (2 : ℝ)) := by
    change IntegrableOn (fun u : ℝ ↦
      buchstabFunction (u - 1) * Real.exp (-s * u)) (Set.Ioi 2)
    exact integrableOn_buchstabShift_mul_exp hs
  have hzero : Tendsto (g * e) (nhdsWithin 2 (Set.Ioi 2))
      (nhds (Real.exp (-s * 2))) := by
    have hω2 : ContinuousAt buchstabFunction 2 :=
      continuousOn_buchstabFunction.continuousAt
        (Ici_mem_nhds (by norm_num))
    have hprod : ContinuousAt (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u)) 2 :=
      (continuousAt_id.mul hω2).mul
        (Real.continuous_exp.continuousAt.comp
          ((continuousAt_const.mul continuousAt_id)))
    have ht : Tendsto (fun u : ℝ ↦
        (u * buchstabFunction u) * Real.exp (-s * u))
        (nhdsWithin 2 (Set.Ioi 2))
        (nhds ((2 * buchstabFunction 2) * Real.exp (-s * 2))) :=
      hprod.tendsto.mono_left inf_le_left
    change Tendsto (fun u : ℝ ↦
      (u * buchstabFunction u) * Real.exp (-s * u))
      (nhdsWithin 2 (Set.Ioi 2)) (nhds (Real.exp (-s * 2)))
    simpa [buchstabFunction_eq_inv (u := (2 : ℝ))
      (by norm_num) (by norm_num)] using ht
  have hinfty : Tendsto (g * e) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (g := fun u : ℝ ↦
      u ^ (1 : ℝ) * Real.exp (-s * u))
    · filter_upwards with u
      exact norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu0 : 0 ≤ u := zero_le_one.trans hu
      change ‖(u * buchstabFunction u) * Real.exp (-s * u)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg hu0, abs_of_pos (Real.exp_pos _)]
      calc
        u * |buchstabFunction u| * Real.exp (-s * u) ≤
            u * 1 * Real.exp (-s * u) := by
          gcongr
          exact abs_buchstabFunction_le_one hu
        _ = u ^ (1 : ℝ) * Real.exp (-s * u) := by
          rw [Real.rpow_one, mul_one]
    · exact tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 s hs
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul
    hg he hge' hg'e hzero hinfty
  have hleft : (∫ u in Set.Ioi (2 : ℝ), g u * e' u) =
      -s * ∫ u in Set.Ioi (2 : ℝ), g u * e u := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [e']
    ring
  rw [hleft] at hibp
  dsimp [g, g', e] at hibp ⊢
  have hs0 : s ≠ 0 := hs.ne'
  let A := ∫ u in Set.Ioi (2 : ℝ),
    u * buchstabFunction u * Real.exp (-s * u)
  let B := ∫ u in Set.Ioi (2 : ℝ),
    buchstabFunction (u - 1) * Real.exp (-s * u)
  let E := Real.exp (-s * 2)
  have hAB : s * A = E + B := by
    dsimp [A, B, E]
    linarith [hibp]
  change A = E / s + (1 / s) * B
  calc
    A = (E + B) / s := (eq_div_iff hs0).2 (by simpa [mul_comm] using hAB)
    _ = E / s + (1 / s) * B := by field_simp [hs0]

theorem integral_buchstabShift_mul_exp_Ioi_two {s : ℝ} :
    (∫ u in Set.Ioi (2 : ℝ),
      buchstabFunction (u - 1) * Real.exp (-s * u)) =
      Real.exp (-s) * buchstabLaplace s := by
  let h : ℝ → ℝ := fun u ↦
    buchstabFunction (u - 1) * Real.exp (-s * u)
  calc
    (∫ u in Set.Ioi (2 : ℝ),
        buchstabFunction (u - 1) * Real.exp (-s * u)) =
        ∫ u : ℝ, (Set.Ioi (2 : ℝ)).indicator h u := by
      rw [integral_indicator measurableSet_Ioi]
    _ = ∫ v : ℝ, (Set.Ioi (2 : ℝ)).indicator h (v + 1) := by
      rw [integral_add_right_eq_self]
    _ = ∫ v : ℝ, (Set.Ioi (1 : ℝ)).indicator
        (fun v ↦ Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v))) v := by
      apply integral_congr_ae
      filter_upwards with v
      by_cases hv : 1 < v
      · rw [Set.indicator_of_mem (show v + 1 ∈ Set.Ioi (2 : ℝ) by
            exact Set.mem_Ioi.mpr (by linarith)),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hv)]
        dsimp [h]
        rw [show v + 1 - 1 = v by ring,
          show -s * (v + 1) = -s + (-s * v) by ring, Real.exp_add]
        ring_nf
      · rw [Set.indicator_of_notMem (show v + 1 ∉ Set.Ioi (2 : ℝ) by
            intro hv'
            exact hv (by linarith [Set.mem_Ioi.mp hv'])),
          Set.indicator_of_notMem (show v ∉ Set.Ioi (1 : ℝ) by exact hv)]
    _ = ∫ v in Set.Ioi (1 : ℝ), Real.exp (-s) *
          (buchstabFunction v * Real.exp (-s * v)) := by
      rw [integral_indicator measurableSet_Ioi]
    _ = Real.exp (-s) * buchstabLaplace s := by
      rw [integral_const_mul]
      rfl

theorem integral_mul_buchstab_mul_exp_Ioi_one {s : ℝ} (hs : 0 < s) :
    (∫ u in Set.Ioi (1 : ℝ),
      (u * buchstabFunction u) * Real.exp (-s * u)) =
      (Real.exp (-s) / s) * (1 + buchstabLaplace s) := by
  let q : ℝ → ℝ := fun u ↦
    (u * buchstabFunction u) * Real.exp (-s * u)
  have hq1 : IntegrableOn q (Set.Ioi (1 : ℝ)) := by
    have h := (integrableOn_buchstabLaplace_deriv_integrand hs).neg
    apply h.congr_fun _ measurableSet_Ioi
    intro u hu
    dsimp [q]
    ring
  have hq2 : IntegrableOn q (Set.Ioi (2 : ℝ)) :=
    hq1.mono_set (Set.Ioi_subset_Ioi (by norm_num))
  have hsplit := intervalIntegral.integral_interval_add_Ioi hq1 hq2
  have hfinite : (∫ u in (1 : ℝ)..2, q u) =
      ∫ u in (1 : ℝ)..2, Real.exp (-s * u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' : u ∈ Set.Icc (1 : ℝ) 2 := by
      simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hu
    dsimp [q]
    rw [buchstabFunction_eq_inv hu'.1 hu'.2]
    have hu0 : u ≠ 0 := ne_of_gt (zero_lt_one.trans_le hu'.1)
    field_simp [hu0]
  have hexp1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
  have hexp2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
      (Set.Ioi 2) := exp_neg_integrableOn_Ioi 2 hs
  have hexpSplit := intervalIntegral.integral_interval_add_Ioi hexp1 hexp2
  have hexpTail (c : ℝ) :
      (∫ u in Set.Ioi c, Real.exp (-s * u)) = Real.exp (-s * c) / s := by
    have h := integral_exp_mul_Ioi (a := -s) (by linarith) c
    rw [h]
    field_simp [hs.ne']
  rw [hexpTail 1, hexpTail 2] at hexpSplit
  rw [hfinite] at hsplit
  have htail := integral_mul_buchstab_mul_exp_Ioi_two hs
  rw [integral_buchstabShift_mul_exp_Ioi_two] at htail
  dsimp [q] at hsplit ⊢
  rw [htail] at hsplit
  have hs0 : s ≠ 0 := hs.ne'
  field_simp [hs0] at hexpSplit hsplit ⊢
  nlinarith [hsplit, hexpSplit]

theorem buchstabLaplace_nonneg {s : ℝ} : 0 ≤ buchstabLaplace s := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro u hu
  exact mul_nonneg
    (buchstabFunction_nonneg (Set.mem_Ioi.mp hu).le)
    (Real.exp_pos _).le

theorem buchstabLaplace_ode {s : ℝ} (hs : 0 < s) :
    s * deriv buchstabLaplace s +
      Real.exp (-s) * (1 + buchstabLaplace s) = 0 := by
  have hd := (hasDerivAt_buchstabLaplace hs).deriv
  rw [integral_neg] at hd
  have htotal := integral_mul_buchstab_mul_exp_Ioi_one hs
  rw [hd, htotal]
  field_simp [hs.ne']
  ring

theorem tendsto_buchstabLaplace_atTop :
    Tendsto buchstabLaplace atTop (nhds 0) := by
  apply squeeze_zero' (g := fun s : ℝ ↦ Real.exp (-s))
  · filter_upwards with s
    exact buchstabLaplace_nonneg
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs1
    have hs : 0 < s := zero_lt_one.trans_le hs1
    have hFint := integrableOn_buchstabLaplace_integrand hs
    have hexp : IntegrableOn (fun u : ℝ ↦ Real.exp (-s * u))
        (Set.Ioi 1) := exp_neg_integrableOn_Ioi 1 hs
    have hle : buchstabLaplace s ≤
        ∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u) := by
      apply setIntegral_mono_on hFint hexp measurableSet_Ioi
      intro u hu
      exact mul_le_of_le_one_left (Real.exp_pos _).le
        (buchstabFunction_le_one (Set.mem_Ioi.mp hu).le)
    have heval : (∫ u in Set.Ioi (1 : ℝ), Real.exp (-s * u)) =
        Real.exp (-s) / s := by
      have h := integral_exp_mul_Ioi (a := -s) (by linarith) 1
      rw [h]
      field_simp [hs.ne']
    rw [heval] at hle
    exact hle.trans (div_le_self (Real.exp_pos _).le hs1)
  · exact Real.tendsto_exp_neg_atTop_nhds_zero

theorem one_add_buchstabLaplace_eq_exponentialIntegral {s : ℝ} (hs : 0 < s) :
    1 + buchstabLaplace s = Real.exp
      (∫ t in Set.Ioi s, Real.exp (-t) / t) := by
  exact laplace_ode_solution differentiableOn_buchstabLaplace
    (fun x hx ↦ by linarith [buchstabLaplace_nonneg (s := x)])
    (fun x hx ↦ buchstabLaplace_ode hx)
    tendsto_buchstabLaplace_atTop s hs

theorem buchstabLimit_eq_exp_neg_eulerMascheroniConstant :
    buchstabLimit = Real.exp (-Real.eulerMascheroniConstant) := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have hzero : Tendsto (fun s : ℝ ↦ s) l (nhds 0) :=
    tendsto_id.mono_left inf_le_left
  have hleft : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l (nhds buchstabLimit) := by
    have hab : Tendsto (fun s : ℝ ↦ s * buchstabLaplace s) l
        (nhds buchstabLimit) :=
      laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
        measurable_buchstabFunction (by norm_num)
        (fun u hu ↦ abs_buchstabFunction_le_one hu)
        tendsto_buchstabFunction_atTop
    have hsum := hzero.add hab
    simpa [mul_add] using hsum
  have hright : Tendsto (fun s : ℝ ↦
      s * (1 + buchstabLaplace s)) l
      (nhds (Real.exp (-Real.eulerMascheroniConstant))) := by
    apply exponentialIntegral_exp_limit.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [one_add_buchstabLaplace_eq_exponentialIntegral hs]
  exact tendsto_nhds_unique hleft hright

theorem abs_buchstabFunction_sub_exp_neg_eulerMascheroni_le {u : ℝ}
    (hu : 3 < u) :
    |buchstabFunction u - Real.exp (-Real.eulerMascheroniConstant)| ≤
      2 / (u - 1) := by
  rw [← buchstabLimit_eq_exp_neg_eulerMascheroniConstant]
  exact abs_buchstabFunction_sub_limit_le_two_div_sub_one hu

theorem integrableOn_buchstabFunction_sub_exp_neg_eulerMascheroni_div :
    IntegrableOn (fun u : ℝ ↦
      (buchstabFunction u - Real.exp (-Real.eulerMascheroniConstant)) / u)
      (Set.Ioi 3) := by
  rw [← buchstabLimit_eq_exp_neg_eulerMascheroniConstant]
  exact integrableOn_buchstabFunction_sub_limit_div

theorem tendsto_mul_buchstabLaplace_zero_right :
    Tendsto (fun s : ℝ ↦ s * buchstabLaplace s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds buchstabLimit) := by
  exact laplace_final_value_of_tendsto buchstabFunction buchstabLimit 1
    measurable_buchstabFunction (by norm_num)
    (fun u hu ↦ abs_buchstabFunction_le_one hu)
    tendsto_buchstabFunction_atTop

end

end ErdosAverageCertificates

end

section

namespace NumberTheoryLean.BuchstabBridge

open MeasureTheory Filter
open scoped Topology
open LinearSieveFunctions

theorem plus_eq_buchstabAux {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) = ErdosAverageCertificates.buchstabAux s := by
  apply DelayUniqueness.shifted_unique 1 (fun u => plus (u - 1)) ErdosAverageCertificates.buchstabAux
  · intro u _ hu2
    exact plus_initial (by linarith)
  · intro u hu1 hu2
    exact ErdosAverageCertificates.buchstabAux_eq_one hu1 hu2
  · intro u hu
    simpa only [plus, one_mul] using
      DelayConstruction.delay_integral_of_one_le 1 (u := u - 1) (by linarith)
  · intro u hu
    rw [ErdosAverageCertificates.buchstabAux_eq_one_add_integral hu, one_mul]
    apply congrArg (fun I : ℝ => 1 + I)
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at ht
    exact ErdosAverageCertificates.buchstabFunction_eq_aux_div ht.1
  · exact hs

theorem plus_div_eq_buchstabFunction {s : ℝ} (hs : 1 ≤ s) :
    plus (s - 1) / s = ErdosAverageCertificates.buchstabFunction s := by
  rw [plus_eq_buchstabAux hs]
  exact (ErdosAverageCertificates.buchstabFunction_eq_aux_div hs).symm

theorem pair_sum_eq_buchstab (A : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    F A s + f A s = A * ErdosAverageCertificates.buchstabFunction s := by
  rw [← plus_div_eq_buchstabFunction hs, f_eq_difference]
  unfold F
  have hs0 : s ≠ 0 := by linarith
  field_simp
  ring

noncomputable def sieveA : ℝ := 2 * Real.exp Real.eulerMascheroniConstant

theorem sieveA_pos : 0 < sieveA := by unfold sieveA; positivity

theorem sieveA_gt_two : 2 < sieveA := by
  have hgamma : 0 < Real.eulerMascheroniConstant := by
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hexp : 1 < Real.exp Real.eulerMascheroniConstant := Real.one_lt_exp_iff.mpr hgamma
  unfold sieveA
  linarith

theorem sieveA_normalization : sieveA * Real.exp (-Real.eulerMascheroniConstant) = 2 := by
  unfold sieveA
  rw [mul_assoc, ← Real.exp_add]
  simp

theorem normalized_pair_sum_tendsto_two :
    Tendsto (fun s : ℝ => F sieveA s + f sieveA s) atTop (𝓝 2) := by
  have hlim := ErdosAverageCertificates.tendsto_buchstabFunction_atTop.const_mul sieveA
  rw [ErdosAverageCertificates.buchstabLimit_eq_exp_neg_eulerMascheroniConstant,
    sieveA_normalization] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact (pair_sum_eq_buchstab sieveA hs).symm

theorem pair_gap_tendsto_zero (A : ℝ) :
    Tendsto (fun s : ℝ => F A s - f A s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b + 1, fun s hs => by linarith⟩
  have hrho := DickmanDecay.rho_tendsto_zero.comp hshift
  have hlim := (hrho.const_mul A).mul (tendsto_inv_atTop_zero : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0))
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [gap_identity A hs, div_eq_mul_inv]
  rfl

theorem normalized_F_tendsto_one : Tendsto (F sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.add (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

theorem normalized_f_tendsto_one : Tendsto (f sieveA) atTop (𝓝 1) := by
  have hlim := (normalized_pair_sum_tendsto_two.sub (pair_gap_tendsto_zero sieveA)).div_const 2
  norm_num at hlim
  apply hlim.congr
  intro s
  ring

end NumberTheoryLean.BuchstabBridge

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.NormalizedDeficits

open Filter Set
open scoped Topology
open LinearSieveFunctions BuchstabBridge

noncomputable def lowerDeficit (s : ℝ) : ℝ := 1 - f sieveA s
noncomputable def upperDeficit (s : ℝ) : ℝ := F sieveA s - 1
noncomputable def gap (s : ℝ) : ℝ := F sieveA s - f sieveA s

theorem deficit_sum (s : ℝ) : lowerDeficit s + upperDeficit s = gap s := by
  unfold lowerDeficit upperDeficit gap
  ring

theorem gap_eq_rho {s : ℝ} (hs : 1 ≤ s) : gap s = sieveA * Dickman.rho (s - 1) / s :=
  gap_identity sieveA hs

theorem lowerDeficit_continuous : Continuous lowerDeficit :=
  continuous_const.sub (f_continuous sieveA)

theorem upperDeficit_continuousOn : ContinuousOn upperDeficit (Ici 1) :=
  ((F_continuousOn sieveA).mono (by intro s hs; change 0 < s; exact lt_of_lt_of_le zero_lt_one hs)).sub continuousOn_const

theorem gap_continuousOn : ContinuousOn gap (Ici 1) := by
  have h := lowerDeficit_continuous.continuousOn.add upperDeficit_continuousOn
  have heq : gap = fun s => lowerDeficit s + upperDeficit s := funext (fun s => (deficit_sum s).symm)
  rw [heq]
  exact h

theorem gap_pos {s : ℝ} (hs : 1 ≤ s) : 0 < gap s :=
  LinearSieveFunctions.gap_pos sieveA_pos hs

theorem lowerDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * lowerDeficit t) (-upperDeficit (s - 1)) s := by
  convert! (hasDerivAt_id s).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (1 - f sieveA t) = t - t * f sieveA t
    ring
  · simp only [upperDeficit]
    ring

theorem upperDeficit_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (hasDerivAt_id s) using 1
  · ext t
    change t * (F sieveA t - 1) = t * F sieveA t - t
    ring
  · simp only [lowerDeficit]
    ring

theorem gap_mass_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt (fun t => t * gap t) (-gap (s - 1)) s := by
  convert! (mass_F_hasDerivAt sieveA hs).sub (mass_f_hasDerivAt sieveA hs) using 1
  · ext t
    change t * (F sieveA t - f sieveA t) = t * F sieveA t - t * f sieveA t
    ring
  · simp only [gap]
    ring

theorem lowerDeficit_tendsto_zero : Tendsto lowerDeficit atTop (𝓝 0) := by
  convert! normalized_f_tendsto_one.const_sub 1 using 1
  simp

theorem upperDeficit_tendsto_zero : Tendsto upperDeficit atTop (𝓝 0) := by
  convert! normalized_F_tendsto_one.sub_const 1 using 1
  simp

theorem gap_tendsto_zero : Tendsto gap atTop (𝓝 0) := pair_gap_tendsto_zero sieveA

theorem deficits_pos {s : ℝ} (hs : 1 ≤ s) : 0 < lowerDeficit s ∧ 0 < upperDeficit s := by
  apply PairedDeficitPositivity.paired_pos lowerDeficit_continuous.continuousOn
    upperDeficit_continuousOn ?_ ?_ ?_ (fun _ h => lowerDeficit_mass_deriv h)
    (fun _ h => upperDeficit_mass_deriv h) lowerDeficit_tendsto_zero upperDeficit_tendsto_zero s hs
  · intro t ht
    simp only [lowerDeficit, f_initial sieveA ht.2, sub_zero, zero_lt_one]
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    change 0 < F sieveA t - 1
    rw [F_initial sieveA ht0 (by linarith [ht.2])]
    have h := (lt_div_iff₀ ht0).mpr (show 1 * t < sieveA by linarith [sieveA_gt_two, ht.2])
    linarith
  · intro t ht
    rw [deficit_sum]
    exact gap_pos ht

theorem deficit_offsets_pos {δ : ℝ} (hhalf : δ < 1 / 2)
    (hδA : δ * sieveA < 1) (hδA2 : δ * sieveA < sieveA - 2)
    {s : ℝ} (hs : 1 ≤ s) :
    0 < lowerDeficit s - δ * gap s ∧ 0 < upperDeficit s - δ * gap s := by
  let a : ℝ → ℝ := fun t => lowerDeficit t - δ * gap t
  let c : ℝ → ℝ := fun t => upperDeficit t - δ * gap t
  have ha : ContinuousOn a (Ici 1) :=
    lowerDeficit_continuous.continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hc : ContinuousOn c (Ici 1) :=
    upperDeficit_continuousOn.sub (continuousOn_const.mul gap_continuousOn)
  have hginit : ∀ t ∈ Icc 1 2, gap t = sieveA / t := by
    intro t ht
    simp only [gap, f_initial sieveA ht.2, sub_zero,
      F_initial sieveA (s := t) (by linarith [ht.1]) (by linarith [ht.2])]
  have hai : ∀ t ∈ Icc 1 2, 0 < a t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : δ * sieveA / t < 1 := (div_lt_one ht0).mpr (lt_of_lt_of_le hδA ht.1)
    dsimp [a, lowerDeficit]
    rw [f_initial sieveA ht.2, hginit t ht]
    have heq : δ * (sieveA / t) = δ * sieveA / t := by ring
    rw [heq]
    linarith
  have hci : ∀ t ∈ Icc 1 2, 0 < c t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hdiv : 0 < (sieveA - δ * sieveA - t) / t :=
      div_pos (by linarith [ht.2]) ht0
    dsimp [c, upperDeficit]
    rw [F_initial sieveA ht0 (by linarith [ht.2]), hginit t ht]
    convert! hdiv using 1
    field_simp
    ring
  have hsum : ∀ t, 1 ≤ t → 0 < a t + c t := by
    intro t ht
    have heq : a t + c t = (1 - 2 * δ) * gap t := by
      dsimp [a, c]
      rw [← deficit_sum t]
      ring
    rw [heq]
    exact mul_pos (by linarith) (gap_pos ht)
  have hda : ∀ t, 2 < t → HasDerivAt (fun u => u * a u) (-c (t - 1)) t := by
    intro t ht
    convert! (lowerDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (lowerDeficit u - δ * gap u) = u * lowerDeficit u - δ * (u * gap u)
      ring
    · dsimp [c]
      ring
  have hdc : ∀ t, 2 < t → HasDerivAt (fun u => u * c u) (-a (t - 1)) t := by
    intro t ht
    convert! (upperDeficit_mass_deriv ht).sub ((gap_mass_deriv ht).const_mul δ) using 1
    · ext u
      change u * (upperDeficit u - δ * gap u) = u * upperDeficit u - δ * (u * gap u)
      ring
    · dsimp [a]
      ring
  have hla : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using lowerDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  have hlc : Tendsto c atTop (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using upperDeficit_tendsto_zero.sub (gap_tendsto_zero.const_mul δ)
  exact PairedDeficitPositivity.paired_pos ha hc hai hci hsum hda hdc hla hlc s hs

theorem deficits_uniform_comparison : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
    ∀ s : ℝ, 1 ≤ s →
      δ * gap s < lowerDeficit s ∧ lowerDeficit s < (1 - δ) * gap s ∧
      δ * gap s < upperDeficit s ∧ upperDeficit s < (1 - δ) * gap s := by
  let δ : ℝ := min 1 (sieveA - 2) / (4 * sieveA)
  have hδpos : 0 < δ := div_pos (lt_min zero_lt_one (sub_pos.mpr sieveA_gt_two))
    (mul_pos (by norm_num) sieveA_pos)
  have heq : δ * sieveA = min 1 (sieveA - 2) / 4 := by
    dsimp [δ]
    field_simp [ne_of_gt sieveA_pos]
  have hδA : δ * sieveA < 1 := by rw [heq]; linarith [min_le_left (1 : ℝ) (sieveA - 2)]
  have hδA2 : δ * sieveA < sieveA - 2 := by
    rw [heq]
    linarith [min_le_right (1 : ℝ) (sieveA - 2), sieveA_gt_two]
  have hhalf : δ < 1 / 2 := by nlinarith [sieveA_gt_two]
  refine ⟨δ, hδpos, hhalf, ?_⟩
  intro s hs
  obtain ⟨ha, hc⟩ := deficit_offsets_pos hhalf hδA hδA2 hs
  have hsum := deficit_sum s
  constructor
  · linarith
  constructor
  · nlinarith
  constructor
  · linarith
  · nlinarith

end NumberTheoryLean.NormalizedDeficits

end

section

namespace NumberTheoryLean.DeficitFutureIntegrals

open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits

theorem future_integral_of_mass {a b : ℝ → ℝ} {base : ℝ} (hbase : 1 ≤ base)
    (ha : ContinuousOn a (Ioi 0))
    (hb : ∀ t, base - 1 < t → 0 ≤ b t)
    (hd : ∀ t, base < t → HasDerivAt (fun u => u * a u) (-b (t - 1)) t)
    (hl : Tendsto (fun t => t * a t) atTop (𝓝 0))
    {s : ℝ} (hs : base ≤ s) :
    IntegrableOn b (Ioi (s - 1)) ∧ s * a s = ∫ t in Ioi (s - 1), b t := by
  let H : ℝ → ℝ := fun t => (t + 1) * a (t + 1)
  have hs0 : 0 < s := lt_of_lt_of_le (by linarith : 0 < base) hs
  have hc : ContinuousWithinAt H (Ici (s - 1)) (s - 1) := by
    have hm : ContinuousAt (fun t => t * a t) s :=
      continuousAt_id.mul (ha.continuousAt (Ioi_mem_nhds hs0))
    have hm' : ContinuousAt (fun t => t * a t) ((s - 1) + 1) := by simpa only [sub_add_cancel] using hm
    have hc' := hm'.comp (f := fun t : ℝ => t + 1) (x := s - 1)
      ((continuous_id.add continuous_const : Continuous (fun t : ℝ => t + 1)).continuousAt)
    convert! hc'.continuousWithinAt using 1
  have hder : ∀ t ∈ Ioi (s - 1), HasDerivAt H (-b t) t := by
    intro t ht
    have hdt := (hd (t + 1) (by change s - 1 < t at ht; linarith)).comp t
      ((hasDerivAt_id t).add_const 1)
    convert! hdt using 1
    simp
  have hnonpos : ∀ t ∈ Ioi (s - 1), -b t ≤ 0 := by
    intro t ht
    exact neg_nonpos.mpr (hb t (by change s - 1 < t at ht; linarith))
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro v
    exact eventually_atTop.mpr ⟨v - 1, fun t ht => by linarith⟩
  have hlim : Tendsto H atTop (𝓝 0) := hl.comp hshift
  have hint := integrableOn_Ioi_deriv_of_nonpos hc hder hnonpos hlim
  have heq := integral_Ioi_of_hasDerivAt_of_nonpos hc hder hnonpos hlim
  constructor
  · exact integrable_neg_iff.mp hint
  · simp only [integral_neg, H, sub_add_cancel, zero_sub] at heq
    linarith

theorem deficit_mass_bounds {s : ℝ} (hs : 1 ≤ s) :
    (0 ≤ s * lowerDeficit s ∧ s * lowerDeficit s ≤ sieveA * Dickman.rho (s - 1)) ∧
    (0 ≤ s * upperDeficit s ∧ s * upperDeficit s ≤ sieveA * Dickman.rho (s - 1)) := by
  obtain ⟨ha, hc⟩ := deficits_pos hs
  have hsum := deficit_sum s
  have hg : s * gap s = sieveA * Dickman.rho (s - 1) := by
    rw [gap_eq_rho hs]
    field_simp
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hbA : s * lowerDeficit s ≤ s * gap s :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have hbC : s * upperDeficit s ≤ s * gap s :=
    mul_le_mul_of_nonneg_left (by linarith) hs0.le
  exact ⟨⟨mul_nonneg hs0.le ha.le, by simpa only [hg] using hbA⟩,
    ⟨mul_nonneg hs0.le hc.le, by simpa only [hg] using hbC⟩⟩

theorem lowerDeficit_mass_tendsto_zero :
    Tendsto (fun s => s * lowerDeficit s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro v
    exact eventually_atTop.mpr ⟨v + 1, fun s hs => by linarith⟩
  have hlim := (DickmanDecay.rho_tendsto_zero.comp hshift).const_mul sieveA
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact (deficit_mass_bounds hs).1.1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact (deficit_mass_bounds hs).1.2

theorem upperDeficit_mass_tendsto_zero :
    Tendsto (fun s => s * upperDeficit s) atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro v
    exact eventually_atTop.mpr ⟨v + 1, fun s hs => by linarith⟩
  have hlim := (DickmanDecay.rho_tendsto_zero.comp hshift).const_mul sieveA
  simp only [mul_zero] at hlim
  apply squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact (deficit_mass_bounds hs).2.1
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    exact (deficit_mass_bounds hs).2.2

theorem upperDeficit_mass_deriv_of_one_lt {s : ℝ} (hs : 1 < s) :
    HasDerivAt (fun t => t * upperDeficit t) (-lowerDeficit (s - 1)) s := by
  by_cases hs2 : 2 < s
  · exact upperDeficit_mass_deriv hs2
  · have heq : (fun t => t * upperDeficit t) =ᶠ[𝓝 s] (fun t => sieveA - t) := by
      filter_upwards [Ioo_mem_nhds (show 0 < s by linarith) (show s < 3 by linarith)] with t ht
      change t * (F sieveA t - 1) = sieveA - t
      rw [F_initial sieveA ht.1 ht.2.le]
      field_simp [ne_of_gt ht.1]
    have h := ((hasDerivAt_const s sieveA).sub (hasDerivAt_id s)).congr_of_eventuallyEq heq
    convert! h using 1
    simp only [lowerDeficit, f_initial sieveA (s := s - 1) (by linarith), sub_zero, zero_sub]

theorem lowerDeficit_nonneg (s : ℝ) : 0 ≤ lowerDeficit s := by
  by_cases hs : 1 ≤ s
  · exact (deficits_pos hs).1.le
  · simp only [lowerDeficit, f_initial sieveA (by linarith : s ≤ 2), sub_zero, zero_le_one]

theorem lower_future_integral {s : ℝ} (hs : 2 ≤ s) :
    IntegrableOn upperDeficit (Ioi (s - 1)) ∧
      s * lowerDeficit s = ∫ t in Ioi (s - 1), upperDeficit t := by
  exact future_integral_of_mass (a := lowerDeficit) (b := upperDeficit) (base := 2) (by norm_num)
    lowerDeficit_continuous.continuousOn (fun t ht => (deficits_pos (s := t) (by linarith)).2.le)
    (fun _ ht => lowerDeficit_mass_deriv ht) lowerDeficit_mass_tendsto_zero hs

theorem upper_future_integral {s : ℝ} (hs : 1 ≤ s) :
    IntegrableOn lowerDeficit (Ioi (s - 1)) ∧
      s * upperDeficit s = ∫ t in Ioi (s - 1), lowerDeficit t := by
  exact future_integral_of_mass (a := upperDeficit) (b := lowerDeficit) (base := 1) le_rfl
    ((F_continuousOn sieveA).sub continuousOn_const) (fun t _ => lowerDeficit_nonneg t)
    (fun _ ht => upperDeficit_mass_deriv_of_one_lt ht) upperDeficit_mass_tendsto_zero hs

end NumberTheoryLean.DeficitFutureIntegrals

end

section

namespace NumberTheoryLean.DerivativeWeights

open Filter Set MeasureTheory
open scoped Topology
open LinearSieveFunctions BuchstabBridge NormalizedDeficits DeficitFutureIntegrals

noncomputable def evenInitial (s : ℝ) : ℝ :=
  sieveA * (s / (s - 1) - Real.log (s - 1))

noncomputable def phiEven (s : ℝ) : ℝ :=
  if s ≤ 2 then evenInitial s else s * (lowerDeficit s + upperDeficit (s - 1))

noncomputable def phiOdd (s : ℝ) : ℝ :=
  if s ≤ 3 then sieveA else s * (upperDeficit s + lowerDeficit (s - 1))

noncomputable def W (t : ℝ) : ℝ := (t + 1) / t ^ 2

theorem phiOdd_initial {s : ℝ} (hs : s ≤ 3) : phiOdd s = sieveA := by
  simp only [phiOdd, if_pos hs]

theorem phiEven_initial {s : ℝ} (hs : s ≤ 2) : phiEven s = evenInitial s := by
  simp only [phiEven, if_pos hs]

theorem phiEven_eq_deficits {s : ℝ} (hs : 2 ≤ s) :
    phiEven s = s * (lowerDeficit s + upperDeficit (s - 1)) := by
  rcases eq_or_lt_of_le hs with h | h
  · subst s
    norm_num [phiEven, evenInitial, lowerDeficit, upperDeficit,
      f_initial, F_initial sieveA (s := 1) (by norm_num) (by norm_num)]
    ring
  · exact if_neg (not_le_of_gt h)

theorem phiOdd_eq_deficits {s : ℝ} (hs : 1 ≤ s) :
    phiOdd s = s * (upperDeficit s + lowerDeficit (s - 1)) := by
  by_cases hs3 : s ≤ 3
  · rw [phiOdd_initial hs3]
    simp only [upperDeficit, lowerDeficit, f_initial sieveA (s := s - 1) (by linarith),
      F_initial sieveA (s := s) (by linarith) hs3]
    field_simp
    ring
  · exact if_neg hs3

theorem phiEven_explicit {s : ℝ} (hs : 1 < s) (hs4 : s ≤ 4) :
    phiEven s = evenInitial s := by
  by_cases hs2 : s ≤ 2
  · exact phiEven_initial hs2
  · rw [phiEven_eq_deficits (by linarith)]
    unfold lowerDeficit upperDeficit evenInitial
    rw [f_first_formula sieveA (by linarith) hs4,
      F_initial sieveA (s := s - 1) (by linarith) (by linarith)]
    field_simp
    ring

theorem hasDerivAt_of_mass {g : ℝ → ℝ} {s v : ℝ} (hs : s ≠ 0)
    (hm : HasDerivAt (fun t => t * g t) v s) :
    HasDerivAt g ((v - g s) / s) s := by
  have heq : g =ᶠ[𝓝 s] (fun t => (t * g t) / t) := by
    filter_upwards [eventually_ne_nhds hs] with t ht
    field_simp
  have h := (hm.div (hasDerivAt_id s) hs).congr_of_eventuallyEq heq
  convert! h using 1
  simp only [id_eq, mul_one]
  field_simp

theorem lowerDeficit_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt lowerDeficit (-phiEven s / s ^ 2) s := by
  have h := hasDerivAt_of_mass (by linarith : s ≠ 0) (lowerDeficit_mass_deriv hs)
  convert! h using 1
  rw [phiEven_eq_deficits hs.le]
  field_simp
  ring

theorem upperDeficit_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt upperDeficit (-phiOdd s / s ^ 2) s := by
  have h := hasDerivAt_of_mass (by linarith : s ≠ 0) (upperDeficit_mass_deriv_of_one_lt hs)
  convert! h using 1
  rw [phiOdd_eq_deficits hs.le]
  field_simp
  ring

theorem evenInitial_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt evenInitial (-s / (s - 1) ^ 2 * sieveA) s := by
  have hn : s - 1 ≠ 0 := by linarith
  have h := (((hasDerivAt_id s).div ((hasDerivAt_id s).sub_const 1) hn).sub
    (((hasDerivAt_id s).sub_const 1).log hn)).const_mul sieveA
  convert! h using 1
  simp only [id_eq, one_mul, mul_one]
  field_simp
  ring

theorem phiEven_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt phiEven (-s / (s - 1) ^ 2 * phiOdd (s - 1)) s := by
  by_cases hs3 : s < 3
  · have heq : phiEven =ᶠ[𝓝 s] evenInitial := by
      filter_upwards [Ioo_mem_nhds hs hs3] with t ht
      exact phiEven_explicit ht.1 (by linarith [ht.2])
    rw [phiOdd_initial (s := s - 1) (by linarith)]
    exact (evenInitial_hasDerivAt hs).congr_of_eventuallyEq heq
  · have hs2 : 2 < s := by linarith
    have hU := (upperDeficit_hasDerivAt (s := s - 1) (by linarith)).comp s
      ((hasDerivAt_id s).sub_const 1)
    have h := (hasDerivAt_id s).mul ((lowerDeficit_hasDerivAt hs2).add hU)
    have heq : phiEven =ᶠ[𝓝 s] (fun t => t * (lowerDeficit t + upperDeficit (t - 1))) := by
      filter_upwards [Ioi_mem_nhds hs2] with t ht
      exact phiEven_eq_deficits ht.le
    have hd := h.congr_of_eventuallyEq heq
    convert! hd using 1
    simp only [id_eq, Pi.add_apply, Function.comp_apply, one_mul, mul_one]
    rw [phiEven_eq_deficits hs2.le]
    field_simp
    ring

theorem phiOdd_hasDerivAt {s : ℝ} (hs : 3 < s) :
    HasDerivAt phiOdd (-s / (s - 1) ^ 2 * phiEven (s - 1)) s := by
  have hA := (lowerDeficit_hasDerivAt (s := s - 1) (by linarith)).comp s
    ((hasDerivAt_id s).sub_const 1)
  have h := (hasDerivAt_id s).mul ((upperDeficit_hasDerivAt (by linarith : 1 < s)).add hA)
  have heq : phiOdd =ᶠ[𝓝 s] (fun t => t * (upperDeficit t + lowerDeficit (t - 1))) := by
    filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
    exact phiOdd_eq_deficits ht.le
  have hd := h.congr_of_eventuallyEq heq
  convert! hd using 1
  simp only [id_eq, Pi.add_apply, Function.comp_apply, one_mul, mul_one]
  rw [phiOdd_eq_deficits (by linarith)]
  field_simp
  ring

theorem phiEven_pos {s : ℝ} (hs : 1 < s) : 0 < phiEven s := by
  by_cases hs2 : 2 ≤ s
  · rw [phiEven_eq_deficits hs2]
    exact mul_pos (by linarith) (add_pos (deficits_pos (by linarith)).1
      (deficits_pos (s := s - 1) (by linarith)).2)
  · rw [phiEven_initial (by linarith)]
    unfold evenInitial
    have hlog : Real.log (s - 1) < 0 := Real.log_neg (by linarith) (by linarith)
    exact mul_pos sieveA_pos (sub_pos.mpr (lt_trans hlog (div_pos (by linarith) (by linarith))))

theorem phiOdd_pos (s : ℝ) : 0 < phiOdd s := by
  by_cases hs3 : s ≤ 3
  · rw [phiOdd_initial hs3]
    exact sieveA_pos
  · rw [phiOdd_eq_deficits (by linarith)]
    exact mul_pos (by linarith) (add_pos (deficits_pos (by linarith)).2
      (deficits_pos (s := s - 1) (by linarith)).1)

theorem phiEven_continuousAt {s : ℝ} (hs : 1 < s) : ContinuousAt phiEven s :=
  (phiEven_hasDerivAt hs).continuousAt

theorem phiOdd_continuous : Continuous phiOdd := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs3 : s < 3
  · have heq : phiOdd =ᶠ[𝓝 s] (fun _ => sieveA) := by
      filter_upwards [Iio_mem_nhds hs3] with t ht
      exact phiOdd_initial ht.le
    exact continuousAt_const.congr_of_eventuallyEq heq
  · have heq : phiOdd =ᶠ[𝓝 s] (fun t => t * (upperDeficit t + lowerDeficit (t - 1))) := by
      filter_upwards [Ioi_mem_nhds (show 1 < s by linarith)] with t ht
      exact phiOdd_eq_deficits ht.le
    have hcU : ContinuousAt upperDeficit s :=
      (F_continuousAt sieveA (by linarith)).sub continuousAt_const
    have hcA : ContinuousAt (fun t => lowerDeficit (t - 1)) s :=
      (lowerDeficit_continuous.comp (continuous_id.sub continuous_const)).continuousAt
    exact (continuousAt_id.mul (hcU.add hcA)).congr_of_eventuallyEq heq

theorem f_hasDerivAt {s : ℝ} (hs : 2 < s) :
    HasDerivAt (f sieveA) (phiEven s / s ^ 2) s := by
  convert! (lowerDeficit_hasDerivAt hs).const_sub 1 using 1
  · ext t
    change f sieveA t = 1 - (1 - f sieveA t)
    ring
  · ring

theorem F_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (F sieveA) (-phiOdd s / s ^ 2) s := by
  by_cases hs1 : 1 < s
  · convert! (upperDeficit_hasDerivAt hs1).add_const 1 using 1
    ext t
    change F sieveA t = (F sieveA t - 1) + 1
    ring
  · have heq : F sieveA =ᶠ[𝓝 s] (fun t => sieveA / t) := by
      filter_upwards [Ioo_mem_nhds hs (show s < 3 by linarith)] with t ht
      exact F_initial sieveA ht.1 ht.2.le
    have hd := ((hasDerivAt_const s sieveA).div (hasDerivAt_id s) (ne_of_gt hs)).congr_of_eventuallyEq heq
    convert! hd using 1
    rw [phiOdd_initial (by linarith)]
    simp only [id_eq, zero_mul, zero_sub, mul_one]

theorem startingExtension_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt (startingExtension sieveA) (evenInitial s / s ^ 2) s := by
  have hn : s - 1 ≠ 0 := by linarith
  have hd := ((((hasDerivAt_id s).sub_const 1).log hn).const_mul sieveA).div
    (hasDerivAt_id s) (by linarith : s ≠ 0)
  convert! hd using 1
  simp only [evenInitial, id_eq, mul_one]
  field_simp

theorem f_right_derivative_two :
    HasDerivWithinAt (f sieveA) (phiEven 2 / 2 ^ 2) (Ici 2) 2 := by
  rw [phiEven_initial le_rfl]
  apply (startingExtension_hasDerivAt (s := 2) (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
  · filter_upwards [self_mem_nhdsWithin,
      (nhdsWithin_le_nhds (Iio_mem_nhds (show (2 : ℝ) < 4 by norm_num)))] with t ht ht4
    exact (startingExtension_eq_f sieveA ht ht4.le).symm
  · exact self_mem_Ici

theorem phiEven_eq_deriv {s : ℝ} (hs : 2 < s) :
    phiEven s = s ^ 2 * deriv (f sieveA) s := by
  rw [(f_hasDerivAt hs).deriv]
  field_simp

theorem phiOdd_eq_deriv {s : ℝ} (hs : 0 < s) :
    phiOdd s = -s ^ 2 * deriv (F sieveA) s := by
  rw [(F_hasDerivAt hs).deriv]
  field_simp

theorem phiEven_eq_right_deriv_two :
    phiEven 2 = 2 ^ 2 * derivWithin (f sieveA) (Ici 2) 2 := by
  rw [f_right_derivative_two.derivWithin (uniqueDiffWithinAt_Ici (2 : ℝ))]
  ring

theorem phiEven_strictAntiOn : StrictAntiOn phiEven (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi 1)
  · intro s hs
    exact (phiEven_continuousAt hs).continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    change 1 < s at hs
    rw [(phiEven_hasDerivAt hs).deriv]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith)
      (sq_pos_of_pos (by linarith))) (phiOdd_pos _)

theorem phiOdd_antitone : Antitone phiOdd := by
  have htail : AntitoneOn phiOdd (Ici 3) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 3) phiOdd_continuous.continuousOn
    · intro s hs
      rw [interior_Ici] at hs
      exact (phiOdd_hasDerivAt hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      change 3 < s at hs
      rw [(phiOdd_hasDerivAt hs).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (phiEven_pos (by linarith)).le
  intro x y hxy
  by_cases hy : y ≤ 3
  · rw [phiOdd_initial hy, phiOdd_initial (le_trans hxy hy)]
  · by_cases hx : x ≤ 3
    · rw [phiOdd_initial hx, ← phiOdd_initial (s := 3) le_rfl]
      exact htail (by simp) (le_of_not_ge hy) (le_of_not_ge hy)
    · exact htail (le_of_not_ge hx) (le_of_not_ge hy) hxy

end NumberTheoryLean.DerivativeWeights

end

section

namespace NumberTheoryLean.WeightFutureIntegrals

open Filter Set MeasureTheory
open scoped Topology
open NormalizedDeficits DeficitFutureIntegrals DerivativeWeights

theorem phiEven_tendsto_zero : Tendsto phiEven atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro v
    exact eventually_atTop.mpr ⟨v + 1, fun s hs => by linarith⟩
  have hl := lowerDeficit_mass_tendsto_zero.add
    ((upperDeficit_mass_tendsto_zero.comp hshift).add (upperDeficit_tendsto_zero.comp hshift))
  simp only [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  rw [phiEven_eq_deficits hs]
  simp only [Function.comp_apply]
  ring

theorem phiOdd_tendsto_zero : Tendsto phiOdd atTop (𝓝 0) := by
  have hshift : Tendsto (fun s : ℝ => s - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro v
    exact eventually_atTop.mpr ⟨v + 1, fun s hs => by linarith⟩
  have hl := upperDeficit_mass_tendsto_zero.add
    ((lowerDeficit_mass_tendsto_zero.comp hshift).add (lowerDeficit_tendsto_zero.comp hshift))
  simp only [add_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  rw [phiOdd_eq_deficits hs]
  simp only [Function.comp_apply]
  ring

theorem W_pos {t : ℝ} (ht : 0 < t) : 0 < W t := by
  unfold W
  positivity

theorem future_integral_of_shifted_deriv {P B : ℝ → ℝ} {s : ℝ}
    (hc : ContinuousAt P s)
    (hd : ∀ t, s < t → HasDerivAt P (-B (t - 1)) t)
    (hb : ∀ t, s - 1 < t → 0 ≤ B t)
    (hl : Tendsto P atTop (𝓝 0)) :
    IntegrableOn B (Ioi (s - 1)) ∧ P s = ∫ t in Ioi (s - 1), B t := by
  let H : ℝ → ℝ := fun t => P (t + 1)
  have hc' : ContinuousWithinAt H (Ici (s - 1)) (s - 1) := by
    have hcs : ContinuousAt P ((s - 1) + 1) := by simpa only [sub_add_cancel] using hc
    exact (hcs.comp (f := fun t : ℝ => t + 1) (x := s - 1)
      (continuous_id.add continuous_const).continuousAt).continuousWithinAt
  have hder : ∀ t ∈ Ioi (s - 1), HasDerivAt H (-B t) t := by
    intro t ht
    have h := (hd (t + 1) (by change s - 1 < t at ht; linarith)).comp t
      ((hasDerivAt_id t).add_const 1)
    convert! h using 1
    simp
  have hn : ∀ t ∈ Ioi (s - 1), -B t ≤ 0 := fun t ht => neg_nonpos.mpr (hb t ht)
  have hshift : Tendsto (fun t : ℝ => t + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro v
    exact eventually_atTop.mpr ⟨v - 1, fun t ht => by linarith⟩
  have hlim : Tendsto H atTop (𝓝 0) := hl.comp hshift
  have hint := integrableOn_Ioi_deriv_of_nonpos hc' hder hn hlim
  have heq := integral_Ioi_of_hasDerivAt_of_nonpos hc' hder hn hlim
  constructor
  · exact integrable_neg_iff.mp hint
  · simp only [integral_neg, H, sub_add_cancel, zero_sub] at heq
    linarith

theorem phiEven_future_integral {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t => W t * phiOdd t) (Ioi (s - 1)) ∧
      phiEven s = ∫ t in Ioi (s - 1), W t * phiOdd t := by
  apply future_integral_of_shifted_deriv (phiEven_continuousAt hs) ?_ ?_ phiEven_tendsto_zero
  · intro t ht
    convert! phiEven_hasDerivAt (lt_trans hs ht) using 1
    simp only [W, sub_add_cancel]
    ring
  · intro t ht
    exact (mul_pos (W_pos (by linarith)) (phiOdd_pos t)).le

theorem phiOdd_future_integral (s : ℝ) :
    IntegrableOn (fun t => W t * phiEven t) (Ioi (max 2 (s - 1))) ∧
      phiOdd s = ∫ t in Ioi (max 2 (s - 1)), W t * phiEven t := by
  have hc := phiOdd_continuous.continuousAt (x := max 3 s)
  have hder : ∀ t, max 3 s < t →
      HasDerivAt phiOdd (-(W (t - 1) * phiEven (t - 1))) t := by
    intro t ht
    convert! phiOdd_hasDerivAt (lt_of_le_of_lt (le_max_left _ _) ht) using 1
    simp only [W, sub_add_cancel]
    ring
  have hn : ∀ t, max 3 s - 1 < t → 0 ≤ W t * phiEven t := by
    intro t ht
    have ht1 : 1 < t := by linarith [le_max_left (3 : ℝ) s]
    exact (mul_pos (W_pos (by linarith)) (phiEven_pos ht1)).le
  have h := future_integral_of_shifted_deriv hc hder hn phiOdd_tendsto_zero
  have hmax : max 3 s - 1 = max 2 (s - 1) := by
    by_cases hs : s ≤ 3
    · rw [max_eq_left hs, max_eq_left (by linarith)]
      norm_num
    · rw [max_eq_right (le_of_not_ge hs), max_eq_right (by linarith)]
  have heq : phiOdd (max 3 s) = phiOdd s := by
    by_cases hs : s ≤ 3
    · rw [max_eq_left hs, phiOdd_initial le_rfl, phiOdd_initial hs]
    · rw [max_eq_right (le_of_not_ge hs)]
  simpa only [hmax, heq] using h

end NumberTheoryLean.WeightFutureIntegrals

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Set Filter MeasureTheory
open scoped Topology
namespace Erdos970Dependency.StandardBoundary
open NumberTheoryLean.Dickman NumberTheoryLean.DickmanDecay

theorem rho_exp_bound {x : ℝ} (hx : 0 ≤ x) : rho x ≤ Real.exp 2 * Real.exp (-x) := by
  have hle (y : ℝ) (hy : 0 ≤ y) : rho y ≤ 1 := by
    simpa only [rho_initial (by norm_num : (0:ℝ) ≤ 1)] using rho_antitone hy
  by_cases h2 : 2 ≤ x
  · have h := rho_exponential_comparison 2 1 2 x le_rfl
      (fun t ht => hazard_ge_one ht) le_rfl h2
    have h' := mul_le_mul_of_nonneg_right (hle 2 (by norm_num)) (Real.exp_pos (-(1:ℝ)*(x-2))).le
    have he : Real.exp (-(1:ℝ)*(x-2)) = Real.exp 2 * Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    simpa only [one_mul, he] using h.trans h'
  · apply (hle x hx).trans
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)

theorem rho_moment_integrable (n : ℕ) :
    IntegrableOn (fun x : ℝ => x^n*rho x) (Ioi 0) := by
  have hg : IntegrableOn (fun x : ℝ => x^n*Real.exp (-x)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (p := 1)
      (by have hn := Nat.cast_nonneg (α := ℝ) n; linarith) (by norm_num) (by norm_num : (0:ℝ)<1)
    simpa only [Real.rpow_natCast,Real.rpow_one,neg_one_mul] using! h
  apply (hg.const_mul (Real.exp 2)).mono'
    (((continuous_id.pow n).mul rho_continuous).aestronglyMeasurable.restrict)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 ≤ x := le_of_lt hx
  change ‖x^n*rho x‖ ≤ Real.exp 2*(x^n*Real.exp (-x))
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx0 n),abs_of_nonneg (rho_nonneg x)]
  calc
    _ ≤ x^n*(Real.exp 2*Real.exp (-x)) := mul_le_mul_of_nonneg_left (rho_exp_bound hx0) (pow_nonneg hx0 n)
    _ = Real.exp 2*(x^n*Real.exp (-x)) := by ring

theorem rho_moment_tendsto_zero (n : ℕ) :
    Tendsto (fun x : ℝ => x^n*rho x) atTop (𝓝 0) := by
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (Real.exp 2)
  simp only [mul_zero] at hl
  apply squeeze_zero' ?_ ?_ hl
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact mul_nonneg (pow_nonneg hx n) (rho_nonneg x)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    calc
      _ ≤ x^n*(Real.exp 2*Real.exp (-x)) := mul_le_mul_of_nonneg_left (rho_exp_bound hx) (pow_nonneg hx n)
      _ = Real.exp 2*(x^n*Real.exp (-x)) := by ring

theorem halfline_shift (a b : ℝ) (g : ℝ → ℝ) :
    ((∫ x in Ioi (a+b),g x) = ∫ x in Ioi a,g (x+b)) ∧
    (IntegrableOn g (Ioi (a+b)) ↔ IntegrableOn (fun x => g (x+b)) (Ioi a)) := by
  have hd : ∀ x ∈ Ioi a, HasDerivWithinAt (fun y : ℝ => y+b) 1 (Ioi a) x :=
    fun x _ => ((hasDerivAt_id x).add_const b).hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ => y+b) (Ioi a) := fun x _ y _ h => by linarith
  have him : (fun y : ℝ => y+b) '' Ioi a = Ioi (a+b) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩; change a < y at hy; change a+b < y+b; linarith
    · intro hx; refine ⟨x-b,?_,by ring⟩; change a+b < x at hx; change a < x-b; linarith
  constructor
  · have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
    simpa only [him,abs_one,one_smul] using h
  · have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj g
    simpa only [him,abs_one,one_smul] using h

end Erdos970Dependency.StandardBoundary

end

section

open Set Filter MeasureTheory
open scoped Topology
namespace Erdos970Dependency.StandardBoundary
open NumberTheoryLean.Dickman NumberTheoryLean.DickmanDecay

theorem rho_quotient_integral :
    IntegrableOn (fun y : ℝ => rho y/(y+1)) (Ioi 0) ∧
    (∫ y in Ioi 0,rho y/(y+1)) = 1 := by
  have hc : Continuous (fun y : ℝ => rho (y+1)) := rho_continuous.comp (continuous_id.add continuous_const)
  have hd : ∀ y ∈ Ioi (0:ℝ), HasDerivAt (fun x : ℝ => rho (x+1)) (-(rho y/(y+1))) y := by
    intro y hy
    have hh := (rho_hasDerivAt (u := y+1) (by change 0 < y at hy; linarith)).comp y ((hasDerivAt_id y).add_const 1)
    simpa only [add_sub_cancel_right,mul_one,neg_div] using! hh
  have hn : ∀ y ∈ Ioi (0:ℝ), -(rho y/(y+1)) ≤ 0 := by
    intro y hy
    exact neg_nonpos.mpr (div_nonneg (rho_nonneg y) (by change 0 < y at hy; linarith))
  have hl : Tendsto (fun x : ℝ => rho (x+1)) atTop (𝓝 0) :=
    rho_tendsto_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hi := integrableOn_Ioi_deriv_of_nonpos hc.continuousWithinAt hd hn hl
  have he := integral_Ioi_of_hasDerivAt_of_nonpos hc.continuousWithinAt hd hn hl
  refine ⟨integrable_neg_iff.mp hi,?_⟩
  simp only [integral_neg,zero_add,rho_initial le_rfl,zero_sub] at he
  linarith

theorem rho_first_moment :
    (∫ y in Ioi 0,y*rho y) = ∫ y in Ioi 0,rho y := by
  have h0 : IntegrableOn rho (Ioi 0) := by simpa only [pow_zero,one_mul] using rho_moment_integrable 0
  have h1 : IntegrableOn (fun y : ℝ => y*rho y) (Ioi 0) := by simpa only [pow_one] using rho_moment_integrable 1
  have h1tail := h1.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))
  have hadd : IntegrableOn (fun y : ℝ => (y+1)*rho y) (Ioi 0) := by
    apply (h1.add h0).congr_fun _ measurableSet_Ioi
    intro y _
    change y*rho y+rho y = (y+1)*rho y
    ring
  have hshift := halfline_shift 1 (-1) (fun y : ℝ => (y+1)*rho y)
  simp only [← sub_eq_add_neg,sub_add_cancel,sub_self] at hshift
  have hst : IntegrableOn (fun y : ℝ => y*rho (y-1)) (Ioi 1) := by
    exact hshift.2.mp hadd
  have hseq : (∫ y in Ioi 1,y*rho (y-1)) =
      (∫ y in Ioi 0,y*rho y)+(∫ y in Ioi 0,rho y) := by
    have hp (y : ℝ) : (y+1)*rho y = y*rho y+rho y := by ring
    simpa only [hp,integral_add h1 h0] using hshift.1.symm
  have hder : ∀ y ∈ Ioi (1:ℝ), HasDerivAt (fun x : ℝ => x^2*rho x)
      (2*y*rho y-y*rho (y-1)) y := by
    intro y hy
    have hd := ((hasDerivAt_id y).pow 2).mul (rho_hasDerivAt hy)
    change HasDerivAt (fun x : ℝ => x^2*rho x) (2*y^1*1*rho y+y^2*(-rho (y-1)/y)) y at hd
    convert! hd using 1
    have hy0 : y ≠ 0 := by change 1 < y at hy; linarith
    field_simp
    ring
  have hint : IntegrableOn (fun y : ℝ => 2*y*rho y-y*rho (y-1)) (Ioi 1) := by
    have hh : IntegrableOn (fun y : ℝ => 2*(y*rho y)-y*rho (y-1)) (Ioi 1) :=
      (h1tail.const_mul 2).sub hst
    apply hh.congr_fun _ measurableSet_Ioi
    intro y _
    dsimp only
    ring
  have hcont : Continuous (fun x : ℝ => x^2*rho x) := (continuous_id.pow 2).mul rho_continuous
  have he := integral_Ioi_of_hasDerivAt_of_tendsto
    hcont.continuousWithinAt hder hint (rho_moment_tendsto_zero 2)
  have hp (y : ℝ) : 2*y*rho y-y*rho (y-1)=2*(y*rho y)-y*rho (y-1) := by ring
  simp only [hp,integral_sub (h1tail.const_mul 2) hst,integral_const_mul,
    one_pow,rho_initial le_rfl,one_mul,zero_sub,hseq] at he
  have hunit : (∫ y : ℝ in 0..1,y*rho y) = (1:ℝ)/2 := by
    calc
      _ = ∫ y : ℝ in 0..1,y := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hy
        change y*rho y = y
        rw [rho_initial hy.2,mul_one]
      _ = _ := by norm_num
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi h1 (by norm_num : (0:ℝ) ≤ 1)
  rw [hunit] at hsplit
  linarith

theorem rho_quadratic_quotient :
    IntegrableOn (fun y : ℝ => y^2*rho y/(y+1)) (Ioi 0) ∧
    (∫ y in Ioi 0,y^2*rho y/(y+1)) = 1 := by
  have h0 : IntegrableOn rho (Ioi 0) := by simpa only [pow_zero,one_mul] using rho_moment_integrable 0
  have h1 : IntegrableOn (fun y : ℝ => y*rho y) (Ioi 0) := by simpa only [pow_one] using rho_moment_integrable 1
  have heq : EqOn (fun y : ℝ => y^2*rho y/(y+1))
      (fun y => y*rho y-rho y+rho y/(y+1)) (Ioi 0) := by
    intro y hy
    have hn : y+1 ≠ 0 := by change 0 < y at hy; linarith
    field_simp
    ring
  refine ⟨((h1.sub h0).add rho_quotient_integral.1).congr_fun (fun y hy => (heq hy).symm) measurableSet_Ioi,?_⟩
  have hs : IntegrableOn (fun y : ℝ => y*rho y-rho y) (Ioi 0) := h1.sub h0
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    integral_add hs rho_quotient_integral.1,integral_sub h1 h0,
    rho_first_moment,rho_quotient_integral.2]
  ring

end Erdos970Dependency.StandardBoundary

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Set MeasureTheory
namespace Erdos970Dependency.StandardBoundary
open NumberTheoryLean.LinearSieveFunctions NumberTheoryLean.BuchstabBridge
open NumberTheoryLean.NormalizedDeficits NumberTheoryLean.DeficitFutureIntegrals
open NumberTheoryLean.Dickman

theorem lower_deficit_total :
    IntegrableOn lowerDeficit (Ioi 0) ∧ (∫ t in Ioi 0,lowerDeficit t)=sieveA-1 := by
  have h := upper_future_integral (s := 1) le_rfl
  norm_num only [sub_self,one_mul] at h
  refine ⟨h.1,?_⟩
  rw [← h.2]
  simp only [upperDeficit,F_initial sieveA (by norm_num : (0:ℝ)<1) (by norm_num : (1:ℝ)≤3),div_one]

theorem lower_deficit_shift_tail :
    IntegrableOn (fun y : ℝ => lowerDeficit (y+1)) (Ioi 1) ∧
    (∫ y in Ioi 1,lowerDeficit (y+1))=sieveA-3 := by
  have ht := lower_deficit_total.1.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤2))
  have hs := halfline_shift 1 1 lowerDeficit
  norm_num only [one_add_one_eq_two] at hs
  refine ⟨hs.2.mp ht,?_⟩
  rw [← hs.1]
  have hu : (∫ t : ℝ in 0..2,lowerDeficit t)=2 := by
    calc
      _ = ∫ _t : ℝ in 0..2,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤2)] at ht
        simp only [lowerDeficit,f_initial sieveA ht.2,sub_zero]
      _ = _ := by norm_num
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi lower_deficit_total.1 (by norm_num : (0:ℝ)≤2)
  rw [hu,lower_deficit_total.2] at hsplit
  linarith

theorem shifted_deficit_moments_integrable :
    IntegrableOn (fun y : ℝ => y^2*lowerDeficit (y+1)) (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => y^2*upperDeficit (y+1)) (Ioi 0) := by
  have bound (b : ℝ → ℝ) (hb : ∀ y, 0 < y → 0 ≤ b (y+1) ∧ b (y+1) ≤ sieveA*rho y/(y+1))
      (hc : ContinuousOn (fun y : ℝ => b (y+1)) (Ioi 0)) :
      IntegrableOn (fun y : ℝ => y^2*b (y+1)) (Ioi 0) := by
    apply (rho_quadratic_quotient.1.const_mul sieveA).mono'
      (((continuous_id.pow 2).continuousOn.mul hc).aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    change ‖y^2*b (y+1)‖ ≤ sieveA*(y^2*rho y/(y+1))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg y) (hb y hy0).1)]
    calc
      _ ≤ y^2*(sieveA*rho y/(y+1)) := mul_le_mul_of_nonneg_left (hb y hy0).2 (sq_nonneg y)
      _ = _ := by ring
  have hbound (y : ℝ) (hy : 0 < y) :
      (0 ≤ lowerDeficit (y+1) ∧ lowerDeficit (y+1) ≤ sieveA*rho y/(y+1)) ∧
      (0 ≤ upperDeficit (y+1) ∧ upperDeficit (y+1) ≤ sieveA*rho y/(y+1)) := by
    have hy1 : 1 ≤ y+1 := by linarith
    have hp := deficits_pos hy1
    have he := deficit_sum (y+1)
    rw [gap_eq_rho hy1,add_sub_cancel_right] at he
    exact ⟨⟨hp.1.le,by linarith⟩,⟨hp.2.le,by linarith⟩⟩
  constructor
  · exact bound lowerDeficit (fun y hy => (hbound y hy).1)
      (lowerDeficit_continuous.comp (continuous_id.add continuous_const)).continuousOn
  · apply bound upperDeficit (fun y hy => (hbound y hy).2)
    apply upperDeficit_continuousOn.comp (continuous_id.add continuous_const).continuousOn
    intro y hy
    change 1 ≤ y+1
    change 0 < y at hy
    linarith

theorem shifted_deficit_moment_sum :
    (∫ y in Ioi 0,y^2*lowerDeficit (y+1))+
      (∫ y in Ioi 0,y^2*upperDeficit (y+1))=sieveA := by
  rw [← integral_add shifted_deficit_moments_integrable.1 shifted_deficit_moments_integrable.2]
  have heq : EqOn (fun y : ℝ => y^2*lowerDeficit (y+1)+y^2*upperDeficit (y+1))
      (fun y => sieveA*(y^2*rho y/(y+1))) (Ioi 0) := by
    intro y hy
    dsimp only
    rw [← mul_add,deficit_sum,gap_eq_rho (by change 0 < y at hy; linarith : 1 ≤ y+1),add_sub_cancel_right]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq,integral_const_mul,rho_quadratic_quotient.2,mul_one]

end Erdos970Dependency.StandardBoundary

end

end Erdos970

end OAI



namespace OAI

namespace Erdos970

section

open Set MeasureTheory
namespace Erdos970Dependency.StandardBoundary
open NumberTheoryLean.LinearSieveFunctions NumberTheoryLean.BuchstabBridge
open NumberTheoryLean.NormalizedDeficits

noncomputable def standardCoefficient : ℝ :=
  (∫ y in Ioi 1,(y^2-1)*(1-f sieveA (y+1)))-
    ∫ y in Ioi 0,y^2*(1-F sieveA (y+1))

theorem standard_coefficient_integrable :
    IntegrableOn (fun y : ℝ => (y^2-1)*(1-f sieveA (y+1))) (Ioi 1) ∧
    IntegrableOn (fun y : ℝ => y^2*(1-F sieveA (y+1))) (Ioi 0) := by
  have h2 := shifted_deficit_moments_integrable.1.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
  constructor
  · apply (h2.sub lower_deficit_shift_tail.1).congr_fun _ measurableSet_Ioi
    intro y _
    change y^2*lowerDeficit (y+1)-lowerDeficit (y+1) = (y^2-1)*(1-f sieveA (y+1))
    unfold lowerDeficit
    ring
  · apply shifted_deficit_moments_integrable.2.neg.congr_fun _ measurableSet_Ioi
    intro y _
    change -(y^2*upperDeficit (y+1))=y^2*(1-F sieveA (y+1))
    unfold upperDeficit
    ring

theorem standard_coefficient_decomposition :
    standardCoefficient = sieveA-(1:ℝ)/3-(sieveA-3) := by
  have h2 := shifted_deficit_moments_integrable.1.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
  have he : (∫ y in Ioi 1,(y^2-1)*(1-f sieveA (y+1)))=
      (∫ y in Ioi 1,y^2*lowerDeficit (y+1))-(∫ y in Ioi 1,lowerDeficit (y+1)) := by
    rw [← integral_sub h2 lower_deficit_shift_tail.1]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp only
    unfold lowerDeficit
    ring
  have ho : (∫ y in Ioi 0,y^2*(1-F sieveA (y+1)))=
      -(∫ y in Ioi 0,y^2*upperDeficit (y+1)) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y _
    dsimp only
    unfold upperDeficit
    ring
  have hu : (∫ y : ℝ in 0..1,y^2*lowerDeficit (y+1))=(1:ℝ)/3 := by
    calc
      _ = ∫ y : ℝ in 0..1,y^2 := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hy
        change y^2*(1-f sieveA (y+1))=y^2
        rw [f_initial sieveA (by linarith [hy.2]),sub_zero,mul_one]
      _ = _ := by norm_num
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi shifted_deficit_moments_integrable.1 (by norm_num : (0:ℝ)≤1)
  rw [hu] at hsplit
  unfold standardCoefficient
  rw [he,ho,lower_deficit_shift_tail.2]
  linarith [shifted_deficit_moment_sum]

theorem standard_coefficient_eq : standardCoefficient=(8:ℝ)/3 := by
  rw [standard_coefficient_decomposition]
  ring

theorem literal_standard_coefficient :
    ((∫ y in Ioi 1,(y^2-1)*(1-f sieveA (y+1)))-
      ∫ y in Ioi 0,y^2*(1-F sieveA (y+1)))=(8:ℝ)/3 :=
  standard_coefficient_eq

end Erdos970Dependency.StandardBoundary

end

end Erdos970

end OAI


open OAI.Erdos970.NumberTheoryLean.DelayConstruction in
private theorem delay_rec_form (c : ℝ) (n : ℕ) :
  Nat.rec (motive := fun _ => ℝ → ℝ)
    (fun _ => 1) (fun _ g v => 1 + c * ∫ t in (1 : ℝ)..max 1 v,
      g (t - 1) / max 1 t) n = stepApprox c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun v => 1 + c * ∫ t in (1 : ℝ)..max 1 v, _ / max 1 t) = _
    rw [ih]
    rfl



-- Standalone test for Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H1.R1.H3
-- Credit: @carterleffen

namespace ErdosOmissionH3

open Set Filter MeasureTheory
open scoped Topology

section CutoffsAndGates

abbrev Profile := Bool → ℝ → ℝ → ℝ

def JointContinuous (H : Profile) : Prop :=
  ∀ i, Continuous (fun p : ℝ × ℝ => H i p.1 p.2)

noncomputable def upperCutoff (i : Bool) (r b : ℝ) : ℝ :=
  if i then max 1 (min (min 2 b) ((r - 2) / 2)) else max 1 (min 2 b)

noncomputable def baseCutoff (b : ℝ) : ℝ := max 1 (min 2 b)

noncomputable def omissionForce (i : Bool) (r b : ℝ) : ℝ :=
  if i then (upperCutoff true r b)⁻¹ - (upperCutoff false r b)⁻¹ else 0

noncomputable def gate (H : Profile) (i : Bool) (r b : ℝ) : ℝ :=
  ∫ x : ℝ in 1..upperCutoff i r b, H (!i) (r - x) x / max 1 x

noncomputable def gateIterate : ℕ → Profile → Profile
  | 0, H => H
  | n + 1, H => gate (gateIterate n H)

theorem gateIterate_eq_iterate (n : ℕ) (H : Profile) :
    gateIterate n H = gate^[n] H := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gateIterate, Function.iterate_succ_apply', ih]

theorem upperCutoff_bounds (i : Bool) (r b : ℝ) :
    1 ≤ upperCutoff i r b ∧ upperCutoff i r b ≤ 2 := by
  cases i
  · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _, max_le (by norm_num) ((min_le_left _ _).trans (min_le_left _ _))⟩

theorem baseCutoff_bounds (b : ℝ) : 1 ≤ baseCutoff b ∧ baseCutoff b ≤ 2 :=
  upperCutoff_bounds false 0 b

theorem baseCutoff_on {b : ℝ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2) : baseCutoff b = b := by
  rw [baseCutoff, min_eq_right hb2, max_eq_right hb1]

theorem cutoff_le_base (i : Bool) (r b : ℝ) : upperCutoff i r b ≤ baseCutoff b := by
  cases i
  · exact le_rfl
  · exact max_le_max le_rfl (min_le_left _ _)

theorem upperCutoff_continuous (i : Bool) :
    Continuous (fun p : ℝ × ℝ => upperCutoff i p.1 p.2) := by
  cases i <;> simp only [upperCutoff, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem baseCutoff_continuous : Continuous baseCutoff := by
  unfold baseCutoff
  fun_prop

theorem upperCutoff_odd_small {r b : ℝ} (hr : r ≤ 4) : upperCutoff true r b = 1 := by
  change max 1 (min (min 2 b) ((r - 2) / 2)) = 1
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem le_clipped_upper {x t : ℝ} (hx : 1 < x) : x ≤ max 1 t ↔ x ≤ t := by
  rw [le_max_iff]
  exact or_iff_right (not_le_of_gt hx)

theorem mem_upperCutoff_true (r b x : ℝ) :
    x ∈ Ioc 1 (upperCutoff true r b) ↔ 1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ x ≤ (r - 2) / 2 := by
  constructor
  · intro hx
    have h : x ≤ min (min 2 b) ((r - 2) / 2) := (le_clipped_upper hx.1).mp hx.2
    obtain ⟨hb, hgate⟩ := le_min_iff.mp h
    obtain ⟨hx2, hxb⟩ := le_min_iff.mp hb
    exact ⟨hx.1, hx2, hxb, hgate⟩
  · rintro ⟨hx, hx2, hxb, hgate⟩
    exact ⟨hx, (le_clipped_upper hx).mpr (le_min (le_min hx2 hxb) hgate)⟩

theorem mem_omission_window (r b x : ℝ) :
    x ∈ Ioc (upperCutoff true r b) (baseCutoff b) ↔
      1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ (r - 2) / 2 < x := by
  constructor
  · intro hx
    have hx1 : 1 < x := (upperCutoff_bounds true r b).1.trans_lt hx.1
    have hbase : x ≤ min 2 b := (le_clipped_upper hx1).mp hx.2
    obtain ⟨hx2, hxb⟩ := le_min_iff.mp hbase
    refine ⟨hx1, hx2, hxb, ?_⟩
    by_contra hle
    have hgate : x ≤ (r - 2) / 2 := not_lt.mp hle
    have hm := (mem_upperCutoff_true r b x).mpr ⟨hx1, hx2, hxb, hgate⟩
    exact (not_lt_of_ge hm.2) hx.1
  · rintro ⟨hx1, hx2, hxb, hbad⟩
    refine ⟨?_, (le_clipped_upper hx1).mpr (le_min hx2 hxb)⟩
    change max 1 (min (min 2 b) ((r - 2) / 2)) < x
    exact max_lt hx1 ((min_le_right _ _).trans_lt hbad)

theorem omissionForce_continuous : JointContinuous omissionForce := by
  intro i
  cases i
  · simpa only [omissionForce, Bool.false_eq_true, ↓reduceIte] using continuous_const
  · simp only [omissionForce, ↓reduceIte]
    have h1 := (upperCutoff_continuous true).inv₀ (fun p => ne_of_gt
      ((by norm_num : (0 : ℝ) < 1).trans_le (upperCutoff_bounds true p.1 p.2).1))
    have h2 := (upperCutoff_continuous false).inv₀ (fun p => ne_of_gt
      ((by norm_num : (0 : ℝ) < 1).trans_le (upperCutoff_bounds false p.1 p.2).1))
    exact h1.sub h2

theorem omissionForce_nonnegative (i : Bool) (r b : ℝ) : 0 ≤ omissionForce i r b := by
  cases i
  · simp only [omissionForce, Bool.false_eq_true, ↓reduceIte, le_refl]
  · simp only [omissionForce, ↓reduceIte]
    apply sub_nonneg.mpr
    have h := one_div_le_one_div_of_le
      ((by norm_num : (0 : ℝ) < 1).trans_le (upperCutoff_bounds true r b).1)
      (cutoff_le_base true r b)
    simpa only [one_div, upperCutoff, baseCutoff, Bool.false_eq_true, ↓reduceIte] using h

theorem omissionForce_le_one (i : Bool) (r b : ℝ) : omissionForce i r b ≤ 1 := by
  cases i
  · simp only [omissionForce, Bool.false_eq_true, ↓reduceIte, zero_le_one]
  · simp only [omissionForce, ↓reduceIte]
    have hc : (upperCutoff true r b)⁻¹ ≤ (1 : ℝ) :=
      (inv_le_one₀ ((by norm_num : (0 : ℝ) < 1).trans_le (upperCutoff_bounds true r b).1)).mpr
        (upperCutoff_bounds true r b).1
    have hb : 0 ≤ (upperCutoff false r b)⁻¹ :=
      inv_nonneg.mpr (zero_le_one.trans (upperCutoff_bounds false r b).1)
    linarith

theorem continuous_variable_upper_integral
    (F : (ℝ × ℝ) → ℝ → ℝ) (hF : Continuous F.uncurry)
    (c : (ℝ × ℝ) → ℝ) (hc : Continuous c) :
    Continuous (fun p => ∫ x in (1 : ℝ)..c p, F p x) := by
  let G : (ℝ × ℝ) → ℝ → ℝ := fun p t => F p ((c p - 1) * t + 1)
  have hG : Continuous G.uncurry := by
    change Continuous (F.uncurry ∘ (fun q : (ℝ × ℝ) × ℝ => (q.1, (c q.1 - 1) * q.2 + 1)))
    apply hF.comp
    exact continuous_fst.prodMk
      (((hc.comp continuous_fst).sub continuous_const).mul continuous_snd |>.add continuous_const)
  have hi : Continuous (fun p => ∫ t in Icc (0 : ℝ) 1, G p t) :=
    continuous_parametric_integral_of_continuous hG isCompact_Icc
  have heq (p : ℝ × ℝ) : (c p - 1) * (∫ t in Icc (0 : ℝ) 1, G p t) = ∫ x in (1 : ℝ)..c p, F p x := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1) (fun x => F p x) (c p - 1) 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc] at h
    simpa only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel, G] using h
  exact ((hc.sub continuous_const).mul hi).congr heq

theorem gate_integrand_continuous {H : Profile} (hH : JointContinuous H) (i : Bool) (r : ℝ) :
    Continuous (fun x : ℝ => H (!i) (r - x) x / max 1 x) := by
  have hc : Continuous (fun x : ℝ => H (!i) (r - x) x) :=
    (hH (!i)).comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  exact hc.div (continuous_const.max continuous_id) (fun x => ne_of_gt
    ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 x)))

theorem gate_continuous {H : Profile} (hH : JointContinuous H) : JointContinuous (gate H) := by
  intro i
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x => H (!i) (p.1 - x) x / max 1 x
  have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => H (!i) (q.1.1 - q.2) q.2) :=
    (hH (!i)).comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_snd)
  have hd : Continuous (fun q : (ℝ × ℝ) × ℝ => max 1 q.2) := continuous_const.max continuous_snd
  have hF : Continuous F.uncurry := hc.div hd (fun q => ne_of_gt
    ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 q.2)))
  exact continuous_variable_upper_integral F hF (fun p => upperCutoff i p.1 p.2) (upperCutoff_continuous i)

theorem gate_nonnegative {H : Profile} (hH : ∀ i r b, 0 ≤ H i r b) (i : Bool) (r b : ℝ) :
    0 ≤ gate H i r b := by
  apply intervalIntegral.integral_nonneg_of_forall (upperCutoff_bounds i r b).1
  intro x
  exact div_nonneg (hH (!i) (r - x) x) (zero_le_one.trans (le_max_left 1 x))

theorem gate_zero_of_side (H : Profile) (i : Bool)
    (hH : ∀ r b, H (!i) r b = 0) (r b : ℝ) : gate H i r b = 0 := by
  simp only [gate, hH, zero_div, intervalIntegral.integral_zero]

theorem gateIterate_continuous {H : Profile} (hH : JointContinuous H) (n : ℕ) :
    JointContinuous (gateIterate n H) := by
  induction n with
  | zero => exact hH
  | succ n ih => exact gate_continuous ih

theorem gateIterate_nonnegative {H : Profile} (hH : ∀ i r b, 0 ≤ H i r b) (n : ℕ) :
    ∀ i r b, 0 ≤ gateIterate n H i r b := by
  induction n with
  | zero => exact hH
  | succ n ih => exact gate_nonnegative ih

theorem omission_wrong_parity_zero (n : ℕ) :
    (∀ r b, gateIterate (2 * n) omissionForce false r b = 0) ∧
      (∀ r b, gateIterate (2 * n + 1) omissionForce true r b = 0) := by
  induction n with
  | zero =>
    constructor
    · intro r b; simp only [gateIterate, omissionForce, Bool.false_eq_true, ↓reduceIte]
    · intro r b
      exact gate_zero_of_side omissionForce true (fun _ _ => by simp [omissionForce]) r b
  | succ n ih =>
    have hE : ∀ r b, gateIterate (2 * (n + 1)) omissionForce false r b = 0 := by
      intro r b
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, gateIterate]
      exact gate_zero_of_side (gateIterate (2 * n + 1) omissionForce) false ih.2 r b
    refine ⟨hE, ?_⟩
    intro r b
    rw [gateIterate]
    exact gate_zero_of_side (gateIterate (2 * (n + 1)) omissionForce) true hE r b

end CutoffsAndGates

section OmissionDensityAndSupport

noncomputable def sourceWeight (i : Bool) (y : ℝ) : ℝ :=
  if i then y ^ 2 else y ^ 2 - 1

def sourceDomain (i : Bool) : Set ℝ :=
  if i then Ioi 0 else Ioi 1

noncomputable def omissionDensity (n : ℕ) (i : Bool) (y : ℝ) : ℝ :=
  2 * sourceWeight i y * gateIterate n omissionForce i (2 * y + 2) 2

noncomputable def omissionLossTerm (n : ℕ) : ℝ :=
  (∫ y in sourceDomain false, omissionDensity n false y) +
    ∫ y in sourceDomain true, omissionDensity n true y

theorem sourceWeight_nonnegative (i : Bool) {y : ℝ} (hy : y ∈ sourceDomain i) :
    0 ≤ sourceWeight i y := by
  cases i
  · simp only [sourceDomain, Bool.false_eq_true, ↓reduceIte, mem_Ioi] at hy
    simp only [sourceWeight, Bool.false_eq_true, ↓reduceIte]
    nlinarith
  · simp only [sourceWeight, ↓reduceIte]
    exact sq_nonneg y

theorem omissionDensity_continuous (n : ℕ) (i : Bool) : Continuous (omissionDensity n i) := by
  have hw : Continuous (sourceWeight i) := by
    cases i
    · change Continuous (fun y : ℝ => y ^ 2 - 1); fun_prop
    · change Continuous (fun y : ℝ => y ^ 2); fun_prop
  have hc : Continuous (fun y : ℝ => gateIterate n omissionForce i (2 * y + 2) 2) :=
    (gateIterate_continuous omissionForce_continuous n i).comp
      (((continuous_const.mul continuous_id).add continuous_const).prodMk continuous_const)
  exact (continuous_const.mul hw).mul hc

theorem omissionDensity_nonnegative (n : ℕ) (i : Bool) {y : ℝ} (hy : y ∈ sourceDomain i) :
    0 ≤ omissionDensity n i y :=
  mul_nonneg (mul_nonneg (by norm_num) (sourceWeight_nonnegative i hy))
    (gateIterate_nonnegative omissionForce_nonnegative n i (2 * y + 2) 2)

theorem omissionLossTerm_nonnegative (n : ℕ) : 0 ≤ omissionLossTerm n := by
  unfold omissionLossTerm
  apply add_nonneg
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (sourceDomain false) from measurableSet_Ioi)] with y hy
    exact omissionDensity_nonnegative n false hy
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (sourceDomain true) from measurableSet_Ioi)] with y hy
    exact omissionDensity_nonnegative n true hy

theorem force_high_zero (i : Bool) {r b : ℝ} (hr : 6 ≤ r) : omissionForce i r b = 0 := by
  cases i
  · simp only [omissionForce, Bool.false_eq_true, ↓reduceIte]
  · have hc : upperCutoff true r b = upperCutoff false r b := by
      change max 1 (min (min 2 b) ((r - 2) / 2)) = max 1 (min 2 b)
      rw [min_eq_left ((min_le_left 2 b).trans (by linarith))]
    simp only [omissionForce, ↓reduceIte, hc, sub_self]

theorem iterated_force_high_zero (n : ℕ) (i : Bool) {r b : ℝ}
    (hr : 2 * (n : ℝ) + 6 ≤ r) : gateIterate n omissionForce i r b = 0 := by
  induction n generalizing i r b with
  | zero => exact force_high_zero i (by simpa only [Nat.cast_zero, mul_zero, zero_add] using hr)
  | succ n ih =>
    rw [gateIterate, gate]
    calc
      _ = ∫ _x : ℝ in 1..upperCutoff i r b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
        dsimp only
        have hx2 : x ≤ 2 := hx.2.trans (upperCutoff_bounds i r b).2
        rw [ih (!i) (by push_cast at hr; linarith : 2 * (n : ℝ) + 6 ≤ r - x), zero_div]
      _ = 0 := by simp

theorem omissionDensity_high_zero (n : ℕ) (i : Bool) {y : ℝ} (hy : (n : ℝ) + 2 ≤ y) :
    omissionDensity n i y = 0 := by
  rw [omissionDensity, iterated_force_high_zero n i (by linarith : 2 * (n : ℝ) + 6 ≤ 2 * y + 2), mul_zero]

theorem omissionDensity_integrable (n : ℕ) (i : Bool) :
    IntegrableOn (omissionDensity n i) (sourceDomain i) := by
  let a : ℝ := if i then 0 else 1
  let Y : ℝ := (n : ℝ) + 2
  have haY : a ≤ Y := by
    cases i <;> dsimp [a, Y] <;> linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdom : sourceDomain i = Ioi a := by
    cases i <;> simp [sourceDomain, a]
  rw [hdom]
  have hc : IntegrableOn (omissionDensity n i) (Icc a Y) :=
    (omissionDensity_continuous n i).integrableOn_Icc
  have hz : IntegrableOn (omissionDensity n i) (Ioi Y) := by
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi Y) := integrable_zero ℝ ℝ _
    apply hzero.congr_fun _ measurableSet_Ioi
    intro y hy
    exact (omissionDensity_high_zero n i (le_of_lt hy)).symm
  have hu := hc.union hz
  rw [Icc_union_Ioi_eq_Ici haY] at hu
  exact hu.mono_set Ioi_subset_Ici_self

end OmissionDensityAndSupport

section FirstLossTerm

theorem first_odd_density_low {y : ℝ} (hy : y ≤ 1) : omissionDensity 0 true y = y ^ 2 := by
  have hc : upperCutoff true (2 * y + 2) 2 = 1 := upperCutoff_odd_small (by linarith)
  have hf : upperCutoff false (2 * y + 2) 2 = 2 := by norm_num [upperCutoff]
  simp only [omissionDensity, sourceWeight, gateIterate, omissionForce, ↓reduceIte, hc, hf]
  ring

theorem first_odd_density_middle {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    omissionDensity 0 true y = 2 * y - y ^ 2 := by
  have hc : upperCutoff true (2 * y + 2) 2 = y := by
    change max 1 (min (min 2 2) ((2 * y + 2 - 2) / 2)) = y
    have he : (2 * y + 2 - 2) / 2 = y := by ring
    rw [he, min_self, min_eq_right hy2, max_eq_right hy1]
  have hf : upperCutoff false (2 * y + 2) 2 = 2 := by norm_num [upperCutoff]
  have hn : y ≠ 0 := by linarith
  simp only [omissionDensity, sourceWeight, gateIterate, omissionForce, ↓reduceIte, hc, hf]
  field_simp

theorem first_odd_density_high {y : ℝ} (hy : 2 ≤ y) : omissionDensity 0 true y = 0 := by
  have hc : upperCutoff true (2 * y + 2) 2 = 2 := by
    change max 1 (min (min 2 2) ((2 * y + 2 - 2) / 2)) = 2
    have he : (2 * y + 2 - 2) / 2 = y := by ring
    rw [he, min_self, min_eq_left hy, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
  have hf : upperCutoff false (2 * y + 2) 2 = 2 := by norm_num [upperCutoff]
  simp only [omissionDensity, sourceWeight, gateIterate, omissionForce, ↓reduceIte, hc, hf, sub_self, mul_zero]

theorem actual_first_loss_eq_one : omissionLossTerm 0 = 1 := by
  have he : (∫ y in sourceDomain false, omissionDensity 0 false y) = 0 := by
    simp [omissionDensity, sourceWeight, gateIterate, omissionForce]
  have hz : (∫ y in Ioi (2 : ℝ), omissionDensity 0 true y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact first_odd_density_high (le_of_lt hy)
  have hlow : (∫ y : ℝ in 0..1, omissionDensity 0 true y) = (1 : ℝ) / 3 := by
    calc
      _ = ∫ y : ℝ in 0..1, y ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
        exact first_odd_density_low hy.2
      _ = _ := by norm_num
  have hmid : (∫ y : ℝ in 1..2, omissionDensity 0 true y) = (2 : ℝ) / 3 := by
    calc
      _ = ∫ y : ℝ in 1..2, 2 * y - y ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hy
        exact first_odd_density_middle hy.1 hy.2
      _ = _ := by
        have hl : IntervalIntegrable (fun y : ℝ => 2 * y) volume 1 2 :=
          (continuous_const.mul continuous_id).intervalIntegrable 1 2
        have hq : IntervalIntegrable (fun y : ℝ => y ^ 2) volume 1 2 :=
          (continuous_id.pow 2).intervalIntegrable 1 2
        rw [intervalIntegral.integral_sub hl hq, intervalIntegral.integral_const_mul]
        norm_num
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((omissionDensity_continuous 0 true).intervalIntegrable (μ := volume) 0 1)
    ((omissionDensity_continuous 0 true).intervalIntegrable (μ := volume) 1 2)
  rw [hlow, hmid] at hsplit
  have hall := intervalIntegral.integral_Ioi_sub_Ioi (omissionDensity_integrable 0 true) (by norm_num : (0 : ℝ) ≤ 2)
  rw [hz, sub_zero] at hall
  unfold omissionLossTerm
  rw [he, zero_add]
  change (∫ y in Ioi 0, omissionDensity 0 true y) = 1
  linarith

end FirstLossTerm

section FubiniAndThreshold

theorem bounded_rectangle_integrable {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (a b c d C : ℝ)
    (hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |f (x, y)| ≤ C) :
    Integrable f ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  let ν : Measure ℝ := volume.restrict (Icc c d)
  let : IsFiniteMeasure μ := ⟨by
    dsimp [μ]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hmem : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, p.1 ∈ Icc a b ∧ p.2 ∈ Icc c d := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact ⟨hx, hy⟩
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  filter_upwards [hmem] with p hp
  simpa only [Real.norm_eq_abs] using hbound p.1 hp.1 p.2 hp.2

theorem bounded_rectangle_swap {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (a b c d C : ℝ)
    (hbound : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, |f (x, y)| ≤ C) :
    (∫ x in Icc a b, ∫ y in Icc c d, f (x, y)) =
      ∫ y in Icc c d, ∫ x in Icc a b, f (x, y) :=
  integral_integral_swap (bounded_rectangle_integrable hf a b c d C hbound)

theorem ordered_triangle_swap {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Icc (1 : ℝ) 2, ∀ t ∈ Icc (1 : ℝ) 2, |f (x, t)| ≤ C) :
    (∫ x : ℝ in 1..2, ∫ t : ℝ in 1..x, f (x, t)) =
      ∫ t : ℝ in 1..2, ∫ x : ℝ in t..2, f (x, t) := by
  classical
  let g : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then f p else 0
  have hg : Measurable g :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst) hf measurable_const
  have hb : ∀ x ∈ Icc (1 : ℝ) 2, ∀ t ∈ Icc (1 : ℝ) 2, |g (x, t)| ≤ C := by
    intro x hx t ht
    dsimp only [g]
    split_ifs
    · exact hbound x hx t ht
    · simpa only [abs_zero] using hC
  have hs := bounded_rectangle_swap hg 1 2 1 2 C hb
  have hleft (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) :
      (∫ t in Icc (1 : ℝ) 2, g (x, t)) = ∫ t : ℝ in 1..x, f (x, t) := by
    have hset : Icc (1 : ℝ) 2 ∩ Iic x = Icc 1 x := by
      ext t
      constructor
      · rintro ⟨ht, hx'⟩; exact ⟨ht.1, hx'⟩
      · intro ht; exact ⟨⟨ht.1, ht.2.trans hx.2⟩, ht.2⟩
    change (∫ t in Icc (1 : ℝ) 2, (Iic x).indicator (fun t => f (x, t)) t) = _
    rw [setIntegral_indicator measurableSet_Iic, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.1]
  have hright (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      (∫ x in Icc (1 : ℝ) 2, g (x, t)) = ∫ x : ℝ in t..2, f (x, t) := by
    have hset : Icc (1 : ℝ) 2 ∩ Ici t = Icc t 2 := by
      ext x
      constructor
      · rintro ⟨hx, ht'⟩; exact ⟨ht', hx.2⟩
      · intro hx; exact ⟨⟨ht.1.trans hx.1, hx.2⟩, hx.1⟩
    change (∫ x in Icc (1 : ℝ) 2, (Ici t).indicator (fun x => f (x, t)) x) = _
    rw [setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ht.2]
  have he : (∫ x in Icc (1 : ℝ) 2, ∫ t in Icc (1 : ℝ) 2, g (x, t)) =
      ∫ x in Icc (1 : ℝ) 2, ∫ t : ℝ in 1..x, f (x, t) :=
    setIntegral_congr_fun measurableSet_Icc hleft
  have ho : (∫ t in Icc (1 : ℝ) 2, ∫ x in Icc (1 : ℝ) 2, g (x, t)) =
      ∫ t in Icc (1 : ℝ) 2, ∫ x : ℝ in t..2, f (x, t) :=
    setIntegral_congr_fun measurableSet_Icc hright
  rw [he, ho] at hs
  simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hs

theorem weighted_threshold_swap {P W T : ℝ → ℝ}
    (hP : Measurable P) (hW : Measurable W) (hT : Measurable T)
    (a Y b CP CW : ℝ) (hCP : 0 ≤ CP) (hCW : 0 ≤ CW)
    (hPb : ∀ y ∈ Icc a Y, |P y| ≤ CP)
    (hWb : ∀ t ∈ Icc (1 : ℝ) b, |W t| ≤ CW)
    (hTb : ∀ t ∈ Icc (1 : ℝ) b, a ≤ T t ∧ T t ≤ Y) :
    (∫ y in Icc a Y, P y * (∫ t in Icc (1 : ℝ) b, if y < T t then W t else 0)) =
      ∫ t in Icc (1 : ℝ) b, W t * (∫ y : ℝ in a..T t, P y) := by
  classical
  let G : ℝ × ℝ → ℝ := fun p => if p.1 < T p.2 then P p.1 * W p.2 else 0
  have hG : Measurable G := Measurable.ite
    (measurableSet_lt measurable_fst (hT.comp measurable_snd))
    ((hP.comp measurable_fst).mul (hW.comp measurable_snd)) measurable_const
  have hb : ∀ y ∈ Icc a Y, ∀ t ∈ Icc (1 : ℝ) b, |G (y, t)| ≤ CP * CW := by
    intro y hy t ht
    dsimp only [G]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul (hPb y hy) (hWb t ht) (abs_nonneg _) hCP
    · simpa only [abs_zero] using mul_nonneg hCP hCW
  have hs := bounded_rectangle_swap hG a Y 1 b (CP * CW) hb
  have hleft (y : ℝ) : (∫ t in Icc (1 : ℝ) b, G (y, t)) =
      P y * (∫ t in Icc (1 : ℝ) b, if y < T t then W t else 0) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [G]
    split_ifs <;> simp
  have hright (t : ℝ) (ht : t ∈ Icc (1 : ℝ) b) :
      (∫ y in Icc a Y, G (y, t)) = W t * (∫ y : ℝ in a..T t, P y) := by
    have hset : Icc a Y ∩ Iio (T t) = Ico a (T t) := by
      ext y
      constructor
      · rintro ⟨hy, hyT⟩; exact ⟨hy.1, hyT⟩
      · intro hy; exact ⟨⟨hy.1, hy.2.le.trans (hTb t ht).2⟩, hy.2⟩
    have he : (fun y : ℝ => G (y, t)) = (Iio (T t)).indicator (fun y => W t * P y) := by
      funext y
      dsimp only [G]
      by_cases hh : y < T t
      · rw [if_pos hh, indicator_of_mem (show y ∈ Iio (T t) from hh)]
        ring
      · rw [if_neg hh, indicator_of_notMem (show y ∉ Iio (T t) from hh)]
    rw [he, setIntegral_indicator measurableSet_Iio, hset, integral_const_mul,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hTb t ht).1]
  simp_rw [hleft] at hs
  rw [hs]
  exact setIntegral_congr_fun measurableSet_Icc hright

theorem reciprocal_square_integral {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ x : ℝ in a..b, (x ^ 2)⁻¹) = a⁻¹ - b⁻¹ := by
  have hn : ∀ x ∈ uIcc a b, x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    linarith [hx.1]
  have hc : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (uIcc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (hn x hx))
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun t : ℝ => -t⁻¹) ((x ^ 2)⁻¹) x := by
    intro x hx
    simpa only [neg_neg] using! (hasDerivAt_inv (hn x hx)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume))]
  ring

theorem omissionForce_odd_integral (r b : ℝ) :
    omissionForce true r b = ∫ x : ℝ in upperCutoff true r b..baseCutoff b, (x ^ 2)⁻¹ := by
  rw [reciprocal_square_integral (upperCutoff_bounds true r b).1 (cutoff_le_base true r b)]
  rfl

theorem force_as_threshold (a y : ℝ) {b : ℝ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    omissionForce true (2 * y + 2 - a) b =
      ∫ t : ℝ in 1..b, if y < a / 2 + t then (t ^ 2)⁻¹ else 0 := by
  classical
  let r := 2 * y + 2 - a
  have hb : baseCutoff b = b := baseCutoff_on hb1 hb2
  have hc : upperCutoff true r b ≤ b := by simpa only [hb] using cutoff_le_base true r b
  have hset : Ioc (upperCutoff true r b) b = Ioc (1 : ℝ) b ∩ {t : ℝ | y < a / 2 + t} := by
    ext t
    have he := mem_omission_window r b t
    rw [hb] at he
    constructor
    · intro ht
      obtain ⟨ht1, _ht2, htb, hbad⟩ := he.mp ht
      refine ⟨⟨ht1, htb⟩, ?_⟩
      change y < a / 2 + t
      dsimp [r] at hbad
      linarith
    · rintro ⟨⟨ht1, htb⟩, hy⟩
      apply he.mpr
      refine ⟨ht1, htb.trans hb2, htb, ?_⟩
      change y < a / 2 + t at hy
      dsimp [r]
      linarith
  have hm : MeasurableSet {t : ℝ | y < a / 2 + t} :=
    measurableSet_lt measurable_const (measurable_const.add measurable_id)
  rw [omissionForce_odd_integral, hb, intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le hb1]
  change (∫ t in Ioc (upperCutoff true r b) b, (t ^ 2)⁻¹) =
    ∫ t in Ioc (1 : ℝ) b, ({t : ℝ | y < a / 2 + t}).indicator (fun t => (t ^ 2)⁻¹) t
  rw [setIntegral_indicator hm, hset]

theorem quadratic_window_integral (l u e : ℝ) :
    (∫ y : ℝ in l..u, y ^ 2 - e) = (u ^ 3 - l ^ 3) / 3 - e * (u - l) := by
  have hp : IntervalIntegrable (fun y : ℝ => y ^ 2) volume l u :=
    (continuous_id.pow 2).intervalIntegrable l u
  have hc : IntervalIntegrable (fun _y : ℝ => e) volume l u := intervalIntegrable_const
  rw [intervalIntegral.integral_sub hp hc, integral_pow, intervalIntegral.integral_const]
  norm_num
  ring

theorem integrated_force_window (a l Y b e : ℝ) (hl : 0 ≤ l) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (hlT : l ≤ a / 2 + 1) (hTY : a / 2 + b ≤ Y) :
    (∫ y : ℝ in l..Y, (y ^ 2 - e) * omissionForce true (2 * y + 2 - a) b) =
      ∫ t : ℝ in 1..b, (((a / 2 + t) ^ 3 - l ^ 3) / 3 - e * (a / 2 + t - l)) / (t ^ 2) := by
  have hlY : l ≤ Y := by linarith
  have hP : Measurable (fun y : ℝ => y ^ 2 - e) := (measurable_id.pow_const 2).sub measurable_const
  have hW : Measurable (fun t : ℝ => (t ^ 2)⁻¹) := (measurable_id.pow_const 2).inv
  have hT : Measurable (fun t : ℝ => a / 2 + t) := measurable_const.add measurable_id
  have hPb : ∀ y ∈ Icc l Y, |y ^ 2 - e| ≤ Y ^ 2 + |e| := by
    intro y hy
    have hy0 : 0 ≤ y := hl.trans hy.1
    have hy2 : y ^ 2 ≤ Y ^ 2 := by nlinarith [hy.2]
    calc
      _ ≤ |y ^ 2| + |e| := abs_sub _ _
      _ = y ^ 2 + |e| := by rw [abs_of_nonneg (sq_nonneg y)]
      _ ≤ _ := add_le_add hy2 le_rfl
  have hWb : ∀ t ∈ Icc (1 : ℝ) b, |(t ^ 2)⁻¹| ≤ 1 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
    apply (inv_le_one₀ (sq_pos_of_pos ht0)).mpr
    nlinarith [ht.1]
  have hTb : ∀ t ∈ Icc (1 : ℝ) b, l ≤ a / 2 + t ∧ a / 2 + t ≤ Y := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h := weighted_threshold_swap hP hW hT l Y b (Y ^ 2 + |e|) 1
    (by positivity) (by norm_num) hPb hWb hTb
  have hinner (y : ℝ) :
      (∫ t in Icc (1 : ℝ) b, if y < a / 2 + t then (t ^ 2)⁻¹ else 0) =
        omissionForce true (2 * y + 2 - a) b := by
    rw [force_as_threshold a y hb1 hb2, intervalIntegral.integral_of_le hb1, ← integral_Icc_eq_integral_Ioc]
  simp_rw [hinner, quadratic_window_integral] at h
  rw [intervalIntegral.integral_of_le hlY, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hb1, ← integral_Icc_eq_integral_Ioc]
  rw [h]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t _ht
  dsimp only
  ring

end FubiniAndThreshold

section SecondLossTerm

noncomputable def loss2Kernel (t x : ℝ) : ℝ :=
  ((((x + 2 * t) ^ 3 - 8) / 12) - (x + 2 * t - 2)) / (x * t ^ 2)

noncomputable def L2 : ℝ :=
  ∫ t : ℝ in 1..2, ∫ x : ℝ in t..2, loss2Kernel t x

theorem second_loss_bounded : omissionLossTerm 1 = ∫ y : ℝ in 1..3, omissionDensity 1 false y := by
  have ho : (∫ y in sourceDomain true, omissionDensity 1 true y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y _hy
    have h := (omission_wrong_parity_zero 0).2 (2 * y + 2) 2
    norm_num only [Nat.mul_zero, Nat.zero_add] at h
    rw [omissionDensity, h, mul_zero]
  have hz : (∫ y in Ioi (3 : ℝ), omissionDensity 1 false y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact omissionDensity_high_zero 1 false (by norm_num; change 3 < y at hy; linarith)
  have h := intervalIntegral.integral_Ioi_sub_Ioi (omissionDensity_integrable 1 false) (by norm_num : (1 : ℝ) ≤ 3)
  rw [hz, sub_zero] at h
  rw [omissionLossTerm, ho, add_zero]
  exact h

noncomputable def secondKernel (p : ℝ × ℝ) : ℝ :=
  (2 * (p.1 ^ 2 - 1) / max 1 p.2) * omissionForce true (2 * p.1 + 2 - p.2) p.2

theorem secondKernel_continuous : Continuous secondKernel := by
  have hf : Continuous (fun p : ℝ × ℝ => omissionForce true (2 * p.1 + 2 - p.2) p.2) :=
    (omissionForce_continuous true).comp
      (((continuous_const.mul continuous_fst).add continuous_const |>.sub continuous_snd).prodMk continuous_snd)
  have hp : Continuous (fun p : ℝ × ℝ => 2 * (p.1 ^ 2 - 1) / max 1 p.2) :=
    (continuous_const.mul ((continuous_fst.pow 2).sub continuous_const)).div
      (continuous_const.max continuous_snd) (fun p => ne_of_gt
        ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 p.2)))
  exact hp.mul hf

theorem secondKernel_bound {y x : ℝ} (hy : y ∈ Icc (1 : ℝ) 3) (hx : x ∈ Icc (1 : ℝ) 2) :
    |secondKernel (y, x)| ≤ 16 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hpoly : 0 ≤ y ^ 2 - 1 := by nlinarith [hy.1]
  have hpoly8 : y ^ 2 - 1 ≤ 8 := by nlinarith [hy.1, hy.2]
  have hp0 : 0 ≤ 2 * (y ^ 2 - 1) / x := div_nonneg (mul_nonneg (by norm_num) hpoly) hx0.le
  have hp16 : 2 * (y ^ 2 - 1) / x ≤ 16 := by
    apply (div_le_iff₀ hx0).mpr
    nlinarith [hx.1]
  unfold secondKernel
  dsimp only
  rw [max_eq_right hx.1, abs_of_nonneg (mul_nonneg hp0 (omissionForce_nonnegative true _ _))]
  calc
    _ ≤ (2 * (y ^ 2 - 1) / x) * 1 := mul_le_mul_of_nonneg_left (omissionForce_le_one true _ _) hp0
    _ ≤ 16 := by simpa only [mul_one] using hp16

theorem second_density_kernel (y : ℝ) :
    omissionDensity 1 false y = ∫ x : ℝ in 1..2, secondKernel (y, x) := by
  change 2 * (y ^ 2 - 1) * (∫ x : ℝ in 1..upperCutoff false (2 * y + 2) 2,
    omissionForce true (2 * y + 2 - x) x / max 1 x) = _
  have hc : upperCutoff false (2 * y + 2) 2 = 2 := by norm_num [upperCutoff]
  rw [hc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _hx
  dsimp only [secondKernel]
  ring

theorem secondKernel_integral {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    (∫ y in Icc (1 : ℝ) 3, secondKernel (y, x)) = ∫ t : ℝ in 1..x, loss2Kernel t x := by
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have h := integrated_force_window x 1 3 x 1 (by norm_num) hx.1 hx.2
    (by linarith [hx.1]) (by linarith [hx.2])
  have he : (fun y : ℝ => secondKernel (y, x)) =
      (fun y => (2 / x) * ((y ^ 2 - 1) * omissionForce true (2 * y + 2 - x) x)) := by
    funext y
    simp only [secondKernel, max_eq_right hx.1]
    ring
  rw [he, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3), h, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hx.1] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  dsimp only [loss2Kernel]
  field_simp
  ring

theorem second_loss_ordered_integral :
    omissionLossTerm 1 = ∫ x : ℝ in 1..2, ∫ t : ℝ in 1..x, loss2Kernel t x := by
  rw [second_loss_bounded]
  simp_rw [second_density_kernel]
  rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
  rw [bounded_rectangle_swap secondKernel_continuous.measurable 1 3 1 2 16
    (fun _ hy _ hx => secondKernel_bound hy hx)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  exact secondKernel_integral hx

theorem lossTwo_measurable : Measurable (fun p : ℝ × ℝ => loss2Kernel p.2 p.1) := by
  unfold loss2Kernel
  fun_prop

theorem lossTwo_bound {x t : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (1 : ℝ) 2) :
    |loss2Kernel t x| ≤ 16 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have he : loss2Kernel t x = ((x + 2 * t - 2) ^ 2 * (x + 2 * t + 4)) / (12 * x * t ^ 2) := by
    unfold loss2Kernel
    field_simp
    ring
  have hs : 0 ≤ x + 2 * t - 2 ∧ x + 2 * t - 2 ≤ 4 := by constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  have hs2 : (x + 2 * t - 2) ^ 2 ≤ 16 := by nlinarith
  have hs4 : 0 ≤ x + 2 * t + 4 ∧ x + 2 * t + 4 ≤ 10 := by constructor <;> linarith [hx.1, hx.2, ht.1, ht.2]
  have hnum : (x + 2 * t - 2) ^ 2 * (x + 2 * t + 4) ≤ 160 := by
    have h := mul_le_mul hs2 hs4.2 hs4.1 (by norm_num : (0 : ℝ) ≤ 16)
    norm_num at h
    exact h
  have ht2 : 1 ≤ t ^ 2 := by nlinarith [ht.1]
  have hden : 12 ≤ 12 * x * t ^ 2 := by
    have h := mul_le_mul hx.1 ht2 (by norm_num : (0 : ℝ) ≤ 1) hx0.le
    nlinarith
  have hden0 : 0 < 12 * x * t ^ 2 := by positivity
  rw [he, abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hs4.1) hden0.le)]
  apply (div_le_iff₀ hden0).mpr
  nlinarith

theorem actual_second_loss_eq_L2 : omissionLossTerm 1 = L2 := by
  rw [second_loss_ordered_integral]
  exact ordered_triangle_swap lossTwo_measurable (by norm_num : (0 : ℝ) ≤ 16)
    (fun _ hx _ ht => lossTwo_bound hx ht)

end SecondLossTerm

section ThirdLossTerm

noncomputable def loss3Kernel (t u x : ℝ) : ℝ :=
  ((x + u + 2 * t) ^ 3 - 8 * x ^ 3) / (12 * x * u * t ^ 2)

noncomputable def L3 : ℝ :=
  ∫ t : ℝ in 1..2, ∫ u : ℝ in t..2, ∫ x : ℝ in u..2, loss3Kernel t u x

theorem third_loss_bounded : omissionLossTerm 2 = ∫ y : ℝ in 0..4, omissionDensity 2 true y := by
  have he : (∫ y in sourceDomain false, omissionDensity 2 false y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y _hy
    have h := (omission_wrong_parity_zero 1).1 (2 * y + 2) 2
    norm_num only [Nat.mul_one] at h
    rw [omissionDensity, h, mul_zero]
  have hz : (∫ y in Ioi (4 : ℝ), omissionDensity 2 true y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact omissionDensity_high_zero 2 true (by norm_num; change 4 < y at hy; linarith)
  have h := intervalIntegral.integral_Ioi_sub_Ioi (omissionDensity_integrable 2 true) (by norm_num : (0 : ℝ) ≤ 4)
  rw [hz, sub_zero] at h
  rw [omissionLossTerm, he, zero_add]
  exact h

theorem odd_gate_indicator (H : Profile) (y : ℝ) :
    gate H true (2 * y + 2) 2 =
      ∫ x : ℝ in 1..2, if x ≤ y then H false (2 * y + 2 - x) x / max 1 x else 0 := by
  classical
  have heq : Ioc (1 : ℝ) (upperCutoff true (2 * y + 2) 2) = Ioc (1 : ℝ) 2 ∩ Iic y := by
    ext x
    have hc := mem_upperCutoff_true (2 * y + 2) 2 x
    constructor
    · intro hx
      obtain ⟨hx1, hx2, _hxb, ha⟩ := hc.mp hx
      refine ⟨⟨hx1, hx2⟩, ?_⟩
      change x ≤ y
      linarith
    · rintro ⟨⟨hx1, hx2⟩, hxy⟩
      apply hc.mpr
      refine ⟨hx1, hx2, hx2, ?_⟩
      change x ≤ y at hxy
      linarith
  rw [gate, intervalIntegral.integral_of_le (upperCutoff_bounds true (2 * y + 2) 2).1,
    intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  change (∫ x in Ioc (1 : ℝ) (upperCutoff true (2 * y + 2) 2), H false (2 * y + 2 - x) x / max 1 x) =
    ∫ x in Ioc (1 : ℝ) 2, (Iic y).indicator (fun x => H false (2 * y + 2 - x) x / max 1 x) x
  rw [setIntegral_indicator measurableSet_Iic, heq]

theorem gate_force_bounds (i : Bool) (r b : ℝ) :
    0 ≤ gate omissionForce i r b ∧ gate omissionForce i r b ≤ 1 := by
  have hnon := gate_nonnegative omissionForce_nonnegative i r b
  refine ⟨hnon, ?_⟩
  have hb (x : ℝ) : |omissionForce (!i) (r - x) x / max 1 x| ≤ 1 := by
    have hd : 0 < max (1 : ℝ) x := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 x)
    rw [abs_div, abs_of_pos hd, abs_of_nonneg (omissionForce_nonnegative _ _ _)]
    exact (div_le_one hd).mpr ((omissionForce_le_one _ _ _).trans (le_max_left 1 x))
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := upperCutoff i r b)
    (C := 1) (f := fun x => omissionForce (!i) (r - x) x / max 1 x)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hb x)
  have hc := upperCutoff_bounds i r b
  rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (by linarith : 0 ≤ upperCutoff i r b - 1)] at h
  change |gate omissionForce i r b| ≤ upperCutoff i r b - 1 at h
  rw [abs_of_nonneg hnon] at h
  linarith

noncomputable def thirdKernel (p : ℝ × ℝ) : ℝ :=
  if p.2 ≤ p.1 then (2 * p.1 ^ 2 / max 1 p.2) * gate omissionForce false (2 * p.1 + 2 - p.2) p.2 else 0

theorem thirdKernel_measurable : Measurable thirdKernel := by
  have hg := gate_continuous omissionForce_continuous false
  have hc : Continuous (fun p : ℝ × ℝ => gate omissionForce false (2 * p.1 + 2 - p.2) p.2) :=
    hg.comp (((continuous_const.mul continuous_fst).add continuous_const |>.sub continuous_snd).prodMk continuous_snd)
  have hp : Measurable (fun p : ℝ × ℝ => 2 * p.1 ^ 2 / max 1 p.2) := by fun_prop
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) (hp.mul hc.measurable) measurable_const

theorem thirdKernel_bound {y x : ℝ} (hy : y ∈ Icc (0 : ℝ) 4) (hx : x ∈ Icc (1 : ℝ) 2) :
    |thirdKernel (y, x)| ≤ 32 := by
  have hx0 : 0 < x := by linarith [hx.1]
  unfold thirdKernel
  dsimp only
  split_ifs
  · rw [max_eq_right hx.1]
    have hp0 : 0 ≤ 2 * y ^ 2 / x := by positivity
    have hp32 : 2 * y ^ 2 / x ≤ 32 := by
      apply (div_le_iff₀ hx0).mpr
      nlinarith [hy.1, hy.2, hx.1]
    rw [abs_of_nonneg (mul_nonneg hp0 (gate_force_bounds _ _ _).1)]
    exact (mul_le_mul_of_nonneg_left (gate_force_bounds _ _ _).2 hp0).trans (by simpa only [mul_one] using hp32)
  · norm_num

theorem third_density_kernel (y : ℝ) :
    omissionDensity 2 true y = ∫ x : ℝ in 1..2, thirdKernel (y, x) := by
  change 2 * y ^ 2 * gate (gate omissionForce) true (2 * y + 2) 2 = _
  rw [odd_gate_indicator, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _hx
  dsimp only [thirdKernel]
  split_ifs <;> ring

noncomputable def thirdInnerKernel (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 / max 1 p.2) * omissionForce true (2 * p.1 + 2 - x - p.2) p.2

theorem thirdInnerKernel_continuous (x : ℝ) : Continuous (thirdInnerKernel x) := by
  have hf : Continuous (fun p : ℝ × ℝ => omissionForce true (2 * p.1 + 2 - x - p.2) p.2) :=
    (omissionForce_continuous true).comp
      ((((continuous_const.mul continuous_fst).add continuous_const |>.sub continuous_const).sub continuous_snd).prodMk continuous_snd)
  have hp : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 / max 1 p.2) :=
    (continuous_fst.pow 2).div (continuous_const.max continuous_snd) (fun p => ne_of_gt
      ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 p.2)))
  exact hp.mul hf

theorem thirdInnerKernel_bound {x y u : ℝ} (hx : x ∈ Icc (1 : ℝ) 2)
    (hy : y ∈ Icc x 4) (hu : u ∈ Icc (1 : ℝ) x) : |thirdInnerKernel x (y, u)| ≤ 16 := by
  have hu0 : 0 < u := by linarith [hu.1]
  have hy0 : 0 ≤ y := by linarith [hx.1, hy.1]
  have hp0 : 0 ≤ y ^ 2 / u := div_nonneg (sq_nonneg _) hu0.le
  have hp16 : y ^ 2 / u ≤ 16 := by
    apply (div_le_iff₀ hu0).mpr
    nlinarith [hy.2, hu.1]
  unfold thirdInnerKernel
  dsimp only
  rw [max_eq_right hu.1, abs_of_nonneg (mul_nonneg hp0 (omissionForce_nonnegative _ _ _))]
  exact (mul_le_mul_of_nonneg_left (omissionForce_le_one _ _ _) hp0).trans (by simpa only [mul_one] using hp16)

theorem third_even_gate (y : ℝ) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    y ^ 2 * gate omissionForce false (2 * y + 2 - x) x =
      ∫ u : ℝ in 1..x, thirdInnerKernel x (y, u) := by
  have hc : upperCutoff false (2 * y + 2 - x) x = x := baseCutoff_on hx.1 hx.2
  rw [gate, hc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _hu
  simp only [thirdInnerKernel, Bool.not_false]
  ring

theorem thirdInner_integral {x u : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) (hu : u ∈ Icc (1 : ℝ) x) :
    (2 / x) * (∫ y in Icc x 4, thirdInnerKernel x (y, u)) =
      ∫ t : ℝ in 1..u, loss3Kernel t u x := by
  have hx0 : x ≠ 0 := by linarith [hx.1]
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have hu2 : u ≤ 2 := hu.2.trans hx.2
  have h := integrated_force_window (x + u) x 4 u 0 (by linarith [hx.1]) hu.1 hu2
    (by linarith [hx.2, hu.1]) (by linarith [hx.2])
  have he : (fun y : ℝ => thirdInnerKernel x (y, u)) =
      (fun y => u⁻¹ * (y ^ 2 * omissionForce true (2 * y + 2 - (x + u)) u)) := by
    funext y
    have hh : 2 * y + 2 - x - u = 2 * y + 2 - (x + u) := by ring
    simp only [thirdInnerKernel, max_eq_right hu.1, hh]
    ring
  rw [he, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hx.2] : x ≤ 4)]
  simp only [sub_zero, zero_mul, sub_zero] at h
  rw [h, ← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hu.1] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  dsimp only [loss3Kernel]
  field_simp
  ring

theorem thirdKernel_integral {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    (∫ y in Icc (0 : ℝ) 4, thirdKernel (y, x)) =
      ∫ u : ℝ in 1..x, ∫ t : ℝ in 1..u, loss3Kernel t u x := by
  classical
  have he : (fun y : ℝ => thirdKernel (y, x)) =
      (Ici x).indicator (fun y => (2 / x) * (y ^ 2 * gate omissionForce false (2 * y + 2 - x) x)) := by
    funext y
    dsimp only [thirdKernel]
    by_cases hh : x ≤ y
    · rw [if_pos hh, indicator_of_mem (show y ∈ Ici x from hh), max_eq_right hx.1]
      ring
    · rw [if_neg hh, indicator_of_notMem (show y ∉ Ici x from hh)]
  have hset : Icc (0 : ℝ) 4 ∩ Ici x = Icc x 4 := by
    ext y
    constructor
    · rintro ⟨hy, hxy⟩; exact ⟨hxy, hy.2⟩
    · intro hy; exact ⟨⟨by linarith [hx.1, hy.1], hy.2⟩, hy.1⟩
  rw [he, setIntegral_indicator measurableSet_Ici, hset, integral_const_mul]
  simp_rw [third_even_gate _ hx, intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc]
  rw [bounded_rectangle_swap (thirdInnerKernel_continuous x).measurable x 4 1 x 16
    (fun _ hy _ hu => thirdInnerKernel_bound hx hy hu), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact thirdInner_integral hx hu

theorem third_loss_ordered_integral :
    omissionLossTerm 2 = ∫ x : ℝ in 1..2, ∫ u : ℝ in 1..x, ∫ t : ℝ in 1..u, loss3Kernel t u x := by
  rw [third_loss_bounded]
  simp_rw [third_density_kernel]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
  rw [bounded_rectangle_swap thirdKernel_measurable 0 4 1 2 32
    (fun _ hy _ hx => thirdKernel_bound hy hx)]
  exact setIntegral_congr_fun measurableSet_Icc (fun _ hx => thirdKernel_integral hx)

theorem lossThree_bound {x u t : ℝ} (hx : x ∈ Icc (1 : ℝ) 2)
    (hu : u ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (1 : ℝ) 2) : |loss3Kernel t u x| ≤ 64 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hu0 : 0 < u := by linarith [hu.1]
  have ht0 : 0 < t := by linarith [ht.1]
  have hs0 : 0 ≤ x + u + 2 * t := by positivity
  have hs8 : x + u + 2 * t ≤ 8 := by linarith [hx.2, hu.2, ht.2]
  have hsx : 2 * x ≤ x + u + 2 * t := by linarith [hx.2, hu.1, ht.1]
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * x) hsx 3
  have hnum0 : 0 ≤ (x + u + 2 * t) ^ 3 - 8 * x ^ 3 := by nlinarith
  have hp8 := pow_le_pow_left₀ hs0 hs8 3
  have hnum : (x + u + 2 * t) ^ 3 - 8 * x ^ 3 ≤ 512 := by nlinarith [pow_nonneg hx0.le 3]
  have ht2 : 1 ≤ t ^ 2 := by nlinarith [ht.1]
  have hxu : (1 : ℝ) ≤ x * u := by
    simpa only [one_mul] using mul_le_mul hx.1 hu.1 (by norm_num : (0 : ℝ) ≤ 1) hx0.le
  have hprod : (1 : ℝ) ≤ x * u * t ^ 2 := by
    simpa only [one_mul] using mul_le_mul hxu ht2 (by norm_num : (0 : ℝ) ≤ 1) (mul_pos hx0 hu0).le
  have hden : 12 ≤ 12 * x * u * t ^ 2 := by nlinarith
  have hden0 : 0 < 12 * x * u * t ^ 2 := by positivity
  rw [loss3Kernel, abs_of_nonneg (div_nonneg hnum0 hden0.le)]
  apply (div_le_iff₀ hden0).mpr
  nlinarith

noncomputable def clampedThird (x u t : ℝ) : ℝ :=
  loss3Kernel (baseCutoff t) (baseCutoff u) (baseCutoff x)

theorem clampedThird_eq {x u t : ℝ} (hx : x ∈ Icc (1 : ℝ) 2)
    (hu : u ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (1 : ℝ) 2) :
    clampedThird x u t = loss3Kernel t u x := by
  simp only [clampedThird, baseCutoff_on hx.1 hx.2, baseCutoff_on hu.1 hu.2, baseCutoff_on ht.1 ht.2]

theorem clampedThird_bound (x u t : ℝ) : |clampedThird x u t| ≤ 64 :=
  lossThree_bound (baseCutoff_bounds x) (baseCutoff_bounds u) (baseCutoff_bounds t)

theorem clampedThird_continuous :
    Continuous (fun p : ℝ × ℝ × ℝ => clampedThird p.1 p.2.1 p.2.2) := by
  have hn : Continuous (fun p : ℝ × ℝ × ℝ =>
      (baseCutoff p.1 + baseCutoff p.2.1 + 2 * baseCutoff p.2.2) ^ 3 - 8 * (baseCutoff p.1) ^ 3) := by
    unfold baseCutoff
    fun_prop
  have hd : Continuous (fun p : ℝ × ℝ × ℝ =>
      12 * baseCutoff p.1 * baseCutoff p.2.1 * (baseCutoff p.2.2) ^ 2) := by
    unfold baseCutoff
    fun_prop
  have hp (a : ℝ) : 0 < baseCutoff a := zero_lt_one.trans_le (baseCutoff_bounds a).1
  exact hn.div hd (fun p => ne_of_gt
    (mul_pos (mul_pos (mul_pos (by norm_num) (hp p.1)) (hp p.2.1)) (sq_pos_of_pos (hp p.2.2))))

noncomputable def thirdLowerIntegral (p : ℝ × ℝ) : ℝ :=
  ∫ t : ℝ in 1..baseCutoff p.2, clampedThird p.1 p.2 t

noncomputable def thirdUpperIntegral (p : ℝ × ℝ) : ℝ :=
  ∫ x : ℝ in baseCutoff p.1..2, clampedThird x p.1 p.2

theorem thirdLowerIntegral_continuous : Continuous thirdLowerIntegral := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p t => clampedThird p.1 p.2 t
  have hF : Continuous F.uncurry := by
    change Continuous ((fun q : ℝ × ℝ × ℝ => clampedThird q.1 q.2.1 q.2.2) ∘
      (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)))
    exact clampedThird_continuous.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  exact continuous_variable_upper_integral F hF (fun p => baseCutoff p.2)
    (baseCutoff_continuous.comp continuous_snd)

theorem thirdUpperIntegral_continuous : Continuous thirdUpperIntegral := by
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x => clampedThird x p.1 p.2
  have hF : Continuous F.uncurry := by
    change Continuous ((fun q : ℝ × ℝ × ℝ => clampedThird q.1 q.2.1 q.2.2) ∘
      (fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.1, p.1.2)))
    exact clampedThird_continuous.comp
      (continuous_snd.prodMk (continuous_fst.fst.prodMk continuous_fst.snd))
  have h2 := continuous_variable_upper_integral F hF (fun _ => (2 : ℝ)) continuous_const
  have hc := continuous_variable_upper_integral F hF (fun p => baseCutoff p.1)
    (baseCutoff_continuous.comp continuous_fst)
  have he (p : ℝ × ℝ) : (∫ x : ℝ in 1..2, F p x) - (∫ x : ℝ in 1..baseCutoff p.1, F p x) = thirdUpperIntegral p := by
    have hf : Continuous (F p) := by
      change Continuous (F.uncurry ∘ (fun x : ℝ => (p, x)))
      exact hF.comp (continuous_const.prodMk continuous_id)
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (μ := volume) 1 (baseCutoff p.1))
      (hf.intervalIntegrable (μ := volume) (baseCutoff p.1) 2)
    change (∫ x in 1..2, F p x) - (∫ x in 1..baseCutoff p.1, F p x) = ∫ x in baseCutoff p.1..2, F p x
    linarith
  exact (h2.sub hc).congr he

theorem thirdLowerIntegral_bound (p : ℝ × ℝ) : |thirdLowerIntegral p| ≤ 64 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1) (b := baseCutoff p.2)
    (C := 64) (f := fun t => clampedThird p.1 p.2 t)
    (fun t _ => by simpa only [Real.norm_eq_abs] using clampedThird_bound p.1 p.2 t)
  have hc := baseCutoff_bounds p.2
  change |thirdLowerIntegral p| ≤ 64
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ baseCutoff p.2 - 1)] at h
  exact h.trans (by nlinarith)

theorem thirdUpperIntegral_bound (p : ℝ × ℝ) : |thirdUpperIntegral p| ≤ 64 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := baseCutoff p.1) (b := 2)
    (C := 64) (f := fun x => clampedThird x p.1 p.2)
    (fun x _ => by simpa only [Real.norm_eq_abs] using clampedThird_bound x p.1 p.2)
  have hc := baseCutoff_bounds p.1
  change |thirdUpperIntegral p| ≤ 64
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 2 - baseCutoff p.1)] at h
  exact h.trans (by nlinarith)

theorem thirdLowerIntegral_eq {x u : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) (hu : u ∈ Icc (1 : ℝ) 2) :
    thirdLowerIntegral (x, u) = ∫ t : ℝ in 1..u, loss3Kernel t u x := by
  rw [thirdLowerIntegral, baseCutoff_on hu.1 hu.2]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hu.1] at ht
  exact clampedThird_eq hx hu ⟨ht.1, ht.2.trans hu.2⟩

theorem thirdUpperIntegral_eq {u t : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) (ht : t ∈ Icc (1 : ℝ) 2) :
    thirdUpperIntegral (u, t) = ∫ x : ℝ in u..2, loss3Kernel t u x := by
  rw [thirdUpperIntegral, baseCutoff_on hu.1 hu.2]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hu.2] at hx
  exact clampedThird_eq ⟨hu.1.trans hx.1, hx.2⟩ hu ht

theorem third_inner_rectangle_swap {u : ℝ} (hu : u ∈ Icc (1 : ℝ) 2) :
    (∫ x : ℝ in u..2, ∫ t : ℝ in 1..u, loss3Kernel t u x) =
      ∫ t : ℝ in 1..u, ∫ x : ℝ in u..2, loss3Kernel t u x := by
  have hm : Measurable (fun p : ℝ × ℝ => loss3Kernel p.2 u p.1) := by unfold loss3Kernel; fun_prop
  have hb : ∀ x ∈ Icc u 2, ∀ t ∈ Icc (1 : ℝ) u, |loss3Kernel t u x| ≤ 64 := by
    intro x hx t ht
    exact lossThree_bound ⟨hu.1.trans hx.1, hx.2⟩ hu ⟨ht.1, ht.2.trans hu.2⟩
  have h := bounded_rectangle_swap hm u 2 1 u 64 hb
  simpa only [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.2,
    ← integral_Icc_eq_integral_Ioc] using h

theorem third_ordered_reversal :
    (∫ x : ℝ in 1..2, ∫ u : ℝ in 1..x, ∫ t : ℝ in 1..u, loss3Kernel t u x) = L3 := by
  calc
    _ = ∫ x : ℝ in 1..2, ∫ u : ℝ in 1..x, thirdLowerIntegral (x, u) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hx
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hx.1] at hu
      exact (thirdLowerIntegral_eq hx ⟨hu.1, hu.2.trans hx.2⟩).symm
    _ = ∫ u : ℝ in 1..2, ∫ x : ℝ in u..2, thirdLowerIntegral (x, u) :=
      ordered_triangle_swap thirdLowerIntegral_continuous.measurable (by norm_num : (0 : ℝ) ≤ 64)
        (fun _ _ _ _ => thirdLowerIntegral_bound _)
    _ = ∫ u : ℝ in 1..2, ∫ t : ℝ in 1..u, ∫ x : ℝ in u..2, loss3Kernel t u x := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      have he : (∫ x : ℝ in u..2, thirdLowerIntegral (x, u)) =
          ∫ x : ℝ in u..2, ∫ t : ℝ in 1..u, loss3Kernel t u x := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hu.2] at hx
        exact thirdLowerIntegral_eq ⟨hu.1.trans hx.1, hx.2⟩ hu
      exact he.trans (third_inner_rectangle_swap hu)
    _ = ∫ u : ℝ in 1..2, ∫ t : ℝ in 1..u, thirdUpperIntegral (u, t) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hu.1] at ht
      exact (thirdUpperIntegral_eq hu ⟨ht.1, ht.2.trans hu.2⟩).symm
    _ = ∫ t : ℝ in 1..2, ∫ u : ℝ in t..2, thirdUpperIntegral (u, t) :=
      ordered_triangle_swap thirdUpperIntegral_continuous.measurable (by norm_num : (0 : ℝ) ≤ 64)
        (fun _ _ _ _ => thirdUpperIntegral_bound _)
    _ = L3 := by
      unfold L3
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le ht.2] at hu
      exact thirdUpperIntegral_eq ⟨ht.1.trans hu.1, hu.2⟩ ht

theorem actual_third_loss_eq_L3 : omissionLossTerm 2 = L3 :=
  third_loss_ordered_integral.trans third_ordered_reversal

end ThirdLossTerm

section ScalarFreeGateAndTailMass

noncomputable def freeGate (H : Profile) (i : Bool) (r b : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..baseCutoff b, H (!i) (r - x) x / max 1 x

theorem freeGate_continuous {H : Profile} (hH : JointContinuous H) : JointContinuous (freeGate H) := by
  intro i
  let F : (ℝ × ℝ) → ℝ → ℝ := fun p x => H (!i) (p.1 - x) x / max 1 x
  have hc : Continuous (fun q : (ℝ × ℝ) × ℝ => H (!i) (q.1.1 - q.2) q.2) :=
    (hH (!i)).comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_snd)
  have hd : Continuous (fun q : (ℝ × ℝ) × ℝ => max 1 q.2) := continuous_const.max continuous_snd
  have hF : Continuous F.uncurry := hc.div hd (fun q => ne_of_gt
    ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left 1 q.2)))
  have hb : Continuous (fun p : ℝ × ℝ => baseCutoff p.2) :=
    continuous_const.max (continuous_const.min continuous_snd)
  exact continuous_variable_upper_integral F hF (fun p => baseCutoff p.2) hb

theorem freeGate_nonnegative {H : Profile} (hH : ∀ i r b, 0 ≤ H i r b) (i : Bool) (r b : ℝ) :
    0 ≤ freeGate H i r b := by
  apply intervalIntegral.integral_nonneg_of_forall (baseCutoff_bounds b).1
  intro x
  exact div_nonneg (hH (!i) (r - x) x) (zero_le_one.trans (le_max_left 1 x))

theorem gate_le_freeGate {H : Profile} (hH : JointContinuous H)
    (hpos : ∀ i r b, 0 ≤ H i r b) (i : Bool) (r b : ℝ) : gate H i r b ≤ freeGate H i r b := by
  have hc := gate_integrand_continuous hH i r
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 1 (upperCutoff i r b))
    (hc.intervalIntegrable (μ := volume) (upperCutoff i r b) (baseCutoff b))
  have hp : 0 ≤ ∫ x in upperCutoff i r b..baseCutoff b, H (!i) (r - x) x / max 1 x := by
    apply intervalIntegral.integral_nonneg_of_forall (cutoff_le_base i r b)
    intro x
    exact div_nonneg (hpos (!i) (r - x) x) (zero_le_one.trans (le_max_left 1 x))
  unfold gate freeGate
  linarith

theorem gate_mono {H G : Profile} (hH : JointContinuous H) (hG : JointContinuous G)
    (h : ∀ i r b, H i r b ≤ G i r b) (i : Bool) (r b : ℝ) : gate H i r b ≤ gate G i r b := by
  apply intervalIntegral.integral_mono_on (upperCutoff_bounds i r b).1
    ((gate_integrand_continuous hH i r).intervalIntegrable 1 _)
    ((gate_integrand_continuous hG i r).intervalIntegrable 1 _)
  intro x _
  exact div_le_div_of_nonneg_right (h (!i) (r - x) x) (zero_le_one.trans (le_max_left 1 x))

noncomputable def freeGateIterate : ℕ → Profile → Profile
  | 0, H => H
  | n + 1, H => freeGate (freeGateIterate n H)

theorem freeGateIterate_continuous {H : Profile} (hH : JointContinuous H) (n : ℕ) :
    JointContinuous (freeGateIterate n H) := by
  induction n with
  | zero => exact hH
  | succ n ih => exact freeGate_continuous ih

theorem freeGateIterate_nonnegative {H : Profile} (hH : ∀ i r b, 0 ≤ H i r b) (n : ℕ) :
    ∀ i r b, 0 ≤ freeGateIterate n H i r b := by
  induction n with
  | zero => exact hH
  | succ n ih => exact freeGate_nonnegative ih

theorem gateIterate_prefix_le {H : Profile} (hH : JointContinuous H)
    (hpos : ∀ i r b, 0 ≤ H i r b) (k n : ℕ) :
    ∀ i r b, gateIterate (k + n) H i r b ≤ freeGateIterate k (gateIterate n H) i r b := by
  induction k with
  | zero => intro i r b; simp only [zero_add, freeGateIterate, le_refl]
  | succ k ih =>
    intro i r b
    rw [show k + 1 + n = (k + n) + 1 by omega, gateIterate, freeGateIterate]
    calc
      _ ≤ gate (freeGateIterate k (gateIterate n H)) i r b :=
        gate_mono (gateIterate_continuous hH _) (freeGateIterate_continuous (gateIterate_continuous hH n) k) ih i r b
      _ ≤ _ := gate_le_freeGate (freeGateIterate_continuous (gateIterate_continuous hH n) k)
        (freeGateIterate_nonnegative (gateIterate_nonnegative hpos n) k) i r b

theorem actual_omission_prefix_le (k : ℕ) (i : Bool) (r b : ℝ) :
    gateIterate (k + 2) omissionForce i r b ≤
      freeGateIterate k (gateIterate 2 omissionForce) i r b :=
  gateIterate_prefix_le omissionForce_continuous omissionForce_nonnegative k 2 i r b

abbrev ScalarProfile := ℝ → ℝ → ℝ

def ScalarContinuous (H : ScalarProfile) : Prop :=
  Continuous (fun p : ℝ × ℝ => H p.1 p.2)

noncomputable def scalarFreeGate (H : ScalarProfile) (r b : ℝ) : ℝ :=
  ∫ x in (1 : ℝ)..baseCutoff b, H (r - x) x / max 1 x

noncomputable def scalarFreeIterate : ℕ → ScalarProfile → ScalarProfile
  | 0, H => H
  | n + 1, H => scalarFreeGate (scalarFreeIterate n H)

theorem scalarFreeGate_continuous {H : ScalarProfile} (hH : ScalarContinuous H) :
    ScalarContinuous (scalarFreeGate H) :=
  freeGate_continuous (H := fun _ => H) (fun _ => hH) false

theorem scalarFreeIterate_continuous {H : ScalarProfile} (hH : ScalarContinuous H) (n : ℕ) :
    ScalarContinuous (scalarFreeIterate n H) := by
  induction n with
  | zero => exact hH
  | succ n ih => exact scalarFreeGate_continuous ih

theorem scalarFreeIterate_nonnegative {H : ScalarProfile} (hH : ∀ r b, 0 ≤ H r b) (n : ℕ) :
    ∀ r b, 0 ≤ scalarFreeIterate n H r b := by
  induction n with
  | zero => exact hH
  | succ n ih =>
    intro r b
    apply intervalIntegral.integral_nonneg_of_forall (baseCutoff_bounds b).1
    intro x
    exact div_nonneg (ih (r - x) x) (zero_le_one.trans (le_max_left _ _))

theorem freeGate_total {H : Profile} (hH : JointContinuous H) (r b : ℝ) :
    freeGate H false r b + freeGate H true r b =
      scalarFreeGate (fun r b => H false r b + H true r b) r b := by
  have he := (gate_integrand_continuous hH false r).intervalIntegrable (μ := volume) 1 (baseCutoff b)
  have ho := (gate_integrand_continuous hH true r).intervalIntegrable (μ := volume) 1 (baseCutoff b)
  unfold freeGate scalarFreeGate
  rw [← intervalIntegral.integral_add he ho]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [Bool.not_false, Bool.not_true]
  ring

theorem freeGateIterate_total {H : Profile} (hH : JointContinuous H) (n : ℕ) (r b : ℝ) :
    freeGateIterate n H false r b + freeGateIterate n H true r b =
      scalarFreeIterate n (fun r b => H false r b + H true r b) r b := by
  induction n generalizing r b with
  | zero => rfl
  | succ n ih =>
    rw [freeGateIterate, freeGate_total (freeGateIterate_continuous hH n)]
    have he : (fun r b => freeGateIterate n H false r b + freeGateIterate n H true r b) =
        scalarFreeIterate n (fun r b => H false r b + H true r b) := by
      funext r b; exact ih r b
    rw [he]
    rfl

noncomputable def terminalBlock (r b : ℝ) : ℝ := gateIterate 2 omissionForce true r b

theorem terminalBlock_continuous : ScalarContinuous terminalBlock :=
  gateIterate_continuous omissionForce_continuous 2 true

theorem terminalBlock_nonnegative (r b : ℝ) : 0 ≤ terminalBlock r b :=
  gateIterate_nonnegative omissionForce_nonnegative 2 true r b

theorem actual_free_total (k : ℕ) (r b : ℝ) :
    freeGateIterate k (gateIterate 2 omissionForce) false r b +
      freeGateIterate k (gateIterate 2 omissionForce) true r b =
        scalarFreeIterate k terminalBlock r b := by
  rw [freeGateIterate_total (gateIterate_continuous omissionForce_continuous 2)]
  have he : (fun r b => gateIterate 2 omissionForce false r b + gateIterate 2 omissionForce true r b) = terminalBlock := by
    funext r b
    have hh := (omission_wrong_parity_zero 1).1 r b
    norm_num only [Nat.reduceMul] at hh
    rw [hh, zero_add]
    rfl
  rw [he]

noncomputable def combinedDensity (n : ℕ) (y : ℝ) : ℝ :=
  (if 1 < y then omissionDensity n false y else 0) + omissionDensity n true y

theorem actual_combined_density_le (k : ℕ) (y : ℝ) :
    combinedDensity (k + 2) y ≤ 2 * y ^ 2 * scalarFreeIterate k terminalBlock (2 * y + 2) 2 := by
  have he := actual_omission_prefix_le k false (2 * y + 2) 2
  have ho := actual_omission_prefix_le k true (2 * y + 2) 2
  have hpe := gateIterate_nonnegative omissionForce_nonnegative (k + 2) false (2 * y + 2) 2
  have hfE := freeGateIterate_nonnegative (gateIterate_nonnegative omissionForce_nonnegative 2) k false (2 * y + 2) 2
  have hbE : (if 1 < y then omissionDensity (k + 2) false y else 0) ≤
      2 * y ^ 2 * freeGateIterate k (gateIterate 2 omissionForce) false (2 * y + 2) 2 := by
    by_cases h : 1 < y
    · rw [if_pos h]
      have hh := mul_le_mul_of_nonneg_left he (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg y))
      simp only [omissionDensity, sourceWeight, Bool.false_eq_true, ↓reduceIte]
      nlinarith
    · rw [if_neg h]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg y)) hfE
  have hbO : omissionDensity (k + 2) true y ≤
      2 * y ^ 2 * freeGateIterate k (gateIterate 2 omissionForce) true (2 * y + 2) 2 := by
    simp only [omissionDensity, sourceWeight, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left ho (mul_nonneg (by norm_num) (sq_nonneg y))
  have hh := actual_free_total k (2 * y + 2) 2
  unfold combinedDensity
  nlinarith

theorem freeGate_le_one {H : Profile} (hH : JointContinuous H)
    (hupper : ∀ i r b, H i r b ≤ 1) (i : Bool) (r b : ℝ) : freeGate H i r b ≤ 1 := by
  have hc := gate_integrand_continuous hH i r
  have hi := intervalIntegral.integral_mono_on (baseCutoff_bounds b).1
    (hc.intervalIntegrable (μ := volume) 1 (baseCutoff b))
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 (baseCutoff b))
    (fun x _ => (div_le_one (by linarith [le_max_left (1 : ℝ) x] : 0 < max 1 x)).mpr
      ((hupper (!i) (r - x) x).trans (le_max_left _ _)))
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hi
  exact hi.trans (by linarith [(baseCutoff_bounds b).2])

theorem gateIterate_force_le_one (n : ℕ) (i : Bool) (r b : ℝ) : gateIterate n omissionForce i r b ≤ 1 := by
  induction n generalizing i r b with
  | zero => exact omissionForce_le_one i r b
  | succ n ih =>
    exact (gate_le_freeGate (gateIterate_continuous omissionForce_continuous n)
      (gateIterate_nonnegative omissionForce_nonnegative n) i r b).trans
      (freeGate_le_one (gateIterate_continuous omissionForce_continuous n) ih i r b)

theorem terminalBlock_le_one (r b : ℝ) : terminalBlock r b ≤ 1 := gateIterate_force_le_one 2 true r b

theorem scalarFreeIterate_le_one (n : ℕ) (r b : ℝ) : scalarFreeIterate n terminalBlock r b ≤ 1 := by
  induction n generalizing r b with
  | zero => exact terminalBlock_le_one r b
  | succ n ih =>
    exact freeGate_le_one (H := fun _ => scalarFreeIterate n terminalBlock)
      (fun _ => scalarFreeIterate_continuous terminalBlock_continuous n) (fun _ => ih) false r b

theorem terminalBlock_high {r b : ℝ} (hr : 10 ≤ r) : terminalBlock r b = 0 :=
  iterated_force_high_zero 2 true (by norm_num; exact hr)

theorem scalarFreeIterate_high (n : ℕ) {r b : ℝ} (hr : 2 * (n : ℝ) + 10 ≤ r) :
    scalarFreeIterate n terminalBlock r b = 0 := by
  induction n generalizing r b with
  | zero => exact terminalBlock_high (by simpa only [Nat.cast_zero, mul_zero, zero_add] using hr)
  | succ n ih =>
    rw [scalarFreeIterate, scalarFreeGate]
    calc
      _ = ∫ _x : ℝ in 1..baseCutoff b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (baseCutoff_bounds b).1] at hx
        have hx2 : x ≤ 2 := hx.2.trans (baseCutoff_bounds b).2
        dsimp only
        rw [ih (by push_cast at hr; linarith : 2 * (n : ℝ) + 10 ≤ r - x), zero_div]
      _ = 0 := by simp

noncomputable def scalarTailIntegrand (n : ℕ) (S b y : ℝ) : ℝ :=
  2 * y ^ 2 * scalarFreeIterate n terminalBlock (2 * y + 2 - S) b

noncomputable def scalarTailMass (n : ℕ) (S b : ℝ) : ℝ :=
  ∫ y in Ioi 0, scalarTailIntegrand n S b y

theorem scalarTailIntegrand_continuous (n : ℕ) (S b : ℝ) : Continuous (scalarTailIntegrand n S b) := by
  have hb : Continuous (fun p : ℝ × ℝ => scalarFreeIterate n terminalBlock p.1 p.2) :=
    scalarFreeIterate_continuous terminalBlock_continuous n
  have hp : Continuous (fun y : ℝ => (2 * y + 2 - S, b)) := by fun_prop
  have hc : Continuous (fun y : ℝ => scalarFreeIterate n terminalBlock (2 * y + 2 - S) b) := hb.comp hp
  exact (continuous_const.mul (continuous_id.pow 2)).mul hc

theorem scalarTailIntegrand_nonnegative (n : ℕ) (S b y : ℝ) : 0 ≤ scalarTailIntegrand n S b y :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg y))
    (scalarFreeIterate_nonnegative terminalBlock_nonnegative n (2 * y + 2 - S) b)

theorem scalarTailIntegrand_integrable (n : ℕ) (S b : ℝ) :
    IntegrableOn (scalarTailIntegrand n S b) (Ioi 0) := by
  let Y : ℝ := |S| + (n : ℝ) + 5
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hc := (scalarTailIntegrand_continuous n S b).integrableOn_Icc (μ := volume) (a := 0) (b := Y)
  have hz : IntegrableOn (scalarTailIntegrand n S b) (Ioi Y) := by
    have hzero : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi Y) := integrable_zero ℝ ℝ _
    apply hzero.congr_fun _ measurableSet_Ioi
    intro y hy
    have hyY : Y < y := hy
    have hS := le_abs_self S
    have hS0 := abs_nonneg S
    have hh : 2 * (n : ℝ) + 10 ≤ 2 * y + 2 - S := by dsimp [Y] at hyY; linarith
    simp only [scalarTailIntegrand, scalarFreeIterate_high n hh, mul_zero]
  have hu := hc.union hz
  rw [Icc_union_Ioi_eq_Ici hY] at hu
  exact hu.mono_set Ioi_subset_Ici_self

theorem evenDensity_indicator_integrable (n : ℕ) :
    IntegrableOn (fun y : ℝ => if 1 < y then omissionDensity n false y else 0) (Ioi 0) := by
  change Integrable ((Ioi (1 : ℝ)).indicator (omissionDensity n false)) (volume.restrict (Ioi 0))
  rw [integrable_indicator_iff measurableSet_Ioi]
  change Integrable (omissionDensity n false) ((volume.restrict (Ioi (0 : ℝ))).restrict (Ioi 1))
  rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
  exact omissionDensity_integrable n false

theorem combinedDensity_integrable (n : ℕ) : IntegrableOn (combinedDensity n) (Ioi 0) :=
  (evenDensity_indicator_integrable n).add (omissionDensity_integrable n true)

theorem combinedDensity_integral (n : ℕ) :
    (∫ y in Ioi 0, combinedDensity n y) = omissionLossTerm n := by
  have he : (∫ y in Ioi (0 : ℝ), if 1 < y then omissionDensity n false y else 0) =
      ∫ y in Ioi 1, omissionDensity n false y := by
    change (∫ y in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator (omissionDensity n false) y) = _
    rw [setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))]
  unfold combinedDensity
  rw [integral_add (evenDensity_indicator_integrable n) (omissionDensity_integrable n true), he]
  rfl

theorem actual_loss_le_scalarTailMass (k : ℕ) : omissionLossTerm (k + 2) ≤ scalarTailMass k 0 2 := by
  rw [← combinedDensity_integral]
  apply integral_mono_ae (combinedDensity_integrable (k + 2)) (scalarTailIntegrand_integrable k 0 2)
  exact Filter.Eventually.of_forall (fun y => by
    simpa only [scalarTailIntegrand, sub_zero] using actual_combined_density_le k y)

theorem scalarTailMass_bounded (n : ℕ) (S b Y : ℝ) (hY : 0 ≤ Y)
    (hhigh : S / 2 + (n : ℝ) + 4 ≤ Y) :
    scalarTailMass n S b = ∫ y : ℝ in 0..Y, scalarTailIntegrand n S b y := by
  have hz : (∫ y in Ioi Y, scalarTailIntegrand n S b y) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    change Y < y at hy
    have hh : 2 * (n : ℝ) + 10 ≤ 2 * y + 2 - S := by linarith
    simp only [scalarTailIntegrand, scalarFreeIterate_high n hh, mul_zero]
  have hh := intervalIntegral.integral_Ioi_sub_Ioi (scalarTailIntegrand_integrable n S b) hY
  rw [hz, sub_zero] at hh
  exact hh

theorem scalarTailMass_continuous (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => scalarTailMass n p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let Y : ℝ := |p.1| + (n : ℝ) + 5
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q y => scalarTailIntegrand n q.1 q.2 y
  have hpmap : Continuous (fun q : (ℝ × ℝ) × ℝ => (2 * q.2 + 2 - q.1.1, q.1.2)) := by fun_prop
  have hh : Continuous (fun q : (ℝ × ℝ) × ℝ => scalarFreeIterate n terminalBlock (2 * q.2 + 2 - q.1.1) q.1.2) :=
    (scalarFreeIterate_continuous terminalBlock_continuous n).comp hpmap
  have hF : Continuous F.uncurry := (continuous_const.mul (continuous_snd.pow 2)).mul hh
  have hI : Continuous (fun q : ℝ × ℝ => ∫ y in Icc (0 : ℝ) Y, F q y) :=
    continuous_parametric_integral_of_continuous hF isCompact_Icc
  apply hI.continuousAt.congr_of_eventuallyEq
  have hnear : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < p.1 + 1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith : p.1 < p.1 + 1))
  filter_upwards [hnear] with q hq
  have hp := le_abs_self p.1
  have hp0 := abs_nonneg p.1
  have hhigh : q.1 / 2 + (n : ℝ) + 4 ≤ Y := by dsimp [Y]; linarith
  rw [scalarTailMass_bounded n q.1 q.2 Y hY hhigh,
    intervalIntegral.integral_of_le hY, ← integral_Icc_eq_integral_Ioc]

theorem scalarTailMass_succ (n : ℕ) {S b : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass (n + 1) S b = ∫ x : ℝ in 1..b, scalarTailMass n (S + x) x / x := by
  let Y : ℝ := S / 2 + (n : ℝ) + 5
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  let G : ℝ × ℝ → ℝ := fun p =>
    2 * p.1 ^ 2 * scalarFreeIterate n terminalBlock (2 * p.1 + 2 - S - p.2) p.2 / max 1 p.2
  have hpmap : Continuous (fun p : ℝ × ℝ => (2 * p.1 + 2 - S - p.2, p.2)) := by fun_prop
  have hphi : Continuous (fun p : ℝ × ℝ => scalarFreeIterate n terminalBlock (2 * p.1 + 2 - S - p.2) p.2) :=
    (scalarFreeIterate_continuous terminalBlock_continuous n).comp hpmap
  have hG : Continuous G := by
    apply ((continuous_const.mul (continuous_fst.pow 2)).mul hphi).div
      (continuous_const.max continuous_snd)
    intro p
    exact ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _))
  have hbnd : ∀ y ∈ Icc (0 : ℝ) Y, ∀ x ∈ Icc (1 : ℝ) b, |G (y, x)| ≤ 2 * Y ^ 2 := by
    intro y hy x _hx
    have hp := scalarFreeIterate_nonnegative terminalBlock_nonnegative n (2 * y + 2 - S - x) x
    have hu := scalarFreeIterate_le_one n (2 * y + 2 - S - x) x
    have hn : 0 ≤ 2 * y ^ 2 * scalarFreeIterate n terminalBlock (2 * y + 2 - S - x) x := by positivity
    have hh := mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg y))
    dsimp only [G]
    rw [abs_of_nonneg (div_nonneg hn (zero_le_one.trans (le_max_left _ _)))]
    apply (div_le_self hn (le_max_left (1 : ℝ) x)).trans
    nlinarith [hy.1, hy.2]
  have hswap := bounded_rectangle_swap hG.measurable 0 Y 1 b (2 * Y ^ 2) hbnd
  have hswap' : (∫ y : ℝ in 0..Y, ∫ x : ℝ in 1..b, G (y, x)) =
      ∫ x : ℝ in 1..b, ∫ y : ℝ in 0..Y, G (y, x) := by
    simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hY,
      ← intervalIntegral.integral_of_le hb1] using hswap
  rw [scalarTailMass_bounded (n + 1) S b Y hY (by dsimp [Y]; push_cast; linarith)]
  have hleft : (∫ y : ℝ in 0..Y, scalarTailIntegrand (n + 1) S b y) =
      ∫ y : ℝ in 0..Y, ∫ x : ℝ in 1..b, G (y, x) := by
    apply intervalIntegral.integral_congr
    intro y _hy
    simp only [scalarTailIntegrand, scalarFreeIterate, scalarFreeGate, baseCutoff_on hb1 hb2,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _hx
    dsimp only [G]
    ring
  rw [hleft, hswap']
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hb1] at hx
  have hx2 : x ≤ 2 := hx.2.trans hb2
  dsimp only
  rw [scalarTailMass_bounded n (S + x) x Y hY (by dsimp [Y]; linarith), ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro y _hy
  dsimp only [G, scalarTailIntegrand]
  rw [max_eq_right hx.1]
  have he : 2 * y + 2 - S - x = 2 * y + 2 - (S + x) := by ring
  rw [he]

end ScalarFreeGateAndTailMass

section OrderedWindowAndAffineBound

noncomputable def lastWindowCoefficient (S a b c : ℝ) : ℝ :=
  ((S + a + b + 2 * c) ^ 3 - (S + 2 * a) ^ 3) / (12 * c)

theorem last_window_width {S a b c : ℝ} (ha : a ≤ 2) (hb : 1 ≤ b) (hc : 1 ≤ c) (hab : b ≤ a) :
    1 ≤ (S + a + b + 2 * c) - (S + 2 * a) ∧ (S + a + b + 2 * c) - (S + 2 * a) ≤ 2 * c := by
  constructor <;> linarith

theorem last_window_square_bound {S a b c : ℝ} (hS : 0 ≤ S)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hc1 : 1 ≤ c) (hab : b ≤ a) :
    lastWindowCoefficient S a b c ≤ (S + a + b + 2 * c) ^ 2 / 2 := by
  have hw := last_window_width (S := S) ha2 hb1 hc1 hab
  have hU : 0 ≤ S + a + b + 2 * c := by linarith
  have hV : 0 ≤ S + 2 * a := by linarith
  have hcube : (S + a + b + 2 * c) ^ 3 - (S + 2 * a) ^ 3 ≤
      3 * (S + a + b + 2 * c) ^ 2 * ((S + a + b + 2 * c) - (S + 2 * a)) := by
    have hp := mul_nonneg (sq_nonneg ((S + a + b + 2 * c) - (S + 2 * a)))
      (show 0 ≤ 2 * (S + a + b + 2 * c) + (S + 2 * a) by linarith)
    nlinarith
  have hwidth := mul_le_mul_of_nonneg_left hw.2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (sq_nonneg (S + a + b + 2 * c)))
  unfold lastWindowCoefficient
  apply (div_le_iff₀ (by linarith : 0 < 12 * c)).mpr
  nlinarith

theorem last_window_mean_bound (k : ℕ) {S a b c : ℝ}
    (hSlo : (k : ℝ) ≤ S) (hShi : S ≤ 2 * (k : ℝ)) (hSc : (k : ℝ) * c ≤ S)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 2) (hb1 : 1 ≤ b) (hba : b ≤ a)
    (hc1 : 1 ≤ c) (hcb : c ≤ b) :
    lastWindowCoefficient S a b c ≤
      (((k : ℝ) + 4) ^ 2 / 2) * (3 * (S + a + b + c) / ((k : ℝ) + 3) - 2) := by
  let m : ℝ := (k : ℝ) + 3
  let T : ℝ := S + a + b + c
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm : 0 < m := by dsimp [m]; linarith
  have hTlo : m ≤ T := by dsimp [m, T]; linarith
  have hThi : T ≤ 2 * m := by dsimp [m, T]; linarith
  have hTc : m * c ≤ T := by dsimp [m, T]; nlinarith
  have hmean1 : 1 ≤ T / m := (one_le_div hm).mpr hTlo
  have hmean2 : T / m ≤ 2 := (div_le_iff₀ hm).mpr hThi
  have hmean : (T / m) ^ 2 ≤ 3 * (T / m) - 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hmean1) (sub_nonneg.mpr hmean2)
    nlinarith
  have hA : S + a + b + 2 * c ≤ (m + 1) * (T / m) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hm).mpr
    change (S + a + b + 2 * c) * m ≤ (m + 1) * T
    dsimp [T] at hTc ⊢
    nlinarith
  have hA0 : 0 ≤ S + a + b + 2 * c := by linarith
  have hsq := mul_self_le_mul_self hA0 hA
  have hlin := mul_le_mul_of_nonneg_left hmean (sq_nonneg (m + 1))
  have hw := last_window_square_bound (hSlo.trans' hk) ha1 ha2 hb1 hc1 hba
  have hme : (k : ℝ) + 4 = m + 1 := by dsimp [m]; ring
  rw [hme]
  change lastWindowCoefficient S a b c ≤ ((m + 1) ^ 2 / 2) * (3 * T / m - 2)
  have hsq2 : (S + a + b + 2 * c) ^ 2 ≤ (m + 1) ^ 2 * (T / m) ^ 2 := by nlinarith [hsq]
  calc
    _ ≤ (S + a + b + 2 * c) ^ 2 / 2 := hw
    _ ≤ ((m + 1) ^ 2 * (T / m) ^ 2) / 2 := div_le_div_of_nonneg_right hsq2 (by norm_num)
    _ ≤ ((m + 1) ^ 2 * (3 * (T / m) - 2)) / 2 := div_le_div_of_nonneg_right hlin (by norm_num)
    _ = _ := by ring

theorem terminalBlock_mask (S y : ℝ) {b : ℝ} (_hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    terminalBlock (2 * y + 2 - S) b =
      ∫ a in Icc (1 : ℝ) b, if S / 2 + a ≤ y then
        gate omissionForce false (2 * y + 2 - S - a) a / max 1 a else 0 := by
  have hset : Ioc (1 : ℝ) (upperCutoff true (2 * y + 2 - S) b) =
      Ioc (1 : ℝ) b ∩ {a : ℝ | S / 2 + a ≤ y} := by
    ext a
    constructor
    · intro ha
      obtain ⟨ha1, _ha2, hab, hgate⟩ := (mem_upperCutoff_true (2 * y + 2 - S) b a).mp ha
      exact ⟨⟨ha1, hab⟩, by change S / 2 + a ≤ y; linarith⟩
    · rintro ⟨⟨ha1, hab⟩, hy⟩
      apply (mem_upperCutoff_true (2 * y + 2 - S) b a).mpr
      refine ⟨ha1, hab.trans hb2, hab, ?_⟩
      change S / 2 + a ≤ y at hy
      linarith
  have hm : MeasurableSet {a : ℝ | S / 2 + a ≤ y} :=
    measurableSet_le (measurable_const.add measurable_id) measurable_const
  change (∫ a : ℝ in 1..upperCutoff true (2 * y + 2 - S) b,
    gate omissionForce false (2 * y + 2 - S - a) a / max 1 a) = _
  rw [intervalIntegral.integral_of_le (upperCutoff_bounds true (2 * y + 2 - S) b).1,
    hset, ← setIntegral_indicator hm, ← integral_Icc_eq_integral_Ioc]
  rfl

noncomputable def terminalOuterIntegrand (S : ℝ) (p : ℝ × ℝ) : ℝ :=
  if S / 2 + p.2 ≤ p.1 then
    2 * p.1 ^ 2 * gate omissionForce false (2 * p.1 + 2 - S - p.2) p.2 / max 1 p.2 else 0

theorem terminalOuterIntegrand_measurable (S : ℝ) : Measurable (terminalOuterIntegrand S) := by
  have hc0 : Continuous (fun p : ℝ × ℝ => gate omissionForce false p.1 p.2) :=
    gate_continuous omissionForce_continuous false
  have hp : Continuous (fun p : ℝ × ℝ => (2 * p.1 + 2 - S - p.2, p.2)) := by fun_prop
  have hc : Continuous (fun p : ℝ × ℝ => gate omissionForce false (2 * p.1 + 2 - S - p.2) p.2) := hc0.comp hp
  exact Measurable.ite (measurableSet_le (measurable_const.add measurable_snd) measurable_fst)
    (((measurable_const.mul (measurable_fst.pow_const 2)).mul hc.measurable).div
      (measurable_const.max measurable_snd)) measurable_const

theorem terminalOuterIntegrand_bound (S a : ℝ) {y Y : ℝ} (hy0 : 0 ≤ y) (hyY : y ≤ Y) :
    |terminalOuterIntegrand S (y, a)| ≤ 2 * Y ^ 2 := by
  unfold terminalOuterIntegrand
  split_ifs
  · have hp := gate_nonnegative omissionForce_nonnegative false (2 * y + 2 - S - a) a
    have hu := gateIterate_force_le_one 1 false (2 * y + 2 - S - a) a
    change gate omissionForce false (2 * y + 2 - S - a) a ≤ 1 at hu
    have hn : 0 ≤ 2 * y ^ 2 * gate omissionForce false (2 * y + 2 - S - a) a := by positivity
    have hm := mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg y))
    rw [abs_of_nonneg (div_nonneg hn (zero_le_one.trans (le_max_left _ _)))]
    apply (div_le_self hn (le_max_left (1 : ℝ) a)).trans
    nlinarith
  · simpa only [abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Y)

theorem scalarTailMass_zero_outer {S b : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 0 S b =
      ∫ a : ℝ in 1..b, (2 / a) * (∫ y : ℝ in S / 2 + a..S / 2 + 4,
        y ^ 2 * gate omissionForce false (2 * y + 2 - S - a) a) := by
  let Y : ℝ := S / 2 + 4
  have hY : 0 ≤ Y := by dsimp [Y]; linarith
  have hl (y : ℝ) : scalarTailIntegrand 0 S b y = ∫ a in Icc (1 : ℝ) b, terminalOuterIntegrand S (y, a) := by
    change 2 * y ^ 2 * terminalBlock (2 * y + 2 - S) b = _
    rw [terminalBlock_mask S y hb1 hb2, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with a
    dsimp only [terminalOuterIntegrand]
    split_ifs <;> ring
  have hs := bounded_rectangle_swap (terminalOuterIntegrand_measurable S) 0 Y 1 b (2 * Y ^ 2)
    (fun y hy a _ha => terminalOuterIntegrand_bound S a hy.1 hy.2)
  have hr (a : ℝ) (ha : a ∈ Icc (1 : ℝ) b) :
      (∫ y in Icc (0 : ℝ) Y, terminalOuterIntegrand S (y, a)) =
        (2 / a) * (∫ y : ℝ in S / 2 + a..Y, y ^ 2 * gate omissionForce false (2 * y + 2 - S - a) a) := by
    have ha2 : a ≤ 2 := ha.2.trans hb2
    have hlo : 0 ≤ S / 2 + a := by linarith [ha.1]
    have hhi : S / 2 + a ≤ Y := by dsimp [Y]; linarith
    have hset : Icc (0 : ℝ) Y ∩ Ici (S / 2 + a) = Icc (S / 2 + a) Y := by
      ext y
      constructor
      · rintro ⟨hy, hylo⟩; exact ⟨hylo, hy.2⟩
      · intro hy; exact ⟨⟨hlo.trans hy.1, hy.2⟩, hy.1⟩
    have he : (fun y : ℝ => terminalOuterIntegrand S (y, a)) =
        (Ici (S / 2 + a)).indicator (fun y => (2 / a) * (y ^ 2 * gate omissionForce false (2 * y + 2 - S - a) a)) := by
      funext y
      unfold terminalOuterIntegrand
      by_cases h : S / 2 + a ≤ y
      · rw [if_pos h, indicator_of_mem (show y ∈ Ici (S / 2 + a) from h), max_eq_right ha.1]
        ring
      · rw [if_neg h, indicator_of_notMem (show y ∉ Ici (S / 2 + a) from h)]
    rw [he, setIntegral_indicator measurableSet_Ici, hset, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hhi]
  rw [scalarTailMass_bounded 0 S b Y hY (by dsimp [Y]; norm_num),
    intervalIntegral.integral_of_le hY, ← integral_Icc_eq_integral_Ioc]
  simp_rw [hl]
  rw [hs, intervalIntegral.integral_of_le hb1, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc hr

theorem evenGate_weighted_swap (S a l Y : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hl : 0 ≤ l) (hlY : l ≤ Y) :
    (∫ y : ℝ in l..Y, y ^ 2 * gate omissionForce false (2 * y + 2 - S - a) a) =
      ∫ u : ℝ in 1..a, (∫ y : ℝ in l..Y, y ^ 2 * omissionForce true (2 * y + 2 - S - a - u) u) / u := by
  let G : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 * omissionForce true (2 * p.1 + 2 - S - a - p.2) p.2 / max 1 p.2
  have hpmap : Continuous (fun p : ℝ × ℝ => (2 * p.1 + 2 - S - a - p.2, p.2)) := by fun_prop
  have hc : Continuous (fun p : ℝ × ℝ => omissionForce true (2 * p.1 + 2 - S - a - p.2) p.2) :=
    (omissionForce_continuous true).comp hpmap
  have hG : Continuous G := by
    apply ((continuous_fst.pow 2).mul hc).div (continuous_const.max continuous_snd)
    intro p
    exact ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _))
  have hbnd : ∀ y ∈ Icc l Y, ∀ u ∈ Icc (1 : ℝ) a, |G (y, u)| ≤ Y ^ 2 := by
    intro y hy u _hu
    have hy0 : 0 ≤ y := hl.trans hy.1
    have hp := omissionForce_nonnegative true (2 * y + 2 - S - a - u) u
    have hu := omissionForce_le_one true (2 * y + 2 - S - a - u) u
    have hn : 0 ≤ y ^ 2 * omissionForce true (2 * y + 2 - S - a - u) u := by positivity
    have hh := mul_le_mul_of_nonneg_left hu (sq_nonneg y)
    dsimp only [G]
    rw [abs_of_nonneg (div_nonneg hn (zero_le_one.trans (le_max_left _ _)))]
    apply (div_le_self hn (le_max_left (1 : ℝ) u)).trans
    nlinarith [hy.2]
  have hs := bounded_rectangle_swap hG.measurable l Y 1 a (Y ^ 2) hbnd
  have hs' : (∫ y : ℝ in l..Y, ∫ u : ℝ in 1..a, G (y, u)) =
      ∫ u : ℝ in 1..a, ∫ y : ℝ in l..Y, G (y, u) := by
    simpa only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlY,
      ← intervalIntegral.integral_of_le ha1] using hs
  have hl' : (∫ y : ℝ in l..Y, y ^ 2 * gate omissionForce false (2 * y + 2 - S - a) a) =
      ∫ y : ℝ in l..Y, ∫ u : ℝ in 1..a, G (y, u) := by
    apply intervalIntegral.integral_congr
    intro y _hy
    dsimp only
    rw [gate, show upperCutoff false (2 * y + 2 - S - a) a = a from baseCutoff_on ha1 ha2,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _hu
    simp only [G, Bool.not_false]
    ring
  rw [hl', hs']
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ha1] at hu
  dsimp only
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro y _hy
  dsimp only [G]
  rw [max_eq_right hu.1]

theorem scalarTailMass_zero_triple {S b : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 0 S b =
      ∫ a : ℝ in 1..b, ∫ u : ℝ in 1..a, ∫ c : ℝ in 1..u,
        lastWindowCoefficient S a u c / (a * u * c) := by
  rw [scalarTailMass_zero_outer hS hb1 hb2]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hb1] at ha
  have ha2 : a ≤ 2 := ha.2.trans hb2
  have hl : 0 ≤ S / 2 + a := by linarith [ha.1]
  have hlY : S / 2 + a ≤ S / 2 + 4 := by linarith
  dsimp only
  rw [evenGate_weighted_swap S a (S / 2 + a) (S / 2 + 4) ha.1 ha2 hl hlY,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ha.1] at hu
  have hu2 : u ≤ 2 := hu.2.trans ha2
  have hw := integrated_force_window (S + a + u) (S / 2 + a) (S / 2 + 4) u 0 hl hu.1 hu2
    (by linarith [hu.1]) (by linarith)
  simp only [sub_zero, zero_mul] at hw
  have hgap (y : ℝ) : 2 * y + 2 - S - a - u = 2 * y + 2 - (S + a + u) := by ring
  dsimp only
  simp_rw [hgap]
  rw [hw, ← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro c hc
  rw [uIcc_of_le hu.1] at hc
  have ha0 : a ≠ 0 := by linarith [ha.1]
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have hc0 : c ≠ 0 := by linarith [hc.1]
  dsimp only [lastWindowCoefficient]
  field_simp
  ring

noncomputable def windowKernel (S a u c : ℝ) : ℝ :=
  ((S + a + u + 2 * c) ^ 3 - (S + 2 * a) ^ 3) / (12 * max 1 a * max 1 u * (max 1 c) ^ 2)

noncomputable def windowMiddle (S a u : ℝ) : ℝ :=
  ∫ c : ℝ in 1..baseCutoff u, windowKernel S a u c

noncomputable def windowOuter (S a : ℝ) : ℝ :=
  ∫ u : ℝ in 1..baseCutoff a, windowMiddle S a u

noncomputable def windowMass (S b : ℝ) : ℝ :=
  ∫ a : ℝ in 1..baseCutoff b, windowOuter S a

theorem windowKernel_continuous (S : ℝ) :
    Continuous (fun q : (ℝ × ℝ) × ℝ => windowKernel S q.1.1 q.1.2 q.2) := by
  have hn : Continuous (fun q : (ℝ × ℝ) × ℝ => (S + q.1.1 + q.1.2 + 2 * q.2) ^ 3 - (S + 2 * q.1.1) ^ 3) := by fun_prop
  have hd : Continuous (fun q : (ℝ × ℝ) × ℝ => 12 * max 1 q.1.1 * max 1 q.1.2 * (max 1 q.2) ^ 2) := by fun_prop
  apply hn.div hd
  intro q
  have h1 : 0 < max (1 : ℝ) q.1.1 := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have h2 : 0 < max (1 : ℝ) q.1.2 := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  have h3 : 0 < max (1 : ℝ) q.2 := (by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)
  positivity

theorem windowMiddle_continuous (S : ℝ) : Continuous (fun p : ℝ × ℝ => windowMiddle S p.1 p.2) :=
  continuous_variable_upper_integral (fun p c => windowKernel S p.1 p.2 c)
    (windowKernel_continuous S) (fun p => baseCutoff p.2)
    (continuous_const.max (continuous_const.min continuous_snd))

theorem windowOuter_continuous (S : ℝ) : Continuous (windowOuter S) := by
  have hp : Continuous (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) := by fun_prop
  have hF : Continuous (fun q : (ℝ × ℝ) × ℝ => windowMiddle S q.1.1 q.2) :=
    (windowMiddle_continuous S).comp hp
  have hcap : Continuous (fun p : ℝ × ℝ => baseCutoff p.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hh : Continuous (fun p : ℝ × ℝ => ∫ u : ℝ in 1..baseCutoff p.1, windowMiddle S p.1 u) :=
    continuous_variable_upper_integral (fun p u => windowMiddle S p.1 u) hF (fun p => baseCutoff p.1) hcap
  have hmap : Continuous (fun a : ℝ => (a, (0 : ℝ))) := by fun_prop
  change Continuous (fun a : ℝ => ∫ u : ℝ in 1..baseCutoff a, windowMiddle S a u)
  simpa only [Function.comp_def] using! hh.comp hmap

theorem windowKernel_literal {S a u c : ℝ} (ha : 1 ≤ a) (hu : 1 ≤ u) (hc : 1 ≤ c) :
    windowKernel S a u c = lastWindowCoefficient S a u c / (a * u * c) := by
  rw [windowKernel, max_eq_right ha, max_eq_right hu, max_eq_right hc, lastWindowCoefficient]
  ring

theorem scalarTailMass_zero_eq_windowMass {S b : ℝ} (hS : 0 ≤ S) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 0 S b = windowMass S b := by
  rw [scalarTailMass_zero_triple hS hb1 hb2, windowMass, baseCutoff_on hb1 hb2]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hb1] at ha
  dsimp only
  rw [windowOuter, baseCutoff_on ha.1 (ha.2.trans hb2)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ha.1] at hu
  dsimp only
  rw [windowMiddle, baseCutoff_on hu.1 (hu.2.trans (ha.2.trans hb2))]
  apply intervalIntegral.integral_congr
  intro c hc
  rw [uIcc_of_le hu.1] at hc
  exact (windowKernel_literal ha.1 hu.1 hc.1).symm

noncomputable def orderedMass : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, b => ∫ x in (1 : ℝ)..baseCutoff b, orderedMass n x / max 1 x

theorem orderedMass_continuous (n : ℕ) : Continuous (orderedMass n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun x : ℝ => orderedMass n x / max 1 x) :=
      ih.div (continuous_const.max continuous_id)
        (fun x => ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)))
    exact (intervalIntegral.differentiable_integral_of_continuous hc).continuous.comp
      (continuous_const.max (continuous_const.min continuous_id))

theorem log_power_primitive (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ))
      ((Real.log x) ^ n / ((n.factorial : ℝ) * x)) x := by
  have hh := ((Real.hasDerivAt_log hx.ne').pow (n + 1)).div_const ((n + 1).factorial : ℝ)
  convert! hh using 1
  simp only [Nat.add_sub_cancel_right, Nat.factorial_succ, Nat.cast_mul]
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem orderedMass_eq (n : ℕ) {b : ℝ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    orderedMass n b = (Real.log b) ^ n / (n.factorial : ℝ) := by
  induction n generalizing b with
  | zero => norm_num [orderedMass]
  | succ n ih =>
    rw [orderedMass, baseCutoff_on hb1 hb2]
    have he : (∫ x in (1 : ℝ)..b, orderedMass n x / max 1 x) =
        ∫ x in (1 : ℝ)..b, (Real.log x) ^ n / ((n.factorial : ℝ) * x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb1] at hx
      dsimp only
      rw [ih hx.1 (hx.2.trans hb2), max_eq_right hx.1]
      ring
    rw [he]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hc : ContinuousOn (fun x : ℝ => (Real.log x) ^ n / ((n.factorial : ℝ) * x)) (uIcc 1 b) := by
      rw [uIcc_of_le hb1]
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp_all)
    have hd : ∀ x ∈ uIcc (1 : ℝ) b, HasDerivAt
        (fun x : ℝ => (Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ))
        ((Real.log x) ^ n / ((n.factorial : ℝ) * x)) x := by
      intro x hx
      rw [uIcc_of_le hb1] at hx
      exact log_power_primitive n (by linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume))]
    simp

noncomputable def orderedFirstMoment : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, b => ∫ x in (1 : ℝ)..baseCutoff b,
      (x * orderedMass n x + orderedFirstMoment n x) / max 1 x

theorem orderedFirstMoment_continuous (n : ℕ) : Continuous (orderedFirstMoment n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous (fun x : ℝ => (x * orderedMass n x + orderedFirstMoment n x) / max 1 x) :=
      ((continuous_id.mul (orderedMass_continuous n)).add ih).div
        (continuous_const.max continuous_id)
        (fun x => ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)))
    exact (intervalIntegral.differentiable_integral_of_continuous hc).continuous.comp
      (continuous_const.max (continuous_const.min continuous_id))

theorem first_moment_primitive (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => (x - 1) * ((Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ)))
      ((Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ) + (x - 1) * ((Real.log x) ^ n / (n.factorial : ℝ)) / x) x := by
  have hh := ((hasDerivAt_id x).sub_const 1).mul (log_power_primitive n hx)
  convert! hh using 1
  simp only [id_eq, one_mul]
  ring

theorem orderedFirstMoment_eq (n : ℕ) {b : ℝ} (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    orderedFirstMoment (n + 1) b = (b - 1) * ((Real.log b) ^ n / (n.factorial : ℝ)) := by
  induction n generalizing b with
  | zero =>
    rw [orderedFirstMoment, baseCutoff_on hb1 hb2]
    have he : (∫ x in (1 : ℝ)..b, (x * orderedMass 0 x + orderedFirstMoment 0 x) / max 1 x) =
        ∫ _x in (1 : ℝ)..b, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb1] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      simp [orderedMass, orderedFirstMoment, max_eq_right hx.1, hx0]
    rw [he]
    simp
  | succ n ih =>
    rw [orderedFirstMoment, baseCutoff_on hb1 hb2]
    have he : (∫ x in (1 : ℝ)..b, (x * orderedMass (n + 1) x + orderedFirstMoment (n + 1) x) / max 1 x) =
        ∫ x in (1 : ℝ)..b, ((Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ) +
          (x - 1) * ((Real.log x) ^ n / (n.factorial : ℝ)) / x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hb1] at hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      dsimp only
      rw [orderedMass_eq (n + 1) hx.1 (hx.2.trans hb2), ih hx.1 (hx.2.trans hb2), max_eq_right hx.1]
      field_simp
    rw [he]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    have hn1 : ((n + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have hc : ContinuousOn (fun x : ℝ => (Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ) +
        (x - 1) * ((Real.log x) ^ n / (n.factorial : ℝ)) / x) (uIcc 1 b) := by
      rw [uIcc_of_le hb1]
      intro x hx
      have hx0 : x ≠ 0 := by linarith [hx.1]
      apply ContinuousAt.continuousWithinAt
      fun_prop (disch := simp_all)
    have hd : ∀ x ∈ uIcc (1 : ℝ) b, HasDerivAt
        (fun x : ℝ => (x - 1) * ((Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ)))
        ((Real.log x) ^ (n + 1) / ((n + 1).factorial : ℝ) +
          (x - 1) * ((Real.log x) ^ n / (n.factorial : ℝ)) / x) x := by
      intro x hx
      rw [uIcc_of_le hb1] at hx
      exact first_moment_primitive n (by linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume))]
    simp

noncomputable def orderedAffine (m : ℝ) (n : ℕ) (S b : ℝ) : ℝ :=
  (3 * S / m - 2) * orderedMass n b + (3 / m) * orderedFirstMoment n b

theorem orderedAffine_continuous (m : ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ => orderedAffine m n p.1 p.2) := by
  have hM : Continuous (fun p : ℝ × ℝ => orderedMass n p.2) := (orderedMass_continuous n).comp continuous_snd
  have hF : Continuous (fun p : ℝ × ℝ => orderedFirstMoment n p.2) :=
    (orderedFirstMoment_continuous n).comp continuous_snd
  exact (((continuous_const.mul continuous_fst).div_const m).sub continuous_const |>.mul hM).add
    (continuous_const.mul hF)

theorem orderedAffine_shift_continuous (m : ℝ) (n : ℕ) (S : ℝ) :
    Continuous (fun x : ℝ => orderedAffine m n (S + x) x) := by
  have hp : Continuous (fun x : ℝ => (S + x, x)) := by fun_prop
  exact (orderedAffine_continuous m n).comp hp

theorem orderedAffine_shift_div_continuous (m : ℝ) (n : ℕ) (S : ℝ) :
    Continuous (fun x : ℝ => orderedAffine m n (S + x) x / max 1 x) :=
  (orderedAffine_shift_continuous m n S).div (continuous_const.max continuous_id)
    (fun x => ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)))

theorem orderedAffine_zero (m S b : ℝ) : orderedAffine m 0 S b = 3 * S / m - 2 := by
  simp [orderedAffine, orderedMass, orderedFirstMoment]

theorem orderedAffine_succ (m : ℝ) (n : ℕ) (S b : ℝ) :
    orderedAffine m (n + 1) S b =
      ∫ x : ℝ in 1..baseCutoff b, orderedAffine m n (S + x) x / max 1 x := by
  have hd : ∀ x : ℝ, max 1 x ≠ 0 := fun x => ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _))
  have hM : Continuous (fun x : ℝ => orderedMass n x / max 1 x) :=
    (orderedMass_continuous n).div (continuous_const.max continuous_id) hd
  have hF : Continuous (fun x : ℝ => (x * orderedMass n x + orderedFirstMoment n x) / max 1 x) :=
    ((continuous_id.mul (orderedMass_continuous n)).add (orderedFirstMoment_continuous n)).div
      (continuous_const.max continuous_id) hd
  change (3 * S / m - 2) * (∫ x : ℝ in 1..baseCutoff b, orderedMass n x / max 1 x) +
    (3 / m) * (∫ x : ℝ in 1..baseCutoff b, (x * orderedMass n x + orderedFirstMoment n x) / max 1 x) = _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add
      ((hM.const_mul (3 * S / m - 2)).intervalIntegrable (μ := volume) 1 _)
      ((hF.const_mul (3 / m)).intervalIntegrable (μ := volume) 1 _)]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [orderedAffine]
  ring

theorem orderedAffine_at_two (n : ℕ) :
    orderedAffine ((n + 1 : ℕ) : ℝ) (n + 1) 0 2 =
      (3 / Real.log 2 - 2) * (Real.log 2) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [orderedAffine, orderedMass_eq (n + 1) (by norm_num) le_rfl,
    orderedFirstMoment_eq n (by norm_num) le_rfl]
  norm_num only [mul_zero, zero_div, zero_sub, sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, one_mul]
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp
  ring

theorem terminal_mass_affine_bound (k : ℕ) {S b : ℝ}
    (hSlo : (k : ℝ) ≤ S) (hShi : S ≤ 2 * (k : ℝ)) (hSb : (k : ℝ) * b ≤ S)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass 0 S b ≤ (((k : ℝ) + 4) ^ 2 / 2) * orderedAffine ((k : ℝ) + 3) 3 S b := by
  let m : ℝ := (k : ℝ) + 3
  let C : ℝ := ((k : ℝ) + 4) ^ 2 / 2
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hS : 0 ≤ S := hk.trans hSlo
  have hmiddle : ∀ a ∈ Icc (1 : ℝ) b, ∀ u ∈ Icc (1 : ℝ) a,
      windowMiddle S a u ≤ C / (a * u) * orderedAffine m 1 (S + a + u) u := by
    intro a ha u hu
    have ha2 : a ≤ 2 := ha.2.trans hb2
    have hu2 : u ≤ 2 := hu.2.trans ha2
    have ha0 : 0 < a := by linarith [ha.1]
    have hu0 : 0 < u := by linarith [hu.1]
    have hpmap : Continuous (fun c : ℝ => ((a, u), c)) := by fun_prop
    have hlower : Continuous (windowKernel S a u) := by
      simpa only [Function.comp_def] using! (windowKernel_continuous S).comp hpmap
    have hupper := (orderedAffine_shift_div_continuous m 0 (S + a + u)).const_mul (C / (a * u))
    have hh := intervalIntegral.integral_mono_on hu.1
      (hlower.intervalIntegrable (μ := volume) 1 u) (hupper.intervalIntegrable (μ := volume) 1 u) (fun c hc => by
        have hc0 : 0 < c := by linarith [hc.1]
        have hcb : c ≤ b := hc.2.trans (hu.2.trans ha.2)
        have hSc : (k : ℝ) * c ≤ S := (mul_le_mul_of_nonneg_left hcb hk).trans hSb
        have hw := last_window_mean_bound k hSlo hShi hSc ha.1 ha2 hu.1 hu.2 hc.1 hc.2
        rw [windowKernel_literal ha.1 hu.1 hc.1]
        change lastWindowCoefficient S a u c / (a * u * c) ≤ C / (a * u) * (orderedAffine m 0 (S + a + u + c) c / max 1 c)
        rw [orderedAffine_zero, max_eq_right hc.1]
        have hd := div_le_div_of_nonneg_right hw (show 0 ≤ a * u * c by positivity)
        convert! hd using 1; dsimp [C, m]; ring)
    unfold windowMiddle
    rw [baseCutoff_on hu.1 hu2]
    apply hh.trans_eq
    rw [intervalIntegral.integral_const_mul, orderedAffine_succ m 0 (S + a + u) u, baseCutoff_on hu.1 hu2]
  have houter : ∀ a ∈ Icc (1 : ℝ) b, windowOuter S a ≤ C / a * orderedAffine m 2 (S + a) a := by
    intro a ha
    have ha2 : a ≤ 2 := ha.2.trans hb2
    have hpmap : Continuous (fun u : ℝ => (a, u)) := by fun_prop
    have hlower : Continuous (windowMiddle S a) := by
      simpa only [Function.comp_def] using! (windowMiddle_continuous S).comp hpmap
    have hupper := (orderedAffine_shift_div_continuous m 1 (S + a)).const_mul (C / a)
    have hh := intervalIntegral.integral_mono_on ha.1
      (hlower.intervalIntegrable (μ := volume) 1 a) (hupper.intervalIntegrable (μ := volume) 1 a) (fun u hu => by
        have hw := hmiddle a ha u hu
        change windowMiddle S a u ≤ C / a * (orderedAffine m 1 (S + a + u) u / max 1 u)
        rw [max_eq_right hu.1]
        convert! hw using 1; ring)
    unfold windowOuter
    rw [baseCutoff_on ha.1 ha2]
    apply hh.trans_eq
    rw [intervalIntegral.integral_const_mul, orderedAffine_succ m 1 (S + a) a, baseCutoff_on ha.1 ha2]
  rw [scalarTailMass_zero_eq_windowMass hS hb1 hb2, windowMass, baseCutoff_on hb1 hb2]
  have hupper := (orderedAffine_shift_div_continuous m 2 S).const_mul C
  have hh := intervalIntegral.integral_mono_on hb1
    ((windowOuter_continuous S).intervalIntegrable (μ := volume) 1 b)
    (hupper.intervalIntegrable (μ := volume) 1 b) (fun a ha => by
      have hw := houter a ha
      change windowOuter S a ≤ C * (orderedAffine m 2 (S + a) a / max 1 a)
      rw [max_eq_right ha.1]
      convert! hw using 1; ring)
  apply hh.trans_eq
  rw [intervalIntegral.integral_const_mul, orderedAffine_succ m 2 S b, baseCutoff_on hb1 hb2]

theorem scalarTailMass_affine_bound (n k : ℕ) {S b : ℝ}
    (hSlo : (k : ℝ) ≤ S) (hShi : S ≤ 2 * (k : ℝ)) (hSb : (k : ℝ) * b ≤ S)
    (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    scalarTailMass n S b ≤ (((k : ℝ) + (n : ℝ) + 4) ^ 2 / 2) *
      orderedAffine ((k : ℝ) + (n : ℝ) + 3) (n + 3) S b := by
  induction n generalizing k S b with
  | zero =>
    simpa only [Nat.cast_zero, add_zero, Nat.zero_add] using terminal_mass_affine_bound k hSlo hShi hSb hb1 hb2
  | succ n ih =>
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hS : 0 ≤ S := hk.trans hSlo
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (k : ℝ) + ((n : ℝ) + 1) + 4 = (k : ℝ) + (n : ℝ) + 5 by ring,
      show (k : ℝ) + ((n : ℝ) + 1) + 3 = (k : ℝ) + (n : ℝ) + 4 by ring,
      show (n + 1) + 3 = (n + 3) + 1 by omega]
    let m : ℝ := (k : ℝ) + (n : ℝ) + 4
    let C : ℝ := ((k : ℝ) + (n : ℝ) + 5) ^ 2 / 2
    change scalarTailMass (n + 1) S b ≤ C * orderedAffine m ((n + 3) + 1) S b
    rw [scalarTailMass_succ n hS hb1 hb2, orderedAffine_succ, baseCutoff_on hb1 hb2,
      ← intervalIntegral.integral_const_mul]
    have hpmap : Continuous (fun x : ℝ => (S + x, x)) := by fun_prop
    have hc : Continuous (fun x : ℝ => scalarTailMass n (S + x) x / max 1 x) :=
      ((scalarTailMass_continuous n).comp hpmap).div (continuous_const.max continuous_id)
        (fun x => ne_of_gt ((by norm_num : (0 : ℝ) < 1).trans_le (le_max_left _ _)))
    have hlow : IntervalIntegrable (fun x : ℝ => scalarTailMass n (S + x) x / x) volume 1 b := by
      apply (hc.intervalIntegrable (μ := volume) 1 b).congr_uIoo
      intro x hx
      rw [uIoo_of_le hb1] at hx
      simp only [max_eq_right hx.1.le]
    have hupper := (orderedAffine_shift_div_continuous m (n + 3) S).const_mul C
    apply intervalIntegral.integral_mono_on hb1 hlow (hupper.intervalIntegrable (μ := volume) 1 b)
    intro x hx
    have hx2 : x ≤ 2 := hx.2.trans hb2
    have hlo : ((k + 1 : ℕ) : ℝ) ≤ S + x := by push_cast; linarith [hx.1]
    have hhi : S + x ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have horder : ((k + 1 : ℕ) : ℝ) * x ≤ S + x := by
      have hh := mul_le_mul_of_nonneg_left hx.2 hk
      push_cast
      nlinarith
    have hh := ih (k + 1) hlo hhi horder hx.1 hx2
    have hm : ((k + 1 : ℕ) : ℝ) + (n : ℝ) + 3 = m := by dsimp [m]; push_cast; ring
    have hC : (((k + 1 : ℕ) : ℝ) + (n : ℝ) + 4) ^ 2 / 2 = C := by dsimp [C]; push_cast; ring
    rw [hm, hC] at hh
    rw [max_eq_right hx.1]
    have hd := div_le_div_of_nonneg_right hh (show 0 ≤ x by linarith [hx.1])
    convert! hd using 1; ring

end OrderedWindowAndAffineBound

section ExponentialTailAndAssembly

noncomputable def expTerm (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)
noncomputable def firstExpTerm (x : ℝ) (n : ℕ) : ℝ := (n : ℝ) * expTerm x n
noncomputable def secondExpTerm (x : ℝ) (n : ℕ) : ℝ := (n : ℝ) * ((n : ℝ) - 1) * expTerm x n
noncomputable def weightedExpTerm (x : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 2 * expTerm x n

theorem expTerm_hasSum (x : ℝ) : HasSum (expTerm x) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using! NormedSpace.expSeries_div_hasSum_exp x

theorem firstExpTerm_succ (x : ℝ) (n : ℕ) : firstExpTerm x (n + 1) = x * expTerm x n := by
  unfold firstExpTerm expTerm
  rw [Nat.factorial_succ, pow_succ, Nat.cast_mul]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

theorem secondExpTerm_add_two (x : ℝ) (n : ℕ) : secondExpTerm x (n + 2) = x ^ 2 * expTerm x n := by
  unfold secondExpTerm expTerm
  rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
  push_cast
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem firstExpTerm_hasSum (x : ℝ) : HasSum (firstExpTerm x) (x * Real.exp x) := by
  apply (hasSum_nat_add_iff' 1).mp
  have hh := (expTerm_hasSum x).mul_left x
  simp_rw [firstExpTerm_succ]
  simpa only [Finset.sum_range_one, firstExpTerm, Nat.cast_zero, zero_mul, sub_zero] using! hh

theorem secondExpTerm_hasSum (x : ℝ) : HasSum (secondExpTerm x) (x ^ 2 * Real.exp x) := by
  apply (hasSum_nat_add_iff' 2).mp
  have hh := (expTerm_hasSum x).mul_left (x ^ 2)
  simp_rw [secondExpTerm_add_two]
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_empty,
    secondExpTerm, Nat.cast_zero, Nat.cast_one, zero_mul, sub_self, mul_zero, add_zero, sub_zero] using! hh

theorem weightedExpTerm_hasSum (x : ℝ) :
    HasSum (weightedExpTerm x) ((x ^ 2 + 3 * x + 1) * Real.exp x) := by
  have hh := ((secondExpTerm_hasSum x).add ((firstExpTerm_hasSum x).mul_left 3)).add (expTerm_hasSum x)
  convert! hh using 1
  · funext n
    unfold weightedExpTerm secondExpTerm firstExpTerm
    ring
  · ring

theorem weighted_log_two_tail_summable :
    Summable (fun n : ℕ => weightedExpTerm (Real.log 2) (n + 4)) :=
  ((hasSum_nat_add_iff' 4).mpr (weightedExpTerm_hasSum (Real.log 2))).summable

theorem actual_omission_factorial_bound (n : ℕ) :
    omissionLossTerm (n + 3) ≤
      (1 : ℝ) / 2 * (3 / Real.log 2 - 2) * weightedExpTerm (Real.log 2) (n + 4) := by
  have hh := scalarTailMass_affine_bound (n + 1) 0 (S := 0) (b := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  norm_num only [Nat.cast_zero, zero_add] at hh
  have hm : ((n + 1 : ℕ) : ℝ) + 3 = ((n + 4 : ℕ) : ℝ) := by push_cast; ring
  rw [hm, show (n + 1) + 3 = n + 4 by omega, show n + 4 = (n + 3) + 1 by omega, orderedAffine_at_two] at hh
  have hc := (actual_loss_le_scalarTailMass (n + 1)).trans hh
  have he : (n + 1) + 2 = n + 3 := by omega
  rw [he] at hc
  convert! hc using 1
  unfold weightedExpTerm expTerm
  push_cast
  ring

theorem omissionLossTerm_summable_and_bound :
    Summable omissionLossTerm ∧
      (∑' n, omissionLossTerm n) ≤
        1 + L2 + L3 + (1 / 2 : ℝ) * (3 / Real.log 2 - 2) *
          (∑' n, weightedExpTerm (Real.log 2) (n + 4)) := by
  have hmaj : Summable (fun n : ℕ =>
      (1 : ℝ) / 2 * (3 / Real.log 2 - 2) * weightedExpTerm (Real.log 2) (n + 4)) :=
    weighted_log_two_tail_summable.mul_left _
  have htail : Summable (fun n : ℕ => omissionLossTerm (n + 3)) :=
    Summable.of_nonneg_of_le (fun n => omissionLossTerm_nonnegative (n + 3))
      actual_omission_factorial_bound hmaj
  have hsum : Summable omissionLossTerm := (summable_nat_add_iff 3).mp htail
  refine ⟨hsum, ?_⟩
  have hsplit : (∑ n ∈ Finset.range 3, omissionLossTerm n) + (∑' n, omissionLossTerm (n + 3)) =
      ∑' n, omissionLossTerm n := hsum.sum_add_tsum_nat_add 3
  have hfirst3 : (∑ n ∈ Finset.range 3, omissionLossTerm n) = 1 + L2 + L3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      actual_first_loss_eq_one, actual_second_loss_eq_L2, actual_third_loss_eq_L3]
  have htail_le : (∑' n, omissionLossTerm (n + 3)) ≤
      (1 / 2 : ℝ) * (3 / Real.log 2 - 2) * (∑' n, weightedExpTerm (Real.log 2) (n + 4)) := by
    have h := htail.tsum_le_tsum actual_omission_factorial_bound hmaj
    simpa only [tsum_mul_left] using h
  linarith

end ExponentialTailAndAssembly

end ErdosOmissionH3

namespace ErdosOmissionH3
open Set Filter MeasureTheory
open scoped Topology
theorem gate_add {H G : Profile} (hH : JointContinuous H) (hG : JointContinuous G)
    (i : Bool) (r b : ℝ) :
    gate (fun j s t => H j s t+G j s t) i r b=gate H i r b+gate G i r b := by
  simp only [gate,add_div]
  exact intervalIntegral.integral_add
    ((gate_integrand_continuous hH i r).intervalIntegrable 1 _) ((gate_integrand_continuous hG i r).intervalIntegrable 1 _)

theorem gate_mul (c : ℝ) (H : Profile) (i : Bool) (r b : ℝ) :
    gate (fun j s t => c*H j s t) i r b=c*gate H i r b := by
  simp only [gate,mul_div_assoc,intervalIntegral.integral_const_mul]

theorem gate_sum (N : ℕ) (H : ℕ → Profile) (hH : ∀ n,JointContinuous (H n))
    (i : Bool) (r b : ℝ) :
    gate (fun j s t => ∑ n ∈ Finset.range N,H n j s t) i r b=
      ∑ n ∈ Finset.range N,gate (H n) i r b := by
  simp only [gate,Finset.sum_div]
  exact intervalIntegral.integral_finsetSum (fun n _ => (gate_integrand_continuous (hH n) i r).intervalIntegrable 1 _)

theorem gate_odd_small (H : Profile) {r b : ℝ} (hr : r ≤ 4) : gate H true r b=0 := by
  rw [gate,upperCutoff_odd_small hr,intervalIntegral.integral_same]

theorem gateIterate_depth_zero (H : Profile) (n : ℕ) (i : Bool) {r b : ℝ}
    (hr : r ≤ (n:ℝ)+1) : gateIterate (n+2) H i r b=0 := by
  induction n generalizing i r b with
  | zero =>
    cases i with
    | true => exact gate_odd_small (gateIterate 1 H) (by norm_num at hr; linarith)
    | false =>
      change (∫ x in (1:ℝ)..upperCutoff false r b,gate H true (r-x) x/(max 1 x))=0
      calc
        _ = ∫ _x in (1:ℝ)..upperCutoff false r b,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (upperCutoff_bounds false r b).1] at hx
          dsimp only
          rw [gate_odd_small H (by norm_num at hr; linarith [hx.1]),zero_div]
        _ = 0 := by simp
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,gateIterate,gate]
    calc
      _ = ∫ _x in (1:ℝ)..upperCutoff i r b,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
        dsimp only
        have hchild : r-x ≤ (n:ℝ)+1 := by push_cast at hr; linarith [hx.1]
        rw [ih (!i) hchild,zero_div]
      _ = 0 := by simp

theorem gateIterate_zero_of_index (H : Profile) {N : ℕ} (hN : 2 ≤ N) (i : Bool)
    {r b : ℝ} (hr : r ≤ (N:ℝ)-1) : gateIterate N H i r b=0 := by
  have he : N=(N-2)+2 := by omega
  rw [he]
  apply gateIterate_depth_zero
  have hc : ((N-2:ℕ):ℝ)=(N:ℝ)-2 := by rw [Nat.cast_sub hN]; norm_num
  linarith

theorem gateIterate_add {H G : Profile} (hH : JointContinuous H) (hG : JointContinuous G)
    (n : ℕ) (i : Bool) (r b : ℝ) :
    gateIterate n (fun j s t => H j s t+G j s t) i r b=
      gateIterate n H i r b+gateIterate n G i r b := by
  induction n generalizing i r b with
  | zero => rfl
  | succ n ih =>
    have he : gateIterate n (fun j s t => H j s t+G j s t)=
        (fun j s t => gateIterate n H j s t+gateIterate n G j s t) := by funext j s t; exact ih j s t
    rw [gateIterate,he]
    exact gate_add (gateIterate_continuous hH n) (gateIterate_continuous hG n) i r b

theorem gateIterate_gate (n : ℕ) (H : Profile) : gateIterate n (gate H)=gateIterate (n+1) H := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [gateIterate,ih]

theorem finite_forcing_expansion {H F : Profile} (hH : JointContinuous H) (hF : JointContinuous F)
    (heq : ∀ i r b,H i r b=F i r b+gate H i r b) (N : ℕ) (i : Bool) (r b : ℝ) :
    H i r b=(∑ n ∈ Finset.range N,gateIterate n F i r b)+gateIterate N H i r b := by
  have hf : H=(fun j s t => F j s t+gate H j s t) := by funext j s t; exact heq j s t
  have hs (n : ℕ) : gateIterate n H i r b=gateIterate n F i r b+gateIterate (n+1) H i r b := by
    calc
      _ = gateIterate n (fun j s t => F j s t+gate H j s t) i r b := congrArg (fun G => gateIterate n G i r b) hf
      _ = gateIterate n F i r b+gateIterate n (gate H) i r b := gateIterate_add hF (gate_continuous hH) n i r b
      _ = _ := by rw [gateIterate_gate]
  induction N with
  | zero => simp only [Finset.range_zero,Finset.sum_empty,zero_add,gateIterate]
  | succ n ih =>
    rw [Finset.sum_range_succ,add_assoc,← hs n]
    exact ih


noncomputable def boundaryTerm (n : ℕ) : Profile := gateIterate n (fun _ _ _ => 1)
theorem boundaryTerm_continuous (n : ℕ) : JointContinuous (boundaryTerm n) :=
  gateIterate_continuous (fun _ => continuous_const) n
theorem boundaryTerm_depth_zero (n : ℕ) (i : Bool) {r b : ℝ} (hr : r ≤ (n:ℝ)+1) :
  boundaryTerm (n+2) i r b=0 := gateIterate_depth_zero _ n i hr
noncomputable def truncatedReference (N : ℕ) (i : Bool) (r b : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,(-1:ℝ)^n*boundaryTerm n i r b

theorem boundaryTerm_zero_of_index (n : ℕ) (hn : 2 ≤ n) (i : Bool) {r b : ℝ}
    (hr : r ≤ (n:ℝ)-1) : boundaryTerm n i r b=0 := by
  have he : n=(n-2)+2 := by omega
  rw [he]
  apply boundaryTerm_depth_zero
  have hc : ((n-2:ℕ):ℝ)=(n:ℝ)-2 := by rw [Nat.cast_sub hn]; norm_num
  linarith

theorem truncatedReference_stable {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (i : Bool) {r b : ℝ} (hr : r ≤ (N:ℝ)-1) :
    truncatedReference N i r b=truncatedReference M i r b := by
  unfold truncatedReference
  apply Finset.sum_subset (Finset.range_mono hNM)
  intro n _hnM hnN
  have hNn : N ≤ n := le_of_not_gt (by simpa only [Finset.mem_range] using hnN)
  have hrn : r ≤ (n:ℝ)-1 := hr.trans (sub_le_sub_right (by exact_mod_cast hNn) 1)
  rw [boundaryTerm_zero_of_index n (hN.trans hNn) i hrn,mul_zero]

noncomputable def referenceDepth (r : ℝ) : ℕ := ⌈max r 0⌉₊+3

theorem referenceDepth_bounds (r : ℝ) : 2 ≤ referenceDepth r ∧ r ≤ (referenceDepth r : ℝ)-1 := by
  have h := Nat.le_ceil (max r 0)
  have hr : r ≤ max r 0 := le_max_left _ _
  unfold referenceDepth
  constructor
  · omega
  · push_cast
    linarith

noncomputable def boundaryReference (i : Bool) (r b : ℝ) : ℝ :=
  truncatedReference (referenceDepth r) i r b

theorem boundaryReference_eq_truncated (N : ℕ) (hN : 2 ≤ N) (i : Bool)
    {r b : ℝ} (hr : r ≤ (N:ℝ)-1) : boundaryReference i r b=truncatedReference N i r b := by
  unfold boundaryReference
  rcases le_total (referenceDepth r) N with h | h
  · exact truncatedReference_stable (referenceDepth_bounds r).1 h i (referenceDepth_bounds r).2
  · exact (truncatedReference_stable hN h i hr).symm

theorem truncatedReference_continuous (N : ℕ) (i : Bool) :
    Continuous (fun p : ℝ×ℝ => truncatedReference N i p.1 p.2) := by
  apply continuous_finsetSum
  intro n _hn
  exact continuous_const.mul (boundaryTerm_continuous n i)

theorem boundaryReference_continuous (i : Bool) :
    Continuous (fun p : ℝ×ℝ => boundaryReference i p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let N := referenceDepth (p.1+1)
  have hc := (truncatedReference_continuous N i).continuousAt (x:=p)
  apply hc.congr_of_eventuallyEq
  have he : ∀ᶠ q : ℝ×ℝ in 𝓝 p,q.1 < p.1+1 :=
    continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by linarith : p.1 < p.1+1))
  filter_upwards [he] with q hq
  exact boundaryReference_eq_truncated N (referenceDepth_bounds (p.1+1)).1 i
    (hq.le.trans (referenceDepth_bounds (p.1+1)).2)

theorem gate_truncatedReference (N : ℕ) (i : Bool) (r b : ℝ) :
    gate (truncatedReference N) i r b=
      ∑ n ∈ Finset.range N,(-1:ℝ)^n*boundaryTerm (n+1) i r b := by
  change gate (fun j s t => ∑ n ∈ Finset.range N,(-1:ℝ)^n*boundaryTerm n j s t) i r b=_
  rw [gate_sum N (fun n j s t => (-1:ℝ)^n*boundaryTerm n j s t)
    (fun n j => continuous_const.mul (boundaryTerm_continuous n j))]
  apply Finset.sum_congr rfl
  intro n _hn
  rw [gate_mul]
  rfl

theorem truncatedReference_recurrence (N : ℕ) (i : Bool) (r b : ℝ) :
    truncatedReference (N+1) i r b=1-gate (truncatedReference N) i r b := by
  have hfirst : truncatedReference (N+1) i r b=
      (∑ n ∈ Finset.range N,(-1:ℝ)^(n+1)*boundaryTerm (n+1) i r b)+1 := by
    rw [truncatedReference,Finset.sum_range_succ']
    simp only [pow_zero,show boundaryTerm 0 i r b=(1:ℝ) by rfl,one_mul]
  have hs (n : ℕ) : (-1:ℝ)^(n+1)*boundaryTerm (n+1) i r b=
      -((-1:ℝ)^n*boundaryTerm (n+1) i r b) := by rw [pow_succ]; ring
  rw [hfirst]
  simp_rw [hs]
  rw [Finset.sum_neg_distrib,← gate_truncatedReference]
  ring

theorem boundaryReference_recurrence (i : Bool) (r b : ℝ) :
    boundaryReference i r b=1-gate boundaryReference i r b := by
  let N := referenceDepth r
  have hN : 2 ≤ N := (referenceDepth_bounds r).1
  have hrN : r ≤ (N:ℝ)-1 := (referenceDepth_bounds r).2
  have hq : boundaryReference i r b=truncatedReference (N+1) i r b :=
    boundaryReference_eq_truncated (N+1) (by omega) i (by push_cast; linarith)
  have hchild : gate boundaryReference i r b=gate (truncatedReference N) i r b := by
    unfold gate
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
    dsimp only
    rw [boundaryReference_eq_truncated N hN (!i) (by linarith [hx.1] : r-x ≤ (N:ℝ)-1)]
  rw [hq,truncatedReference_recurrence,← hchild]

noncomputable def survivorBaseline (b : ℝ) : ℝ := (baseCutoff b)⁻¹

theorem survivorBaseline_continuous : Continuous survivorBaseline :=
  (continuous_const.max (continuous_const.min continuous_id)).inv₀ (fun b =>
    ne_of_gt ((by norm_num : (0:ℝ)<1).trans_le (baseCutoff_bounds b).1))

theorem baseline_profile_continuous : JointContinuous (fun _ _ b => survivorBaseline b) :=
  fun _ => survivorBaseline_continuous.comp continuous_snd

theorem gate_survivorBaseline (i : Bool) (r b : ℝ) :
    gate (fun _ _ t => survivorBaseline t) i r b=1-(upperCutoff i r b)⁻¹ := by
  let a := upperCutoff i r b
  have ha : 1 ≤ a := (upperCutoff_bounds i r b).1
  have hne : ∀ x ∈ uIcc (1:ℝ) a,x ≠ 0 := by
    intro x hx
    rw [uIcc_of_le ha] at hx
    linarith [hx.1]
  have hc : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc (1:ℝ) a) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun x hx => pow_ne_zero 2 (hne x hx))
  have hd : ∀ x ∈ uIcc (1:ℝ) a,HasDerivAt (fun t : ℝ => -t⁻¹) ((x^2)⁻¹) x := by
    intro x hx
    simpa only [neg_neg] using! (hasDerivAt_inv (hne x hx)).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable (μ := volume))
  calc
    gate (fun _ _ t => survivorBaseline t) i r b=∫ x in (1:ℝ)..a,(x^2)⁻¹ := by
      unfold gate
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le ha] at hx
      dsimp only
      have hx2 : x ≤ 2 := hx.2.trans (upperCutoff_bounds i r b).2
      rw [survivorBaseline,baseCutoff_on hx.1 hx2,max_eq_right hx.1]
      ring
    _ = 1-a⁻¹ := by rw [h]; simp only [inv_one]; ring

noncomputable def omissionDefect : Profile
  | false,r,b => survivorBaseline b-boundaryReference false r b
  | true,r,b => boundaryReference true r b-survivorBaseline b

theorem omissionDefect_continuous : JointContinuous omissionDefect := by
  intro i
  cases i with
  | false => exact (baseline_profile_continuous false).sub (boundaryReference_continuous false)
  | true => exact (boundaryReference_continuous true).sub (baseline_profile_continuous true)

theorem gate_sub {H G : Profile} (hH : JointContinuous H) (hG : JointContinuous G)
    (i : Bool) (r b : ℝ) :
    gate (fun j s t => H j s t-G j s t) i r b=gate H i r b-gate G i r b := by
  simp only [gate,sub_div]
  exact intervalIntegral.integral_sub
    ((gate_integrand_continuous hH i r).intervalIntegrable 1 _) ((gate_integrand_continuous hG i r).intervalIntegrable 1 _)

theorem gate_defect_even (r b : ℝ) :
    gate omissionDefect false r b=gate boundaryReference false r b-gate (fun _ _ t => survivorBaseline t) false r b := by
  change gate (fun j s t => boundaryReference j s t-survivorBaseline t) false r b=_
  exact gate_sub boundaryReference_continuous baseline_profile_continuous false r b

theorem gate_defect_odd (r b : ℝ) :
    gate omissionDefect true r b=gate (fun _ _ t => survivorBaseline t) true r b-gate boundaryReference true r b := by
  change gate (fun j s t => survivorBaseline t-boundaryReference j s t) true r b=_
  exact gate_sub baseline_profile_continuous boundaryReference_continuous true r b

theorem actual_defect_forcing (i : Bool) (r b : ℝ) :
    omissionDefect i r b=omissionForce i r b+gate omissionDefect i r b := by
  cases i with
  | false =>
    change survivorBaseline b-boundaryReference false r b=0+gate omissionDefect false r b
    rw [gate_defect_even,gate_survivorBaseline,boundaryReference_recurrence false r b]
    change survivorBaseline b-(1-gate boundaryReference false r b)=0+(gate boundaryReference false r b-(1-survivorBaseline b))
    ring
  | true =>
    change boundaryReference true r b-survivorBaseline b=
      (upperCutoff true r b)⁻¹-survivorBaseline b+gate omissionDefect true r b
    rw [gate_defect_odd,gate_survivorBaseline,boundaryReference_recurrence true r b]
    ring

theorem actual_finite_omission_expansion (N : ℕ) (hN : 2 ≤ N) (i : Bool)
    {r b : ℝ} (hr : r ≤ (N:ℝ)-1) :
    omissionDefect i r b=∑ n ∈ Finset.range N,gateIterate n omissionForce i r b := by
  have h := finite_forcing_expansion omissionDefect_continuous omissionForce_continuous actual_defect_forcing N i r b
  rw [gateIterate_zero_of_index omissionDefect hN i hr,add_zero] at h
  exact h

theorem omission_terms_vanish (i : Bool) (r b : ℝ) :
    ∀ n : ℕ,referenceDepth r ≤ n → gateIterate n omissionForce i r b=0 := by
  intro n hn
  apply gateIterate_zero_of_index omissionForce ((referenceDepth_bounds r).1.trans hn) i
  have hh : (referenceDepth r:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  exact (referenceDepth_bounds r).2.trans (by linarith)

theorem actual_omission_hasSum (i : Bool) (r b : ℝ) :
    HasSum (fun n : ℕ => gateIterate n omissionForce i r b) (omissionDefect i r b) := by
  rw [actual_finite_omission_expansion (referenceDepth r) (referenceDepth_bounds r).1 i (referenceDepth_bounds r).2]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  apply omission_terms_vanish i r b n
  exact le_of_not_gt (by simpa only [Finset.mem_range] using hn)


end ErdosOmissionH3

namespace ErdosOmissionH3
open Set Filter MeasureTheory ENNReal NNReal
open scoped ENNReal
open scoped Topology
noncomputable def lossDensity (i : Bool) (y : ℝ) : ℝ :=
  2*sourceWeight i y*omissionDefect i (2*y+2) 2
theorem lossDensity_hasSum (i : Bool) (y : ℝ) :
    HasSum (fun n : ℕ => omissionDensity n i y) (lossDensity i y) :=
  (actual_omission_hasSum i (2*y+2) 2).mul_left (2*sourceWeight i y)

theorem integral_loss_density (hs : Summable omissionLossTerm) (i : Bool) :
    IntegrableOn (lossDensity i) (sourceDomain i) ∧
    HasSum (fun n : ℕ => ∫ y in sourceDomain i, omissionDensity n i y)
      (∫ y in sourceDomain i, lossDensity i y) := by
  let μ := volume.restrict (sourceDomain i)
  let V (n : ℕ) := omissionDensity n i
  have meas (j : Bool) : MeasurableSet (sourceDomain j) := by cases j <;> exact measurableSet_Ioi
  have pos (j : Bool) (n : ℕ) : 0 ≤ᵐ[volume.restrict (sourceDomain j)] omissionDensity n j := by
    filter_upwards [ae_restrict_mem (meas j)] with y hy
    exact omissionDensity_nonnegative n j hy
  have pn (j : Bool) (n : ℕ) : 0 ≤ ∫ y in sourceDomain j, omissionDensity n j y := integral_nonneg_of_ae (pos j n)
  have is (n : ℕ) : Integrable (V n) μ := omissionDensity_integrable n i
  have sum : Summable (fun n : ℕ => ∫ y, ‖V n y‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_) hs
    have he : (∫ y, ‖V n y‖ ∂μ) = ∫ y, V n y ∂μ := by
      apply integral_congr_ae
      filter_upwards [pos i n] with y hy
      exact Real.norm_of_nonneg hy
    rw [he]
    cases i
    · exact le_add_of_nonneg_right (pn true n)
    · exact le_add_of_nonneg_left (pn false n)
  have hh (n : ℕ) : ∫⁻ y, ‖V n y‖ₑ ∂μ = ‖∫ y, ‖V n y‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (is n).norm, coe_nnreal_eq, coe_nnnorm]
    change ENNReal.ofReal (∫ y, ‖V n y‖ ∂μ) = ENNReal.ofReal ‖∫ y, ‖V n y‖ ∂μ‖
    rw [Real.norm_of_nonneg (integral_nonneg (fun y => norm_nonneg (V n y)))]
  have top : (∑' n, ∫⁻ y, ‖V n y‖ₑ ∂μ) ≠ ∞ := by
    rw [funext hh]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 sum.abs)
  have he (y : ℝ) : (∑' n, V n y) = lossDensity i y := (lossDensity_hasSum i y).tsum_eq
  constructor
  · have hc : Continuous (lossDensity i) := by
      have hd : Continuous (fun y : ℝ => omissionDefect i (2*y+2) 2) :=
        (omissionDefect_continuous i).comp (((continuous_const.mul continuous_id).add continuous_const).prodMk continuous_const)
      have hw : Continuous (sourceWeight i) := by 
        cases i
        · change Continuous (fun y : ℝ => y ^ 2 - 1); fun_prop
        · change Continuous (fun y : ℝ => y ^ 2); fun_prop
      exact (continuous_const.mul hw).mul hd
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ‖lossDensity i y‖ₑ ∂μ) < ∞
    refine lt_of_le_of_lt (lintegral_mono (g := fun y => ∑' n : ℕ, ‖V n y‖ₑ) fun y => ?_) ?_
    · rw [← he y]
      exact enorm_tsum_le_tsum_enorm
    · rw [lintegral_tsum (fun n => (is n).1.enorm)]
      exact lt_top_iff_ne_top.mpr top
  · have hh' := hasSum_integral_of_summable_integral_norm is sum
    simpa only [he] using hh'
end ErdosOmissionH3

namespace ErdosOmissionH3
open Set Filter MeasureTheory
open scoped Topology
theorem boundary_affine_integral (a : ℝ) (g : ℝ → ℝ) :
    (∫ r in Ioi (2*a+2),g r) = ∫ y in Ioi a,2*g (2*y+2) := by
  have hd : ∀ x ∈ Ioi a,HasDerivWithinAt (fun y : ℝ => 2*y+2) 2 (Ioi a) x := by
    intro x _
    convert! (((hasDerivAt_id x).const_mul 2).add_const 2).hasDerivWithinAt using 1
    simp
  have hinj : InjOn (fun y : ℝ => 2*y+2) (Ioi a) := by
    intro x _ y _ h
    linarith
  have him : (fun y : ℝ => 2*y+2) '' Ioi a=Ioi (2*a+2) := by
    ext r
    constructor
    · rintro ⟨y,hy,rfl⟩
      change a < y at hy
      change 2*a+2 < 2*y+2
      linarith
    · intro hr
      refine ⟨(r-2)/2,?_,by ring⟩
      change a < (r-2)/2
      change 2*a+2 < r at hr
      linarith
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g
  rw [him] at h
  simpa only [abs_of_pos (by norm_num : (0:ℝ)<2),smul_eq_mul] using! h


theorem radial_omission (f F : ℝ → ℝ) (hs : Summable omissionLossTerm)
    (hb : IntegrableOn (fun y : ℝ => (y^2-1)*(1-f (y+1))) (Ioi 1) ∧
          IntegrableOn (fun y : ℝ => y^2*(1-F (y+1))) (Ioi 0)) :
    let h (i : Bool) (r : ℝ) := boundaryReference i r 2 - (if i then F (r/2) else f (r/2))/2
    (∫ r in Ioi (4:ℝ), r*(r/2-2)*h false r) -
      (∫ r in Ioi (2:ℝ), (r^2/2-2*r+2)*h true r) =
    2*((∫ y in Ioi (1:ℝ), (y^2-1)*(1-f (y+1))) -
      (∫ y in Ioi (0:ℝ), y^2*(1-F (y+1))) - ∑' n, omissionLossTerm n) := by
  dsimp only
  let h (i : Bool) (r : ℝ) := boundaryReference i r 2 - (if i then F (r/2) else f (r/2))/2
  have he := boundary_affine_integral 1 (fun r : ℝ => r*(r/2-2)*h false r)
  have ho := boundary_affine_integral 0 (fun r : ℝ => (r^2/2-2*r+2)*h true r)
  norm_num only [mul_one,mul_zero,zero_add] at he ho
  change (∫ r in Ioi (4:ℝ), r*(r/2-2)*h false r) - (∫ r in Ioi (2:ℝ), (r^2/2-2*r+2)*h true r) = _
  rw [he,ho]
  have ec (y : ℝ) : 2*((2*y+2)*((2*y+2)/2-2)*h false (2*y+2)) =
    2*((y^2-1)*(1-f (y+1))-lossDensity false y) := by
    norm_num [h,lossDensity,sourceWeight,omissionDefect,survivorBaseline,baseCutoff,
      show (2*y+2)/2=y+1 by ring]
    ring
  have oc (y : ℝ) : 2*(((2*y+2)^2/2-2*(2*y+2)+2)*h true (2*y+2)) =
    2*(y^2*(1-F (y+1))+lossDensity true y) := by
    norm_num [h,lossDensity,sourceWeight,omissionDefect,survivorBaseline,baseCutoff,
      show (2*y+2)/2=y+1 by ring]
    ring
  have ⟨hei, hes⟩ := integral_loss_density hs false
  have ⟨hoi, hos⟩ := integral_loss_density hs true
  have hsum : (∑' n : ℕ, omissionLossTerm n) = (∫ y in Ioi (1:ℝ), lossDensity false y) +
      (∫ y in Ioi (0:ℝ), lossDensity true y) := (hes.add hos).tsum_eq
  simp_rw [ec,oc,integral_const_mul]
  rw [integral_sub hb.1 hei,integral_add hb.2 hoi,hsum]
  ring
end ErdosOmissionH3

open ErdosOmissionH3
open OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions
open OAI.Erdos970.NumberTheoryLean.BuchstabBridge
open OAI.Erdos970.Erdos970Dependency.StandardBoundary
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1]
  simp only [delay_rec_form]
  have h := radial_omission (f sieveA) (F sieveA) omissionLossTerm_summable_and_bound.1 standard_coefficient_integrable
  have hk : gate = (fun (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) => ∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)), v (!i) (r-x) x / max 1 x) := rfl
  have hg : omissionForce = (fun (i : Bool) (r b : ℝ) => if i then (max 1 (min (min 2 b) ((r-2)/2)))⁻¹ - (max 1 (min 2 b))⁻¹ else 0) := rfl
  simpa only [boundaryReference, truncatedReference, referenceDepth, boundaryTerm, gateIterate_eq_iterate,
    omissionLossTerm, omissionDensity, sourceDomain, sourceWeight, hk, hg, upperCutoff, f, F, sieveA, plus,
    OAI.Erdos970.NumberTheoryLean.Dickman.rho, OAI.Erdos970.NumberTheoryLean.DelayConstruction.delay,
    Bool.false_eq_true, ↓reduceIte] using h
