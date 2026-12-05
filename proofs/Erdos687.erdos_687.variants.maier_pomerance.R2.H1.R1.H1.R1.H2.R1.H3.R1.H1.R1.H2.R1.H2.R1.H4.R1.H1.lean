import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib

/-! # Uniform boundary anomaly bound from exponential occupation -/

-- Credit: @carterleffen
section
section
open Filter Finset Real Asymptotics Topology
namespace PrimeTailWindow

noncomputable def primes (z w : ℝ) := (Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime

def Harmonic : Prop :=
  ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p / log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p:ℝ)⁻¹ else 0) - (log v-log u)| ≤ C*exp (-c*sqrt (u*log w))

end PrimeTailWindow
open Finset Real Filter
open scoped Classical Topology

namespace PrimeTailWindow

noncomputable def reward (n : ℕ) (c g : ℝ) : ℝ := if (n:ℝ) < g then exp (-c*g) else 0

end PrimeTailWindow
open Filter Finset Real Topology
open scoped Classical
namespace PrimeTailWindow

noncomputable def ratio (z w : ℝ) := log z/log w
noncomputable def gap (w : ℝ) (Y : ℕ) (s : Finset ℕ) :=
  log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
noncomputable def family (z w : ℝ) (Y : ℕ) : Finset (Finset ℕ) :=
  let e (p : ℕ) := log p/log w
  (primes z w).powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
    Even t.card → max (2*e p) (e p+2) ≤ log ((Y:ℝ)/(∏ q ∈ t,(q:ℝ)))/log w+2-1/100
noncomputable def coefficient (s : Finset ℕ) := |(-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))|
noncomputable def mass (z w : ℝ) (Y n : ℕ) (c : ℝ) := (ratio z w)^2 *
  ∑ s ∈ family z w Y, coefficient s * reward n c (gap w Y s)
end PrimeTailWindow
end

section
open Filter MeasureTheory Set Real
open scoped ENNReal Classical
namespace PrimeLogBoxes

end PrimeLogBoxes
end

section
open Finset
open scoped Classical
namespace SprintAudit
inductive Side | even | odd deriving DecidableEq
def Side.flip : Side → Side | .even => .odd | .odd => .even
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w
def childAdmitted : Side → ℝ → ℝ → Prop
  | .even,_,_ => True
  | .odd,r,x => max (2*x) (x+2) ≤ r-x
noncomputable def admitted (w : ℝ) : Side → ℝ → List ℕ → Prop
  | _,_,[] => True
  | i,r,p::ps => childAdmitted i r (primeExponent w p) ∧ admitted w i.flip (r-primeExponent w p) ps
def parity : Side → ℕ | .even => 0 | .odd => 1
def pref (s : Finset ℕ) (p : ℕ) := s.filter (p ≤ ·)
noncomputable def Flat (w : ℝ) (i : Side) (r : ℝ) (s : Finset ℕ) :=
  ∀ p ∈ s, (pref s p).card % 2 = parity i →
  max (2 * primeExponent w p) (primeExponent w p + 2) ≤ r - ∑ q ∈ pref s p, primeExponent w q
theorem flat_list (w : ℝ) (i : Side) (r : ℝ) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    admitted w i r l ↔ Flat w i r l.toFinset := by
  induction l generalizing i r with
  | nil => simp [admitted, Flat]
  | cons h l ih =>
    obtain ⟨hgt,hl'⟩ := List.pairwise_cons.mp hl
    have hn : h ∉ l.toFinset := by
      intro hh
      exact (lt_irrefl h) (hgt h (List.mem_toFinset.mp hh))
    have hh : pref (insert h l.toFinset) h = {h} := by
      ext q
      simp only [pref, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq | hq, hle⟩
        · exact hq
        · exact False.elim ((not_lt_of_ge hle) (hgt q (List.mem_toFinset.mp hq)))
      · rintro rfl
        exact ⟨Or.inl rfl, le_rfl⟩
    have hf (q : ℕ) (hq : q ∈ l.toFinset) :
        pref (insert h l.toFinset) q = insert h (pref l.toFinset q) := by
      have hle := (hgt q (List.mem_toFinset.mp hq)).le
      simp [pref, filter_insert, hle]
    have hnf (q : ℕ) : h ∉ pref l.toFinset q := fun hw => hn (mem_filter.mp hw).1
    have hpar (m : ℕ) : (m+1)%2 = parity i ↔ m%2 = parity i.flip := by
      cases i <;> simp [parity, Side.flip] <;> omega
    have hsingle : childAdmitted i r (primeExponent w h) ↔
        1 % 2 = parity i → max (2 * primeExponent w h) (primeExponent w h + 2) ≤ r - primeExponent w h := by
      cases i <;> simp [parity, childAdmitted]
    rw [admitted, ih i.flip (r-primeExponent w h) hl', hsingle, List.toFinset_cons]
    constructor
    · rintro ⟨hc,ht⟩ q hq hqp
      rcases mem_insert.mp hq with rfl | hq
      · simpa only [hh,card_singleton,sum_singleton] using hc (by simpa only [hh,card_singleton] using hqp)
      · rw [hf q hq, card_insert_of_notMem (hnf q)] at hqp
        have hk := ht q hq ((hpar _).mp hqp)
        rw [hf q hq, sum_insert (hnf q)]
        linarith
    · intro ha
      constructor
      · intro hk
        have ht := ha h (mem_insert_self h _) (by simpa only [hh,card_singleton] using hk)
        simpa only [hh, sum_singleton] using ht
      · intro q hq hk
        have ht := ha q (mem_insert_of_mem hq) (by rw [hf q hq, card_insert_of_notMem (hnf q)]; exact (hpar _).mpr hk)
        rw [hf q hq, sum_insert (hnf q)] at ht
        linarith

theorem flat_sort (w r : ℝ) (s : Finset ℕ) :
    admitted w .even r (s.sort (· ≥ ·)) ↔ Flat w .even r s := by
  simpa only [Finset.sort_toFinset] using flat_list w .even r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
end SprintAudit

open Finset Real
namespace SprintAudit

private lemma gap_pairs (w : ℝ) (hw : 1 < w) :
    ∀ (l : List ℕ) (r : ℝ), l.Pairwise (· > ·) → (∀ p ∈ l, 0 < p) →
      2 ≤ r → (∀ p ∈ l, primeExponent w p + 2 ≤ r) →
      admitted w .even r l → 2 ≤ r - (l.map (primeExponent w)).sum
  | [], r, _, _, hr, _, _ => by simpa using hr
  | [x], r, _, _, _, h, _ => by simpa using (show 2 ≤ r - primeExponent w x by linarith [h x (by simp)])
  | x :: y :: l, r, hp, hz, _, _, ha => by
    have hp' := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2)
    have hy : 0 < y := hz y (by simp)
    have he : 0 ≤ primeExponent w y := div_nonneg (log_nonneg (by exact_mod_cast hy)) (log_pos hw).le
    have hgate : max (2 * primeExponent w y) (primeExponent w y + 2) ≤
        r - primeExponent w x - primeExponent w y := ha.2.1
    have hb := (le_max_right _ _).trans hgate
    have hrec := gap_pairs w hw l (r - primeExponent w x - primeExponent w y) hp'.2
      (fun p h => hz p (by simp [h])) (by linarith)
      (by
        intro p h
        have hp0 : 0 < (p:ℝ) := by exact_mod_cast hz p (by simp [h])
        have hle : (p:ℝ) ≤ y := by exact_mod_cast (hp'.1 p h).le
        have := div_le_div_of_nonneg_right (log_le_log hp0 hle) (log_pos hw).le
        dsimp only [primeExponent] at hb ⊢
        linarith) ha.2.2
    simp only [List.map_cons,List.sum_cons]
    linarith

open Filter Topology
end SprintAudit
end

section
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop :=
  (if leftClosed then a ≤ t else a < t) ∧ (if rightClosed then t ≤ b else t < b)

end PrimeTransport.Arithmetic.ErdosPrimeInputs.PrimeEndpoints
namespace PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
open PrimeEndpoints
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w

noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (primeExponent w p) then (p : ℝ)⁻¹ else 0

lemma exponent_le_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t := by
  rw [div_le_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma exponent_lt_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma le_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t ≤ Real.log p / Real.log w ↔ w ^ t ≤ p := by
  rw [le_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

lemma lt_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p := by
  rw [lt_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

end PrimeTransport.Arithmetic.ErdosPrimeInputs.HarmonicPrimeMeasure
end

section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos687PrimeBoxes
noncomputable section

open PrimeTransport.Arithmetic.ErdosPrimeInputs
open HarmonicPrimeMeasure PrimeEndpoints

end
end Erdos687PrimeBoxes
end

section
open Finset Filter Set MeasureTheory Real
open scoped ENNReal Classical Topology
namespace PrimeTailTransfer
open PrimeTailWindow PrimeLogBoxes Erdos687PrimeBoxes

end PrimeTailTransfer
end
end
section
-- Adapted from the Jacobsthal formalization in openai/math at adc7f124.
namespace OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def intervalGuard (leftClosed rightClosed : Bool) (a b t : ℝ) : Prop :=
  (if leftClosed then a ≤ t else a < t) ∧ (if rightClosed then t ≤ b else t < b)
end OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
namespace OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure
open OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints
noncomputable def primeExponent (w : ℝ) (p : ℕ) : ℝ := Real.log p / Real.log w

noncomputable def harmonicMass (w : ℝ) (lc rc : Bool) (u v : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊,
    if intervalGuard lc rc u v (primeExponent w p) then (p : ℝ)⁻¹ else 0

lemma exponent_le_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w ≤ t ↔ p ≤ w ^ t := by
  rw [div_le_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]
end OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure

namespace OAI

namespace Erdos970

section

open Set MeasureTheory
namespace ErdosMonotoneQuadrature

theorem bounded_orderConnected_interval {S : Set ℝ} {u v : ℝ}
    (hS : S.OrdConnected) (hne : S.Nonempty) (hsub : S ⊆ Icc u v) :
    ∃ a b : ℝ, u ≤ a ∧ a ≤ b ∧ b ≤ v ∧
      (S = Icc a b ∨ S = Ico a b ∨ S = Ioc a b ∨ S = Ioo a b) := by
  have hb : BddBelow S := ⟨u,fun x hx => (hsub hx).1⟩
  have ha : BddAbove S := ⟨v,fun x hx => (hsub hx).2⟩
  have hu : u ≤ sInf S := le_csInf hne (fun x hx => (hsub hx).1)
  have hv : sSup S ≤ v := csSup_le hne (fun x hx => (hsub hx).2)
  obtain ⟨x,hx⟩ := hne
  have hab : sInf S ≤ sSup S := (csInf_le hb hx).trans (le_csSup ha hx)
  have hc : IsConnected S := ⟨⟨x,hx⟩,hS.isPreconnected⟩
  have hi := mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
    (hc.Ioo_csInf_csSup_subset hb ha) (subset_Icc_csInf_csSup hb ha)
  exact ⟨sInf S,sSup S,hu,hab,hv,hi⟩

theorem orderConnected_measure_discrepancy (μ ν : Measure ℝ) (u v E : ℝ)
    (hE : 0 ≤ E)
    (hinterval : ∀ a b : ℝ, u ≤ a → a ≤ b → b ≤ v →
      |μ.real (Icc a b)-ν.real (Icc a b)| ≤ E ∧
      |μ.real (Ico a b)-ν.real (Ico a b)| ≤ E ∧
      |μ.real (Ioc a b)-ν.real (Ioc a b)| ≤ E ∧
      |μ.real (Ioo a b)-ν.real (Ioo a b)| ≤ E)
    {S : Set ℝ} (hS : S.OrdConnected) (hsub : S ⊆ Icc u v) :
    |μ.real S-ν.real S| ≤ E := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hE
  obtain ⟨a,b,hu,hab,hv,he⟩ := bounded_orderConnected_interval hS hne hsub
  obtain ⟨hcc,hco,hoc,hoo⟩ := hinterval a b hu hab hv
  rcases he with rfl | rfl | rfl | rfl
  · exact hcc
  · exact hco
  · exact hoc
  · exact hoo

end ErdosMonotoneQuadrature

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

variable {α : Type*} [MeasurableSpace α]

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem integrable_layercake_discrepancy
    {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : α → ℝ) (K E : ℝ) (hK : 0 ≤ K)
    (hfm : Integrable f μ) (hfn : Integrable f ν)
    (hloμ : 0 ≤ᵐ[μ] f) (hloν : 0 ≤ᵐ[ν] f)
    (hhiμ : f ≤ᵐ[μ] (fun _ => K)) (hhiν : f ≤ᵐ[ν] (fun _ => K))
    (hd : ∀ t ∈ Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| ≤ E) :
    |(∫ x, f x ∂μ) - ∫ x, f x ∂ν| ≤ E*K := by
  have hm : Antitone (fun t : ℝ => μ.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have hn : Antitone (fun t : ℝ => ν.real {x | t ≤ f x}) := by
    intro s t hst
    exact measureReal_mono (fun x hx => hst.trans hx)
  have him : IntegrableOn (fun t : ℝ => μ.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hm.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hin : IntegrableOn (fun t : ℝ => ν.real {x | t ≤ f x}) (Ioc 0 K) :=
    ((hn.antitoneOn (Icc 0 K)).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  rw [hfm.integral_eq_integral_Ioc_meas_le hloμ hhiμ,
    hfn.integral_eq_integral_Ioc_meas_le hloν hhiν, ← integral_sub him hin]
  calc
    _ ≤ ∫ t in Ioc 0 K, |μ.real {x | t ≤ f x} - ν.real {x | t ≤ f x}| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _t in Ioc 0 K, E := integral_mono_ae (him.sub hin).abs (integrable_const E)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => hd t ht))
    _ = E*K := by simp [Real.volume_real_Ioc,max_eq_left hK,mul_comm]

theorem monotone_level_orderConnected {f : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (hf : MonotoneOn f J ∨ AntitoneOn f J) (t : ℝ) :
    ({x | t ≤ f x} ∩ J).OrdConnected := by
  constructor
  intro x hx y hy z hz
  have hzJ : z ∈ J := hJ.out hx.2 hy.2 hz
  refine ⟨?_,hzJ⟩
  rcases hf with hm | ha
  · exact hx.1.trans (hm hx.2 hzJ hz.1)
  · exact hy.1.trans (ha hzJ hy.2 hz.2)

theorem nonnegative_monotone_integral_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v K E : ℝ) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (hf : MonotoneOn f (Icc u v) ∨ AntitoneOn f (Icc u v))
    (hlo : ∀ x ∈ Icc u v, 0 ≤ f x) (hhi : ∀ x ∈ Icc u v, f x ≤ K)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, f x ∂μ) - ∫ x in J, f x ∂ν| ≤ E*K := by
  have hfm : IntegrableOn f (Icc u v) μ := by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hfn : IntegrableOn f (Icc u v) ν := by
    rcases hf with hm | ha
    · exact hm.integrableOn_isCompact isCompact_Icc
    · exact ha.integrableOn_isCompact isCompact_Icc
  have hflocal : MonotoneOn f J ∨ AntitoneOn f J := hf.elim
    (fun hm => Or.inl (hm.mono hsub)) (fun ha => Or.inr (ha.mono hsub))
  apply integrable_layercake_discrepancy (μ.restrict J) (ν.restrict J) f K E hK
    (hfm.mono_set hsub) (hfn.mono_set hsub)
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hlo x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hlo x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hhi x (hsub hx))
  · exact (ae_restrict_iff' hJ.measurableSet).mpr
      (Filter.Eventually.of_forall fun x hx => hhi x (hsub hx))
  · intro t _ht
    rw [measureReal_restrict_apply' hJ.measurableSet,measureReal_restrict_apply' hJ.measurableSet]
    exact hd _ (monotone_level_orderConnected hJ hflocal t) (fun x hx => hsub hx.2)

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

noncomputable def reciprocalWeight (u x : ℝ) : ℝ := (max u x)⁻¹

theorem reciprocalWeight_pos {u : ℝ} (hu : 0 < u) (x : ℝ) :
    0 < reciprocalWeight u x := inv_pos.mpr (hu.trans_le (le_max_left _ _))

theorem reciprocalWeight_le {u : ℝ} (hu : 0 < u) (x : ℝ) :
    reciprocalWeight u x ≤ u⁻¹ := inv_anti₀ hu (le_max_left _ _)

theorem reciprocalWeight_continuous {u : ℝ} (hu : 0 < u) :
    Continuous (reciprocalWeight u) :=
  (continuous_const.max continuous_id).inv₀ (fun x => ne_of_gt (hu.trans_le (le_max_left u x)))

theorem reciprocalWeight_eq {u x : ℝ} (hx : u ≤ x) : reciprocalWeight u x=x⁻¹ := by
  simp only [reciprocalWeight,max_eq_right hx]

noncomputable def reciprocalMeasure (μ : Measure ℝ) (u : ℝ) : Measure ℝ :=
  μ.withDensity (fun x => ENNReal.ofReal (reciprocalWeight u x))

theorem reciprocalMeasure_finite (μ : Measure ℝ) [IsFiniteMeasure μ] {u : ℝ} (hu : 0 < u) :
    IsFiniteMeasure (reciprocalMeasure μ u) := by
  have h : Integrable (reciprocalWeight u) μ :=
    Integrable.of_bound (reciprocalWeight_continuous hu).measurable.aestronglyMeasurable u⁻¹
      (Filter.Eventually.of_forall fun x => by
        simpa only [Real.norm_eq_abs,abs_of_pos (reciprocalWeight_pos hu x)] using reciprocalWeight_le hu x)
  exact isFiniteMeasure_withDensity_ofReal h.hasFiniteIntegral

theorem reciprocalMeasure_integral (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    (g : ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J, g x ∂reciprocalMeasure μ u) = ∫ x in J, reciprocalWeight u x*g x ∂μ := by
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ:=μ) ((reciprocalWeight_continuous hu).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g hJ
  simpa only [reciprocalMeasure,ENNReal.toReal_ofReal (reciprocalWeight_pos hu _).le,smul_eq_mul] using h

theorem reciprocalMeasure_real (μ : Measure ℝ) {u : ℝ} (hu : 0 < u)
    {J : Set ℝ} (hJ : MeasurableSet J) :
    (reciprocalMeasure μ u).real J = ∫ x in J, reciprocalWeight u x ∂μ := by
  simpa only [integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] using
    reciprocalMeasure_integral μ hu (fun _ => (1:ℝ)) hJ

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

theorem signed_monotone_integral_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u v D E : ℝ) (hD : 0 ≤ D) (g : ℝ → ℝ)
    (hg : MonotoneOn g (Icc u v) ∨ AntitoneOn g (Icc u v))
    (hbound : ∀ x ∈ Icc u v, |g x| ≤ D)
    (hd : ∀ S : Set ℝ, S.OrdConnected → S ⊆ Icc u v → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc u v) :
    |(∫ x in J, g x ∂μ) - ∫ x in J, g x ∂ν| ≤ 3*E*D := by
  have hgm : IntegrableOn g J μ := by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set hsub
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hgn : IntegrableOn g J ν := by
    rcases hg with hm | ha
    · exact (hm.integrableOn_isCompact isCompact_Icc).mono_set hsub
    · exact (ha.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hshift : MonotoneOn (fun x => g x+D) (Icc u v) ∨
      AntitoneOn (fun x => g x+D) (Icc u v) := by
    rcases hg with hm | ha
    · exact Or.inl (fun x hx y hy hxy => by dsimp; linarith [hm hx hy hxy])
    · exact Or.inr (fun x hx y hy hxy => by dsimp; linarith [ha hx hy hxy])
  have hpos : ∀ x ∈ Icc u v, 0 ≤ g x+D := by
    intro x hx
    have h := (abs_le.mp (hbound x hx)).1
    linarith
  have hhi : ∀ x ∈ Icc u v, g x+D ≤ 2*D := by
    intro x hx
    have h := (abs_le.mp (hbound x hx)).2
    linarith
  have h := nonnegative_monotone_integral_discrepancy μ ν u v (2*D) E
    (by positivity) (fun x => g x+D) hshift hpos hhi hd hJ hsub
  have heq : (∫ x in J, g x ∂μ) - ∫ x in J, g x ∂ν =
      ((∫ x in J, g x+D ∂μ) - ∫ x in J, g x+D ∂ν) - D*(μ.real J-ν.real J) := by
    rw [integral_add hgm (integrable_const D),integral_add hgn (integrable_const D)]
    simp only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J, g x+D ∂μ) - ∫ x in J, g x+D ∂ν| + |D*(μ.real J-ν.real J)| :=
      abs_sub _ _
    _ ≤ E*(2*D) + D*E := add_le_add h (by
      rw [abs_mul,abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_left (hd J hJ hsub) hD)
    _ = 3*E*D := by ring

end ErdosMonotoneQuadrature

end

section

open MeasureTheory Set
namespace ErdosMonotoneQuadrature

end ErdosMonotoneQuadrature

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.HarmonicReferenceMeasure

open _root_.MeasureTheory _root_.Set
open ErdosMonotoneQuadrature ErdosPrimeInputs.PrimeEndpoints

noncomputable def referenceMeasure (u v : ℝ) : Measure ℝ :=
  reciprocalMeasure (volume.restrict (Icc u v)) u

theorem referenceMeasure_finite {u v : ℝ} (hu : 0 < u) : IsFiniteMeasure (referenceMeasure u v) :=
  reciprocalMeasure_finite _ hu

theorem referenceMeasure_real {u v : ℝ} (hu : 0 < u) {J : Set ℝ}
    (hJ : MeasurableSet J) (hsub : J ⊆ Icc u v) :
    (referenceMeasure u v).real J=∫ x in J,(1:ℝ)/x := by
  rw [referenceMeasure,reciprocalMeasure_real _ hu hJ,Measure.restrict_restrict hJ,
    inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun hJ
  intro x hx
  rw [reciprocalWeight_eq (hsub hx).1,one_div]

theorem intervalGuard_subset {u v a b : ℝ} (hua : u ≤ a) (hbv : b ≤ v) (lc rc : Bool) :
    {x | intervalGuard lc rc a b x} ⊆ Icc u v := by
  intro x hx
  have ha : a ≤ x := by cases lc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.1]
  have hb : x ≤ b := by cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] at hx <;> linarith [hx.2]
  exact ⟨hua.trans ha,hb.trans hbv⟩

theorem intervalGuard_measurable (lc rc : Bool) (a b : ℝ) : MeasurableSet {x | intervalGuard lc rc a b x} := by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability

theorem referenceMeasure_interval {u v a b : ℝ} (hu : 0 < u) (hua : u ≤ a) (hab : a ≤ b) (hbv : b ≤ v)
    (lc rc : Bool) :
    (referenceMeasure u v).real {x | intervalGuard lc rc a b x}=Real.log b-Real.log a := by
  rw [referenceMeasure_real hu (intervalGuard_measurable lc rc a b) (intervalGuard_subset hua hbv lc rc)]
  have ha : 0 < a := hu.trans_le hua
  have hb : 0 < b := ha.trans_le hab
  have hbase : (∫ x in Ioc a b,(1:ℝ)/x)=Real.log b-Real.log a := by
    rw [← intervalIntegral.integral_of_le hab,integral_one_div_of_pos ha hb,Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
  cases lc <;> cases rc
  · change (∫ x in Ioo a b,(1:ℝ)/x)=_
    rw [← integral_Ioc_eq_integral_Ioo]
    exact hbase
  · exact hbase
  · change (∫ x in Ico a b,(1:ℝ)/x)=_
    rw [integral_Ico_eq_integral_Ioc]
    exact hbase
  · change (∫ x in Icc a b,(1:ℝ)/x)=_
    rw [integral_Icc_eq_integral_Ioc]
    exact hbase

end NumberTheoryLean.HarmonicReferenceMeasure

end

end Erdos970

end OAI

namespace OAI

namespace Erdos970

section

namespace NumberTheoryLean.HarmonicPrimeAtomicMeasure

open scoped Classical
open _root_.MeasureTheory _root_.Set _root_.Finset
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints

noncomputable def primeAtom (w : ℝ) (p : ℕ) : Measure ℝ :=
  ENNReal.ofReal ((p:ℝ)⁻¹) • Measure.dirac (primeExponent w p)

noncomputable def primeMeasure (w V : ℝ) : Measure ℝ :=
  ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,primeAtom w p

instance primeAtom_finite (w : ℝ) (p : ℕ) : IsFiniteMeasure (primeAtom w p) := by
  constructor
  simp [primeAtom,Measure.smul_apply]

instance primeMeasure_finite (w V : ℝ) : IsFiniteMeasure (primeMeasure w V) := by
  unfold primeMeasure
  infer_instance

theorem integrable_primeAtom (w : ℝ) (p : ℕ) (F : ℝ → ℝ) : Integrable F (primeAtom w p) := by
  unfold primeAtom
  exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem primeMeasure_integral (w V : ℝ) (F : ℝ → ℝ) :
    (∫ x,F x ∂primeMeasure w V)=∑ p ∈ Nat.primesLE ⌊w^V⌋₊,(p:ℝ)⁻¹*F (primeExponent w p) := by
  unfold primeMeasure
  rw [integral_finsetSum_measure (fun p _ => integrable_primeAtom w p F)]
  apply Finset.sum_congr rfl
  intro p _hp
  rw [primeAtom,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (by positivity)]
  rfl

theorem primeMeasure_setIntegral (w V : ℝ) (F : ℝ → ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (∫ x in J,F x ∂primeMeasure w V)=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F (primeExponent w p) else 0 := by
  rw [← integral_indicator hJ,primeMeasure_integral]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hp : primeExponent w p ∈ J <;> simp [hp]

theorem primeMeasure_real (w V : ℝ) {J : Set ℝ} (hJ : MeasurableSet J) :
    (primeMeasure w V).real J=
      ∑ p ∈ Nat.primesLE ⌊w^V⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹ else 0 := by
  have h := primeMeasure_setIntegral w V (fun _ => (1:ℝ)) hJ
  simpa only [integral_const,smul_eq_mul,measureReal_restrict_apply_univ,mul_one] using h

theorem intervalGuard_measurable (lc rc : Bool) (a b : ℝ) :
    MeasurableSet {x | intervalGuard lc rc a b x} := by
  cases lc <;> cases rc <;> simp only [intervalGuard,ite_true,Bool.false_eq_true,ite_false] <;> measurability

theorem primeMeasure_interval {w a b V : ℝ} (hw : 1 < w) (hbV : b ≤ V) (lc rc : Bool) :
    (primeMeasure w V).real {x | intervalGuard lc rc a b x}=harmonicMass w lc rc a b := by
  rw [primeMeasure_real w V (intervalGuard_measurable lc rc a b),harmonicMass]
  have hw0 : 0 < w := by linarith
  have hpow : w^b ≤ w^V := Real.rpow_le_rpow_of_exponent_le hw.le hbV
  have hsub : Nat.primesLE ⌊w^b⌋₊ ⊆ Nat.primesLE ⌊w^V⌋₊ := by
    intro p hp
    obtain ⟨hpB,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpB.trans (Nat.floor_mono hpow),hprime⟩
  symm
  apply Finset.sum_subset hsub
  intro p hpV hpB
  have hprime := (Nat.mem_primesLE.mp hpV).2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  have hnot : ¬intervalGuard lc rc a b (primeExponent w p) := by
    intro hguard
    have hxp : primeExponent w p ≤ b := by
      have hh := hguard.2
      cases rc with
      | false => exact hh.le
      | true => exact hh
    have hpx := (exponent_le_iff hw hp0).mp hxp
    exact hpB (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos hw0 b).le).mpr hpx,hprime⟩)
  exact if_neg hnot

end NumberTheoryLean.HarmonicPrimeAtomicMeasure

end

section

open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure

noncomputable def boundaryPrimeError (c C w : ℝ) : ℝ := C*Real.exp (-c*Real.sqrt (Real.log w))

theorem boundaryPrimeError_tendsto_zero {c : ℝ} (hc : 0 < c) (C : ℝ) :
    Tendsto (boundaryPrimeError c C) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0:ℝ) c hc).const_mul C
  have h' : Tendsto (fun x : ℝ => C*Real.exp (-c*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_zero,one_mul,mul_zero] using h
  exact h'.comp (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)

theorem boundary_interval_discrepancy
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc 1 2 →
      |(primeMeasure w 2).real J-(referenceMeasure 1 2).real J| ≤ boundaryPrimeError c C w := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw J hJ hsub
  have hw1 : 1 < w := hw₀.trans_le hw
  apply orderConnected_measure_discrepancy (primeMeasure w 2) (referenceMeasure 1 2) 1 2
    (boundaryPrimeError c C w) (by unfold boundaryPrimeError; positivity) _ hJ hsub
  intro a b ha hab hb
  have hall (lc rc : Bool) :
      |(primeMeasure w 2).real {x | intervalGuard lc rc a b x}-
        (referenceMeasure 1 2).real {x | intervalGuard lc rc a b x}| ≤ boundaryPrimeError c C w := by
    rw [primeMeasure_interval hw1 hb,referenceMeasure_interval (by norm_num : (0:ℝ)<1) ha hab hb]
    have hh := h w hw a b (by linarith) hab lc rc
    have hs : Real.sqrt (Real.log w) ≤ Real.sqrt (a*Real.log w) := by
      apply Real.sqrt_le_sqrt
      have hlog := (Real.log_pos hw1).le
      nlinarith
    have he : Real.exp (-c*Real.sqrt (a*Real.log w)) ≤ Real.exp (-c*Real.sqrt (Real.log w)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hh.trans (mul_le_mul_of_nonneg_left he hC.le)
  exact ⟨hall true true,hall true false,hall false true,hall false false⟩

theorem reference_unit_interval_mass : (referenceMeasure 1 2).real (Icc 1 2)=Real.log 2 := by
  have h := referenceMeasure_interval (u:=1) (v:=2) (a:=1) (b:=2)
    (by norm_num) le_rfl (by norm_num) le_rfl true true
  simpa only [intervalGuard,ite_true,Real.log_one,sub_zero] using! h

theorem boundary_measure_control
    (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w →
      (primeMeasure w 2).real (Icc 1 2) ≤ 1 ∧
      ∀ J : Set ℝ,J.OrdConnected → J ⊆ Icc 1 2 →
        |(primeMeasure w 2).real J-(referenceMeasure 1 2).real J| ≤ boundaryPrimeError c C w := by
  obtain ⟨c,C,wH,hc,hC,hwH,h⟩ := boundary_interval_discrepancy hprime
  have hlog : Real.log 2 < 1 := by
    have hh := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
    norm_num at hh
    exact hh
  have he := (boundaryPrimeError_tendsto_zero hc C).eventually
    (Iio_mem_nhds (by linarith : (0:ℝ)<1-Real.log 2))
  obtain ⟨wE,hwE⟩ := eventually_atTop.mp he
  refine ⟨c,C,max wH wE,hc,hC,hwH.trans_le (le_max_left _ _),?_⟩
  intro w hw
  have hwh : wH ≤ w := (le_max_left _ _).trans hw
  have hwe := hwE w ((le_max_right _ _).trans hw)
  refine ⟨?_,h w hwh⟩
  have hm := h w hwh (Icc 1 2) ordConnected_Icc (subset_refl _)
  rw [reference_unit_interval_mass] at hm
  have hmass := (abs_le.mp hm).2
  change boundaryPrimeError c C w < 1-Real.log 2 at hwe
  linarith

end ErdosContinuousBoundary

end

end Erdos970
end OAI
namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosContinuousBoundary
open ErdosMonotoneQuadrature

theorem lipschitz_add_linear_monotone {g : ℝ → ℝ} {L : NNReal}
    (hg : LipschitzOnWith L g (Icc 1 2)) :
    MonotoneOn (fun x => g x+(L:ℝ)*x) (Icc 1 2) := by
  intro x hx y hy hxy
  have h := hg.dist_le_mul x hx y hy
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)] at h
  have hle := le_abs_self (g x-g y)
  dsimp only
  nlinarith

theorem lipschitz_measure_discrepancy
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (g : ℝ → ℝ) (L : NNReal) (D E : ℝ) (hD : 0 ≤ D)
    (hg : LipschitzOnWith L g (Icc 1 2)) (hbound : ∀ x ∈ Icc 1 2,|g x| ≤ D)
    (hd : ∀ S : Set ℝ,S.OrdConnected → S ⊆ Icc 1 2 → |μ.real S-ν.real S| ≤ E)
    {J : Set ℝ} (hJ : J.OrdConnected) (hsub : J ⊆ Icc 1 2) :
    |(∫ x in J,g x ∂μ)-(∫ x in J,g x ∂ν)| ≤ 3*E*(D+4*(L:ℝ)) := by
  let A : ℝ → ℝ := fun x => g x+(L:ℝ)*x
  let B : ℝ → ℝ := fun x => (L:ℝ)*x
  have hL : 0 ≤ (L:ℝ) := L.property
  have hA : MonotoneOn A (Icc 1 2) := lipschitz_add_linear_monotone hg
  have hB : MonotoneOn B (Icc 1 2) := fun x _ y _ hxy => mul_le_mul_of_nonneg_left hxy hL
  have hBb : ∀ x ∈ Icc 1 2,|B x| ≤ 2*(L:ℝ) := by
    intro x hx
    rw [abs_of_nonneg (mul_nonneg hL (by linarith [hx.1]))]
    nlinarith [hx.2]
  have hAb : ∀ x ∈ Icc 1 2,|A x| ≤ D+2*(L:ℝ) := by
    intro x hx
    exact (abs_add_le _ _).trans (add_le_add (hbound x hx) (hBb x hx))
  have hqa := signed_monotone_integral_discrepancy μ ν 1 2 (D+2*(L:ℝ)) E
    (by positivity) A (Or.inl hA) hAb hd hJ hsub
  have hqb := signed_monotone_integral_discrepancy μ ν 1 2 (2*(L:ℝ)) E
    (by positivity) B (Or.inl hB) hBb hd hJ hsub
  have hAm : IntegrableOn A J μ := (hA.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hAn : IntegrableOn A J ν := (hA.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hBm : IntegrableOn B J μ := (hB.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have hBn : IntegrableOn B J ν := (hB.integrableOn_isCompact isCompact_Icc).mono_set hsub
  have he : g = fun x => A x-B x := by funext x; dsimp [A,B]; ring
  have heq : (∫ x in J,g x ∂μ)-(∫ x in J,g x ∂ν) =
      ((∫ x in J,A x ∂μ)-(∫ x in J,A x ∂ν))-
        ((∫ x in J,B x ∂μ)-(∫ x in J,B x ∂ν)) := by
    rw [he,integral_sub hAm hBm,integral_sub hAn hBn]
    ring
  rw [heq]
  calc
    _ ≤ |(∫ x in J,A x ∂μ)-(∫ x in J,A x ∂ν)|+
        |(∫ x in J,B x ∂μ)-(∫ x in J,B x ∂ν)| := abs_sub _ _
    _ ≤ 3*E*(D+2*(L:ℝ))+3*E*(2*(L:ℝ)) := add_le_add hqa hqb
    _ = _ := by ring

end ErdosContinuousBoundary

end

end Erdos970

end OAI

namespace OAI.Erdos970
section
namespace NumberTheoryLean.FinitePathGeometry

inductive Side | even | odd deriving DecidableEq

def Side.flip : Side → Side | .even => .odd | .odd => .even

end NumberTheoryLean.FinitePathGeometry
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.HarmonicPrimeMeasure

lemma exponent_lt_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    Real.log p / Real.log w < t ↔ p < w ^ t := by
  rw [div_lt_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff hp (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t)]

lemma le_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t ≤ Real.log p / Real.log w ↔ w ^ t ≤ p := by
  rw [le_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]

lemma lt_exponent_iff {w p t : ℝ} (hw : 1 < w) (hp : 0 < p) :
    t < Real.log p / Real.log w ↔ w ^ t < p := by
  rw [lt_div_iff₀ (Real.log_pos hw), ← Real.log_rpow (lt_trans zero_lt_one hw) t,
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hw) t) hp]


end ErdosPrimeInputs.HarmonicPrimeMeasure
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.PrimePrefixMass
open Finset
noncomputable def primesBetween (a b : ℝ) : Finset ℕ :=
  (Nat.primesLE ⌊b⌋₊).filter (fun p => a < (p : ℝ))

def decreasingPrefixes (s : Finset ℕ) : Finset (List ℕ) :=
  s.powerset.image (fun t => t.sort (· ≥ ·))

noncomputable def prefixWeight (l : List ℕ) : ℝ := (l.map (fun p : ℕ => (p : ℝ)⁻¹)).prod

lemma mem_decreasingPrefixes {s : Finset ℕ} {l : List ℕ} :
    l ∈ decreasingPrefixes s ↔ l.Pairwise (· > ·) ∧ ∀ p ∈ l, p ∈ s := by
  constructor
  · intro hl
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hl
    refine ⟨t.sortedGT_sort.pairwise, ?_⟩
    intro p hp
    apply (Finset.mem_powerset.mp ht)
    simpa using hp
  · rintro ⟨hp, hs⟩
    have hn : l.Nodup := hp.imp (fun h => ne_of_gt h)
    have hge : l.Pairwise (· ≥ ·) := hp.imp (fun h => le_of_lt h)
    apply Finset.mem_image.mpr
    refine ⟨l.toFinset, Finset.mem_powerset.mpr ?_, (List.toFinset_sort (· ≥ ·) hn).mpr hge⟩
    intro p hp
    exact hs p (List.mem_toFinset.mp hp)

lemma prefixWeight_nonneg (l : List ℕ) : 0 ≤ prefixWeight l := by
  unfold prefixWeight
  apply List.prod_nonneg
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  positivity
end ErdosPrimeInputs.PrimePrefixMass
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceAdmission
open FinitePathGeometry ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
def childAdmitted : Side → ℝ → ℝ → Prop
  | .even,_,_ => True
  | .odd,r,x => max (2*x) (x+2) ≤ r-x

noncomputable def admitted (w : ℝ) : Side → ℝ → List ℕ → Prop
  | _,_,[] => True
  | i,r,p::ps => childAdmitted i r (primeExponent w p) ∧ admitted w i.flip (r-primeExponent w p) ps

noncomputable def referencePrefixes (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : Finset (List ℕ) := by
  classical
  exact (decreasingPrefixes P).filter (admitted w i r)

noncomputable def referencePolynomial (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
  ∑ ps ∈ referencePrefixes w P i r,(-1:ℝ)^ps.length*prefixWeight ps

noncomputable def boundaryPrimes (w : ℝ) : Finset ℕ := primesBetween w (w^(2:ℝ))


end NumberTheoryLean.ReferenceAdmission
end
end OAI.Erdos970
namespace OAI

namespace Erdos970


section

namespace NumberTheoryLean.ReferencePruning
open scoped Classical
open ErdosPrimeInputs.PrimePrefixMass

noncomputable def suffixPrimes (P : Finset ℕ) (pre : List ℕ) : Finset ℕ :=
  P.filter (fun q => ∀ p ∈ pre,q < p)

theorem append_mem_decreasing_iff {P : Finset ℕ} {pre suf : List ℕ}
    (hpre : pre ∈ decreasingPrefixes P) :
    pre++suf ∈ decreasingPrefixes P ↔ suf ∈ decreasingPrefixes (suffixPrimes P pre) := by
  obtain ⟨hpp,hpm⟩ := mem_decreasingPrefixes.mp hpre
  constructor
  · intro h
    obtain ⟨hp,hm⟩ := mem_decreasingPrefixes.mp h
    obtain ⟨_,hs,hcross⟩ := List.pairwise_append.mp hp
    apply mem_decreasingPrefixes.mpr
    refine ⟨hs,?_⟩
    intro q hq
    apply Finset.mem_filter.mpr
    exact ⟨hm q (List.mem_append.mpr (Or.inr hq)),fun p hp => hcross p hp q hq⟩
  · intro h
    obtain ⟨hs,hm⟩ := mem_decreasingPrefixes.mp h
    apply mem_decreasingPrefixes.mpr
    refine ⟨List.pairwise_append.mpr ⟨hpp,hs,?_⟩,?_⟩
    · intro p hp q hq
      exact (Finset.mem_filter.mp (hm q hq)).2 p hp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hpm p hp
      · exact (Finset.mem_filter.mp (hm p hp)).1

noncomputable def completions (P : Finset ℕ) (pre : List ℕ) : Finset (List ℕ) :=
  (decreasingPrefixes (suffixPrimes P pre)).image (fun suf => pre++suf)

end NumberTheoryLean.ReferencePruning

end

end Erdos970

end OAI

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferencePrefixRecurrence

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferencePruning
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

noncomputable def nonemptyPrefixes (P : Finset ℕ) : Finset (List ℕ) :=
  (decreasingPrefixes P).filter (fun ps => ps ≠ [])

theorem singleton_prefix_mem {P : Finset ℕ} {p : ℕ} (hp : p ∈ P) : [p] ∈ decreasingPrefixes P := by
  apply mem_decreasingPrefixes.mpr
  exact ⟨by simp,by intro q hq; simpa using List.mem_singleton.mp hq ▸ hp⟩

theorem nonempty_eq_first_completions (P : Finset ℕ) :
    nonemptyPrefixes P=P.biUnion (fun p => completions P [p]) := by
  ext ps
  constructor
  · intro hp
    obtain ⟨hpD,hne⟩ := Finset.mem_filter.mp hp
    cases ps with
    | nil => exact False.elim (hne rfl)
    | cons p ps =>
      have hpP : p ∈ P := (mem_decreasingPrefixes.mp hpD).2 p (by simp)
      have ht := (append_mem_decreasing_iff (singleton_prefix_mem hpP)).mp hpD
      exact Finset.mem_biUnion.mpr ⟨p,hpP,Finset.mem_image.mpr ⟨ps,ht,rfl⟩⟩
  · intro hp
    obtain ⟨p,hpP,hps⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨tail,htail,rfl⟩ := Finset.mem_image.mp hps
    exact Finset.mem_filter.mpr ⟨(append_mem_decreasing_iff (singleton_prefix_mem hpP)).mpr htail,by simp⟩

theorem first_completions_disjoint (P : Finset ℕ) :
    (P:Set ℕ).PairwiseDisjoint (fun p => completions P [p]) := by
  intro p _hp q _hq hne
  apply Finset.disjoint_left.mpr
  intro ps hp hq
  obtain ⟨sp,_hsp,he⟩ := Finset.mem_image.mp hp
  obtain ⟨sq,_hsq,hf⟩ := Finset.mem_image.mp hq
  have hh := he.trans hf.symm
  simp only [List.singleton_append] at hh
  exact hne (List.cons.inj hh).1

theorem sum_decreasing_by_first (P : Finset ℕ) (F : List ℕ → ℝ) :
    (∑ ps ∈ decreasingPrefixes P,F ps)=F []+
      ∑ p ∈ P,∑ ps ∈ decreasingPrefixes (P.filter (fun q => q<p)),F (p::ps) := by
  have he : (decreasingPrefixes P).filter (fun ps => ps=[])= {[]} := by
    ext ps
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro h
      subst ps
      exact ⟨mem_decreasingPrefixes.mpr ⟨by simp,by simp⟩,rfl⟩
  have hs := Finset.sum_filter_add_sum_filter_not (decreasingPrefixes P) (fun ps => ps=[]) F
  rw [he,Finset.sum_singleton] at hs
  change F []+(∑ ps ∈ nonemptyPrefixes P,F ps)=(∑ ps ∈ decreasingPrefixes P,F ps) at hs
  rw [← hs,nonempty_eq_first_completions,Finset.sum_biUnion (first_completions_disjoint P)]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  unfold completions
  rw [Finset.sum_image]
  · have hsuf : suffixPrimes P [p]=P.filter (fun q => q<p) := by simp [suffixPrimes]
    rw [hsuf]
    apply Finset.sum_congr rfl
    intro ps _
    rfl
  · intro a _ b _ h
    exact List.append_cancel_left h


end NumberTheoryLean.ReferencePrefixRecurrence
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceProductsBasics
open ErdosPrimeInputs.PrimePrefixMass
noncomputable def availablePrimes (a x : ℝ) (closed : Bool) : Finset ℕ :=
  (primesBetween a x).filter (fun p => closed=true ∨ (p:ℝ)<x)

@[simp] theorem availablePrimes_closed (a x : ℝ) : availablePrimes a x true=primesBetween a x := by
  simp [availablePrimes]


end NumberTheoryLean.ReferenceProductsBasics
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.PrimeTiltGeometry

noncomputable def capGuard (closed : Bool) (cap x : ℝ) : Prop :=
  if closed then x ≤ cap else x < cap


end NumberTheoryLean.PrimeTiltGeometry
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace NumberTheoryLean.ReferenceSourcePrimeSets
open Finset PrimeTiltGeometry ReferenceAdmission ReferenceProductsBasics ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
noncomputable def sourcePrimes (w b : ℝ) (closed : Bool) : Finset ℕ := availablePrimes w (w^b) closed
theorem availablePrimes_membership {a x : ℝ} (hx : 0 ≤ x) (closed : Bool) (p : ℕ) :
    p ∈ availablePrimes a x closed ↔ p.Prime ∧ a<(p:ℝ) ∧ (if closed then (p:ℝ) ≤ x else (p:ℝ)<x) := by
  simp only [availablePrimes,primesBetween,Finset.mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hx]
  cases closed
  · simp only [Bool.false_eq_true,false_or,ite_false]
    constructor
    · rintro ⟨⟨⟨_,hp⟩,ha⟩,hx⟩
      exact ⟨hp,ha,hx⟩
    · rintro ⟨hp,ha,hx⟩
      exact ⟨⟨⟨hx.le,hp⟩,ha⟩,hx⟩
  · simp only [true_or,ite_true,and_true]
    tauto

theorem sourcePrimes_membership {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (p : ℕ) :
    p ∈ sourcePrimes w b closed ↔ p.Prime ∧ 1<primeExponent w p ∧ capGuard closed b (primeExponent w p) := by
  rw [sourcePrimes,availablePrimes_membership (Real.rpow_pos_of_pos (by linarith : 0 < w) b).le]
  constructor
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · exact (lt_exponent_iff hw hp0).mpr (by simpa only [Real.rpow_one] using hlo)
    · cases closed with
      | false => exact (exponent_lt_iff hw hp0).mpr hhi
      | true => exact (exponent_le_iff hw hp0).mpr hhi
  · rintro ⟨hp,hlo,hhi⟩
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    refine ⟨hp,?_,?_⟩
    · simpa only [Real.rpow_one] using (lt_exponent_iff hw hp0).mp hlo
    · cases closed with
      | false => exact (exponent_lt_iff hw hp0).mp hhi
      | true => exact (exponent_le_iff hw hp0).mp hhi

theorem rpow_primeExponent {w : ℝ} (hw : 1 < w) {p : ℕ} (hp : p.Prime) :
    w^primeExponent w p=(p:ℝ) := by
  have hw0 : 0 < w := by linarith
  rw [Real.rpow_def_of_pos hw0]
  have he : Real.log w*primeExponent w p=Real.log p := by
    unfold primeExponent
    field_simp [ne_of_gt (Real.log_pos hw)]
  rw [he,Real.exp_log (by exact_mod_cast hp.pos)]

theorem sourcePrimes_at_selected {w b : ℝ} (hw : 1 < w) (closed : Bool) {p : ℕ}
    (hp : p ∈ sourcePrimes w b closed) :
    sourcePrimes w (primeExponent w p) false=(sourcePrimes w b closed).filter (fun q => q<p) := by
  have hpM := (sourcePrimes_membership hw b closed p).mp hp
  have hpCap : primeExponent w p ≤ b := by
    cases closed with
    | false => exact hpM.2.2.le
    | true => exact hpM.2.2
  ext q
  rw [sourcePrimes_membership hw,Finset.mem_filter,sourcePrimes_membership hw]
  constructor
  · rintro ⟨hq,hqLo,hqCap⟩
    have hqCap' : primeExponent w q < primeExponent w p := hqCap
    have hqP : q<p := by
      have hreal := (exponent_lt_iff hw (by exact_mod_cast hq.pos)).mp hqCap'
      rw [rpow_primeExponent hw hpM.1] at hreal
      exact_mod_cast hreal
    refine ⟨⟨hq,hqLo,?_⟩,hqP⟩
    cases closed with
    | false => exact hqCap'.trans_le hpCap
    | true => exact hqCap'.le.trans hpCap
  · rintro ⟨⟨hq,hqLo,_hqCap⟩,hqp⟩
    refine ⟨hq,hqLo,?_⟩
    apply (exponent_lt_iff hw (by exact_mod_cast hq.pos)).mpr
    rw [rpow_primeExponent hw hpM.1]
    exact_mod_cast hqp


end NumberTheoryLean.ReferenceSourcePrimeSets
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosContinuousBoundary
open Set NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
noncomputable def upperCutoff : Side → ℝ → ℝ → ℝ
  | .even,_,b => max 1 (min 2 b)
  | .odd,r,b => max 1 (min (min 2 b) ((r-2)/2))

theorem upperCutoff_bounds (i : Side) (r b : ℝ) : 1 ≤ upperCutoff i r b ∧ upperCutoff i r b ≤ 2 := by
  cases i
  · exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
  · exact ⟨le_max_left _ _,max_le (by norm_num) ((min_le_left _ _).trans (min_le_left _ _))⟩

theorem upperCutoff_continuous (i : Side) :
    Continuous (fun p : ℝ×ℝ => upperCutoff i p.1 p.2) := by
  cases i <;> unfold upperCutoff <;> fun_prop

theorem upperCutoff_odd_small {r b : ℝ} (hr : r ≤ 4) : upperCutoff .odd r b=1 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (by linarith)

theorem strong_gate_below_two {r x : ℝ} (hx : x ≤ 2) :
    childAdmitted .odd r x ↔ x ≤ (r-2)/2 := by
  change max (2*x) (x+2) ≤ r-x ↔ x ≤ (r-2)/2
  rw [max_eq_right (by linarith : 2*x ≤ x+2)]
  constructor <;> intro h <;> linarith

theorem le_clipped_upper {x t : ℝ} (hx : 1 < x) : x ≤ max 1 t ↔ x ≤ t := by
  rw [le_max_iff]
  exact or_iff_right (not_le_of_gt hx)

theorem mem_upperCutoff (i : Side) (r b x : ℝ) :
    x ∈ Ioc 1 (upperCutoff i r b) ↔
      1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ childAdmitted i r x := by
  constructor
  · intro hx
    cases i with
    | even =>
      have h : x ≤ min 2 b := (le_clipped_upper hx.1).mp hx.2
      exact ⟨hx.1,(le_min_iff.mp h).1,(le_min_iff.mp h).2,trivial⟩
    | odd =>
      have h : x ≤ min (min 2 b) ((r-2)/2) := (le_clipped_upper hx.1).mp hx.2
      obtain ⟨hb,hgate⟩ := le_min_iff.mp h
      obtain ⟨hx2,hxb⟩ := le_min_iff.mp hb
      exact ⟨hx.1,hx2,hxb,(strong_gate_below_two hx2).mpr hgate⟩
  · rintro ⟨hx,hx2,hxb,hgate⟩
    refine ⟨hx,?_⟩
    cases i with
    | even => exact (le_clipped_upper hx).mpr (le_min hx2 hxb)
    | odd => exact (le_clipped_upper hx).mpr (le_min (le_min hx2 hxb) ((strong_gate_below_two hx2).mp hgate))

end ErdosContinuousBoundary
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry
theorem upperCutoff_b_lipschitz (i : Side) (r : ℝ) :
    LipschitzWith 1 (fun b => upperCutoff i r b) := by
  cases i with
  | even => exact (LipschitzWith.id.const_min (2:ℝ)).const_max 1
  | odd => exact ((LipschitzWith.id.const_min (2:ℝ)).min_const ((r-2)/2)).const_max 1

theorem upperCutoff_r_lipschitz (i : Side) (b : ℝ) :
    LipschitzWith 1 (fun r => upperCutoff i r b) := by
  cases i with
  | even =>
    apply LipschitzWith.of_dist_le_mul
    intro r s
    simp [upperCutoff]
  | odd =>
    have h : LipschitzWith 1 (fun r : ℝ => (r-2)/2) := by
      apply LipschitzWith.of_dist_le_mul
      intro r s
      simp only [Real.dist_eq,NNReal.coe_one,one_mul]
      have he : (r-2)/2-(s-2)/2=(r-s)/2 := by ring
      rw [he,abs_div]
      norm_num
    exact (h.const_min (min 2 b)).const_max 1

theorem upperCutoff_b_difference (i : Side) (r b c : ℝ) :
    |upperCutoff i r b-upperCutoff i r c| ≤ |b-c| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (upperCutoff_b_lipschitz i r).dist_le_mul b c

theorem upperCutoff_r_difference (i : Side) (b r s : ℝ) :
    |upperCutoff i r b-upperCutoff i s b| ≤ |r-s| := by
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (upperCutoff_r_lipschitz i b).dist_le_mul r s

end ErdosContinuousBoundary
end
end OAI.Erdos970
namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosContinuousBoundary

theorem integral_upper_difference_bound
    (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G)
    (a b D : ℝ) (ha : a ∈ Icc 1 2) (hD : 0 ≤ D)
    (hFG : ∀ x, |F x-G x| ≤ D) (hGb : ∀ x, |G x| ≤ 1) :
    |(∫ x in (1:ℝ)..a,F x)-(∫ x in (1:ℝ)..b,G x)| ≤ D+|a-b| := by
  have hs := intervalIntegral.integral_sub (hF.intervalIntegrable (μ:=volume) 1 a) (hG.intervalIntegrable (μ:=volume) 1 a)
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable (μ:=volume) 1 b) (hG.intervalIntegrable (μ:=volume) b a)
  have he : (∫ x in (1:ℝ)..a,F x)-(∫ x in (1:ℝ)..b,G x) =
      (∫ x in (1:ℝ)..a,F x-G x)+(∫ x in b..a,G x) := by
    rw [hs]
    linarith
  have hfirst := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=a)
    (f:=fun x => F x-G x) (C:=D) (fun x _ => by simpa only [Real.norm_eq_abs] using hFG x)
  have hsecond := intervalIntegral.norm_integral_le_of_norm_le_const (a:=b) (b:=a)
    (f:=G) (C:=1) (fun x _ => by simpa only [Real.norm_eq_abs] using hGb x)
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [ha.1] : 0 ≤ a-1)] at hfirst
  rw [Real.norm_eq_abs,one_mul] at hsecond
  have hfirst' : |∫ x in (1:ℝ)..a,F x-G x| ≤ D := by
    apply hfirst.trans
    nlinarith [ha.2]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hfirst' hsecond)

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970

section

open MeasureTheory Set
namespace ErdosContinuousBoundary

theorem continuous_variable_upper_integral
    (F : (ℝ×ℝ) → ℝ → ℝ) (hF : Continuous F.uncurry)
    (c : (ℝ×ℝ) → ℝ) (hc : Continuous c) :
    Continuous (fun p => ∫ x in (1:ℝ)..c p,F p x) := by
  let G : (ℝ×ℝ) → ℝ → ℝ := fun p t => F p ((c p-1)*t+1)
  have hG : Continuous G.uncurry := by
    change Continuous (F.uncurry ∘ (fun q : (ℝ×ℝ)×ℝ => (q.1,(c q.1-1)*q.2+1)))
    apply hF.comp
    exact continuous_fst.prodMk
      (((hc.comp continuous_fst).sub continuous_const).mul continuous_snd |>.add continuous_const)
  have hi : Continuous (fun p => ∫ t in Icc (0:ℝ) 1,G p t) :=
    continuous_parametric_integral_of_continuous hG isCompact_Icc
  have heq (p : ℝ×ℝ) : (c p-1)*(∫ t in Icc (0:ℝ) 1,G p t)=∫ x in (1:ℝ)..c p,F p x := by
    have h := intervalIntegral.smul_integral_comp_mul_add (a:=0) (b:=1) (fun x => F p x) (c p-1) 1
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),← integral_Icc_eq_integral_Ioc] at h
    simpa only [smul_eq_mul,mul_zero,zero_add,mul_one,sub_add_cancel,G] using h
  exact ((hc.sub continuous_const).mul hi).congr heq

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

noncomputable def boundaryTerm : ℕ → Side → ℝ → ℝ → ℝ
  | 0,_,_,_ => 1
  | n+1,i,r,b => ∫ x in (1:ℝ)..upperCutoff i r b,boundaryTerm n i.flip (r-x) x/(max 1 x)

theorem boundaryTerm_continuous (n : ℕ) (i : Side) :
    Continuous (fun p : ℝ×ℝ => boundaryTerm n i p.1 p.2) := by
  induction n generalizing i with
  | zero => exact continuous_const
  | succ n ih =>
    let F : (ℝ×ℝ) → ℝ → ℝ := fun p x => boundaryTerm n i.flip (p.1-x) x/(max 1 x)
    have hchild : Continuous (fun q : (ℝ×ℝ)×ℝ => boundaryTerm n i.flip (q.1.1-q.2) q.2) :=
      (ih i.flip).comp ((continuous_fst.fst.sub continuous_snd).prodMk continuous_snd)
    have hden : Continuous (fun q : (ℝ×ℝ)×ℝ => (max 1 q.2)⁻¹) :=
      (continuous_const.max continuous_snd).inv₀ (fun q => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left 1 q.2)))
    have hF : Continuous F.uncurry := by
      have he : F.uncurry = (fun q : (ℝ×ℝ)×ℝ => boundaryTerm n i.flip (q.1.1-q.2) q.2) *
          (fun q => (max 1 q.2)⁻¹) := by
        funext ⟨p,x⟩
        exact div_eq_mul_inv _ _
      rw [he]
      exact hchild.mul hden
    exact continuous_variable_upper_integral F hF (fun p => upperCutoff i p.1 p.2) (upperCutoff_continuous i)

theorem boundaryTerm_reciprocal (n : ℕ) (i : Side) (r b : ℝ) :
    boundaryTerm (n+1) i r b =
      ∫ x in (1:ℝ)..upperCutoff i r b,boundaryTerm n i.flip (r-x) x/x := by
  change (∫ x in (1:ℝ)..upperCutoff i r b,boundaryTerm n i.flip (r-x) x/(max 1 x)) = _
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
  dsimp only
  rw [max_eq_right hx.1]

theorem boundaryTerm_odd_small (n : ℕ) {r b : ℝ} (hr : r ≤ 4) :
    boundaryTerm (n+1) .odd r b=0 := by
  rw [boundaryTerm,upperCutoff_odd_small hr,intervalIntegral.integral_same]

theorem boundaryTerm_depth_zero (n : ℕ) (i : Side) {r b : ℝ} (hr : r ≤ (n:ℝ)+1) :
    boundaryTerm (n+2) i r b=0 := by
  induction n generalizing i r b with
  | zero =>
    cases i with
    | odd => exact boundaryTerm_odd_small 1 (by norm_num at hr; linarith)
    | even =>
      rw [boundaryTerm]
      calc
        _ = ∫ _x in (1:ℝ)..upperCutoff .even r b,(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (upperCutoff_bounds .even r b).1] at hx
          dsimp only [Side.flip]
          rw [boundaryTerm_odd_small 0 (by norm_num at hr; linarith [hx.1]),zero_div]
        _ = 0 := by simp
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,boundaryTerm]
    calc
      _ = ∫ _x in (1:ℝ)..upperCutoff i r b,(0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le (upperCutoff_bounds i r b).1] at hx
        dsimp only
        have hchild : r-x ≤ (n:ℝ)+1 := by push_cast at hr; linarith [hx.1]
        rw [ih i.flip hchild,zero_div]
      _ = 0 := by simp

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

noncomputable def boundaryIntegrand (n : ℕ) (i : Side) (r x : ℝ) : ℝ :=
  boundaryTerm n i.flip (r-x) x/(max 1 x)

theorem boundaryIntegrand_continuous (n : ℕ) (i : Side) (r : ℝ) :
    Continuous (boundaryIntegrand n i r) := by
  have hc : Continuous (fun x : ℝ => boundaryTerm n i.flip (r-x) x) :=
    (boundaryTerm_continuous n i.flip).comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  have hd : Continuous (fun x : ℝ => (max 1 x)⁻¹) :=
    (continuous_const.max continuous_id).inv₀ (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left 1 x)))
  have he : boundaryIntegrand n i r = (fun x => boundaryTerm n i.flip (r-x) x)*(fun x => (max 1 x)⁻¹) := by
    funext x
    exact div_eq_mul_inv _ _
  rw [he]
  exact hc.mul hd

theorem boundaryTerm_abs_le_one (n : ℕ) (i : Side) (r b : ℝ) : |boundaryTerm n i r b| ≤ 1 := by
  induction n generalizing i r b with
  | zero => norm_num [boundaryTerm]
  | succ n ih =>
    have hf (x : ℝ) : |boundaryTerm n i.flip (r-x) x/(max 1 x)| ≤ 1 := by
      have hd : 0 < max (1:ℝ) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      rw [abs_div,abs_of_pos hd]
      exact (div_le_one hd).mpr ((ih i.flip (r-x) x).trans (le_max_left 1 x))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=upperCutoff i r b)
      (C:=1) (f:=fun x => boundaryTerm n i.flip (r-x) x/(max 1 x))
      (fun x _ => by simpa only [Real.norm_eq_abs] using hf x)
    have hc := upperCutoff_bounds i r b
    change |boundaryTerm (n+1) i r b| ≤ 1
    rw [Real.norm_eq_abs,one_mul,abs_of_nonneg (by linarith : 0 ≤ upperCutoff i r b-1)] at h
    exact h.trans (by linarith)

theorem boundaryIntegrand_abs_le_one (n : ℕ) (i : Side) (r x : ℝ) :
    |boundaryIntegrand n i r x| ≤ 1 := by
  have hd : 0 < max (1:ℝ) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  rw [boundaryIntegrand,abs_div,abs_of_pos hd]
  exact (div_le_one hd).mpr ((boundaryTerm_abs_le_one n i.flip (r-x) x).trans (le_max_left 1 x))

end ErdosContinuousBoundary

end

section

namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

theorem boundaryTerm_r_difference (n : ℕ) (i : Side) (b r s : ℝ) :
    |boundaryTerm n i r b-boundaryTerm n i s b| ≤ (n:ℝ)*|r-s| := by
  induction n generalizing i b r s with
  | zero => simp [boundaryTerm]
  | succ n ih =>
    let D : ℝ := (n:ℝ)*|r-s|
    have hD : 0 ≤ D := by dsimp [D]; positivity
    have hFG (x : ℝ) : |boundaryIntegrand n i r x-boundaryIntegrand n i s x| ≤ D := by
      have hd : 0 < max (1:ℝ) x := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hnum := ih i.flip x (r-x) (s-x)
      have he : (r-x)-(s-x)=r-s := by ring
      rw [he] at hnum
      unfold boundaryIntegrand
      rw [← sub_div,abs_div,abs_of_pos hd]
      exact (div_le_div_of_nonneg_right hnum hd.le).trans (div_le_self hD (le_max_left 1 x))
    have h := integral_upper_difference_bound
      (boundaryIntegrand n i r) (boundaryIntegrand n i s)
      (boundaryIntegrand_continuous n i r) (boundaryIntegrand_continuous n i s)
      (upperCutoff i r b) (upperCutoff i s b) D (upperCutoff_bounds i r b) hD hFG
      (boundaryIntegrand_abs_le_one n i s)
    have hc := upperCutoff_r_difference i b r s
    have hh : |boundaryTerm (n+1) i r b-boundaryTerm (n+1) i s b| ≤ D+|r-s| :=
      h.trans (add_le_add le_rfl hc)
    simpa only [D,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using hh

theorem boundaryTerm_b_difference (n : ℕ) (i : Side) (r b c : ℝ) :
    |boundaryTerm n i r b-boundaryTerm n i r c| ≤ |b-c| := by
  cases n with
  | zero => simp [boundaryTerm]
  | succ n =>
    have h := integral_upper_difference_bound
      (boundaryIntegrand n i r) (boundaryIntegrand n i r)
      (boundaryIntegrand_continuous n i r) (boundaryIntegrand_continuous n i r)
      (upperCutoff i r b) (upperCutoff i r c) 0 (upperCutoff_bounds i r b) le_rfl
      (by intro x; simp) (boundaryIntegrand_abs_le_one n i r)
    have hh : |boundaryTerm (n+1) i r b-boundaryTerm (n+1) i r c| ≤
        |upperCutoff i r b-upperCutoff i r c| := by simpa only [zero_add] using! h
    exact hh.trans (upperCutoff_b_difference i r b c)

theorem boundaryTerm_child_lipschitz (n : ℕ) (i : Side) (r : ℝ) :
    LipschitzWith ((n:NNReal)+1) (fun x => boundaryTerm n i (r-x) x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
  have h1 := boundaryTerm_r_difference n i x (r-x) (r-y)
  have he : (r-x)-(r-y)=-(x-y) := by ring
  rw [he,abs_neg] at h1
  have h2 := boundaryTerm_b_difference n i (r-y) x y
  calc
    _ = |(boundaryTerm n i (r-x) x-boundaryTerm n i (r-y) x)+
        (boundaryTerm n i (r-y) x-boundaryTerm n i (r-y) y)| := by congr 1; ring
    _ ≤ |boundaryTerm n i (r-x) x-boundaryTerm n i (r-y) x|+
        |boundaryTerm n i (r-y) x-boundaryTerm n i (r-y) y| := abs_add_le _ _
    _ ≤ (n:ℝ)*|x-y|+|x-y| := add_le_add h1 h2
    _ = _ := by ring

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
open ErdosMonotoneQuadrature

def boundaryGateSet (i : Side) (r b : ℝ) (closed : Bool) : Set ℝ :=
  {x | 1 < x ∧ x ≤ 2 ∧ (if closed then x ≤ b else x < b) ∧ childAdmitted i r x}

theorem boundaryGateSet_closed (i : Side) (r b : ℝ) :
    boundaryGateSet i r b true=Ioc 1 (upperCutoff i r b) := by
  ext x
  exact (mem_upperCutoff i r b x).symm

theorem boundaryGateSet_open_inter (i : Side) (r b : ℝ) :
    boundaryGateSet i r b false=Ioc 1 (upperCutoff i r b) ∩ Iio b := by
  rw [← boundaryGateSet_closed]
  ext x
  change (1 < x ∧ x ≤ 2 ∧ x < b ∧ childAdmitted i r x) ↔
    (1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ childAdmitted i r x) ∧ x < b
  constructor
  · rintro ⟨h1,h2,hb,hg⟩
    exact ⟨⟨h1,h2,hb.le,hg⟩,hb⟩
  · rintro ⟨⟨h1,h2,_hb,hg⟩,hb⟩
    exact ⟨h1,h2,hb,hg⟩

theorem boundaryGateSet_open_diff (i : Side) (r b : ℝ) :
    boundaryGateSet i r b false=Ioc 1 (upperCutoff i r b) \ {b} := by
  rw [← boundaryGateSet_closed]
  ext x
  change (1 < x ∧ x ≤ 2 ∧ x < b ∧ childAdmitted i r x) ↔
    (1 < x ∧ x ≤ 2 ∧ x ≤ b ∧ childAdmitted i r x) ∧ x ≠ b
  constructor
  · rintro ⟨h1,h2,hb,hg⟩
    exact ⟨⟨h1,h2,hb.le,hg⟩,ne_of_lt hb⟩
  · rintro ⟨⟨h1,h2,hb,hg⟩,hne⟩
    exact ⟨h1,h2,lt_of_le_of_ne hb hne,hg⟩

theorem boundaryGateSet_orderConnected (i : Side) (r b : ℝ) (closed : Bool) :
    (boundaryGateSet i r b closed).OrdConnected := by
  cases closed with
  | false => rw [boundaryGateSet_open_inter]; exact ordConnected_Ioc.inter ordConnected_Iio
  | true => rw [boundaryGateSet_closed]; exact ordConnected_Ioc

theorem boundaryGateSet_subset (i : Side) (r b : ℝ) (closed : Bool) :
    boundaryGateSet i r b closed ⊆ Icc 1 2 := fun _ hx => ⟨hx.1.le,hx.2.1⟩

theorem boundary_reference_integral (g : ℝ → ℝ) {J : Set ℝ}
    (hJ : MeasurableSet J) (hsub : J ⊆ Icc 1 2) :
    (∫ x in J,g x ∂referenceMeasure 1 2)=∫ x in J,g x/x := by
  rw [referenceMeasure,reciprocalMeasure_integral _ (by norm_num : (0:ℝ)<1) _ hJ,
    Measure.restrict_restrict hJ,inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun hJ
  intro x hx
  dsimp only
  rw [reciprocalWeight_eq (hsub hx).1]
  simp only [div_eq_mul_inv,mul_comm]

theorem boundaryTerm_gate_integral (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool) :
    (∫ x in boundaryGateSet i r b closed,boundaryTerm n i.flip (r-x) x ∂referenceMeasure 1 2)=
      boundaryTerm (n+1) i r b := by
  rw [boundary_reference_integral _ (boundaryGateSet_orderConnected i r b closed).measurableSet
    (boundaryGateSet_subset i r b closed),boundaryTerm_reciprocal,
    intervalIntegral.integral_of_le (upperCutoff_bounds i r b).1]
  cases closed with
  | true => rw [boundaryGateSet_closed]
  | false =>
    rw [boundaryGateSet_open_diff]
    exact setIntegral_congr_set (sdiff_null_ae_eq_self (measure_singleton b))

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

open _root_.MeasureTheory _root_.Set _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open NumberTheoryLean.FinitePathGeometry

noncomputable def truncatedReference (N : ℕ) (i : Side) (r b : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,(-1:ℝ)^n*boundaryTerm n i r b

theorem boundaryTerm_zero_of_index (n : ℕ) (hn : 2 ≤ n) (i : Side) {r b : ℝ}
    (hr : r ≤ (n:ℝ)-1) : boundaryTerm n i r b=0 := by
  have he : n=(n-2)+2 := by omega
  rw [he]
  apply boundaryTerm_depth_zero
  have hc : ((n-2:ℕ):ℝ)=(n:ℝ)-2 := by rw [Nat.cast_sub hn]; norm_num
  linarith

theorem truncatedReference_stable {N M : ℕ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (i : Side) {r b : ℝ} (hr : r ≤ (N:ℝ)-1) :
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

noncomputable def boundaryReference (i : Side) (r b : ℝ) : ℝ :=
  truncatedReference (referenceDepth r) i r b

theorem boundaryReference_eq_truncated (N : ℕ) (hN : 2 ≤ N) (i : Side)
    {r b : ℝ} (hr : r ≤ (N:ℝ)-1) : boundaryReference i r b=truncatedReference N i r b := by
  unfold boundaryReference
  rcases le_total (referenceDepth r) N with h | h
  · exact truncatedReference_stable (referenceDepth_bounds r).1 h i (referenceDepth_bounds r).2
  · exact (truncatedReference_stable hN h i hr).symm

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.HarmonicPrimeAtomicMeasure NumberTheoryLean.HarmonicReferenceMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure

theorem boundary_prime_step_control (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ,w₀ ≤ w → (primeMeasure w 2).real (Icc 1 2) ≤ 1 ∧
      ∀ (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool),
        |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then
          (p:ℝ)⁻¹*boundaryTerm n i.flip (r-primeExponent w p) (primeExponent w p) else 0)-
          boundaryTerm (n+1) i r b| ≤ (12*(n:ℝ)+15)*boundaryPrimeError c C w := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := boundary_measure_control hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro w hw
  obtain ⟨hmass,hdiscr⟩ := h w hw
  refine ⟨hmass,?_⟩
  intro n i r b closed
  have hJ := boundaryGateSet_orderConnected i r b closed
  have hsub := boundaryGateSet_subset i r b closed
  let := referenceMeasure_finite (u:=1) (v:=2) (by norm_num)
  have hq := lipschitz_measure_discrepancy (primeMeasure w 2) (referenceMeasure 1 2)
    (fun x => boundaryTerm n i.flip (r-x) x) ((n:NNReal)+1) 1 (boundaryPrimeError c C w)
    (by norm_num) (boundaryTerm_child_lipschitz n i.flip r).lipschitzOnWith
    (fun x _ => boundaryTerm_abs_le_one n i.flip (r-x) x) hdiscr hJ hsub
  rw [primeMeasure_setIntegral w 2 _ hJ.measurableSet,boundaryTerm_gate_integral] at hq
  simp only [NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] at hq
  calc
    _ ≤ 3*boundaryPrimeError c C w*(1+4*((n:ℝ)+1)) := hq
    _ = _ := by ring

end ErdosContinuousBoundary

end

end Erdos970

end OAI
namespace OAI

namespace Erdos970


section

namespace NumberTheoryLean.DiscreteBoundaryTerms

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferencePruning ReferencePrefixRecurrence
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

noncomputable def D (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : ℝ :=
  ∑ ps ∈ (referencePrefixes w P i r).filter (fun ps => ps.length=n),prefixWeight ps

theorem D_sum (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) :
    D n w P i r=∑ ps ∈ decreasingPrefixes P,
      if admitted w i r ps ∧ ps.length=n then prefixWeight ps else 0 := by
  rw [D,referencePrefixes,Finset.filter_filter,Finset.sum_filter]

theorem D_zero (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) : D 0 w P i r=1 := by
  have he : (referencePrefixes w P i r).filter (fun ps => ps.length=0)={[]} := by
    ext ps
    simp only [Finset.mem_filter,List.length_eq_zero_iff,Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · intro hp
      subst ps
      refine ⟨Finset.mem_filter.mpr ⟨mem_decreasingPrefixes.mpr ⟨by simp,by simp⟩,trivial⟩,rfl⟩
  rw [D,he,Finset.sum_singleton]
  simp [prefixWeight]

theorem D_succ (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) :
    D (n+1) w P i r=∑ p ∈ P,if childAdmitted i r (primeExponent w p) then
      (p:ℝ)⁻¹*D n w (P.filter (fun q => q<p)) i.flip (r-primeExponent w p) else 0 := by
  rw [D_sum,sum_decreasing_by_first]
  have hempty : (if admitted w i r [] ∧ ([]:List ℕ).length=n+1 then prefixWeight [] else 0)=0 := by simp
  rw [hempty,zero_add]
  apply Finset.sum_congr rfl
  intro p _hp
  by_cases hc : childAdmitted i r (primeExponent w p)
  · rw [if_pos hc,D_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ps _hps
    simp only [admitted,hc,true_and,List.length_cons,Nat.add_right_cancel_iff]
    split_ifs <;> simp [prefixWeight]
  · simp [admitted,hc]

end NumberTheoryLean.DiscreteBoundaryTerms

end

section

namespace NumberTheoryLean.DiscreteBoundaryDepth

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission DiscreteBoundaryTerms
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

theorem odd_gate_impossible {w r : ℝ} {p : ℕ} (hp : 1 < primeExponent w p) (hr : r ≤ 4) :
    ¬childAdmitted .odd r (primeExponent w p) := by
  intro h
  have hh := (le_max_right (2*primeExponent w p) (primeExponent w p+2)).trans h
  nlinarith

theorem odd_term_zero (n : ℕ) (w : ℝ) (P : Finset ℕ) {r : ℝ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hr : r ≤ 4) : D (n+1) w P .odd r=0 := by
  rw [D_succ]
  apply Finset.sum_eq_zero
  intro p hp
  rw [if_neg (odd_gate_impossible (hP p hp) hr)]

theorem D_two_zero (w : ℝ) (P : Finset ℕ) (i : Side) {r : ℝ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hr : r ≤ 1) : D 2 w P i r=0 := by
  cases i with
  | odd => exact odd_term_zero 1 w P hP (by linarith)
  | even =>
    rw [show (2:ℕ)=1+1 from rfl,D_succ]
    apply Finset.sum_eq_zero
    intro p hp
    have ht : D 1 w (P.filter (fun q => q<p)) .odd (r-primeExponent w p)=0 :=
      odd_term_zero 0 w _ (fun q hq => hP q (Finset.mem_filter.mp hq).1) (by have hx := hP p hp; linarith)
    simp only [childAdmitted,ite_true,Side.flip,ht,mul_zero]

theorem D_vanish (n : ℕ) (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ)
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hr : r ≤ (n:ℝ)+1) : D (n+2) w P i r=0 := by
  induction n generalizing P i r with
  | zero => exact D_two_zero w P i hP (by simpa only [Nat.cast_zero,zero_add] using hr)
  | succ n ih =>
    rw [show n+1+2=(n+2)+1 by omega,D_succ]
    apply Finset.sum_eq_zero
    intro p hp
    have hx := hP p hp
    have hr' : r-primeExponent w p ≤ (n:ℝ)+1 := by
      push_cast at hr
      linarith
    have hz := ih (P:=P.filter (fun q => q<p)) (i:=i.flip) (r:=r-primeExponent w p)
      (fun q hq => hP q (Finset.mem_filter.mp hq).1) hr'
    simp only [hz,mul_zero,ite_self]

theorem prefixWeight_positive {w : ℝ} {P : Finset ℕ} {ps : List ℕ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hm : ∀ p ∈ ps,p ∈ P) : 0 < prefixWeight ps := by
  induction ps with
  | nil => simp [prefixWeight]
  | cons p ps ih =>
    have hp := hP p (hm p (by simp))
    have hp0 : p ≠ 0 := by
      intro he
      simp only [he,primeExponent,Nat.cast_zero,Real.log_zero,zero_div] at hp
      linarith
    have hpr : 0 < (p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
    have ht := ih (fun q hq => hm q (by simp [hq]))
    simpa only [prefixWeight,List.map_cons,List.prod_cons] using mul_pos (inv_pos.mpr hpr) ht

theorem D_positive_of_member {w r : ℝ} {P : Finset ℕ} {i : Side} {ps : List ℕ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hp : ps ∈ referencePrefixes w P i r) :
    0 < D ps.length w P i r := by
  apply Finset.sum_pos' (fun qs _ => prefixWeight_nonneg qs)
  refine ⟨ps,Finset.mem_filter.mpr ⟨hp,rfl⟩,?_⟩
  exact prefixWeight_positive hP (mem_decreasingPrefixes.mp (Finset.mem_filter.mp hp).1).2

theorem admitted_length_lt {w r : ℝ} {P : Finset ℕ} {i : Side} {N : ℕ}
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1)
    {ps : List ℕ} (hp : ps ∈ referencePrefixes w P i r) : ps.length<N := by
  by_contra hn
  have hlen : N ≤ ps.length := le_of_not_gt hn
  have hlen2 : 2 ≤ ps.length := hN.trans hlen
  have he : ps.length-2+2=ps.length := Nat.sub_add_cancel hlen2
  have hcast : (N:ℝ) ≤ (ps.length:ℝ) := by exact_mod_cast hlen
  have hecast : ((ps.length-2:ℕ):ℝ)+2=(ps.length:ℝ) := by exact_mod_cast he
  have hr' : r ≤ ((ps.length-2:ℕ):ℝ)+1 := by linarith
  have hz := D_vanish (ps.length-2) w P i r hP hr'
  rw [he] at hz
  have hpos := D_positive_of_member hP hp
  rw [hz] at hpos
  linarith

end NumberTheoryLean.DiscreteBoundaryDepth

end

section

namespace NumberTheoryLean.DiscreteBoundaryExpansion

open scoped Classical
open _root_.Finset
open FinitePathGeometry ReferenceAdmission DiscreteBoundaryTerms DiscreteBoundaryDepth
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure

theorem referencePolynomial_finite_sum (w : ℝ) (P : Finset ℕ) (i : Side) (r : ℝ) (N : ℕ)
    (hP : ∀ p ∈ P,1 < primeExponent w p) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1) :
    referencePolynomial w P i r=∑ n ∈ Finset.range N,(-1:ℝ)^n*D n w P i r := by
  have hmap : ∀ ps ∈ referencePrefixes w P i r,ps.length ∈ Finset.range N := by
    intro ps hp
    exact Finset.mem_range.mpr (admitted_length_lt hP hN hr hp)
  have hf := Finset.sum_fiberwise_of_maps_to (g:=List.length) hmap
    (fun ps : List ℕ => (-1:ℝ)^ps.length*prefixWeight ps)
  calc
    _ = ∑ n ∈ Finset.range N,∑ ps ∈ (referencePrefixes w P i r).filter (fun ps => ps.length=n),
        (-1:ℝ)^ps.length*prefixWeight ps := hf.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n _hn
      rw [D,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ps hp
      rw [(Finset.mem_filter.mp hp).2]

end NumberTheoryLean.DiscreteBoundaryExpansion

end

section

namespace NumberTheoryLean.ActualDiscreteBoundaryTerms

open scoped Classical

open _root_.Finset
open FinitePathGeometry ReferenceAdmission ReferenceProductsBasics ReferenceSourcePrimeSets
open DiscreteBoundaryTerms DiscreteBoundaryDepth DiscreteBoundaryExpansion
open ErdosPrimeInputs.HarmonicPrimeMeasure

noncomputable def actualD (n : ℕ) (w b : ℝ) (closed : Bool) (i : Side) (r : ℝ) : ℝ :=
  D n w (availablePrimes w (w^b) closed) i r

theorem actualD_zero (w b : ℝ) (closed : Bool) (i : Side) (r : ℝ) : actualD 0 w b closed i r=1 :=
  D_zero w _ i r

theorem selected_exponent_bounds {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) {p : ℕ}
    (hp : p ∈ availablePrimes w (w^b) closed) : 1 < primeExponent w p ∧ primeExponent w p ≤ b := by
  obtain ⟨_hp,hlo,hcap⟩ := (sourcePrimes_membership hw b closed p).mp hp
  refine ⟨hlo,?_⟩
  cases closed
  · exact hcap.le
  · exact hcap

theorem selected_available_set {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) {p : ℕ}
    (hp : p ∈ availablePrimes w (w^b) closed) :
    availablePrimes w (w^primeExponent w p) false=
      (availablePrimes w (w^b) closed).filter (fun q => q<p) :=
  sourcePrimes_at_selected hw closed hp

theorem actualD_succ (n : ℕ) {w : ℝ} (hw : 1 < w) (b : ℝ) (closed : Bool) (i : Side) (r : ℝ) :
    actualD (n+1) w b closed i r=
      ∑ p ∈ availablePrimes w (w^b) closed,if childAdmitted i r (primeExponent w p) then
        (p:ℝ)⁻¹*actualD n w (primeExponent w p) false i.flip (r-primeExponent w p) else 0 := by
  unfold actualD
  rw [D_succ]
  apply Finset.sum_congr rfl
  intro p hp
  rw [selected_available_set hw b closed hp]

theorem boundary_exponent_bounds {w b : ℝ} (hw : 1 < w) (_hb1 : 1 ≤ b) (hb2 : b ≤ 2) (closed : Bool) :
    ∀ p ∈ availablePrimes w (w^b) closed,1 < primeExponent w p ∧ primeExponent w p ≤ 2 := by
  intro p hp
  have h := selected_exponent_bounds hw b closed hp
  exact ⟨h.1,h.2.trans hb2⟩

theorem actual_reference_finite_sum {w b : ℝ} (hw : 1 < w) (hb1 : 1 ≤ b) (hb2 : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) (N : ℕ) (hN : 2 ≤ N) (hr : r ≤ (N:ℝ)-1) :
    referencePolynomial w (availablePrimes w (w^b) closed) i r=
      ∑ n ∈ Finset.range N,(-1:ℝ)^n*actualD n w b closed i r :=
  referencePolynomial_finite_sum w _ i r N (fun p hp => (boundary_exponent_bounds hw hb1 hb2 closed p hp).1) hN hr

end NumberTheoryLean.ActualDiscreteBoundaryTerms

end

section

open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.ReferenceProductsBasics NumberTheoryLean.ReferenceSourcePrimeSets
open NumberTheoryLean.ActualDiscreteBoundaryTerms NumberTheoryLean.HarmonicPrimeAtomicMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure

theorem available_boundary_subset {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2) (closed : Bool) :
    availablePrimes w (w^b) closed ⊆ Nat.primesLE ⌊w^(2:ℝ)⌋₊ := by
  intro p hp
  have hpm := (sourcePrimes_membership hw b closed p).mp hp
  have hx := (selected_exponent_bounds hw b closed hp).2.trans hb
  have hpReal := (exponent_le_iff hw (by exact_mod_cast hpm.1.pos)).mp hx
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (Real.rpow_pos_of_pos (by linarith : 0 < w) 2).le).mpr hpReal,hpm.1⟩

theorem boundary_gate_membership {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) {p : ℕ} (hp : p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊) :
    primeExponent w p ∈ boundaryGateSet i r b closed ↔
      p ∈ availablePrimes w (w^b) closed ∧ childAdmitted i r (primeExponent w p) := by
  have hprime := (Nat.mem_primesLE.mp hp).2
  constructor
  · intro h
    refine ⟨(sourcePrimes_membership hw b closed p).mpr ⟨hprime,h.1,?_⟩,h.2.2.2⟩
    exact h.2.2.1
  · rintro ⟨hP,hgate⟩
    have h := (sourcePrimes_membership hw b closed p).mp hP
    have hx2 := (selected_exponent_bounds hw b closed hP).2.trans hb
    exact ⟨h.2.1,hx2,h.2.2,hgate⟩

theorem available_gate_sum {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) (F : ℕ → ℝ) :
    (∑ p ∈ availablePrimes w (w^b) closed,if childAdmitted i r (primeExponent w p) then
      (p:ℝ)⁻¹*F p else 0) =
    ∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then
      (p:ℝ)⁻¹*F p else 0 := by
  have hsub := available_boundary_subset hw hb closed
  calc
    _ = ∑ p ∈ availablePrimes w (w^b) closed,if primeExponent w p ∈ boundaryGateSet i r b closed then
        (p:ℝ)⁻¹*F p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      have he : primeExponent w p ∈ boundaryGateSet i r b closed ↔ childAdmitted i r (primeExponent w p) := by
        rw [boundary_gate_membership hw hb closed i r (hsub hp)]
        simp only [hp,true_and]
      simp only [he]
    _ = _ := Finset.sum_subset hsub (by
      intro p hp hnot
      apply if_neg
      intro hgate
      exact hnot ((boundary_gate_membership hw hb closed i r hp).mp hgate).1)

theorem actualD_succ_gate_sum (n : ℕ) {w b : ℝ} (hw : 1 < w) (hb : b ≤ 2)
    (closed : Bool) (i : Side) (r : ℝ) :
    actualD (n+1) w b closed i r =
      ∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then
        (p:ℝ)⁻¹*actualD n w (primeExponent w p) false i.flip (r-primeExponent w p) else 0 := by
  rw [actualD_succ n hw b closed i r]
  exact available_gate_sum hw hb closed i r _

theorem prime_gate_sum_difference (w : ℝ) (i : Side) (r b : ℝ) (closed : Bool)
    (F G : ℕ → ℝ) (A : ℝ)
    (hFG : ∀ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,primeExponent w p ∈ boundaryGateSet i r b closed → |F p-G p| ≤ A) :
    |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then (p:ℝ)⁻¹*F p else 0)-
      (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ boundaryGateSet i r b closed then (p:ℝ)⁻¹*G p else 0)| ≤
      A*(primeMeasure w 2).real (boundaryGateSet i r b closed) := by
  rw [primeMeasure_real w 2 (boundaryGateSet_orderConnected i r b closed).measurableSet,Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p hp
  by_cases hg : primeExponent w p ∈ boundaryGateSet i r b closed
  · rw [if_pos hg,if_pos hg,if_pos hg,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹)]
    have h := mul_le_mul_of_nonneg_left (hFG p hp hg) (by positivity : 0 ≤ (p:ℝ)⁻¹)
    simpa only [mul_comm] using h
  · simp only [hg,ite_false,sub_self,abs_zero,mul_zero,le_refl]

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set _root_.Finset
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry
open NumberTheoryLean.ActualDiscreteBoundaryTerms NumberTheoryLean.HarmonicPrimeAtomicMeasure
open ErdosPrimeInputs.HarmonicPrimeMeasure

theorem actualD_uniform_approximation (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) : ∃ c C w₀ : ℝ,0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ (n : ℕ) (w : ℝ),w₀ ≤ w → ∀ (i : Side) (r b : ℝ) (closed : Bool),
      1 ≤ b → b ≤ 2 →
      |actualD n w b closed i r-boundaryTerm n i r b| ≤ 15*(n:ℝ)^2*boundaryPrimeError c C w := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,hControl⟩ := boundary_prime_step_control hprime
  refine ⟨c,C,w₀,hc,hC,hw₀,?_⟩
  intro n
  induction n with
  | zero =>
    intro w _hw i r b closed _hb1 _hb2
    rw [actualD_zero]
    norm_num [boundaryTerm]
  | succ n ih =>
    intro w hw i r b closed _hb1 hb2
    have hw1 : 1 < w := hw₀.trans_le hw
    obtain ⟨hMass,hStep⟩ := hControl w hw
    let E := boundaryPrimeError c C w
    have hE : 0 ≤ E := by dsimp [E,boundaryPrimeError]; positivity
    let A := 15*(n:ℝ)^2*E
    have hA : 0 ≤ A := by dsimp [A]; positivity
    let J := boundaryGateSet i r b closed
    let F : ℕ → ℝ := fun p => actualD n w (primeExponent w p) false i.flip (r-primeExponent w p)
    let G : ℕ → ℝ := fun p => boundaryTerm n i.flip (r-primeExponent w p) (primeExponent w p)
    have hFG : ∀ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,primeExponent w p ∈ J → |F p-G p| ≤ A := by
      intro p _hp hJ
      exact ih w hw i.flip (r-primeExponent w p) (primeExponent w p) false hJ.1.le hJ.2.1
    have hsum := prime_gate_sum_difference w i r b closed F G A hFG
    have hM : (primeMeasure w 2).real J ≤ 1 :=
      (measureReal_mono (boundaryGateSet_subset i r b closed)).trans hMass
    have hsum' :
        |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-
          (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*G p else 0)| ≤ A := by
      exact hsum.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hM hA)
    have hstep := hStep n i r b closed
    have heq := actualD_succ_gate_sum n hw1 hb2 closed i r
    rw [heq]
    calc
      _ ≤ A+(12*(n:ℝ)+15)*E := by
        have he :
            (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-boundaryTerm (n+1) i r b =
            ((∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-
              (∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*G p else 0))+
            ((∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*G p else 0)-boundaryTerm (n+1) i r b) := by ring
        change |(∑ p ∈ Nat.primesLE ⌊w^(2:ℝ)⌋₊,if primeExponent w p ∈ J then (p:ℝ)⁻¹*F p else 0)-boundaryTerm (n+1) i r b| ≤ _
        rw [he]
        exact (abs_add_le _ _).trans (add_le_add hsum' hstep)
      _ = (15*(n:ℝ)^2+(12*(n:ℝ)+15))*E := by dsimp [A]; ring
      _ ≤ 15*((n+1:ℕ):ℝ)^2*E := by
        apply mul_le_mul_of_nonneg_right _ hE
        push_cast
        nlinarith [Nat.cast_nonneg (α:=ℝ) n]

end ErdosContinuousBoundary

end

section

open _root_.MeasureTheory _root_.Set _root_.Finset _root_.Filter
open scoped Topology
namespace ErdosContinuousBoundary
open scoped Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open NumberTheoryLean.ReferenceProductsBasics NumberTheoryLean.ActualDiscreteBoundaryTerms

theorem finite_reference_error {c C w : ℝ} (hC : 0 ≤ C) (hw : 1 < w)
    (hterms : ∀ (n : ℕ) (i : Side) (r b : ℝ) (closed : Bool),1 ≤ b → b ≤ 2 →
      |actualD n w b closed i r-boundaryTerm n i r b| ≤ 15*(n:ℝ)^2*boundaryPrimeError c C w)
    (N : ℕ) (hN : 2 ≤ N) (i : Side) (r b : ℝ) (closed : Bool)
    (hr : r ≤ (N:ℝ)-1) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    |referencePolynomial w (availablePrimes w (w^b) closed) i r-boundaryReference i r b| ≤
      15*(N:ℝ)^3*boundaryPrimeError c C w := by
  rw [actual_reference_finite_sum hw hb1 hb2 closed i r N hN hr,
    boundaryReference_eq_truncated N hN i hr,truncatedReference,← Finset.sum_sub_distrib]
  have hE : 0 ≤ boundaryPrimeError c C w := by unfold boundaryPrimeError; positivity
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        |(-1:ℝ)^n*actualD n w b closed i r-(-1:ℝ)^n*boundaryTerm n i r b| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Finset.range N,15*(N:ℝ)^2*boundaryPrimeError c C w := by
      apply Finset.sum_le_sum
      intro n hn
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      apply (hterms n i r b closed hb1 hb2).trans
      have hnN : (n:ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.mp hn).le
      gcongr
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem uniform_boundary_reference_convergence (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ ∧ ∀ w : ℝ,w₀ ≤ w → ∀ (i : Side) (r b : ℝ) (closed : Bool),
      r ≤ R → 1 ≤ b → b ≤ 2 →
      |referencePolynomial w (availablePrimes w (w^b) closed) i r-boundaryReference i r b| ≤ eps := by
  obtain ⟨c,C,wD,hc,hC,hwD,hD⟩ := actualD_uniform_approximation hprime
  let N := referenceDepth R
  have hN : 2 ≤ N := (referenceDepth_bounds R).1
  have hdepth : R ≤ (N:ℝ)-1 := (referenceDepth_bounds R).2
  have ht := (boundaryPrimeError_tendsto_zero hc C).const_mul (15*(N:ℝ)^3)
  have he := ht.eventually (Iio_mem_nhds (by simpa only [mul_zero] using heps))
  obtain ⟨wE,hwE⟩ := eventually_atTop.mp he
  refine ⟨max wD wE,hwD.trans_le (le_max_left _ _),?_⟩
  intro w hw i r b closed hr hb1 hb2
  have hwd : wD ≤ w := (le_max_left _ _).trans hw
  have hwe := hwE w ((le_max_right _ _).trans hw)
  have hh := finite_reference_error hC.le (hwD.trans_le hwd)
    (fun n j s a cl ha1 ha2 => hD n w hwd j s a cl ha1 ha2)
    N hN i r b closed (hr.trans hdepth) hb1 hb2
  exact hh.trans hwe.le

theorem boundary_two_convergence (hprime : ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ ∧ ∀ w : ℝ,w₀ ≤ w → ∀ (i : Side) (r : ℝ),r ≤ R →
      |referencePolynomial w (boundaryPrimes w) i r-boundaryReference i r 2| ≤ eps := by
  obtain ⟨w₀,hw₀,h⟩ := uniform_boundary_reference_convergence hprime R eps heps
  refine ⟨w₀,hw₀,?_⟩
  intro w hw i r hr
  simpa only [availablePrimes_closed,boundaryPrimes] using h w hw i r 2 true hr (by norm_num) le_rfl

end ErdosContinuousBoundary

end

end Erdos970

end OAI

namespace OAI.Erdos970
section
namespace LocalBoundary
open ErdosPrimeInputs.HarmonicPrimeMeasure
def Harmonic : Prop := ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |harmonicMass w lc rc u v - (Real.log v - Real.log u)| ≤
        C * Real.exp (-c * Real.sqrt (u * Real.log w))
open Filter Topology Finset Real
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission
open ErdosPrimeInputs.PrimePrefixMass ErdosPrimeInputs.HarmonicPrimeMeasure
open NumberTheoryLean.ReferenceSourcePrimeSets
open ErdosContinuousBoundary

noncomputable def M (w : ℝ) := ∑ p ∈ boundaryPrimes w, (p:ℝ)⁻¹
noncomputable def V (w : ℝ) := ∏ p ∈ boundaryPrimes w, (1-(p:ℝ)⁻¹)

theorem band_mass_eq {w : ℝ} (hw : 1 < w) : M w = harmonicMass w false true 1 2 := by
  classical
  unfold M boundaryPrimes primesBetween harmonicMass
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have up : (p:ℝ) ≤ w^(2:ℝ) := (Nat.le_floor_iff (rpow_pos_of_pos (by linarith) _).le).mp (Nat.mem_primesLE.mp hp).1
  have he : ErdosPrimeInputs.PrimeEndpoints.intervalGuard false true 1 2 (primeExponent w p) ↔ w < p := by
    change (1 < log p/log w ∧ log p/log w ≤ 2) ↔ w < p
    rw [lt_exponent_iff hw hp0,exponent_le_iff hw hp0,Real.rpow_one,and_iff_left up]
  simp only [he]

theorem mass_tendsto (hp : Harmonic) : Tendsto M atTop (𝓝 (log 2)) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,h⟩ := hp
  have hl := boundaryPrimeError_tendsto_zero hc C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' 
    (by simpa using tendsto_const_nhds.sub hl : Tendsto (fun w => log 2 - boundaryPrimeError c C w) atTop (𝓝 (log 2)))
    (by simpa using tendsto_const_nhds.add hl : Tendsto (fun w => log 2 + boundaryPrimeError c C w) atTop (𝓝 (log 2)))
  all_goals
    filter_upwards [eventually_ge_atTop w₀] with w hw
    have he := h w hw 1 2 (by norm_num) (by norm_num) false true
    rw [← band_mass_eq (hw₀.trans_le hw),log_one,sub_zero,one_mul] at he
    dsimp only [boundaryPrimeError]
    obtain ⟨h1,h2⟩ := abs_le.mp he
    linarith

theorem band_product_limit (hp : Harmonic) : Tendsto V atTop (𝓝 (1/2)) := by
  let μ := fun p : ℕ => (p:ℝ)⁻¹
  have hM := mass_tendsto hp
  have hsmall : Tendsto (fun w : ℝ => (2/w)*M w) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,div_eq_mul_inv] using
      ((tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_inv_atTop_zero).mul hM
  have hh : Tendsto (fun w => log (V w) + M w) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hsmall
    filter_upwards [eventually_gt_atTop (2:ℝ)] with w hw
    have hbound p (h : p ∈ boundaryPrimes w) : 0 ≤ μ p ∧ μ p ≤ 1/w ∧ μ p < 1/2 := by
      have hwp : w < (p:ℝ) := (Finset.mem_filter.mp h).2
      dsimp [μ]
      refine ⟨by positivity,?_,?_⟩ <;> rw [one_div] <;> apply_rules [inv_anti₀,inv_strictAnti₀] <;> linarith
    have hn p (h : p ∈ boundaryPrimes w) : 1-μ p ≠ 0 := by linarith [(hbound p h).2.2]
    change |log (∏ p ∈ boundaryPrimes w,(1-μ p)) + ∑ p ∈ boundaryPrimes w, μ p| ≤ _
    rw [log_prod hn,← Finset.sum_add_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    dsimp only [M]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p h
    obtain ⟨hm,hw',hl⟩ := hbound p h
    have h' := abs_log_sub_add_sum_range_le (x:=μ p) (by rw [abs_of_nonneg hm]; linarith) 1
    simp only [Finset.sum_range_one,zero_add,pow_one,Nat.cast_zero,div_one,abs_of_nonneg hm] at h'
    calc
      |log (1-μ p) + μ p| = |μ p + log (1-μ p)| := by rw [add_comm]
      _ ≤ (μ p)^2/(1-μ p) := by simpa using h'
      _ ≤ 2*(μ p)^2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg (sq_nonneg (μ p)) (show 0 ≤ 1-2*μ p by linarith)])
      _ ≤ (2/w)*μ p := by rw [show 2/w = 2*(1/w) by ring]; nlinarith only [mul_le_mul_of_nonneg_right hw' hm]
  have ht := (hh.sub hM).rexp
  have hlim : exp (0-log 2) = (1/2:ℝ) := by rw [zero_sub,exp_neg,exp_log (by norm_num)]; norm_num
  rw [hlim] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with w hw
  simp only [add_sub_cancel_right]
  apply exp_log
  apply Finset.prod_pos
  intro p hp
  have hwp : w < (p:ℝ) := (Finset.mem_filter.mp hp).2
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))


end LocalBoundary
end
end OAI.Erdos970

namespace OmissionBound
open Finset Real

theorem omitted_bound (P : Finset ℕ) (good : Finset ℕ → Prop) [DecidablePred good]
    (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (r : ℝ)
    (hg : ∀ s ⊆ P, 2*(s.card:ℝ)+4 ≤ r → good s) :
    |(∑ s ∈ P.powerset.filter good, (-1:ℝ)^s.card * ∏ p ∈ s, a p) -
      ∏ p ∈ P, (1-a p)| ≤ exp (2 * ∑ p ∈ P, a p) * exp ((2-r/2)*log 2) := by
  classical
  let m (s : Finset ℕ) := ∏ p ∈ s,a p
  let v (s : Finset ℕ) := (-1:ℝ)^s.card * m s
  have total : (∑ s ∈ P.powerset, v s) = ∏ p ∈ P, (1-a p) := by
    rw [show (∏ p ∈ P, (1-a p))=(∏ p ∈ P, (1+(-a p))) by simp only [sub_eq_add_neg],
      Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s _
    simp only [Finset.prod_neg,v,m]
  have he := sum_filter_add_sum_filter_not P.powerset good v
  have eqn : (∑ s ∈ P.powerset.filter good,v s)-(∏ p ∈ P,(1-a p)) =
      -(∑ s ∈ P.powerset.filter (fun s => ¬good s),v s) := by rw [← total,← he]; ring
  change |(∑ s ∈ P.powerset.filter good,v s)-(∏ p ∈ P,(1-a p))| ≤ _
  rw [eqn,abs_neg]
  let scale := exp ((2-r/2)*log 2)
  have tilt (s : Finset ℕ) (hs : s ∈ P.powerset.filter (fun s => ¬good s)) :
      1 ≤ (2:ℝ)^s.card * scale := by
    have hlen : r < 2*(s.card:ℝ)+4 := lt_of_not_ge (fun h => (mem_filter.mp hs).2 (hg s (mem_powerset.mp (mem_filter.mp hs).1) h))
    have hl : 0 ≤ ((s.card:ℝ)+2-r/2)*log 2 := mul_nonneg (by linarith) (log_pos (by norm_num)).le
    dsimp [scale]
    rw [← exp_log (show (0:ℝ)<2 by norm_num)] at ⊢
    simp only [log_exp]
    rw [← exp_nat_mul,← exp_add,one_le_exp_iff]
    rw [exp_log (by norm_num : (0:ℝ)<2)]
    linarith only [hl]
  calc
    _ ≤ ∑ s ∈ P.powerset.filter (fun s => ¬good s), |v s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s ∈ P.powerset.filter (fun s => ¬good s), ((2:ℝ)^s.card*m s)*scale := by
      apply sum_le_sum
      intro s hs
      have hm : 0 ≤ m s := prod_nonneg (fun p h => ha p (mem_powerset.mp (mem_filter.mp hs).1 h))
      simp only [v,abs_mul,abs_neg_one_pow,one_mul,abs_of_nonneg hm]
      nlinarith only [mul_le_mul_of_nonneg_right (tilt s hs) hm]
    _ ≤ (∑ s ∈ P.powerset, (2:ℝ)^s.card*m s)*scale := by
      rw [sum_mul]
      apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s hs _
      exact mul_nonneg (mul_nonneg (by positivity) (prod_nonneg (fun p h => ha p (mem_powerset.mp hs h)))) (exp_pos _).le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      calc
        _ = ∏ p ∈ P, (1+2*a p) := by
          rw [Finset.prod_one_add]
          apply sum_congr rfl
          intro s _
          simp [m,Finset.prod_mul_distrib]
        _ ≤ ∏ p ∈ P, exp (2*a p) := Finset.prod_le_prod (fun p h => by linarith [ha p h]) (fun p _ => by linarith [Real.add_one_le_exp (2*a p)])
        _ = _ := by rw [← Real.exp_sum,Finset.mul_sum]

end OmissionBound

namespace OAI.Erdos970
section
namespace ErdosPrimeInputs.PrimePrefixMass
open Finset
lemma prefixWeight_sort (s : Finset ℕ) :
    prefixWeight (s.sort (· ≥ ·)) = ∏ p ∈ s, (p : ℝ)⁻¹ := by
  have h := List.prod_toFinset (fun p : ℕ => (p : ℝ)⁻¹) (s.sort_nodup (· ≥ ·))
  simpa only [Finset.sort_toFinset, prefixWeight] using h.symm


end ErdosPrimeInputs.PrimePrefixMass
end
end OAI.Erdos970

namespace OAI.Erdos970
section
namespace LocalBoundary
open Filter Topology Real Finset
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass
open scoped Classical
def parity : Side → ℕ | .even => 0 | .odd => 1
def pref (s : Finset ℕ) (p : ℕ) := s.filter (p ≤ ·)
noncomputable def Flat (w : ℝ) (i : Side) (r : ℝ) (s : Finset ℕ) :=
  ∀ p ∈ s, (pref s p).card % 2 = parity i →
  max (2 * primeExponent w p) (primeExponent w p + 2) ≤ r - ∑ q ∈ pref s p, primeExponent w q
theorem flat_list (w : ℝ) (i : Side) (r : ℝ) (l : List ℕ) (hl : l.Pairwise (· > ·)) :
    admitted w i r l ↔ Flat w i r l.toFinset := by
  induction l generalizing i r with
  | nil => simp [admitted, Flat]
  | cons h l ih =>
    obtain ⟨hgt,hl'⟩ := List.pairwise_cons.mp hl
    have hn : h ∉ l.toFinset := by
      intro hh
      exact (lt_irrefl h) (hgt h (List.mem_toFinset.mp hh))
    have hh : pref (insert h l.toFinset) h = {h} := by
      ext q
      simp only [pref, mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hq | hq, hle⟩
        · exact hq
        · exact False.elim ((not_lt_of_ge hle) (hgt q (List.mem_toFinset.mp hq)))
      · rintro rfl
        exact ⟨Or.inl rfl, le_rfl⟩
    have hf (q : ℕ) (hq : q ∈ l.toFinset) :
        pref (insert h l.toFinset) q = insert h (pref l.toFinset q) := by
      have hle := (hgt q (List.mem_toFinset.mp hq)).le
      simp [pref, filter_insert, hle]
    have hnf (q : ℕ) : h ∉ pref l.toFinset q := fun hw => hn (mem_filter.mp hw).1
    have hpar (m : ℕ) : (m+1)%2 = parity i ↔ m%2 = parity i.flip := by
      cases i <;> simp [parity, Side.flip] <;> omega
    have hsingle : childAdmitted i r (primeExponent w h) ↔
        1 % 2 = parity i → max (2 * primeExponent w h) (primeExponent w h + 2) ≤ r - primeExponent w h := by
      cases i <;> simp [parity, childAdmitted]
    rw [admitted, ih i.flip (r-primeExponent w h) hl', hsingle, List.toFinset_cons]
    constructor
    · rintro ⟨hc,ht⟩ q hq hqp
      rcases mem_insert.mp hq with rfl | hq
      · simpa only [hh,card_singleton,sum_singleton] using hc (by simpa only [hh,card_singleton] using hqp)
      · rw [hf q hq, card_insert_of_notMem (hnf q)] at hqp
        have hk := ht q hq ((hpar _).mp hqp)
        rw [hf q hq, sum_insert (hnf q)]
        linarith
    · intro ha
      constructor
      · intro hk
        have ht := ha h (mem_insert_self h _) (by simpa only [hh,card_singleton] using hk)
        simpa only [hh, sum_singleton] using ht
      · intro q hq hk
        have ht := ha q (mem_insert_of_mem hq) (by rw [hf q hq, card_insert_of_notMem (hnf q)]; exact (hpar _).mpr hk)
        rw [hf q hq, sum_insert (hnf q)] at ht
        linarith

theorem flat_sort (w r : ℝ) (s : Finset ℕ) :
    admitted w .even r (s.sort (· ≥ ·)) ↔ Flat w .even r s := by
  simpa only [Finset.sort_toFinset] using flat_list w .even r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
theorem polynomial_eq_flat (w r : ℝ) (P : Finset ℕ) (i : Side) :
    referencePolynomial w P i r =
      ∑ s ∈ P.powerset.filter (Flat w i r), (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ)) := by
  classical
  unfold referencePolynomial referencePrefixes decreasingPrefixes
  rw [Finset.filter_image,Finset.sum_image]
  · apply Finset.sum_congr
    · apply Finset.filter_congr
      intro s _
      simpa only [Finset.sort_toFinset] using flat_list w i r (s.sort (· ≥ ·)) s.sortedGT_sort.pairwise
    · intro s _
      rw [prefixWeight_sort,Finset.length_sort,div_eq_mul_inv,Finset.prod_inv_distrib]
  · intro a _ b _ h
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset h

theorem boundary_polynomial (w r : ℝ) (P : Finset ℕ) (i : Bool) :
    referencePolynomial w P (if i then .odd else .even) r =
    ∑ s ∈ P.powerset.filter (fun s => ∀ p ∈ s, let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*primeExponent w p) (primeExponent w p+2) ≤
        r-∑ q ∈ t,primeExponent w q), (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ)) := by
  rw [polynomial_eq_flat]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  cases i <;> simp only [Bool.false_eq_true,ite_false,ite_true,Flat,pref,parity,Nat.odd_iff,Nat.even_iff]
open Filter Topology Real Finset
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission NumberTheoryLean.ReferenceSourcePrimeSets
open ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimePrefixMass ErdosContinuousBoundary
open scoped Classical

theorem short_admitted {w : ℝ} (hw : 1 < w) (s : Finset ℕ) (hsub : s ⊆ boundaryPrimes w)
    (i : Side) (r : ℝ) (hr : 2*(s.card:ℝ)+4 ≤ r) : Flat w i r s := by
  intro p hp _
  have bound {p : ℕ} (hp : p ∈ s) : primeExponent w p ≤ 2 := by
    have hm := (sourcePrimes_membership hw 2 true p).1
      (show p ∈ sourcePrimes w 2 true from by simpa only [sourcePrimes, NumberTheoryLean.ReferenceProductsBasics.availablePrimes_closed,boundaryPrimes] using hsub hp)
    exact hm.2.2
  have ht : ∑ q ∈ pref s p, primeExponent w q ≤ ∑ _ ∈ pref s p,(2:ℝ) :=
    sum_le_sum fun q hq => bound (mem_filter.mp hq).1
  have hn : ((pref s p).card:ℝ) ≤ s.card := by exact_mod_cast card_le_card (filter_subset (p ≤ ·) s)
  simp only [sum_const,nsmul_eq_mul] at ht
  have hx := bound hp
  exact max_le (by linarith) (by linarith)

theorem suppressed_poly (hh : Harmonic) : ∀ᶠ w in atTop, ∀ (i : Side) (r : ℝ),
   |referencePolynomial w (boundaryPrimes w) i r - V w| ≤
      exp 2 * exp ((2-r/2)*log 2) := by
  have hm := (mass_tendsto hh).eventually (eventually_le_nhds (by linarith [Real.log_two_lt_d9] : log 2 < 1))
  filter_upwards [hm,eventually_gt_atTop (1:ℝ)] with w hw hw1
  intro i r
  have h := OmissionBound.omitted_bound (boundaryPrimes w) (Flat w i r) (fun p => (p:ℝ)⁻¹)
    (fun _ _ => by positivity) r (fun s hs hr => short_admitted hw1 s hs i r hr)
  have heq : referencePolynomial w (boundaryPrimes w) i r =
      (∑ s ∈ (boundaryPrimes w).powerset.filter (Flat w i r), (-1:ℝ)^s.card * (∏ p ∈ s, (p:ℝ)⁻¹)) := by
    rw [polynomial_eq_flat]
    simp only [div_eq_mul_inv,Finset.prod_inv_distrib]
  rw [heq]
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply exp_le_exp.mpr
  dsimp only [M] at hw
  linarith


end LocalBoundary
end
end OAI.Erdos970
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

def IsRough (m y : ℕ) : Prop :=
  m = 1 ∨ ∀ p : ℕ, p.Prime → p ∣ m → y < p

@[simp]
theorem one_isRough (y : ℕ) : IsRough 1 y :=
  Or.inl rfl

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

theorem lowerDeficit_tendsto_zero : Tendsto lowerDeficit atTop (𝓝 0) := by
  convert! normalized_f_tendsto_one.const_sub 1 using 1
  simp

theorem upperDeficit_tendsto_zero : Tendsto upperDeficit atTop (𝓝 0) := by
  convert! normalized_F_tendsto_one.sub_const 1 using 1
  simp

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

end NumberTheoryLean.NormalizedDeficits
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


namespace OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp
open LinearSieveFunctions BuchstabBridge NormalizedDeficits Dickman DickmanFiniteDecay
noncomputable def benchmark : Bool → ℝ → ℝ
  | false => f sieveA
  | true => F sieveA

@[simp] theorem benchmark_even_below_two {s : ℝ} (hs : s ≤ 2) : benchmark false s=0 :=
  f_initial sieveA hs

theorem benchmark_deviation_le_gap (i : Bool) {s : ℝ} (hs : 1 ≤ s) :
    |benchmark i s-1| ≤ gap s := by
  obtain ⟨hl,hu⟩ := deficits_pos hs
  have hsum := deficit_sum s
  cases i with
  | false =>
    have he : benchmark false s-1 = -lowerDeficit s := by unfold benchmark lowerDeficit; ring
    rw [he,abs_neg,abs_of_pos hl]
    linarith
  | true =>
    change |upperDeficit s| ≤ gap s
    rw [abs_of_pos hu]
    linarith

theorem gap_le_rho {s : ℝ} (hs : 1 ≤ s) : gap s ≤ sieveA*rho (s-1) := by
  rw [gap_eq_rho hs]
  exact div_le_self (mul_nonneg sieveA_pos.le (rho_nonneg _)) hs

theorem gap_le_constant {s : ℝ} (hs : 1 ≤ s) : gap s ≤ sieveA := by
  calc
    _ ≤ sieveA*rho (s-1) := gap_le_rho hs
    _ ≤ sieveA*1 := mul_le_mul_of_nonneg_left (rho_le_one _) sieveA_pos.le
    _ = _ := mul_one _

theorem boundary_rho_decay {r : ℝ} (hr : 18 ≤ r) :
    rho (r/2-1) ≤ Real.exp (-(1/128:ℝ)*r*Real.log (r+2)) := by
  have hu : 8 ≤ r/2-1 := by linarith
  have hr0 : 0 < r := by linarith
  have hul : r/4 ≤ r/2-1 := by linarith
  have hlog : Real.log (r+2) ≤ 2*Real.log (r/2-1+2) := by
    have hp : 0 < r+2 := by linarith
    have hsq : r+2 ≤ (r/2-1+2)^2 := by nlinarith
    have hm := Real.log_le_log hp hsq
    simpa only [Real.log_pow,Nat.cast_ofNat] using hm
  have hl0 : 0 ≤ Real.log (r+2)/2 := div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hmul := mul_le_mul hul (show Real.log (r+2)/2 ≤ Real.log (r/2-1+2) by linarith)
    hl0 (by linarith : 0 ≤ r/2-1)
  calc
    _ ≤ Real.exp (-(1/16:ℝ)*(r/2-1)*Real.log (r/2-1+2)) := rho_log_decay hu
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)

theorem boundary_benchmark_decay : ∃ C : ℝ,0 < C ∧
    ∀ r : ℝ,2 ≤ r → ∀ i : Bool,
      |benchmark i (r/2)-1| ≤ C*Real.exp (-(1/128:ℝ)*r*Real.log (r+2)) := by
  let C : ℝ := sieveA*Real.exp ((1/128:ℝ)*18*Real.log 20)
  have hC : 0 < C := mul_pos sieveA_pos (Real.exp_pos _)
  have hCA : sieveA ≤ C := by
    apply le_mul_of_one_le_right sieveA_pos.le
    apply Real.one_le_exp_iff.mpr
    positivity
  refine ⟨C,hC,?_⟩
  intro r hr i
  have hs : 1 ≤ r/2 := by linarith
  have hb := benchmark_deviation_le_gap i hs
  by_cases hlarge : 18 ≤ r
  · calc
      _ ≤ gap (r/2) := hb
      _ ≤ sieveA*rho (r/2-1) := gap_le_rho hs
      _ ≤ sieveA*Real.exp (-(1/128:ℝ)*r*Real.log (r+2)) :=
        mul_le_mul_of_nonneg_left (boundary_rho_decay hlarge) sieveA_pos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hCA (Real.exp_nonneg _)
  · have hr18 : r ≤ 18 := le_of_lt (lt_of_not_ge hlarge)
    have hl : Real.log (r+2) ≤ Real.log 20 := Real.log_le_log (by linarith) (by linarith)
    have hm : r*Real.log (r+2) ≤ 18*Real.log 20 :=
      mul_le_mul hr18 hl (Real.log_nonneg (by linarith)) (by norm_num)
    have he : 1 ≤ Real.exp ((1/128:ℝ)*18*Real.log 20+(-(1/128:ℝ)*r*Real.log (r+2))) :=
      Real.one_le_exp_iff.mpr (by nlinarith)
    calc
      _ ≤ sieveA := hb.trans (gap_le_constant hs)
      _ ≤ sieveA*Real.exp ((1/128:ℝ)*18*Real.log 20+(-(1/128:ℝ)*r*Real.log (r+2))) :=
        le_mul_of_one_le_right sieveA_pos.le he
      _ = _ := by dsimp only [C]; rw [Real.exp_add]; ring


end OAI.Erdos970.NumberTheoryLean.DeepBoundaryExp

namespace OAI.Erdos970
section
namespace LocalBoundary

open _root_.Filter _root_.Set _root_.Finset _root_.Real
open scoped Topology Classical
open NumberTheoryLean.FinitePathGeometry NumberTheoryLean.ReferenceAdmission ErdosContinuousBoundary
open NumberTheoryLean.DeepBoundaryExp
open NumberTheoryLean.BuchstabBridge

def bit : Side → Bool | .even => false | .odd => true
noncomputable def anomaly (w : ℝ) (i : Side) (r : ℝ) := referencePolynomial w (boundaryPrimes w) i r - V w * benchmark (bit i) (r/2)
noncomputable def continuousAnomaly (i : Side) (r : ℝ) := boundaryReference i r 2 - (1/2)*benchmark (bit i) (r/2)

theorem prod_le_one (w : ℝ) : |V w| ≤ 1 := by
  have hp p (h : p ∈ boundaryPrimes w) : 1 ≤ (p:ℝ) := by
    exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp h).1).2.one_le
  have hl p (h : p ∈ boundaryPrimes w) : 0 ≤ 1-(p:ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (hp p h))
  unfold V
  rw [abs_of_nonneg (prod_nonneg hl)]
  apply Finset.prod_le_one hl
  intro p _
  simp

theorem uniform_anomaly_convergence (hprime : Harmonic) (R eps : ℝ) (heps : 0 < eps) :
    ∃ w₀ : ℝ,1 < w₀ ∧ ∀ w : ℝ,w₀ ≤ w → ∀ (i : Side) (r : ℝ),2 ≤ r → r ≤ R →
      |anomaly w i r-continuousAnomaly i r| ≤ eps := by
  let A : ℝ := sieveA+1
  have hA : 0 < A := by dsimp [A]; linarith [sieveA_pos]
  obtain ⟨wQ,hwQ,hQ⟩ := boundary_two_convergence hprime R (eps/2) (by positivity)
  have ht := ((band_product_limit hprime).sub_const (1/2)).abs
  have he := ht.eventually (Iio_mem_nhds (by simpa only [sub_self,abs_zero] using
    (div_pos heps (by positivity : 0 < 2*A))))
  obtain ⟨wP,hwP⟩ := eventually_atTop.mp he
  refine ⟨max wQ wP,hwQ.trans_le (le_max_left _ _),?_⟩
  intro w hw i r hr hrR
  have hqw := hQ w ((le_max_left _ _).trans hw) i r hrR
  have hpw := hwP w ((le_max_right _ _).trans hw)
  have dev := (benchmark_deviation_le_gap (bit i) (by linarith : 1 ≤ r/2)).trans (gap_le_constant (by linarith))
  have hb : |benchmark (bit i) (r/2)| ≤ A := by
    have hb' := abs_add_le (benchmark (bit i) (r/2)-1) 1
    simp only [sub_add_cancel,abs_one] at hb'
    dsimp [A]; linarith
  have hpb : |V w-1/2| * |benchmark (bit i) (r/2)| ≤ (eps/(2*A))*A :=
    mul_le_mul hpw.le hb (abs_nonneg _) (by positivity)
  have hi : anomaly w i r-continuousAnomaly i r =
      (referencePolynomial w (boundaryPrimes w) i r-boundaryReference i r 2)-
      (V w-1/2)*benchmark (bit i) (r/2) := by unfold anomaly continuousAnomaly; ring
  rw [hi]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  calc
    _ ≤ eps/2+(eps/(2*A))*A := add_le_add hqw hpb
    _ = eps := by field_simp [ne_of_gt hA]; ring

theorem common_anomaly_exponential (hprime : Harmonic) : ∃ C c w₀ : ℝ,0 < C ∧ 0 < c ∧ 1 < w₀ ∧
    (∀ w : ℝ,w₀ ≤ w → ∀ r : ℝ,2 ≤ r → ∀ i : Side, |anomaly w i r| ≤ C*exp (-c*r)) ∧
    (∀ r : ℝ,2 ≤ r → ∀ i : Side, |continuousAnomaly i r| ≤ C*exp (-c*r)) := by
  obtain ⟨A,hA,hb⟩ := boundary_benchmark_decay
  let c := min (log 2/2) (log 4/128)
  have hc : 0 < c := lt_min (div_pos (log_pos (by norm_num)) (by norm_num)) (div_pos (log_pos (by norm_num)) (by norm_num))
  obtain ⟨W,hW⟩ := eventually_atTop.mp (suppressed_poly hprime)
  let C := exp 2 * exp (2*log 2) + A
  have hC : 0 < C := by dsimp [C]; positivity
  have disc : ∀ w ≥ max 2 W, ∀ r ≥ 2, ∀ i, |anomaly w i r| ≤ C*exp (-c*r) := by
    intro w hw r hr i
    have ht := hW w ((le_max_right _ _).trans hw) i r
    have he : exp ((2-r/2)*log 2) ≤ exp (2*log 2) * exp (-c*r) := by
      rw [← exp_add]
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (min_le_left (log 2/2) (log 4/128)) (show 0 ≤ r by linarith)
      dsimp [c]
      linarith
    have hh : exp (-(1/128:ℝ)*r*log (r+2)) ≤ exp (-c*r) := by
      apply exp_le_exp.mpr
      have hlog := log_le_log (by norm_num : (0:ℝ)<4) (show 4 ≤ r+2 by linarith)
      have hkc : c ≤ log (r+2)/128 := (min_le_right _ _).trans (by linarith)
      nlinarith [mul_le_mul_of_nonneg_right hkc (by linarith : 0 ≤ r)]
    have iden : anomaly w i r = (referencePolynomial w (boundaryPrimes w) i r - V w) - V w*(benchmark (bit i) (r/2)-1) := by
      unfold anomaly; ring
    rw [iden]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have d := mul_le_mul_of_nonneg_left he (exp_pos 2).le
    have e := (hb r hr (bit i)).trans (mul_le_mul_of_nonneg_left hh hA.le)
    have k := mul_le_mul (prod_le_one w) e (abs_nonneg _) zero_le_one
    dsimp only [C]
    linarith only [ht.trans d,k,show (exp 2*exp (2*log 2)+A)*exp (-c*r) = exp 2*(exp (2*log 2)*exp (-c*r))+A*exp (-c*r) by ring]
  refine ⟨C,c,max 2 W,hC,hc,lt_of_lt_of_le (by norm_num) (le_max_left _ _),disc,?_⟩
  intro r hr i
  have hlim : Tendsto (fun w => anomaly w i r) atTop (𝓝 (continuousAnomaly i r)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨w₀,_,hw⟩ := uniform_anomaly_convergence hprime r (ε/2) (by positivity)
    refine ⟨w₀,fun w h => ?_⟩
    rw [Real.dist_eq]
    exact (hw w h i r hr le_rfl).trans_lt (by linarith)
  apply le_of_tendsto hlim.abs
  filter_upwards [eventually_ge_atTop (max 2 W)] with w hw using disc w hw r hr i
end LocalBoundary
end
end OAI.Erdos970

open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OMA.RadialPrimeReplacement

noncomputable def W (z : ℝ) := log z/(log (log z))^2
noncomputable def Y (z : ℝ) := ⌊z^2/(log z)^2⌋₊
noncomputable def B (z : ℝ) := log z/log (W z)
noncomputable def G (z : ℝ) (s : Finset ℕ) :=
  log (((Y z):ℝ)/(∏ p ∈ s, (p:ℝ)))/log (W z)+2-1/100
noncomputable def T (z : ℝ) : Finset (Finset ℕ) :=
    let e (p : ℕ) := log p/log (W z)
    let P := (Finset.Icc (⌊(W z)^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
    let T := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter fun q => p ≤ q
      Even t.card → max (2*e p) (e p+2) ≤ log ((Y z:ℝ)/(∏ q ∈ t,(q:ℝ)))/log (W z)+2-1/100
    T
noncomputable def mass (s : Finset ℕ) := 1/(∏ p ∈ s, (p:ℝ))
end OMA.RadialPrimeReplacement
open Filter Finset MeasureTheory Set Real
open scoped Classical Topology ENNReal
namespace OmaRootGeometry
open Asymptotics
end OmaRootGeometry

open Filter Finset Real
open scoped Classical Topology
namespace SignedReplacement

end SignedReplacement

open OAI.Erdos970 OAI.Erdos970.NumberTheoryLean NumberTheoryLean.FinitePathGeometry OAI.Erdos970.ErdosContinuousBoundary LocalBoundary
open NumberTheoryLean.ReferenceAdmission ErdosPrimeInputs.HarmonicPrimeMeasure ErdosPrimeInputs.PrimeEndpoints
open OMA.RadialPrimeReplacement NumberTheoryLean.DeepBoundaryExp NumberTheoryLean.BuchstabBridge NumberTheoryLean.LinearSieveFunctions
namespace WeightedEndpoint
noncomputable def tests (w : ℝ) :=
    let e (p : ℕ) := log p/log w
    let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1+c*∫ t in (1:ℝ)..max 1 v, g (t-1)/max 1 t) ⌈u⌉₊ u
    let A := 2*exp eulerMascheroniConstant
    let m (i : Bool) (s : ℝ) := if i then A*(d 1 (s-1)+d (-1) (s-1))/(2*s)
      else if s ≤ 2 then 0 else A*(d 1 (s-1)-d (-1) (s-1))/(2*s)
    let u := (Finset.Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime
    let b (i : Bool) (r : ℝ) := (∑ s ∈ u.powerset.filter (fun s => ∀ p ∈ s,
      let t : Finset ℕ := s.filter (p ≤ ·)
      (if i then Odd t.card else Even t.card) → max (2*e p) (e p+2) ≤ r-∑ q ∈ t,e q),
      (-1:ℝ)^s.card/(∏ p ∈ s,(p:ℝ))) -
      (∏ p ∈ u,(1-(p:ℝ)⁻¹))*m i (r/2)
    let U (i : Bool) (r b : ℝ) := if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)
    let K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
      ∫ x in (1:ℝ)..U i r b, v (!i) (r-x) x/max 1 x
    let h (i : Bool) (r : ℝ) := (∑ n ∈ range (⌈max r 0⌉₊+3),
      (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r 2) - m i (r/2)/2
    (b,h)
def side (i : Bool) : Side := if i then .odd else .even
noncomputable def K (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) :=
  ∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)), v (!i) (r-x) x/max 1 x
theorem term (n : ℕ) (i : Bool) (r b : ℝ) :
    boundaryTerm n (side i) r b = (K^[n] (fun _ _ _ => 1)) i r b := by
  induction n generalizing i r b with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    cases i <;> simp only [boundaryTerm,side, Bool.false_eq_true,ite_false,ite_true,Side.flip,upperCutoff,K,Bool.not_false,Bool.not_true] <;>
      apply intervalIntegral.integral_congr <;> intro x _
    · exact congrArg (fun t : ℝ => t/max 1 x) (ih true (r-x) x)
    · exact congrArg (fun t : ℝ => t/max 1 x) (ih false (r-x) x)

theorem band {w : ℝ} (hw : 1 < w) : boundaryPrimes w = (Finset.Icc (⌊w⌋₊+1) ⌊w^2⌋₊).filter Nat.Prime := by
  ext p
  simp only [boundaryPrimes,ErdosPrimeInputs.PrimePrefixMass.primesBetween,Real.rpow_two,
    Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Icc,← Nat.floor_lt (show 0 ≤ w by linarith)]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃⟩
  · exact ⟨⟨by omega,h₁⟩,h₂⟩
  · exact ⟨⟨h₂,h₃⟩,by omega⟩

theorem tests_eq {w : ℝ} (hw : 1 < w) (i : Bool) (r : ℝ) :
    (tests w).1 i r = anomaly w (side i) r ∧ (tests w).2 i r = continuousAnomaly (side i) r := by
  
  have hu : ∀ i r b, boundaryReference (side i) r b =
      ∑ n ∈ range (⌈max r 0⌉₊+3), (-1:ℝ)^n*(K^[n] (fun _ _ _ => 1)) i r b := by
    intro j v k
    simp only [boundaryReference,truncatedReference,referenceDepth,term]
  have hk : (fun (v : Bool → ℝ → ℝ → ℝ) (i : Bool) (r b : ℝ) => ∫ x in (1:ℝ)..(if i then max 1 (min (min 2 b) ((r-2)/2)) else max 1 (min 2 b)), v (!i) (r-x) x/max 1 x) = K := by
    funext v j t a
    cases j <;> rfl
  unfold tests anomaly continuousAnomaly
  dsimp only
  rw [hu]
  simp only [hk]
  simp only [side, boundary_polynomial,V,band hw,delay_rec_form] at *
  cases i <;> simp only [bit,benchmark, f,F,sieveA,plus,Dickman.rho,DelayConstruction.delay, Bool.false_eq_true,ite_false,ite_true,primeExponent] <;> constructor <;> first | trivial | (apply congrArg₂ (· - ·) <;> first | rfl | ring)


end WeightedEndpoint
end

namespace H3MoveH1

open Filter Finset Real
open scoped Classical

lemma terminal_gap_ge_two {w b r : ℝ} {h : Bool} (hw : 1 < w) (hb : 4 ≤ b)
    (hr : 199 / 100 * b ≤ r) :
    let e := fun p : ℕ => log p / log w
    let P := (Nat.primesLE ⌊w ^ b⌋₊).filter fun p : ℕ => w ^ 2 < (p : ℝ) ∧ (h = true ∨ (p : ℝ) < w ^ b)
    let F := P.powerset.filter fun s => ∀ p ∈ s, let t := s.filter (p ≤ ·)
      Even t.card → max (2 * e p) (e p + 2) ≤ r - ∑ q ∈ t, e q
    ∀ u ∈ F, 2 ≤ r - ∑ q ∈ u, e q := by
  intro e P F u hu
  have hw0 : 0 < w := by linarith
  have hlogw : 0 < log w := log_pos hw
  have hu_mem := Finset.mem_filter.mp hu
  have hu_sub : u ⊆ P := Finset.mem_powerset.mp hu_mem.1
  have hu_cond := hu_mem.2
  by_cases hne : u.Nonempty
  · let p := u.min' hne
    have hp_mem : p ∈ u := Finset.min'_mem u hne
    have hp_P := Finset.mem_filter.mp (hu_sub hp_mem)
    have hp_pr : p.Prime := (Nat.mem_primesLE.mp hp_P.1).2
    have hp_le_floor : p ≤ ⌊w ^ b⌋₊ := (Nat.mem_primesLE.mp hp_P.1).1
    have hp_le_wb : (p : ℝ) ≤ w ^ b :=
      (Nat.le_floor_iff (Real.rpow_nonneg hw0.le b)).mp hp_le_floor
    have hp_gt_w2 : w ^ 2 < (p : ℝ) := hp_P.2.1
    have hep_gt2 : 2 < e p := by
      dsimp [e]
      rw [lt_div_iff₀ hlogw]
      have hlog := Real.log_lt_log (sq_pos_of_pos hw0) hp_gt_w2
      rw [Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hep_le_b : e p ≤ b := by
      dsimp [e]
      rw [div_le_iff₀ hlogw]
      have hlog := Real.log_le_log (by exact_mod_cast hp_pr.pos) hp_le_wb
      rwa [Real.log_rpow hw0] at hlog
    by_cases hev : Even u.card
    · have hfilt : u.filter (p ≤ ·) = u := by
        apply Finset.filter_eq_self.mpr
        intro q hq
        exact Finset.min'_le u q hq
      have hcond := hu_cond p hp_mem
      rw [hfilt] at hcond
      have hmax := hcond hev
      have h1 : 2 * e p ≤ r - ∑ q ∈ u, e q := le_trans (le_max_left _ _) hmax
      linarith
    · let u' := u.erase p
      by_cases hne' : u'.Nonempty
      · let p' := u'.min' hne'
        have hp'_u' : p' ∈ u' := Finset.min'_mem u' hne'
        have hp'_mem : p' ∈ u := Finset.mem_of_mem_erase hp'_u'
        have hp'_ne : p' ≠ p := Finset.ne_of_mem_erase hp'_u'
        have hp_le_p' : p ≤ p' := Finset.min'_le u p' hp'_mem
        have hp_lt_p' : p < p' := lt_of_le_of_ne hp_le_p' hp'_ne.symm
        have hfilt' : u.filter (p' ≤ ·) = u' := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_erase, u']
          constructor
          · rintro ⟨hqu, hle⟩
            refine ⟨?_, hqu⟩
            intro hqp; subst hqp; omega
          · rintro ⟨hqne, hqu⟩
            exact ⟨hqu, Finset.min'_le u' q (Finset.mem_erase.mpr ⟨hqne, hqu⟩)⟩
        have hev' : Even u'.card := by
          have hcard : u'.card + 1 = u.card := Finset.card_erase_add_one hp_mem
          rcases Nat.even_or_odd u'.card with h1 | h1
          · exact h1
          · exfalso
            obtain ⟨k, hk⟩ := h1
            exact hev ⟨k + 1, by omega⟩
        have hcond := hu_cond p' hp'_mem
        rw [hfilt'] at hcond
        have hmax := hcond hev'
        have h2 : e p' + 2 ≤ r - ∑ q ∈ u', e q := le_trans (le_max_right _ _) hmax
        have hsum : e p + ∑ q ∈ u', e q = ∑ q ∈ u, e q := Finset.add_sum_erase u e hp_mem
        have hep_lt : e p < e p' := by
          dsimp [e]
          apply div_lt_div_of_pos_right _ hlogw
          exact Real.log_lt_log (by exact_mod_cast hp_pr.pos) (by exact_mod_cast hp_lt_p')
        linarith
      · have hu_empty : u' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne'
        have hsum : ∑ q ∈ u, e q = e p := by
          have h1 := Finset.add_sum_erase u e hp_mem
          change e p + ∑ q ∈ u', e q = ∑ q ∈ u, e q at h1
          rw [hu_empty, Finset.sum_empty, add_zero] at h1
          exact h1.symm
        rw [hsum]
        linarith
  · have hu_empty : u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hu_empty, Finset.sum_empty, sub_zero]
    linarith

lemma f_eq_m {i : Bool} {s : ℝ} (hs : s ≠ 0) :
    let d (c u : ℝ) := Nat.rec (motive := fun _ => ℝ → ℝ) (fun _ => 1)
      (fun _ g v => 1 + c * ∫ t in (1 : ℝ)..max 1 v, g (t - 1) / max 1 t) ⌈u⌉₊ u
    let A := 2 * exp eulerMascheroniConstant
    exp eulerMascheroniConstant / s *
      (if i then d 1 (s - 1) + d (-1) (s - 1) else if s ≤ 2 then 0 else d 1 (s - 1) - d (-1) (s - 1)) =
    (if i then A * (d 1 (s - 1) + d (-1) (s - 1)) / (2 * s)
      else if s ≤ 2 then 0 else A * (d 1 (s - 1) - d (-1) (s - 1)) / (2 * s)) := by
  intro d A
  cases i
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs
    · ring
    · dsimp [A]; field_simp [hs]
  · simp only [ite_true]
    dsimp [A]; field_simp [hs]

end H3MoveH1

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  open Filter Finset Real in
  intro hHarm hOcc
  have hh : OAI.Erdos970.LocalBoundary.Harmonic := by
    obtain ⟨c, A, W, hc, hA, hW, h⟩ := hHarm
    refine ⟨c, A, W, hc, hA, hW, ?_⟩
    intro w hw u v hu hv lc rc
    specialize h w hw u v hu hv lc rc
    convert h using 3
    apply Finset.sum_congr rfl
    intro p _
    by_cases hi : OAI.Erdos970.ErdosPrimeInputs.PrimeEndpoints.intervalGuard lc rc u v
        (OAI.Erdos970.ErdosPrimeInputs.HarmonicPrimeMeasure.primeExponent w p)
    · exact (if_pos hi).trans (if_pos hi).symm
    · exact (if_neg hi).trans (if_neg hi).symm
  obtain ⟨CA, c, wA, hCA, hc, hwA, hdisc, _⟩ := OAI.Erdos970.LocalBoundary.common_anomaly_exponential hh
  obtain ⟨AO, WO, NO, hAO, hO⟩ := hOcc c hc
  refine ⟨CA * AO, max NO 4, max (max wA WO) 2, mul_pos hCA hAO, ?_⟩
  intro w b r h hw hb hlogb hr_lo hr_hi e P L F a d f
  have hwA' : wA ≤ w := le_trans (le_trans (le_max_left wA WO) (le_max_left _ 2)) hw
  have hwO' : WO ≤ w := le_trans (le_trans (le_max_right wA WO) (le_max_left _ 2)) hw
  have hw2 : (2 : ℝ) ≤ w := le_trans (le_max_right _ 2) hw
  have hw1 : 1 < w := by linarith
  have hw0 : 0 < w := by linarith
  have hlogw : 0 < log w := log_pos hw1
  have hbNO : NO ≤ b := le_trans (le_max_left NO 4) hb
  have hb4 : 4 ≤ b := le_trans (le_max_right NO 4) hb
  have hb0 : 0 < b := by linarith
  let z : ℝ := w ^ b
  have hz0 : 0 < z := Real.rpow_pos_of_pos hw0 b
  have hB_eq : log z / log w = b := by
    dsimp [z]
    rw [Real.log_rpow hw0, mul_div_cancel_right₀ b hlogw.ne']
  have hOcc_b := hO w z r hwO' (by rw [hB_eq]; exact hbNO)
    (by rw [hB_eq]; linarith) (by rw [hB_eq]; exact hr_lo) (by rw [hB_eq]; exact hr_hi) hz0
  rw [hB_eq] at hOcc_b
  let P_full := (Icc (⌊w ^ 2⌋₊ + 1) ⌊z⌋₊).filter Nat.Prime
  let F_occ := P_full.powerset.filter fun s => ∀ p ∈ s, let t := s.filter (p ≤ ·)
    Even t.card → max (2 * e p) (e p + 2) ≤ r - ∑ q ∈ t, e q
  have hP_sub : P ⊆ P_full := by
    intro p hp
    have hp_mem := Finset.mem_filter.mp hp
    have hp_le := Nat.mem_primesLE.mp hp_mem.1
    have hfloor_lt : ⌊w ^ 2⌋₊ < p := (Nat.floor_lt (sq_nonneg w)).mpr hp_mem.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le.1⟩, hp_le.2⟩
  have hF_sub : F P false r ⊆ F_occ := by
    intro u hu
    have hu_mem := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hu_mem.1).trans hP_sub), ?_⟩
    simpa only [Bool.false_eq_true, ite_false] using hu_mem.2
  have hterm : ∀ u ∈ F P false r,
      |a u * (let t := r - ∑ q ∈ u, e q; let i := decide (Odd u.card)
        (∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2))| ≤
      CA * ((∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u, e q))) := by
    intro u hu
    let t := r - ∑ q ∈ u, e q
    let i := decide (Odd u.card)
    have ht2 : 2 ≤ t := H3MoveH1.terminal_gap_ge_two hw1 hb4 hr_lo u (by
      simpa only [F, Bool.false_eq_true, ite_false] using hu)
    have ht_half_ne : t / 2 ≠ 0 := by linarith
    have heq_tests : (∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2) =
        (WeightedEndpoint.tests w).1 i t := by
      unfold WeightedEndpoint.tests
      dsimp only
      apply congrArg₂ (· - ·)
      · apply Finset.sum_congr _ (fun _ _ => rfl)
        ext s
        simp [F, L, e]
      · exact congrArg _ (H3MoveH1.f_eq_m ht_half_ne)
    have hteq := (WeightedEndpoint.tests_eq hw1 i t).1
    have hanom : |(∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2)| ≤
        CA * exp (-c * t) := by
      rw [heq_tests, hteq]
      exact hdisc w hwA' t ht2 (WeightedEndpoint.side i)
    have hau : |a u| = ∏ p ∈ u, (p : ℝ)⁻¹ := by
      dsimp [a]
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_nonneg (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)),
        one_div, Finset.prod_inv_distrib]
    rw [abs_mul, hau]
    have hprod_nn : 0 ≤ ∏ p ∈ u, (p : ℝ)⁻¹ := Finset.prod_nonneg (fun _ _ => by positivity)
    calc
      (∏ p ∈ u, (p : ℝ)⁻¹) * |(∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2)|
          ≤ (∏ p ∈ u, (p : ℝ)⁻¹) * (CA * exp (-c * t)) :=
        mul_le_mul_of_nonneg_left hanom hprod_nn
      _ = CA * ((∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * t)) := by ring
  have hsum_le : |∑ u ∈ F P false r, a u * (let t := r - ∑ q ∈ u, e q; let i := decide (Odd u.card)
        (∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2))| ≤
      CA * ∑ u ∈ F_occ, (∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u, e q)) := by
    calc
      _ ≤ ∑ u ∈ F P false r, |a u * (let t := r - ∑ q ∈ u, e q; let i := decide (Odd u.card)
            (∑ v ∈ F L i t, a v) - (∏ p ∈ L, (1 - (p : ℝ)⁻¹)) * f i (t / 2))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ F P false r, CA * ((∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u, e q))) :=
        Finset.sum_le_sum hterm
      _ = CA * ∑ u ∈ F P false r, (∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u, e q)) :=
        (Finset.mul_sum _ _ _).symm
      _ ≤ CA * ∑ u ∈ F_occ, (∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u, e q)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun _ _ _ => by positivity)) hCA.le
  have hocc_div : ∑ u ∈ F_occ, (∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u, e q)) ≤ AO / b ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hb0), mul_comm]
    exact hOcc_b
  calc
    _ ≤ CA * ∑ u ∈ F_occ, (∏ p ∈ u, (p : ℝ)⁻¹) * exp (-c * (r - ∑ q ∈ u, e q)) := hsum_le
    _ ≤ CA * (AO / b ^ 2) := mul_le_mul_of_nonneg_left hocc_div hCA.le
    _ = CA * AO / b ^ 2 := by ring
