import OMAStatements.S_mo_303035
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_mo_303035

open Filter
open scoped Topology

private lemma mem_box {z : ℤ} {X : ℕ} (h : z.natAbs ≤ X) :
    z ∈ Finset.Icc (-(X : ℤ)) X := by
  apply Finset.mem_Icc.mpr
  omega

private lemma mem_curvesBelow {E : Curve} {X : ℕ} :
    E ∈ curvesBelow X ↔ height E.val < X := by
  classical
  rw [curvesBelow, Finset.mem_subtype, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    obtain ⟨ha, hb⟩ := max_lt_iff.mp h
    have ha' := Nat.le_self_pow (n := 3) (by decide) E.val.1.natAbs
    have hb' := Nat.le_self_pow (n := 2) (by decide) E.val.2.natAbs
    exact ⟨Finset.mem_product.mpr ⟨mem_box (by omega), mem_box (by omega)⟩, h⟩

private noncomputable def bCoefficients (X : ℕ) : Finset ℤ :=
  (Finset.Icc (-(X : ℤ)) X).filter (fun b => 27 * b.natAbs ^ 2 < X)

private lemma mem_bCoefficients {b : ℤ} {X : ℕ} :
    b ∈ bCoefficients X ↔ 27 * b.natAbs ^ 2 < X := by
  rw [bCoefficients, Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    have hb := Nat.le_self_pow (n := 2) (by decide) b.natAbs
    exact ⟨mem_box (by omega), h⟩

private lemma a_fits_b_bound {a : ℕ} {X : ℕ} (hX : 973 ≤ X) (ha : 4 * a ^ 3 < X) :
    27 * a ^ 2 < X := by
  by_cases h : a ≤ 6
  · have hs : a ^ 2 ≤ 6 ^ 2 := by gcongr
    omega
  · calc
      27 * a ^ 2 ≤ (4 * a) * a ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * a ^ 3 := by ring
      _ < X := ha

private lemma j_equation (E : Curve) :
    (jInvariant E - 1728) * (4 * (E.val.1 : ℚ) ^ 3) +
      jInvariant E * (27 * (E.val.2 : ℚ) ^ 2) = 0 := by
  have hΔ : (discriminantFactor E.val : ℚ) ≠ 0 := by
    exact_mod_cast E.property.1
  have h := (div_eq_iff hΔ).mp (show
    1728 * (4 * (E.val.1 : ℚ) ^ 3) / (discriminantFactor E.val : ℚ) = jInvariant E from rfl)
  push_cast [discriminantFactor] at h
  linear_combination -h

private lemma b_eq_zero_of_j_eq_1728 {E : Curve} (hj : jInvariant E = 1728) : E.val.2 = 0 := by
  have h := j_equation E
  rw [hj] at h
  have hb : (E.val.2 : ℚ) ^ 2 = 0 := by nlinarith only [h]
  have hb' : (E.val.2 : ℚ) = 0 := sq_eq_zero_iff.mp hb
  exact_mod_cast hb'

private lemma eq_of_j_eq_of_b_eq {E F : Curve} (hj : jInvariant E = jInvariant F)
    (hn : jInvariant E ≠ 1728) (hb : E.val.2 = F.val.2) : E = F := by
  have h := j_equation F
  rw [← hj, ← hb] at h
  have hprod : ((jInvariant E - 1728) * 4) *
      ((E.val.1 : ℚ) ^ 3 - (F.val.1 : ℚ) ^ 3) = 0 := by
    linear_combination j_equation E - h
  have hne : (jInvariant E - 1728) * 4 ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hn) (by norm_num)
  have hpow := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  have hc : (E.val.1 : ℚ) = (F.val.1 : ℚ) :=
    (Odd.pow_injective (R := ℚ) (by decide : Odd 3)) hpow
  exact Subtype.ext (Prod.ext (by exact_mod_cast hc) hb)

open scoped Classical in
private lemma cm_count_le {X : ℕ} (hX : 973 ≤ X) :
    ((curvesBelow X).filter (fun E => E ∈ cmCurves)).card ≤
      rationalCMJ.card * (bCoefficients X).card := by
  classical
  -- When j = 1728, B vanishes. For every other j, B determines A.
  let encode (E : Curve) : ℚ × ℤ :=
    (jInvariant E, if jInvariant E = 1728 then E.val.1 else E.val.2)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn encode
  · intro E hE
    obtain ⟨hbelow, hj⟩ := Finset.mem_filter.mp hE
    obtain ⟨ha, hb⟩ := max_lt_iff.mp (mem_curvesBelow.mp hbelow)
    apply Finset.mem_product.mpr
    refine ⟨hj, mem_bCoefficients.mpr ?_⟩
    by_cases h : jInvariant E = 1728
    · simpa [encode, h] using a_fits_b_bound hX ha
    · simpa [encode, h] using hb
  · intro E _ F _ heq
    have hj : jInvariant E = jInvariant F := congrArg Prod.fst heq
    have hcoord := congrArg Prod.snd heq
    by_cases h : jInvariant E = 1728
    · have hF := hj.symm.trans h
      have ha : E.val.1 = F.val.1 := by simpa [encode, h, hF] using hcoord
      have hb := (b_eq_zero_of_j_eq_1728 h).trans (b_eq_zero_of_j_eq_1728 hF).symm
      exact Subtype.ext (Prod.ext ha hb)
    · have hF : jInvariant F ≠ 1728 := by rwa [← hj]
      exact eq_of_j_eq_of_b_eq hj h (by simpa [encode, h, hF] using hcoord)

private lemma prime_model {p : ℕ} (hp : p.Prime) (b : ℤ) : IsModel ((p : ℤ), b) := by
  constructor
  · have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
    unfold discriminantFactor
    positivity
  · intro q hq hd _
    change (q : ℤ) ^ 4 ∣ (p : ℤ) at hd
    have hd' : q ^ 4 ∣ p := by exact_mod_cast hd
    have hqp : q ∣ p := (dvd_pow_self q (by decide : (4 : ℕ) ≠ 0)).trans hd'
    have heq := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
    subst q
    have hle := Nat.le_of_dvd hp.pos hd'
    have hlt : p < p ^ 4 := by
      simpa using pow_right_strictMono₀ hp.one_lt (show (1 : ℕ) < 4 by decide)
    exact (not_lt_of_ge hle) hlt

private lemma count_ge_mul_bCoefficients (k : ℕ) :
    ∀ᶠ X : ℕ in atTop, k * (bCoefficients X).card ≤ (curvesBelow X).card := by
  classical
  -- At sufficiently large height, every allowed B can be paired with each of these primes.
  obtain ⟨primes, hprimes, hc⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq k
  filter_upwards [eventually_ge_atTop (primes.sup (fun p => 4 * p ^ 3) + 1)] with X hX
  let encode (pb : {pb : ℕ × ℤ // pb ∈ primes.product (bCoefficients X)}) : Curve :=
    ⟨((pb.val.1 : ℤ), pb.val.2),
      prime_model (hprimes (Finset.mem_product.mp pb.property).1) pb.val.2⟩
  rw [← hc, ← Finset.card_product, ← Finset.card_attach]
  apply Finset.card_le_card_of_injOn encode
  · intro pb _
    obtain ⟨hp, hb⟩ := Finset.mem_product.mp pb.property
    apply mem_curvesBelow.mpr
    change max (4 * ((pb.val.1 : ℤ).natAbs) ^ 3) (27 * pb.val.2.natAbs ^ 2) < X
    rw [Int.natAbs_natCast, max_lt_iff]
    have hsup : 4 * pb.val.1 ^ 3 ≤ primes.sup (fun p => 4 * p ^ 3) :=
      Finset.le_sup (f := fun p => 4 * p ^ 3) hp
    exact ⟨by omega, mem_bCoefficients.mp hb⟩
  · intro pb _ qb _ heq
    have hp := congrArg (fun E : Curve => E.val.1) heq
    have hb := congrArg (fun E : Curve => E.val.2) heq
    change (pb.val.1 : ℤ) = (qb.val.1 : ℤ) at hp
    exact Subtype.ext (Prod.ext (by exact_mod_cast hp) hb)

private lemma proportion_nonneg (family : Set Curve) (X : ℕ) :
    0 ≤ proportion family X := by
  unfold proportion
  positivity

private lemma proportion_le_one (family : Set Curve) (X : ℕ) :
    proportion family X ≤ 1 := by
  classical
  by_cases h : (curvesBelow X).card = 0
  · simp [proportion, h]
  · unfold proportion
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)]
    simpa only [one_mul, Nat.cast_le] using Finset.card_filter_le
      (s := curvesBelow X) (p := fun E => E ∈ family)

private lemma cm_proportion_tendsto_zero : Tendsto (proportion cmCurves) atTop (𝓝 0) := by
  classical
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall (fun X =>
    ha.trans_le (proportion_nonneg cmCurves X)), fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((rationalCMJ.card : ℝ) / ε)
  have hsmall : (rationalCMJ.card : ℝ) < ε * (k : ℝ) := by
    simpa only [mul_comm] using (div_lt_iff₀ hε).mp hk
  have hkpos : 0 < (k : ℝ) := (by positivity : 0 ≤ (rationalCMJ.card : ℝ) / ε).trans_lt hk
  filter_upwards [eventually_ge_atTop (973 : ℕ), count_ge_mul_bCoefficients k] with X hX hcount
  have hb : 0 ∈ bCoefficients X := mem_bCoefficients.mpr (by simp; omega)
  have hbpos : 0 < ((bCoefficients X).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, hb⟩
  have hcount' :
      (k : ℝ) * ((bCoefficients X).card : ℝ) ≤ ((curvesBelow X).card : ℝ) := by
    exact_mod_cast hcount
  have hdpos : 0 < ((curvesBelow X).card : ℝ) :=
    (mul_pos hkpos hbpos).trans_le hcount'
  unfold proportion
  apply (div_lt_iff₀ hdpos).mpr
  calc
    _ ≤ (rationalCMJ.card : ℝ) * ((bCoefficients X).card : ℝ) := by exact_mod_cast cm_count_le hX
    _ < (ε * (k : ℝ)) * ((bCoefficients X).card : ℝ) := mul_lt_mul_of_pos_right hsmall hbpos
    _ = ε * ((k : ℝ) * ((bCoefficients X).card : ℝ)) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount' hε.le

private lemma proportion_mono {family larger : Set Curve} (h : family ⊆ larger) (X : ℕ) :
    proportion family X ≤ proportion larger X := by
  classical
  unfold proportion
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right (curvesBelow X)
    (fun _ _ hE => h hE))

private lemma proportion_union_le (family other : Set Curve) (X : ℕ) :
    proportion (family ∪ other) X ≤ proportion family X + proportion other X := by
  classical
  unfold proportion
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Set.mem_union, Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

private lemma proportions_bounded_below (family : Set Curve) :
    IsBoundedUnder (· ≥ ·) atTop (proportion family) :=
  isBoundedUnder_of ⟨0, proportion_nonneg family⟩

private lemma proportions_bounded_above (family : Set Curve) :
    IsBoundedUnder (· ≤ ·) atTop (proportion family) :=
  isBoundedUnder_of ⟨1, proportion_le_one family⟩

private lemma lowerDensity_union_cm (family : Set Curve) :
    lowerDensity (family ∪ cmCurves) = lowerDensity family := by
  unfold lowerDensity
  have lb := proportions_bounded_below family
  have ub := proportions_bounded_above family
  have lbc := proportions_bounded_below cmCurves
  have ubc := proportions_bounded_above cmCurves
  have lbu := proportions_bounded_below (family ∪ cmCurves)
  have ubu := proportions_bounded_above (family ∪ cmCurves)
  apply le_antisymm
  · calc
      _ ≤ liminf (proportion cmCurves + proportion family) atTop := by
        apply liminf_le_liminf (Eventually.of_forall fun X => ?_) lbu
          (Filter.isCoboundedUnder_ge_add ubc ub.isCoboundedUnder_flip)
        simpa [Pi.add_apply, add_comm] using proportion_union_le family cmCurves X
      _ ≤ limsup (proportion cmCurves) atTop + liminf (proportion family) atTop :=
        liminf_add_le lbc ubc lb ub.isCoboundedUnder_flip
      _ = liminf (proportion family) atTop := by
        rw [cm_proportion_tendsto_zero.limsup_eq, zero_add]
  · exact liminf_le_liminf
      (Eventually.of_forall fun X => proportion_mono Set.subset_union_left X)
      lb ubu.isCoboundedUnder_flip

end OMA.S_mo_303035

theorem OMA.solution : type_of% @OMA.S_mo_303035.main := by
  intro previouslyVerified _
  exact OMA.S_mo_303035.lowerDensity_union_cm previouslyVerified
