import OMAStatements.S_mo_386445
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
The q-Euler expansion identifies each coefficient as the mass of a sum of
geometric-odds Bernoulli variables. Splitting the product by residue classes
gives a Cauchy convolution. At a critical value of x, the target coefficient
for residue zero is a mode, and the convolution cannot exceed that mode.
A log-support inequality transfers this bound from the critical x to every x.
-/

open scoped BigOperators
open Finset
namespace QName386445
noncomputable def coeff (q : ℝ) (j : ℕ) : ℝ :=
  q ^ (j * (j-1) / 2) / (∏ i ∈ Icc 1 j, (1-q^i))

@[simp] theorem coeff_zero (q : ℝ) : coeff q 0 = 1 := by
  simp [coeff]

theorem pochhammer_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    0 < ∏ i ∈ Icc 1 j, (1 - q ^ i) := by
  refine Finset.prod_pos fun i hi => sub_pos.mpr ?_
  have hi' : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  exact pow_lt_one₀ hq0.le hq1 (by omega)

theorem coeff_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) : 0 < coeff q j :=
  div_pos (pow_pos hq0 _) (pochhammer_pos hq0 hq1 j)

private theorem tri_succ (j : ℕ) :
    (j+1) * ((j+1)-1) / 2 = j * (j-1) / 2 + j := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  simpa using (Nat.choose_succ_succ' j 1).trans (add_comm _ _)

private theorem pochhammer_step (q : ℝ) (j : ℕ) :
    (∏ i ∈ Icc 1 (j+1), (1-q^i)) =
      (1-q^(j+1)) * ∏ i ∈ Icc 1 j, (1-q^i) := by
  have hI : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hI, Finset.prod_insert (by simp)]

theorem coeff_succ_relation {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    coeff q (j+1) * (1-q^(j+1)) = q^j * coeff q j := by
  have hD := (pochhammer_pos hq0 hq1 j).ne'
  have hf : 1 - q^(j+1) ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
  unfold coeff
  rw [pochhammer_step, tri_succ, pow_add]
  field_simp [hD, hf]


end QName386445

namespace QName386445

open scoped BigOperators Topology
open Filter Finset

noncomputable def ePhi (q x : ℝ) : ℝ := ∏' j : ℕ, (1 + q ^ j * x)

noncomputable def series (q x : ℝ) : ℝ := ∑' j : ℕ, coeff q j * x ^ j

private theorem pochhammer_lower {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    (1-q)^j ≤ ∏ i ∈ Icc 1 j, (1-q^i) := by
  calc
    (1-q)^j = ∏ _i ∈ Icc 1 j, (1-q) := by
      simp [Finset.prod_const, Nat.card_Icc]
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i hi
        exact sub_nonneg.mpr hq1.le
      · intro i hi
        apply sub_le_sub_left
        have hi' := (Finset.mem_Icc.mp hi).1
        simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le hi'

theorem summable_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    Summable (fun j : ℕ => coeff q j * x^j) := by
  let d := 1-q
  have hd : 0 < d := sub_pos.mpr hq1
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (x/d)
  have hN : ∀ᶠ n : ℕ in atTop, q^n*(x/d) ≤ 1/2 := by
    apply Tendsto.eventually_le_const (by norm_num : (0:ℝ)*(x/d) < 1/2) hz
  obtain ⟨N,hN⟩ := eventually_atTop.1 hN
  have hbound (j : ℕ) (hj : 2*N+1 ≤ j) : coeff q j*x^j ≤ (1/2 : ℝ)^j := by
    let t := j*(j-1)/2
    have ht : j*N ≤ t := by
      dsimp [t]
      apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2
      rw [Nat.mul_assoc, Nat.mul_comm N 2]
      exact Nat.mul_le_mul_left _ (by omega)
    have hD : (1-q)^j ≤ ∏ i ∈ Icc 1 j, (1-q^i) := pochhammer_lower hq0 hq1 j
    calc
      coeff q j * x^j ≤ (q^t/d^j)*x^j := by
        unfold coeff
        apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx _)
        exact div_le_div_of_nonneg_left (pow_nonneg hq0.le _) (pow_pos hd _) hD
      _ = q^t*(x/d)^j := by rw [div_pow]; ring
      _ ≤ q^(j*N)*(x/d)^j := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq0.le hq1.le ht) (pow_nonneg (div_nonneg hx hd.le) _)
      _ = (q^N*(x/d))^j := by rw [mul_pow, ← pow_mul, Nat.mul_comm]
      _ ≤ (1/2)^j := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hq0.le _) (div_nonneg hx hd.le))
        (hN N le_rfl) j
  apply (summable_nat_add_iff (2*N+1)).mp
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (coeff_pos hq0 hq1 _).le (pow_nonneg hx _))
    (fun j => hbound _ (by omega)) ?_
  exact (summable_nat_add_iff (2*N+1)).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))

theorem series_eq_one_add {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    series q x = 1 + ∑' j : ℕ, coeff q (j+1) * x^(j+1) := by
  unfold series
  rw [(summable_series hq0 hq1 hx).tsum_eq_zero_add]
  simp

theorem one_le_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    1 ≤ series q x := by
  rw [series_eq_one_add hq0 hq1 hx]
  exact le_add_of_nonneg_right (tsum_nonneg fun j =>
    mul_nonneg (coeff_pos hq0 hq1 _).le (pow_nonneg hx _))

theorem series_step {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    series q x = (1+x)*series q (q*x) := by
  have hqx := mul_nonneg hq0.le hx
  have hs0 := summable_series hq0 hq1 hqx
  have hs : Summable (fun j : ℕ => coeff q (j+1)*(q*x)^(j+1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have ht (j : ℕ) : coeff q (j+1)*x^(j+1) =
      coeff q (j+1)*(q*x)^(j+1) + x*(coeff q j*(q*x)^j) := by
    have h := congrArg (fun y : ℝ => y*(x^j*x)) (coeff_succ_relation hq0 hq1 j)
    simp only [mul_pow, pow_succ]
    simp only [pow_succ] at h
    linear_combination h
  calc
    series q x =
        1 + ∑' j : ℕ, (coeff q (j+1)*(q*x)^(j+1) + x*(coeff q j*(q*x)^j)) := by
      rw [series_eq_one_add hq0 hq1 hx]
      simp_rw [ht]
    _ = (1 + ∑' j : ℕ, coeff q (j+1)*(q*x)^(j+1)) + x*series q (q*x) := by
      rw [hs.tsum_add (hs0.mul_left x), tsum_mul_left]
      unfold series
      ring
    _ = (1+x)*series q (q*x) := by
      rw [← series_eq_one_add hq0 hq1 hqx]
      ring


end QName386445

namespace QName386445
open scoped BigOperators Topology
open Filter Finset

theorem series_geometric_bound {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x)
    (n : ℕ) : series q (q^n*x) ≤ 1 + q^n*(series q x - 1) := by
  have hxn := mul_nonneg (pow_nonneg hq0.le n) hx
  have hs : Summable (fun j : ℕ => coeff q (j+1)*(q^n*x)^(j+1)) :=
    (summable_nat_add_iff 1).mpr (summable_series hq0 hq1 hxn)
  have hs' : Summable (fun j : ℕ => coeff q (j+1)*x^(j+1)) :=
    (summable_nat_add_iff 1).mpr (summable_series hq0 hq1 hx)
  rw [series_eq_one_add hq0 hq1 hxn, series_eq_one_add hq0 hq1 hx, add_sub_cancel_left]
  rw [← tsum_mul_left]
  apply add_le_add_right
  refine hs.tsum_le_tsum (fun j => ?_) (hs'.mul_left (q^n))
  rw [mul_pow]
  have hpow : (q^n)^(j+1) ≤ q^n := by
    calc
      (q^n)^(j+1) ≤ (q^n)^1 :=
        pow_le_pow_of_le_one (pow_nonneg hq0.le _) (pow_le_one₀ hq0.le hq1.le) (by omega)
      _ = q^n := pow_one _
  calc
    coeff q (j+1) * ((q^n)^(j+1)*x^(j+1)) =
      (q^n)^(j+1)*(coeff q (j+1)*x^(j+1)) := by ring
    _ ≤ q^n*(coeff q (j+1)*x^(j+1)) :=
      mul_le_mul_of_nonneg_right hpow (mul_nonneg (coeff_pos hq0 hq1 _).le (pow_nonneg hx _))

theorem series_geometric_tendsto {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => series q (q^n*x)) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const (series q x - 1)
  have hu : Tendsto (fun n : ℕ => 1 + q^n*(series q x - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => one_le_series hq0 hq1 (mul_nonneg (pow_nonneg hq0.le _) hx))
    (series_geometric_bound hq0 hq1 hx)

theorem hasProd_phi_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    HasProd (fun j : ℕ => 1+q^j*x) (series q x) := by
  have hF (n : ℕ) : series q x =
      (∏ j ∈ range n, (1+q^j*x)) * series q (q^n*x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ]
      have hqn : 0 ≤ q^n*x := mul_nonneg (pow_nonneg hq0.le _) hx
      rw [ih, series_step hq0 hq1 hqn, pow_succ]
      rw [show q^n*q*x = q*(q^n*x) by ring]
      ring
  have hs := series_geometric_tendsto hq0 hq1 hx
  have hparts (n : ℕ) :
      (∏ j ∈ range n, (1+q^j*x)) = series q x / series q (q^n*x) := by
    have hg := one_le_series hq0 hq1 (mul_nonneg (pow_nonneg hq0.le n) hx)
    exact (eq_div_iff (by linarith)).2 (hF n).symm
  have hp : Tendsto (fun n : ℕ => ∏ j ∈ range n, (1+q^j*x)) atTop (𝓝 (series q x)) := by
    have hh := (tendsto_const_nhds (x := series q x)).div hs (one_ne_zero : (1:ℝ) ≠ 0)
    rw [div_one] at hh
    apply hh.congr'
    exact Eventually.of_forall fun n => (hparts n).symm
  have hfac (i : ℕ) : 1 ≤ 1+q^i*x :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg hq0.le _) hx)
  have hmono : Monotone (fun s : Finset ℕ => ∏ j ∈ s, (1+q^j*x)) := by
    intro s u hsu
    exact Finset.prod_le_prod_of_subset_of_one_le hsu
      (fun i _ => zero_le_one.trans (hfac i)) (fun i _ _ => hfac i)
  change Tendsto (fun s : Finset ℕ => ∏ j ∈ s, (1+q^j*x)) atTop (𝓝 (series q x))
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨n,hn⟩ := ((tendsto_order.1 hp).1 a ha).exists
    exact eventually_atTop.2 ⟨range n, fun s hs => hn.trans_le (hmono hs)⟩
  · exact Eventually.of_forall fun s => by
      obtain ⟨n, hsn⟩ := Finset.exists_nat_subset_range s
      have hv := one_le_series hq0 hq1 (mul_nonneg (pow_nonneg hq0.le n) hx)
      have hn0 : 0 ≤ ∏ j ∈ range n, (1+q^j*x) :=
        Finset.prod_nonneg fun j _ => zero_le_one.trans (hfac j)
      have hh := mul_le_mul_of_nonneg_left hv hn0
      rw [mul_one, ← hF n] at hh
      exact ((hmono hsn).trans hh).trans_lt hb

theorem multipliable_phi {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    Multipliable (fun j : ℕ => 1+q^j*x) := (hasProd_phi_series hq0 hq1 hx).multipliable

theorem euler_series {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    ePhi q x = series q x := (hasProd_phi_series hq0 hq1 hx).tprod_eq

theorem phi_one_le {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    1 ≤ ePhi q x := by
  rw [euler_series hq0 hq1 hx]
  exact one_le_series hq0 hq1 hx

set_option maxHeartbeats 400000 in
theorem phi_residues {q x : ℝ} {m : ℕ} (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m) (hx : 0 ≤ x) :
    ePhi q x = ∏ r : Fin m, ePhi (q^m) (q^(r : ℕ)*x) := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let e : Fin m × ℕ ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv m).symm
  let f : ℕ → ℝ := fun j => 1 + q^j*x
  have hf : Multipliable f := multipliable_phi hq0 hq1 hx
  have h : Multipliable (fun p : Fin m × ℕ => f (e p)) :=
    (Equiv.multipliable_iff (f := f) e).2 hf
  have hrule (r : Fin m) : (fun j : ℕ => f (e (r,j))) =
      (fun j : ℕ => 1+(q^m)^j*(q^(r : ℕ)*x)) := by
    funext j
    change 1+q^(e (r,j))*x = 1+(q^m)^j*(q^(r : ℕ)*x)
    have he : e (r,j) = j*m+(r : ℕ) := rfl
    rw [he,pow_add,Nat.mul_comm j m,pow_mul]
    ring
  have hfac (r : Fin m) : Multipliable (fun j : ℕ => f (e (r,j))) := by
    rw [hrule r]
    exact multipliable_phi (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 hm.ne')
      (mul_nonneg (pow_nonneg hq0.le _) hx)
  calc
    ePhi q x = ∏' p : Fin m × ℕ, f (e p) := (e.tprod_eq f).symm
    _ = ∏' r : Fin m, ∏' j : ℕ, f (e (r,j)) := h.tprod_prod' hfac
    _ = ∏ r : Fin m, ∏' j : ℕ, f (e (r,j)) := tprod_fintype _
    _ = ∏ r : Fin m, ePhi (q^m) (q^(r : ℕ)*x) := by
      apply Finset.prod_congr rfl
      intro r hr
      exact congrArg (fun g : ℕ → ℝ => ∏' j : ℕ, g j) (hrule r)

end QName386445

open scoped BigOperators Topology
open Finset Filter Set

namespace QBernoulli

noncomputable def bernMean (q x : ℝ) : ℝ :=
  ∑' j : ℕ, (x * q ^ j) / (1 + x * q ^ j)

noncomputable def lo (Q : ℝ) (k : ℕ) : ℝ := (1 - Q ^ k) / Q ^ (k - 1)

noncomputable def hi (Q : ℝ) (k : ℕ) : ℝ := (1 - Q ^ (k + 1)) / Q ^ k

lemma lo_pos {Q : ℝ} {k : ℕ} (hq₀ : 0 < Q) (hq₁ : Q < 1) (hk : 1 ≤ k) :
    0 < lo Q k :=
  div_pos (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))) (pow_pos hq₀ _)

lemma hi_pos {Q : ℝ} (hq₀ : 0 < Q) (hq₁ : Q < 1) (k : ℕ) : 0 < hi Q k :=
  div_pos (sub_pos.mpr (pow_lt_one₀ hq₀.le hq₁ (by omega))) (pow_pos hq₀ _)

lemma lo_le_hi {Q : ℝ} {k : ℕ} (hq₀ : 0 < Q) (hq₁ : Q < 1) (hk : 1 ≤ k) :
    lo Q k ≤ hi Q k := by
  unfold lo hi
  apply (div_le_div_iff₀ (pow_pos hq₀ _) (pow_pos hq₀ _)).2
  have hs : Q^k = Q^(k-1)*Q := by
    conv_lhs => rw [show k=k-1+1 by omega]
    rw [pow_succ]
  have hnum : (1-Q^k)*Q ≤ 1-Q^(k+1) := by
    rw [pow_succ]
    nlinarith only [hq₁]
  calc
    (1-Q^k)*Q^k = (1-Q^k)*(Q^(k-1)*Q) := by rw [←hs]
    _ = Q^(k-1)*((1-Q^k)*Q) := by ring
    _ ≤ Q^(k-1)*(1-Q^(k+1)) := mul_le_mul_of_nonneg_left hnum (pow_nonneg hq₀.le _)
    _ = (1-Q^(k+1))*Q^(k-1) := by ring

lemma bernMean_summable {q x : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ (x * q ^ j) / (1 + x * q ^ j)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ ((summable_geometric_of_lt_one hq₀ hq₁).mul_left x)
  · intro j
    positivity
  · intro j
    have hn : 0 ≤ x * q ^ j := by positivity
    exact div_le_self hn (by linarith)

lemma bernMean_mono {q x y : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) : bernMean q x ≤ bernMean q y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold bernMean
  refine (bernMean_summable hq₀ hq₁ hx).tsum_mono (bernMean_summable hq₀ hq₁ hy) ?_
  intro j
  have hp : 0 ≤ q ^ j := pow_nonneg hq₀ _
  have h₁ : 0 < 1 + x * q ^ j := by positivity
  have h₂ : 0 < 1 + y * q ^ j := by positivity
  apply (div_le_div_iff₀ h₁ h₂).2
  have h := mul_le_mul_of_nonneg_right hxy hp
  nlinarith only [h]

private lemma log_mix_ge {A B a b : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * Real.log A + b * Real.log B ≤ Real.log (a * A + b * B) := by
  let M := a * A + b * B
  have hM : 0 < M := by
    rcases eq_or_lt_of_le ha with h | h
    · have hb' : b = 1 := by linarith
      simpa [M, ← h, hb'] using hB
    · exact add_pos_of_pos_of_nonneg (mul_pos h hA) (mul_nonneg hb hB.le)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hA hM)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hB hM)
  rw [Real.log_div hA.ne' hM.ne'] at h1
  rw [Real.log_div hB.ne' hM.ne'] at h2
  have h := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
    (mul_le_mul_of_nonneg_left h2 hb)
  have hh : a * (A / M - 1) + b * (B / M - 1) = 0 := by
    calc
      _ = (a*A+b*B)/M - (a+b) := by ring
      _ = 0 := by rw [show a*A+b*B=M from rfl, div_self hM.ne', hab, sub_self]
  rw [hh] at h
  have hs := congrArg (fun x : ℝ ↦ x * Real.log M) hab
  change a * Real.log A + b * Real.log B ≤ Real.log M
  nlinarith only [h, hs]

private lemma mean_log_step {q t : ℝ} (hq : 0 < q) (ht : 0 ≤ t) :
    (-(Real.log q)) * (q * t / (1 + q * t)) ≤
      Real.log (1 + t) - Real.log (1 + q * t) := by
  let a : ℝ := q * t / (1 + q * t)
  have hqt : 0 ≤ q * t := mul_nonneg hq.le ht
  have hden : 0 < 1 + q * t := by positivity
  have ha₀ : 0 ≤ a := div_nonneg hqt hden.le
  have ha₁ : a ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
  have hmix := log_mix_ge (A := 1) (B := q⁻¹) (a := 1 - a) (b := a)
    zero_lt_one (inv_pos.mpr hq) (sub_nonneg.mpr ha₁) ha₀ (by ring)
  have harg : (1 - a) * 1 + a * q⁻¹ = (1 + t) / (1 + q * t) := by
    dsimp [a]
    field_simp <;> ring
  rw [Real.log_one, mul_zero, zero_add, harg, Real.log_inv,
    Real.log_div (by positivity) hden.ne'] at hmix
  change -Real.log q * a ≤ _
  simpa only [mul_comm] using hmix

lemma bernMean_le_log {q x : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hx : 0 ≤ x) :
    bernMean q x ≤ x / (1 + x) + Real.log (1 + x) / (-Real.log q) := by
  let f := fun j : ℕ ↦ (x * q ^ j) / (1 + x * q ^ j)
  let g := fun j : ℕ ↦ Real.log (1 + x * q ^ j)
  let L := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hf : Summable f := bernMean_summable hq₀.le hq₁ hx
  have hfs : Summable (fun j : ℕ ↦ f (j + 1)) := (summable_nat_add_iff 1).mpr hf
  have hstep (j : ℕ) : L * f (j+1) ≤ g j - g (j+1) := by
    have h := mean_log_step hq₀ (show 0 ≤ x * q ^ j by positivity)
    simpa only [L, f, g, pow_succ, mul_assoc, mul_left_comm, mul_comm] using h
  have htel (n : ℕ) : (∑ j ∈ range n, (g j - g (j+1))) = g 0 - g n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have hfin (n : ℕ) : (∑ j ∈ range n, f (j+1)) ≤ g 0 / L := by
    apply (le_div_iff₀ hL).mpr
    rw [mul_comm, mul_sum]
    refine (sum_le_sum (fun j _ ↦ hstep j)).trans ?_
    rw [htel]
    apply sub_le_self
    exact Real.log_nonneg (le_add_of_nonneg_right (show 0 ≤ x * q ^ n by positivity))
  have htail := le_of_tendsto' hfs.hasSum.tendsto_sum_nat hfin
  change (∑' j, f j) ≤ _
  rw [hf.tsum_eq_zero_add]
  simpa [f, g, L] using add_le_add_left htail (f 0)

private lemma scaled_mul_log_le {d u : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d < 1)
    (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    (1 + d * u) * Real.log (1 + d * u) ≤ u * (-Real.log (1 - d)) := by
  let A := 1 + d * u
  let B := 1 + d
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let a := (1 - u) / A
  let b := u * B / A
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hu₁) hA.le
  have hb : 0 ≤ b := div_nonneg (mul_nonneg hu₀ hB.le) hA.le
  have hab : a + b = 1 := by
    dsimp [a, b, B, A]
    field_simp <;> ring
  have hmix := log_mix_ge (A := 1) (B := B⁻¹) zero_lt_one
    (inv_pos.mpr hB) ha hb hab
  have harg : a * 1 + b * B⁻¹ = A⁻¹ := by
    dsimp [a, b]
    field_simp <;> ring
  rw [Real.log_one, mul_zero, zero_add, harg, Real.log_inv, Real.log_inv] at hmix
  have hcon : A * Real.log A ≤ u * (B * Real.log B) := by
    have hh := mul_le_mul_of_nonneg_left hmix hA.le
    have hb' : A * b = u * B := by dsimp [b]; field_simp
    rw [← mul_assoc, hb'] at hh
    nlinarith only [hh]
  have hd : 0 < 1 - d := sub_pos.mpr hd₁
  have hdb : 0 < (1+d)*(1-d) := mul_pos hB hd
  have hb_log := Real.log_le_sub_one_of_pos hB
  have hd_log := Real.log_le_sub_one_of_pos hdb
  rw [Real.log_mul hB.ne' hd.ne'] at hd_log
  have hm := mul_le_mul_of_nonneg_left hb_log hd₀
  have hbl : B * Real.log B ≤ -Real.log (1 - d) := by
    dsimp [B] at *
    nlinarith only [hd_log, hm]
  exact hcon.trans (mul_le_mul_of_nonneg_left hbl hu₀)

lemma bernMean_lo_le {Q : ℝ} {k : ℕ} (hq₀ : 0 < Q) (hq₁ : Q < 1) (hk : 1 ≤ k) :
    bernMean Q (lo Q k) ≤ k := by
  let u := Q ^ (k - 1)
  let A := 1 + (1 - Q) * u
  let L := -Real.log Q
  let x := lo Q k
  have hu₀ : 0 < u := pow_pos hq₀ _
  have hu₁ : u ≤ 1 := pow_le_one₀ hq₀.le hq₁.le
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hx : 0 ≤ x := by
    unfold x lo
    exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ hq₀.le hq₁.le)) hu₀.le
  have hux : u * (1 + x) = A := by
    have hpow : Q ^ k = u * Q := by
      conv_lhs => rw [show k = k - 1 + 1 by omega]
      rw [pow_succ]
    dsimp [x, lo]
    rw [hpow]
    change u * (1 + (1 - u * Q) / u) = A
    dsimp [A]
    field_simp <;> ring
  have hscaled : A * Real.log A ≤ u * L := by
    simpa only [A, L, sub_sub_cancel] using
      (scaled_mul_log_le (d := 1 - Q) (u := u) (sub_nonneg.mpr hq₁.le)
        (by linarith) hu₀.le hu₁)
  have hlog : Real.log A / L ≤ u / A := by
    apply (div_le_div_iff₀ hL hA).mpr
    nlinarith only [hscaled]
  have hlog1 : Real.log (1 + x) / L = (↑(k - 1) : ℝ) + Real.log A / L := by
    have h := Real.log_mul hu₀.ne' (show (1+x) ≠ 0 by positivity)
    rw [hux] at h
    have hlogu : Real.log u = -(↑(k - 1) : ℝ) * L := by
      rw [show u = Q ^ (k - 1) from rfl, Real.log_pow]
      dsimp [L]
      ring
    rw [hlogu] at h
    apply (div_eq_iff hL.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ hL.ne']
    linarith
  have hunorm : u / A = 1 / (1 + x) := by
    apply (div_eq_div_iff hA.ne' (show 1+x ≠ 0 by positivity)).2
    simpa only [one_mul] using hux
  have hcast : (↑(k - 1) : ℝ) + 1 = k := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    ring
  calc
    bernMean Q x ≤ x / (1+x) + Real.log (1+x) / L := bernMean_le_log hq₀ hq₁ hx
    _ = x / (1+x) + ((↑(k-1) : ℝ) + Real.log A / L) := by rw [hlog1]
    _ ≤ x / (1+x) + ((↑(k-1) : ℝ) + u/A) := by linarith only [hlog]
    _ = k := by
      rw [hunorm, ← hcast]
      have h : x/(1+x) + 1/(1+x) = 1 := by rw [← add_div]; field_simp <;> ring
      linarith only [h]

end QBernoulli

-- Continuous weighted means, and support inequalities for their positive products.

namespace QName386445
noncomputable section
open Set Filter
open scoped BigOperators

section Weighted
variable {ι : Type*}

def wProb (t x : ℝ) : ℝ := x*t/(1+x*t)
def wMean (w : ι → ℝ) (x : ℝ) : ℝ := ∑' i, wProb (w i) x
def wProd (w : ι → ℝ) (x : ℝ) : ℝ := ∏' i, (1+x*w i)

theorem wProb_nonneg (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) : 0 ≤ wProb t x := by
  unfold wProb
  positivity

theorem wProb_le_mul (t x : ℝ) (ht : 0 ≤ t) (hx : 0 ≤ x) : wProb t x ≤ x*t := by
  unfold wProb
  apply (div_le_iff₀ (show 0 < 1+x*t by positivity)).2
  nlinarith [sq_nonneg (x*t)]

theorem wMean_summable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    (x : ℝ) (hx : 0 ≤ x) : Summable (fun i => wProb (w i) x) := by
  apply (hws.mul_left x).of_nonneg_of_le
  · exact fun i => wProb_nonneg _ _ (hw i) hx
  · exact fun i => wProb_le_mul _ _ (hw i) hx

theorem wMean_mono (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : wMean w x ≤ wMean w y := by
  have hy := hx.trans hxy
  apply (wMean_summable w hw hws x hx).tsum_le_tsum _ (wMean_summable w hw hws y hy)
  intro i
  unfold wProb
  apply (div_le_div_iff₀ (by have := hw i; positivity) (by have := hw i; positivity)).2
  have hi := mul_le_mul_of_nonneg_right hxy (hw i)
  nlinarith

theorem wMean_continuousOn (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    (a b : ℝ) (ha : 0 ≤ a) : ContinuousOn (wMean w) (Set.Icc a b) := by
  unfold wMean
  refine continuousOn_tsum ?_ (hws.mul_left (max 0 b)) ?_
  · intro i
    unfold wProb
    have hm : ContinuousOn (fun x : ℝ => x*w i) (Set.Icc a b) :=
      (continuous_id.mul continuous_const).continuousOn
    have hd : ContinuousOn (fun x : ℝ => 1+x*w i) (Set.Icc a b) := continuousOn_const.add hm
    refine hm.div hd ?_
    intro x hx
    have hx0 : 0 ≤ x := ha.trans hx.1
    exact ne_of_gt (by have := hw i; positivity)
  · intro i x hx
    have hx0 := ha.trans hx.1
    have hxb : x ≤ max 0 b := hx.2.trans (le_max_right _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (wProb_nonneg _ _ (hw i) hx0)]
    exact (wProb_le_mul _ _ (hw i) hx0).trans (mul_le_mul_of_nonneg_right hxb (hw i))

theorem wMean_critical (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    (a b v : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hl : wMean w a ≤ v) (hr : v ≤ wMean w b) :
    ∃ y ∈ Icc a b, wMean w y = v :=
  intermediate_value_Icc hab (wMean_continuousOn w hw hws a b ha) ⟨hl,hr⟩

private lemma log_chord (x y t : ℝ) (hx : 0 < x) (hy : 0 < y) (ht : 0 ≤ t) :
    wProb t y * Real.log (x/y) ≤ Real.log (1+x*t) - Real.log (1+y*t) := by
  let p := wProb t y
  have hp : 0 ≤ p := wProb_nonneg t y ht hy.le
  have ht' : 0 < 1+y*t := by positivity
  have hp1 : p ≤ 1 := by
    change y*t/(1+y*t) ≤ 1
    exact (div_le_iff₀ ht').2 (by linarith)
  let z := x/y
  let v := 1-p+p*z
  have hz : 0 < z := div_pos hx hy
  have hv : 0 < v := by
    by_cases h : p = 0
    · simp [v,h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp1) (mul_pos (lt_of_le_of_ne hp (Ne.symm h)) hz)
  have hA := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < 1/v by positivity)) (sub_nonneg.mpr hp1)
  have hB := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz hv)) hp
  have hzero : (1-p)*(1/v-1) + p*(z/v-1) = 0 := by
    field_simp [hv.ne']
    dsimp [v]
    ring
  rw [Real.log_div one_ne_zero hv.ne', Real.log_one] at hA
  rw [Real.log_div hz.ne' hv.ne'] at hB
  have hc : p*Real.log z ≤ Real.log v := by
    nlinarith [add_le_add hA hB]
  have he : v = (1+x*t)/(1+y*t) := by
    dsimp [v, z, p, wProb]
    field_simp [hy.ne', ht'.ne'] <;> ring
  rw [he, Real.log_div (by positivity : 1+x*t ≠ 0) ht'.ne'] at hc
  exact hc

private theorem wlog_summable (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    (x : ℝ) (hx : 0 ≤ x) : Summable (fun i => Real.log (1+x*w i)) := by
  apply (hws.mul_left x).of_nonneg_of_le
  · exact fun i => Real.log_nonneg (by linarith only [mul_nonneg hx (hw i)])
  · intro i
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+x*w i by have := hw i; positivity)
    linarith

private theorem wProd_exp (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    (x : ℝ) (hx : 0 ≤ x) :
    wProd w x = Real.exp (∑' i, Real.log (1+x*w i)) := by
  have hp := (wlog_summable w hw hws x hx).hasSum.rexp
  have hv : HasProd (fun i => 1+x*w i) _ := hp.congr_fun (fun i => by
    change 1+x*w i = Real.exp (Real.log (1+x*w i))
    exact (Real.exp_log (by have := hw i; positivity)).symm)
  exact hv.tprod_eq

theorem wProd_pos (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w) (x : ℝ) (hx : 0 ≤ x) :
    0 < wProd w x := by
  rw [wProd_exp w hw hws x hx]
  exact Real.exp_pos _

theorem log_wProd_eq (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    (x : ℝ) (hx : 0 ≤ x) : Real.log (wProd w x) = ∑' i, Real.log (1+x*w i) := by
  rw [wProd_exp w hw hws x hx, Real.log_exp]

theorem wProd_log_support (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    wMean w y * Real.log (x/y) ≤ Real.log (wProd w x) - Real.log (wProd w y) := by
  have hSx := wlog_summable w hw hws x hx.le
  have hSy := wlog_summable w hw hws y hy.le
  have hSm := wMean_summable w hw hws y hy.le
  have h := (hSm.mul_right (Real.log (x/y))).tsum_le_tsum
    (fun i => log_chord x y (w i) hx hy (hw i)) (hSx.sub hSy)
  rw [tsum_mul_right, hSx.tsum_sub hSy] at h
  rw [log_wProd_eq w hw hws x hx.le, log_wProd_eq w hw hws y hy.le]
  exact h

/-- A critical logarithmic slope yields a global bound on a product ratio. -/
theorem wProd_ratio_at_critical (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hws : Summable w)
    (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hcrit : wMean w y = k) :
    x^k / wProd w x ≤ y^k / wProd w y := by
  have h := wProd_log_support w hw hws hx hy
  rw [hcrit, Real.log_div hx.ne' hy.ne'] at h
  have hxp := wProd_pos w hw hws x hx.le
  have hyp := wProd_pos w hw hws y hy.le
  apply (Real.strictMonoOn_log.le_iff_le (show 0 < x^k/wProd w x by positivity)
    (show 0 < y^k/wProd w y by positivity)).1
  rw [Real.log_div (pow_ne_zero k hx.ne') hxp.ne', Real.log_div (pow_ne_zero k hy.ne') hyp.ne',
    Real.log_pow, Real.log_pow]
  linarith
end Weighted

section Families
variable {ι η : Type*}

def familyMean (A : Finset η) (w : η → ι → ℝ) (x : ℝ) : ℝ :=
  ∑ h ∈ A, wMean (w h) x

def familyProd (A : Finset η) (w : η → ι → ℝ) (x : ℝ) : ℝ :=
  ∏ h ∈ A, wProd (w h) x

theorem familyMean_critical (A : Finset η) (w : η → ι → ℝ)
    (hw : ∀ h ∈ A, ∀ i, 0 ≤ w h i) (hws : ∀ h ∈ A, Summable (w h))
    (a b v : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : familyMean A w a ≤ v) (hr : v ≤ familyMean A w b) :
    ∃ y ∈ Icc a b, familyMean A w y = v := by
  have hc : ContinuousOn (familyMean A w) (Icc a b) := by
    unfold familyMean
    exact continuousOn_finsetSum _ (fun h hh => wMean_continuousOn _ (hw h hh) (hws h hh) a b ha)
  exact intermediate_value_Icc hab hc ⟨hl,hr⟩

theorem familyProd_pos (A : Finset η) (w : η → ι → ℝ)
    (hw : ∀ h ∈ A, ∀ i, 0 ≤ w h i) (hws : ∀ h ∈ A, Summable (w h))
    (x : ℝ) (hx : 0 ≤ x) : 0 < familyProd A w x := by
  exact Finset.prod_pos (fun h hh => wProd_pos _ (hw h hh) (hws h hh) x hx)

theorem familyRatio_at_critical (A : Finset η) (w : η → ι → ℝ)
    (hw : ∀ h ∈ A, ∀ i, 0 ≤ w h i) (hws : ∀ h ∈ A, Summable (w h))
    (k : ℕ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hcrit : familyMean A w y = k) :
    x^k / familyProd A w x ≤ y^k / familyProd A w y := by
  have h := Finset.sum_le_sum (s := A) (fun h hh =>
    wProd_log_support (w h) (hw h hh) (hws h hh) hx hy)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib] at h
  change familyMean A w y * Real.log (x/y) ≤ _ at h
  rw [hcrit, Real.log_div hx.ne' hy.ne'] at h
  have hxp := familyProd_pos A w hw hws x hx.le
  have hyp := familyProd_pos A w hw hws y hy.le
  apply (Real.strictMonoOn_log.le_iff_le (show 0 < x^k/familyProd A w x by positivity)
    (show 0 < y^k/familyProd A w y by positivity)).1
  rw [Real.log_div (pow_ne_zero k hx.ne') hxp.ne', Real.log_div (pow_ne_zero k hy.ne') hyp.ne',
    Real.log_pow, Real.log_pow]
  have hlog (t : ℝ) (ht : 0 ≤ t) :
      Real.log (familyProd A w t) = ∑ i ∈ A, Real.log (wProd (w i) t) := by
    unfold familyProd
    exact Real.log_prod (fun i hi => (wProd_pos _ (hw i hi) (hws i hi) t ht).ne')
  rw [hlog x hx.le, hlog y hy.le]
  linarith
end Families

end
end QName386445

namespace QName386445

/-- A positive q-Euler coefficient sequence attains its largest weighted term
at k whenever x lies between the two adjacent-ratio thresholds. -/
theorem mode_of_adjacent_ratio (q x : ℝ) (hq : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x)
    (k : ℕ) (hk : 1 ≤ k) (c : ℕ → ℝ) (hpos : ∀ j, 0 ≤ c j)
    (hrec : ∀ j : ℕ, (1-q^(j+1))*c (j+1) = q^j*c j)
    (hlo : 1-q^k ≤ x*q^(k-1))
    (hhi : x*q^k ≤ 1-q^(k+1)) :
    ∀ j : ℕ, c j*x^j ≤ c k*x^k := by
  let u (j : ℕ) := c j*x^j
  have hq0 := hq.le
  have hqle := hq1.le
  have hu0 (j : ℕ) : 0 ≤ u j := mul_nonneg (hpos j) (pow_nonneg hx _)
  have hden (j : ℕ) : 0 < 1-q^(j+1) :=
    sub_pos.mpr (pow_lt_one₀ hq0 hq1 (by omega : j+1 ≠ 0))
  have hscaled (j : ℕ) : (1-q^(j+1))*u (j+1) = (x*q^j)*u j := by
    dsimp [u]
    rw [← mul_assoc, hrec j, pow_succ]
    ring
  have hinc (j : ℕ) (hj : j < k) : u j ≤ u (j+1) := by
    have hpow : q^(k-1) ≤ q^j :=
      pow_le_pow_of_le_one hq0 hqle (by omega)
    have hpow' : q^k ≤ q^(j+1) :=
      pow_le_pow_of_le_one hq0 hqle (by omega)
    have hw := mul_le_mul_of_nonneg_left hpow hx
    have hineq : 1-q^(j+1) ≤ x*q^j := by linarith
    apply (mul_le_mul_iff_right₀ (hden j)).mp
    calc
      (1-q^(j+1))*u j ≤ (x*q^j)*u j := mul_le_mul_of_nonneg_right hineq (hu0 j)
      _ = (1-q^(j+1))*u (j+1) := (hscaled j).symm
  have hdec (j : ℕ) (hj : k ≤ j) : u (j+1) ≤ u j := by
    have hpow : q^j ≤ q^k := pow_le_pow_of_le_one hq0 hqle hj
    have hpow' : q^(j+1) ≤ q^(k+1) := pow_le_pow_of_le_one hq0 hqle (by omega)
    have hw := mul_le_mul_of_nonneg_left hpow hx
    have hineq : x*q^j ≤ 1-q^(j+1) := by linarith
    apply (mul_le_mul_iff_right₀ (hden j)).mp
    calc
      (1-q^(j+1))*u (j+1) = (x*q^j)*u j := hscaled j
      _ ≤ (1-q^(j+1))*u j := mul_le_mul_of_nonneg_right hineq (hu0 j)
  have up (j r : ℕ) : j+r ≤ k → u j ≤ u (j+r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      intro hr
      exact (ih (by omega)).trans (hinc (j+r) (by omega))
  have down (r : ℕ) : u (k+r) ≤ u k := by
    induction r with
    | zero => simp
    | succ r ih =>
      exact (hdec (k+r) (by omega)).trans ih
  intro j
  rcases le_total j k with hj|hj
  · have h := up j (k-j) (by omega)
    rwa [show j+(k-j) = k by omega] at h
  · have h := down (j-k)
    rwa [show k+(j-k) = j by omega] at h
end QName386445

namespace QName386445
open scoped BigOperators

def others (m : ℕ) : Finset ℕ := (Finset.range m).erase 0

lemma mem_others {m h : ℕ} : h ∈ others m ↔ 0 < h ∧ h < m := by
  simp [others, Nat.pos_iff_ne_zero]

lemma others_card {m : ℕ} (hm : 0 < m) : (others m).card = m-1 := by
  rw [others, Finset.card_erase_of_mem (Finset.mem_range.mpr hm), Finset.card_range]

private lemma others_mirror {m h : ℕ} (hh : h ∈ others m) : m-h ∈ others m :=
  mem_others.mpr (by have h := mem_others.mp hh; omega)

theorem others_sum_mirror (m : ℕ) (f : ℕ → ℝ) :
    ∑ h ∈ others m, f (m-h) = ∑ h ∈ others m, f h := by
  refine Finset.sum_bij (fun h _ => m-h) (fun h hh => others_mirror hh) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb he
    have ha' := mem_others.mp ha
    have hb' := mem_others.mp hb
    omega
  · intro b hb
    have hbm := mem_others.mp hb
    exact ⟨m-b, others_mirror hb, by omega⟩

lemma others_sum_le (m : ℕ) (hm : 0 < m) (k : ℝ) (f : ℕ → ℝ)
    (h : ∀ j ∈ others m, f j ≤ k) : ∑ j ∈ others m, f j ≤ (m-1 : ℕ)*k := by
  calc
    ∑ j ∈ others m, f j ≤ ∑ _j ∈ others m, k := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, others_card hm]

lemma others_sum_ge_of_pairs (m : ℕ) (hm : 0 < m) (k : ℝ) (f : ℕ → ℝ)
    (h : ∀ j ∈ others m, 2*k ≤ f j + f (m-j)) :
    (m-1 : ℕ)*k ≤ ∑ j ∈ others m, f j := by
  have he := Finset.sum_le_sum h
  rw [Finset.sum_add_distrib, others_sum_mirror, Finset.sum_const, nsmul_eq_mul, others_card hm] at he
  linarith

lemma positive_thresholds (Q : ℝ) (hq : 0 < Q) (hq1 : Q < 1) (k : ℕ) (hk : 1 ≤ k) :
    0 < (1-Q^k)/Q^(k-1) ∧ (1-Q^k)/Q^(k-1) ≤ (1-Q^(k+1))/Q^k := by
  have h0 : 0 < 1-Q^k := sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))
  have h1 : 1-Q^k ≤ 1-Q^(k+1) := by
    have := pow_le_pow_of_le_one hq.le hq1.le (show k ≤ k+1 by omega)
    linarith
  have h2 : Q^k ≤ Q^(k-1) :=
    pow_le_pow_of_le_one hq.le hq1.le (Nat.sub_le _ _)
  exact ⟨div_pos h0 (pow_pos hq _), (div_le_div_of_nonneg_right h1 (by positivity)).trans
    (div_le_div_of_nonneg_left (h0.le.trans h1) (pow_pos hq _) h2)⟩

end QName386445

namespace QName386445

open scoped BigOperators
open Finset

/-- The coefficient of degree `n` in a Cauchy product. -/
noncomputable def conv (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, a kl.1 * b kl.2

theorem conv_nonneg {a b : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (n : ℕ) :
    0 ≤ conv a b n :=
  Finset.sum_nonneg (fun kl _ ↦ mul_nonneg (ha kl.1) (hb kl.2))

theorem conv_hasSum {a b : ℕ → ℝ} {A B : ℝ} (ha : HasSum a A) (hb : HasSum b B)
    (ha₀ : ∀ n, 0 ≤ a n) (hb₀ : ∀ n, 0 ≤ b n) :
    HasSum (conv a b) (A * B) := by
  have hprod : Summable (fun kl : ℕ × ℕ ↦ a kl.1 * b kl.2) := by
    refine (summable_prod_of_nonneg (f := fun kl : ℕ × ℕ ↦ a kl.1 * b kl.2) (fun kl ↦ mul_nonneg (ha₀ kl.1) (hb₀ kl.2))).2 ?_
    refine ⟨fun i ↦ hb.summable.mul_left (a i), ?_⟩
    simp_rw [tsum_mul_left, hb.tsum_eq]
    exact ha.summable.mul_right B
  have hs : Summable (conv a b) := summable_sum_mul_antidiagonal_of_summable_mul hprod
  rw [← ha.tsum_eq, ← hb.tsum_eq, ha.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hprod]
  exact hs.hasSum

theorem conv_mul_pow (a b : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    conv (fun i ↦ a i * x ^ i) (fun i ↦ b i * x ^ i) n = conv a b n * x ^ n := by
  simp only [conv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro kl hkl
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
  rw [← he, pow_add]
  ring

/-- A convolution coefficient is at most the maximal allowed first coefficient times the
total mass of the second sequence. No lower bound on the first coefficients is needed. -/
theorem conv_le_max_of_hasSum {a b : ℕ → ℝ} {M B : ℝ}
    (hM : 0 ≤ M) (ha : ∀ n, a n ≤ M) (hb : ∀ n, 0 ≤ b n)
    (hsb : HasSum b B) (n : ℕ) : conv a b n ≤ M * B := by
  calc
    conv a b n ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, M * b kl.2 := by
      exact Finset.sum_le_sum (fun kl _ ↦ mul_le_mul_of_nonneg_right (ha kl.1) (hb kl.2))
    _ = M * ∑ j ∈ Finset.range (n + 1), b j := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simpa using (Finset.sum_range_reflect b (n+1))
    _ ≤ M * B := by
      apply mul_le_mul_of_nonneg_left _ hM
      rw [← hsb.tsum_eq]
      exact hsb.summable.sum_le_tsum _ (fun i _ ↦ hb i)


/-- Weighted convolution realizes the product of the two nonnegative power series at `x`. -/
theorem conv_hasSum_weighted {a b : ℕ → ℝ} {x A B : ℝ}
    (hx : 0 ≤ x) (ha₀ : ∀ n, 0 ≤ a n) (hb₀ : ∀ n, 0 ≤ b n)
    (ha : HasSum (fun n ↦ a n * x ^ n) A)
    (hb : HasSum (fun n ↦ b n * x ^ n) B) :
    HasSum (fun n ↦ conv a b n * x ^ n) (A * B) := by
  have h := conv_hasSum ha hb (fun n ↦ mul_nonneg (ha₀ n) (pow_nonneg hx n))
    (fun n ↦ mul_nonneg (hb₀ n) (pow_nonneg hx n))
  have e : conv (fun i ↦ a i * x ^ i) (fun i ↦ b i * x ^ i) =
      fun n ↦ conv a b n * x ^ n := funext (conv_mul_pow a b x)
  rwa [e] at h

/-- Coefficient sequence for a finite product of nonnegative power series. -/
theorem exists_series_finset_product {ι : Type*} (s : Finset ι) (a : ι → ℕ → ℝ)
    (F : ι → ℝ → ℝ)
    (ha : ∀ i ∈ s, ∀ j, 0 ≤ a i j)
    (hs : ∀ i ∈ s, ∀ x : ℝ, 0 ≤ x → HasSum (fun n ↦ a i n * x ^ n) (F i x)) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧
      ∀ x : ℝ, 0 ≤ x → HasSum (fun n ↦ b n * x ^ n) (∏ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun n ↦ if n = 0 then 1 else 0, ?_, ?_⟩
    · intro n
      change 0 ≤ (if n = 0 then (1 : ℝ) else 0)
      split <;> simp
    · intro x hx
      rw [Finset.prod_empty]
      have e : (fun n : ℕ ↦ (if n = 0 then 1 else 0) * x ^ n) =
          (fun n : ℕ ↦ if n = 0 then 1 else 0) := by
        funext n
        by_cases hn : n = 0 <;> simp [hn]
      rw [e]
      exact hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  | @insert i s hi ih =>
    obtain ⟨b, hb, hsum⟩ := ih
      (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
    have hi' := Finset.mem_insert_self i s
    refine ⟨conv (a i) b, conv_nonneg (ha i hi') hb, ?_⟩
    intro x hx
    rw [Finset.prod_insert hi]
    exact conv_hasSum_weighted hx (ha i hi') hb (hs i hi' x hx) (hsum x hx)

private theorem tail_estimate {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hs : Summable a) (n : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    let t := ∑' i : ℕ, a (i + (n+1)) * x ^ (i+1)
    0 ≤ t ∧ t ≤ x * ∑' i, a i := by
  have hsub : Summable (fun i : ℕ ↦ a (i + (n+1))) := (summable_nat_add_iff (n+1)).2 hs
  have hbig := hsub.mul_right x
  have hle (i : ℕ) : a (i+(n+1)) * x ^ (i+1) ≤ a (i+(n+1)) * x := by
    apply mul_le_mul_of_nonneg_left _ (ha _)
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hx₀ hx₁ (n := i)) hx₀
  have hsmall : Summable (fun i : ℕ ↦ a (i + (n+1)) * x ^ (i+1)) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (ha _) (pow_nonneg hx₀ _)) hle hbig
  refine ⟨tsum_nonneg (fun i ↦ mul_nonneg (ha _) (pow_nonneg hx₀ _)), ?_⟩
  calc
    (∑' i : ℕ, a (i+(n+1)) * x ^ (i+1)) ≤ ∑' i : ℕ, a (i+(n+1)) * x :=
      hsmall.tsum_le_tsum hle hbig
    _ = x * ∑' i : ℕ, a (i+(n+1)) := by rw [tsum_mul_right, mul_comm]
    _ ≤ x * ∑' i, a i := by
      apply mul_le_mul_of_nonneg_left _ hx₀
      rw [← hs.sum_add_tsum_nat_add (n+1)]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ ha i)

private theorem weighted_decompose {a : ℕ → ℝ} {x A : ℝ}
    (hs : HasSum (fun n ↦ a n * x ^ n) A) (n : ℕ) :
    A = (∑ j ∈ Finset.range n, a j * x ^ j) +
      (a n + ∑' i : ℕ, a (i + (n+1)) * x ^ (i+1)) * x ^ n := by
  rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add (n+1), Finset.sum_range_succ]
  have htail : ∀ i : ℕ, a (i + (n+1)) * x ^ (i+(n+1)) =
      (a (i + (n+1)) * x ^ (i+1)) * x ^ n := by
    intro i
    rw [show i+(n+1) = i+1+n by omega, pow_add (m := i+1)]
    rw [show i+1+n = i+(n+1) by omega, mul_assoc]
  simp_rw [htail, tsum_mul_right]
  ring

/-- Two nonnegative power series with equal sums for all `0 < x ≤ 1` have equal coefficients.
The proof compares their shifted tails at arbitrarily small positive arguments. -/
theorem coeff_eq_of_hasSum_eq {a b : ℕ → ℝ} {F : ℝ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hA : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ a j * x ^ j) (F x))
    (hB : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ b j * x ^ j) (F x)) :
    a = b := by
  have hsa : Summable a := by simpa only [one_pow, mul_one] using (hA 1 zero_lt_one le_rfl).summable
  have hsb : Summable b := by simpa only [one_pow, mul_one] using (hB 1 zero_lt_one le_rfl).summable
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have htail (x : ℝ) (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
        a n + (∑' i : ℕ, a (i+(n+1)) * x ^ (i+1)) =
        b n + (∑' i : ℕ, b (i+(n+1)) * x ^ (i+1)) := by
      have hE := (weighted_decompose (hA x hx₀ hx₁) n).symm.trans
        (weighted_decompose (hB x hx₀ hx₁) n)
      have hpre : (∑ j ∈ Finset.range n, a j * x ^ j) =
          ∑ j ∈ Finset.range n, b j * x ^ j := by
        exact Finset.sum_congr rfl (fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)])
      rw [hpre] at hE
      exact mul_right_cancel₀ (ne_of_gt (pow_pos hx₀ n)) (add_left_cancel hE)
    have heps (C : ℝ) (hC : 0 ≤ C) (δ : ℝ) (hδ : 0 < δ) :
        ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ x * C < δ := by
      let x := min 1 (δ / (C+1))
      have hC' : 0 < C+1 := by linarith
      have hpos : 0 < x := lt_min zero_lt_one (div_pos hδ hC')
      refine ⟨x, hpos, min_le_left _ _, ?_⟩
      have hm := (le_div_iff₀ hC').mp (min_le_right (1 : ℝ) (δ / (C+1)))
      change x * (C+1) ≤ δ at hm
      rw [mul_add, mul_one] at hm
      linarith
    apply le_antisymm
    · apply le_of_not_gt
      intro hn
      have hc : 0 ≤ ∑' i, b i := tsum_nonneg hb
      obtain ⟨x, hx₀, hx₁, hx⟩ := heps (∑' i, b i) hc (a n - b n) (by linarith)
      have ht₁ := (tail_estimate ha hsa n hx₀.le hx₁).1
      have ht₂ := (tail_estimate hb hsb n hx₀.le hx₁).2
      linarith [htail x hx₀ hx₁]
    · apply le_of_not_gt
      intro hn
      have hc : 0 ≤ ∑' i, a i := tsum_nonneg ha
      obtain ⟨x, hx₀, hx₁, hx⟩ := heps (∑' i, a i) hc (b n - a n) (by linarith)
      have ht₁ := (tail_estimate ha hsa n hx₀.le hx₁).2
      have ht₂ := (tail_estimate hb hsb n hx₀.le hx₁).1
      linarith [htail x hx₀ hx₁]


theorem conv_eq_of_hasSum_mul {a b c : ℕ → ℝ} {A B : ℝ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (hA : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ a j * x ^ j) (A x))
    (hB : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ b j * x ^ j) (B x))
    (hC : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ c j * x ^ j) (A x * B x)) :
    c = conv a b := by
  apply coeff_eq_of_hasSum_eq hc (conv_nonneg ha hb) hC
  intro x hx hx'
  exact conv_hasSum_weighted hx.le ha hb (hA x hx hx') (hB x hx hx')

/-- If the generating function of `c` is the product of the generating functions of
`a` and `b`, and `b` has total mass one, then each coefficient of `c` is bounded by a
maximal coefficient of `a`. -/
theorem series_coeff_le_mode_of_hasSum_mul {a b c : ℕ → ℝ} {A B : ℝ → ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) (hc : ∀ n, 0 ≤ c n)
    (hA : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ a j * x ^ j) (A x))
    (hB : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ b j * x ^ j) (B x))
    (hC : ∀ x : ℝ, 0 < x → x ≤ 1 → HasSum (fun j ↦ c j * x ^ j) (A x * B x))
    (hB1 : B 1 = 1) (k : ℕ) (hMode : ∀ j, a j ≤ a k) (n : ℕ) : c n ≤ a k := by
  rw [conv_eq_of_hasSum_mul ha hb hc hA hB hC]
  have hsum : HasSum b 1 := by
    simpa only [one_pow, mul_one, hB1] using hB 1 zero_lt_one le_rfl
  simpa only [mul_one] using conv_le_max_of_hasSum (ha k) hMode hb hsum n

end QName386445

namespace QName386445

open scoped BigOperators
open Finset

/-- The finite mean of Bernoulli inputs with odds `x*q^j`. -/
noncomputable def monoMean (q x : ℝ) : ℝ :=
  ∑' j : ℕ, (x * q ^ j) / (1 + x * q ^ j)

private theorem monoMean_summable {q x : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ (x * q ^ j) / (1 + x * q ^ j)) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) ?_
    ((summable_geometric_of_lt_one hq₀ hq₁).mul_left x)
  intro j
  exact div_le_self (mul_nonneg hx (pow_nonneg hq₀ _))
    (le_add_of_nonneg_right (mul_nonneg hx (pow_nonneg hq₀ _)))

/-- A telescoping upper bound for the change in the geometric-odds Bernoulli mean. -/
theorem monoMean_add_sub_le {q z δ : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    monoMean q (z + δ) - monoMean q z ≤ δ / ((1 - q) * (1 + z)) := by
  let b := fun j : ℕ ↦ q ^ j / (1 + z * q ^ j)
  let f := fun j : ℕ ↦ ((z+δ) * q ^ j) / (1 + (z+δ) * q ^ j)
  let g := fun j : ℕ ↦ (z * q ^ j) / (1 + z * q ^ j)
  have hq : 0 < 1 - q := sub_pos.mpr hq₁
  have hzs : 0 ≤ z+δ := add_nonneg hz hδ
  have hsB : Summable b := by
    refine Summable.of_nonneg_of_le (fun j ↦ by dsimp [b]; positivity) ?_
      (summable_geometric_of_lt_one hq₀ hq₁)
    intro j
    exact div_le_self (pow_nonneg hq₀ _) (le_add_of_nonneg_right (mul_nonneg hz (pow_nonneg hq₀ _)))
  have hsBt : Summable (fun j : ℕ ↦ b (j+1)) := (summable_nat_add_iff 1).2 hsB
  have htel : HasSum (fun j : ℕ ↦ b j - b (j+1)) (1 / (1+z)) := by
    have H := hsB.hasSum.sub hsBt.hasSum
    have hsplit := hsB.sum_add_tsum_nat_add 1
    have h0 : b 0 = 1 / (1+z) := by simp [b]
    simp only [Finset.range_one, Finset.sum_singleton, h0] at hsplit
    have heq : (∑' j, b j) - (∑' j, b (j+1)) = 1 / (1+z) := by linarith
    rwa [heq] at H
  have hc : HasSum (fun j : ℕ ↦ (δ/(1-q)) * (b j - b (j+1)))
      ((δ/(1-q)) * (1/(1+z))) := htel.mul_left _
  have hf : Summable f := monoMean_summable hq₀ hq₁ hzs
  have hg : Summable g := monoMean_summable hq₀ hq₁ hz
  have hpoint (j : ℕ) : f j - g j ≤ (δ/(1-q)) * (b j - b (j+1)) := by
    let w : ℝ := q ^ j
    have hw : 0 ≤ w := pow_nonneg hq₀ _
    have hD : 0 < 1 + z*w := by positivity
    have hE : 0 < 1 + (z+δ)*w := by positivity
    have hC : 0 < 1 + z*(w*q) := by positivity
    have hdiff : f j - g j = δ*w / ((1+z*w)*(1+(z+δ)*w)) := by
      change ((z+δ)*w)/(1+(z+δ)*w) - z*w/(1+z*w) = _
      field_simp [hD.ne', hE.ne']
      ring
    have hb : b j - b (j+1) = (1-q)*w / ((1+z*w)*(1+z*(w*q))) := by
      change w/(1+z*w) - q^(j+1)/(1+z*q^(j+1)) = _
      rw [pow_succ]
      change w/(1+z*w) - (w*q)/(1+z*(w*q)) = _
      field_simp [hD.ne', hC.ne']
      ring
    have hden : 1+z*(w*q) ≤ 1+(z+δ)*w := by
      have h₁ : w*q ≤ w := by simpa using mul_le_mul_of_nonneg_left hq₁.le hw
      have h₂ := mul_le_mul_of_nonneg_left h₁ hz
      have h₃ := mul_nonneg hδ hw
      nlinarith only [h₂, h₃]
    rw [hdiff, hb]
    calc
      δ*w / ((1+z*w)*(1+(z+δ)*w)) ≤ δ*w / ((1+z*w)*(1+z*(w*q))) :=
        div_le_div_of_nonneg_left (mul_nonneg hδ hw) (mul_pos hD hC)
          (mul_le_mul_of_nonneg_left hden hD.le)
      _ = (δ/(1-q)) * ((1-q)*w / ((1+z*w)*(1+z*(w*q)))) := by
        field_simp [hq.ne', hD.ne', hC.ne']
  have H := (hf.sub hg).tsum_mono hc.summable hpoint
  rw [hf.tsum_sub hg, hc.tsum_eq] at H
  change (∑' j, f j) - (∑' j, g j) ≤ _
  rw [show δ / ((1-q)*(1+z)) = (δ/(1-q)) * (1/(1+z)) by
    field_simp [hq.ne', show (1+z) ≠ 0 by linarith]]
  exact H

end QName386445

namespace QName386445
open scoped BigOperators Topology
open Filter
open QBernoulli

private noncomputable def bar (u : ℝ) : ℝ := u/(1+u)
private noncomputable def Hpert (Q r : ℝ) (n : ℕ) : ℝ := r/Q^n-r*Q

private lemma Hpert_eq (Q r : ℝ) (n : ℕ) (hQ : 0 < Q) :
    Hpert Q r n = hi Q n * r := by
  unfold Hpert hi
  rw [pow_succ]
  field_simp [(pow_pos hQ n).ne'] <;> ring

private lemma Hpert_nonneg {Q r : ℝ} (hQ : 0 < Q) (hQ1 : Q < 1) (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ Hpert Q r n := by
  rw [Hpert_eq _ _ _ hQ]
  exact mul_nonneg (hi_pos hQ hQ1 n).le hr

private lemma bernMean_step_backup {Q x : ℝ} (hQ : 0 < Q) (hQ1 : Q < 1) (hx : 0 ≤ x) :
    bernMean Q x = bar x + bernMean Q (Q*x) := by
  have h := bernMean_summable hQ.le hQ1 hx
  unfold bernMean
  rw [h.tsum_eq_zero_add]
  simp only [pow_zero,mul_one,bar]
  congr 1
  congr 1
  funext j
  rw [pow_succ]
  ring

private lemma single_excess_incr_le {Q r : ℝ} (hQ : 0 < Q) (hQ1 : Q < 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hLip : ∀ x δ : ℝ, 0 ≤ x → 0 ≤ δ →
      bernMean Q (x+δ)-bernMean Q x ≤ δ/((1-Q)*(1+x)))
    (n : ℕ) :
    bernMean Q (Hpert Q r (n+1)) - bernMean Q (Hpert Q r n) ≤ 1 := by
  let x := Hpert Q r n
  let y := Hpert Q r (n+1)
  let δ := r*Q*(1-Q)
  have hx : 0 ≤ x := Hpert_nonneg hQ hQ1 hr _
  have hy : 0 ≤ y := Hpert_nonneg hQ hQ1 hr _
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hqy : Q*y = x+δ := by
    dsimp [x,y,δ,Hpert]
    rw [pow_succ]
    field_simp [(pow_pos hQ n).ne',hQ.ne'] <;> ring
  have hL := hLip x δ hx hδ
  have hstep := bernMean_step_backup hQ hQ1 hy
  rw [hqy] at hstep
  have hx1 : 0 < 1+x := by linarith
  have hy1 : 0 < 1+y := by linarith
  have hcancel : δ/((1-Q)*(1+x)) = r*Q/(1+x) := by
    dsimp [δ]
    field_simp [(sub_pos.mpr hQ1).ne',hx1.ne']
  rw [hcancel] at hL
  have hR : r*Q*(1+y) ≤ 1+x := by
    calc
      r*Q*(1+y) = r*Q+r*(Q*y) := by ring
      _ = r*x+r*Q+r^2*Q*(1-Q) := by rw [hqy]; dsimp [δ]; ring
      _ ≤ x+Q+Q*(1-Q) := by
        have h1 := mul_le_mul_of_nonneg_right hr1 hx
        have h2 := mul_le_mul_of_nonneg_right hr1 hQ.le
        have h3 : r^2 ≤ 1 := by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr1)]
        have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Q*(1-Q) by positivity)
        nlinarith only [h1,h2,h4]
      _ ≤ _ := by nlinarith [sq_nonneg (1-Q)]
  have hs : r*Q/(1+x) ≤ 1/(1+y) := (div_le_div_iff₀ hx1 hy1).2 (by simpa using hR)
  have hs' : bar y+1/(1+y)=1 := by
    unfold bar
    field_simp [hy1.ne'] <;> ring
  linarith

private lemma unperturbed_sum_ge {Q r s : ℝ} (hQ : 0 < Q) (hQ1 : Q < 1)
    (hr : 0 < r) (hs : 0 < s) (hrs : r*s=Q) (n : ℕ) :
    2*(n:ℝ) ≤ bernMean Q (r/Q^n)+bernMean Q (s/Q^n) := by
  let x := r/Q^n
  let y := s/Q^n
  let N := 2*n
  have hx : 0 < x := div_pos hr (pow_pos hQ _)
  have hy : 0 < y := div_pos hs (pow_pos hQ _)
  have hsum (z : ℝ) (hz : 0 ≤ z) :
      ∑ j ∈ Finset.range N, bar (z*Q^j) ≤ bernMean Q z := by
    exact (bernMean_summable hQ.le hQ1 hz).sum_le_tsum _ (by
      intro j hj
      have hn := mul_nonneg hz (pow_nonneg hQ.le j)
      exact div_nonneg hn (by positivity))
  have hp : ∀ j ∈ Finset.range N, bar (x*Q^j)+bar (y*Q^(N-1-j))=1 := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : j+(N-1-j)+1 = N := by omega
    have ht : (x*Q^j)*(y*Q^(N-1-j))=1 := by
      dsimp [x,y]
      calc
        _ = (r*s)*(Q^j*Q^(N-1-j))/(Q^n)^2 := by
          field_simp [(pow_pos hQ n).ne'] <;> ring
        _ = Q^(j+(N-1-j)+1)/(Q^n)^2 := by
          have ht : Q^(j+(N-1-j)+1) = Q^(j+(N-1-j))*Q := pow_succ _ _
          rw [hrs, ← pow_add, ht]
          ring
        _ = 1 := by
          rw [he, show N = n*2 by dsimp [N]; omega, pow_mul]
          exact div_self (pow_ne_zero _ (pow_ne_zero _ hQ.ne'))
    have ha : 0 < 1+x*Q^j := by positivity
    have hb : 0 < 1+y*Q^(N-1-j) := by positivity
    unfold bar
    field_simp [ha.ne',hb.ne']
    nlinarith only [ht]
  have hExact : (∑ j ∈ Finset.range N, bar (x*Q^j)) +
      (∑ j ∈ Finset.range N, bar (y*Q^j)) = 2*(n:ℝ) := by
    rw [← Finset.sum_range_reflect (fun j => bar (y*Q^j)) N, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range N, (1:ℝ) := Finset.sum_congr rfl hp
      _ = _ := by simp [N]
  linarith [hsum x hx.le, hsum y hy.le]

private lemma perturb_loss {Q r : ℝ} (hQ : 0 < Q) (hQ1 : Q < 1)
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hLip : ∀ x δ : ℝ, 0 ≤ x → 0 ≤ δ →
      bernMean Q (x+δ)-bernMean Q x ≤ δ/((1-Q)*(1+x))) (n : ℕ) :
    bernMean Q (r/Q^n)-bernMean Q (Hpert Q r n) ≤ Q^(n+1)/(1-Q) := by
  have hx := Hpert_nonneg hQ hQ1 hr.le n
  have h := hLip (Hpert Q r n) (r*Q) hx (mul_nonneg hr.le hQ.le)
  have hA : Hpert Q r n +r*Q = r/Q^n := by unfold Hpert; ring
  rw [hA] at h
  apply h.trans
  have hd : r/Q^n ≤ 1+Hpert Q r n := by
    have h0 := mul_le_mul_of_nonneg_right hr1 hQ.le
    unfold Hpert
    linarith
  have hd1 : 0 < (1-Q)*(r/Q^n) := by positivity
  have hden := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hQ1.le)
  calc
    _ ≤ r*Q/((1-Q)*(r/Q^n)) := div_le_div_of_nonneg_left (by positivity) hd1 hden
    _ = _ := by
      rw [pow_succ]
      field_simp [(sub_pos.mpr hQ1).ne', hr.ne', (pow_pos hQ n).ne'] <;> ring

/-- An alternate endpoint proof using only a one-variable increment bound.
At the exactly paired odds the first 2k terms already give mean 2k;
the negative correction tends to zero and the adjusted mean excess decreases. -/
theorem mean_hi_pair_of_difference {Q r s : ℝ} (hQ : 0 < Q) (hQ1 : Q < 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hs1 : s ≤ 1) (hrs : r*s=Q)
    (hLip : ∀ x δ : ℝ, 0 ≤ x → 0 ≤ δ →
      bernMean Q (x+δ)-bernMean Q x ≤ δ/((1-Q)*(1+x))) (k : ℕ) :
    2*(k:ℝ) ≤ bernMean Q (hi Q k*r)+bernMean Q (hi Q k*s) := by
  let E (n : ℕ) := bernMean Q (Hpert Q r n)+bernMean Q (Hpert Q s n)-2*(n:ℝ)
  have hAnti : Antitone E := antitone_nat_of_succ_le (fun n => by
    unfold E
    push_cast
    linarith [single_excess_incr_le hQ hQ1 hr.le hr1 hLip n,
      single_excess_incr_le hQ hQ1 hs.le hs1 hLip n])
  have hlo (n : ℕ) : -2*Q^(n+1)/(1-Q) ≤ E n := by
    unfold E
    have h1 := unperturbed_sum_ge hQ hQ1 hr hs hrs n
    have h2 := perturb_loss hQ hQ1 hr hr1 hLip n
    have h3 := perturb_loss hQ hQ1 hs hs1 hLip n
    rw [show -2*Q^(n+1)/(1-Q) = -2*(Q^(n+1)/(1-Q)) by ring]
    linarith
  have hT : Tendsto (fun n : ℕ => -2*Q^(n+1)/(1-Q)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one hQ.le hQ1
    have hx := ((tendsto_const_nhds (x := (-2:ℝ))).mul (h.mul_const Q)).div_const (1-Q)
    simpa only [pow_succ, zero_mul, mul_zero, zero_div] using hx
  have hn : ∀ᶠ n : ℕ in atTop, -2*Q^(n+1)/(1-Q) ≤ E k := by
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (hlo n).trans (hAnti hn)
  have hh : 0 ≤ E k := le_of_tendsto_of_tendsto hT tendsto_const_nhds hn
  unfold E at hh
  rw [Hpert_eq _ _ _ hQ, Hpert_eq _ _ _ hQ] at hh
  linarith
end QName386445

namespace QName386445

theorem bernMean_hi_pair {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {m k h : ℕ} (hm : 1 ≤ m) (_hk : 1 ≤ k) (hh : h ≤ m) :
    2*(k:ℝ) ≤ QBernoulli.bernMean (q^m) (QBernoulli.hi (q^m) k*q^h) +
      QBernoulli.bernMean (q^m) (QBernoulli.hi (q^m) k*q^(m-h)) := by
  have hQ : 0 < q^m := pow_pos hq _
  have hQ1 : q^m < 1 := pow_lt_one₀ hq.le hq1 (by omega)
  have hmul : q^h*q^(m-h) = q^m := by rw [← pow_add, Nat.add_sub_of_le hh]
  exact mean_hi_pair_of_difference hQ hQ1
    (pow_pos hq _) (pow_le_one₀ hq.le hq1.le) (pow_pos hq _) (pow_le_one₀ hq.le hq1.le)
    hmul (fun _ _ hz hd => monoMean_add_sub_le hQ.le hQ1 hz hd) k
end QName386445

namespace QName386445
open scoped BigOperators

private def residueWeight (q : ℝ) (m h j : ℕ) : ℝ := q^h*(q^m)^j

private lemma residue_nonneg {q : ℝ} (hq : 0 ≤ q) (m h j : ℕ) :
    0 ≤ residueWeight q m h j := by unfold residueWeight; positivity

private lemma residue_summable {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (h : ℕ) : Summable (residueWeight q m h) :=
  (summable_geometric_of_lt_one (pow_nonneg hq.le _)
    (pow_lt_one₀ hq.le hq1 hm.ne')).mul_left _

private lemma residueMean (q x : ℝ) (m h : ℕ) :
    wMean (residueWeight q m h) x = QBernoulli.bernMean (q^m) (x*q^h) := by
  unfold wMean QBernoulli.bernMean
  congr 1
  funext j
  simp only [wProb, residueWeight, mul_assoc]

private lemma residueProd (q x : ℝ) (m h : ℕ) :
    wProd (residueWeight q m h) x = ePhi (q^m) (q^h*x) := by
  unfold wProd ePhi
  congr 1
  funext j
  unfold residueWeight
  ring

private lemma ePhi_residue_factor {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {m : ℕ} (hm : 0 < m) (x : ℝ) (hx : 0 ≤ x) :
    ePhi q x = ePhi (q^m) x * familyProd (others m) (residueWeight q m) x := by
  have h := phi_residues (x := x) hq hq1 hm hx
  rw [← Finset.prod_range (fun j : ℕ => ePhi (q^m) (q^j*x))] at h
  rw [h, familyProd, others]
  simp only [residueProd]
  have he := Finset.mul_prod_erase (Finset.range m) (fun h => ePhi (q^m) (q^h*x))
    (Finset.mem_range.mpr hm)
  simpa only [pow_zero, one_mul] using he.symm

private lemma exact_l (q x : ℝ) (k : ℕ) :
    OMA.S_mo_386445.l k x q = coeff q k*x^k/ePhi q x := by
  unfold OMA.S_mo_386445.l OMA.S_mo_386445.φ coeff ePhi
  rw [div_mul_eq_div_div, div_mul_eq_mul_div]

private lemma ePhi_hasSum {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    HasSum (fun j => coeff q j*x^j) (ePhi q x) := by
  rw [euler_series hq hq1 hx]
  exact (summable_series hq hq1 hx).hasSum

private lemma coeff_conv_bound {q y : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {m k : ℕ} (hm : 0 < m) (hy : 0 ≤ y)
    (hmode : ∀ j, coeff (q^m) j*y^j ≤ coeff (q^m) k*y^k) :
    coeff q (m*k)*y^(m*k) ≤
      (coeff (q^m) k*y^k) * familyProd (others m) (residueWeight q m) y := by
  let Q := q^m
  let E := familyProd (others m) (residueWeight q m)
  have hQ : 0 < Q := pow_pos hq _
  have hQ1 : Q < 1 := pow_lt_one₀ hq.le hq1 hm.ne'
  obtain ⟨b,hb,hbE⟩ := exists_series_finset_product (others m)
    (fun h j => coeff Q j*(q^h)^j) (fun h x => wProd (residueWeight q m h) x)
    (fun h hh j => mul_nonneg (coeff_pos hQ hQ1 j).le (by positivity)) (by
      intro h hh x hx
      rw [residueProd]
      convert ePhi_hasSum hQ hQ1 (mul_nonneg (pow_nonneg hq.le h) hx) using 1
      funext j
      rw [mul_pow]
      ring)
  have hB (x : ℝ) (hx : 0 ≤ x) : HasSum (fun j => b j*x^j) (E x) := hbE x hx
  have hConv : coeff q = conv (coeff Q) b := by
    apply conv_eq_of_hasSum_mul (A := ePhi Q) (B := E)
      (fun j => (coeff_pos hQ hQ1 j).le) hb (fun j => (coeff_pos hq hq1 j).le)
    · intro x hx _
      exact ePhi_hasSum hQ hQ1 hx.le
    · intro x hx _
      exact hB x hx.le
    · intro x hx _
      have hf : ePhi q x = ePhi Q x * E x := ePhi_residue_factor hq hq1 hm x hx.le
      rw [← hf]
      exact ePhi_hasSum hq hq1 hx.le
  change coeff q (m*k)*y^(m*k) ≤ (coeff Q k*y^k)*E y
  rw [hConv, ← conv_mul_pow]
  exact conv_le_max_of_hasSum (mul_nonneg (coeff_pos hQ hQ1 k).le (pow_nonneg hy _)) hmode
    (fun j => mul_nonneg (hb j) (pow_nonneg hy _)) (hB y hy) (m*k)

private lemma ePhi_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 ≤ x) :
    0 < ePhi q x := zero_lt_one.trans_le (phi_one_le hq hq1 hx)

private lemma l_pos {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (k : ℕ) :
    0 < OMA.S_mo_386445.l k x q := by
  rw [exact_l]
  exact div_pos (mul_pos (coeff_pos hq hq1 k) (pow_pos hx _)) (ePhi_pos hq hq1 hx.le)

private lemma l_ratio {q x : ℝ} (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    {m k : ℕ} (hm : 0 < m) :
    OMA.S_mo_386445.l (m*k) x q / OMA.S_mo_386445.l k x (q^m) =
      (coeff q (m*k) / coeff (q^m) k) *
        (x^((m-1)*k) / familyProd (others m) (residueWeight q m) x) := by
  have hQ : 0 < q^m := pow_pos hq _
  have hQ1 : q^m < 1 := pow_lt_one₀ hq.le hq1 hm.ne'
  have hC := coeff_pos hQ hQ1 k
  have hP := ePhi_pos hQ hQ1 hx.le
  have hF := familyProd_pos (others m) (residueWeight q m)
    (fun h _ => residue_nonneg hq.le m h) (fun h _ => residue_summable hq hq1 hm h)
    x hx.le
  have he : m*k = (m-1)*k+k := by
    have h : m = m-1+1 := by omega
    calc
      m*k = (m-1+1)*k := congrArg (fun n : ℕ => n*k) h
      _ = (m-1)*k+k := by rw [Nat.add_mul, Nat.one_mul]
  have hPow : x^(m*k) = x^((m-1)*k)*x^k := by rw [he,pow_add]
  rw [exact_l, exact_l, ePhi_residue_factor hq hq1 hm x hx.le, hPow]
  field_simp [hC.ne', hP.ne', hF.ne', hx.ne'] <;> ring

theorem final_q_comparison (q : ℝ) (m k : ℕ) (x : ℝ)
    (hq : 0 < q) (hq1 : q < 1) (hm : 2 ≤ m) (hk : 1 ≤ k) (hx : 0 ≤ x) :
    OMA.S_mo_386445.l (m*k) x q ≤ OMA.S_mo_386445.l k x (q^m) := by
  have hm0 : 0 < m := by omega
  let Q := q^m
  let M := familyMean (others m) (residueWeight q m)
  have hQ : 0 < Q := pow_pos hq _
  have hQ1 : Q < 1 := pow_lt_one₀ hq.le hq1 hm0.ne'
  have hmk : 0 < m*k := Nat.mul_pos hm0 (by omega)
  by_cases hx0 : x = 0
  · subst x
    rw [exact_l, exact_l]
    simp [zero_pow (by omega : k ≠ 0), zero_pow hmk.ne']
  have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  let L := QBernoulli.lo Q k
  let H := QBernoulli.hi Q k
  have ht := positive_thresholds Q hQ hQ1 k hk
  have hL : 0 < L := ht.1
  have hLH : L ≤ H := ht.2
  have hweights := fun h (_ : h ∈ others m) => residue_nonneg hq.le m h
  have hsum := fun h (_ : h ∈ others m) => residue_summable hq hq1 hm0 h
  have hLow : M L ≤ (((m-1)*k : ℕ) : ℝ) := by
    have hl := QBernoulli.bernMean_lo_le hQ hQ1 hk
    change QBernoulli.bernMean Q L ≤ (k:ℝ) at hl
    unfold M familyMean
    simp only [residueMean, Nat.cast_mul]
    apply others_sum_le m hm0
    intro h hh
    have hqpow : q^h ≤ 1 := pow_le_one₀ hq.le hq1.le
    apply le_trans _ hl
    apply QBernoulli.bernMean_mono hQ.le hQ1 (mul_nonneg hL.le (pow_nonneg hq.le _))
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left hqpow hL.le)
  have hHigh : (((m-1)*k : ℕ) : ℝ) ≤ M H := by
    unfold M familyMean
    simp only [residueMean, Nat.cast_mul]
    apply others_sum_ge_of_pairs m hm0
    intro h hh
    have hh' := mem_others.mp hh
    exact bernMean_hi_pair hq hq1 (by omega : 1 ≤ m) hk hh'.2.le
  obtain ⟨y,hy,hycrit⟩ := familyMean_critical (others m) (residueWeight q m)
    hweights hsum L H (((m-1)*k : ℕ):ℝ) hL.le hLH hLow hHigh
  have hy0 : 0 < y := hL.trans_le hy.1
  have hLo' : 1-Q^k ≤ y*Q^(k-1) := (div_le_iff₀ (pow_pos hQ _)).1 hy.1
  have hHi' : y*Q^k ≤ 1-Q^(k+1) := (le_div_iff₀ (pow_pos hQ _)).1 hy.2
  have mode := mode_of_adjacent_ratio Q y hQ hQ1 hy0.le k hk (coeff Q)
    (fun j => (coeff_pos hQ hQ1 j).le)
    (fun j => by rw [mul_comm, coeff_succ_relation hQ hQ1 j]) hLo' hHi'
  have hBound := coeff_conv_bound hq hq1 hm0 hy0.le mode
  have hFamily := familyProd_pos (others m) (residueWeight q m) hweights hsum y hy0.le
  have hyv : OMA.S_mo_386445.l (m*k) y q ≤ OMA.S_mo_386445.l k y Q := by
    rw [exact_l, exact_l, ePhi_residue_factor hq hq1 hm0 y hy0.le]
    have hPhi := ePhi_pos hQ hQ1 hy0.le
    exact (div_le_div_iff₀ (mul_pos hPhi hFamily) hPhi).2 (by
      convert mul_le_mul_of_nonneg_right hBound hPhi.le using 1 <;> ring)
  have hCmp := familyRatio_at_critical (others m) (residueWeight q m) hweights hsum
    ((m-1)*k) hp hy0 hycrit
  have hLR : OMA.S_mo_386445.l (m*k) x q / OMA.S_mo_386445.l k x Q ≤
      OMA.S_mo_386445.l (m*k) y q / OMA.S_mo_386445.l k y Q := by
    rw [l_ratio hq hq1 hp hm0, l_ratio hq hq1 hy0 hm0]
    exact mul_le_mul_of_nonneg_left hCmp
      (div_nonneg (coeff_pos hq hq1 _).le (coeff_pos hQ hQ1 _).le)
  apply (div_le_one (l_pos hQ hQ1 hp k)).1
  exact hLR.trans ((div_le_one (l_pos hQ hQ1 hy0 k)).2 hyv)
end QName386445

theorem OMA.solution : type_of% @OMA.S_mo_386445.main := QName386445.final_q_comparison
