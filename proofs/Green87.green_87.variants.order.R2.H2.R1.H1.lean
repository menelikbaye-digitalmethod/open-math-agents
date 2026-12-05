import OMAReductions.R_Green87_green_87_variants_order_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Step H1 of reduction Green87.green_87.variants.order.R2.H2.R1 (lower comparison scale = O(mass)).
Everything below is copied unchanged from the merged proof
`proofs/Green87.green_87.variants.order.R2.H2.lean` on main (its final theorem omitted); its lemma
`Green87Blocks.h2_lower` is this step, with `EFG.delta` unfolding to `Green87.δ`. -/

/-! Green 87. HymnOfLight. H2 follows from the dyadic ordered simplex bound of Ford. Includes both halves and needs only Mathlib. -/

/-! # Green 87: a uniform Poisson subset-sum lower bound
HymnOfLight. Based on Eberhard, Ford and Green, arXiv:1507.04465, Section 4.
The central block collision estimate is transferred to the exact Poisson mass
by applying the multinomial theorem twice in a count-vector algebra.
-/

namespace EFG
theorem boxes {k : ℕ} (f : Fin k → ℕ → ℝ) (s : Fin k → ℝ)
    (hp : ∀ j m, 0 ≤ f j m) (hs : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun a : Fin k → ℕ ↦ ∏ j, f j (a j)) (∏ j, s j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := ih (fun j ↦ f j.succ) (fun j ↦ s j.succ)
      (fun j ↦ hp j.succ) (fun j ↦ hs j.succ)
    have sm := (hs 0).summable.mul_of_nonneg t.summable (hp 0)
      (fun a ↦ Finset.prod_nonneg (fun j _ ↦ hp j.succ (a j)))
    apply (Fin.consEquiv (fun _ : Fin (k+1) ↦ ℕ)).hasSum_iff.mp
    simpa only [Fin.prod_univ_succ, Function.comp_def, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ] using (hs 0).mul t sm

noncomputable def wt (x : ℝ) (n : ℕ) : ℝ := Real.exp (-x) * (x^n / n.factorial)

theorem wt_sum (x : ℝ) : HasSum (wt x) 1 := by
  change HasSum (fun n : ℕ ↦ Real.exp (-x) * (x^n / n.factorial)) 1
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))
  simpa [wt, ←Real.exp_eq_exp_ℝ, ←Real.exp_add] using h

theorem wt_first (x : ℝ) : HasSum (fun n : ℕ ↦ (n : ℝ) * wt x n) x := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have he (n : ℕ) : ((n + 1 : ℕ) : ℝ) * wt x (n+1) = x * wt x n := by
    simp [wt, Nat.factorial_succ, pow_succ]
    field_simp
  simp_rw [he]
  simpa using (wt_sum x).mul_left x

theorem wt_plus (x : ℝ) : HasSum (fun n : ℕ ↦ (1+(n:ℝ)) * wt x n) (1+x) := by
  simpa only [add_mul, one_mul] using (wt_sum x).add (wt_first x)
end EFG
namespace EFG
noncomputable def rate {k : ℕ} (j : Fin k) : ℝ := 1 / (j.val + 1 : ℕ)
noncomputable def weight {k : ℕ} (a : Fin k → ℕ) : ℝ := ∏ j, wt (rate j) (a j)
def N {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  (Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦
    ∑ j, (j.val + 1) * (b j).val)).card

theorem weight_nonneg {k : ℕ} (a : Fin k → ℕ) : 0 ≤ weight a := by
  unfold weight wt rate
  positivity

theorem telesc (k : ℕ) : (∏ j : Fin k, (1 + rate j)) = (k+1:ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ j : Fin k, (1 + rate j)) * (1 + 1 / ((k+1:ℕ):ℝ)) = _
    rw [ih]
    push_cast
    field_simp

theorem mass_bounds (k : ℕ) :
    Summable (fun a : Fin k → ℕ ↦ (N a : ℝ) * weight a) ∧
    1 ≤ ∑' a : Fin k → ℕ, (N a : ℝ) * weight a ∧
    (∑' a : Fin k → ℕ, (N a : ℝ) * weight a) ≤ ((k+1:ℕ):ℝ) := by
  classical
  have h0 : HasSum (@weight k) 1 := by
    unfold weight
    simpa [weight] using boxes (fun j : Fin k ↦ wt (rate j)) (fun _ ↦ 1)
      (by intro j n; unfold wt rate; positivity) (fun j ↦ wt_sum (rate j))
  have h1 := boxes (fun (j : Fin k) (n : ℕ) ↦ (1+(n:ℝ))*wt (rate j) n)
    (fun j ↦ 1+rate j) (by intro j n; unfold wt rate; positivity) (fun j ↦ wt_plus (rate j))
  have hi (a : Fin k → ℕ) : (N a : ℝ) * weight a ≤ ∏ j, ((1+(a j:ℝ))*wt (rate j) (a j)) := by
    rw [Finset.prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg a)
    have hn : N a ≤ ∏ j, (a j+1) := by
      exact Finset.card_image_le.trans (by simp [Fintype.card_pi])
    exact_mod_cast (by simpa [Nat.add_comm] using hn : N a ≤ ∏ j, (1+a j))
  have s := h1.summable.of_nonneg_of_le (fun a ↦ mul_nonneg (Nat.cast_nonneg (N a)) (weight_nonneg a)) hi
  refine ⟨s, ?_, ?_⟩
  · rw [← h0.tsum_eq]
    apply h0.summable.tsum_le_tsum _ s
    intro a
    have hn : 0 < N a := Finset.card_pos.mpr (Finset.univ_nonempty.image _)
    exact le_mul_of_one_le_left (weight_nonneg a) (by exact_mod_cast hn)
  · rw [← telesc, ← h1.tsum_eq]
    exact s.tsum_le_tsum hi h1.summable
end EFG
namespace EFG
def L {k : ℕ} (a : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦ ∑ j, (j.val+1)*(b j).val)

theorem cut {k : ℕ} (a : Fin (k+1) → ℕ) :
    N a ≤ N (fun j : Fin k ↦ a j.castSucc) * (a (Fin.last k)+1) := by
  classical
  let S := L (fun j : Fin k ↦ a j.castSucc)
  let T := S ×ˢ Finset.range (a (Fin.last k)+1)
  let F (p : ℕ × ℕ) := p.1 + (k+1)*p.2
  have hs : L a ⊆ T.image F := by
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    let u := ∑ j : Fin k, (j.val+1)*(b j.castSucc).val
    refine Finset.mem_image.mpr ⟨(u,(b (Fin.last k)).val), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨fun j ↦ b j.castSucc, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_range.mpr (b _).isLt
    · rw [Fin.sum_univ_castSucc]; rfl
  calc
    N a ≤ (T.image F).card := Finset.card_le_card hs
    _ ≤ T.card := Finset.card_image_le
    _ = _ := by simp [T,S,N,L]

noncomputable def E (k : ℕ) := ∑' a : Fin k → ℕ, (N a : ℝ)*weight a

theorem grow (k : ℕ) : E (k+1) ≤ (1 + 1 / ((k+1:ℕ):ℝ)) * E k := by
  let f (n : ℕ) := (1+(n:ℝ)) * wt (1 / ((k+1:ℕ):ℝ)) n
  let g (a : Fin k → ℕ) := (N a:ℝ)*weight a
  have hf : HasSum f (1+1/((k+1:ℕ):ℝ)) := wt_plus _
  have hg : HasSum g (E k) := (mass_bounds k).1.hasSum
  have sm := hf.summable.mul_of_nonneg hg.summable (fun n ↦ by dsimp [f,wt]; positivity)
    (fun a ↦ mul_nonneg (Nat.cast_nonneg _) (weight_nonneg a))
  let e := Fin.snocEquiv (fun _ : Fin (k+1) ↦ ℕ)
  have ht := e.symm.hasSum_iff.mpr (hf.mul hg sm)
  apply ((mass_bounds (k+1)).1.tsum_le_tsum _ ht.summable).trans_eq ht.tsum_eq
  intro a
  change (N a:ℝ)*weight a ≤ f (a (Fin.last k)) * g (fun j ↦ a j.castSucc)
  have hc : (N a:ℝ) ≤ (N (fun j : Fin k ↦ a j.castSucc):ℝ) * ((a (Fin.last k):ℝ)+1) := by exact_mod_cast cut a
  refine (mul_le_mul_of_nonneg_right hc (weight_nonneg a)).trans_eq ?_
  have hw : weight a = weight (fun j : Fin k ↦ a j.castSucc) * wt (1 / ((k+1:ℕ):ℝ)) (a (Fin.last k)) := by
    unfold weight; rw [Fin.prod_univ_castSucc]; rfl
  rw [hw]; dsimp [f,g]; ring
end EFG
namespace EFG
theorem scale_antitone : Antitone (fun k : ℕ ↦ E k / ((k:ℝ)+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have h := grow k
  push_cast at h ⊢
  have h₁ : (0:ℝ) < k+1 := by positivity
  have h₂ : (0:ℝ) < k+1+1 := by positivity
  apply (div_le_div_iff₀ h₂ h₁).mpr
  calc
    _ ≤ ((1 + 1 / ((k:ℝ)+1)) * E k) * (k+1) := mul_le_mul_of_nonneg_right h h₁.le
    _ = _ := by field_simp

theorem scale_ratio {l k : ℕ} (hl : 0 < l) (h : l ≤ k) :
    E k / (k:ℝ) ≤ E l / (l:ℝ) := by
  have hn : 0 ≤ E l := le_trans zero_le_one (mass_bounds l).2.1
  have h₁ : (0:ℝ) < l := by exact_mod_cast hl
  have h₂ : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le hl h
  have h₃ : (l:ℝ) ≤ k := by exact_mod_cast h
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp (scale_antitone h)
  apply (div_le_div_iff₀ h₂ h₁).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < (l:ℝ)+1 by positivity)).mp
  calc
    _ = (E k * ((l:ℝ)+1)) * l := by ring
    _ ≤ (E l * ((k:ℝ)+1)) * l := mul_le_mul_of_nonneg_right hh h₁.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h₃ hn]
end EFG
namespace EFG
theorem weight_eq {k : ℕ} (a : Fin k → ℕ) :
    weight a = ∏ j : Fin k, Real.exp (-(1 / ((j.val+1:ℕ):ℝ))) /
      ((a j).factorial * (((j.val+1:ℕ):ℝ) ^ a j)) := by
  apply Finset.prod_congr rfl
  intro j _
  simp only [wt,rate, div_eq_mul_inv, mul_inv_rev]
  ring
noncomputable def delta : ℝ := 1-(1+Real.log (Real.log 2))/Real.log 2
open Finset
noncomputable def layer {k : ℕ} (q : ℕ) : Finset (Fin k → ℕ) :=
  piAntidiag univ q

end EFG

namespace Green87Blocks
open Finset

end Green87Blocks

namespace Green87Blocks
open Finset
open Fin.NatCast
variable {J : ℕ} [NeZero J]

/-- Product of the first n entries of the periodically extended block vector. -/
def pref (x : Fin J → ℝ) (n : ℕ) := ∏ i ∈ range n, x (i : Fin J)

def denom (x : Fin J → ℝ) (t : Fin J) : ℝ :=
  ∑ i : Fin J, ∏ j ∈ range (i.val+1), x (t+(j : Fin J))

theorem pref_period (x : Fin J → ℝ) (hx : ∏ j, x j = 1) (n : ℕ) :
    pref x (n+J) = pref x n := by
  rw [Nat.add_comm, pref, prod_range_add]
  have hbase : ∏ i ∈ range J, x (i : Fin J) = 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    simpa using hx
  rw [hbase,one_mul]
  simp [pref]

theorem pref_cast (x : Fin J → ℝ) (hx : ∏ j, x j = 1) (n : ℕ) :
    pref x ((n : Fin J).val) = pref x n := by
  change pref x (n%J) = pref x n
  induction n using Nat.strong_induction_on
  rename_i n ih
  ·
    by_cases h : n < J
    · rw [Nat.mod_eq_of_lt h]
    · have hj := NeZero.pos J
      have hle : J ≤ n := by omega
      rw [Nat.mod_eq_sub_mod hle, ih (n-J) (by omega)]
      simpa [Nat.sub_add_cancel hle] using (pref_period x hx (n-J)).symm

theorem denom_times_pref (x : Fin J → ℝ) (hx : ∏ j, x j = 1) (t : Fin J) :
    pref x t.val * denom x t = ∑ i : Fin J, pref x i.val := by
  rw [denom,mul_sum]
  calc
    _ = ∑ i : Fin J, pref x (t+(i+1)).val := by
      apply sum_congr rfl
      intro i _
      have h := prod_range_add (fun j : ℕ ↦ x (j:Fin J)) t.val (i.val+1)
      have hcast : ((t.val+(i.val+1):ℕ):Fin J) = t+(i+1) := by simp
      rw [← hcast, pref_cast x hx]
      simpa [pref] using h.symm
    _ = _ := by
      simp_rw [← add_assoc, add_comm t, add_assoc]
      exact Fintype.sum_equiv (Equiv.addRight (t+1)) _ _ (fun i ↦ rfl)

theorem reciprocal_cycle (x : Fin J → ℝ) (hp : ∀ i, 0 < x i) (hx : ∏ j, x j = 1) :
    ∑ t : Fin J, (denom x t)⁻¹ = 1 := by
  let S := ∑ j : Fin J, pref x j.val
  have hP (n : ℕ) : 0 < pref x n := Finset.prod_pos (fun _ _ ↦ hp _)
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hP _) univ_nonempty
  have hD (t : Fin J) : (denom x t)⁻¹ = pref x t.val / S := by
    have h : pref x t.val * denom x t = S := denom_times_pref x hx t
    rw [← h]
    have hd : denom x t ≠ 0 := by intro hz; rw [hz,mul_zero] at h; linarith
    field_simp [hd, (hP t.val).ne']
  simp_rw [hD]
  rw [← Finset.sum_div]
  exact div_self hS.ne'
end Green87Blocks
namespace Green87Blocks
open Finset
open Fin.NatCast
variable {J : ℕ} [NeZero J]

noncomputable def paths (J : ℕ) : Finset (Fin J → ℕ) := piAntidiag univ J

theorem mem_paths (b : Fin J → ℕ) : b ∈ paths J ↔ ∑ i, b i = J := by simp [paths]

def rotate (t : Fin J) (b : Fin J → ℕ) (i : Fin J) := b (t+i)

theorem sum_rotate {M : Type*} [AddCommMonoid M] (t : Fin J) (f : Fin J → M) :
    (∑ i, f (t+i)) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun i ↦ rfl)

theorem prod_rotate {M : Type*} [CommMonoid M] (t : Fin J) (f : Fin J → M) :
    (∏ i, f (t+i)) = ∏ i, f i :=
  Fintype.prod_equiv (Equiv.addLeft t) _ _ (fun i ↦ rfl)

theorem path_sum_rotate (t : Fin J) (f : (Fin J → ℕ) → ℝ) :
    ∑ b ∈ paths J, f (rotate t b) = ∑ b ∈ paths J, f b := by
  classical
  refine sum_bij' (fun b _ ↦ rotate t b) (fun b _ ↦ rotate (-t) b) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact (mem_paths _).mpr ((sum_rotate t b).trans ((mem_paths b).mp hb))
  · intro b hb
    exact (mem_paths _).mpr ((sum_rotate (-t) b).trans ((mem_paths b).mp hb))
  · intro b hb; funext i; simp [rotate]
  · intro b hb; funext i; simp [rotate]
  · intro b hb; rfl

noncomputable def step (b : Fin J → ℕ) (i : Fin J) : ℝ := (2:ℝ)^(b i)/2
noncomputable def mass (b : Fin J → ℕ) : ℝ := (∏ j, ((b j).factorial:ℝ))⁻¹

theorem step_prod (b : Fin J → ℕ) (hb : b ∈ paths J) : ∏ i, step b i = 1 := by
  simp only [step,prod_div_distrib,prod_pow_eq_pow_sum, (mem_paths b).mp hb,prod_const,card_univ,Fintype.card_fin]
  exact div_self (by positivity)

theorem weighted_orbit (t : Fin J) :
    ∑ b ∈ paths J, mass b * (denom (step b) t)⁻¹ =
    ∑ b ∈ paths J, mass b * (denom (step b) 0)⁻¹ := by
  rw [← path_sum_rotate t (fun b ↦ mass b * (denom (step b) 0)⁻¹)]
  apply sum_congr rfl
  intro b _
  have hmass : mass (rotate t b) = mass b := by
    unfold mass
    rw [show (∏ j, (↑((rotate t b j).factorial):ℝ)) = ∏ j, (↑((b j).factorial):ℝ) from
      prod_rotate t (fun j ↦ (↑((b j).factorial):ℝ))]
  simp [hmass,denom,step,rotate]

theorem path_mass_total (J : ℕ) :
    ∑ b ∈ paths J, mass b = (J:ℝ)^J / J.factorial := by
  classical
  have hx := sum_pow_eq_sum_piAntidiag (univ : Finset (Fin J)) (fun _ ↦ (1:ℝ)) J
  simp at hx
  apply (eq_div_iff (by positivity)).mpr
  rw [sum_mul]
  calc
    _ = ∑ b ∈ paths J, (Nat.multinomial univ b:ℝ) := by
      apply sum_congr rfl
      intro b hb
      have hh := Nat.multinomial_spec univ b
      rw [(by simpa [paths] using (mem_piAntidiag.mp hb).1 : ∑ i, b i = J)] at hh
      have hr : (∏ j, ((b j).factorial:ℝ)) * (Nat.multinomial univ b:ℝ) = J.factorial := by exact_mod_cast hh
      rw [mass, ← hr, inv_mul_cancel_left₀ (by positivity)]
    _ = _ := hx.symm

/-- Exact weighted cycle sum appearing after (4.8) in Eberhard–Ford–Green. -/
theorem weighted_cycle (J : ℕ) [NeZero J] :
    ∑ b ∈ paths J, mass b * (denom (step b) 0)⁻¹ =
       (J:ℝ)^J / (J.factorial * (J:ℝ)) := by
  have hJ : (J:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne J
  let S := ∑ b ∈ paths J, mass b * (denom (step b) 0)⁻¹
  have h : (J:ℝ)*S = ∑ b ∈ paths J, mass b := by
    calc
      _ = ∑ _t : Fin J, S := by simp
      _ = ∑ t : Fin J, ∑ b ∈ paths J, mass b * (denom (step b) t)⁻¹ := by
        apply sum_congr rfl; intro t _; exact (weighted_orbit t).symm
      _ = ∑ b ∈ paths J, ∑ t : Fin J, mass b * (denom (step b) t)⁻¹ := sum_comm
      _ = _ := by
        apply sum_congr rfl; intro b hb
        rw [← mul_sum,reciprocal_cycle _ (by intro i; unfold step; positivity) (step_prod b hb),mul_one]
  rw [path_mass_total] at h
  change S = _
  field_simp at h ⊢
  linarith
end Green87Blocks
namespace Green87Blocks
open Real
theorem factorial_upper (J : ℕ) (hJ : 0 < J) :
    (J.factorial:ℝ) ≤ exp 1 * sqrt J * ((J:ℝ)/exp 1)^J := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have h : Stirling.stirlingSeq J ≤ Stirling.stirlingSeq 1 := by
    cases J with
    | zero => omega
    | succ n => exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  have hh := (div_le_iff₀ (by positivity)).mp h
  rw [Real.sqrt_mul (by norm_num)] at hh
  convert (preTransparency := .instances) hh using 1
  field_simp

theorem factorial_lower (J : ℕ) :
    sqrt (J:ℝ) * ((J:ℝ)/exp 1)^J ≤ J.factorial := by
  refine le_trans ?_ (Stirling.le_factorial_stirling J)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sqrt_le_sqrt
  have := Real.pi_gt_three
  nlinarith [mul_nonneg (sub_nonneg.mpr this.le) (Nat.cast_nonneg (α:=ℝ) J)]

theorem efg_factor_bounds (J : ℕ) (hj : 0 < J) :
    (exp 1*log 2)^J / (exp 1 * J * sqrt J) ≤
      (log 2)^J * ((J:ℝ)^J / ((J.factorial:ℝ)*J)) ∧
    (log 2)^J * ((J:ℝ)^J / ((J.factorial:ℝ)*J)) ≤
      (exp 1*log 2)^J / (J * sqrt J) := by
  have hJ : 0 < (J:ℝ) := by exact_mod_cast hj
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hu := factorial_upper J hj
  have hd := factorial_lower J
  rw [div_pow] at hu hd
  have h₁ : (J.factorial:ℝ)*(exp 1)^J ≤ exp 1*sqrt J*(J:ℝ)^J := by
    apply (le_div_iff₀ (by positivity)).mp
    simpa [mul_div_assoc] using hu
  have h₂ : sqrt J*(J:ℝ)^J ≤ (J.factorial:ℝ)*(exp 1)^J := by
    apply (div_le_iff₀ (by positivity)).mp
    simpa [mul_div_assoc] using hd
  rw [mul_pow]
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linear_combination (norm := ring_nf) (log 2)^J*(J:ℝ)*h₁ <;> norm_num
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linear_combination (norm := ring_nf) (log 2)^J*(J:ℝ)*h₂ <;> norm_num
end Green87Blocks
namespace Green87Blocks
open Finset Real Fin.NatCast

/-- The denominator in (4.8), with i+1 occupied dyadic blocks in the prefix. -/
noncomputable def blockDen {J : ℕ} [NeZero J] (b : Fin J → ℕ) : ℝ :=
  ∑ i : Fin J, (2:ℝ)^(∑ j ∈ range (i.val+1), b (j:Fin J)) / 2^(i.val+1)

theorem blockDen_eq {J : ℕ} [NeZero J] (b : Fin J → ℕ) :
    blockDen b = denom (step b) 0 := by
  simp [blockDen,denom,step,prod_div_distrib,prod_pow_eq_pow_sum]

theorem efg_block_sum (J : ℕ) [NeZero J] :
    ∑ b ∈ piAntidiag (univ : Finset (Fin J)) J,
      ((∏ j, ((b j).factorial:ℝ)) * blockDen b)⁻¹ = (J:ℝ)^J / (J.factorial * (J:ℝ)) := by
  simpa only [paths,mass,mul_inv_rev,blockDen_eq,mul_comm] using weighted_cycle J

noncomputable def blockScale (J : ℕ) [NeZero J] : ℝ := (log 2)^J *
    ∑ b ∈ piAntidiag (univ : Finset (Fin J)) J, ((∏ j, ((b j).factorial:ℝ)) * blockDen b)⁻¹

theorem blockScale_bounds (J : ℕ) [NeZero J] :
    (exp 1*log 2)^J / (exp 1 * J * sqrt J) ≤ blockScale J ∧
    blockScale J ≤ (exp 1*log 2)^J / (J * sqrt J) := by
  simpa only [blockScale,efg_block_sum] using efg_factor_bounds J (NeZero.pos J)

theorem green_dyadic_power (J : ℕ) :
    (exp 1 * log 2)^J = ((2:ℝ)^J)^((1 + log (log 2))/log 2) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,
      show (J:ℝ)*log 2*((1+log (log 2))/log 2)=(J:ℝ)*(1+log (log 2)) by field_simp,
      Real.exp_nat_mul,Real.exp_add,Real.exp_log hlog]
end Green87Blocks

namespace Green87Blocks
open Finset
variable {α : Type*} [Fintype α]

/-- The number of pairs of subset choices whose sums differ by d. -/
def crossCount (f : α → ℕ) (d : ℕ) : ℝ :=
  ∑ i, ∑ j, if f i = f j + d then 1 else 0

def extend (f : α → ℕ) (d : ℕ) (p : Bool × α) : ℕ :=
  if p.1 then f p.2 + d else f p.2

theorem collision_double (f : α → ℕ) (d : ℕ) :
    crossCount (extend f d) 0 = 2*crossCount f 0 + 2*crossCount f d := by
  classical
  simp only [crossCount,Fintype.sum_prod_type,Fintype.sum_bool,extend,ite_true,ite_false,
    Bool.false_eq_true,add_zero,Nat.add_right_cancel_iff,sum_add_distrib]
  have h : (∑ i, ∑ j, (if f i + d = f j then (1:ℝ) else 0)) =
      ∑ i, ∑ j, (if f i = f j+d then 1 else 0) := by
    rw [sum_comm]
    simp_rw [eq_comm (a:=f _ + d)]
  rw [h]
  ring

/-- Under a law with largest atom p, each off-diagonal collision fixes the new length. -/
theorem cross_mean (f : α → ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ d ∈ s, w d ≤ p) :
    ∑ d ∈ s, w d * crossCount f d ≤ p * (Fintype.card α:ℝ)^2 := by
  classical
  have pair (i j : α) :
      ∑ d ∈ s, w d * (if f i = f j + d then 1 else 0) ≤ p := by
    by_cases h : f j ≤ f i
    · have hf (d : ℕ) : f i = f j+d ↔ d=f i-f j := by omega
      simp_rw [hf,mul_ite,mul_one,mul_zero]
      by_cases hs : f i - f j ∈ s
      · simpa [hs] using hw _ hs
      · simpa [hs] using hp
    · have hf (d : ℕ) : f i ≠ f j+d := by omega
      simpa [hf] using hp
  simp only [crossCount,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i : α, ∑ j : α, ∑ d ∈ s, w d * (if f i = f j + d then 1 else 0) := by
      apply sum_congr rfl; intro i _; rw [sum_comm]
    _ ≤ ∑ _i : α, ∑ _j : α, p := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ pair i j
    _ = _ := by simp; ring

theorem one_step_collision_bound (f : α → ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ d ∈ s, w d ≤ p) (hnorm : ∑ d ∈ s, w d = 1) :
    ∑ d ∈ s, w d * crossCount (extend f d) 0 ≤
      2 * crossCount f 0 + 2*p*(Fintype.card α:ℝ)^2 := by
  simp_rw [collision_double,mul_add,show ∀ d, w d * (2*crossCount f d) = 2*(w d*crossCount f d) by intro; ring]
  rw [sum_add_distrib,← sum_mul,hnorm,one_mul,← mul_sum]
  linarith [cross_mean f s w p hp hw]

end Green87Blocks
namespace Green87Blocks
open Finset

structure LengthLaw where
  support : Finset ℕ
  weight : ℕ → ℝ
  nonneg : ∀ d ∈ support, 0 ≤ weight d
  norm : ∑ d ∈ support, weight d = 1
  peak : ℝ
  peak_nonneg : 0 ≤ peak
  peak_bound : ∀ d ∈ support, weight d ≤ peak

def cost : List LengthLaw → ℝ
  | [] => 0
  | μ :: l => μ.peak + 2*cost l

noncomputable def av (stat : (α : Type) → [Fintype α] → (α → ℕ) → ℝ) :
    List LengthLaw → (α : Type) → [Fintype α] → (α → ℕ) → ℝ
  | [], α, _, f => stat α f
  | μ::l, α, _, f => ∑ d ∈ μ.support, μ.weight d * av stat l (Bool × α) (extend f d)

noncomputable def energy (α : Type) [Fintype α] (f : α → ℕ) := crossCount f 0
noncomputable def distinct (α : Type) [Fintype α] (f : α → ℕ) := ((univ.image f).card:ℝ)

theorem av_nonneg (stat : (α : Type) → [Fintype α] → (α → ℕ) → ℝ)
    (h : ∀ (α : Type) [Fintype α] (f : α → ℕ), 0 ≤ stat α f) (l : List LengthLaw) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ), 0 ≤ av stat l α f := by
  induction l with
  | nil => exact h
  | cons μ l ih =>
    intro α _ f
    exact sum_nonneg fun d hd ↦ mul_nonneg (μ.nonneg d hd) (ih _ _)

theorem energy_rec (l : List LengthLaw) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ),
      av energy l α f ≤ (2:ℝ)^l.length*(crossCount f 0 + (Fintype.card α:ℝ)^2*cost l) := by
  induction l with
  | nil => intro α _ f; simp [av,energy,cost]
  | cons μ l ih =>
    intro α _ f
    let A : ℝ := (Fintype.card α:ℝ)
    have hc : (Fintype.card (Bool × α):ℝ) = 2*A := by simp [A]
    calc
      _ ≤ ∑ d ∈ μ.support, μ.weight d * ((2:ℝ)^l.length * (crossCount (extend f d) 0 + (2*A)^2 * cost l)) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (by simpa only [hc] using ih (Bool × α) (extend f d)) (μ.nonneg d hd)
      _ = (2:ℝ)^l.length * ((∑ d ∈ μ.support, μ.weight d * crossCount (extend f d) 0) + (2*A)^2*cost l) := by
        rw [mul_add, mul_sum]
        simp_rw [show ∀ d, μ.weight d * ((2:ℝ)^l.length*(crossCount (extend f d) 0+(2*A)^2*cost l)) =
          (2:ℝ)^l.length*(μ.weight d * crossCount (extend f d) 0)+μ.weight d*((2:ℝ)^l.length*((2*A)^2*cost l)) by intro; ring]
        rw [sum_add_distrib, ← sum_mul, μ.norm,one_mul]
      _ ≤ (2:ℝ)^l.length * ((2*crossCount f 0 + 2*μ.peak*A^2)+(2*A)^2*cost l) := by
        gcongr
        exact one_step_collision_bound f _ _ _ μ.peak_nonneg μ.peak_bound μ.norm
      _ = _ := by simp [cost,A,pow_succ]; ring

theorem fiber_cs {α : Type} [Fintype α] (f : α → ℕ) :
    (Fintype.card α:ℝ)^2 ≤ distinct α f * energy α f := by
  classical
  let T := univ.image f
  let r (z : ℕ) : ℝ := ((univ.filter (fun i ↦ f i = z)).card:ℝ)
  have hcount : ∑ z ∈ T, r z = (Fintype.card α:ℝ) := by
    dsimp only [r]
    rw [← Nat.cast_sum]
    congr 1
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=univ) (t:=T) (f:=f) (fun i _ ↦ mem_image_of_mem _ (mem_univ i))).symm
  have hsum : ∑ i, r (f i) = ∑ z ∈ T, (r z)^2 := by
    rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=T) (g:=f) (fun i _ ↦ mem_image_of_mem _ (mem_univ i)) (fun i ↦ r (f i))]
    apply sum_congr rfl; intro z _
    calc
      _ = ∑ i ∈ univ.filter (fun i ↦ f i = z), r z := by
        apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]
      _ = _ := by simp [r,pow_two]
  have he : energy α f = ∑ i, r (f i) := by
    apply sum_congr rfl; intro i _
    simp [r,Finset.sum_ite,eq_comm]
  rw [← hcount,he,hsum]
  exact sq_sum_le_card_mul_sum_sq

theorem av_cs (l : List LengthLaw) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ),
      ((2:ℝ)^l.length * (Fintype.card α:ℝ))^2 ≤ av distinct l α f * av energy l α f := by
  induction l with
  | nil => intro α _ f; simpa [av] using fiber_cs f
  | cons μ l ih =>
    intro α _ f
    have hd (d : ℕ) : 0 ≤ av distinct l (Bool × α) (extend f d) :=
      av_nonneg _ (fun _ _ _ ↦ Nat.cast_nonneg _) _ _ _
    have he (d : ℕ) : 0 ≤ av energy l (Bool × α) (extend f d) := by
      apply av_nonneg
      intro β _ g; unfold energy crossCount; positivity
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul μ.support
      (r:=fun d ↦ μ.weight d * ((2:ℝ)^l.length * (Fintype.card (Bool × α):ℝ)))
      (fun d hd' ↦ mul_nonneg (μ.nonneg d hd') (hd d))
      (fun d hd' ↦ mul_nonneg (μ.nonneg d hd') (he d)) (by
        intro d _
        rw [mul_pow]
        convert (preTransparency := .instances) mul_le_mul_of_nonneg_left (ih (Bool × α) (extend f d)) (sq_nonneg (μ.weight d)) using 1 <;> ring)
    rw [← sum_mul,μ.norm,one_mul] at hc
    simpa [av,pow_succ,mul_assoc] using hc

/-- A lower bound on the expected number of distinct subset sums of independent lengths. -/
theorem independent_subset_lower (l : List LengthLaw) :
    (2:ℝ)^l.length / (1+cost l) ≤ av distinct l Unit (fun _ ↦ 0) := by
  have hp : 0 ≤ cost l := by
    induction l with
    | nil => exact le_rfl
    | cons μ l ih => dsimp [cost]; linarith [μ.peak_nonneg]
  have h := av_cs l Unit (fun _ ↦ 0)
  have h' := energy_rec l Unit (fun _ ↦ 0)
  have ha := av_nonneg distinct (fun _ _ _ ↦ Nat.cast_nonneg _) l Unit (fun _ ↦ 0)
  simp [crossCount] at h'
  simp at h
  apply (div_le_iff₀ (by linarith)).mpr
  have hh := h.trans (mul_le_mul_of_nonneg_left h' ha)
  apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^l.length by positivity)).mp
  nlinarith only [hh]
end Green87Blocks
namespace Green87Blocks
open Real Finset

def block (i : ℕ) : Finset ℕ := Ico (2^i) (2^(i+1))
noncomputable def blockMass (i : ℕ) : ℝ := ∑ d ∈ block i, (d:ℝ)⁻¹

theorem blockMass_lower (i : ℕ) : log 2 ≤ blockMass i := by
  let a : ℕ := 2^i
  have ha : 0 < a := by dsimp [a]; positivity
  have hreal : 0 < (a:ℝ) := by exact_mod_cast ha
  have he := (inv_antitoneOn_Icc_right (show 0 < (a:ℝ) by exact hreal)).integral_le_sum_Ico
    (show a ≤ 2*a by omega)
  unfold blockMass block
  rw [pow_succ, Nat.mul_comm (2^i)]
  convert (preTransparency := .instances) he using 1
  rw [integral_inv]
  · push_cast
    congr 1
    field_simp
  · rw [Set.uIcc_of_le (by exact_mod_cast (show a ≤ 2*a by omega))]
    simp [hreal.not_ge]

end Green87Blocks
namespace Green87Blocks
open Real Finset
open Fin.NatCast

noncomputable def dyadLaw (i : ℕ) : LengthLaw where
  support := block i
  weight := fun d ↦ (d:ℝ)⁻¹ / blockMass i
  nonneg := by
    intro d _
    have h : 0 < blockMass i := (log_pos (by norm_num : (1:ℝ)<2)).trans_le (blockMass_lower i)
    positivity
  norm := by
    rw [← sum_div]
    exact div_self ((log_pos (by norm_num : (1:ℝ)<2)).trans_le (blockMass_lower i)).ne'
  peak := 1 / ((2:ℝ)^i * log 2)
  peak_nonneg := by have h := log_pos (by norm_num : (1:ℝ)<2); positivity
  peak_bound := by
    intro d hd
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    have hh : (2:ℝ)^i ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
    have hM : 0 < blockMass i := hl.trans_le (blockMass_lower i)
    have hdpos : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^i) hh
    rw [← one_div, div_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hh (blockMass_lower i) hl.le hdpos.le)

noncomputable def laws (i : ℕ) : List ℕ → List LengthLaw
  | [] => []
  | b::bs => List.replicate b (dyadLaw i) ++ laws (i+1) bs

noncomputable def D : List ℕ → ℝ
  | [] => 0
  | b::bs => ((2:ℝ)^b/2) * (1+D bs)

theorem laws_len (i : ℕ) (bs : List ℕ) : (laws i bs).length = bs.sum := by
  induction bs generalizing i with
  | nil => rfl
  | cons b l ih => simp [laws,ih]

theorem repeat_cost (μ : LengthLaw) (b : ℕ) (l : List LengthLaw) :
    cost (List.replicate b μ ++ l) = ((2:ℝ)^b-1)*μ.peak + 2^b*cost l := by
  induction b with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.cons_append,cost,ih,pow_succ]; ring

theorem block_cost (bs : List ℕ) (i : ℕ) :
    cost (laws i bs) ≤ (2 / ((2:ℝ)^i * log 2))*D bs := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  induction bs generalizing i with
  | nil => simp [cost,laws,D]
  | cons b bs ih =>
    rw [laws,repeat_cost,D]
    change ((2:ℝ)^b-1)*(1/(2^i*log 2)) + _ ≤ _
    calc
      _ ≤ (2:ℝ)^b * (1/(2^i*log 2)) + 2^b*((2/((2:ℝ)^(i+1)*log 2))*D bs) := by
        gcongr
        · linarith
        · exact ih _
      _ = _ := by rw [pow_succ]; field_simp

theorem list_prefix (n : ℕ) (f : ℕ → ℕ) :
    D (List.ofFn (fun j : Fin n ↦ f j.val)) =
      ∑ i ∈ range n, ∏ j ∈ range (i+1), ((2:ℝ)^(f j)/2) := by
  induction n generalizing f with
  | zero => simp [D]
  | succ n ih =>
    rw [List.ofFn_succ, D, sum_range_succ']
    simp only [Fin.val_zero,Fin.val_succ]
    rw [ih (fun j ↦ f (j+1))]
    simp only [Nat.zero_add,Nat.reduceAdd,prod_range_one]
    rw [mul_add,mul_one,mul_sum]
    rw [add_comm _ ((2:ℝ)^f 0/2)]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [prod_range_succ' (fun i ↦ (2:ℝ)^(f i)/2) (j+1)]
    ring

theorem D_eq (J : ℕ) [NeZero J] (b : Fin J → ℕ) : D (List.ofFn b) = blockDen b := by
  have h := list_prefix J (fun j ↦ b (j:Fin J))
  simp only [Fin.natCast_self, Fin.cast_val_eq_self] at h
  rw [blockDen_eq, denom]
  simp only [zero_add,step]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    ∏ j ∈ range (i+1), ((2:ℝ)^b (j:Fin J)/2)) J]
  simpa [step] using h

theorem one_le_blockDen {J : ℕ} [NeZero J] (b : Fin J → ℕ) (hb : b ∈ paths J) :
    1 ≤ blockDen b := by
  let z : Fin J := ⟨J-1,by have := NeZero.pos J; omega⟩
  have hz : z.val+1=J := by dsimp [z]; have := NeZero.pos J; omega
  rw [blockDen_eq,denom]
  have h := single_le_sum (s:=univ) (f:=fun i : Fin J ↦
    ∏ j ∈ range (i.val+1), step b (0+(j:Fin J)))
    (fun i _ ↦ by unfold step; positivity) (mem_univ z)
  rw [hz,← Fin.prod_univ_eq_prod_range] at h
  simpa [step_prod b hb] using h

noncomputable def expectedDistinct {J : ℕ} (b : Fin J → ℕ) :=
  av distinct (laws 0 (List.ofFn b)) Unit (fun _ ↦ 0)

theorem block_distinct_lower {J : ℕ} [NeZero J] (b : Fin J → ℕ) (hb : b ∈ paths J) :
    (2:ℝ)^J / ((1+2/log 2)*blockDen b) ≤ expectedDistinct b := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hD := one_le_blockDen b hb
  have hc := block_cost (List.ofFn b) 0
  rw [D_eq] at hc
  simp only [pow_zero,one_mul] at hc
  have h := independent_subset_lower (laws 0 (List.ofFn b))
  rw [laws_len,List.sum_ofFn,(mem_paths b).mp hb] at h
  apply le_trans _ h
  apply div_le_div_of_nonneg_left (by positivity) _ _
  · have hnon (l : List LengthLaw) : 0 ≤ cost l := by
      induction l with
      | nil => exact le_rfl
      | cons μ l ih => dsimp [cost]; linarith [μ.peak_nonneg]
    linarith [hnon (laws 0 (List.ofFn b))]
  · nlinarith

end Green87Blocks
namespace Green87Blocks
open Real Finset
variable {J : ℕ} [NeZero J]

noncomputable def blockWeight (b : Fin J → ℕ) : ℝ :=
  (∏ i, (blockMass i.val)^(b i)) * mass b

noncomputable def centralSum (J : ℕ) [NeZero J] : ℝ :=
  (∑ b ∈ paths J, blockWeight b * expectedDistinct b) / (2:ℝ)^J

theorem scale_le_central (J : ℕ) [NeZero J] :
    blockScale J / (1+2/log 2) ≤ centralSum J := by
  let C := 1 + 2 / log 2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  unfold centralSum
  apply (le_div_iff₀ (by positivity)).mpr
  have he : blockScale J / C * (2:ℝ)^J =
      ∑ b ∈ paths J, (((log 2)^J)*mass b)*((2:ℝ)^J/(C * blockDen b)) := by
    unfold blockScale
    simp only [paths,mass,mul_inv_rev,div_eq_mul_inv]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl; intro b _; ring
  rw [he]
  apply sum_le_sum
  intro b hb
  have hpos := one_le_blockDen b hb
  have hprod : (log 2)^J ≤ ∏ i, (blockMass i.val)^(b i) := by
    calc
      _ = ∏ i, (log 2)^(b i) := by rw [prod_pow_eq_pow_sum,(mem_paths b).mp hb]
      _ ≤ _ := ?_
    first | apply prod_le_prod₀ | apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _; exact pow_le_pow_left₀ hl.le (blockMass_lower i.val) _
  have hmass : 0 ≤ mass b := by unfold mass; positivity
  have hpre : 0 ≤ ((2:ℝ)^J)/(C * blockDen b) := div_nonneg (by positivity) (mul_nonneg hC.le (zero_le_one.trans hpos))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hprod hmass) (block_distinct_lower b hb)
    hpre (mul_nonneg (by apply prod_nonneg; intro i _; exact pow_nonneg (hl.trans_le (blockMass_lower i.val)).le _) hmass)

theorem central_lower (J : ℕ) [NeZero J] :
    ((2:ℝ)^J)^((1+log (log 2))/log 2) /
      ((1+2/log 2)*exp 1*(J:ℝ)*sqrt J) ≤ centralSum J := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  refine le_trans ?_ (scale_le_central J)
  rw [← green_dyadic_power]
  convert (preTransparency := .instances) div_le_div_of_nonneg_right (blockScale_bounds J).1 (show 0 ≤ 1+2/log 2 by positivity) using 1
  rw [div_div]; congr 1; ring
end Green87Blocks
namespace Green87Blocks
open Finset

def reachable {k : ℕ} (a : Fin k → ℕ) : Finset ℕ :=
  univ.image (fun b : (j : Fin k) → Fin (a j+1) ↦ ∑ j, (j.val+1)*(b j).val)

theorem reachable_iff {k : ℕ} {a : Fin k → ℕ} {z : ℕ} :
    z ∈ reachable a ↔ ∃ u : Fin k → ℕ, (∀ i, u i ≤ a i) ∧ ∑ i, (i.val+1)*u i = z := by
  constructor
  · intro h; obtain ⟨b,_,hb⟩ := mem_image.mp h
    exact ⟨fun i ↦ (b i).val, fun i ↦ Nat.le_of_lt_succ (b i).isLt, hb⟩
  · rintro ⟨u,hu,hz⟩
    exact mem_image.mpr ⟨fun i ↦ ⟨u i,Nat.lt_succ_of_le (hu i)⟩,mem_univ _,hz⟩

def inc {k : ℕ} (a : Fin k → ℕ) (j : Fin k) (i : Fin k) : ℕ :=
  a i + if i = j then 1 else 0

theorem reachable_inc {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    reachable (inc a j) =
      reachable a ∪ (reachable a).image (fun z ↦ z + (j.val+1)) := by
  ext z
  constructor
  · intro h
    obtain ⟨u,hu,hs⟩ := reachable_iff.mp h
    by_cases h : u j ≤ a j
    · apply mem_union_left; apply reachable_iff.mpr
      exact ⟨u, fun i ↦ by by_cases he : i=j; subst i; exact h; simpa [inc,he] using hu i,hs⟩
    · let v := Function.update u j (u j-1)
      have hv (i : Fin k) : v i ≤ a i := by
        by_cases he : i=j
        · subst i; have ht := hu j; simp [inc] at ht; simp [v]; omega
        · simpa [v,Function.update_of_ne he,inc,he] using hu i
      have heq (i : Fin k) : u i = inc v j i := by
        by_cases he : i=j
        · subst i; simp [inc,v]; omega
        · simp [inc,v,he]
      have hsum : (∑ i, (i.val+1)*v i) + (j.val+1) = z := by
        conv_rhs => rw [← hs]
        conv_rhs => enter [2,i]; rw [heq i]
        simp [inc,mul_add,mul_ite,sum_add_distrib]
      exact mem_union_right _ (mem_image.mpr ⟨_,reachable_iff.mpr ⟨v,hv,rfl⟩,hsum⟩)
  · intro hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨u,hu,hs⟩ := reachable_iff.mp h
      exact reachable_iff.mpr ⟨u,fun i ↦ (hu i).trans (Nat.le_add_right _ _),hs⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu,rfl⟩ := reachable_iff.mp hy
      refine reachable_iff.mpr ⟨inc u j,fun i ↦ Nat.add_le_add_right (hu i) _,?_⟩
      simp [inc,mul_add,mul_ite,sum_add_distrib]

theorem extend_image {α : Type} [Fintype α] (f : α → ℕ) (d : ℕ) :
    univ.image (extend f d) = univ.image f ∪ (univ.image f).image (fun z ↦ z+d) := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp h
    cases b with
    | false => exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    | true => exact mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)))
  · intro hz; rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact mem_image.mpr ⟨(false,i),mem_univ _,rfl⟩
    · obtain ⟨_,hy,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(true,i),mem_univ _,rfl⟩

theorem choices_eq_counts {α : Type} [Fintype α] {k : ℕ} (f : α → ℕ) (a : Fin k → ℕ)
    (hf : univ.image f = reachable a) (j : Fin k) :
    univ.image (extend f (j.val+1)) = reachable (inc a j) := by
  rw [extend_image,hf,reachable_inc]
end Green87Blocks
namespace Green87Blocks
open Finset

/-- Expected reachable-cardinality for the same draws, accumulated as a count vector. -/
noncomputable def countAv {k : ℕ} [NeZero k] : List LengthLaw → (Fin k → ℕ) → ℝ
  | [], a => (reachable a).card
  | μ::l, a => ∑ d ∈ μ.support, μ.weight d * countAv l (inc a (Fin.ofNat k (d-1)))

theorem av_to_counts {k : ℕ} [NeZero k] (l : List LengthLaw)
    (valid : ∀ μ ∈ l, ∀ d ∈ μ.support, 0 < d ∧ d ≤ k) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ) (a : Fin k → ℕ),
      univ.image f = reachable a → av distinct l α f = countAv l a := by
  induction l with
  | nil =>
    intro α _ f a hf
    simpa [av,distinct,countAv] using congrArg (fun z : Finset ℕ ↦ (z.card:ℝ)) hf
  | cons μ l ih =>
    intro α _ f a hf
    apply sum_congr rfl
    intro d hd
    congr 1
    have ⟨h₁,h₂⟩ := valid μ (List.mem_cons_self ..) d hd
    have hidx : (Fin.ofNat k (d-1)).val + 1 = d := by
      change (d-1)%k + 1 = d
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    apply ih (fun ν hν ↦ valid ν (List.mem_cons_of_mem μ hν))
    simpa only [hidx] using choices_eq_counts f a hf (Fin.ofNat k (d-1))

theorem laws_valid (i : ℕ) (bs : List ℕ) :
    ∀ μ ∈ laws i bs, ∀ d ∈ μ.support, 0 < d ∧ d ≤ 2^(i+bs.length) := by
  induction bs generalizing i with
  | nil => simp [laws]
  | cons b bs ih =>
    intro μ hμ d hd
    rw [laws, List.mem_append] at hμ
    rcases hμ with h|h
    · have he : μ = dyadLaw i := (List.eq_of_mem_replicate h)
      subst μ
      have ⟨hlo,hhi⟩ := mem_Ico.mp (show d ∈ block i from hd)
      refine ⟨lt_of_lt_of_le (by positivity) hlo, hhi.le.trans ?_⟩
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      simp
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1) μ h d hd

theorem reachable_zero (k : ℕ) : reachable (fun _ : Fin k ↦ 0) = {0} := by
  ext z
  rw [reachable_iff]
  constructor
  · rintro ⟨u,hu,hs⟩
    have he (i) : u i = 0 := Nat.eq_zero_of_le_zero (hu i)
    simpa [he] using hs.symm
  · intro hz
    exact ⟨fun _ ↦ 0,fun _ ↦ le_rfl, by simpa using (mem_singleton.mp hz).symm⟩

theorem expectedDistinct_eq_counts {J : ℕ} (b : Fin J → ℕ) :
    expectedDistinct b = countAv (k:=2^J) (laws 0 (List.ofFn b)) (fun _ ↦ 0) := by
  apply av_to_counts _ (fun μ hμ d hd ↦ by simpa using laws_valid 0 (List.ofFn b) μ hμ d hd)
  simp [reachable_zero]

end Green87Blocks
namespace Green87Blocks
open Real Finset

/-- The central slice has exactly J cycles and no cycle of length 2^J.
The occupied lengths 1,...,2^J-1 lie in the J disjoint dyadic blocks. -/
noncomputable def poissonSlice (J : ℕ) : ℝ := ∑ a ∈
    (EFG.layer (k:=2^J) J).filter (fun a ↦ ∀ j, j.val+1=2^J → a j=0),
    (EFG.N a:ℝ)*EFG.weight a

theorem slice_le_E (J : ℕ) : poissonSlice J ≤ EFG.E (2^J) :=
  (EFG.mass_bounds (2^J)).1.sum_le_tsum _ (fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (EFG.weight_nonneg a))

/-- It suffices to identify the finite block sum with the unordered Poisson slice.
This hypothesis is a finite counting identity for each J. -/
theorem dyadic_lower_of_slice {J : ℕ} [NeZero J]
    (hcount : (2:ℝ)^J*centralSum J = exp (harmonic (2^J):ℝ)*poissonSlice J) :
    ((2:ℝ)^J)^((1+log (log 2))/log 2) /
      (exp 1*((1+2/log 2)*exp 1*(J:ℝ)*sqrt J)) ≤ EFG.E (2^J) := by
  have ha : 0 ≤ poissonSlice J := by unfold poissonSlice; exact sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (EFG.weight_nonneg a)
  have h := harmonic_le_one_add_log (2^J)
  push_cast at h
  have hfac : exp (harmonic (2^J):ℝ) ≤ exp 1*(2:ℝ)^J := by
    simpa only [exp_add,exp_log (by positivity : 0 < (2:ℝ)^J)] using Real.exp_le_exp.mpr h
  have hcentral : centralSum J ≤ exp 1*poissonSlice J := by
    apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^J by positivity)).mp
    rw [hcount]
    convert (preTransparency := .instances) mul_le_mul_of_nonneg_right hfac ha using 1; ring
  refine le_trans ?_ (slice_le_E J)
  rw [mul_comm (exp 1),← div_div]
  apply (div_le_iff₀ (exp_pos 1)).mpr
  simpa only [mul_comm (exp 1)] using (central_lower J).trans hcentral
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra
noncomputable section
abbrev P (k : ℕ) := AddMonoidAlgebra ℝ (Fin k → ℕ)
def unitVec {k : ℕ} (j : Fin k) : Fin k → ℕ := fun i ↦ if i=j then 1 else 0
def evalP {k : ℕ} (a : Fin k → ℕ) : P k →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun u ↦ ((reachable (a+u)).card:ℝ))).comp (coeffLinearEquiv ℝ).toLinearMap
theorem eval_single {k : ℕ} (a u : Fin k → ℕ) (c : ℝ) :
    evalP a (single u c) = c * (reachable (a+u)).card := by
  change Finsupp.linearCombination ℝ _ (Finsupp.single u c) = _
  exact Finsupp.linearCombination_single .. 
theorem eval_shift {k : ℕ} (a u : Fin k → ℕ) (c : ℝ) (p : P k) :
    evalP a (single u c*p) = c * evalP (a+u) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h g => simp [mul_add,h,g,map_add]
  | single v r => rw [single_mul_single,eval_single,eval_single,add_assoc,mul_assoc]

def lawP (k : ℕ) [NeZero k] (μ : LengthLaw) : P k :=
  ∑ d ∈ μ.support, single (unitVec (Fin.ofNat k (d-1))) (μ.weight d)

theorem eval_draws {k : ℕ} [NeZero k] (l : List LengthLaw) (a : Fin k → ℕ) :
    evalP a (l.map (lawP k)).prod = countAv l a := by
  induction l generalizing a with
  | nil => simpa only [List.map_nil,List.prod_nil,AddMonoidAlgebra.one_def,countAv,add_zero,one_mul] using eval_single a 0 1
  | cons μ l ih =>
    simp only [List.map_cons,List.prod_cons,lawP,sum_mul,map_sum,eval_shift,ih,countAv]
    rfl

def C {k : ℕ} (r : ℝ) : P k := algebraMap ℝ _ r
theorem eval_const {k : ℕ} (a : Fin k → ℕ) (r : ℝ) (p : P k) :
    evalP a (C r * p) = r * evalP a p := by
  change evalP a (single 0 r * p) = _
  simpa using eval_shift a 0 r p

def raw (k : ℕ) [NeZero k] (i : ℕ) : P k :=
  ∑ d ∈ block i, single (unitVec (Fin.ofNat k (d-1))) ((d:ℝ)⁻¹)
theorem raw_norm (k : ℕ) [NeZero k] (i : ℕ) :
    raw k i = C (blockMass i) * lawP k (dyadLaw i) := by
  have hpos := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le (blockMass_lower i)
  change _ = single 0 (blockMass i) * ∑ d ∈ block i, single _ (_ / _)
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [single_mul_single,zero_add]
  congr 1; field_simp

theorem laws_product (k : ℕ) [NeZero k] {J : ℕ} (b : Fin J → ℕ) (s : ℕ) :
    ((laws s (List.ofFn b)).map (lawP k)).prod =
       ∏ i, (lawP k (dyadLaw (s+i.val)))^(b i) := by
  induction J generalizing s with
  | zero => simp [laws]
  | succ n ih =>
    rw [List.ofFn_succ,laws,List.map_append,List.prod_append, Fin.prod_univ_succ]
    simp only [List.map_replicate,List.prod_replicate,Fin.val_zero,add_zero,Fin.val_succ,ih]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
end
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra
noncomputable section
theorem divided_multi {k n q : ℕ} (x : Fin n → P k) :
    C ((q.factorial:ℝ)⁻¹)*(∑ i, x i)^q =
    ∑ a ∈ piAntidiag univ q, C ((∏ i, ((a i).factorial:ℝ))⁻¹) * ∏ i, x i ^ a i := by
  rw [sum_pow_eq_sum_piAntidiag,mul_sum]
  apply sum_congr rfl; intro a ha
  rw [← mul_assoc]
  congr 1
  have hh := Nat.multinomial_spec univ a
  rw [(mem_piAntidiag.mp ha).1] at hh
  have hr : (∏ i, ((a i).factorial:ℝ))*(Nat.multinomial univ a:ℝ) = q.factorial := by exact_mod_cast hh
  change algebraMap ℝ _ _ * _ = algebraMap ℝ _ _
  rw [← map_natCast (algebraMap ℝ (P k)), ← map_mul]
  congr 1
  field_simp
  linarith

theorem central_polynomial (J : ℕ) [NeZero J] :
    (2:ℝ)^J * centralSum J =
    evalP (0 : Fin (2^J) → ℕ) (C ((J.factorial:ℝ)⁻¹) * (∑ i : Fin J, raw (2^J) i.val)^J) := by
  rw [centralSum, mul_comm ((2:ℝ)^J),div_mul_cancel₀ _ (by positivity), divided_multi,map_sum]
  apply sum_congr rfl
  intro b hb
  rw [eval_const,expectedDistinct_eq_counts,← eval_draws,laws_product]
  simp only [zero_add,raw_norm,mul_pow,prod_mul_distrib]
  have hc : (∏ i, (C (k:=2^J) (blockMass i.val))^(b i)) = C (∏ i, (blockMass i.val)^(b i)) := by
    simp [C]
  rw [hc,eval_const]
  unfold blockWeight mass
  change _ * evalP (0 : Fin (2^J) → ℕ) _ = _
  ring

theorem union_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (J : ℕ) :
    (∑ i : Fin J, ∑ d ∈ block i.val, f d) = ∑ d ∈ Ico 1 (2^J), f d := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, ∑ d ∈ block i.val, f d) + (∑ d ∈ Ico (2^n) (2^(n+1)), f d) = _
    rw [ih]
    apply sum_Ico_consecutive
    · exact (by positivity : 0 < (2:ℕ)^n)
    · rw [pow_succ]; omega
end
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra Real
noncomputable section
def masked {k : ℕ} (j : Fin k) : ℝ := if j.val+1=k then 0 else EFG.rate j

theorem raw_flat (J : ℕ) :
    (∑ i : Fin J, raw (2^J) i.val) =
      ∑ j : Fin (2^J), single (unitVec j) (masked j) := by
  let k := 2^J
  let f (d : ℕ) : P k := single (unitVec (Fin.ofNat k (d-1))) ((d:ℝ)⁻¹)
  change (∑ i : Fin J, ∑ d ∈ block i.val, f d) = _
  rw [union_blocks]
  let g (n : ℕ) : P k := if n+1=k then 0 else f (n+1)
  have hg : ∀ j : Fin k, single (unitVec j) (masked j) = g j.val := by
    intro j
    by_cases h : j.val+1=k <;> simp [g,f,masked,h,EFG.rate,Fin.ofNat_eq_cast]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range g]
  have h0 : 0 < k := by dsimp [k]; positivity
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  change ∑ d ∈ Ico 1 k, f d = ∑ m ∈ range k, g m
  rw [congrArg (Ico 1) hn,congrArg range hn,sum_range_succ]
  have hlast : g n = 0 := by simp only [g,if_pos (show n+1=k from hn.symm)]
  rw [hlast,add_zero]
  have hshift := sum_Ico_add f 0 n 1
  simp only [zero_add,Nat.add_comm 1] at hshift
  calc
    _ = ∑ m ∈ range n, f (m+1) := by simpa only [range_eq_Ico, Nat.zero_add, Nat.add_zero, Nat.succ_eq_add_one] using hshift.symm
    _ = _ := by
      apply sum_congr rfl; intro m hm
      have h : m+1 ≠ k := by have := mem_range.mp hm; omega
      simp [g,h]

theorem vector_mono {k : ℕ} (a : Fin k → ℕ) :
    ∑ j, a j • unitVec j = a := by
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,unitVec,mul_ite]

theorem flat_eval {k : ℕ} (q : ℕ) (w : Fin k → ℝ) :
    evalP (0 : Fin k → ℕ) (C ((q.factorial:ℝ)⁻¹)*(∑ j, single (unitVec j) (w j))^q) =
      ∑ a ∈ EFG.layer q, (EFG.N a:ℝ) * ((∏ j, w j ^ a j) / ∏ j, ((a j).factorial:ℝ)) := by
  rw [divided_multi,map_sum]
  apply sum_congr rfl; intro a _
  rw [eval_const]
  simp only [single_pow,prod_single,vector_mono,eval_single,zero_add]
  change _ = (↑(reachable a).card:ℝ)*_
  ring
end
end Green87Blocks
namespace Green87Blocks
open Real Finset
theorem weight_flat {k : ℕ} (a : Fin k → ℕ) :
    exp (harmonic k:ℝ)*EFG.weight a = (∏ j, (EFG.rate j)^(a j)) / ∏ j, ((a j).factorial:ℝ) := by
  have hr : ∑ j : Fin k, EFG.rate j = (harmonic k:ℝ) := by
    simp [EFG.rate,harmonic,one_div]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) k
  simp only [EFG.weight,EFG.wt,prod_mul_distrib,prod_div_distrib,← exp_sum,sum_neg_distrib,hr,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

theorem exact_slice (J : ℕ) [NeZero J] :
    (2:ℝ)^J * centralSum J = exp (harmonic (2^J):ℝ) * poissonSlice J := by
  rw [central_polynomial,raw_flat,flat_eval,poissonSlice,mul_sum,sum_filter]
  apply sum_congr rfl
  intro a _
  split_ifs with h
  · have hm (j : Fin (2^J)) : (masked j)^(a j) = (EFG.rate j)^(a j) := by
      by_cases he : j.val+1=2^J
      · simp [h j he]
      · simp [masked,he]
    simp_rw [hm]
    rw [← weight_flat]; ring
  · push_neg at h
    obtain ⟨j,hj,hn⟩ := h
    have hz : ∏ i, (masked i)^(a i) = 0 := prod_eq_zero (mem_univ j) (by simp [masked,hj,zero_pow hn])
    simp [hz]

theorem dyadic_lower (J : ℕ) [NeZero J] :
    ((2:ℝ)^J)^((1+log (log 2))/log 2) /
      (exp 1*((1+2/log 2)*exp 1*(J:ℝ)*sqrt J)) ≤ EFG.E (2^J) :=
  dyadic_lower_of_slice (exact_slice J)
end Green87Blocks
namespace Green87Blocks
open Real
theorem all_lower (k : ℕ) (hk : 0 < k) :
    (k:ℝ)^(-EFG.delta) / ((16*(exp 1*((1+2/log 2)*exp 1))) *
      ((1+log k)*sqrt (1+log k))) ≤ EFG.E k/k := by
  let n := Nat.log 2 k
  let J := n+1
  let d := 2^J
  haveI : NeZero J := ⟨Nat.succ_ne_zero _⟩
  have hn : 2^n ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have hkd : k ≤ d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hdk : d ≤ 2*k := by dsimp [d,J]; rw [pow_succ]; omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
  have hj : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  let K := 1+log k
  let B := exp 1*((1+2/log 2)*exp 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)]
  have hnlog := Real.log_le_log (show 0 < (2:ℝ)^n by positivity) (show (2:ℝ)^n ≤ k by exact_mod_cast hn)
  rw [Real.log_pow] at hnlog
  have hJ : (J:ℝ) ≤ 2*K := by
    dsimp [J,K]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ log 2-1/2 by linarith [Real.log_two_gt_d9])]
  have hS : sqrt J ≤ 2*sqrt K := by
    nlinarith [sqrt_nonneg (J:ℝ),sqrt_nonneg K,sq_sqrt hj.le,sq_sqrt (show 0 ≤ K by linarith)]
  have hC : (J:ℝ)*sqrt J ≤ 4*(K*sqrt K) := by
    convert (preTransparency := .instances) mul_le_mul hJ hS (sqrt_nonneg _) (by linarith : 0 ≤ 2*K) using 1; ring
  have hex : 0 ≤ 1-EFG.delta := by
    dsimp [EFG.delta]; rw [sub_sub_cancel]
    apply div_nonneg _ hl.le
    have hu := Real.log_le_sub_one_of_pos (show 0 < 1/log 2 by positivity)
    rw [Real.log_div (by norm_num) hl.ne',Real.log_one] at hu
    have h2 : 1/log 2 ≤ 2 := (div_le_iff₀ hl).mpr (by linarith [Real.log_two_gt_d9])
    linarith
  have hden : 0 < K*sqrt K := by
    have hp : 0 < K := by linarith
    positivity
  have hpow : (k:ℝ)^(1-EFG.delta) ≤ (d:ℝ)^(1-EFG.delta) :=
    rpow_le_rpow hk'.le (by exact_mod_cast hkd) hex
  have hdy : (d:ℝ)^(1-EFG.delta) ≤ EFG.E d * (B*((J:ℝ)*sqrt J)) := by
    apply (div_le_iff₀ (by positivity)).mp
    simpa [d,B,EFG.delta,mul_assoc] using dyadic_lower J
  have hE : 0 ≤ EFG.E d := zero_le_one.trans (EFG.mass_bounds d).2.1
  have hstep : (k:ℝ)^(1-EFG.delta) ≤ EFG.E d * (B*(4*(K*sqrt K))) :=
    hpow.trans (hdy.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hB.le) hE))
  have hcoef : (d:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hdk
  have ha := mul_le_mul hstep hcoef hd.le (by positivity)
  rw [show 1-EFG.delta = -EFG.delta+1 by ring,rpow_add hk',rpow_one] at ha
  apply le_trans _ (EFG.scale_ratio hk hkd)
  change (k:ℝ)^(-EFG.delta) / ((16*B)*(K*sqrt K)) ≤ EFG.E d / d
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  apply (mul_le_mul_iff_right₀ hk').mp
  nlinarith only [ha, mul_nonneg (mul_nonneg (mul_nonneg hE hB.le) hden.le) hk'.le]
end Green87Blocks
namespace Green87Blocks
open Real Asymptotics Filter
theorem lower_bigO :
    (fun k : ℕ ↦ (k:ℝ)^(-EFG.delta)*(1+log k)^(-(3/2:ℝ))) =O[atTop]
      fun k : ℕ ↦ EFG.E k/(k:ℝ) := by
  let c := 16*(exp 1*((1+2/log 2)*exp 1))
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hc : 0 < c := by dsimp [c]; positivity
  apply IsBigO.of_bound c
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hx : 0 < 1+log (k:ℝ) := by linarith [log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)]
  have hE : 0 ≤ EFG.E k/(k:ℝ) := div_nonneg (zero_le_one.trans (EFG.mass_bounds k).2.1) hk'.le
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hk'.le _) (rpow_nonneg hx.le _)),abs_of_nonneg hE]
  rw [Real.rpow_neg hx.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx,Real.rpow_one,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (div_le_iff₀ (mul_pos hc (mul_pos hx (sqrt_pos.2 hx)))).mp (all_lower k hk)
  linarith only [show (k:ℝ)^(-EFG.delta) ≤ (c*(EFG.E k/(k:ℝ)))*((1+log k)*sqrt (1+log k)) by convert (preTransparency := .instances) h using 1; ring]
end Green87Blocks
open Real Asymptotics Filter
theorem Green87Blocks.h2_lower :
    (fun k : ℕ ↦ (k:ℝ)^(-EFG.delta)*(1+log k)^(-(3/2:ℝ))) =O[atTop]
      fun k : ℕ ↦ (∑' a : Fin k → ℕ,
        ((Finset.univ.image (fun b : (j : Fin k) → Fin (a j+1) ↦
          ∑ j, (j.val+1)*(b j).val)).card:ℝ) *
        ∏ j, exp (-(1/((j.val+1:ℕ):ℝ))) /
          ((a j).factorial * (((j.val+1:ℕ):ℝ)^a j))) / (k:ℝ) := by
  simpa only [EFG.E,EFG.N,EFG.weight_eq] using Green87Blocks.lower_bigO

namespace EFG
open Finset Real


end EFG

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section





end
end Green87Upper

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section



def pre {r} (j : Fin (r+1)) := (univ : Finset (Fin r)).filter fun i ↦ i.val < j.val




end
end Green87Upper

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section
def cube (r : ℕ) : Set (Fin r → ℝ) := Set.Icc 0 1
def simplex (r : ℕ) : Set (Fin r → ℝ) := cube r ∩ {x | Monotone x}

end
end Green87Upper

namespace Green87Upper
open Finset Green87Blocks AddMonoidAlgebra Real
noncomputable section


end
end Green87Upper

namespace Green87Upper
open Finset Real Filter
noncomputable section

end
end Green87Upper

namespace Green87Upper
open Finset Real MeasureTheory Filter
noncomputable section

end
end Green87Upper

namespace Green87Upper
open Finset Real MeasureTheory
noncomputable section



end
end Green87Upper

namespace Green87Upper
open Real Finset
noncomputable section

end
end Green87Upper


namespace EFG
open Real



end EFG

open Finset Real
namespace EFG





end EFG

namespace Green87Ford
open EFG Real Finset
noncomputable section
def G (n : ℕ) := (1+((n:ℝ)+1)^2)*(3/4:ℝ)^n
def B := 2*∑' n, G n



def F (m r : ℕ) (x : ℝ) := (1+((m:ℝ)-r)^2)*min ((2:ℝ)^r) (2^m)*x^r/(r+1).factorial

end
end Green87Ford

namespace Green87Ford
open Real Finset EFG Green87Upper
noncomputable section


end
end Green87Ford

namespace Green87Ford
open Real EFG Green87Upper

end Green87Ford

namespace Green87Ford
open Real EFG Asymptotics Filter
end Green87Ford

namespace Green87Ford
open Asymptotics Real Finset EFG Green87Upper MeasureTheory
noncomputable section

def M (m r : ℕ) := (1+((m:ℝ)-r)^2)/(r+1).factorial * min 1 ((2:ℝ)^m/2^r)





end
end Green87Ford

namespace Green87Level
open Green87Upper Green87Ford Finset MeasureTheory Real
noncomputable section
def prefixMass (m : ℕ) {r : ℕ} (j : Fin (r+1)) (x : Fin r → ℝ) :=
  ∑ i ∈ pre j, ((2^m:ℕ):ℝ)^(x i)
def T (r m g : ℕ) := simplex r ∩ {x | ∀ j : Fin (r+1), 0 < j.val →
  (2:ℝ)^j.val ≤ (2:ℝ)^g * prefixMass m j x}



end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
def p (j : ℕ) := ((j:ℝ)+6)^3
def w (j : ℕ) := p j / (2:ℝ)^j
def K := 2 * ∑' j, w j




end
end Green87Level

namespace Green87Level
open Real Finset
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
end
end Green87Level

namespace Green87Level
open Real Finset EFG Green87Upper Green87Ford
noncomputable section

end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Real Finset
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
/-- Ford 4.4 at gamma=n+1, dropping the denominator (at least one) in its polynomial regime. -/
def Y (m r n : ℕ) : ℝ := if m+n+6 ≤ r then
    ((r:ℝ)-m)/(2:ℝ)^(2^(r-m-n-1):ℕ)
  else (((n:ℝ)+6+m-r)^2)*((n:ℝ)+2)

end
end Green87Level

namespace Green87Level
open Green87Upper Real Finset
noncomputable section

end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford MeasureTheory
noncomputable section


end
end Green87Level

namespace Green87Measure
open Finset MeasureTheory Real Green87Upper Green87Level
noncomputable section
def S (r m u : ℕ) := simplex r ∩ {x | ∀ i : Fin r, (i.val:ℝ)+1 ≤ u+m*x i}


end
end Green87Measure
namespace Green87Measure
open Finset Real
noncomputable section
end
end Green87Measure
namespace Green87Measure
open Green87Level Finset Real
noncomputable section
end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Finset Real MeasureTheory
noncomputable section


end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Finset Real MeasureTheory
noncomputable section

end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Green87Ford Real
end Green87Measure
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section
end
end Green87Ball
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section

end
end Green87Ball
open MeasureTheory Set Real Green87Measure
namespace Green87Ball
noncomputable section

end
end Green87Ball

open MeasureTheory Set Real Green87Measure
namespace Green87Ball
noncomputable section
end
end Green87Ball

open MeasureTheory Real Set
namespace Green87Ball
noncomputable section
end
end Green87Ball
open Real Set MeasureTheory
namespace Green87Ball

end Green87Ball
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section

end
end Green87Ball
open Green87Measure Green87Ball MeasureTheory Real Set
namespace Green87Ball
noncomputable section


end
end Green87Ball
open MeasureTheory Real Set Green87Measure
namespace Green87Ball
noncomputable section
end
end Green87Ball

section
open Real Finset Green87Blocks
namespace Green87Cluster
noncomputable section
def weight (p : ℕ) := 1/(((p:ℝ)+1)*sqrt ((p:ℝ)+1))
theorem peak (n : ℕ) {x : ℝ} (hx : 0≤x) :
    sqrt ((n:ℝ)+1)*x^n/(n.factorial:ℝ) ≤ 2*exp x := by
  cases n with
  | zero => simp; linarith [Real.add_one_le_exp x]
  | succ k =>
    let n := k+1
    have hn : (0:ℝ)<n := by dsimp [n]; positivity
    have he : x ≤ ((n:ℝ)/exp 1)*exp (x/n) := by
      have h := add_one_le_exp (x/n-1)
      rw [exp_sub] at h
      calc
        x = (x/n)*n := by field_simp
        _ ≤ (exp (x/n)/exp 1)*n := mul_le_mul_of_nonneg_right (by linarith) hn.le
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ hx he n
    rw [mul_pow,←exp_nat_mul,show (n:ℝ)*(x/n)=x by field_simp] at hpow
    have hs : sqrt ((n:ℝ)+1) ≤ 2*sqrt n := by
      have hh : 1≤(n:ℝ) := by dsimp [n]; exact_mod_cast (show 1≤k+1 by omega)
      nlinarith [sq_sqrt hn.le,sq_sqrt (by positivity : 0≤(n:ℝ)+1),sqrt_nonneg (n:ℝ),sqrt_nonneg ((n:ℝ)+1)]
    change sqrt ((n:ℝ)+1)*x^n/(n.factorial:ℝ) ≤ _
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul hs hpow (pow_nonneg hx _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (factorial_lower n) (exp_pos x).le
    nlinarith only [h1,h2]
end
end Green87Cluster
end

section
open Real Finset Green87Blocks
namespace Green87Cluster
noncomputable section
def pair (p q : ℕ) (X Y : ℝ) := X^p / ((p+1).factorial:ℝ) * (Y^q / ((q+1).factorial:ℝ))
def K := 32*exp 1*∑' t, weight t
end
end Green87Cluster
end

section
open MeasureTheory Set Green87Ball Real
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set
namespace Green87Cluster
noncomputable section

end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set Finset
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open MeasureTheory Real Finset Green87Measure
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

theorem OMA.solution : OMA.R_Green87_green_87_variants_order_R2_H2_R1.H1 := by
  have e : EFG.delta = Green87.δ := rfl
  have h := Green87Blocks.h2_lower
  rw [e] at h
  exact h
