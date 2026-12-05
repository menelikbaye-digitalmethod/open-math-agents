import OMAStatements.S_mo_506044
import Mathlib

/-!
McKay asks whether two vertex classes attain the sharp fourth-moment bound.
At the boundary, a single k-set can support the full pair-sum array. In the
interior it suffices to test unit-norm arrays satisfying both first and
second-order necessary conditions for a maximum. The latter retain only
directions orthogonal to the proposed extremizer.
Source: Brendan McKay, https://mathoverflow.net/questions/506044 .
-/

open Finset Filter
namespace QuarticVariation

/-- The homogeneous fourth-moment bound is attained on the unit sphere.
Testing the extremum along each line in the subspace gives the cubic identity. -/
theorem exists_optimizer {ι : Type*} [Fintype ι] (S : Submodule ℝ (ι → ℝ))
    (nonzero : ∃ u ∈ S, u ≠ 0) :
    ∃ y ∈ S, (∑ i, y i ^ 2) = 1 ∧
      (∀ z ∈ S, (∑ i, z i ^ 4) ≤ (∑ i, y i ^ 4) * (∑ i, z i ^ 2) ^ 2) ∧
      ∀ z ∈ S, (∑ i, y i ^ 3 * z i) = (∑ i, y i ^ 4) * (∑ i, y i * z i) := by
  classical
  let Q (x : ι → ℝ) := ∑ i, x i ^ 2
  let P (x : ι → ℝ) := ∑ i, x i ^ 4
  let A : Set (ι → ℝ) := (S : Set (ι → ℝ)) ∩ {x | Q x = 1}
  have single (x : ι → ℝ) (i : ι) : x i ^ 2 ≤ Q x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have positive (x : ι → ℝ) (hx : x ≠ 0) : 0 < Q x := by
    by_contra! neg
    apply hx
    funext i
    have hi := single x i
    change x i = 0
    nlinarith [sq_nonneg (x i)]
  have scale (x : ι → ℝ) (c : ℝ) (p : ℕ) :
      (∑ i, (c • x) i ^ p) = c^p * (∑ i, x i ^ p) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have unit (x : ι → ℝ) (hx : x∈S) (hp : 0<Q x) : (Real.sqrt (Q x))⁻¹ • x ∈ A := by
    refine ⟨S.smul_mem _ hx, ?_⟩
    change (∑ i, ((Real.sqrt (Q x))⁻¹ • x) i ^ 2) = 1
    rw [scale, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨u,hu,une⟩ := nonzero
  have ne : A.Nonempty := ⟨_, unit u hu (positive u une)⟩
  have compact : IsCompact A := by
    apply Metric.isCompact_of_isClosed_isBounded
    · apply S.closed_of_finiteDimensional.inter
      exact isClosed_eq (show Continuous Q by dsimp [Q]; fun_prop) continuous_const
    · apply isBounded_iff_forall_norm_le.mpr
      refine ⟨1, fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)⟩
      have hq : Q x = 1 := hx.2
      have hi := single x i
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (x i+1),sq_nonneg (x i-1)]
  obtain ⟨y,hy,extreme⟩ := compact.exists_isMaxOn ne
    (show Continuous P by dsimp [P]; fun_prop).continuousOn
  have normy : Q y = 1 := hy.2
  have upper (z : ι → ℝ) (hz : z ∈ S) : P z ≤ P y * (Q z)^2 := by
    by_cases zer : z=0
    · simp [zer, P, Q]
    have pos := positive z zer
    have atz := extreme (unit z hz pos)
    change (∑ i, ((Real.sqrt (Q z))⁻¹ • z) i ^ 4) ≤ P y at atz
    rw [scale, inv_pow, show Real.sqrt (Q z)^4=(Q z)^2 by
      rw [show 4=2*2 by decide, pow_mul, Real.sq_sqrt pos.le]] at atz
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mp
    simpa [P, div_eq_inv_mul] using atz
  refine ⟨y,hy.1,normy,upper,?_⟩
  intro z hz
  let line (t:ℝ) := y+t•z
  let G (t:ℝ) := P (line t) - P y * (Q (line t))^2
  have atMax : IsLocalMax G 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have h := upper (line t) (S.add_mem hy.1 (S.smul_mem t hz))
    have g0 : G 0=0 := by simp [G,line,normy]
    change G t ≤ G 0
    rw [g0]
    exact sub_nonpos.mpr h
  have dline (i : ι) : HasDerivAt (fun t => line t i) (z i) 0 := by
    simpa [line] using ((hasDerivAt_id (0:ℝ)).mul_const (z i)).const_add (y i)
  have dQ : HasDerivAt (fun t => Q (line t)) (2 * ∑ i,y i*z i) 0 := by
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (dline i).fun_pow 2)
    simpa [Q,line,Finset.mul_sum,mul_assoc] using h
  have dP : HasDerivAt (fun t => P (line t)) (4 * ∑ i,y i^3*z i) 0 := by
    have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (dline i).fun_pow 4)
    simpa [P,line,Finset.mul_sum,mul_assoc] using h
  have der := dP.sub ((dQ.fun_pow 2).const_mul (P y))
  have vanish := atMax.hasDerivAt_eq_zero der
  simp [line,normy] at vanish
  change (∑ i,y i^3*z i) = P y * ∑ i,y i*z i
  linarith

end QuarticVariation

namespace MO506044
open Finset Filter Topology
theorem quarticSecond {ι : Type*} [Fintype ι] (y z : ι → ℝ)
    (h₁ : ∑ i, y i ^ 2 = 1) (h₀ : ∑ i, y i * z i = 0)
    (h : ∀ t : ℝ, ∑ i, (y i + t*z i)^4 ≤
      (∑ i, y i^4) * (∑ i, (y i + t*z i)^2)^2) :
    3*(∑ i, y i^2*z i^2) ≤ (∑ i, y i^4)*(∑ i, z i^2) := by
  let C := ∑ i, y i^4
  let B := ∑ i, z i^2
  let D := ∑ i, z i^4
  let M := ∑ i, y i^2*z i^2
  have norm2 (t : ℝ) : ∑ i, (y i+t*z i)^2 = 1 + t^2*B := by
    calc
      _ = ∑ i, (y i^2 + (2*t)*(y i*z i) + t^2*(z i^2)) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by simp [sum_add_distrib, ← mul_sum, h₀, h₁, B]
  have even4 (t : ℝ) :
      (∑ i, (y i+t*z i)^4) + (∑ i, (y i+(-t)*z i)^4) =
        2*C + 12*t^2*M + 2*t^4*D := by
    rw [←sum_add_distrib]
    calc
      _ = ∑ i, (2*y i^4 + (12*t^2)*(y i^2*z i^2) + (2*t^4)*z i^4) := by
        apply sum_congr rfl; intro i _; ring
      _ = _ := by simp [sum_add_distrib, ←mul_sum,C,M,D]
  have small (t : ℝ) (ht : 0 < t) :
      3*M ≤ C*B + t^2*((C*B^2-D)/2) := by
    have hh := add_le_add (h t) (h (-t))
    rw [even4, norm2, norm2] at hh
    change _ ≤ C*_ + C*_ at hh
    apply le_of_mul_le_mul_left (a := 4*t^2) _ (by positivity)
    nlinarith only [hh]
  have lim : Tendsto (fun t : ℝ => C*B + t^2*((C*B^2-D)/2)) (𝓝[>] 0) (𝓝 (C*B)) := by
    have hc : Continuous (fun t : ℝ => C*B + t^2*((C*B^2-D)/2)) := by fun_prop
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  exact ge_of_tendsto lim (Filter.mem_of_superset self_mem_nhdsWithin fun t ht => small t ht)
end MO506044

namespace OMA.R_mo_506044_R1

open OMA.S_mo_506044
open Finset

private theorem finish {v k : ℕ} (A : Finset (Fin v)) (α β : ℝ)
    (hp : 0 < moment k 2 (twoClass A α β))
    (hub : ∀ w : Finset (Fin v) → ℝ,
      moment k 4 w ≤ (moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2) *
        (moment k 2 w) ^ 2) :
    IsLeast (admissible v k) (moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2) :=
  ⟨hub, fun _ hc => (div_le_iff₀ (sq_pos_of_pos hp)).mpr (hc (twoClass A α β))⟩

/-- All boundary sizes admit an array supported on a single k-subset. -/
def H1 : Prop := ∀ v k : ℕ, 2 ≤ k → k ≤ v → (k = 2 ∨ v ≤ k + 2) →
  ∃ (A : Finset (Fin v)) (α β : ℝ),
    0 < moment k 2 (twoClass A α β) ∧
    moment k 4 (twoClass A α β) = (moment k 2 (twoClass A α β)) ^ 2

/-- The first interior slice has sharp constant 71/124, attained by a
three-vertex class. -/
def H2 : Prop :=
  (∀ v k : ℕ, 3 ≤ k → k + 3 ≤ v →
    (if v = 6 then (71/124 : ℝ) else 13/25) ∈ admissible v k) ∧
  ∃ (A : Finset (Fin 6)) (α β : ℝ), 0 < moment 3 2 (twoClass A α β) ∧
    moment 3 4 (twoClass A α β) = (71/124 : ℝ) * (moment 3 2 (twoClass A α β)) ^ 2

/-- The remaining test has one cubic stationarity equation per unordered
pair: its two sums run only over k-sets containing that pair. -/
def H3 : Prop := ∀ v k : ℕ, 3 ≤ k → k + 3 ≤ v → (v, k) ≠ (6, 3) →
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  ∀ w : Finset (Fin v) → ℝ, moment k 2 w = 1 → moment k 4 w ≤ 13/25 →
    (∀ e : Finset (Fin v), e.card = 2 →
      (∑ W : S, if e ⊆ W.val then (F w W)^3 else 0) =
        moment k 4 w * ∑ W : S, if e ⊆ W.val then F w W else 0) →
    (∀ z : Finset (Fin v) → ℝ,
      (∑ W : S, F w W * F z W) = 0 →
      3 * (∑ W : S, (F w W)^2 * (F z W)^2) ≤
        moment k 4 w * moment k 2 z) →
    ∃ (A : Finset (Fin v)) (α β : ℝ), 0 < moment k 2 (twoClass A α β) ∧
      moment k 4 w ≤ moment k 4 (twoClass A α β) / (moment k 2 (twoClass A α β)) ^ 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_506044.main := by
  classical
  intro bdy six crit v k hk hv
  let S := ↥((univ : Finset (Finset (Fin v))).filter (fun W => W.card = k))
  let F (a : Finset (Fin v) → ℝ) (W : S) := ∑ e ∈ W.val.powersetCard 2, a e
  let I : (Finset (Fin v) → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := F
      map_add' := by intro a b; ext; simp [F, sum_add_distrib]
      map_smul' := by intro r a; ext; simp [F, Finset.mul_sum] }
  have sets : (univ : Finset (Finset (Fin v))).filter (fun W => W.card = k) =
      (univ : Finset (Fin v)).powersetCard k := by ext; simp
  have moment_eq (p : ℕ) (w : Finset (Fin v) → ℝ) :
      moment k p w = ∑ W : S, (F w W)^p := by
    unfold moment
    rw [← sets]
    exact (Finset.sum_attach _ _).symm
  have range_nonzero : ∃ y ∈ LinearMap.range I, y ≠ 0 := by
    obtain ⟨W, -, hW⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin v))) (n := k)
      (by simpa using hv)
    let X : S := ⟨W, by simp [hW]⟩
    refine ⟨I (fun _ => 1), ⟨_, rfl⟩, ?_⟩
    intro eq
    have he := congrFun eq X
    have hp : 0 < Nat.choose W.card 2 := Nat.choose_pos (hW ▸ hk)
    change (∑ e ∈ W.powersetCard 2, (1:ℝ)) = 0 at he
    simp [Nat.ne_of_gt hp] at he
  have moment_four_le (w : Finset (Fin v) → ℝ) : moment k 4 w ≤ (moment k 2 w)^2 := by
    rw [moment_eq, moment_eq]
    simpa only [← pow_mul, Nat.reduceMul] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := univ) (f := fun W : S => (F w W)^2)
        (fun i _ => sq_nonneg _))
  by_cases hb : k = 2 ∨ v ≤ k + 2
  · obtain ⟨A, α, β, hp, he⟩ := bdy v k hk hv hb
    refine ⟨A, α, β, hp, finish A α β hp ?_⟩
    intro w
    rw [he, div_self (ne_of_gt (sq_pos_of_pos hp)), one_mul]
    exact moment_four_le w
  by_cases small : (v,k) = (6,3)
  · have hv6 : v = 6 := congrArg Prod.fst small
    have hk3 : k = 3 := congrArg Prod.snd small
    subst v; subst k
    obtain ⟨hc,A,α,β,hp,he⟩ := six
    refine ⟨A,α,β,hp,finish A α β hp ?_⟩
    intro w
    rw [he, mul_div_cancel_right₀ _ (sq_pos_of_pos hp).ne']
    simpa using (hc 6 3 (by decide) (by decide) w)
  obtain ⟨y, ⟨w, rfl⟩, hy, hmax, hstation⟩ := QuarticVariation.exists_optimizer _ range_nonzero
  have norm : moment k 2 w = 1 := (moment_eq 2 w).trans hy
  obtain ⟨A, α, β, hp, hbound⟩ := crit v k (by omega) (by omega) small w norm (by
    have hn : v ≠ 6 := by
      intro h
      have hk3 : k = 3 := by omega
      exact small (Prod.ext h hk3)
    have hc := six.1 v k (by omega) (by omega) w
    simpa [hn, norm] using hc) (by
    intro e he
    let z (f : Finset (Fin v)) : ℝ := if f = e then 1 else 0
    have hz (W : S) : I z W = if e ⊆ W.val then 1 else 0 := by
      change (∑ f ∈ W.val.powersetCard 2, if f = e then (1:ℝ) else 0) = _
      simp [he]
    have H := hstation (I z) ⟨z,rfl⟩
    simp_rw [hz] at H
    simpa only [← ite_mul, mul_ite, mul_one, mul_zero, moment_eq, I,
      LinearMap.coe_mk, AddHom.coe_mk] using H) (by
    intro z hz
    rw [moment_eq, moment_eq]
    apply MO506044.quarticSecond (F w) (F z) hy hz
    intro t
    have hm := hmax (I w + t • I z) ((LinearMap.range I).add_mem ⟨w,rfl⟩
      ((LinearMap.range I).smul_mem t ⟨z,rfl⟩))
    exact hm)
  refine ⟨A, α, β, hp, finish A α β hp ?_⟩
  intro a
  exact (show moment k 4 a ≤ moment k 4 w * (moment k 2 a)^2 by
    rw [moment_eq, moment_eq, moment_eq]
    exact hmax (I a) ⟨a,rfl⟩).trans
    (mul_le_mul_of_nonneg_right hbound (sq_nonneg _))

end OMA.R_mo_506044_R1
