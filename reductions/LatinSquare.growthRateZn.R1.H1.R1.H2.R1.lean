import OMAReductions.R_LatinSquare_growthRateZn_R1_H1_R1
import Mathlib

/-!
# Balanced sparse and medium characters for the minor arcs

For the unnormalized permutation Fourier transform on a cyclic group, translation of the range
annihilates every character whose coordinates have nonzero sum. Parseval and invariance under
permuting coordinates give a finite bound on any union or subset of large frequency orbits.
Their normalized cubic contribution has norm at most 1/n. The remaining two estimates concern
balanced, small-orbit characters, divided at one percent defect from a constant.

The Parseval and orbit argument follows Section 2 of Eberhard, Manners and Mrazović,
*Additive triples of bijections, or the toroidal semiqueens problem*.
https://arxiv.org/abs/1510.05987
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

theorem castFinEquiv {n : ℕ} [NeZero n] (i : Fin n) :
    (i.val:ZMod n) = ZMod.finEquiv n i := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact ZMod.natCast_zmod_val (n := n+1) i

theorem characterFormula {n : ℕ} [NeZero n] (a : ZMod n) : ZMod.stdAddChar a =
    Complex.exp (2*Real.pi*Complex.I*(a.val:ℂ)/(n:ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

set_option maxHeartbeats 1600000 in
/-- The nonzero-sum frequencies vanish. For any collection of the remaining frequencies whose
coordinate orbits satisfy the stated threshold, Parseval bounds the normalized cubic sum. -/
theorem spectralEstimates (n : ℕ) [NeZero n] :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i * ((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    (∀ r : Fin n → ZMod n, (∑ i, r i) ≠ 0 → F r = 0) ∧
    (∀ s : Finset (Fin n → ZMod n), (∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(orbit r).card) →
      ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ)) := by
  classical
  let phase (r v : Fin n → ZMod n) : ℂ := ∏ i, ZMod.stdAddChar (r i*v i)
  let coefficient (r : Fin n → ZMod n) : ℂ :=
    ∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))
  let frequencyOrbit (r : Fin n → ZMod n) : Finset (Fin n → ZMod n) :=
    univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
  have phaseSub (r v w : Fin n → ZMod n) :
      phase r v * starRingEnd ℂ (phase r w) = phase r (fun i => v i-w i) := by
    unfold phase
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    change ZMod.stdAddChar (r i*v i)*starRingEnd ℂ (ZMod.stdAddChar (r i*w i)) = ZMod.stdAddChar (r i*(v i-w i))
    rw [sub_eq_add_neg, mul_add, mul_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
  have phaseOrthogonal (v : Fin n → ZMod n) :
      (∑ r : Fin n → ZMod n, phase r v) = if ∀ i, v i=0 then (n:ℂ)^n else 0 := by
    unfold phase
    rw [← Fintype.prod_sum (fun i x => ZMod.stdAddChar (x*v i))]
    have scalar (d : ZMod n) : (∑ a : ZMod n, ZMod.stdAddChar (a*d)) = if d=0 then (n:ℂ) else 0 := by
      by_cases h : d = 0
      · simp [h, ZMod.card]
      · rw [if_neg h]
        simpa only [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
    simp_rw [scalar]
    split_ifs with hv
    · simp [hv]
    · push Not at hv
      obtain ⟨i,hi⟩ := hv
      exact Finset.prod_eq_zero (mem_univ i) (if_neg hi)
  have permutationParseval :
      (∑ r : Fin n → ZMod n, ‖coefficient r‖^2) = (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    let V (π : Equiv.Perm (Fin n)) (i : Fin n) : ZMod n := (π i).val
    have hterm (r : Fin n → ZMod n) : coefficient r * starRingEnd ℂ (coefficient r) =
        ∑ t : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), phase r (fun i => V t.1 i - V t.2 i) := by
      change (∑ π, phase r (V π)) * starRingEnd ℂ (∑ π, phase r (V π)) = _
      rw [map_sum, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ => phaseSub r (V π) (V τ)
    have equal (π τ : Equiv.Perm (Fin n)) : (∀ i, V π i-V τ i = 0) ↔ π=τ := by
      constructor
      · intro hh
        ext i
        have val := congrArg ZMod.val (sub_eq_zero.mp (hh i))
        simpa only [V, ZMod.val_natCast_of_lt (π i).isLt, ZMod.val_natCast_of_lt (τ i).isLt] using val
      · rintro rfl i
        simp
    have hc : (∑ r : Fin n → ZMod n, coefficient r*starRingEnd ℂ (coefficient r)) = (n:ℂ)^n*(n.factorial:ℂ) := by
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [phaseOrthogonal, equal]
      rw [Fintype.sum_prod_type]
      simp [Fintype.card_perm, mul_comm]
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hc
    exact_mod_cast hc
  have coefficientReindex (r : Fin n → ZMod n) (σ : Equiv.Perm (Fin n)) :
      coefficient (r ∘ σ) = coefficient r := by
    classical
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => σ.symm.trans π
      invFun := fun π => σ.trans π
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    unfold coefficient
    rw [← e.sum_comp (fun π : Equiv.Perm (Fin n) => phase r (fun i => ((π i).val:ZMod n)))]
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold phase
    rw [← Equiv.prod_comp σ (fun j => ZMod.stdAddChar (r j * (((e π) j).val : ZMod n)))]
    simp [e]
  have orbitSquareBound (r : Fin n → ZMod n) :
      ((frequencyOrbit r).card:ℝ)*‖coefficient r‖^2 ≤ (n:ℝ)^n*(n.factorial:ℝ) := by
    classical
    have eq (s) (hs : s ∈ frequencyOrbit r) : coefficient s = coefficient r := by
      obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hs
      exact coefficientReindex r σ
    calc
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient r‖^2 := by simp
      _ = ∑ s ∈ frequencyOrbit r, ‖coefficient s‖^2 := Finset.sum_congr rfl (fun s hs => by rw [eq s hs])
      _ ≤ ∑ s : Fin n → ZMod n, ‖coefficient s‖^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => by positivity)
      _ = _ := permutationParseval
  have highCoefficient (r : Fin n → ZMod n)
      (h : (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      ‖coefficient r‖ ≤ (n.factorial:ℝ)^2/(n:ℝ)^n := by
    let N := (n:ℝ)^n
    let A := (n.factorial:ℝ)
    let V := ((frequencyOrbit r).card:ℝ)
    have n0 : n ≠ 0 := NeZero.ne n
    have Npos : 0 < N := by dsimp [N]; positivity
    have Apos : 0 < A := by dsimp [A]; positivity
    have hv : N^3 ≤ A^3*V := by dsimp [N,A,V]; exact_mod_cast h
    have ob : V*‖coefficient r‖^2 ≤ N*A := orbitSquareBound r
    have hs : (N*‖coefficient r‖)^2 ≤ (A^2)^2 := by
      apply (mul_le_mul_iff_right₀ Npos).mp
      calc
        N*(N*‖coefficient r‖)^2 = N^3*‖coefficient r‖^2 := by ring
        _ ≤ (A^3*V)*‖coefficient r‖^2 := mul_le_mul_of_nonneg_right hv (by positivity)
        _ = A^3*(V*‖coefficient r‖^2) := by ring
        _ ≤ A^3*(N*A) := mul_le_mul_of_nonneg_left ob (by positivity)
        _ = N*(A^2)^2 := by ring
    have ht := (sq_le_sq₀ (mul_nonneg Npos.le (norm_nonneg _)) (sq_nonneg A)).mp hs
    exact (le_div_iff₀ Npos).mpr (by rwa [mul_comm])
  have highThirdMoment (s : Finset (Fin n → ZMod n))
      (h : ∀ r ∈ s, (n^n)^3 ≤ n.factorial^3*(frequencyOrbit r).card) :
      ‖(∑ r ∈ s, coefficient r^2*starRingEnd ℂ (coefficient r))/
        ((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ) := by
    classical
    let A := (n.factorial:ℝ)
    let N := (n:ℝ)^n
    have n0 : n ≠ 0 := NeZero.ne n
    have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n0
    have Apos : 0 < A := by dsimp [A]; positivity
    have Npos : 0 < N := by dsimp [N]; positivity
    have ob : (∑ r ∈ s, ‖coefficient r‖^2) ≤ N*A := by
      rw [← permutationParseval]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => by positivity)
    have lim : ‖∑ r ∈ s, coefficient r^2*starRingEnd ℂ (coefficient r)‖ ≤ A^3 := calc
      _ ≤ ∑ r ∈ s, ‖coefficient r^2*starRingEnd ℂ (coefficient r)‖ := norm_sum_le _ _
      _ = ∑ r ∈ s, ‖coefficient r‖^2*‖coefficient r‖ := by simp
      _ ≤ ∑ r ∈ s, ‖coefficient r‖^2*(A^2/N) := Finset.sum_le_sum
        (fun r hr => mul_le_mul_of_nonneg_left (highCoefficient r (h r hr)) (sq_nonneg _))
      _ = (∑ r ∈ s, ‖coefficient r‖^2)*(A^2/N) := (Finset.sum_mul ..).symm
      _ ≤ (N*A)*(A^2/N) := mul_le_mul_of_nonneg_right ob (by positivity)
      _ = _ := by field_simp [Npos.ne']
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc
      _ ≤ A^3/((n:ℝ)*A^3) := div_le_div_of_nonneg_right lim (by positivity)
      _ = 1/(n:ℝ) := by field_simp [np.ne',Apos.ne']
  have zeroOffBalanced (r : Fin n → ZMod n) (h : ∑ i, r i ≠ 0) :
      coefficient r = 0 := by
    classical
    let T := Equiv.addRight (1:Fin n)
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
      toFun := fun π => π.trans T
      invFun := fun π => π.trans T.symm
      left_inv := fun π => by ext i; simp
      right_inv := fun π => by ext i; simp }
    have hc (s : Finset (Fin n)) : ZMod.stdAddChar (∑ i ∈ s, r i) = ∏ i ∈ s, ZMod.stdAddChar (r i) := by
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]
    have shifted (π : Equiv.Perm (Fin n)) :
        phase r (fun i => (((e π) i).val:ZMod n)) =
        phase r (fun i => ((π i).val:ZMod n)) * ZMod.stdAddChar (∑ i, r i) := by
      unfold phase
      rw [hc, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only
      have eq : (((e π) i).val : ZMod n) = ((π i).val:ZMod n) + 1 := by
        rw [castFinEquiv, castFinEquiv]
        change ZMod.finEquiv n (π i+1) = ZMod.finEquiv n (π i)+1
        rw [map_add, map_one]
      rw [eq, mul_add, mul_one, AddChar.map_add_eq_mul]
    have inv : coefficient r = coefficient r * ZMod.stdAddChar (∑ i, r i) := by
      unfold coefficient
      calc
        (∑ π : Equiv.Perm (Fin n), phase r (fun i => ((π i).val:ZMod n))) =
            ∑ π : Equiv.Perm (Fin n), phase r (fun i => (((e π) i).val:ZMod n)) :=
          (e.sum_comp (fun π => phase r (fun i => ((π i).val:ZMod n)))).symm
        _ = _ := by simp_rw [shifted]; rw [Finset.sum_mul]
    have hn : ZMod.stdAddChar (∑ i, r i) ≠ 1 := by
      intro hh
      exact h (ZMod.injective_stdAddChar (hh.trans (ZMod.stdAddChar (N := n)).map_zero_eq_one.symm))
    have hz : coefficient r*(ZMod.stdAddChar (∑ i, r i)-1) = 0 := by linear_combination -inv
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)
  exact ⟨zeroOffBalanced, highThirdMoment⟩

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

open Finset Filter
open scoped BigOperators Topology Classical

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

theorem filterClassical {ι : Type*} (s : Finset ι) (p : ι → Prop) [d : DecidablePred p] :
    s.filter p = @Finset.filter ι p (fun _ => Classical.propDecidable _) s :=
  @Finset.filter_congr_decidable ι s p d (fun _ => Classical.propDecidable _)

theorem partitionThird {ι : Type*} [Fintype ι] (M B G S : ι → Prop)
    (w : ι → ℂ) (hz : ∀ i, ¬B i → w i=0) :
    (∑ i ∈ univ.filter M, w i) = (∑ i ∈ univ.filter (fun i => M i ∧ G i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ S i), w i) +
      (∑ i ∈ univ.filter (fun i => M i ∧ B i ∧ ¬G i ∧ ¬S i), w i) := by
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hm : M i <;> by_cases hb : B i <;> by_cases hg : G i <;> by_cases hs : S i <;>
    simp [hm,hb,hg,hs,hz]

theorem normMass {ι : Type*} (n : ℕ) (F : ι → ℂ) (s : Finset ι) :
    ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      (∑ r ∈ s, ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum (fun r _ => by simp [pow_succ])

set_option maxHeartbeats 600000 in
theorem splitEstimate {ι : Type*} [Fintype ι] (n : ℕ) (M B G S : ι → Prop) (F : ι → ℂ)
    (balanced : ∀ r, ¬B r → F r = 0)
    (high : ∀ s : Finset ι, (∀ r ∈ s, G r) →
      ‖(∑ r ∈ s, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤ 1/(n:ℝ)) :
    ‖(∑ r ∈ univ.filter M, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  let w := fun r => F r^2*starRingEnd ℂ (F r)
  have hw : ∀ r, ¬B r → w r=0 := fun r hr => by
    have hf : F r=0 := balanced r hr
    simp [w,hf]
  rw [partitionThird M B G S w hw, add_div, add_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ (normMass n F (univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r))))
  refine (norm_add_le _ _).trans (add_le_add ?_ (normMass n F (univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r))))
  exact high (univ.filter (fun r => M r ∧ G r)) (fun r hr => (Finset.mem_filter.mp hr).2.2)

set_option maxHeartbeats 1200000 in
theorem pointwiseSplit (n : ℕ) [NeZero n] (M S : (Fin n → ZMod n) → Prop) :
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let G (r : Fin n → ZMod n) := (n^n)^3 ≤ n.factorial^3*(orbit r).card
    let B (r : Fin n → ZMod n) := (∑ i, r i)=0
    ‖(∑ r ∈ univ.filter M, F r^2*starRingEnd ℂ (F r))/((n:ℂ)*(n.factorial:ℂ)^3)‖ ≤
      1/(n:ℝ) + (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) +
        (∑ r ∈ univ.filter (fun r => M r ∧ B r ∧ ¬G r ∧ ¬S r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3) := by
  intro F orbit G B
  obtain ⟨balanced, high⟩ := spectralEstimates n
  simpa only [filterClassical] using (splitEstimate n M B G S F balanced high)

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates

open Finset Filter OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1.Estimates
open scoped BigOperators Topology Classical

namespace OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1

/-- The absolute cubic mass of balanced characters between logarithmic defect and one percent defect,
after deleting the large permutation orbits. -/
def H1 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

/-- The absolute cubic mass of balanced characters separated from every constant by more than
one percent of the coordinates, after deleting the large permutation orbits. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ =>
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)) atTop (𝓝 0)

section Proof

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2 := by
  intro ha hb
  let mass (k : ℕ) (sparse : Bool) :=
    let n : ℕ := 2*k+1
    let F : (Fin n → ZMod n) → ℂ := fun r =>
      ∑ π : Equiv.Perm (Fin n), ∏ i, ZMod.stdAddChar (r i*((π i).val:ZMod n))
    let orbit (r : Fin n → ZMod n) := univ.image fun σ : Equiv.Perm (Fin n) => r ∘ σ
    let minor (r : Fin n → ZMod n) := ¬ ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 n
    let near (r : Fin n → ZMod n) := ∃ c : ZMod n, (univ.filter (fun i => r i ≠ c)).card ≤ n/100
    (∑ r ∈ univ.filter (fun r => minor r ∧ (∑ i, r i) = 0 ∧
      ¬ ((n^n)^3 ≤ n.factorial^3*(orbit r).card) ∧ if sparse then near r else ¬ near r), ‖F r‖^3)/((n:ℝ)*(n.factorial:ℝ)^3)
  change Tendsto (fun k => mass k true) atTop (𝓝 0) at ha
  change Tendsto (fun k => mass k false) atTop (𝓝 0) at hb
  have oddTop : Tendsto (fun k : ℕ => 2*k+1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with k hk using (by omega)
  have castTop : Tendsto (fun k : ℕ => ((2*k+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp oddTop
  have invn : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop castTop
  have lim : Tendsto (fun k : ℕ => 1/((2*k+1 : ℕ):ℝ)+mass k true+mass k false) atTop (𝓝 0) := by
    simpa only [add_zero] using (invn.add ha).add hb
  unfold OMA.R_LatinSquare_growthRateZn_R1_H1_R1.H2
  refine squeeze_zero_norm (fun k => ?_) lim
  dsimp only
  simp_rw [← characterFormula]
  simpa [mass, filterClassical] using (pointwiseSplit (2*k+1)
    (fun r => ¬ ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ Nat.log 2 (2*k+1))
    (fun r => ∃ c : ZMod (2*k+1), (univ.filter (fun i => r i ≠ c)).card ≤ (2*k+1)/100))

end Proof

end OMA.R_LatinSquare_growthRateZn_R1_H1_R1_H2_R1
