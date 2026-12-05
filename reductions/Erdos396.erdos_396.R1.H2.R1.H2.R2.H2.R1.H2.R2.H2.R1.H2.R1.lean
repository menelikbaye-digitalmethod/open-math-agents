import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the two smoothness cutoffs by adjoining one prime at a time. The reciprocal-prime bound and a sparse polynomial family absorb a subpolynomial sum of local counting errors. -/

/- A finite discrete Grönwall estimate with a cumulative additive error. -/

namespace SmoothWindowTransfer

open Finset

/-- Each increment from k to k+1 spends a multiplicative rate and an
additive error. Only the increments before the endpoint are required. -/
theorem discrete_gronwall (Y : ℕ) (f r e : ℕ → ℝ)
    (hf : ∀ k, 0 ≤ f k) (hr : ∀ k, 0 ≤ r k) (he : ∀ k, 0 ≤ e k)
    (step : ∀ k < Y, f (k+1) ≤ (1+r (k+1))*f k + e (k+1)) :
    f Y ≤ Real.exp (∑ i ∈ Icc 1 Y, r i) * (f 0 + ∑ i ∈ Icc 1 Y, e i) := by
  have bound : ∀ k ≤ Y,
      f k ≤ Real.exp (∑ i ∈ Icc 1 k, r i) * (f 0 + ∑ i ∈ Icc 1 k, e i) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro within
      have prev := ih (by omega)
      have split : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
        ext i
        simp only [mem_Icc,mem_insert]
        omega
      have fresh : k+1 ∉ Icc 1 k := by simp
      have rate : 1+r (k+1) ≤ Real.exp (r (k+1)) := by
        simpa only [add_comm] using Real.add_one_le_exp (r (k+1))
      have charge := (mul_le_mul_of_nonneg_right rate (hf k)).trans
        (mul_le_mul_of_nonneg_left prev (Real.exp_pos _).le)
      have running : 0 ≤ ∑ i ∈ Icc 1 k, r i := sum_nonneg (fun i _ => hr i)
      have scale := Real.one_le_exp (add_nonneg (hr (k+1)) running)
      have error := mul_le_mul_of_nonneg_right scale (he (k+1))
      rw [one_mul,Real.exp_add] at error
      rw [split,sum_insert fresh,sum_insert fresh,Real.exp_add]
      exact (step k (by omega)).trans ((add_le_add charge error).trans_eq (by ring))
  exact bound Y (le_refl _)

end SmoothWindowTransfer

/- A one-prime step for windows defined by a prime cutoff. -/

namespace Smooth18Transfer

open Finset

/-- A window newly admitted at k+1 is hit by that prime. -/
theorem increment (I : Finset ℕ) (hit : ℕ → ℕ → Prop) (S : ℕ → Prop) (k : ℕ) : by
    classical
    let W (j : ℕ) := I.filter (fun m => ∀ p : ℕ, p.Prime → hit p m → S p ∨ p≤j)
    exact (W (k+1)).card ≤ (W k).card +
      (if (k+1).Prime ∧ ¬S (k+1) then ((W (k+1)).filter (hit (k+1))).card else 0) := by
  classical
  let W (j : ℕ) := I.filter (fun m => ∀ p : ℕ, p.Prime → hit p m → S p ∨ p≤j)
  change (W (k+1)).card ≤ (W k).card +
    (if (k+1).Prime ∧ ¬S (k+1) then ((W (k+1)).filter (hit (k+1))).card else 0)
  have necessary {m : ℕ} (current : m ∈ W (k+1)) (previous : m ∉ W k) :
      ((k+1).Prime ∧ ¬S (k+1)) ∧ hit (k+1) m := by
    obtain ⟨inside,cutoff⟩ := mem_filter.mp current
    by_contra bad
    apply previous
    refine mem_filter.mpr ⟨inside, ?_⟩
    intro p prime h
    rcases cutoff p prime h with permanent | next
    · exact Or.inl permanent
    by_cases equal : p=k+1
    · subst p
      by_cases permanent : S (k+1)
      · exact Or.inl permanent
      exact (bad ⟨⟨prime,permanent⟩,h⟩).elim
    · exact Or.inr (by omega)
  by_cases active : (k+1).Prime ∧ ¬S (k+1)
  · rw [if_pos active]
    apply le_trans _ (card_union_le (W k) ((W (k+1)).filter (hit (k+1))))
    apply card_le_card
    intro m hm
    by_cases old : m∈W k
    · exact mem_union_left _ old
    · exact mem_union_right _ (mem_filter.mpr ⟨hm,(necessary hm old).2⟩)
  · rw [if_neg active,add_zero]
    apply card_le_card
    intro m hm
    by_contra old
    exact active (necessary hm old).1

end Smooth18Transfer

namespace Smooth18Endpoint

open scoped Classical

/-- The two adjacent nine-term filters impose the cutoff on precisely the
primes that divide at least one of their eighteen entries. -/
theorem window_eq (I : Finset ℕ) (cut : ℕ → Prop) :
    ((I.filter (fun m => ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m-i → cut p)).filter
      (fun m => ∀ i < 9, ∀ p : ℕ, p.Prime → p ∣ m+9-i → cut p)) =
      I.filter (fun m => ∀ p : ℕ, p.Prime →
        ((∃ i < 9, p ∣ m-i) ∨ (∃ i < 9, p ∣ m+9-i)) → cut p) := by
  ext m
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨hm, left⟩, right⟩
    refine ⟨hm, ?_⟩
    intro p hp hit
    obtain ⟨i, hi, hd⟩ | ⟨i, hi, hd⟩ := hit
    · exact left i hi p hp hd
    · exact right i hi p hp hd
  · rintro ⟨hm, both⟩
    exact ⟨⟨hm, fun i hi p hp hd => both p hp (Or.inl ⟨i, hi, hd⟩)⟩,
      fun i hi p hp hd => both p hp (Or.inr ⟨i, hi, hd⟩)⟩

theorem strict_implies_weak {p Y : ℕ} (hp : p.Prime) (h : 2*p^3 ≤ Y) : p ≤ Y :=
  (show p ≤ p^3 by simpa only [Nat.pow_one] using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 3)).trans
    ((Nat.le_mul_of_pos_left (p^3) (by decide : 0 < 2)).trans h)

end Smooth18Endpoint

/- A reciprocal bound for primes between the two smoothness cutoffs. -/

namespace Smooth18Band

open Finset

private theorem few {Y n : ℕ} (hn : 0 < n) (hnY : n ≤ Y) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ p ∣ n ∧ Y < 2*p^3) : T.card ≤ 3 := by
  by_contra h
  have four : 4 ≤ T.card := by omega
  have ne : T.Nonempty := card_pos.mp (by omega)
  let m := T.min' ne
  have hm := hT m (T.min'_mem ne)
  have sub : T ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hT p hp).1, (hT p hp).2.1, hn.ne'⟩
  have divides : (∏ p ∈ T, p) ∣ n :=
    (prod_dvd_prod_of_subset T n.primeFactors id sub).trans (Nat.prod_primeFactors_dvd n)
  have low : 2*m^3 ≤ ∏ p ∈ T, p :=
    calc
      2*m^3 ≤ m*m^3 := Nat.mul_le_mul_right _ hm.1.two_le
      _ = m^4 := by ring
      _ ≤ m^T.card := Nat.pow_le_pow_right hm.1.pos four
      _ ≤ _ := pow_card_le_prod T id m fun p hp => T.min'_le p hp
  exact (not_lt_of_ge hnY) (hm.2.2.trans_le (low.trans (Nat.le_of_dvd hn divides)))

/-- Every integer up to Y can contain at most three distinct primes above the cubic cutoff. -/
theorem harmonic_six (Y : ℕ) (hY : 2 ≤ Y) :
    ∑ p ∈ (Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ Y < 2*p^3), (1:ℝ)/p ≤ 6 := by
  let P := (Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ Y < 2*p^3)
  let N := Ioc 0 Y
  have few' (n : ℕ) (hn : n ∈ N) : (P.filter (fun p => p ∣ n)).card ≤ 3 := by
    apply few (mem_Ioc.mp hn).1 (mem_Ioc.mp hn).2
    intro p hp
    have m := mem_filter.mp hp
    have k := (mem_filter.mp m.1).2
    exact ⟨k.1,m.2,k.2⟩
  have dbl := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun p n : ℕ => p ∣ n) (s:=P) (t:=N)
  have count : ∑ p ∈ P, Y/p ≤ 3*Y := by
    calc
      _ = ∑ n ∈ N, (P.filter (fun p => p ∣ n)).card := by
        simpa only [bipartiteAbove,bipartiteBelow,N,Nat.Ioc_filter_dvd_card_eq_div] using dbl
      _ ≤ ∑ n ∈ N, 3 := sum_le_sum few'
      _ = _ := by simp [N, Nat.mul_comm]
  have each (p : ℕ) (hp : p ∈ P) : (Y:ℝ)/p ≤ 2*↑(Y/p) := by
    have bounds := mem_Icc.mp (mem_filter.mp hp).1
    have ppos : 0 < p := bounds.1
    have positive : 0 < (p:ℝ) := by exact_mod_cast ppos
    have qpos : 1 ≤ Y/p := Nat.div_pos bounds.2 ppos
    have lp : p ≤ p*(Y/p) := by simpa using Nat.mul_le_mul_left p qpos
    have q := Nat.mod_add_div Y p
    have r := Nat.mod_lt Y ppos
    have h : Y ≤ 2*(Y/p)*p := by nlinarith only [q,r,lp]
    apply (div_le_iff₀ positive).mpr
    exact_mod_cast h
  have sumle : ∑ p ∈ P, (Y:ℝ)/p ≤ (2:ℝ)*↑(∑ p ∈ P,Y/p) := by
    rw [Nat.cast_sum,mul_sum]
    exact sum_le_sum each
  have scaled : (Y:ℝ) * (∑ p ∈ P, (1:ℝ)/p) ≤ (Y:ℝ)*6 := by
    calc
      _ = ∑ p ∈ P, (Y:ℝ)/p := by simp [mul_sum,div_eq_mul_inv]
      _ ≤ _ := sumle
      _ ≤ 2 * ((3*Y:ℕ):ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 count
      _ = _ := by push_cast; ring
  have ypositive : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  exact (mul_le_mul_iff_right₀ ypositive).mp scaled
end Smooth18Band

namespace Smooth18Comparison

open Finset

/-- The increase when a prime is admitted costs a reciprocal-prime factor and an additive error. -/
theorem weighted_bound (Y C : ℕ) (budget : ℕ) (I : Finset ℕ) (hit : ℕ → ℕ → Prop)
    (permanent : ℕ → Prop) : by
  classical
  exact
    let W (k : ℕ) := I.filter (fun m => ∀ p : ℕ, p.Prime → hit p m → permanent p ∨ p ≤ k)
    let B := (Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ ¬permanent p)
    (∑ p ∈ B, (1:ℝ)/p) ≤ 6 →
    (∑ p ∈ B, max 0 (((W p).filter (hit p)).card -
      (C:ℝ)/p * (W (p-1)).card)) ≤ (budget : ℝ) →
    ((W Y).card : ℝ) ≤ Real.exp ((C:ℝ)*6) * ((W 0).card + (budget : ℝ)) := by
  classical
  intro W B mass errorBudget
  let f (k : ℕ) : ℝ := (W k).card
  let r (p : ℕ) : ℝ := if p∈B then (C:ℝ)/p else 0
  let err (p : ℕ) : ℝ := if p∈B then
    max 0 (((W p).filter (hit p)).card - (C:ℝ)/p*(W (p-1)).card) else 0
  have hf (k : ℕ) : 0 ≤ f k := Nat.cast_nonneg _
  have hr (k : ℕ) : 0 ≤ r k := by unfold r; split <;> positivity
  have he (k : ℕ) : 0 ≤ err k := by unfold err; split <;> first | exact le_max_left .. | rfl
  have step (k : ℕ) (hk : k<Y) : f (k+1) ≤ (1+r (k+1))* f k + err (k+1) := by
    have inc := Smooth18Transfer.increment I hit permanent k
    change (W (k+1)).card ≤ (W k).card + (if (k+1).Prime ∧ ¬permanent (k+1)
      then ((W (k+1)).filter (hit (k+1))).card else 0) at inc
    by_cases b : k+1∈B
    · have bp := (mem_filter.mp b).2
      rw [if_pos bp] at inc
      have realInc : ((W (k+1)).card:ℝ) ≤ (W k).card + (((W (k+1)).filter (hit (k+1))).card:ℝ) := by
        exact_mod_cast inc
      have eb := le_max_right (0:ℝ) ((((W (k+1)).filter (hit (k+1))).card:ℝ) -
        (C:ℝ)/(k+1:ℕ)*(W k).card)
      dsimp only [f,r,err]
      simp only [if_pos b,Nat.add_sub_cancel]
      linarith
    · have bp : ¬((k+1).Prime ∧ ¬permanent (k+1)) :=
        fun h => b (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩)
      rw [if_neg bp,Nat.add_zero] at inc
      dsimp only [f,r,err]
      simp only [if_neg b,add_zero,one_mul]
      exact_mod_cast inc
  have restricted (g : ℕ → ℝ) :
      (∑ j ∈ Icc 1 Y, if j∈B then g j else 0) = ∑ j ∈ B, g j := by
    rw [←Finset.sum_filter]
    congr 1
    ext j
    simp [B,and_assoc]
    tauto
  have rates : (∑ j ∈ Icc 1 Y, r j) ≤ (C:ℝ)*6 := calc
    _ = ∑ j ∈ B, (C:ℝ)/j := restricted _
    _ = (C:ℝ)*(∑ j ∈ B, (1:ℝ)/j) := by rw [Finset.mul_sum]; simp [div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg _)
  have errors : (∑ j ∈ Icc 1 Y, err j) ≤ (budget : ℝ) := (restricted _).trans_le errorBudget
  apply (SmoothWindowTransfer.discrete_gronwall Y f r err hf hr he step).trans
  exact mul_le_mul (Real.exp_le_exp.mpr rates) (add_le_add_right errors _)
    (add_nonneg (hf 0) (sum_nonneg (fun j _ => he j))) (Real.exp_pos _).le

end Smooth18Comparison

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

/-- Reciprocal-prime mass between the two cutoffs is uniformly bounded. -/
def H1 : Prop := ∀ Y : ℕ, 2 ≤ Y →
    (∑ p ∈ (Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ Y < 2*p^3), (1:ℝ)/p) ≤ 6

/-- The stricter cutoff already has polynomially many windows in every large cubic annulus. -/
def H2 : Prop := by
  classical
  exact ∃ G K : ℕ, 0<G ∧ 0<K ∧ ∀ Q Y : ℕ, K*(Q+1)^G ≤ Y^3 →
    let P (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → 2*p^3 ≤ Y
    Q ≤ (((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∀ i < 9, P (m-i))).filter
          (fun m => ∀ i < 9, P (m+9-i))).card

/-- The total one-prime excess above the reciprocal rate is bounded by a subpolynomial function. -/
def H3 : Prop := by
  classical
  exact ∃ (C : ℕ) (error : ℕ → ℕ),
    (∀ G K : ℕ, 0<G → ∃ J : ℕ, ∀ Y ≥ J, K*(error Y+1)^G ≤ Y^3) ∧
    ∃ J : ℕ, ∀ Y ≥ J,
    let I := Icc (Y^3+9) (2*Y^3-9)
    let hit (p m : ℕ) := (∃ i < 9, p ∣ m-i) ∨ (∃ i < 9, p ∣ m+9-i)
    let W (k : ℕ) := I.filter (fun m =>
      ∀ p : ℕ, p.Prime → hit p m → 2*p^3 ≤ Y ∨ p ≤ k)
    let B := (Icc 1 Y).filter (fun p : ℕ => p.Prime ∧ Y < 2*p^3)
    (∑ p ∈ B, max 0 ((((W p).filter (hit p)).card : ℝ) -
        (C:ℝ)/p*(W (p-1)).card)) ≤ (error Y : ℝ)

theorem prime_band : H1 := Smooth18Band.harmonic_six

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro harmonic growth switch
  obtain ⟨G,K,hG,_,hg⟩ := growth
  obtain ⟨C,error,subpower,J,hs⟩ := switch
  obtain ⟨J',hj'⟩ := subpower G K hG
  refine ⟨⌈2*Real.exp ((C:ℝ)*6)⌉₊,max 2 (max J J'),?_⟩
  intro Y hY
  have y₂ : 2≤Y := le_trans (Nat.le_max_left ..) hY
  have hj : J≤Y := (le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)).trans hY
  have hj₂ : J'≤Y := (le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)).trans hY
  let I := Icc (Y^3+9) (2*Y^3-9)
  let hit (p m : ℕ) := (∃ i < 9, p ∣ m-i) ∨ (∃ i < 9, p ∣ m+9-i)
  let permanent (p : ℕ) := 2*p^3 ≤ Y
  let W (k : ℕ) := I.filter (fun m => ∀ p : ℕ, p.Prime → hit p m → permanent p ∨ p≤k)
  let both (cut : ℕ→Prop) := (I.filter
    (fun m => ∀ i < 9, ∀ p : ℕ, p.Prime → p∣m-i → cut p)).filter
    (fun m => ∀ i < 9, ∀ p : ℕ, p.Prime → p∣m+9-i → cut p)
  have bound := Smooth18Comparison.weighted_bound Y C (error Y) I hit permanent
    (by simpa only [permanent,not_le] using harmonic Y y₂)
    (by simpa only [permanent,not_le,I,hit] using hs Y hj)
  change ((W Y).card:ℝ) ≤ Real.exp ((C:ℝ)*6)*((W 0).card+(error Y:ℝ)) at bound
  have low : both permanent = W 0 := by
    change _ = I.filter _
    rw [show both permanent = I.filter (fun m => ∀ p : ℕ, p.Prime → hit p m → permanent p)
      from Smooth18Endpoint.window_eq I permanent]
    ext m
    simp only [mem_filter]
    refine and_congr_right (fun _ => ⟨fun h p hp hm => Or.inl (h p hp hm),?_⟩)
    intro h p hp hm
    exact (h p hp hm).resolve_right (Nat.not_le.mpr hp.pos)
  have high : both (fun p => p≤Y) = W Y := by
    change _ = I.filter _
    rw [show both (fun p => p≤Y) = I.filter (fun m => ∀ p : ℕ, p.Prime → hit p m → p≤Y)
      from Smooth18Endpoint.window_eq I (fun p => p≤Y)]
    ext m
    simp only [mem_filter]
    refine and_congr_right (fun _ => ⟨fun h p hp hm => Or.inr (h p hp hm),?_⟩)
    intro h p hp hm
    exact (h p hp hm).elim (Smooth18Endpoint.strict_implies_weak hp) id
  have lower := hg (error Y) Y (hj' Y hj₂)
  have lowerBoth : error Y ≤ (both permanent).card := by
    convert lower using 1
    congr 1
    ext m
    simp [both,permanent,I]
  rw [low] at lowerBoth
  have errorReal : (error Y : ℝ) ≤ (W 0).card := by exact_mod_cast lowerBoth
  have rounded := Nat.le_ceil (2*Real.exp ((C:ℝ)*6))
  have finalBound : ((W Y).card:ℝ) ≤ (⌈2*Real.exp ((C:ℝ)*6)⌉₊:ℝ)*(W 0).card := calc
    _ ≤ Real.exp ((C:ℝ)*6)*((W 0).card+(error Y:ℝ)) := bound
    _ ≤ Real.exp ((C:ℝ)*6)*((W 0).card+((W 0).card:ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right errorReal _) (Real.exp_pos _).le
    _ = (2*Real.exp ((C:ℝ)*6))*(W 0).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right rounded (Nat.cast_nonneg _)
  have concl : (both (fun p => p≤Y)).card ≤ ⌈2*Real.exp ((C:ℝ)*6)⌉₊*(both permanent).card := by
    rw [high,low]
    exact_mod_cast finalBound
  convert concl using 1

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
