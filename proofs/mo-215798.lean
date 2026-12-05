import OMAStatements.S_mo_215798
import Mathlib

namespace OMA.Mo215798Proof

open Filter Asymptotics OMA.S_mo_215798
open scoped Filter

private lemma part1 (f : ℝ → ℝ) (s : ℝ) (hf : ContinuousOn f (Set.Ioi s)) :
    ∃ (g : FunctionRep) (n : ℕ), ∀ x : ℝ, (n : ℝ) ≤ x → g x = f x := by
  obtain ⟨n, hn⟩ := exists_nat_gt s
  refine ⟨⟨fun x => f (max x (n : ℝ)), hf.comp_continuous (continuous_id.max continuous_const)
    (fun x => lt_of_lt_of_le hn (le_max_right x (n : ℝ)))⟩, n, fun x hx => ?_⟩
  simp [max_eq_left hx]

private lemma part2 (f g : FunctionRep) :
    ofFunction none f ≤ ofFunction none g ↔ finiteLimits f g := by
  change (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) ↔ finiteLimits f g
  constructor
  · intro h
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
    let M : ℝ := max C 0
    have hM0 : 0 ≤ M := le_max_right C 0
    have hCM : C ≤ M := le_max_left C 0
    have hbound : ∀ᶠ x in atTop, ((-M : ℝ) : EReal) ≤ ratio (f x) (g x) ∧
        ratio (f x) (g x) ≤ (M : EReal) := by
      filter_upwards [hC] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx
      have hx' : |f x| ≤ M * |g x| := hx.trans (mul_le_mul_of_nonneg_right hCM (abs_nonneg _))
      have hnot : ¬ (g x = 0 ∧ f x ≠ 0) := by
        rintro ⟨hg0, hf0⟩
        rw [hg0, abs_zero, mul_zero] at hx'
        exact hf0 (abs_nonpos_iff.mp hx')
      have hrat : ratio (f x) (g x) = ↑(f x / g x) := if_neg hnot
      rw [hrat, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      by_cases hg0 : g x = 0
      · rw [hg0, div_zero]
        exact ⟨neg_nonpos.mpr hM0, hM0⟩
      · have habs : |f x / g x| ≤ M := by
          rw [abs_div, div_le_iff₀ (abs_pos.mpr hg0)]
          exact hx'
        exact abs_le.mp habs
    refine ⟨?_, ?_⟩
    · exact lt_of_lt_of_le (EReal.bot_lt_coe (-M))
        (Filter.le_liminf_of_le (by isBoundedDefault) (hbound.mono fun _ hx => hx.1))
    · exact lt_of_le_of_lt
        (Filter.limsup_le_of_le (by isBoundedDefault) (hbound.mono fun _ hx => hx.2))
        (EReal.coe_lt_top M)
  · rintro ⟨hinf, hsup⟩
    have ha : ∃ a : ℝ, (a : EReal) < liminf (fun x => ratio (f x) (g x)) atTop := by
      generalize liminf (fun x => ratio (f x) (g x)) atTop = L at hinf ⊢
      induction L using EReal.rec with
      | bot => exact (lt_irrefl _ hinf).elim
      | coe r => exact ⟨r - 1, EReal.coe_lt_coe_iff.mpr (sub_one_lt r)⟩
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
    have hb : ∃ b : ℝ, limsup (fun x => ratio (f x) (g x)) atTop < (b : EReal) := by
      generalize limsup (fun x => ratio (f x) (g x)) atTop = U at hsup ⊢
      induction U using EReal.rec with
      | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.mpr (lt_add_one r)⟩
      | top => exact (lt_irrefl _ hsup).elim
    obtain ⟨a, ha⟩ := ha
    obtain ⟨b, hb⟩ := hb
    have hva : ∀ᶠ x in atTop, (a : EReal) < ratio (f x) (g x) :=
      Filter.eventually_lt_of_lt_liminf ha (by isBoundedDefault)
    have hvb : ∀ᶠ x in atTop, ratio (f x) (g x) < (b : EReal) :=
      Filter.eventually_lt_of_limsup_lt hb (by isBoundedDefault)
    refine Asymptotics.isBigO_iff.mpr ⟨max |a| |b|, ?_⟩
    filter_upwards [hva, hvb] with x hxa hxb
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hnot : ¬ (g x = 0 ∧ f x ≠ 0) := by
      intro h0
      rw [ratio, if_pos h0] at hxb
      exact not_top_lt hxb
    rw [ratio, if_neg hnot, EReal.coe_lt_coe_iff] at hxa hxb
    by_cases hg0 : g x = 0
    · have hf0 : f x = 0 := by
        by_contra hf0
        exact hnot ⟨hg0, hf0⟩
      simp [hg0, hf0]
    · have hdiv : |f x / g x| ≤ max |a| |b| := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [neg_abs_le a, le_max_left |a| |b|]
        · linarith [le_abs_self b, le_max_right |a| |b|]
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hg0)] at hdiv
      exact hdiv

private lemma part3 :
    ∃ f g : FunctionRep, (∀ x, 0 < f x ∧ 0 < g x) ∧
      ¬ ofFunction none f ≤ ofFunction none g ∧ ¬ ofFunction none g ≤ ofFunction none f := by
  let f : FunctionRep := ⟨fun x => Real.exp (x * Real.sin x), by fun_prop⟩
  let g : FunctionRep := ⟨fun _ => 1, continuous_const⟩
  refine ⟨f, g, fun x => ⟨Real.exp_pos _, zero_lt_one⟩, ?_, ?_⟩
  · intro h
    change (f : ℝ → ℝ) =O[atTop] (g : ℝ → ℝ) at h
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
    obtain ⟨k, hk⟩ := exists_nat_gt (max M C)
    let x : ℝ := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hkx : (k : ℝ) ≤ x := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (k : ℝ) ≤ (k : ℝ) * (2 * Real.pi) := le_mul_of_one_le_right hk0 hpi
      dsimp only [x]
      linarith [Real.pi_pos]
    have hMx : M ≤ x := le_trans (le_max_left M C) (le_trans hk.le hkx)
    have hCx : C < x := lt_of_le_of_lt (le_max_right M C) (lt_of_lt_of_le hk hkx)
    have hx := hM x hMx
    have hsin : Real.sin x = 1 := by
      dsimp only [x]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    simp only [f, g, ContinuousMap.coe_mk, hsin, mul_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos x), abs_one, mul_one] at hx
    linarith [Real.add_one_le_exp x]
  · intro h
    change (g : ℝ → ℝ) =O[atTop] (f : ℝ → ℝ) at h
    obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp h
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
    obtain ⟨k, hk⟩ := exists_nat_gt (max M C)
    let x : ℝ := -(Real.pi / 2) + ((k + 1 : ℕ) : ℝ) * (2 * Real.pi)
    have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have hkx : (k : ℝ) ≤ x := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (k : ℝ) ≤ (k : ℝ) * (2 * Real.pi) := le_mul_of_one_le_right hk0 hpi
      have hx_eq : x = 3 * Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by
        push_cast [x]
        ring
      linarith [Real.pi_pos]
    have hMx : M ≤ x := le_trans (le_max_left M C) (le_trans hk.le hkx)
    have hCx : C < x := lt_of_le_of_lt (le_max_right M C) (lt_of_lt_of_le hk hkx)
    have hx := hM x hMx
    have hsin : Real.sin x = -1 := by
      dsimp only [x]
      rw [Real.sin_add_nat_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    simp only [f, g, ContinuousMap.coe_mk, hsin, mul_neg_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos (-x)), abs_one] at hx
    have hexp : Real.exp x ≤ C := by
      have hpos : 0 < Real.exp x := Real.exp_pos x
      have hmul := mul_le_mul_of_nonneg_right hx hpos.le
      rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
      exact hmul
    linarith [Real.add_one_le_exp x]

private lemma part4 (n m : ℕ) (h : n ≤ m) (x : Stage (some n)) :
    inclusion m (transition n m h x) = inclusion n x := by
  induction x using Quotient.inductionOn with
  | h r => rfl

private lemma part5 (P : Type*) [PartialOrder P] (F : ∀ n : ℕ, Stage (some n) →o P)
    (hF : ∀ (n m : ℕ) (h : n ≤ m) (x : Stage (some n)), F m (transition n m h x) = F n x) :
    ∃! v : Stage none →o P, ∀ (n : ℕ) (x : Stage (some n)), v (inclusion n x) = F n x := by
  let v₀ : Representative none →o P :=
    { toFun := fun r => F 0 (ofFunction (some 0) r.val)
      monotone' := fun r₁ r₂ hr => by
        obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hr
        obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hC
        obtain ⟨n, hn⟩ := exists_nat_ge M
        have hrn : (⟨r₁.val⟩ : Representative (some n)) ≤ ⟨r₂.val⟩ :=
          Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_principal.mpr
            fun x hx => hM x (hn.trans hx)⟩
        have hstep := (F n).monotone (show ofFunction (some n) r₁.val ≤ ofFunction (some n) r₂.val
          from hrn)
        have h1 : F n (ofFunction (some n) r₁.val) = F 0 (ofFunction (some 0) r₁.val) :=
          hF 0 n (Nat.zero_le n) (ofFunction (some 0) r₁.val)
        have h2 : F n (ofFunction (some n) r₂.val) = F 0 (ofFunction (some 0) r₂.val) :=
          hF 0 n (Nat.zero_le n) (ofFunction (some 0) r₂.val)
        rwa [h1, h2] at hstep }
  let v : Stage none →o P :=
    { toFun := Quotient.lift v₀ (fun _ _ hab => le_antisymm (v₀.monotone hab.1) (v₀.monotone hab.2))
      monotone' := fun x y => Quotient.inductionOn₂ x y fun _ _ h => v₀.monotone h }
  refine ⟨v, fun n x => ?_, fun w hw => ?_⟩
  · induction x using Quotient.inductionOn with
    | h r =>
      change F 0 (ofFunction (some 0) r.val) = F n (ofFunction (some n) r.val)
      exact (hF 0 n (Nat.zero_le n) (ofFunction (some 0) r.val)).symm
  · ext y
    induction y using Quotient.inductionOn with
    | h r =>
      exact hw 0 (ofFunction (some 0) r.val)

end OMA.Mo215798Proof

theorem OMA.solution : type_of% @OMA.S_mo_215798.main :=
  ⟨OMA.Mo215798Proof.part1,
   OMA.Mo215798Proof.part2,
   OMA.Mo215798Proof.part3,
   OMA.Mo215798Proof.part4,
   OMA.Mo215798Proof.part5⟩
