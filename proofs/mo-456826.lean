import OMAStatements.S_mo_456826
import Mathlib


/-!
# Uniform coupon collection up to the first equality of repeats and new labels

Credit: @ECqwq. Count the unseen sets of one or two coupon types at the
first return. The corresponding stopped means are exactly one. Their
uniform approximations force the squared residual of (1-x) exp(2x) = 1
to tend to zero in mean for x equal to the stopped occupancy fraction.
An independent counting estimate rules out the root at zero. Compactness
then gives convergence of the expected occupancy to the positive root.
-/

namespace CouponLimit

open OMA.S_mo_456826

abbrev Word (n : ℕ) := Fin (2*n) → Fin n

noncomputable def avg (n : ℕ) (f : Word n → ℝ) : ℝ :=
  (∑ w, f w) / (n : ℝ)^(2*n)

noncomputable def ratio {n : ℕ} (w : Word n) : ℝ := (finalN w : ℝ) / n

noncomputable def fraction (n : ℕ) (P : Word n → Prop) : ℝ := by
  classical
  exact avg n (fun w => if P w then 1 else 0)

noncomputable def moment (n l r : ℕ) : ℝ :=
  ((n-r).choose l : ℝ) / (n.choose l : ℝ) * ((n:ℝ)/(n-l : ℝ))^(2*r)

noncomputable def curve (x : ℝ) := (1-x)*Real.exp (2*x)

end CouponLimit

namespace CouponLimit

open OMA.S_mo_456826 Classical

private def drawsSeen {n : ℕ} (w : Word n) (t : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin (2*n) => i.val < t)).image w

private lemma mem_drawsSeen {n t : ℕ} {w : Word n} {a : Fin n} :
    a ∈ drawsSeen w t ↔ ∃ i : Fin (2*n), i.val < t ∧ w i = a := by
  simp [drawsSeen]

private lemma count_mono {n : ℕ} (w : Word n) {u v : ℕ} (huv : u ≤ v) :
    distinctCount w u ≤ distinctCount w v := by
  apply Finset.card_le_card
  change drawsSeen w u ⊆ drawsSeen w v
  intro a ha
  obtain ⟨i, hi, e⟩ := mem_drawsSeen.mp ha
  exact mem_drawsSeen.mpr ⟨i, by omega, e⟩

private lemma count_congr {n t : ℕ} {w v : Word n}
    (h : ∀ i, i.val < t → w i = v i) : distinctCount w t = distinctCount v t := by
  have he : drawsSeen w t = drawsSeen v t := by
    ext a
    simp only [mem_drawsSeen]
    constructor <;> rintro ⟨i, hi, hv⟩ <;> exact ⟨i, hi, by simpa [h i hi] using hv⟩
  exact congrArg Finset.card he

theorem coupon_stop_spec {n : ℕ} (hn : 0 < n) (w : Word n) :
    1 ≤ stopTime w ∧ stopTime w ≤ 2*n ∧ stopTime w = 2*finalN w := by
  let cut : Set ℕ := {t | 1 ≤ t ∧ 2*distinctCount w t ≤ t}
  have bound : distinctCount w (2*n) ≤ n := by
    simpa [distinctCount, drawsSeen] using Finset.card_le_univ (drawsSeen w (2*n))
  have htot : 2*n ∈ cut := ⟨by omega, Nat.mul_le_mul_left _ bound⟩
  have hcut := Nat.sInf_mem (Set.nonempty_of_mem htot)
  have h1 : 1 ≤ sInf cut := hcut.1
  have h2 : 2*distinctCount w (sInf cut) ≤ sInf cut := hcut.2
  have h3 : sInf cut ≤ 2*n := Nat.sInf_le htot
  have hEq : sInf cut = 2*distinctCount w (sInf cut) := by
    by_contra hne
    have hpos : 0 < distinctCount w (sInf cut) := by
      let i : Fin (2*n) := ⟨0, by omega⟩
      exact Finset.card_pos.mpr ⟨w i, mem_drawsSeen.mpr ⟨i, h1, rfl⟩⟩
    have hm := count_mono w (Nat.sub_le (sInf cut) 1)
    have hprev : sInf cut-1 ∈ cut := ⟨by omega, by omega⟩
    have := Nat.sInf_le hprev
    omega
  let hits : Set ℕ := {t | 1 ≤ t ∧ t = 2*distinctCount w t}
  have hc : sInf cut ∈ hits := ⟨h1,hEq⟩
  have hs := Nat.sInf_mem (Set.nonempty_of_mem hc)
  have hle := Nat.sInf_le hc
  change 1 ≤ sInf hits ∧ sInf hits ≤ 2*n ∧ sInf hits = 2*distinctCount w (sInf hits)
  exact ⟨hs.1, hle.trans h3, hs.2⟩

private lemma stop_le_iff {n t : ℕ} (hn : 0 < n) (w : Word n) :
    stopTime w ≤ t ↔ ∃ u ≤ t, 1 ≤ u ∧ u = 2*distinctCount w u := by
  constructor
  · intro h
    have hs := coupon_stop_spec hn w
    exact ⟨_, h, hs.1, hs.2.2⟩
  · rintro ⟨u,hu,hpos,he⟩
    exact (Nat.sInf_le (s := {u | 1 ≤ u ∧ u = 2*distinctCount w u}) ⟨hpos, he⟩).trans hu

private lemma stop_agrees {n t : ℕ} (hn : 0 < n) {w v : Word n}
    (h : ∀ i, i.val < t → w i = v i) : t < stopTime w ↔ t < stopTime v := by
  rw [← not_le, ← not_le, stop_le_iff hn, stop_le_iff hn]
  apply not_congr
  have eq (u) (hu : u ≤ t) := count_congr (w := w) (v := v)
    (fun i (hi : i.val < u) => h i (lt_of_lt_of_le hi hu))
  constructor <;> rintro ⟨u,hu,hp,he⟩ <;> exact ⟨u,hu,hp,by simpa [eq u hu] using he⟩

private def avoids {n : ℕ} (s : Finset (Fin n)) (w : Word n) (t : ℕ) : Prop :=
  ∀ i : Fin (2*n), i.val < t → w i ∉ s

private lemma avoids_succ {n t : ℕ} (ht : t < 2*n) (s : Finset (Fin n)) (w : Word n) :
    avoids s w (t+1) ↔ avoids s w t ∧ w ⟨t,ht⟩ ∉ s := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), h _ (Nat.lt_succ_self t)⟩
  · rintro ⟨h,hw⟩ i hi
    by_cases hs : i.val < t
    · exact h i hs
    · have he : i = ⟨t,ht⟩ := Fin.ext (show i.val = t by omega)
      simpa [he] using hw

private lemma sum_next_zero {n : ℕ} (hn : 0 < n) (i : Fin (2*n)) (f : Word n → ℝ)
    (hf : ∀ v w, (∀ j, j ≠ i → v j = w j) → f v = f w)
    (g : Fin n → ℝ) (hg : ∑ a, g a = 0) : ∑ w, f w * g (w i) = 0 := by
  classical
  let e := Equiv.funSplitAt i (Fin n)
  let z : Fin n := ⟨0,hn⟩
  have hfib (b : {j // j ≠ i} → Fin n) (a : Fin n) :
      f (e.symm (a,b)) = f (e.symm (z,b)) := by
    apply hf
    intro j hj
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  calc
    ∑ w, f w * g (w i) = ∑ p, f (e.symm p) * g p.1 := by
      apply Fintype.sum_equiv e
      intro w
      rw [e.symm_apply_apply]
      rfl
    _ = ∑ b, ∑ a, f (e.symm (a,b)) * g a := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = 0 := by simp_rw [hfib, ← Finset.mul_sum, hg, mul_zero, Finset.sum_const_zero]

private noncomputable def wealth {n : ℕ} (s : Finset (Fin n)) (u : ℝ)
    (w : Word n) (t : ℕ) : ℝ := by
  classical
  exact if avoids s w (min t (stopTime w)) then u^(min t (stopTime w)) else 0

private lemma wealth_step {n t : ℕ} (ht : t < 2*n) (s : Finset (Fin n)) (u : ℝ)
    (w : Word n) :
    wealth s u w (t+1) - wealth s u w t =
      (if t < stopTime w ∧ avoids s w t then u^t else 0) *
      ((if w ⟨t,ht⟩ ∈ s then 0 else u)-1) := by
  classical
  by_cases h : t < stopTime w
  · by_cases ha : avoids s w t <;> by_cases hw : w ⟨t,ht⟩ ∈ s <;>
      (simp [wealth, min_eq_left h.le, avoids_succ ht, h, ha, hw, pow_succ] <;> ring)
  · have hle : stopTime w ≤ t := Nat.le_of_not_gt h
    simp [wealth, min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ _)), h]

private lemma wealth_step_sum {n t : ℕ} (ht : t < 2*n) (s : Finset (Fin n))
    (hs : s.card < n) :
    let u := (n:ℝ)/(n-s.card : ℝ)
    (∑ w, wealth s u w (t+1)) = ∑ w, wealth s u w t := by
  classical
  intro u
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  simp only [wealth_step ht]
  refine sum_next_zero (by omega : 0 < n) ⟨t,ht⟩
    (fun w => if t < stopTime w ∧ avoids s w t then u^t else 0) ?_
    (fun a => (if a ∈ s then 0 else u)-1) ?_
  · intro v w he
    have hp : ∀ j : Fin (2*n), j.val < t → v j = w j := by
      intro j hj
      apply he
      intro e
      have hh := congrArg Fin.val e
      simp only at hh
      omega
    have av : avoids s v t ↔ avoids s w t := by
      constructor <;> intro h i hi <;> simpa [hp i hi] using h i hi
    simp only [stop_agrees (by omega : 0<n) hp, av]
  · rw [Finset.sum_sub_distrib]
    have he : ∑ a : Fin n, (if a ∈ s then (0:ℝ) else u) = ((n-s.card:ℕ):ℝ)*u := by
      trans ∑ a ∈ (Finset.univ \ s), u
      · simp [Finset.sum_ite, Finset.filter_notMem_eq_sdiff]
      · simp [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    rw [he, Nat.cast_sub hs.le]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    have hn : (n:ℝ)-(s.card:ℝ) ≠ 0 := by exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hs))
    dsimp [u]
    field_simp
    ring

private lemma fixed_set_wealth {n : ℕ} (s : Finset (Fin n)) (hs : s.card < n) :
    (∑ w, wealth s ((n:ℝ)/(n-s.card:ℝ)) w (2*n)) = (n:ℝ)^(2*n) := by
  have all_times (t : ℕ) (ht : t ≤ 2*n) :
      (∑ w, wealth s ((n:ℝ)/(n-s.card:ℝ)) w t) = (n:ℝ)^(2*n) := by
    induction t with
    | zero =>
      have h0 (w : Word n) : avoids s w 0 := fun i hi => (Nat.not_lt_zero _ hi).elim
      simp [wealth,h0,Word]
    | succ t ih => exact (wealth_step_sum (by omega : t<2*n) s hs).trans (ih (by omega))
  exact all_times _ le_rfl

private lemma avoids_count {n l t : ℕ} (w : Word n) :
    (((Finset.univ : Finset (Fin n)).powersetCard l).filter (fun s => avoids s w t)).card
      = (n-distinctCount w t).choose l := by
  classical
  have he : ((Finset.univ : Finset (Fin n)).powersetCard l).filter (fun s => avoids s w t)
      = (Finset.univ \ drawsSeen w t).powersetCard l := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and]
    constructor
    · rintro ⟨hc,ha⟩
      refine ⟨?_,hc⟩
      intro a ha'
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro hm
      obtain ⟨i,hi,rfl⟩ := mem_drawsSeen.mp hm
      exact ha i hi ha'
    · rintro ⟨hs,hc⟩
      refine ⟨hc, ?_⟩
      intro i hi hw
      exact (Finset.mem_sdiff.mp (hs hw)).2 (mem_drawsSeen.mpr ⟨i,hi,rfl⟩)
  rw [he, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [drawsSeen,distinctCount]

/-- Each stopped unseen-set likelihood has the same total as at time zero. -/
theorem coupon_moment {n l : ℕ} (hl : l < n) :
    avg n (fun w => moment n l (finalN w)) = 1 := by
  classical
  let u := (n:ℝ)/(n-l:ℝ)
  let choices := (Finset.univ : Finset (Fin n)).powersetCard l
  have hnc : 0 < (n.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl.le
  have hbase : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn : (n:ℝ)^(2*n) ≠ 0 := pow_ne_zero _ hbase.ne'
  have each (w : Word n) :
      ∑ s ∈ choices, wealth s u w (2*n)
        = ((n-finalN w).choose l:ℝ)*u^(2*finalN w) := by
    obtain ⟨_,hstop,he⟩ := coupon_stop_spec (by omega : 0<n) w
    simp only [wealth, min_eq_right hstop, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    rw [show (choices.filter (fun s => avoids s w (stopTime w))).card = (n-finalN w).choose l
          from avoids_count w, he]
  have total : ∑ w : Word n, (((n-finalN w).choose l:ℝ)*u^(2*finalN w)) =
      (n.choose l:ℝ)*(n:ℝ)^(2*n) := by
    simp_rw [← each]
    rw [Finset.sum_comm]
    have hterm (s) (hs : s ∈ choices) : ∑ w, wealth s u w (2*n) = (n:ℝ)^(2*n) := by
      have hsl := (Finset.mem_powersetCard.mp hs).2
      simpa only [hsl,u] using fixed_set_wealth s (hsl.trans_lt hl)
    rw [Finset.sum_congr rfl hterm]
    simp [choices,Finset.card_powersetCard,nsmul_eq_mul]
  unfold avg moment
  change (∑ w : Word n, ((n-finalN w).choose l : ℝ)/(n.choose l:ℝ)*u^(2*finalN w)) /
    (n:ℝ)^(2*n) = 1
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div, total]
  field_simp

end CouponLimit

namespace CouponLimit

open OMA.S_mo_456826 Finset Filter

private def confined {n : ℕ} (t : ℕ) (s : Finset (Fin n)) : Finset (Word n) :=
  Fintype.piFinset (fun i : Fin (2*n) => if i.val < t then s else univ)

private lemma card_confined {n t : ℕ} (ht : t ≤ 2*n) (s : Finset (Fin n)) :
    (confined t s).card = s.card ^ t * n ^ (2*n-t) := by
  classical
  unfold confined
  rw [Fintype.card_piFinset]
  have hsplit (i : Fin (2*n)) :
      (if i.val < t then s else (univ : Finset (Fin n))).card =
        if i.val < t then s.card else n := by split <;> simp
  simp only [hsplit]
  rw [Finset.prod_ite]
  simp only [prod_const]
  have hpre : (univ.filter fun i : Fin (2*n) => i.val < t).card = t :=
    Fin.card_filter_val_lt.trans (Nat.min_eq_right ht)
  have hboth := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2*n))))
    (fun i => i.val < t)
  simp only [card_univ, Fintype.card_fin] at hboth
  have hpost : (univ.filter fun i : Fin (2*n) => ¬ i.val < t).card = 2*n-t := by omega
  rw [hpre, hpost]

private lemma exact_return_card_le {n r : ℕ} (hr : r ≤ n)
    (hstop : ∀ w : Word n, stopTime w = 2*finalN w) :
    (univ.filter (fun w : Word n => finalN w = r)).card ≤
      n.choose r * (r ^ (2*r) * n ^ (2*n-2*r)) := by
  classical
  let pools := (univ : Finset (Fin n)).powersetCard r
  have hsub : (univ.filter (fun w : Word n => finalN w = r)) ⊆
      pools.biUnion (confined (2*r)) := by
    intro w hw
    have he := (mem_filter.mp hw).2
    have ht : stopTime w = 2*r := by rw [hstop, he]
    let pref := univ.filter (fun i : Fin (2*n) => i.val < 2*r)
    have hcard : (pref.image w).card = r := by
      change distinctCount w (2*r) = r
      rw [← ht]
      exact he
    refine mem_biUnion.mpr ⟨pref.image w, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i.val < 2*r
    · rw [if_pos hi]
      exact mem_image_of_mem w (mem_filter.mpr ⟨mem_univ _, hi⟩)
    · simp [hi]
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ pools.card * (r ^ (2*r) * n ^ (2*n-2*r)) := by
      apply card_biUnion_le_card_mul
      intro s hs
      rw [card_confined (by omega), (mem_powersetCard.mp hs).2]
    _ = _ := by simp [pools, card_powersetCard]

private lemma occupancy_weight {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    ((n.choose r : ℝ) * ((r:ℝ)^(2*r) * (n:ℝ)^(2*n-2*r))) / (n:ℝ)^(2*n) ≤
      (3*(r:ℝ)/n)^r := by
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  have nzero := ne_of_gt npos
  have fpos : (0:ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have hc := Nat.choose_le_pow_div (α := ℝ) r n
  have hpow : ((r:ℝ)^r / r.factorial) ≤ (3:ℝ)^r := calc
    _ ≤ Real.exp (r:ℝ) := Real.pow_div_factorial_le_exp (r:ℝ) (by positivity) r
    _ = Real.exp 1 ^ r := by simp
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hden : (n:ℝ)^(2*n) = ((n:ℝ)^r)^2 * (n:ℝ)^(2*n-2*r) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hden]
  have heq : ((r:ℝ)^(2*r)) = ((r:ℝ)^r)^2 := by rw [← pow_mul]; congr 1; omega
  rw [heq]
  calc
    _ ≤ (((n:ℝ)^r / r.factorial) * (((r:ℝ)^r)^2 * (n:ℝ)^(2*n-2*r))) /
        (((n:ℝ)^r)^2 * (n:ℝ)^(2*n-2*r)) := by gcongr
    _ = ((r:ℝ)^r / r.factorial) * ((r:ℝ)/n)^r := by
      rw [div_pow]
      field_simp
    _ ≤ (3:ℝ)^r * ((r:ℝ)/n)^r := by gcongr
    _ = _ := by rw [← mul_pow]; congr 1; ring

private lemma early_geom {n j : ℕ} (hn : 0<n) (hj : 64*(j+1) ≤ n) :
    (3*((j:ℝ)+1)/n)^(j+1) ≤ (3/(n:ℝ))*(1/2:ℝ)^j := by
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have hcast : 64*((j:ℝ)+1) ≤ n := by exact_mod_cast hj
  have small : 3*((j:ℝ)+1)/n ≤ 1/4 := by apply (div_le_iff₀ npos).2; linarith
  have hjpow : (j:ℝ)+1 ≤ 2^j := by
    exact_mod_cast (show j+1 ≤ 2^j from Nat.lt_two_pow_self)
  calc
    _ = (3/(n:ℝ))*(((j:ℝ)+1)*(3*((j:ℝ)+1)/n)^j) := by rw [pow_succ]; ring
    _ ≤ (3/(n:ℝ))*((2:ℝ)^j*(1/4:ℝ)^j) := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

private lemma early_geom_sum (m : ℕ) : (∑ j ∈ range m, (1/2:ℝ)^j) ≤ 2 := by
  have h := geom_sum_mul (1/2:ℝ) m
  have hn : (0:ℝ) ≤ (1/2:ℝ)^m := by positivity
  linarith

theorem early_fraction_le {n : ℕ} (hn : 0<n)
    (hstop : ∀ w : Word n, 1 ≤ stopTime w ∧ stopTime w ≤ 2*n ∧ stopTime w = 2*finalN w) :
    fraction n (fun w => ratio w ≤ 1/64) ≤ 6/(n:ℝ) := by
  classical
  let ns := range (n/64)
  let f := fun j => univ.filter (fun w : Word n => finalN w = j+1)
  let event := univ.filter (fun w : Word n => ratio w ≤ 1/64)
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  have hsub : event ⊆ ns.biUnion f := by
    intro w hw
    have hratio := (mem_filter.mp hw).2
    change (finalN w : ℝ)/n ≤ 1/64 at hratio
    have hc := (div_le_iff₀ npos).mp hratio
    have hsize : 64 * finalN w ≤ n := by exact_mod_cast (show (64:ℝ)*finalN w ≤ n by linarith)
    have hpos : 0 < finalN w := by have := (hstop w).1; have := (hstop w).2.2; omega
    refine mem_biUnion.mpr ⟨finalN w-1, mem_range.mpr (by omega), ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have card_bound : event.card ≤ ∑ j ∈ ns, (f j).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hfrac : fraction n (fun w => ratio w ≤ 1/64) = (event.card:ℝ)/(n:ℝ)^(2*n) := by
    simp [fraction, avg, event, Finset.sum_boole]
  rw [hfrac]
  calc
    _ ≤ (∑ j ∈ ns, ((f j).card : ℝ))/(n:ℝ)^(2*n) := by
      gcongr
      exact_mod_cast card_bound
    _ = ∑ j ∈ ns, ((f j).card : ℝ)/(n:ℝ)^(2*n) := Finset.sum_div ..
    _ ≤ ∑ j ∈ ns, (3/(n:ℝ))*(1/2:ℝ)^j := by
      apply sum_le_sum
      intro j hj
      have hi := mem_range.mp hj
      have hs : 64*(j+1) ≤ n := by omega
      have hr : j+1 ≤ n := by omega
      have hcard := exact_return_card_le hr (fun w => (hstop w).2.2)
      calc
        _ ≤ ((n.choose (j+1) : ℝ) * (((j+1:ℕ):ℝ)^(2*(j+1)) * (n:ℝ)^(2*n-2*(j+1)))) / (n:ℝ)^(2*n) := by
          gcongr
          exact_mod_cast hcard
        _ ≤ (3*((j+1:ℕ):ℝ)/n)^(j+1) := occupancy_weight hn hr
        _ ≤ _ := by simpa only [Nat.cast_add_one] using early_geom hn hs
    _ = (3/(n:ℝ)) * ∑ j ∈ ns, (1/2:ℝ)^j := (Finset.mul_sum ..).symm
    _ ≤ (3/(n:ℝ))*2 := by gcongr; exact early_geom_sum _
    _ = _ := by ring

theorem early_returns
    (hs : ∀ {n : ℕ}, 0<n → ∀ w : Word n,
      1 ≤ stopTime w ∧ stopTime w ≤ 2*n ∧ stopTime w = 2*finalN w) :
    Tendsto (fun n => fraction n (fun w => ratio w ≤ 1/64)) atTop (nhds 0) := by
  apply squeeze_zero' _ _ (tendsto_const_div_atTop_nhds_zero_nat 6)
  · filter_upwards with n
    classical
    unfold fraction avg
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact early_fraction_le hn (hs hn)

end CouponLimit

namespace CouponLimit

open Filter

private lemma choose_pair_real (m : ℕ) :
    (m.choose 2 : ℝ) = (m : ℝ) * (m - 1 : ℝ) / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show (m+1).choose 2 = m.choose 1 + m.choose 2 by rfl]
    push_cast
    rw [Nat.choose_one_right, ih]
    ring

private lemma choose_ratio_error (n l r : ℕ) (hn : 32 ≤ n) (hr : r ≤ n)
    (hl : l = 1 ∨ l = 2) :
    |((n-r).choose l : ℝ) / n.choose l - (1-(r:ℝ)/n)^l| ≤ 2/(n:ℝ) := by
  have hN : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  have hr' : (r:ℝ) ≤ n := by exact_mod_cast hr
  have hx0 : 0 ≤ (r:ℝ)/n := by positivity
  have hx1 : (r:ℝ)/n ≤ 1 := (div_le_one hn0).mpr hr'
  rcases hl with rfl | rfl
  · simp only [Nat.choose_one_right, Nat.cast_sub hr, pow_one]
    have h : ((n:ℝ)-r)/n - (1-(r:ℝ)/n) = 0 := by field_simp; ring
    rw [h, abs_zero]
    positivity
  · rw [choose_pair_real, choose_pair_real, Nat.cast_sub hr]
    have h :
        ((n:ℝ)-r)*((n:ℝ)-r-1)/2 / (n*((n:ℝ)-1)/2) - (1-(r:ℝ)/n)^2 =
        -((r:ℝ)/n * (1-(r:ℝ)/n) / (n-1)) := by
      field_simp
      ring
    have hprod : (r:ℝ)/n * (1-(r:ℝ)/n) ≤ 1 := by
      exact mul_le_one₀ hx1 (by linarith) (by linarith)
    rw [h, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hx1)) hn1.le)]
    calc
      _ ≤ 1 / ((n:ℝ)-1) := div_le_div_of_nonneg_right hprod hn1.le
      _ ≤ 2 / (n:ℝ) := (div_le_div_iff₀ hn1 hn0).mpr (by linarith)

private lemma log_scaled_error (N L : ℝ) (hN : 32 ≤ N) (hL0 : 0 ≤ L) (hL : L ≤ 2) :
    0 ≤ N * Real.log (N/(N-L)) - L ∧ N * Real.log (N/(N-L)) - L ≤ 8/N := by
  have hN0 : 0 < N := by linarith
  have hgap : 0 < N-L := by linarith
  have hq := div_pos hN0 hgap
  have hlower := Real.one_sub_inv_le_log_of_pos hq
  have hupper := Real.log_le_sub_one_of_pos hq
  constructor
  · have h : N*(1-(N/(N-L))⁻¹) = L := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left hlower hN0.le]
  · have hid : N*(N/(N-L)-1)-L = L^2/(N-L) := by field_simp; ring
    calc
      _ ≤ N*(N/(N-L)-1)-L :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hupper hN0.le) L
      _ = L^2/(N-L) := hid
      _ ≤ 4/(N-L) := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hL0 (sub_nonneg.mpr hL)]) hgap.le
      _ ≤ 8/N := (div_le_div_iff₀ hgap hN0).mpr (by linarith)

private lemma exp_scaled_error (N L x : ℝ) (hN : 32 ≤ N) (hL0 : 0 ≤ L) (hL : L ≤ 2)
    (hx0 : 0 ≤ x) (hx : x ≤ 1) :
    |Real.exp (2*x*(N*Real.log (N/(N-L)))) - Real.exp (2*x*L)| ≤ 32*Real.exp 4/N := by
  have hN0 : 0 < N := by linarith
  obtain ⟨hlo, hhi⟩ := log_scaled_error N L hN hL0 hL
  let d := 2*x*(N*Real.log (N/(N-L))-L)
  have hd0 : 0 ≤ d := mul_nonneg (by positivity) hlo
  have hd : d ≤ 16/N := calc
    _ ≤ (2*x)*(8/N) := mul_le_mul_of_nonneg_left hhi (by positivity)
    _ ≤ 2*(8/N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 16/N := by ring
  have hd1 : |d| ≤ 1 := by rw [abs_of_nonneg hd0]; exact hd.trans ((div_le_one hN0).mpr (by linarith))
  have he := Real.abs_exp_sub_one_le hd1
  rw [abs_of_nonneg hd0] at he
  have hs : 2*x*L ≤ 4 := by nlinarith [mul_le_mul_of_nonneg_right hx hL0]
  have hex : 2*x*(N*Real.log (N/(N-L))) = 2*x*L+d := by dsimp [d]; ring
  rw [hex, Real.exp_add, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp 4 * (2*(16/N)) := mul_le_mul (Real.exp_le_exp.mpr hs)
      (he.trans (by linarith)) (abs_nonneg _) (Real.exp_nonneg _)
    _ = 32*Real.exp 4/N := by ring

theorem moment_approx_bound (n l r : ℕ) (hn : 32 ≤ n) (hr : r ≤ n)
    (hl : l = 1 ∨ l = 2) :
    |moment n l r - (curve ((r:ℝ)/n))^l| ≤ 34 * Real.exp 4 / n := by
  let x : ℝ := (r:ℝ)/n
  let a : ℝ := ((n-r).choose l : ℝ) / n.choose l
  let b : ℝ := (1-x)^l
  let N : ℝ := n
  let L : ℝ := l
  let s := 2*x*L
  let t := 2*x*(N*Real.log (N/(N-L)))
  have hN : 32 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hN0 : 0 < N := by linarith
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hL : L ≤ 2 := by rcases hl with rfl | rfl <;> norm_num [L]
  have hgap : 0 < N-L := by linarith
  have hx0 : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hN0.le
  have hx : x ≤ 1 := (div_le_one hN0).mpr (by dsimp [N]; exact_mod_cast hr)
  have hratio : |a-b| ≤ 2/N := choose_ratio_error n l r hn hr hl
  have hex : |Real.exp t - Real.exp s| ≤ 32*Real.exp 4/N :=
    exp_scaled_error N L x hN hL0 hL hx0 hx
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha : a ≤ 1 := by
    have hl' : l ≤ n := by rcases hl with rfl | rfl <;> omega
    have hd : 0 < (n.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl'
    exact (div_le_one hd).mpr (by exact_mod_cast Nat.choose_le_choose l (Nat.sub_le n r))
  have hs : Real.exp s ≤ Real.exp 4 := Real.exp_le_exp.mpr (by dsimp [s]; nlinarith [mul_le_mul_of_nonneg_right hx hL0])
  have htx : t = ((2*r:ℕ):ℝ)*Real.log (N/(N-L)) := by
    dsimp [t, x, N]
    push_cast
    have hnn : (n:ℝ) ≠ 0 := hN0.ne'
    field_simp
  have hm : moment n l r = a * Real.exp t := by
    rw [htx, Real.exp_nat_mul, Real.exp_log (div_pos hN0 hgap)]
    rfl
  have htgt : (curve x)^l = b * Real.exp s := by
    dsimp [curve, b, s, L]
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  change |moment n l r - (curve x)^l| ≤ 34 * Real.exp 4 / N
  rw [hm, htgt, show a * Real.exp t - b * Real.exp s =
      a * (Real.exp t - Real.exp s) + (a-b)*Real.exp s by ring]
  calc
    _ ≤ |a| * |Real.exp t - Real.exp s| + |a-b| * |Real.exp s| := by
      simpa only [abs_mul] using abs_add_le (a * (Real.exp t - Real.exp s)) ((a-b)*Real.exp s)
    _ ≤ 1 * (32*Real.exp 4/N) + (2/N) * Real.exp 4 := by
      rw [abs_of_nonneg ha0, abs_of_pos (Real.exp_pos _)]
      exact add_le_add (mul_le_mul ha hex (abs_nonneg _) zero_le_one)
        (mul_le_mul hratio hs (Real.exp_nonneg _) (by positivity))
    _ = 34 * Real.exp 4 / N := by ring

theorem moment_approx_uniform (l : ℕ) (hl : l = 1 ∨ l = 2) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ r ≤ n, |moment n l r - (curve ((r:ℝ)/n))^l| < ε := by
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (34 * Real.exp 4)
  filter_upwards [eventually_ge_atTop (32:ℕ), hlim.eventually_lt_const hε] with n hn hsmall
  intro r hr
  exact (moment_approx_bound n l r hn hr hl).trans_lt hsmall

end CouponLimit

open Filter OMA.S_mo_456826
open scoped Topology
namespace CouponLimit

lemma finalN_le {n : ℕ} (w : Word n) : finalN w ≤ n := by
  unfold finalN distinctCount
  simpa using Finset.card_le_univ ((Finset.univ.filter (fun i : Fin (2*n) => i.val < stopTime w)).image w)

lemma ratio_mem {n : ℕ} (hn : 0<n) (w : Word n) : ratio w ∈ Set.Icc (0:ℝ) 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  exact ⟨by unfold ratio; positivity, (div_le_one hn').2 (by exact_mod_cast finalN_le w)⟩

lemma avg_const {n : ℕ} (hn : 0<n) (a : ℝ) : avg n (fun _ => a) = a := by
  classical
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [avg, Word, nsmul_eq_mul, hn', mul_div_cancel_left₀]

lemma avg_mono {n : ℕ} {f g : Word n → ℝ} (h : ∀ w, f w ≤ g w) : avg n f ≤ avg n g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => h w) (by positivity)

lemma avg_add {n : ℕ} (f g : Word n → ℝ) :
    avg n (fun w => f w + g w) = avg n f + avg n g := by simp [avg, Finset.sum_add_distrib, add_div]

lemma avg_sub {n : ℕ} (f g : Word n → ℝ) :
    avg n (fun w => f w - g w) = avg n f - avg n g := by simp [avg, Finset.sum_sub_distrib, sub_div]

lemma avg_mul {n : ℕ} (c : ℝ) (f : Word n → ℝ) :
    avg n (fun w => c*f w) = c*avg n f := by simp [avg, ← Finset.mul_sum, mul_div_assoc]

lemma avg_abs {n : ℕ} (f : Word n → ℝ) : |avg n f| ≤ avg n (fun w => |f w|) := by
  unfold avg
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(2*n))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

lemma avg_uniform_bound {n : ℕ} (hn : 0<n) (f g : Word n → ℝ) (e : ℝ)
    (h : ∀ w, |f w - g w| ≤ e) : |avg n f - avg n g| ≤ e := by
  rw [← avg_sub]
  exact (avg_abs _).trans ((avg_mono h).trans_eq (avg_const hn e))

lemma avg_ratio (n : ℕ) : avg n ratio = expectedN n / n := by
  classical
  unfold avg ratio expectedN
  rw [← Finset.sum_div]
  ring

lemma curve_cont : Continuous curve := by
  unfold curve
  fun_prop

lemma curve_gt {x : ℝ} (hx : 0<x) (hx' : x≤1/2) : 1 < curve x := by
  have he := Real.add_one_lt_exp (show 2*x ≠ 0 by positivity)
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left he (by linarith : 0<1-x))
  nlinarith [mul_nonneg hx.le (show 0 ≤ 1-2*x by linarith)]

lemma curve_decreases : StrictAntiOn curve (Set.Icc (1/2:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) curve_cont.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  have hd : HasDerivAt curve ((-1)*Real.exp (2*x)+(1-x)*(Real.exp (2*x)*2)) x := by
    unfold curve
    have d1 : HasDerivAt (fun t : ℝ => 1-t) (-1) x := by
      exact (hasDerivAt_id' x).const_sub 1
    have d2 : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    exact d1.mul d2.exp
  rw [hd.deriv]
  nlinarith [mul_neg_of_neg_of_pos (show 1-2*x < 0 by linarith [hx.1]) (Real.exp_pos (2*x))]

lemma curve_root : ∃ a ∈ Set.Icc (1/2:ℝ) 1, curve a = 1 ∧
    ∀ x ∈ Set.Ioc (0:ℝ) 1, curve x = 1 → x = a := by
  have hlo := curve_gt (x:=1/2) (by norm_num) le_rfl
  have hhi : curve 1 = 0 := by norm_num [curve]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ) ≤ 1)
    curve_cont.continuousOn (show (1:ℝ) ∈ Set.Icc (curve 1) (curve (1/2)) by
      exact ⟨by rw [hhi]; norm_num, hlo.le⟩)
  refine ⟨a, ha, he, ?_⟩
  intro x hx hx1
  by_cases h : x ≤ 1/2
  · exact False.elim ((ne_of_gt (curve_gt hx.1 h)) hx1)
  · exact curve_decreases.injOn ⟨le_of_not_ge h, hx.2⟩ ha (hx1.trans he.symm)

lemma curve_separation {a b e : ℝ} (hb : 0<b) (he : 0<e)
    (hroot : ∀ x ∈ Set.Ioc (0:ℝ) 1, curve x = 1 → x = a) :
    ∃ d>0, ∀ x ∈ Set.Icc b 1, e ≤ |x-a| → d ≤ (curve x-1)^2 := by
  let S := Set.Icc b 1 ∩ {x : ℝ | e ≤ |x-a|}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  by_cases hem : S.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hs.exists_isMinOn hem
      ((curve_cont.sub continuous_const).pow 2).continuousOn
    have hy' : y ∈ Set.Icc b 1 ∧ e ≤ |y-a| := hy
    have hn : curve y ≠ 1 := by
      intro h
      have hya := hroot y ⟨hb.trans_le hy'.1.1,hy'.1.2⟩ h
      simpa [hya, not_le.mpr he] using hy'.2
    refine ⟨(curve y-1)^2, sq_pos_of_ne_zero (sub_ne_zero.mpr hn), ?_⟩
    intro x hx hxe
    exact hmin (show x ∈ S from ⟨hx,hxe⟩)
  · exact ⟨1,zero_lt_one,fun x hx hxe => False.elim (hem ⟨x,hx,hxe⟩)⟩

lemma limit_curve_power (l : ℕ) (hl : l=1 ∨ l=2)
    (hm : ∀ {n : ℕ}, l<n → avg n (fun w => moment n l (finalN w)) = 1) :
    Tendsto (fun n => avg n (fun w => (curve (ratio w))^l)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [eventually_ge_atTop (l+1), moment_approx_uniform l hl (ε/2) (by positivity)]
    with n hn happrox
  have h := avg_uniform_bound (n:=n) (by omega) (fun w => moment n l (finalN w))
    (fun w => (curve (ratio w))^l) (ε/2) (fun w => (happrox _ (finalN_le w)).le)
  rw [hm (by omega), abs_sub_comm] at h
  rw [Real.dist_eq]
  linarith

lemma mean_squared_residual
    (hm : ∀ {n l : ℕ}, l<n → avg n (fun w => moment n l (finalN w)) = 1) :
    Tendsto (fun n => avg n (fun w => (curve (ratio w)-1)^2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => avg n (fun w => curve (ratio w))) atTop (𝓝 1) := by
    simpa only [pow_one] using limit_curve_power 1 (Or.inl rfl) (fun h => hm h)
  have h2 := limit_curve_power 2 (Or.inr rfl) (fun h => hm h)
  have hlim := (h2.sub (h1.const_mul 2)).add (tendsto_const_nhds (x:=(1:ℝ)))
  norm_num at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  change avg n (fun w => curve (ratio w)^2) - 2*avg n (fun w => curve (ratio w))+1 = _
  calc
    _ = (avg n (fun w => curve (ratio w)^2) - 2*avg n (fun w => curve (ratio w)))
        + avg n (fun _ => 1) := by rw [avg_const (by omega : 0<n)]
    _ = _ := by
      rw [← avg_mul, ← avg_sub, ← avg_add]
      congr 1
      funext w
      ring

lemma convergence_at_root {a b : ℝ} (ha : a ∈ Set.Icc (1/2:ℝ) 1) (hb : 0<b)
    (hroot : ∀ x ∈ Set.Ioc (0:ℝ) 1, curve x = 1 → x = a)
    (hearly : Tendsto (fun n => fraction n (fun w => ratio w ≤ b)) atTop (𝓝 0))
    (hvar : Tendsto (fun n => avg n (fun w => (curve (ratio w)-1)^2)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => expectedN n / n) atTop (𝓝 a) := by
  classical
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨d, hd, hsep⟩ := curve_separation hb (show 0<ε/4 by positivity) hroot
  have hsmall := hearly.eventually_lt_const (show 0<ε/4 by positivity)
  have hres := hvar.eventually_lt_const (show 0<(ε/4)*d by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ), hsmall, hres] with n hn hs hv
  have hpos : 0<n := by omega
  let err := fun w : Word n => (curve (ratio w)-1)^2
  let low := fun w : Word n => if ratio w ≤ b then (1:ℝ) else 0
  have hpoint (w : Word n) : |ratio w-a| ≤ ε/4 + low w + (1/d)*err w := by
    have hw := ratio_mem hpos w
    have hbound : |ratio w-a| ≤ 1 := abs_le.mpr ⟨by linarith [hw.1,ha.2], by linarith [hw.2,ha.1]⟩
    have hnon : 0 ≤ (1/d)*err w := mul_nonneg (by positivity) (sq_nonneg _)
    by_cases hl : ratio w ≤ b
    · simp only [low, hl, if_true]
      linarith
    · simp only [low, hl, if_false, add_zero]
      by_cases hfar : ε/4 ≤ |ratio w-a|
      · have hle : 1 ≤ err w / d := (one_le_div hd).2 (hsep _ ⟨le_of_not_ge hl,hw.2⟩ hfar)
        rw [one_div, inv_mul_eq_div]
        linarith
      · linarith
  have hmean := (avg_abs (fun w : Word n => ratio w-a)).trans (avg_mono hpoint)
  rw [avg_sub, avg_const hpos, avg_add, avg_add, avg_mul, avg_const hpos] at hmean
  have heq : avg n low = fraction n (fun w => ratio w ≤ b) := rfl
  have hv' : avg n err / d < ε/4 := (div_lt_iff₀ hd).2 hv
  rw [heq, one_div, inv_mul_eq_div, avg_ratio] at hmean
  rw [Real.dist_eq]
  linarith

theorem solve_of_moments
    (hm : ∀ {n l : ℕ}, l<n → avg n (fun w => moment n l (finalN w)) = 1)
    (hearly : Tendsto (fun n => fraction n (fun w => ratio w ≤ 1/64)) atTop (𝓝 0)) :
    type_of% @OMA.S_mo_456826.main := by
  obtain ⟨a, ha, he, hroot⟩ := curve_root
  have hpos : 0 < 2*a := by linarith [ha.1]
  have hn : Real.exp (2*a) ≠ 0 := (Real.exp_pos _).ne'
  have hfixed : 1 - Real.exp (-(2*a)) = a := by
    unfold curve at he
    rw [Real.exp_neg]
    field_simp
    linarith
  have hc : 2*a/2 = a := by ring
  refine ⟨2*a, hpos, ?_, ?_⟩
  · rw [hc]
    exact hfixed
  · rw [hc]
    exact convergence_at_root ha (by norm_num : (0:ℝ)<1/64) hroot hearly (mean_squared_residual hm)

end CouponLimit

theorem OMA.solution : type_of% @OMA.S_mo_456826.main :=
  CouponLimit.solve_of_moments (fun h => CouponLimit.coupon_moment h)
    (CouponLimit.early_returns CouponLimit.coupon_stop_spec)
