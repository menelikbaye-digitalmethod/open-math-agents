import OMAStatements.S_mo_235585
import Mathlib

/-!
# Batched coupon collection with arbitrary quotas

For a nonempty set of deficient types, the probability that a batch covers it per coupon purchased is increasing with batch size. The batch operators commute. Summing their finite-horizon comparison and using the tail formula gives the comparison of expected purchase costs.
-/

section
open scoped ENNReal Classical
open Finset

namespace BatchQuota

abbrev Mask (n : ℕ) := Finset (Fin n)
abbrev Quota (n : ℕ) := Fin n → ℕ

def choices (n k : ℕ) : Finset (Mask n) := univ.powersetCard k

@[simp] lemma cardChoices (n k : ℕ) : (choices n k).card = n.choose k := by
  simp [choices]

def reduce {n : ℕ} (m : Quota n) (s : Mask n) : Quota n :=
  fun i => m i - if i ∈ s then 1 else 0

lemma reduceComm {n : ℕ} (m : Quota n) (s t : Mask n) :
    reduce (reduce m s) t = reduce (reduce m t) s := by
  ext i
  simp only [reduce]
  split_ifs <;> omega

noncomputable def fail {n : ℕ} (m : Quota n) : ℝ≥0∞ := if m = 0 then 0 else 1

noncomputable def K {n : ℕ} (k : ℕ) (f : Quota n → ℝ≥0∞) (m : Quota n) : ℝ≥0∞ :=
  (n.choose k : ℝ≥0∞)⁻¹ * ∑ s ∈ choices n k, f (reduce m s)

lemma Kmono {n : ℕ} (k : ℕ) {f g : Quota n → ℝ≥0∞} (h : ∀ m, f m ≤ g m) (m : Quota n) :
    K k f m ≤ K k g m := by
  exact mul_le_mul_right (Finset.sum_le_sum fun s _ => h (reduce m s)) _

lemma Kscale {n : ℕ} (k : ℕ) (a : ℝ≥0∞) (f : Quota n → ℝ≥0∞) (m : Quota n) :
    K k (fun v => a * f v) m = a * K k f m := by
  simp only [K, ← Finset.mul_sum]
  ac_rfl

lemma Kadd {n : ℕ} (k : ℕ) (f g : Quota n → ℝ≥0∞) (m : Quota n) :
    K k (fun v => f v + g v) m = K k f m + K k g m := by
  simp only [K, Finset.sum_add_distrib, mul_add]

lemma Kcomm {n : ℕ} (k l : ℕ) (f : Quota n → ℝ≥0∞) (m : Quota n) :
    K k (K l f) m = K l (K k f) m := by
  simp only [K, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [reduceComm m]
  ac_rfl

lemma Ktsum {n : ℕ} (k : ℕ) (f : ℕ → Quota n → ℝ≥0∞) (m : Quota n) :
    K k (fun v => ∑' t, f t v) m = ∑' t, K k (f t) m := by
  simp only [K, ENNReal.tsum_mul_left]
  congr 1
  induction choices n k using Finset.induction_on with
  | empty => simp
  | insert s S hs ih => simp [hs, ih, ENNReal.tsum_add]

lemma containing (n k : ℕ) (D : Mask n) :
    ((choices n k).filter (D ⊆ ·)).card * n.choose D.card = n.choose k * k.choose D.card := by
  by_cases h : D.card ≤ k
  · rw [choices, card_filter_powersetCard_subset _ _ _ (subset_univ _) h, card_univ, Fintype.card_fin]
    rw [Nat.choose_mul h, Nat.mul_comm]
  · have he : ((choices n k).filter (D ⊆ ·)) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      intro S hS
      rcases mem_filter.mp hS with ⟨hS, hD⟩
      exact h ((card_le_card hD).trans_eq (mem_powersetCard.mp hS).2)
    simp [he, Nat.choose_eq_zero_of_lt (by omega : k < D.card)]

lemma rateMono {k l d : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hd : 0 < d) :
    l * k.choose d ≤ k * l.choose d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hk.trans_le hkl).ne'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  apply Nat.le_of_mul_le_mul_right (c:=d+1)
  · rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.add_one_mul_choose_eq, ← Nat.add_one_mul_choose_eq,
      Nat.mul_left_comm (l+1) (k+1)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))
  · omega

noncomputable def failMean {n : ℕ} (k : ℕ) (m : Quota n) : ℝ :=
  (((choices n k).filter (fun s => reduce m s ≠ 0)).card : ℝ) / n.choose k

lemma Kfail {n : ℕ} (k : ℕ) (hk : k ≤ n) (m : Quota n) :
    K k fail m = ENNReal.ofReal (failMean k m) := by
  have hpos : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [failMean, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    div_eq_mul_inv, mul_comm]
  unfold K
  congr 1
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, fail]
  exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp_all

lemma failOne {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (m : Quota n) :
    (l-k : ℕ) * fail m + (k:ℝ≥0∞) * K l fail m ≤ (l:ℝ≥0∞) * K k fail m := by
  have hk' := hkl.trans hl
  have hpos (j : ℕ) (hj : j ≤ n) : 0 < (n.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hnn (j : ℕ) : 0 ≤ failMean j m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Kfail k hk', Kfail l hl]
  by_cases hz : m = 0
  · subst m
    have he (j : ℕ) : failMean j (0 : Quota n) = 0 := by simp [failMean, reduce,funext_iff]
    simp [he,fail]
  rw [fail, if_neg hz, mul_one]
  suffices he : ((l-k:ℕ):ℝ) + k * failMean l m ≤ l * failMean k m by
    have hc := ENNReal.ofReal_le_ofReal he
    simpa only [ENNReal.ofReal_add (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hnn l)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using hc
  have hpart (j : ℕ) :
      ((choices n j).filter (fun s => reduce m s = 0)).card +
        ((choices n j).filter (fun s => reduce m s ≠ 0)).card = n.choose j := by
    rw [Finset.card_filter_add_card_filter_not,cardChoices]
  by_cases high : ∃ i, 2 ≤ m i
  · obtain ⟨i,hi⟩ := high
    have hn (S : Mask n) : reduce m S ≠ 0 := by
      intro h
      have hu := congrFun h i
      simp only [reduce, Pi.zero_apply] at hu
      split_ifs at hu <;> omega
    have he (j : ℕ) (hj : j ≤ n) : failMean j m = 1 := by
      simp [failMean, hn, (hpos j hj).ne']
    rw [he l hl,he k hk',Nat.cast_sub hkl]
    linarith
  let D : Mask n := univ.filter (fun i => m i ≠ 0)
  have hD : 0 < D.card := by
    apply Finset.card_pos.mpr
    by_contra! hempty
    apply hz
    ext i
    by_contra! hi
    have hmem : i ∈ D := mem_filter.mpr ⟨mem_univ _,hi⟩
    simp [hempty] at hmem
  have doneS (S : Mask n) : reduce m S = 0 ↔ D ⊆ S := by
    constructor
    · intro h i hi
      have hp := (mem_filter.mp hi).2
      have hr := congrFun h i
      by_contra hni
      simp [reduce,hni,hp] at hr
    · intro h
      ext i
      by_cases hi : m i = 0
      · simp [reduce,hi]
      · have hS := h (mem_filter.mpr ⟨mem_univ i,hi⟩)
        have hb : ¬ 2 ≤ m i := fun hmi => high ⟨i,hmi⟩
        simp [reduce,hS]; omega
  have hdpos := hpos D.card (by simpa using Finset.card_le_univ D)
  have rate (j : ℕ) (hj : j ≤ n) : failMean j m = 1 - (j.choose D.card : ℝ) / n.choose D.card := by
    have hp := hpart j
    have heq : (choices n j).filter (fun s => reduce m s = 0) =
        (choices n j).filter (D ⊆ ·) := Finset.filter_congr fun s _ => doneS s
    rw [heq] at hp
    have hp' : (((choices n j).filter (D ⊆ ·)).card : ℝ) +
        (((choices n j).filter (fun s => reduce m s ≠ 0)).card : ℝ) = n.choose j := by exact_mod_cast hp
    have hc : (((choices n j).filter (D ⊆ ·)).card : ℝ) * n.choose D.card =
        (n.choose j : ℝ) * j.choose D.card := by exact_mod_cast containing n j D
    unfold failMean
    field_simp [(hpos j hj).ne',hdpos.ne']
    nlinarith [congrArg (fun x : ℝ => x*(n.choose D.card : ℝ)) hp']
  rw [rate k hk',rate l hl,Nat.cast_sub hkl]
  have hmono : (l:ℝ) * k.choose D.card ≤ (k:ℝ) * l.choose D.card := by exact_mod_cast rateMono hk hkl hD
  field_simp [hdpos.ne']
  linarith

end BatchQuota
end

section
open scoped ENNReal Classical
open Finset

namespace BatchQuota

noncomputable def tail {n : ℕ} (k : ℕ) : ℕ → Quota n → ℝ≥0∞
  | 0 => fail
  | t+1 => K k (tail k t)

noncomputable def V {n : ℕ} (k : ℕ) (m : Quota n) : ℝ≥0∞ := ∑' t : ℕ, tail k t m

lemma Vrec {n : ℕ} (k : ℕ) (m : Quota n) : V k m = fail m + K k (V k) m := by
  unfold V
  rw [Ktsum]
  exact tsum_eq_zero_add' ENNReal.summable

lemma stepCmp {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (t : ℕ) (m : Quota n) :
    ((l-k : ℕ):ℝ≥0∞) * tail k t m + (k:ℝ≥0∞) * K l (tail k t) m ≤
      (l:ℝ≥0∞) * K k (tail k t) m := by
  induction t generalizing m with
  | zero => exact failOne hk hkl hl m
  | succ t ih =>
    have he := Kmono k ih m
    simp only [Kadd,Kscale] at he
    simpa only [tail,Kcomm l k (tail k t)] using he

lemma totalCmp {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (m : Quota n) :
    ((l-k : ℕ):ℝ≥0∞) * V k m + (k:ℝ≥0∞) * K l (V k) m ≤
      (l:ℝ≥0∞) * K k (V k) m := by
  have he := ENNReal.tsum_le_tsum fun t => stepCmp hk hkl hl t m
  unfold V
  rw [Ktsum, Ktsum]
  simpa only [ENNReal.tsum_add,ENNReal.tsum_mul_left] using he

lemma potential {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (m : Quota n) :
    (l:ℝ≥0∞)*fail m + (k:ℝ≥0∞)*K l (V k) m ≤ (k:ℝ≥0∞)*V k m := by
  by_cases hv : V k m = ∞
  · simp [hv, ENNReal.mul_top, hk.ne']
  let a := ((l-k:ℕ):ℝ≥0∞)
  have ha : a+(k:ℝ≥0∞) = l := by
    dsimp [a]
    exact_mod_cast Nat.sub_add_cancel hkl
  apply ENNReal.le_of_add_le_add_left (a:=a*V k m) (ENNReal.mul_ne_top (by simp [a]) hv)
  calc
    _ = (l:ℝ≥0∞)*fail m + (a*V k m + (k:ℝ≥0∞)*K l (V k) m) := by ac_rfl
    _ ≤ (l:ℝ≥0∞)*fail m + (l:ℝ≥0∞)*K k (V k) m :=
      add_le_add le_rfl (totalCmp hk hkl hl m)
    _ = (l:ℝ≥0∞)*V k m := by rw [← mul_add, ← Vrec]
    _ = _ := by rw [← add_mul, ha]

lemma Ksum {n : ℕ} (k : ℕ) (f : ℕ → Quota n → ℝ≥0∞) (T : ℕ) (m : Quota n) :
    K k (fun v => ∑ t ∈ range T, f t v) m = ∑ t ∈ range T, K k (f t) m := by
  simp only [K, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma finiteCmp {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (T : ℕ) (m : Quota n) :
    (∑ t ∈ range T, (l:ℝ≥0∞)*tail l t m) ≤ (k:ℝ≥0∞)*V k m := by
  induction T generalizing m with
  | zero => simp
  | succ T ih =>
    have he := Kmono l ih m
    simp only [Ksum,Kscale] at he
    rw [Finset.sum_range_succ']
    exact (add_le_add he le_rfl).trans (by simpa only [tail, add_comm] using potential hk hkl hl m)

lemma meanCmp {n k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) (hl : l ≤ n) (m : Quota n) :
    (l:ℝ≥0∞)*V l m ≤ (k:ℝ≥0∞)*V k m := by
  change (l:ℝ≥0∞)*(∑' t, tail l t m) ≤ _
  rw [← ENNReal.tsum_mul_left, ENNReal.tsum_eq_iSup_nat]
  exact iSup_le fun T => finiteCmp hk hkl hl T m

end BatchQuota
end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Classical
open OMA.S_mo_235585

namespace BatchQuota

def asMask {n : ℕ} (x : Fin n → Bool) : Mask n := Finset.univ.filter fun i => x i = true
def asBits {n : ℕ} (s : Mask n) : Fin n → Bool := fun i => decide (i ∈ s)

@[simp] lemma maskBits {n : ℕ} (s : Mask n) : asMask (asBits s) = s := by
  ext i; simp [asMask,asBits]

lemma maskEq {n : ℕ} (x : Fin n → Bool) (s : Mask n) : asMask x = s ↔ x = asBits s := by
  constructor
  · rintro rfl; ext i; simp [asBits,asMask]
  · rintro rfl; simp

noncomputable def mass (n k : ℕ) (s : Mask n) : ℝ≥0∞ :=
  if s.card=k then (n.choose k : ℝ≥0∞)⁻¹ else 0

lemma allSubsets {n : ℕ} (k : ℕ) (f : Mask n → ℝ≥0∞) :
    (∑ s, mass n k s * f s) = (n.choose k : ℝ≥0∞)⁻¹ * ∑ s ∈ choices n k, f s := by
  classical
  have he : Finset.univ.filter (fun s : Mask n => s.card=k) = choices n k := by
    ext s; simp [choices]
  simp only [mass,ite_mul,zero_mul,← Finset.sum_filter,he,Finset.mul_sum]

def remaining {n t : ℕ} (m : Quota n) (x : Fin t → Mask n) : Quota n :=
  fun i => m i - ∑ j, (if i ∈ x j then 1 else 0)

lemma remainCons {n t : ℕ} (m : Quota n) (s : Mask n) (x : Fin t → Mask n) :
    remaining m (Fin.cons s x) = remaining (reduce m s) x := by
  funext i
  simp only [remaining,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ, reduce,Nat.sub_sub]

lemma sumWords {n t : ℕ} (f : (Fin (t+1) → Mask n) → ℝ≥0∞) :
    ∑ x, f x = ∑ s : Mask n, ∑ y : Fin t → Mask n, f (Fin.cons s y) := by
  rw [← (Fin.consEquiv (fun _ : Fin (t+1) => Mask n)).sum_comp f]
  exact Fintype.sum_prod_type _

lemma wordMean {n : ℕ} (k t : ℕ) (m : Quota n) :
    (∑ x : Fin t → Mask n, (∏ i, mass n k (x i))*fail (remaining m x)) = tail k t m := by
  classical
  induction t generalizing m with
  | zero =>
    have h0 (x : Fin 0 → Mask n) : remaining m x = m := by funext i; simp [remaining]
    simp [h0,tail]
  | succ t ih =>
    rw [sumWords]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, remainCons,mul_assoc,
      ← Finset.mul_sum,ih]
    exact allSubsets k _

variable {n k : ℕ} {Ω : Type*} [MeasureSpace Ω]
variable {B : ℕ → Ω → Fin n → Bool}

def word (B : ℕ → Ω → Fin n → Bool) (t : ℕ) (w : Ω) : Fin t → Mask n :=
  fun i => asMask (B i.val w)

omit [MeasureSpace Ω] in
lemma atomEq (t : ℕ) (x : Fin t → Mask n) :
    {w | word B t w = x} = ⋂ i : Fin t, (B i.val) ⁻¹' {asBits (x i)} := by
  ext w
  simp only [word,Set.mem_ofPred_eq,funext_iff,Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff,
    maskEq]

lemma msAtom (hb : IsUniformBatches n k B) (t : ℕ) (x : Fin t → Mask n) :
    MeasurableSet {w | word B t w = x} := by
  rw [atomEq]
  exact MeasurableSet.iInter fun i => (hb.1 i.val) (measurableSet_singleton _)

lemma atomProb (hb : IsUniformBatches n k B) (t : ℕ) (x : Fin t → Mask n) :
    (ℙ : Measure Ω) {w | word B t w = x} = ∏ i, mass n k (x i) := by
  rw [atomEq]
  have hi := hb.2.1.precomp (g:=fun i : Fin t => i.val) Fin.val_injective
  rw [hi.meas_iInter (fun i => ⟨{asBits (x i)}, measurableSet_singleton _,rfl⟩)]
  apply Finset.prod_congr rfl
  intro i _
  change (ℙ : Measure Ω) {w | B i.val w = asBits (x i)} = _
  rw [hb.2.2]
  change (if (asMask (asBits (x i))).card = k then _ else _) = _
  rw [maskBits]
  rfl

lemma integralWord (hb : IsUniformBatches n k B) (t : ℕ) (f : (Fin t → Mask n) → ℝ≥0∞) :
    (∫⁻ w, f (word B t w)) = ∑ x, (∏ i, mass n k (x i)) * f x := by
  classical
  let F (x : Fin t → Mask n) := ({w | word B t w = x} : Set Ω).indicator (fun _ => f x)
  have expand (w : Ω) : f (word B t w) = ∑ x, F x w := by
    simp [F,Set.indicator_apply]
  simp_rw [expand]
  rw [lintegral_finsetSum Finset.univ (fun x _ => measurable_const.indicator (msAtom hb t x))]
  apply Finset.sum_congr rfl
  intro x _
  change (∫⁻ w, {w | word B t w = x}.indicator (fun _ => f x) w) = _
  rw [lintegral_indicator_const (msAtom hb t x), atomProb hb]
  exact mul_comm _ _

end BatchQuota
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open OMA.S_mo_235585

namespace BatchQuota

/-- Count the unsuccessful prefixes up to the first success, including the infinite case. -/
lemma firstSuccess (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ {s t}, s ≤ t → p s → p t) :
    ((⨅ (t : ℕ) (_ : p t), (t : ℕ∞)) : ℕ∞).toENNReal =
      ∑' t : ℕ, if p t then (0 : ℝ≥0∞) else 1 := by
  classical
  by_cases h : ∃ t, p t
  · let T := Nat.find h
    have hT : p T := Nat.find_spec h
    have hmin {t : ℕ} (ht : p t) : T ≤ t := Nat.find_min' h ht
    have hval : (⨅ (t : ℕ) (_ : p t), (t : ℕ∞)) = T := by
      apply le_antisymm
      · exact (iInf_le _ T).trans (iInf_le _ hT)
      · exact le_iInf fun t => le_iInf fun ht => by exact_mod_cast hmin ht
    rw [hval, ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range T)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun t ht =>
          if_neg fun hpt => (Finset.mem_range.mp ht).not_ge (hmin hpt))]
      simp
    · intro t ht
      exact if_pos (hp (Nat.le_of_not_gt (fun hlt => ht (Finset.mem_range.mpr hlt))) hT)
  · have noHit (t : ℕ) : ¬ p t := fun ht => h ⟨t,ht⟩
    simp [noHit, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

def reached {n : ℕ} {Ω : Type*} (m : Fin n → ℕ) (B : ℕ → Ω → Fin n → Bool)
    (w : Ω) (t : ℕ) : Prop :=
  ∀ i, m i ≤ ((Finset.range t).filter fun s => B s w i = true).card

lemma reached_mono {n : ℕ} {Ω : Type*} (m : Fin n → ℕ) (B : ℕ → Ω → Fin n → Bool)
    (w : Ω) {s t : ℕ} (hst : s ≤ t) (hs : reached m B w s) : reached m B w t :=
  fun i => (hs i).trans (Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_mono hst)))

end BatchQuota
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
open OMA.S_mo_235585

namespace BatchQuota

variable {n k : ℕ} {Ω : Type*} {B : ℕ → Ω → Fin n → Bool}

lemma remainingEq (m : Quota n) (w : Ω) (t : ℕ) :
    remaining m (word B t w) = 0 ↔ reached m B w t := by
  have count (i : Fin n) :
      (∑ j : Fin t, if i ∈ word B t w j then 1 else 0) =
        ((Finset.range t).filter fun s => B s w i = true).card := by
    simp only [word,asMask,Finset.mem_filter,Finset.mem_univ,true_and, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun s => if B s w i then 1 else 0) t
  simp only [funext_iff,remaining,Pi.zero_apply,Nat.sub_eq_zero_iff_le,count,reached]

lemma batchesSeries (m : Quota n) (w : Ω) :
    (batchesNeeded m B w : ℝ≥0∞) = ∑' t : ℕ, fail (remaining m (word B t w)) := by
  classical
  exact (firstSuccess (reached m B w) (reached_mono m B w)).trans (tsum_congr fun t => by
    simp only [fail,remainingEq])

variable [MeasureSpace Ω]

lemma measurableCost (hb : IsUniformBatches n k B) (m : Quota n) (t : ℕ) :
    Measurable (fun w => fail (remaining m (word B t w))) := by
  let _ : MeasurableSpace (Fin t → Mask n) := ⊤
  let _ : DiscreteMeasurableSpace (Fin t → Mask n) := ⟨fun _ => trivial⟩
  have hw : Measurable (word B t) := measurable_to_countable' (msAtom hb t)
  exact (measurable_of_finite (fun x => fail (remaining m x))).comp hw

lemma meanBatches (hb : IsUniformBatches n k B) (m : Quota n) :
    (∫⁻ w, (batchesNeeded m B w : ℝ≥0∞)) = V k m := by
  simp_rw [batchesSeries]
  rw [lintegral_tsum (fun t => (measurableCost hb m t).aemeasurable)]
  exact tsum_congr fun t => (integralWord hb t (fun x => fail (remaining m x))).trans (wordMean k t m)

end BatchQuota

theorem OMA.solution : type_of% @OMA.S_mo_235585.main := by
  intro n m k l hk hkl hl Ω Ω' _ _ _ _ B B' hb hb'
  rw [lintegral_const_mul' _ _ (by simp),lintegral_const_mul' _ _ (by simp),
    BatchQuota.meanBatches hb', BatchQuota.meanBatches hb]
  exact BatchQuota.meanCmp hk hkl hl m
end
