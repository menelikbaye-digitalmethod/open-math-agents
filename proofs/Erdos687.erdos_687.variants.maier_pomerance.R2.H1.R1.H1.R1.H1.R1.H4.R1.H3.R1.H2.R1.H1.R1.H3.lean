import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib
/-! # Separation and terminal-gap stability in continuous prime-history boxes -/
-- Credit: @carterleffen

open Real Set MeasureTheory Filter
open scoped ENNReal Topology
namespace CompactPrimeBoxTransport

def offset {n : ℕ} (δ : ℝ) (i : Fin n) : ℝ := ((n:ℝ)-i.1)*δ

noncomputable def place {n : ℕ} (δ : ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  log (exp (y i)+offset δ i)

lemma offset_bounds {n : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (i : Fin n) :
    0 ≤ offset δ i ∧ offset δ i ≤ (n:ℝ)*δ := by
  have hi : (i.val:ℝ) ≤ (n:ℝ) := by exact_mod_cast i.isLt.le
  exact ⟨mul_nonneg (sub_nonneg.mpr hi) hd,mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) i.1]) hd⟩

theorem exp_place {n : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (y : Fin n → ℝ) (i : Fin n) :
    exp (place δ y i) = exp (y i)+offset δ i := exp_log (add_pos_of_pos_of_nonneg (exp_pos _) (offset_bounds hd i).1)

lemma offset_sep {n : ℕ} {δ : ℝ} (hd : 0 ≤ δ) {i j : Fin n} (hij : i<j) :
    offset δ j + δ ≤ offset δ i := by
  have h : (i.1:ℝ)+1 ≤ (j.1:ℝ) := by exact_mod_cast (show i.1+1≤j.1 from hij)
  unfold offset
  nlinarith only [mul_le_mul_of_nonneg_right h hd]

theorem separated {n : ℕ} {δ : ℝ} (hd : 0 ≤ δ) {y : Fin n → ℝ} (h : Antitone y)
    {i j : Fin n} (hij : i<j) : exp (place δ y j)+δ ≤ exp (place δ y i) := by
  rw [exp_place hd,exp_place hd]
  linarith only [offset_sep hd hij,exp_le_exp.mpr (h hij.le)]

private noncomputable def jac {n : ℕ} (δ : ℝ) (y : Fin n → ℝ) (i : Fin n) :=
  exp (y i)/(exp (y i)+offset δ i)

private noncomputable def deriv {n : ℕ} (δ : ℝ) (y : Fin n → ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight (jac δ y i)).comp (ContinuousLinearMap.proj i)

private lemma place_deriv {n : ℕ} {δ : ℝ} (hd : 0≤δ) (y : Fin n → ℝ) :
    HasFDerivAt (place δ) (deriv δ y) y := by
  apply hasFDerivAt_pi.mpr
  intro i
  have h := ((Real.hasDerivAt_exp (y i)).add_const (offset δ i)).log
    (add_pos_of_pos_of_nonneg (exp_pos _) (offset_bounds hd i).1).ne'
  exact (h.hasFDerivAt.comp y (hasFDerivAt_apply (𝕜:=ℝ) i y) : HasFDerivAt ((fun t : ℝ => log (exp t+offset δ i)) ∘ (fun p : Fin n → ℝ => p i)) _ _)

private lemma place_inj {n : ℕ} {δ : ℝ} (hd : 0≤δ) : Function.Injective (@place n δ) := by
  intro x y he
  funext i
  apply exp_injective
  have h := congrArg (fun f : Fin n → ℝ => exp (f i)) he
  simp only [exp_place hd] at h
  linarith only [h]

private lemma jac_lower {n : ℕ} {δ : ℝ} (hd : 0≤δ) {y : Fin n → ℝ}
    (hy : ∀ i,0 ≤ y i) (i : Fin n) : 1-(n:ℝ)*δ ≤ jac δ y i := by
  unfold jac
  have ha := offset_bounds hd i
  have hx : 1 ≤ exp (y i) := one_le_exp (hy i)
  apply (le_div_iff₀ (by linarith : 0<exp (y i)+offset δ i)).mpr
  have hh : (n:ℝ)*δ*(exp (y i)+offset δ i) ≥ (n:ℝ)*δ :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  linarith only [hh,ha.2]

theorem place_lintegral {n : ℕ} {δ : ℝ} (hd : 0≤δ) (hdn : (n:ℝ)*δ ≤ 1)
    {s : Set (Fin n → ℝ)} (hs : MeasurableSet s) (hpos : ∀ y ∈ s,∀ i,0≤y i)
    (F : (Fin n → ℝ) → ℝ≥0∞) :
    ENNReal.ofReal ((1-(n:ℝ)*δ)^n) * (∫⁻ y in s,F (place δ y)) ≤
      ∫⁻ y in place δ '' s,F y := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun y _ => (place_deriv hd y).hasFDerivWithinAt) (place_inj hd).injOn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hs
  intro y hy
  apply mul_le_mul_of_nonneg_right _ bot_le
  apply ENNReal.ofReal_le_ofReal
  rw [deriv,ContinuousLinearMap.det_pi]
  simp only [ContinuousLinearMap.det_smulRight,one_apply_eq_self,one_mul]
  apply le_trans _ (le_abs_self _)
  calc
    _ = ∏ _ : Fin n,(1-(n:ℝ)*δ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr hdn)
      (fun i _ => jac_lower hd (hpos y hy) i)

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

def err (N : ℕ) (η : ℝ) := (3*(N:ℝ)+1)*η
def budget (N : ℕ) (η : ℝ) := ((N:ℝ)+2)*err N η

def gap {n : ℕ} (R : ℝ) (u : Fin n → ℝ) (s : Finset (Fin n)) := R - ∑ i ∈ s,u i

def gates {n : ℕ} (R : ℝ) (u : Fin n → ℝ) := ∀ i : Fin n,
  Even (i.val+1) → 2*u i ≤ gap R u (Finset.univ.filter (· ≤ i))

private lemma partial_err {n N : ℕ} (hn : n≤N) {a v : Fin n → ℝ} {d : ℝ}
    (hd : 0≤d) (h : ∀ i,|v i-a i|≤d) (s : Finset (Fin n)) :
    |(∑ i ∈ s,v i) - ∑ i ∈ s,a i| ≤ (N:ℝ)*d := by
  rw [←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum (fun i (_ : i ∈ s) => h i)).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hd
  exact_mod_cast (s.card_le_univ.trans (by simpa using hn : Fintype.card (Fin n) ≤ N))

theorem perturb {n N : ℕ} (hn : n≤N) {R η : ℝ} (hη : 0<η) {y v : Fin n → ℝ}
    (hy : Antitone y) (hgate : gates (R-budget N η) (fun i => exp (y i)))
    (hv : ∀ i, |v i-exp (place (3*η) y i)| ≤ η) :
    StrictAnti v ∧ gates R v ∧
      |gap R v Finset.univ - gap (R-budget N η) (fun i => exp (y i)) Finset.univ| ≤
        2*budget N η := by
  have hδ : 0≤3*η := by linarith
  have hN : (n:ℝ)≤N := by exact_mod_cast hn
  have he : 0 ≤ err N η := by unfold err; positivity
  have hd (i : Fin n) : |v i-exp (y i)| ≤ err N η := by
    have hi := abs_le.mp (hv i)
    rw [exp_place hδ] at hi
    have ha := offset_bounds hδ i
    unfold err
    apply abs_le.mpr
    constructor <;> nlinarith only [hi.1,hi.2,ha.1,ha.2,
      mul_le_mul_of_nonneg_right hN hδ, Nat.cast_nonneg (α:=ℝ) N,hη.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hη.le]
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have hi := abs_le.mp (hv i)
    have hj := abs_le.mp (hv j)
    linarith only [hi.1,hj.2,separated hδ hy hij,hη]
  · intro i hi
    have hs := abs_le.mp (partial_err hn he hd (Finset.univ.filter (· ≤ i)))
    have hh := hgate i hi
    have ha := abs_le.mp (hd i)
    unfold gap at hh ⊢
    unfold budget at hh
    linarith only [hs.2,hh,ha.2]
  · have hs := abs_le.mp (partial_err hn he hd Finset.univ)
    have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) he
    unfold gap budget
    apply abs_le.mpr
    constructor <;> linarith only [hs.1,hs.2,he,hx]

theorem bernoulli {n N : ℕ} (hn : n≤N) {η : ℝ} (hη : 0≤η) (hN : N*(3*η)≤1) :
    1-3*(N:ℝ)^2*η ≤ (1-n*(3*η))^n := by
  have h : (n:ℝ)≤N := by exact_mod_cast hn
  have hc := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 3*η)
  have hs : (n:ℝ)^2 ≤ (N:ℝ)^2 := by gcongr
  have hh := one_add_mul_le_pow (a:=-((n:ℝ)*(3*η))) (by linarith : -2 ≤ -((n:ℝ)*(3*η))) n
  rw [←sub_eq_add_neg] at hh
  apply le_trans _ hh
  nlinarith only [mul_le_mul_of_nonneg_right hs hη]

def hi (P : Finset ℕ) (a : ℕ → ℝ) (L : ℝ) (p : ℕ) := L - ∑ q ∈ P.filter (p < ·),a q
def cell (P : Finset ℕ) (a : ℕ → ℝ) (L : ℝ) (p : ℕ) := Ioc (hi P a L p - a p) (hi P a L p)

theorem covers (P : Finset ℕ) (a : ℕ → ℝ) (L t : ℝ)
    (ht : t ∈ Ioc (L-∑ q ∈ P,a q) L) : ∃ p ∈ P,t ∈ cell P a L p := by
  classical
  induction P using Finset.induction_on_min with
  | empty => simp at ht
  | insert p P hlt ih =>
    have hp : p ∉ P := fun h => lt_irrefl _ (hlt _ h)
    rw [Finset.sum_insert hp] at ht
    by_cases h : L-∑ q ∈ P,a q < t
    · obtain ⟨q,hq,hq'⟩ := ih ⟨h,ht.2⟩
      refine ⟨q,Finset.mem_insert_of_mem hq,?_⟩
      have hqp := (hlt q hq).not_gt
      simpa [cell,hi, Finset.filter_insert,hqp] using hq'
    · refine ⟨p,Finset.mem_insert_self _ _,?_⟩
      have hfilter : P.filter (p < ·) = P := Finset.filter_true_of_mem hlt
      simp only [cell,hi,Finset.filter_insert,lt_irrefl,if_false,hfilter,mem_Ioc]
      refine ⟨?_,le_of_not_gt h⟩
      linarith only [ht.1]

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

def tuples (P : Finset ℕ) (n : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset (fun _ => P)

noncomputable def eligible (P : Finset ℕ) (n : ℕ) (e : ℕ → ℝ) (R a b : ℝ) : Finset (Fin n → ℕ) := by
  classical
  exact (tuples P n).filter fun p => StrictAnti (e ∘ p) ∧ gates R (e ∘ p) ∧
    gap R (e ∘ p) Finset.univ ∈ Icc a b

def box {n : ℕ} (P : Finset ℕ) (a : ℕ → ℝ) (L : ℝ) (p : Fin n → ℕ) :=
  Set.univ.pi (fun i => cell P a L (p i))

private lemma volume_box {n : ℕ} (P : Finset ℕ) (w : ℕ → ℝ) (L : ℝ) (p : Fin n → ℕ) :
    volume (box P w L p) = ∏ i,ENNReal.ofReal (w (p i)) := by
  rw [box,volume_pi_pi]
  simp only [cell,Real.volume_Ioc,sub_sub_cancel]

noncomputable def count (P : Finset ℕ) (w e : ℕ → ℝ) (n : ℕ) (R a b : ℝ) :=
  ∑ p ∈ eligible P n e R a b,∏ i,ENNReal.ofReal (w (p i))

def domain (n : ℕ) (R U a b : ℝ) : Set (Fin n → ℝ) := {y |
  Antitone y ∧ (∀ i,2 ≤ exp (y i) ∧ exp (y i) ≤ U) ∧ gates R (fun i => exp (y i)) ∧
    gap R (fun i => exp (y i)) Finset.univ ∈ Icc a b}

private lemma mAll {ι α : Type*} [Countable ι] [MeasurableSpace α] {p : ι → α → Prop}
    (h : ∀ i,MeasurableSet {x | p i x}) : MeasurableSet {x | ∀ i,p i x} := by
  simpa only [Set.ofPred_forall] using MeasurableSet.iInter h

private lemma mIf {α : Type*} [MeasurableSpace α] (c : Prop) {p : α → Prop}
    (h : MeasurableSet {x | p x}) : MeasurableSet {x | c → p x} := by
  by_cases hc : c <;> simp [hc,h]

theorem domain_measurable (n : ℕ) (R U a b : ℝ) : MeasurableSet (domain n R U a b) := by
  have hm : MeasurableSet {y : Fin n → ℝ | Antitone y} := by
    change MeasurableSet {y : Fin n → ℝ | ∀ i j : Fin n, i≤j → y j≤y i}
    exact mAll fun i => mAll fun j =>
      mIf _ (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))
  have hg (s : Finset (Fin n)) : Measurable (fun y : Fin n → ℝ => gap R (fun i => exp (y i)) s) := by
    unfold gap
    fun_prop
  apply hm.inter
  apply MeasurableSet.inter
  · exact mAll fun i => (measurableSet_le measurable_const (Real.measurable_exp.comp (measurable_pi_apply i))).inter
      (measurableSet_le (Real.measurable_exp.comp (measurable_pi_apply i)) measurable_const)
  apply MeasurableSet.inter
  · exact mAll fun i => mIf _
      (measurableSet_le (measurable_const.mul (Real.measurable_exp.comp (measurable_pi_apply i))) (hg _))
  · exact hg _ measurableSet_Icc

theorem finite_lower (P : Finset ℕ) (w e : ℕ → ℝ) {n N : ℕ} (hn : n≤N)
    {R U a b L η : ℝ} (hη : 0<η) (hN : (N:ℝ)*(3*η) ≤ 1)
    (hlo : exp (L-∑ q ∈ P,w q) < 2+3*η)
    (hhi : U+N*(3*η) ≤ exp L)
    (hc : ∀ p ∈ P,∀ t ∈ cell P w L p,|e p-exp t|≤η) :
    ENNReal.ofReal (1-3*(N:ℝ)^2*η) *
      volume (domain n (R-budget N η) U (a+2*budget N η) (b-2*budget N η)) ≤
      count P w e n R a b := by
  classical
  let s := domain n (R-budget N η) U (a+2*budget N η) (b-2*budget N η)
  have hδ : 0≤3*η := by positivity
  have hN' : (n:ℝ) ≤ N := by exact_mod_cast hn
  have hdn := (mul_le_mul_of_nonneg_right hN' hδ).trans hN
  have hypos (y) (hy : y ∈ s) (i : Fin n) : 0≤y i := by
    have h := (hy.2.1 i).1
    exact Real.one_le_exp_iff.mp (by linarith)
  have himg : place (3*η) '' s ⊆ ⋃ p ∈ eligible P n e R a b,box P w L p := by
    rintro _ ⟨y,hy,rfl⟩
    have hp (i : Fin n) : ∃ p ∈ P, place (3*η) y i ∈ cell P w L p := by
      apply covers
      constructor
      · apply exp_lt_exp.mp
        rw [exp_place hδ]
        have hi : (i.1:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast i.isLt
        have hoff : 3*η ≤ offset (3*η) i := by unfold offset; nlinarith only [mul_le_mul_of_nonneg_right hi hδ]
        linarith only [hlo,(hy.2.1 i).1,hoff]
      · apply exp_le_exp.mp
        rw [exp_place hδ]
        linarith only [hhi,(hy.2.1 i).2,(offset_bounds hδ i).2,mul_le_mul_of_nonneg_right hN' hδ]
    choose p hP hcell using hp
    have hpert := perturb hn hη hy.1 hy.2.2.1 (v:=e ∘ p) (fun i => hc _ (hP i) _ (hcell i))
    have hel : p ∈ eligible P n e R a b := by
      apply Finset.mem_filter.mpr
      refine ⟨Fintype.mem_piFinset.mpr hP,hpert.1,hpert.2.1,?_⟩
      have h1 := abs_le.mp hpert.2.2
      have h2 := hy.2.2.2
      exact ⟨by linarith only [h1.1,h2.1],by linarith only [h1.2,h2.2]⟩
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hel,Set.mem_univ_pi.mpr hcell⟩⟩
  have h := place_lintegral hδ hdn (domain_measurable ..) hypos (fun _ => 1)
  simp only [setLIntegral_const,one_mul] at h
  apply (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (bernoulli hn hη.le hN)) bot_le).trans
  apply h.trans
  apply (measure_mono himg).trans
  apply (measure_biUnion_finset_le ..).trans
  exact le_of_eq (Finset.sum_congr rfl (fun p _ => volume_box P w L p))

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

def domainMin (ℓ : ℝ) (n : ℕ) (R U a b : ℝ) : Set (Fin n → ℝ) := {y |
  Antitone y ∧ (∀ i,ℓ ≤ exp (y i) ∧ exp (y i) ≤ U) ∧ gates R (fun i => exp (y i)) ∧
    gap R (fun i => exp (y i)) Finset.univ ∈ Icc a b}

private lemma cell_order {P : Finset ℕ} {w : ℕ → ℝ} {p q : ℕ} {L : ℝ}
    (hw : ∀ r ∈ P,0≤w r) (hq : q∈P) (hpq : p<q) : hi P w L p ≤ hi P w L q-w q := by
  have hs : insert q (P.filter (q < ·)) ⊆ P.filter (p < ·) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with he|he
    · exact he ▸ Finset.mem_filter.mpr ⟨hq,hpq⟩
    · obtain ⟨hk,hk'⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hk,hpq.trans hk'⟩
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f:=w) hs
    (fun k hk _ => hw k (Finset.mem_filter.mp hk).1)
  rw [Finset.sum_insert (by simp)] at hh
  unfold hi
  linarith

private lemma cells_disjoint {P : Finset ℕ} {w : ℕ → ℝ} {L : ℝ}
    (hw : ∀ r ∈ P,0≤w r) {p q : ℕ} (hp : p∈P) (hq : q∈P) (hne : p≠q) :
    Disjoint (cell P w L p) (cell P w L q) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact (not_lt_of_ge ((hx.2).trans (cell_order hw hq hh))) hy.1
  · exact (not_lt_of_ge ((hy.2).trans (cell_order hw hp hh))) hx.1

theorem finite_upper (P : Finset ℕ) (w e : ℕ → ℝ) {n N : ℕ} (hn : n≤N)
    {R a b L η : ℝ} (hη : 0≤η) (hw : ∀ p ∈ P,0≤w p) (he : StrictMonoOn e P)
    (he2 : ∀ p ∈ P,2≤e p)
    (hc : ∀ p ∈ P,∀ t ∈ cell P w L p,|e p-exp t|≤η) :
    count P w e n R a b ≤ volume
      (domainMin (2-η) n (R+(N+2)*η) (exp L) (a-2*(N+2)*η) (b+2*(N+2)*η)) := by
  classical
  let A := eligible P n e R a b
  have hP {p : Fin n → ℕ} (hp : p∈A) (i : Fin n) : p i ∈ P :=
    Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1 i
  have hdisj : Set.PairwiseDisjoint (A : Set (Fin n → ℕ)) (box P w L) := by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact Set.disjoint_left.mp (cells_disjoint hw (hP hp i) (hP hq i) hi) (Set.mem_univ_pi.mp hx i) (Set.mem_univ_pi.mp hy i)
  have hmeas (p : Fin n → ℕ) : MeasurableSet (box P w L p) := by
    exact MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ioc)
  calc
    _ = volume (⋃ p ∈ A,box P w L p) := by
      rw [measure_biUnion_finset hdisj (fun p _ => hmeas p)]
      apply Finset.sum_congr rfl
      intro p _
      exact (volume_box P w L p).symm
    _ ≤ _ := by
      apply measure_mono
      intro y hy
      obtain ⟨p,hp'⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hp,hy'⟩ := Set.mem_iUnion.mp hp'
      have ht := Set.mem_univ_pi.mp hy'
      obtain ⟨_,hanti,hg,hr⟩ := Finset.mem_filter.mp hp
      have hdiff (i : Fin n) : |exp (y i) - e (p i)| ≤ η := by
        rw [abs_sub_comm]
        exact hc _ (hP hp i) _ (ht i)
      have hsum (s : Finset (Fin n)) := abs_le.mp (partial_err (a:=e ∘ p) hn hη hdiff s)
      refine ⟨?_,?_,?_,?_⟩
      · intro i j hij
        rcases hij.eq_or_lt with rfl|hl
        · rfl
        have he' := hanti hl
        have hp' : p j < p i := by
          by_contra! h
          exact (not_lt_of_ge (he.monotoneOn (hP hp i) (hP hp j) h)) he'
        exact (ht j).2.trans ((cell_order hw (hP hp i) hp').trans (ht i).1.le)
      · intro i
        have hnn : 0 ≤ ∑ q ∈ P.filter (p i < ·),w q := Finset.sum_nonneg (fun q hq => hw _ (Finset.mem_filter.mp hq).1)
        have hh := (ht i).2
        change y i ≤ L-∑ q ∈ P.filter (p i < ·),w q at hh
        exact ⟨by linarith only [(abs_le.mp (hdiff i)).1,he2 _ (hP hp i)],exp_le_exp.mpr (by linarith)⟩
      · intro i hi
        have old := hg i hi
        have hs := (hsum (Finset.univ.filter (· ≤ i))).2
        unfold gap at old ⊢
        change 2*e (p i) ≤ _ at old
        change (∑ j ∈ _,exp (y j)) - (∑ j ∈ _,e (p j)) ≤ _ at hs
        simp only [Function.comp_apply] at old
        dsimp only
        linarith only [hs,old,(abs_le.mp (hdiff i)).2]
      · have hs := hsum Finset.univ
        have ht1 := hr.1
        have ht2 := hr.2
        unfold gap at ht1 ht2 ⊢
        have hNη := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hη
        exact ⟨by linarith only [hs.2,ht1,hNη,hη],by linarith only [hs.1,ht2,hNη,hη]⟩

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

theorem domain_scale {k : ℝ} (hk : 0<k) (ℓ : ℝ) (n : ℕ) (R U a b : ℝ) :
    volume (domainMin ℓ n R U a b) =
      volume (domainMin (k*ℓ) n (k*R) (k*U) (k*a) (k*b)) := by
  let c := fun _ : Fin n => log k
  have eq : domainMin ℓ n R U a b = (fun y => c+y) ⁻¹' domainMin (k*ℓ) n (k*R) (k*U) (k*a) (k*b) := by
    ext y
    have hanti : Antitone (c+y) ↔ Antitone y := by
      constructor
      · intro h i j hij
        exact (add_le_add_iff_left (log k)).mp (h hij)
      · intro h i j hij
        change log k + y j ≤ log k + y i
        linarith only [h hij]
    have he (i : Fin n) : exp ((c+y) i)=k*exp (y i) := by simp [c,exp_add,exp_log hk]
    have hgap (s : Finset (Fin n)) :
        gap (k*R) (fun i => exp ((c+y) i)) s = k*gap R (fun i => exp (y i)) s := by
      simp only [gap,he,Finset.mul_sum,mul_sub]
    have hgate : gates (k*R) (fun i => exp ((c+y) i)) ↔ gates R (fun i => exp (y i)) := by
      unfold gates
      simp only [hgap]
      simp only [he,show ∀ t : ℝ,2*(k*t)=k*(2*t) by intro t; ring,mul_le_mul_iff_right₀ hk]
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    simp only [Set.mem_Icc,hanti,hgate,hgap]
    simp only [he,mul_le_mul_iff_right₀ hk]
  rw [eq,measure_preimage_add]

theorem finite_upper_cut2 (P : Finset ℕ) (w e : ℕ → ℝ) {n N : ℕ} (hn : n≤N)
    {R a b L η : ℝ} (hη : 0≤η) (hsmall : η<2)
    (hw : ∀ p ∈ P,0≤w p) (he : StrictMonoOn e P) (he2 : ∀ p ∈ P,2≤e p)
    (hc : ∀ p ∈ P,∀ t ∈ cell P w L p,|e p-exp t|≤η) :
    let k := 2/(2-η)
    count P w e n R a b ≤ volume
      (domain n (k*(R+(N+2)*η)) (k*exp L) (k*(a-2*(N+2)*η)) (k*(b+2*(N+2)*η))) := by
  dsimp only
  have h := finite_upper P w e (R:=R) (a:=a) (b:=b) hn hη hw he he2 hc
  have hpos : 0<2-η := by linarith
  rw [domain_scale (k:=2/(2-η)) (by positivity),div_mul_cancel₀ _ hpos.ne'] at h
  exact h

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

noncomputable def expo (w : ℝ) (p : ℕ) := log p / log w
noncomputable def primes (w B : ℝ) := (Nat.primesLE ⌊w^B⌋₊).filter fun p => 2 < expo w p
noncomputable def delta (c C w u : ℝ) := C*exp (-c*sqrt (u*log w))
noncomputable def radius (c C w : ℝ) := 4*C*exp (-(c/2)*sqrt (log w))

private lemma raw_err {x u E : ℝ} (hu : 0<u) (hh : |x-log u| ≤ E) (hs : E≤1) :
    |u-exp x| ≤ 2*u*E := by
  have h := Real.abs_exp_sub_one_le (hh.trans hs)
  have he : exp x = u*exp (x-log u) := by rw [exp_sub,exp_log hu]; field_simp
  rw [he, show u-u*exp (x-log u) = -(u*(exp (x-log u)-1)) by ring, abs_neg,abs_mul, abs_of_pos hu]
  nlinarith only [mul_le_mul_of_nonneg_left h hu.le,mul_le_mul_of_nonneg_left hh hu.le]

private lemma one_exp {w B : ℝ} {p : ℕ} (hw : 1<w) (hp : p ∈ Nat.primesLE ⌊w^B⌋₊) :
    expo w p ≤ B := by
  have ha := Nat.mem_primesLE.mp hp
  have hp' : (0:ℝ)<p := by exact_mod_cast ha.2.pos
  have hwr := (Nat.le_floor_iff (show 0≤w^B by positivity)).mp ha.1
  have hh := Real.log_le_log hp' hwr
  rw [Real.log_rpow (lt_trans zero_lt_one hw)] at hh
  exact (div_le_iff₀ (log_pos hw)).mpr hh

theorem expo_strict {w B : ℝ} (hw : 1<w) : StrictMonoOn (expo w) (Nat.primesLE ⌊w^B⌋₊) := by
  intro p hp q _ h
  have hp' : (0:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  exact div_lt_div_of_pos_right (Real.log_lt_log hp' (by exact_mod_cast h)) (log_pos hw)

private lemma mass_eq {w B t : ℝ} (hw : 1<w) (lc : Bool)
    (hu : ∀ v : ℝ,(if lc then t≤v else t<v) → 2<v) :
    (∑ p ∈ Nat.primesLE ⌊w^B⌋₊,
      if (if lc then t≤expo w p else t<expo w p) ∧ expo w p≤B then (p:ℝ)⁻¹ else 0) =
      ∑ p ∈ (primes w B).filter (fun p => if lc then t≤expo w p else t<expo w p),(p:ℝ)⁻¹ := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [primes,Finset.mem_filter]
  constructor
  · rintro ⟨hp,hl,_⟩
    exact ⟨⟨hp,hu _ hl⟩,hl⟩
  · rintro ⟨⟨hp,_⟩,hl⟩
    exact ⟨hp,hl,one_exp hw hp⟩

private lemma insert_ge (P : Finset ℕ) {p : ℕ} (hp : p∈P) :
    P.filter (p ≤ ·) = insert p (P.filter (p < ·)) := by
  ext q
  simp only [Finset.mem_filter,Finset.mem_insert]
  by_cases h : q=p
  · simp [h,hp]
  · constructor
    · rintro ⟨hq,hr⟩
      exact Or.inr ⟨hq,lt_of_le_of_ne hr (Ne.symm h)⟩
    · rintro (rfl|hh)
      · contradiction
      · exact ⟨hh.1,hh.2.le⟩

private lemma get_error {w B c C : ℝ} (hw : 1<w) (hB : 2≤B)
    (H : ∀ u : ℝ,2≤u → u≤B → ∀ lc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w^B⌋₊, if (if lc then u≤expo w p else u<expo w p) ∧ expo w p≤B
        then (p:ℝ)⁻¹ else 0)-(log B-log u)| ≤ delta c C w u) :
    |(log B-∑ p ∈ primes w B,(p:ℝ)⁻¹) - log 2| ≤ delta c C w 2 ∧
    ∀ p ∈ primes w B,∀ t ∈ cell (primes w B) (fun q => (q:ℝ)⁻¹) (log B) p,
      |t-log (expo w p)| ≤ delta c C w (expo w p) := by
  classical
  constructor
  · have h := H 2 le_rfl hB false
    rw [mass_eq hw false (fun _ hh => hh)] at h
    have he : (primes w B).filter (fun p => if false then 2≤expo w p else 2<expo w p) = primes w B :=
      Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [he] at h
    convert! h using 1
    rw [←abs_neg]; congr 1; ring
  · intro p hp t ht
    let P := primes w B
    let u := expo w p
    have hpu : 2<u := (Finset.mem_filter.mp hp).2
    have h0 := (Finset.mem_filter.mp hp).1
    have hr := one_exp hw h0
    have hh := H u hpu.le hr
    have hl := hh true
    have hu := hh false
    rw [mass_eq hw true (fun _ hh => hpu.trans_le hh)] at hl
    rw [mass_eq hw false (fun _ hh => hpu.trans hh)] at hu
    have hs := expo_strict (B:=B) hw
    have hle : P.filter (fun q => if true then u≤expo w q else u<expo w q) = P.filter (p ≤ ·) := by
      apply Finset.filter_congr
      intro q hq
      exact hs.le_iff_le h0 (Finset.mem_filter.mp hq).1
    have hlt : P.filter (fun q => if false then u≤expo w q else u<expo w q) = P.filter (p < ·) := by
      apply Finset.filter_congr
      intro q hq
      exact hs.lt_iff_lt h0 (Finset.mem_filter.mp hq).1
    rw [hle,insert_ge P hp,Finset.sum_insert (by simp)] at hl
    rw [hlt] at hu
    have ht1 := ht.1
    have ht2 := ht.2
    change log B- (∑ q ∈ P.filter (p < ·),(q:ℝ)⁻¹) -(p:ℝ)⁻¹<t at ht1
    change t ≤ log B- (∑ q ∈ P.filter (p < ·),(q:ℝ)⁻¹) at ht2
    change |t-log u| ≤ delta c C w u
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hl).2,ht1],by linarith only [(abs_le.mp hu).1,ht2]⟩

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

def Harmonic : Prop :=
  ∃ c C w₀ : ℝ, 0 < c ∧ 0 < C ∧ 1 < w₀ ∧
    ∀ w : ℝ, w₀ ≤ w → ∀ u v : ℝ, 1/2 ≤ u → u ≤ v → ∀ lc rc : Bool,
      |(∑ p ∈ Nat.primesLE ⌊w ^ v⌋₊, let t := log p / log w
        if (if lc then u ≤ t else u < t) ∧ (if rc then t ≤ v else t < v)
        then (p:ℝ)⁻¹ else 0) - (log v-log u)| ≤ C*exp (-c*sqrt (u*log w))

lemma scaled_error {c C w u : ℝ} (_hc : 0 < c) (hC : 0 ≤ C) (_hw : 1 < w) (hu : 1 ≤ u)
    (hh : 4 ≤ c * sqrt (log w)) :
    u * delta c C w u ≤ C * exp (-(c/2) * sqrt (log w)) := by
  have hus : 1 ≤ sqrt u := (Real.sqrt_le_sqrt hu).trans' (by simp)
  have hu0 : 0 < u := by linarith
  have hs0 := sqrt_nonneg u
  have hs := log_le_sub_one_of_pos (Real.sqrt_pos.2 hu0)
  rw [Real.log_sqrt hu0.le] at hs
  have he : log u + -c * sqrt (u * log w) ≤ -(c/2)*sqrt (log w) := by
    rw [sqrt_mul hu0.le]
    have h1 := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ sqrt u-1/2)
    nlinarith
  have h' := exp_le_exp.mpr he
  rw [exp_add,exp_log hu0] at h'
  unfold delta
  nlinarith [mul_le_mul_of_nonneg_left h' hC]




theorem harmonic_cells (hh : Harmonic) : ∃ c C : ℝ,0<c ∧ 0<C ∧
    ∀ᶠ w : ℝ in atTop,∀ B : ℝ, 2≤B →
    exp (log B - ∑ p ∈ primes w B,(p:ℝ)⁻¹) < 2+3*radius c C w ∧
    (∀ p ∈ primes w B,∀ t ∈ cell (primes w B) (fun q => (q:ℝ)⁻¹) (log B) p,
      |expo w p - exp t|≤radius c C w) := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,H⟩ := hh
  refine ⟨c,C,hc,hC,?_⟩
  have hx := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hm := hx.eventually (eventually_ge_atTop (4/c))
  have he := Real.tendsto_exp_atBot.comp (hx.const_mul_atTop_of_neg (show -(c/2)<0 by linarith))
  have hsmall := ((tendsto_const_nhds (x:=C)).mul he).eventually
    (eventually_le_nhds (by simp : C*0 <1))
  filter_upwards [eventually_ge_atTop w₀,hm,hsmall] with w hw hroot hsc
  have hw1 := hw₀.trans_le hw
  change 4/c ≤ sqrt (log w) at hroot
  have hroot' : 4≤c*sqrt (log w) := by linarith [(div_le_iff₀ hc).mp hroot]
  change C*exp (-(c/2)*sqrt (log w)) ≤ 1 at hsc
  have hscaled (u : ℝ) (hu : 1≤u) := scaled_error hc hC.le hw1 hu hroot'
  have hdelta (u : ℝ) (hu : 1≤u) : delta c C w u ≤ 1 := by
    have hn : 0≤delta c C w u := by unfold delta; positivity
    exact (le_mul_of_one_le_left hn hu).trans ((hscaled u hu).trans hsc)
  intro B hB
  have G := get_error (c:=c) (C:=C) hw1 hB (fun u hu hub i => by
    have hi := H w hw u B (show 1/2 ≤ u by linarith) hub i true
    simp only [if_true] at hi
    convert! hi using 1)
  constructor
  · have h := raw_err (by norm_num : (0:ℝ)<2) G.1 (hdelta 2 (by norm_num))
    have hp : 0 < C*exp (-(c/2)*sqrt (log w)) := by positivity
    unfold radius
    linarith only [(abs_le.mp h).1, hscaled 2 (by norm_num),hp]
  · intro p hp t ht
    have hu := (Finset.mem_filter.mp hp).2
    have hu' : 1 ≤ expo w p := by linarith
    have h := raw_err (by linarith : 0<expo w p) (G.2 p hp t ht) (hdelta _ hu')
    apply h.trans
    unfold radius
    linarith only [hscaled _ hu',show 0≤C*exp (-(c/2)*sqrt (log w)) by positivity]

theorem squared_log_radius {c C : ℝ} (hc : 0<c) :
    Tendsto (fun w => (log w)^2 * radius c C w) atTop (𝓝 0) := by
  have hx := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℝ) (c/2) (by positivity)).comp hx
  have hh := (tendsto_const_nhds (x:=4*C)).mul he
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with w hw
  change 4*C*(sqrt (log w)^(4:ℝ)*exp (-(c/2)*sqrt (log w))) = (log w)^2 * radius c C w
  have heq := Real.sq_sqrt (log_pos hw).le
  rw [show sqrt (log w)^(4:ℝ) = (sqrt (log w)^2)^2 by rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast];ring,heq]
  unfold radius
  ring

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

theorem shell_sandwich (hh : Harmonic) : ∃ c C : ℝ,0<c ∧ 0<C ∧
    Tendsto (fun w => (log w)^2*radius c C w) atTop (𝓝 0) ∧
    ∀ᶠ w : ℝ in atTop,∀ B : ℝ,2≤B → ∀ (N : ℕ) (R a b : ℝ) (A : Finset ℕ),
    (∀ n ∈ A,n≤N) → let η := radius c C w
    N*(3*η)≤1 → η<2 → let k := 2/(2-η)
    let m := ∑ n ∈ A,count (primes w B) (fun p => (p:ℝ)⁻¹) (expo w) n R a b
    ENNReal.ofReal (1-3*(N:ℝ)^2*η) * (∑ n ∈ A,volume (domain n (R-budget N η)
      (B-N*(3*η)) (a+2*budget N η) (b-2*budget N η))) ≤ m ∧
    m ≤ ∑ n ∈ A,volume (domain n (k*(R+(N+2)*η)) (k*B)
      (k*(a-2*(N+2)*η)) (k*(b+2*(N+2)*η))) := by
  obtain ⟨c,C,hc,hC,H⟩ := harmonic_cells hh
  refine ⟨c,C,hc,hC,squared_log_radius hc,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℝ)] with w h hw
  intro B hB N R a b A hA η hN hsmall k m
  have hB0 : 0<B := by linarith
  have hη : 0<η := by dsimp [η,radius];positivity
  obtain ⟨hl,hcal⟩ := h B hB
  have hhi : B-N*(3*η) + N*(3*η) ≤ exp (log B) := by rw [exp_log hB0];linarith
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n hn => finite_lower _ _ _ (hA n hn) hη hN hl hhi hcal)
  · apply Finset.sum_le_sum
    intro n hn
    have he := (expo_strict (B:=B) hw).mono (Finset.filter_subset _ _ : primes w B ⊆ _)
    have hu := finite_upper_cut2 (primes w B) (fun p => (p:ℝ)⁻¹) (expo w)
      (R:=R) (a:=a) (b:=b) (hA n hn) hη.le hsmall (fun _ _ => by positivity) he
      (fun p hp => (Finset.mem_filter.mp hp).2.le) hcal
    simpa only [exp_log hB0] using! hu

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

private lemma ae_injective (n : ℕ) : ∀ᵐ y : Fin n → ℝ,Function.Injective y := by
  have hOne (i j : Fin n) : ∀ᵐ y : Fin n → ℝ, y i=y j → i=j := by
    by_cases he : i=j
    · exact Filter.Eventually.of_forall (fun _ _ => he)
    let S : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {y | y i=y j}
        zero_mem' := rfl
        add_mem' := fun ha hb => congrArg₂ (·+·) ha hb
        smul_mem' := fun c _ ha => congrArg (c*·) ha }
    have hS : S≠⊤ := by
      intro hs
      have hh : (fun k : Fin n => if k=i then (1:ℝ) else 0) ∈ S := by rw [hs];trivial
      change (if i=i then (1:ℝ) else 0) = (if j=i then 1 else 0) at hh
      simp [Ne.symm he] at hh
    have hzero := Measure.addHaar_submodule volume S hS
    have hne : ∀ᵐ y : Fin n → ℝ,y ∉ S := compl_mem_ae_iff.mpr hzero
    exact hne.mono (fun y hy hh => (hy hh).elim)
  have hall := ae_all_iff.mpr (fun i => ae_all_iff.mpr (hOne i))
  exact hall.mono (fun _ h _ _ hh => h _ _ hh)

private lemma perm_unique {n : ℕ} {y : Fin n → ℝ} {e f : Equiv.Perm (Fin n)}
    (he : StrictAnti (y ∘ e)) (hf : StrictAnti (y ∘ f)) : e = f := by
  have hmono : StrictMono (e.symm ∘ f) := by
    intro i j hij
    apply he.lt_iff_gt.mp
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using! hf hij
  have heq := hmono.eq_id
  apply Equiv.ext
  intro i
  have hv := congrFun heq i
  change e.symm (f i) = i at hv
  exact ((Equiv.symm_apply_eq e).mp hv).symm

private lemma map_perm (n : ℕ) (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun y : Fin n → ℝ => y ∘ e) volume volume := by
  have hp := volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) e.symm
  convert! hp using 1
  funext y i
  simpa only [Equiv.symm_apply_apply] using! (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin n => ℝ) e.symm y (e i)).symm

def chamber (n : ℕ) (U : ℝ) : Set (Fin n → ℝ) := {y | StrictAnti y ∧ ∀ i,y i ∈ Icc 0 U}

private lemma measurable_chamber (n : ℕ) (U : ℝ) : MeasurableSet (chamber n U) := by
  apply MeasurableSet.inter
  · exact mAll (fun i => mAll (fun j => mIf (i<j) (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))))
  · exact mAll (fun i => measurable_pi_apply i measurableSet_Icc)

theorem factorial_volume (n : ℕ) (U : ℝ) :
    (n.factorial:ℝ≥0∞)*volume (chamber n U) ≤ ENNReal.ofReal U^n := by
  classical
  let S (e : Equiv.Perm (Fin n)) := (fun y : Fin n → ℝ => y ∘ e) ⁻¹' chamber n U
  have hS (e) : MeasurableSet (S e) := (map_perm n e).measurable (measurable_chamber n U)
  have hvol (e) : volume (S e) = volume (chamber n U) := (map_perm n e).measure_preimage (measurable_chamber n U).nullMeasurableSet
  have hd : Set.PairwiseDisjoint (Finset.univ : Finset (Equiv.Perm (Fin n))) S := by
    intro p _ q _ hne
    exact Set.disjoint_left.mpr (fun y hy hz => hne (perm_unique (y:=y) (e:=p) (f:=q) hy.1 hz.1))
  have hsub : (⋃ e ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),S e) ⊆
      Set.univ.pi (fun _ : Fin n => Icc 0 U) := by
    rintro y hy
    obtain ⟨e,hy'⟩ := Set.mem_iUnion.mp hy
    obtain ⟨_,hs⟩ := Set.mem_iUnion.mp hy'
    exact Set.mem_univ_pi.mpr (fun i => by simpa using! hs.2 (e.symm i))
  have hh := measure_mono (μ:=volume) hsub
  rw [volume_pi_pi,measure_biUnion_finset hd (fun e _ => hS e)] at hh
  simpa only [hvol,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    Real.volume_Icc,sub_zero,Finset.prod_const] using! hh

theorem factorial_domain (n : ℕ) {R U a b : ℝ} (hU : 0<U) :
    (n.factorial:ℝ≥0∞)*volume (domain n R U a b) ≤ ENNReal.ofReal (log U)^n := by
  have hm : volume (domain n R U a b) ≤ volume (chamber n (log U)) := by
    apply measure_mono_ae
    filter_upwards [ae_injective n] with y hy hx
    refine ⟨hx.1.strictAnti_of_injective hy,?_⟩
    intro i
    have hh := hx.2.1 i
    exact ⟨one_le_exp_iff.mp (by linarith only [hh.1]), (Real.le_log_iff_exp_le hU).mpr hh.2⟩
  exact (mul_le_mul_of_nonneg_left hm bot_le).trans (factorial_volume n (log U))

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

theorem continuum_high_rank (N : ℕ) {R U a b : ℝ} (hU : 1≤U) :
    (∑' n : ℕ, if N<n then volume (domain n R U a b) else 0) ≤ ENNReal.ofReal (U^2/(2:ℝ)^N) := by
  have hlog := Real.log_nonneg hU
  have hp : 0<U := by linarith
  have hfac (n : ℕ) : volume (domain n R U a b) ≤ ENNReal.ofReal ((log U)^n/(n.factorial:ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast n.factorial_pos),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hlog]
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast n.factorial_ne_zero)) (Or.inl (by simp))).mpr
    simpa only [mul_comm] using factorial_domain (R:=R) (a:=a) (b:=b) n hp
  have hnn (n : ℕ) : 0 ≤ (2*log U)^n/(n.factorial:ℝ) := by positivity
  have hseries : HasSum (fun n : ℕ => (2*log U)^n/(n.factorial:ℝ)) (exp (2*log U)) :=
    Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp _
  have hsum : ∑' n : ℕ,ENNReal.ofReal ((2*log U)^n/(n.factorial:ℝ)) = ENNReal.ofReal (U^2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hseries.summable,hseries.tsum_eq,
      show 2*log U=log U+log U by ring,exp_add,exp_log hp,pow_two]
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by finiteness))).mpr
  rw [←ENNReal.tsum_mul_right,←hsum]
  apply ENNReal.tsum_le_tsum
  intro n
  by_cases hn : N<n
  · rw [if_pos hn]
    apply (mul_le_mul_of_nonneg_right (hfac n) bot_le).trans
    rw [←ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2),←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    have hpow : (2:ℝ)^N ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn.le
    have hd : 0≤ (log U)^n/(n.factorial:ℝ) := by positivity
    convert! mul_le_mul_of_nonneg_left hpow hd using 1
    ring
  · simp [hn]

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

def image {n : ℕ} (p : Fin n → ℕ) := Finset.univ.image p
def suffixGate (s : Finset ℕ) (e : ℕ → ℝ) (R : ℝ) :=
  ∀ q ∈ s,let t := s.filter (q ≤ ·)
    Even t.card → 2*e q ≤ R-∑ k ∈ t,e k
noncomputable def subsets (P : Finset ℕ) (e : ℕ → ℝ) (n : ℕ) (R a b : ℝ) := by
  classical
  exact P.powerset.filter fun s => s.card=n ∧ suffixGate s e R ∧ (R-∑ q ∈ s,e q) ∈ Icc a b

private lemma im_prefix {n : ℕ} {p : Fin n → ℕ} (hm : StrictAnti p) (i : Fin n) :
    (Finset.univ.filter (· ≤ i)).image p = (image p).filter (p i ≤ ·) := by
  ext q
  simp only [image,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,rfl⟩,hm.antitone hj⟩
  · rintro ⟨⟨j,rfl⟩,hj⟩
    exact ⟨j,hm.le_iff_ge.mp hj,rfl⟩

private lemma gates_iff {n : ℕ} {p : Fin n → ℕ} (hm : StrictAnti p) (e : ℕ → ℝ) (R : ℝ) :
    gates R (e ∘ p) ↔ suffixGate (image p) e R := by
  have hcard (i : Fin n) : ((image p).filter (p i ≤ ·)).card = i.1+1 := by
    rw [←im_prefix hm, Finset.card_image_of_injective _ hm.injective]
    rw [show (Finset.univ.filter (· ≤ i)) = Finset.Iic i by ext j; simp]
    simp
  constructor
  · intro h q hq
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
    dsimp only
    intro he
    have hh := h i ((hcard i) ▸ he)
    rwa [←im_prefix hm,Finset.sum_image (fun _ _ _ _ he => hm.injective he)]
  · intro h i hi
    have hh := h (p i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) ((hcard i).symm ▸ hi)
    rwa [←im_prefix hm,Finset.sum_image (fun _ _ _ _ he => hm.injective he)] at hh

private lemma rank_gate_iff {n : ℕ} {p : Fin n → ℕ} {P : Finset ℕ} {e : ℕ → ℝ}
    (he : StrictMonoOn e P) (hm : StrictAnti p) (hP : ∀ i,p i∈P) (R a b : ℝ) :
    p∈eligible P n e R a b ↔ image p∈subsets P e n R a b := by
  classical
  have hg : gap R (e ∘ p) Finset.univ = R-∑ q ∈ image p,e q := by
    rw [gap,image,Finset.sum_image (fun _ _ _ _ hh => hm.injective hh)]
    rfl
  have hc : (image p).card=n := by rw [image,Finset.card_image_of_injective _ hm.injective,Finset.card_univ,Fintype.card_fin]
  have hs : image p ⊆P := by intro q h; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h; exact hP j
  have hcomp : StrictAnti (e ∘ p) := fun i j h => he (hP j) (hP i) (hm h)
  simp only [eligible,subsets,Finset.mem_filter,tuples,Fintype.mem_piFinset,Finset.mem_powerset,
    hP,hcomp,true_and,hs,hc,gates_iff hm,hg]
  simp

theorem count_eq_subsets (P : Finset ℕ) (w e : ℕ → ℝ) (he : StrictMonoOn e P) (n : ℕ)
    (R a b : ℝ) : count P w e n R a b =
      ∑ s ∈ subsets P e n R a b,∏ q ∈ s,ENNReal.ofReal (w q) := by
  classical
  have hP {p : Fin n → ℕ} (hp : p∈eligible P n e R a b) : ∀ i,p i∈P :=
    Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1
  have hm {p : Fin n → ℕ} (hp : p∈eligible P n e R a b) : StrictAnti p :=
    fun i j h => (he.lt_iff_lt (hP hp j) (hP hp i)).mp ((Finset.mem_filter.mp hp).2.1 h)
  have hcanonical {p : Fin n → ℕ} (hp : StrictAnti p) {s : Finset ℕ} (heq : image p = s) (hc : s.card=n) :
      (fun i : Fin n => p i.rev) = s.orderEmbOfFin hc := by
    apply Finset.orderEmbOfFin_unique hc
    · intro i; rw [←heq]; exact Finset.mem_image.mpr ⟨i.rev,Finset.mem_univ _,rfl⟩
    · exact hp.comp Fin.rev_strictAnti
  apply Finset.sum_bij (fun p _ => image p)
  · intro p hp; exact (rank_gate_iff he (hm hp) (hP hp) R a b).mp hp
  · intro p hp q hq heq
    have hc : (image q).card=n := by rw [image,Finset.card_image_of_injective _ (hm hq).injective,Finset.card_univ,Fintype.card_fin]
    have hh := (hcanonical (hm hp) heq hc).trans (hcanonical (hm hq) rfl hc).symm
    funext i
    simpa only [Fin.rev_rev] using! congrFun hh i.rev
  · intro s hs
    obtain ⟨hsp,hcard,_,_⟩ := Finset.mem_filter.mp hs
    let p (i : Fin n) : ℕ := (s.orderIsoOfFin hcard i.rev).val
    have hm' : StrictAnti p := fun _ _ h => (s.orderIsoOfFin _).strictMono (Fin.rev_strictAnti h)
    have hall (i) : p i∈s := (s.orderIsoOfFin _ _).property
    have heq : image p=s := by
      ext k
      constructor
      · intro hk; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk; exact hall i
      · intro hk
        obtain ⟨i,hi⟩ := (s.orderIsoOfFin hcard).surjective ⟨k,hk⟩
        exact Finset.mem_image.mpr ⟨i.rev,Finset.mem_univ _,by simpa [p] using congrArg Subtype.val hi⟩
    exact ⟨p,(rank_gate_iff he hm' (fun i => Finset.mem_powerset.mp hsp (hall i)) R a b).mpr (heq ▸ hs),heq⟩
  · intro p hp
    rw [image,Finset.prod_image (fun _ _ _ _ hh => (hm hp).injective hh)]

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

noncomputable def cutoffMass (P : Finset ℕ) (w e : ℕ → ℝ) (R a b : ℝ) (A : Finset ℕ) := by
  classical
  exact ∑ s ∈ P.powerset.filter (fun s => s.card ∈ A ∧ suffixGate s e R ∧ (R-∑ q ∈ s,e q) ∈ Icc a b),
    ∏ q ∈ s,ENNReal.ofReal (w q)

theorem sum_count_eq (P : Finset ℕ) (w e : ℕ → ℝ) (he : StrictMonoOn e P)
    (R a b : ℝ) (A : Finset ℕ) : (∑ n ∈ A,count P w e n R a b) = cutoffMass P w e R a b A := by
  classical
  simp_rw [count_eq_subsets _ _ _ he,subsets]
  rw [cutoffMass,Finset.sum_filter]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases h : suffixGate s e R ∧ (R-∑ q ∈ s,e q) ∈ Icc a b
  · simp [h]
  · simp only [h,and_false,if_false,Finset.sum_const_zero]

theorem discrete_high_rank (P : Finset ℕ) (w e : ℕ → ℝ) (hw : ∀ p ∈ P,0≤w p)
    (R a b : ℝ) (N : ℕ) (A : Finset ℕ) (hA : ∀ n∈A,N<n) :
    cutoffMass P w e R a b A ≤ ENNReal.ofReal (exp (2*∑ p ∈ P,w p)/(2:ℝ)^N) := by
  classical
  let S := P.powerset.filter (fun s => s.card ∈ A ∧ suffixGate s e R ∧ (R-∑ q ∈ s,e q) ∈ Icc a b)
  have hp (s : Finset ℕ) (hs : s∈P.powerset) : 0≤∏ p ∈ s,w p :=
    Finset.prod_nonneg (fun p h => hw p (Finset.mem_powerset.mp hs h))
  have heq : cutoffMass P w e R a b A = ENNReal.ofReal (∑ s ∈ S,∏ p ∈ s,w p) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun s hs => hp s (Finset.mem_filter.mp hs).1)]
    apply Finset.sum_congr rfl
    intro s hs
    rw [ENNReal.ofReal_prod_of_nonneg (fun p h => hw p (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 h))]
  rw [heq]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (by positivity)).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ s ∈ S,(2:ℝ)^s.card * ∏ p ∈ s,w p := by
      apply Finset.sum_le_sum
      intro s hs
      rw [mul_comm]
      apply mul_le_mul_of_nonneg_right _ (hp s (Finset.mem_filter.mp hs).1)
      exact pow_le_pow_right₀ (by norm_num) (hA _ (Finset.mem_filter.mp hs).2.1).le
    _ ≤ ∑ s ∈ P.powerset,(2:ℝ)^s.card * ∏ p ∈ s,w p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun s hs _ => mul_nonneg (by positivity) (hp s hs))
    _ = ∏ p ∈ P,(1+2*w p) := by
      rw [Finset.prod_one_add]
      simp only [Finset.prod_mul_distrib,Finset.prod_const]
    _ ≤ ∏ p ∈ P,exp (2*w p) := Finset.prod_le_prod
      (fun p h => by linarith only [hw p h]) (fun p _ => by linarith only [Real.add_one_le_exp (2*w p)])
    _ = _ := by rw [←Real.exp_sum,Finset.mul_sum]

theorem prime_alphabet {z w : ℝ} (hz : 0<z) (hw : 1<w) :
    primes w (log z/log w) = (Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime := by
  have hl := log_pos hw
  have hw' := lt_trans zero_lt_one hw
  have hcap : w^(log z/log w)=z := by
    rw [rpow_def_of_pos hw',show log w*(log z/log w)=log z by field_simp,exp_log hz]
  ext p
  simp only [primes,hcap,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_Icc]
  have he (hp : p.Prime) : 2<expo w p ↔ ⌊w^2⌋₊+1 ≤ p := by
    unfold expo
    rw [lt_div_iff₀ hl, show ⌊w^2⌋₊+1≤p ↔ ⌊w^2⌋₊<p by omega,Nat.floor_lt (sq_nonneg _),
      ←Real.log_lt_log_iff (sq_pos_of_pos hw') (by exact_mod_cast hp.pos),Real.log_pow]
    norm_num
  constructor
  · rintro ⟨⟨ht,hp⟩,hq⟩
    exact ⟨⟨(he hp).mp hq,ht⟩,hp⟩
  · rintro ⟨⟨hh,ht⟩,hp⟩
    exact ⟨⟨ht,hp⟩,(he hp).mpr hh⟩

theorem literal_gap {w Y : ℝ} (hY : Y≠0) (s : Finset ℕ) (hp : ∀ p∈s,0<p) :
    log (Y/(∏ q ∈ s,(q:ℝ)))/log w+2-1/100 =
      log Y/log w+2-1/100-∑ q ∈ s,expo w q := by
  have ha (q : ℕ) (hq : q∈s) : (q:ℝ)≠0 := by exact_mod_cast (hp q hq).ne'
  rw [log_div hY (Finset.prod_ne_zero_iff.mpr ha),Real.log_prod ha]
  simp only [expo,div_eq_mul_inv,←Finset.sum_mul]
  ring

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

noncomputable def total (h : ℕ → Prop) (F : ℕ → ℝ≥0∞) := by
  classical
  exact ∑' n,if h n then F n else 0

private lemma trunc_total (F : ℕ → ℝ≥0∞) (h : ℕ → Prop) (N : ℕ) [DecidablePred h] :
    let A := (Finset.range (N+1)).filter h
    (∑ n ∈ A,F n) ≤ total h F ∧ total h F ≤ (∑ n ∈ A,F n) +
      ∑' n,if N<n then F n else 0 := by
  classical
  intro A
  have h1 : (∑' n,if n∈A then F n else 0) = ∑ n ∈ A,F n := by
    rw [tsum_eq_sum (s:=A) (fun n hn => if_neg hn)]
    exact Finset.sum_congr rfl (fun n hn => if_pos hn)
  rw [←h1]
  unfold total
  constructor
  · apply ENNReal.tsum_le_tsum
    intro n
    by_cases ha : n∈A
    · rw [if_pos ha,if_pos (Finset.mem_filter.mp ha).2]
    · simp [ha]
  · rw [←ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro n
    by_cases hh : h n
    · by_cases hn : N<n
      · simp [hh,hn]
      · have ha : n∈A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hh⟩
        simp [hh,hn,ha]
    · simp [hh]

theorem count_high (P : Finset ℕ) (w e : ℕ → ℝ) (he : StrictMonoOn e P) (hw : ∀ p∈P,0≤w p)
    (R a b : ℝ) (N : ℕ) :
    (∑' n : ℕ,if N<n then count P w e n R a b else 0) ≤
      ENNReal.ofReal (exp (2*∑ p ∈ P,w p)/(2:ℝ)^N) := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro A
  rw [←Finset.sum_filter, sum_count_eq _ _ _ he]
  exact discrete_high_rank P w e hw _ _ _ _ _ (fun _ h => (Finset.mem_filter.mp h).2)

theorem full_sandwich (hh : Harmonic) : ∃ c C : ℝ,0<c ∧ 0<C ∧
    Tendsto (fun w => (log w)^2*radius c C w) atTop (𝓝 0) ∧
    ∀ᶠ w : ℝ in atTop,∀ B : ℝ,2≤B → ∀ (N : ℕ) (R a b : ℝ) (h : ℕ → Prop),
    let η := radius c C w
    1 ≤ B-N*(3*η) → N*(3*η)≤1 → η<2 → let k := 2/(2-η)
    let m := total h (fun n => count (primes w B) (fun p => (p:ℝ)⁻¹) (expo w) n R a b)
    let f := ENNReal.ofReal (1-3*(N:ℝ)^2*η)
    f*total h (fun n => volume (domain n (R-budget N η) (B-N*(3*η)) (a+2*budget N η) (b-2*budget N η)))
      ≤ m+ENNReal.ofReal ((B-N*(3*η))^2/(2:ℝ)^N) ∧
    m ≤ total h (fun n => volume (domain n (k*(R+(N+2)*η)) (k*B)
      (k*(a-2*(N+2)*η)) (k*(b+2*(N+2)*η)))) +
      ENNReal.ofReal (exp (2*∑ p ∈ primes w B,(p:ℝ)⁻¹)/(2:ℝ)^N) := by
  classical
  obtain ⟨c,C,hc,hC,hdec,H⟩ := shell_sandwich hh
  refine ⟨c,C,hc,hC,hdec,?_⟩
  filter_upwards [H,eventually_gt_atTop (1:ℝ)] with w hw hw1
  intro B hB N R a b h η hU hN hs k m f
  let A := (Finset.range (N+1)).filter h
  have ha := hw B hB N R a b A (fun n hn => by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hn).1;omega) hN hs
  let D := fun n => count (primes w B) (fun p => (p:ℝ)⁻¹) (expo w) n R a b
  let L := fun n => volume (domain n (R-budget N η) (B-N*(3*η)) (a+2*budget N η) (b-2*budget N η))
  let U := fun n => volume (domain n (k*(R+(N+2)*η)) (k*B) (k*(a-2*(N+2)*η)) (k*(b+2*(N+2)*η)))
  have he := (expo_strict (B:=B) hw1).mono (Finset.filter_subset _ _ : primes w B ⊆ _)
  have hd := count_high _ (fun p => (p:ℝ)⁻¹) _ he (fun p _ => by positivity) R a b N
  have hf : f≤1 := by
    dsimp [f]
    apply ENNReal.ofReal_le_one.mpr
    have hp : 0≤η := by dsimp [η,radius];positivity
    nlinarith only [mul_nonneg (sq_nonneg (N:ℝ)) hp]
  constructor
  · calc
      _ ≤ f*((∑ n ∈ A,L n) + ∑' n,if N<n then L n else 0) :=
        mul_le_mul_of_nonneg_left (trunc_total L h N).2 bot_le
      _ ≤ (∑ n ∈ A,D n) + ∑' n,if N<n then L n else 0 := by
        rw [mul_add]
        exact add_le_add ha.1 (mul_le_of_le_one_left bot_le hf)
      _ ≤ _ := add_le_add (trunc_total D h N).1 (continuum_high_rank N hU)
  · exact (trunc_total D h N).2.trans (add_le_add (ha.2.trans (trunc_total U h N).1) hd)

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

noncomputable def ranks (B : ℝ) : ℕ := ⌈(5/log 2)*log B⌉₊

lemma rank_large {B : ℝ} (hB : 0<B) : B^5 ≤ (2:ℝ)^(ranks B) := by
  have hL : 0<log 2 := log_pos (by norm_num)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  have hh := mul_le_mul_of_nonneg_right (Nat.le_ceil ((5/log 2)*log B)) hL.le
  change (5/log 2)*log B*log 2 ≤ (ranks B:ℝ)*log 2 at hh
  convert! hh using 1
  field_simp
  ring

lemma rank_small {c C : ℝ} (hc : 0<c) (hC : 0<C) (w B : ℝ → ℝ)
    (hw : Tendsto w atTop atTop) (hB : Tendsto B atTop atTop)
    (hcomp : ∀ᶠ z in atTop,log (B z) ≤ 2*log (w z)) :
    Tendsto (fun z => ((ranks (B z):ℝ)+2)^2*radius c C (w z)) atTop (𝓝 0) := by
  let K := 2*(5/log 2)+3
  have hL : 0<log 2 := log_pos (by norm_num)
  have hK : 0≤5/log 2 := by positivity
  have hh := (squared_log_radius (C:=C) hc).comp hw
  have hs := hh.const_mul (K^2)
  rw [mul_zero] at hs
  refine squeeze_zero' ?_ ?_ hs
  · exact Filter.Eventually.of_forall (fun z => mul_nonneg (sq_nonneg _) (by unfold radius;positivity))
  · filter_upwards [hcomp,(tendsto_log_atTop.comp hw).eventually (eventually_ge_atTop (1:ℝ)),
      hB.eventually (eventually_ge_atTop (1:ℝ))] with z hz hwz hbz
    have hn := Nat.ceil_lt_add_one (mul_nonneg hK (Real.log_nonneg hbz))
    change (ranks (B z):ℝ) < 5/log 2*log (B z)+1 at hn
    change 1 ≤ log (w z) at hwz
    have hs' : (ranks (B z):ℝ)+2 ≤ K*log (w z) := by
      dsimp [K]
      linarith only [hn,mul_le_mul_of_nonneg_left hz hK,hwz]
    have hpow : ((ranks (B z):ℝ)+2)^2 ≤ (K*log (w z))^2 := by gcongr
    change _ ≤ K^2*((log (w z))^2*radius c C (w z))
    rw [mul_pow] at hpow
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow (by unfold radius; positivity)

theorem band_errors (hh : Harmonic) :
    ∀ᶠ w : ℝ in atTop,∀ B : ℝ,2≤B →
      exp (2*∑ p ∈ primes w B,(p:ℝ)⁻¹) ≤ exp 4*B^2 := by
  obtain ⟨c,C,w₀,hc,hC,hw₀,H⟩ := hh
  have hl := tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)
  have h1 := Real.tendsto_sqrt_atTop.comp hl
  have h2 := Real.tendsto_exp_atBot.comp (h1.const_mul_atTop_of_neg (show -c<0 by linarith))
  have h3 := ((tendsto_const_nhds (x:=C)).mul h2).eventually (eventually_le_nhds (by simp : C*0<1))
  filter_upwards [eventually_ge_atTop w₀,h3] with w hw herr
  have hw1 := hw₀.trans_le hw
  intro B hB
  have G := get_error (c:=c) (C:=C) hw1 hB (fun u hu hub i => by
    have hi := H w hw u B (show 1/2≤u by linarith) hub i true
    simp only [if_true] at hi
    convert! hi using 1)
  change delta c C w 2≤1 at herr
  have hmass : 2*(∑ p ∈ primes w B,(p:ℝ)⁻¹) ≤4+ (log B+log B) := by
    linarith only [(abs_le.mp G.1).1,herr,Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  have hb : 0<B := by linarith
  simpa only [exp_add,exp_log hb,pow_two] using! exp_le_exp.mpr hmass

private lemma budget_limits {c C : ℝ} (hc : 0<c) (hC : 0<C) (w B : ℝ → ℝ)
    (hw : Tendsto w atTop atTop) (hB : Tendsto B atTop atTop)
    (hcomp : ∀ᶠ z in atTop,log (B z)≤2*log (w z)) :
    let N := fun z => ranks (B z)
    let η := fun z => radius c C (w z)
    Tendsto η atTop (𝓝 0) ∧ Tendsto (fun z => (N z:ℝ)*η z) atTop (𝓝 0) ∧
      Tendsto (fun z => (N z:ℝ)^2*η z) atTop (𝓝 0) := by
  intro N η
  have hs:=rank_small hc hC w B hw hB hcomp
  have hp (z : ℝ) : 0≤η z := by dsimp [η,radius];positivity
  have hN (z : ℝ) : 0≤(N z:ℝ) := Nat.cast_nonneg _
  refine ⟨squeeze_zero (fun z => hp z) (fun z => ?_) hs,
    squeeze_zero (fun z => mul_nonneg (hN z) (hp z)) (fun z => ?_) hs,
    squeeze_zero (fun z => mul_nonneg (sq_nonneg _) (hp z)) (fun z => ?_) hs⟩
  · change η z ≤ ((N z:ℝ)+2)^2*η z
    exact le_mul_of_one_le_left (hp z) (by nlinarith only [sq_nonneg (N z:ℝ),hN z])
  · change (N z:ℝ)*η z ≤ ((N z:ℝ)+2)^2*η z
    exact mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg (N z:ℝ),hN z]) (hp z)
  · change (N z:ℝ)^2*η z ≤ ((N z:ℝ)+2)^2*η z
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hN z]) (hp z)

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

noncomputable def continuum (h : ℕ → Prop) (B R a b : ℝ) := total h (fun n => volume (domain n R B a b))

def ShellLimit (h : ℕ → Prop) (a b : ℝ) (T : ℝ≥0∞) := ∀ U R' a' b' : ℝ → ℝ,
  Tendsto U atTop atTop → Tendsto (fun z => R' z/U z) atTop (𝓝 2) →
  Tendsto a' atTop (𝓝 a) → Tendsto b' atTop (𝓝 b) →
  Tendsto (fun z => ENNReal.ofReal ((U z)^2)*continuum h (U z) (R' z) (a' z) (b' z)) atTop (𝓝 T)

private lemma perturbed_limit {h : ℕ → Prop} {a b : ℝ} {T : ℝ≥0∞} (limit : ShellLimit h a b T)
    {B R e d k a' b' : ℝ → ℝ} (hB : Tendsto B atTop atTop)
    (hR : Tendsto (fun z => R z/B z) atTop (𝓝 2)) (he : Tendsto e atTop (𝓝 0))
    (hd : Tendsto d atTop (𝓝 0)) (hk : Tendsto k atTop (𝓝 1))
    (ha : Tendsto a' atTop (𝓝 a)) (hb : Tendsto b' atTop (𝓝 b)) :
    Tendsto (fun z => ENNReal.ofReal ((B z)^2)*continuum h (k z*(B z+e z))
      (k z*(R z+d z)) (a' z) (b' z)) atTop (𝓝 T) := by
  let U := fun z => k z*(B z+e z)
  have hU0 := hB.atTop_add he
  have hU : Tendsto U atTop atTop := hk.pos_mul_atTop zero_lt_one hU0
  have hBne := hB.eventually_ne_atTop (0:ℝ)
  have hkne := hk.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have hh : Tendsto (fun z => (B z+e z)/B z) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add (he.div_atTop hB)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hBne] with z hz
    rw [add_div,div_self hz]
  have hnum : Tendsto (fun z => (R z+d z)/B z) atTop (𝓝 2) := by
    simpa only [add_zero,add_div] using! hR.add (hd.div_atTop hB)
  have hr : Tendsto (fun z => (k z*(R z+d z))/U z) atTop (𝓝 2) := by
    have h := hnum.div hh one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hBne,hkne] with z hz hzk
    dsimp [U]
    field_simp
  have hrel : Tendsto (fun z => B z/U z) atTop (𝓝 1) := by
    have h := (hk.mul hh).inv₀ (by norm_num)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [hBne,hkne] with z hz hzk
    dsimp [U]
    field_simp
  have hcoef : Tendsto (fun z => ENNReal.ofReal ((B z/U z)^2)) atTop (𝓝 1) := by
    simpa only [one_pow, ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (hrel.pow 2)
  have hlim := limit U (fun z => k z*(R z+d z)) a' b' hU hr ha hb
  have hh2 := ENNReal.Tendsto.mul hcoef (Or.inl one_ne_zero) hlim (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hh2
  refine hh2.congr' ?_
  filter_upwards [hU.eventually_ne_atTop 0] with z hu
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _),div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hu)]

private lemma squeeze_budget {T : ℝ≥0∞} {f l u e d : ℝ → ℝ≥0∞}
    (hl : Tendsto l atTop (𝓝 T)) (hu : Tendsto u atTop (𝓝 T))
    (he : Tendsto e atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (h : ∀ᶠ z in atTop,l z≤f z+e z ∧ f z≤u z+d z) : Tendsto f atTop (𝓝 T) := by
  have hh := (ENNReal.tendsto_sub (Or.inr (show (0:ℝ≥0∞)≠⊤ by simp))).comp (hl.prodMk_nhds he)
  have h1 : Tendsto (fun z => l z-e z) atTop (𝓝 T) := by simpa only [tsub_zero] using! hh
  have h2 : Tendsto (fun z => u z+d z) atTop (𝓝 T) := by simpa only [add_zero] using hu.add hd
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2
  · exact h.mono (fun _ hh => tsub_le_iff_right.mpr hh.1)
  · exact h.mono (fun _ hh => hh.2)

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

private lemma scaled_error_le {U V K : ℝ} (hU : 0<U) (_hV : 0≤V) (hK : 0≤K) (hV' : V≤K*U^2) :
    ENNReal.ofReal (U^2)*ENNReal.ofReal (V/(2:ℝ)^(ranks U)) ≤ ENNReal.ofReal (K/U) := by
  rw [←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ U^2*(K*U^2/U^5) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply div_le_div₀ _ hV' (by positivity) (rank_large hU)
      positivity
    _ = _ := by field_simp

theorem discrete_shell_limit (hh : Harmonic) (w B R : ℝ → ℝ)
    (hw : Tendsto w atTop atTop) (hB : Tendsto B atTop atTop)
    (hcomp : ∀ᶠ z in atTop,log (B z) ≤ 2*log (w z))
    (hR : Tendsto (fun z => R z/B z) atTop (𝓝 2))
    (h : ℕ → Prop) (a b : ℝ) (T : ℝ≥0∞) (limit : ShellLimit h a b T) :
    Tendsto (fun z => ENNReal.ofReal ((B z)^2) * total h (fun n => count (primes (w z) (B z))
      (fun p => (p:ℝ)⁻¹) (expo (w z)) n (R z) a b)) atTop (𝓝 T) := by
  obtain ⟨c,C,hc,hC,_,H⟩ := full_sandwich hh
  let N := fun z => ranks (B z)
  let η := fun z => radius c C (w z)
  let t := fun z => (N z:ℝ)*(3*η z)
  let d := fun z => budget (N z) (η z)
  let g := fun z => ((N z:ℝ)+2)*η z
  let k := fun z => 2/(2-η z)
  let f := fun z => ENNReal.ofReal (1-3*(N z:ℝ)^2*η z)
  obtain ⟨hη,h1,h2⟩ := budget_limits hc hC w B hw hB hcomp
  change Tendsto η atTop (𝓝 0) at hη
  change Tendsto (fun z => (N z:ℝ)*η z) atTop (𝓝 0) at h1
  change Tendsto (fun z => (N z:ℝ)^2*η z) atTop (𝓝 0) at h2
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [t, mul_assoc, mul_left_comm, mul_comm,zero_mul] using! h1.const_mul 3
  have hd : Tendsto d atTop (𝓝 0) := by
    have he := ((h2.const_mul 3).add (h1.const_mul 7)).add (hη.const_mul 2)
    norm_num at he
    convert! he using 1
    funext z
    dsimp [d,budget,err]
    ring
  have hg : Tendsto g atTop (𝓝 0) := by
    have he := h1.add (hη.const_mul 2)
    norm_num at he
    convert! he using 1
    funext z
    dsimp [g]
    ring
  have hk : Tendsto k atTop (𝓝 1) := by
    have he := (tendsto_const_nhds (x:=(2:ℝ))).div ((tendsto_const_nhds (x:=(2:ℝ))).sub hη) (by norm_num)
    simpa only [sub_zero,div_self (by norm_num : (2:ℝ)≠0)] using! he
  have hf : Tendsto f atTop (𝓝 1) := by
    have he := (tendsto_const_nhds (x:=(1:ℝ))).sub (h2.const_mul 3)
    simpa only [f,mul_assoc,mul_zero,sub_zero,ENNReal.ofReal_one] using! ENNReal.tendsto_ofReal he
  let L := fun z => continuum h (B z-t z) (R z-d z) (a+2*d z) (b-2*d z)
  let U := fun z => continuum h (k z*B z) (k z*(R z+g z)) (k z*(a-2*g z)) (k z*(b+2*g z))
  have hL : Tendsto (fun z => ENNReal.ofReal ((B z)^2)*L z) atTop (𝓝 T) := by
    have hu := perturbed_limit limit hB hR (by simpa only [neg_zero] using ht.neg) (by simpa only [neg_zero] using hd.neg) (tendsto_const_nhds (x:=(1:ℝ)))
      (by simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x:=a)).add (hd.const_mul 2)) (by simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=b)).sub (hd.const_mul 2))
    simpa only [L,neg_zero,one_mul,←sub_eq_add_neg, mul_zero,add_zero,sub_zero] using! hu
  have hU : Tendsto (fun z => ENNReal.ofReal ((B z)^2)*U z) atTop (𝓝 T) := by
    have hu := perturbed_limit limit hB hR (tendsto_const_nhds (x:=(0:ℝ))) hg hk
      (by simpa only [mul_zero,sub_zero,one_mul] using hk.mul ((tendsto_const_nhds (x:=a)).sub (hg.const_mul 2))) (by simpa only [mul_zero,add_zero,one_mul] using hk.mul ((tendsto_const_nhds (x:=b)).add (hg.const_mul 2)))
    simpa only [U,one_mul, mul_zero,add_zero,sub_zero] using! hu
  have hL' := ENNReal.Tendsto.mul hf (Or.inl one_ne_zero) hL (Or.inr ENNReal.one_ne_top)
  rw [one_mul] at hL'
  have hlow : Tendsto (fun z => ENNReal.ofReal ((B z)^2)*(f z*L z)) atTop (𝓝 T) := by
    simpa only [mul_left_comm] using! hL'
  have herr (K : ℝ) : Tendsto (fun z => ENNReal.ofReal (K/B z)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using! ENNReal.tendsto_ofReal ((tendsto_const_nhds (x:=K)).div_atTop hB)
  apply squeeze_budget hlow hU (herr 1) (herr (exp 4))
  have hnear : Tendsto (fun z => B z-t z) atTop atTop := by simpa only [sub_eq_add_neg] using hB.atTop_add ht.neg
  filter_upwards [hw.eventually H,hw.eventually (band_errors hh),hB.eventually (eventually_ge_atTop (2:ℝ)),
    hnear.eventually (eventually_ge_atTop (1:ℝ)),ht.eventually (eventually_le_nhds (by norm_num : (0:ℝ)<1)),
    hη.eventually (eventually_lt_nhds (by norm_num : (0:ℝ)<2))] with z hz hsum hb hstart hlength hradius
  have tt := hz (B z) hb (N z) (R z) a b h hstart hlength hradius
  let scale := ENNReal.ofReal ((B z)^2)
  have hpos : 0<B z := by linarith
  have hηpos : 0≤η z := by dsimp [η,radius];positivity
  have htpos : 0≤t z := by dsimp [t];positivity
  have hcutpos : 0≤B z-t z := by linarith
  have hlo := mul_le_mul_of_nonneg_left tt.1 (show (0:ℝ≥0∞) ≤ scale from bot_le)
  have hup := mul_le_mul_of_nonneg_left tt.2 (show (0:ℝ≥0∞) ≤ scale from bot_le)
  rw [mul_add] at hlo hup
  refine ⟨hlo.trans (add_le_add le_rfl ?_),hup.trans (add_le_add (le_of_eq (by dsimp only [scale,U,k,g,η,continuum]; simp only [mul_assoc])) ?_)⟩
  · apply scaled_error_le hpos (sq_nonneg _) zero_le_one
    rw [one_mul]
    exact pow_le_pow_left₀ hcutpos (by linarith) _
  · exact scaled_error_le hpos (exp_pos _).le (exp_pos _).le (hsum (B z) hb)

end CompactPrimeBoxTransport

open scoped Classical
namespace CompactPrimeBoxTransport

theorem all_subsets (P : Finset ℕ) (w e : ℕ → ℝ) (he : StrictMonoOn e P)
    (h : ℕ → Prop) (R a b : ℝ) :
    total h (fun n => count P w e n R a b) =
      ∑ s ∈ P.powerset.filter (fun s => h s.card ∧ suffixGate s e R ∧ (R-∑ p ∈ s,e p) ∈ Icc a b),
        ∏ p ∈ s, ENNReal.ofReal (w p) := by
  classical
  let A := (Finset.range (P.card+1)).filter h
  have hh (n : ℕ) (hn : P.card<n) : subsets P e n R a b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hf := Finset.mem_filter.mp hs
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hf.1)
    omega
  have ht : (∑' n : ℕ,if h n then count P w e n R a b else 0) = (∑ n ∈ Finset.range (P.card+1),if h n then count P w e n R a b else 0) := tsum_eq_sum
    (fun n hn => by
      have hn' : P.card<n := by simp only [Finset.mem_range,not_lt] at hn;omega
      simp only [count_eq_subsets _ _ _ he,hh n hn',Finset.sum_empty,ite_self])
  unfold total
  apply ht.trans
  rw [←Finset.sum_filter, sum_count_eq _ _ _ he,cutoffMass]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro s hs
  have hc := Finset.card_le_card (Finset.mem_powerset.mp hs)
  simp [Finset.mem_range,hc]

noncomputable def rootValue (w : ℝ) (Y : ℕ) := log (Y:ℝ)/log w+2-1/100
noncomputable def terminal (w : ℝ) (Y : ℕ) (s : Finset ℕ) := log ((Y:ℝ)/(∏ p ∈ s,(p:ℝ)))/log w+2-1/100
noncomputable def frozenFamily (z w : ℝ) (Y : ℕ) := by
  classical
  let P := (Finset.Icc (⌊w^2⌋₊+1) ⌊z⌋₊).filter Nat.Prime
  exact P.powerset.filter fun s => ∀ p∈s, let t:=s.filter (p ≤ ·)
    Even t.card → max (2*expo w p) (expo w p+2) ≤ terminal w Y t

noncomputable def frozenMass (z w : ℝ) (Y : ℕ) (h : ℕ → Prop) (a b : ℝ) := by
  classical
  exact ∑ s ∈ (frozenFamily z w Y).filter (fun s => h s.card ∧ terminal w Y s∈Icc a b),
    ∏ p ∈ s, ENNReal.ofReal ((p:ℝ)⁻¹)

theorem frozen_shell_eq {z w : ℝ} {Y : ℕ} (hz : 0<z) (hw : 1<w) (hY : Y≠0)
    (h : ℕ → Prop) (a b : ℝ) :
    total h (fun n => count (primes w (log z/log w)) (fun p => (p:ℝ)⁻¹)
      (expo w) n (rootValue w Y) a b) = frozenMass z w Y h a b := by
  classical
  let B := log z/log w
  let P := primes w B
  have he := (expo_strict (B:=B) hw).mono (Finset.filter_subset _ _ : P ⊆ _)
  rw [all_subsets (primes w (log z / log w)) (fun p => (p:ℝ)⁻¹) (expo w) he h (rootValue w Y) a b, frozenMass, frozenFamily,←prime_alphabet hz hw]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext s
  simp only [Finset.mem_filter,Finset.mem_powerset]
  by_cases hsub : s ⊆ P
  · have hpos (p : ℕ) (hp : p ∈ s) : 0<p := (Nat.mem_primesLE.mp (Finset.mem_filter.mp (hsub hp)).1).2.pos
    have hg (t : Finset ℕ) (ht : t ⊆ s) : terminal w Y t = rootValue w Y-∑ q ∈ t,expo w q :=
      literal_gap (by exact_mod_cast hY) t (fun q hq => hpos q (ht hq))
    have he2 (p : ℕ) (hp : p∈s) : max (2*expo w p) (expo w p+2) = 2*expo w p :=
      max_eq_left (by linarith only [(Finset.mem_filter.mp (hsub hp)).2])
    have hgate : (∀ p∈s,let t:=s.filter (p ≤ ·)
        Even t.card → max (2*expo w p) (expo w p+2) ≤ terminal w Y t) ↔ suffixGate s (expo w) (rootValue w Y) := by
      unfold suffixGate
      dsimp only
      constructor <;> intro h p hp he <;> simpa only [he2 p hp,hg _ (Finset.filter_subset _ _)] using! h p hp he
    rw [hgate,hg s (Finset.Subset.refl _)]
    tauto
  · tauto

theorem frozen_shell_limit (hh : Harmonic) (w : ℝ → ℝ) (Y : ℝ → ℕ)
    (hw : Tendsto w atTop atTop) (hB : Tendsto (fun z => log z/log (w z)) atTop atTop)
    (hcomp : ∀ᶠ z in atTop,log (log z/log (w z)) ≤ 2*log (w z))
    (hR : Tendsto (fun z => rootValue (w z) (Y z)/(log z/log (w z))) atTop (𝓝 2))
    (h : ℕ → Prop) (a b : ℝ) (T : ℝ≥0∞) (limit : ShellLimit h a b T) :
    Tendsto (fun z => ENNReal.ofReal ((log z/log (w z))^2)*frozenMass z (w z) (Y z) h a b)
      atTop (𝓝 T) := by
  have hh' := discrete_shell_limit hh w (fun z => log z/log (w z)) (fun z => rootValue (w z) (Y z))
    hw hB hcomp hR h a b T limit
  apply hh'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),hw.eventually (eventually_gt_atTop (1:ℝ)),
    hB.eventually (eventually_ge_atTop (3:ℝ)),hR.eventually (eventually_ge_nhds (by norm_num : (1:ℝ)<2))]
    with z hz hww hb hr
  have hY : Y z≠0 := by
    intro hy
    change 1≤rootValue (w z) (Y z)/(log z/log (w z)) at hr
    change 3≤log z/log (w z) at hb
    rw [rootValue,hy,Nat.cast_zero,Real.log_zero,zero_div,zero_add] at hr
    have := (le_div_iff₀ (by linarith : 0<log z/log (w z))).mp hr
    linarith
  rw [frozen_shell_eq hz hww hY]

end CompactPrimeBoxTransport

namespace CompactPrimeBoxTransport

private lemma continuum_mono (h : ℕ → Prop) (B R : ℝ) {a b x y : ℝ} (hx : x≤a) (hy : b≤y) :
    continuum h B R a b ≤ continuum h B R x y := by
  classical
  unfold continuum total
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs
  · apply measure_mono
    intro z hz
    exact ⟨hz.1,hz.2.1,hz.2.2.1,hx.trans hz.2.2.2.1,hz.2.2.2.2.trans hy⟩
  · rfl

private lemma continuum_empty (h : ℕ → Prop) (B R : ℝ) {a b : ℝ} (he : b<a) :
    continuum h B R a b = 0 := by
  classical
  have hz (n : ℕ) : domain n R B a b = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z h
    exact he.not_ge (h.2.2.2.1.trans h.2.2.2.2)
  simp [continuum,total,hz]

theorem moving_from_fixed (h : ℕ → Prop) (ρ : ℝ → ℝ) (hρ : Continuous ρ) (hn : ∀ x,0≤ρ x)
    (fixed : ∀ (U R : ℝ → ℝ),Tendsto U atTop atTop → Tendsto (fun z => R z/U z) atTop (𝓝 2) →
      ∀ x y : ℝ,x≤y → Tendsto (fun z => ENNReal.ofReal ((U z)^2)*continuum h (U z) (R z) x y)
        atTop (𝓝 (ENNReal.ofReal (∫ t in x..y,ρ t)))) (a b : ℝ) :
    ShellLimit h a b (ENNReal.ofReal (∫ t in a..b,ρ t)) := by
  intro U R a' b' hU hR ha hb
  let F := fun x y : ℝ => ENNReal.ofReal (∫ t in x..y,ρ t)
  have hi (s t : ℝ) : IntervalIntegrable ρ volume s t := hρ.intervalIntegrable _ _
  have cont : Continuous (Function.uncurry F) := by
    have hc := intervalIntegral.continuous_primitive hi 0
    have hh := ENNReal.continuous_ofReal.comp ((hc.comp (continuous_snd : Continuous (Prod.snd : ℝ×ℝ→ℝ))).sub (hc.comp continuous_fst))
    convert! hh using 1
    funext p
    exact congrArg ENNReal.ofReal (intervalIntegral.integral_interval_sub_left (hi 0 p.2) (hi 0 p.1)).symm
  have all (x y : ℝ) : Tendsto (fun z => ENNReal.ofReal ((U z)^2)*continuum h (U z) (R z) x y) atTop (𝓝 (F x y)) := by
    by_cases he : x≤y
    · exact fixed U R hU hR x y he
    · have hh : (∫ t in x..y,ρ t)≤0 := by
        rw [intervalIntegral.integral_symm]
        exact neg_nonpos.mpr (intervalIntegral.integral_nonneg (le_of_not_ge he) (fun t _ => hn t))
      simp only [F,continuum_empty h _ _ (lt_of_not_ge he),mul_zero,ENNReal.ofReal_eq_zero.mpr hh]
      exact tendsto_const_nhds
  have near (s t : ℝ → ℝ) (hs : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto t (𝓝[>] (0:ℝ)) (𝓝 b)) :
      Tendsto (fun u => F (s u) (t u)) (𝓝[>] (0:ℝ)) (𝓝 (F a b)) :=
    (cont.tendsto (a,b)).comp (hs.prodMk_nhds ht)
  have hu : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hap : Tendsto (fun t : ℝ => a+t) (𝓝[>] 0) (𝓝 a) := by simpa using! (tendsto_const_nhds (x:=a)).add hu
  have ham : Tendsto (fun t : ℝ => a-t) (𝓝[>] 0) (𝓝 a) := by simpa using! (tendsto_const_nhds (x:=a)).sub hu
  have hbp : Tendsto (fun t : ℝ => b+t) (𝓝[>] 0) (𝓝 b) := by simpa using! (tendsto_const_nhds (x:=b)).add hu
  have hbm : Tendsto (fun t : ℝ => b-t) (𝓝[>] 0) (𝓝 b) := by simpa using! (tendsto_const_nhds (x:=b)).sub hu
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨t,ht,hl⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t:ℝ in 𝓝[>] 0, t∈Ioi 0)
      ((near _ _ hap hbm).eventually (eventually_gt_nhds hx))).exists
    have hbound := (all (a+t) (b-t)).eventually (eventually_gt_nhds hl)
    have ht' : 0<t := ht
    filter_upwards [hbound,ha.eventually (eventually_le_nhds (show a<a+t by linarith)),
      hb.eventually (eventually_ge_nhds (show b-t<b by linarith))] with z hz hza hzb
    exact hz.trans_le (mul_le_mul_of_nonneg_left (continuum_mono h _ _ hza hzb) bot_le)
  · intro x hx
    obtain ⟨t,ht,hl⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t:ℝ in 𝓝[>] 0, t∈Ioi 0)
      ((near _ _ ham hbp).eventually (eventually_lt_nhds hx))).exists
    have hbound := (all (a-t) (b+t)).eventually (eventually_lt_nhds hl)
    have ht' : 0<t := ht
    filter_upwards [hbound,ha.eventually (eventually_ge_nhds (show a-t<a by linarith)),
      hb.eventually (eventually_le_nhds (show b<b+t by linarith))] with z hz hza hzb
    exact (mul_le_mul_of_nonneg_left (continuum_mono h _ _ hza hzb) bot_le).trans_lt hz

end CompactPrimeBoxTransport
theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H3 := by
  intro hh h ρ hc hn fixed w Y B hw hB hcomp hR a b
  exact CompactPrimeBoxTransport.frozen_shell_limit hh w Y hw hB hcomp hR h a b _
    (CompactPrimeBoxTransport.moving_from_fixed h ρ hc hn fixed a b)
