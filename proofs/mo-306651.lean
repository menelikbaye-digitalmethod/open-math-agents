import OMAStatements.S_mo_306651
import Mathlib

namespace OMA.S_mo_306651
noncomputable section
section
open Set Real

theorem carpet_swap (x y : ℝ) : (x,y) ∈ carpet ↔ (y,x) ∈ carpet := by
  constructor <;> rintro ⟨a,b,hx,hy,h⟩ <;> exact ⟨b,a,hy,hx,fun n => (h n).symm⟩

theorem strip {x y : ℝ} (hx : x ∈ cantorSet) (hy : y ∈ Icc (0:ℝ) 1) : (x,y) ∈ carpet := by
  rw [cantorSet_eq_zero_two_ofDigits] at hx
  obtain ⟨a,ha,he⟩ := hx
  have h : y ∈ range (@ofDigits 3) := by simpa only [Set.image_univ] using (Real.ofDigits_SurjOn (b:=3) (by decide) hy)
  obtain ⟨b,hb⟩ := h
  exact ⟨a,b,he,hb,fun j => Or.inl (ha j)⟩
end

section
open Set Real
open scoped ENNReal NNReal

def copyAt (e : ℝ) (n : ℕ) (t : ℝ) := e + (1/3:ℝ)^n * (t-e)

theorem copy_cantor (e : ℝ) (he : e=0 ∨ e=1) (n : ℕ) {t : ℝ} (ht : t∈cantorSet) :
    copyAt e n t ∈ cantorSet := by
  induction n with
  | zero => simpa [copyAt] using ht
  | succ n ih =>
    rw [cantorSet_eq_union_halves]
    rcases he with rfl|rfl
    · exact Or.inl ⟨_,ih,by simp [copyAt,pow_succ];ring⟩
    · exact Or.inr ⟨_,ih,by simp [copyAt,pow_succ];ring⟩

theorem copy_dim (e : ℝ) (n : ℕ) : dimH cantorSet ≤ dimH (copyAt e n '' cantorSet) := by
  let c := (1/3:ℝ)^n
  have hc : 0<c := by dsimp [c]; positivity
  let inv (s : ℝ) := e + (s-e)/c
  have hl : LipschitzWith (Real.toNNReal c⁻¹) inv := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [inv,Real.dist_eq,Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    rw [show e+(a-e)/c-(e+(b-e)/c)=(a-b)/c by ring,abs_div,abs_of_pos hc]
    ring_nf
    exact le_rfl
  have h : cantorSet ⊆ inv '' (copyAt e n '' cantorSet) := by
    intro t ht
    exact ⟨_,⟨t,ht,rfl⟩,by dsimp [inv,copyAt,c];field_simp;ring⟩
  exact (dimH_mono h).trans (hl.dimH_image_le _)

theorem entry_x {x y u v b e f : ℝ} (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (he : e=0 ∨ e=1) (hf : f∈Icc (0:ℝ) 1) (h1 : e=x+b*u) (h2 : f=y+b*v) :
    dimH cantorSet ≤ dimH (carpet ∩ line (x,y) (u,v)) := by
  let gap := |x-e|
  have hg : 0 < gap := by rcases he with rfl|rfl <;> dsimp [gap] <;> rw [abs_pos] <;> linarith [hx.1,hx.2]
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hg (by norm_num : (1/3:ℝ)<1)
  have hs : copyAt e n '' cantorSet ⊆ Prod.fst '' (carpet ∩ line (x,y) (u,v)) := by
    rintro _ ⟨t,ht,rfl⟩
    let z := copyAt e n t
    have hc := copy_cantor e he n ht
    have ht' := cantorSet_subset_unitInterval ht
    have hw : 0≤(1/3:ℝ)^n := by positivity
    have ne : x-e ≠ 0 := abs_pos.mp hg
    let r := (z-e)/(x-e)
    have hr : r ∈ Icc (0:ℝ) 1 := by
      rcases he with rfl|rfl
      · have hx0 := hx.1
        dsimp [r,z,copyAt,gap] at *
        simp only [sub_zero,zero_add,abs_of_pos hx0] at hn ⊢
        constructor
        · exact div_nonneg (mul_nonneg hw ht'.1) hx0.le
        · apply (div_le_one hx0).mpr
          nlinarith [mul_nonneg hw (sub_nonneg.mpr ht'.2)]
      · have hx1 := hx.2
        dsimp [r,z,copyAt,gap] at *
        rw [abs_of_neg (by linarith : x-1<0)] at hn
        constructor
        · apply div_nonneg_of_nonpos <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hw (sub_nonpos.mpr ht'.2)]
        · apply (div_le_one_of_neg (by linarith : x-1<0)).mpr
          nlinarith [mul_nonneg hw ht'.1]
    have heq : r*(x-e)=z-e := div_mul_cancel₀ _ ne
    let w := (1-r)*f+r*y
    have hw' : w∈Icc (0:ℝ) 1 := by
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hf.1) (mul_nonneg hr.1 hy.1)
      · dsimp [w]; nlinarith [mul_nonneg (sub_nonneg.mpr hr.2) (sub_nonneg.mpr hf.2),mul_nonneg hr.1 (sub_nonneg.mpr hy.2)]
    refine ⟨(z,w),⟨strip hc hw', (1-r)*b,?_,?_⟩,rfl⟩
    · change z=x+(1-r)*b*u
      linear_combination -heq + (1-r)*h1
    · change (1-r)*f+r*y=y+(1-r)*b*v
      linear_combination (1-r)*h2
  exact (copy_dim e n).trans ((dimH_mono hs).trans (LipschitzWith.prod_fst.dimH_image_le _))
end

section
open Set Real

theorem swap_dim (x y u v : ℝ) : dimH (carpet ∩ line (y,x) (v,u)) ≤ dimH (carpet ∩ line (x,y) (u,v)) := by
  have sub : carpet ∩ line (y,x) (v,u) ⊆ Prod.swap '' (carpet ∩ line (x,y) (u,v)) := by
    rintro ⟨a,b⟩ ⟨hs,t,ht,ht'⟩
    exact ⟨(b,a),⟨(carpet_swap a b).mp hs,t,ht',ht⟩,rfl⟩
  have hl : LipschitzWith 1 (Prod.swap : Point → Point) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b; simp [Prod.dist_eq,max_comm]
  exact (dimH_mono sub).trans (hl.dimH_image_le _)

theorem interior_slice (x y u v : ℝ) (hx : x∈Ioo (0:ℝ) 1) (hy : y∈Ioo (0:ℝ) 1)
    (hv : u≠0 ∨ v≠0) : dimH cantorSet ≤ dimH (carpet ∩ line (x,y) (u,v)) := by
  have hX : x∈Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have hY : y∈Icc (0:ℝ) 1 := ⟨hy.1.le,hy.2.le⟩
  by_cases hu : u=0
  · subst u
    apply (entry_x (u:=v) (v:=0) (b:=-y/v) hy hX (Or.inl rfl) hX ?_ (by simp)).trans (swap_dim ..)
    field_simp [hv.resolve_left (not_not_intro rfl)]
    ring
  let b := -x/u
  have hb : b*u = -x := div_mul_cancel₀ _ hu
  let w := y+b*v
  by_cases hw : w∈Icc (0:ℝ) 1
  · exact entry_x hx hY (Or.inl rfl) hw (by linarith) rfl
  have hit (e : ℝ) (he : e=0 ∨ e=1) (r : ℝ) (hr : r∈Icc (0:ℝ) 1) (eq : r*(w-y)=e-y) :
      dimH cantorSet ≤ dimH (carpet ∩ line (x,y) (u,v)) := by
    have hfr : (1-r)*x ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg (sub_nonneg.mpr hr.2) hX.1,
      by nlinarith [mul_nonneg hr.1 hX.1,hX.2]⟩
    apply (entry_x (b:=r*b) hy hX he hfr ?_ ?_).trans (swap_dim ..)
    · dsimp [w] at eq
      linarith only [show r*(y+b*v-y)=r*b*v by ring,eq]
    · linear_combination -r*hb
  by_cases h : w < 0
  · apply hit 0 (Or.inl rfl) ((0-y)/(w-y))
    · constructor
      · exact div_nonneg_of_nonpos (by linarith [hy.1]) (by linarith [hy.1])
      · exact (div_le_one_of_neg (by linarith [hy.1] : w-y<0)).mpr (by linarith)
    · exact div_mul_cancel₀ _ (by linarith [hy.1])
  · have hw1 : 1 < w := lt_of_not_ge fun hh => hw ⟨le_of_not_gt h,hh⟩
    apply hit 1 (Or.inr rfl) ((1-y)/(w-y))
    · constructor
      · exact div_nonneg (by linarith [hy.2]) (by linarith [hy.2])
      · exact (div_le_one (by linarith [hy.2] : 0<w-y)).mpr (by linarith)
    · exact div_mul_cancel₀ _ (by linarith [hy.2])
end

section
open Set Real
open scoped ENNReal NNReal

abbrev digit (a : ℕ → Fin 2) (i : ℕ) : Fin 3 := ⟨2*(a i).val,by have := (a i).isLt; omega⟩

def code (a : ℕ → Fin 2) := ofDigits (digit a)

theorem pow_scale (n : ℕ) : (((3:ℝ)^n)⁻¹) ^ (exponent:ℝ) = ((2:ℝ)^n)⁻¹ := by
  have h : (3:ℝ)^(exponent:ℝ)=2 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),mul_comm,
    Real.rpow_mul_natCast (by norm_num),h]

theorem code_sep_aux (a b : ℕ → Fin 2) (n : ℕ) (ha : a n=0) (hb : b n=1)
    (hp : ∀ j<n, a j=b j) : ((3:ℝ)^(n+1))⁻¹ ≤ code b-code a := by
  have eq : ∑ j ∈ Finset.range n, ofDigitsTerm (digit a) j = ∑ j ∈ Finset.range n, ofDigitsTerm (digit b) j :=
    Finset.sum_congr rfl fun j hj => by simp [ofDigitsTerm,digit,hp j (Finset.mem_range.mp hj)]
  unfold code
  rw [ofDigits_eq_sum_add_ofDigits (digit a) (n+1),ofDigits_eq_sum_add_ofDigits (digit b) (n+1),
    Finset.sum_range_succ,Finset.sum_range_succ,eq]
  have hr : 0≤((3:ℝ)^(n+1))⁻¹ := by positivity
  have A := ofDigits_le_one (fun i => digit a (i+(n+1)))
  have B := ofDigits_nonneg (fun i => digit b (i+(n+1)))
  simp only [ofDigitsTerm,digit,ha,hb] at *
  norm_num only [Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,zero_mul,mul_zero,mul_one,add_zero] at *
  nlinarith [mul_nonneg hr (sub_nonneg.mpr A),mul_nonneg hr B]

theorem code_sep {a b : ℕ → Fin 2} (h : a≠b) : ∃ n, (∀ j<n, a j=b j) ∧ ((3:ℝ)^(n+1))⁻¹ ≤ |code a-code b| := by
  classical
  have diff := Function.ne_iff.mp h
  let n := Nat.find diff
  have hp (j) (hj : j<n) : a j=b j := not_not.mp (Nat.find_min diff hj)
  have hd : a n≠b n := Nat.find_spec diff
  refine ⟨n,hp,?_⟩
  by_cases ha : a n=0
  · have hb : b n=1 := by omega
    exact (code_sep_aux a b n ha hb hp).trans (by linarith [neg_le_abs (code a-code b)])
  · have ha' : a n=1 := by omega
    have hb : b n=0 := by omega
    exact (code_sep_aux b a n hb ha' (fun j h => (hp j h).symm)).trans (le_abs_self _)

theorem code_inj : Function.Injective code := by
  intro a b he
  by_contra hn
  obtain ⟨n,_,h⟩ := code_sep hn
  rw [he,sub_self,abs_zero] at h
  exact (not_le_of_gt (by positivity)) h

theorem code_mem (a : ℕ → Fin 2) : code a ∈ cantorSet :=
  ofDigits_zero_two_sequence_mem_cantorSet (fun i => by dsimp [digit]; intro h; have := congrArg Fin.val h; simp at this)

theorem numeric_lower : (exponent : ℝ≥0∞) ≤ dimH cantorSet := by
  let F (x : ℝ) := ofDigits (Function.invFun code x)
  have eval (a) : F (code a) = ofDigits a := by simp [F,Function.leftInverse_invFun code_inj a]
  have H : HolderOnWith 2 exponent F (range code) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    by_cases he : a=b
    · subst b; simp
    obtain ⟨n,hp,hl⟩ := code_sep he
    have p := Real.rpow_le_rpow (by positivity) hl exponent.coe_nonneg
    rw [pow_scale] at p
    have q := abs_ofDigits_sub_ofDigits_le hp
    have rr : |ofDigits a-ofDigits b| ≤ 2*|code a-code b|^(exponent:ℝ) := by
      have t : ((2:ℝ)^n)⁻¹=2*((2:ℝ)^(n+1))⁻¹ := by rw [pow_succ];field_simp
      linarith
    simp only [edist_dist,Real.dist_eq,eval]
    convert ENNReal.ofReal_le_ofReal rr using 1
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) exponent.coe_nonneg]
    norm_num
  have span : Icc (0:ℝ) 1 ⊆ F '' range code := by
    intro t ht
    obtain ⟨a,_,he⟩ := Real.ofDigits_SurjOn (b:=2) (by decide) ht
    exact ⟨code a,⟨a,rfl⟩,(eval a).trans he⟩
  have hI : dimH (Icc (0:ℝ) 1) = 1 := by
    rw [dimH_of_nonempty_interior (by simp [interior_Icc])]
    simp
  have pos : 0 < exponent := by change (0:ℝ) < log 2 / log 3; positivity
  have hdim : (dimH (Icc (0:ℝ) 1)) ≤ dimH (range code) / (exponent:ℝ≥0∞) := (dimH_mono span).trans (H.dimH_image_le pos)
  rw [hI, ENNReal.le_div_iff_mul_le (Or.inl (mt ENNReal.coe_eq_zero.1 pos.ne')) (Or.inl ENNReal.coe_ne_top),one_mul] at hdim
  exact hdim.trans (dimH_mono (by rintro _ ⟨a,rfl⟩; exact code_mem a))
end

section
open Set Real Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

abbrev TileDigit := {p : Fin 3 × Fin 3 // p.1 ≠ 1 ∨ p.2 ≠ 1}

abbrev Word (n : ℕ) := Fin n → TileDigit

def scale (n : ℕ) : ℝ := ((3:ℝ)^n)⁻¹

def corner {n : ℕ} (w : Word n) : Point :=
  (∑ i, (w i).1.1.val*((3:ℝ)^(i.val+1))⁻¹, ∑ i, (w i).1.2.val*((3:ℝ)^(i.val+1))⁻¹)

def square {n : ℕ} (w : Word n) : Set Point :=
  Icc (corner w).1 ((corner w).1+scale n) ×ˢ Icc (corner w).2 ((corner w).2+scale n)

theorem word_card (n : ℕ) : Fintype.card (Word n) = 8^n := by
  rw [Fintype.card_fun, Fintype.card_fin, show Fintype.card TileDigit = 8 by decide]

theorem cover_carpet (n : ℕ) : carpet ⊆ ⋃ w : Word n, square w := by
  rintro p ⟨a,b,ha,hb,h⟩
  let w : Word n := fun i => ⟨(a i,b i),h i⟩
  apply mem_iUnion.mpr
  refine ⟨w,?_,?_⟩
  all_goals
    first | rw [← ha] | rw [← hb]
  · have e := ofDigits_eq_sum_add_ofDigits a n
    have e' : (corner w).1 = ∑ i ∈ Finset.range n, ofDigitsTerm a i := by
      rw [← Fin.sum_univ_eq_sum_range];rfl
    rw [e,e']
    exact ⟨by linarith [mul_nonneg (show 0 ≤ ((3:ℝ)^n)⁻¹ by positivity) (ofDigits_nonneg (fun i => a (i+n)))],
      by dsimp [scale]; nlinarith [mul_nonneg (show 0 ≤ ((3:ℝ)^n)⁻¹ by positivity) (sub_nonneg.mpr (ofDigits_le_one (fun i => a (i+n))))]⟩
  · have e := ofDigits_eq_sum_add_ofDigits b n
    have e' : (corner w).2 = ∑ i ∈ Finset.range n, ofDigitsTerm b i := by
      rw [← Fin.sum_univ_eq_sum_range];rfl
    rw [e,e']
    exact ⟨by linarith [mul_nonneg (show 0 ≤ ((3:ℝ)^n)⁻¹ by positivity) (ofDigits_nonneg (fun i => b (i+n)))],
      by dsimp [scale]; nlinarith [mul_nonneg (show 0 ≤ ((3:ℝ)^n)⁻¹ by positivity) (sub_nonneg.mpr (ofDigits_le_one (fun i => b (i+n))))]⟩

theorem square_diam {n : ℕ} (w : Word n) : ediam (square w) ≤ ENNReal.ofReal (scale n) := by
  apply ediam_le
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le]
  have hx1 := hx.1; have hx2 := hx.2; have hy1 := hy.1; have hy2 := hy.2
  exact ⟨⟨by linarith [hx1.1,hy1.2],by linarith [hx1.2,hy1.1]⟩,
    ⟨by linarith [hx2.1,hy2.2],by linarith [hx2.2,hy2.1]⟩⟩

def slopeSet (z : Point) (r : ℝ) {n : ℕ} (w : Word n) : Set ℝ :=
  let mid := ((corner w).2-z.2)/((corner w).1-z.1)
  Icc (mid-4*scale n/r) (mid+4*scale n/r)

theorem slope_mem (z p : Point) (r m : ℝ) (hr : 0<r) (hm : m∈Icc (0:ℝ) 1)
    (hs : p.2 = z.2+m*(p.1-z.1)) (hf : r ≤ |p.1-z.1|)
    {n : ℕ} (w : Word n) (hp : p∈square w) (hn : scale n < r/2) :
    m ∈ slopeSet z r w := by
  let a := (corner w).1
  let b := (corner w).2
  have hx : p.1∈Icc a (a+scale n) := hp.1
  have hy : p.2∈Icc b (b+scale n) := hp.2
  have dx : |p.1-a| ≤ scale n := by rw [abs_of_nonneg (sub_nonneg.mpr hx.1)];linarith [hx.2]
  have dy : |p.2-b| ≤ scale n := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)];linarith [hy.2]
  have far : r/2 < |a-z.1| := by linarith [abs_sub_le p.1 a z.1]
  have dne : a-z.1 ≠ 0 := abs_pos.mp (by linarith)
  have num : |m*(a-z.1)-(b-z.2)| ≤ 2*scale n := calc
    _ = |m*(a-p.1)+(p.2-b)| := by congr 1;linear_combination -hs
    _ ≤ |m*(a-p.1)|+|p.2-b| := abs_add_le _ _
    _ ≤ 2*scale n := by
      rw [abs_mul,abs_of_nonneg hm.1,abs_sub_comm a] 
      linarith [mul_le_of_le_one_left (abs_nonneg (p.1-a)) hm.2]
  have eq : m-(b-z.2)/(a-z.1) = (m*(a-z.1)-(b-z.2))/(a-z.1) := by field_simp
  have bd : |m-(b-z.2)/(a-z.1)| ≤ 4*scale n/r := by
    rw [eq,abs_div,div_le_div_iff₀ (abs_pos.mpr dne) hr]
    have hd : (0 : ℝ) ≤ OMA.S_mo_306651.scale n := by dsimp [OMA.S_mo_306651.scale]; positivity
    nlinarith [mul_le_mul_of_nonneg_right num hr.le, mul_nonneg hd (sub_nonneg.mpr far.le)]
  change m∈Icc ((b-z.2)/(a-z.1)-_) ((b-z.2)/(a-z.1)+_)
  exact ⟨by linarith [(abs_le.mp bd).1],by linarith [(abs_le.mp bd).2]⟩
end

section
open Set Real Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

theorem radial_pos : 0 < (radialExp:ℝ) := logb_pos (by norm_num) (by norm_num)

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => ((3:ℝ)^n)⁻¹) atTop (𝓝 0)
  simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(3:ℝ)⁻¹) (by norm_num)

theorem scale_weight (n : ℕ) : (scale n)^(radialExp:ℝ) = (3/8:ℝ)^n := by
  have h : (3:ℝ)^(radialExp:ℝ)=8/3 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [scale,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),h,← inv_pow]
  norm_num

def region (z : Point) (r m : ℝ) : Set Point :=
  {p | p∈carpet ∧ p.2=z.2+m*(p.1-z.1) ∧ r≤|p.1-z.1|}

def weight (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((3/8:ℝ)^n)

def cost (z : Point) (r : ℝ) (n : ℕ) (m : ℝ) : ℝ≥0∞ :=
  ∑ w : Word n, (slopeSet z r w).indicator (fun _ => weight n) m

theorem cost_meas (z : Point) (r : ℝ) (n : ℕ) : Measurable (cost z r n) :=
  Finset.measurable_fun_sum _ (fun w _ => measurable_const.indicator measurableSet_Icc)

theorem cost_integral (z : Point) (r : ℝ) (hr : 0<r) (n : ℕ) :
    (∫⁻ m, cost z r n m) = ENNReal.ofReal (8/r) := by
  unfold cost
  rw [lintegral_finsetSum (f:=fun (w : Word n) => (slopeSet z r w).indicator (fun _ => weight n)) _ (fun w _ => measurable_const.indicator measurableSet_Icc)]
  have e (w : Word n) : volume (slopeSet z r w) = ENNReal.ofReal (8*scale n/r) := by
    rw [slopeSet,Real.volume_Icc]; congr 1; ring
  have each (w : Word n) := lintegral_indicator_const (μ:=volume) (s:=slopeSet z r w) measurableSet_Icc (weight n)
  simp_rw [each,e]
  rw [Finset.sum_const,Finset.card_univ,word_card,nsmul_eq_mul,weight]
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  unfold scale
  rw [show (8:ℝ)^n*((3/8)^n*(8*((3:ℝ)^n)⁻¹/r)) = (8*(3/8))^n*((3:ℝ)^n)⁻¹*(8/r) by rw [mul_pow];ring]
  norm_num

theorem meas_region (z : Point) (r m : ℝ) (hr : 0<r) (hm : m∈Icc (0:ℝ) 1) :
    Measure.hausdorffMeasure (radialExp:ℝ) (region z r m) ≤ liminf (fun n => cost z r n m) atTop := by
  classical
  let t (n : ℕ) (w : Word n) : Set Point := if m ∈ slopeSet z r w then square w else ∅
  have shrink : Tendsto (fun n => ENNReal.ofReal (scale n)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp scale_limit
  apply (Measure.hausdorffMeasure_le_liminf_sum (radialExp:ℝ) (region z r m) _ shrink t
    (Eventually.of_forall fun n w => by dsimp [t]; split <;> first | exact square_diam w | simp) ?_).trans
  · apply liminf_le_liminf (hu:=isBoundedUnder_of ⟨0,fun _ => bot_le⟩) (hv:=isCoboundedUnder_ge_of_le atTop (x := ⊤) (fun _ => le_top))
    apply Eventually.of_forall
    intro n
    apply Finset.sum_le_sum
    intro w _
    by_cases hw : m∈slopeSet z r w
    · simp only [t,hw,if_true,Set.indicator_of_mem]
      rw [weight,← scale_weight,← ENNReal.ofReal_rpow_of_nonneg (by dsimp [scale];positivity) radial_pos.le]
      exact ENNReal.rpow_le_rpow (square_diam w) radial_pos.le
    · simp [t,hw,show 0 < radialExp from radial_pos]
  · filter_upwards [scale_limit.eventually_lt_const (show 0<r/2 by positivity)] with n hn
    rintro p ⟨hc,he,hf⟩
    obtain ⟨w,hw⟩ := mem_iUnion.mp (cover_carpet n hc)
    exact mem_iUnion.mpr ⟨w,by simpa [t,slope_mem z p r m hr hm he hf w hw hn] using hw⟩

theorem region_ae (z : Point) (r : ℝ) (hr : 0<r) :
    ∀ᵐ m : ℝ, m∈Icc (0:ℝ) 1 → dimH (region z r m) ≤ radialExp := by
  have h := lintegral_liminf_le (u:=atTop) (μ:=volume) (cost_meas z r)
  simp_rw [cost_integral z r hr,liminf_const] at h
  filter_upwards [ae_lt_top (Measurable.liminf (cost_meas z r)) (h.trans_lt ENNReal.ofReal_lt_top).ne] with m hm hI
  exact dimH_le_of_hausdorffMeasure_ne_top ((meas_region z r m hr hI).trans_lt hm).ne
end

section
open Set Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem small_lower (z : Point) (hz : z ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) :
    exponent ≤ smallest z := by
  apply le_iInf
  intro v
  exact numeric_lower.trans (interior_slice _ _ _ _ hz.1 hz.2 (by
    by_contra! h
    exact v.property (Prod.ext h.1 h.2)))

theorem radial_slice_ae (z : Point) : ∀ᵐ m : ℝ, m∈Icc (0:ℝ) 1 →
    dimH (carpet ∩ line z (1,m)) ≤ radialExp := by
  have each (n : ℕ) := region_ae z (1/(n+1:ℝ)) (by positivity)
  filter_upwards [ae_all_iff.mpr each] with m hm hI
  calc
    _ ≤ dimH ({z} ∪ ⋃ n : ℕ, region z (1/(n+1:ℝ)) m) := by
      apply dimH_mono
      rintro p ⟨hc,t,hx,hy⟩
      change p.1=z.1+t*1 at hx
      change p.2=z.2+t*m at hy
      by_cases he : p.1 = z.1
      · left
        have ht : t=0 := by linarith
        exact Prod.ext he (by simpa [ht] using hy)
      · right
        obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr he))
        exact mem_iUnion.mpr ⟨n,hc,by rw [hx,hy];ring,hn.le⟩
    _ ≤ _ := by
      rw [dimH_union,dimH_iUnion,dimH_singleton]
      exact max_le (bot_le) (iSup_le fun n => hm n hI)

theorem bounds : exponent ≤ worst ∧ worst ≤ radialExp := by
  constructor
  · let z : Point := (1/2,1/2)
    have h : z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by norm_num [z,Set.mem_prod]
    exact (small_lower z (by norm_num [z,Set.mem_prod])).trans (le_iSup (fun p : {p : Point // p ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1} => smallest p.val) ⟨z,h⟩)
  · apply iSup_le
    intro z
    obtain ⟨m,_,hm⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (μ:=volume) (s:=Icc (0:ℝ) 1) (by simp)
      ((ae_restrict_iff' measurableSet_Icc).mpr (radial_slice_ae z.val))
    let v : {p : Point // p≠0} := ⟨(1,m),by intro h; have := congrArg Prod.fst h;norm_num at this⟩
    exact (iInf_le (fun p : {p : Point // p≠0} => dimH (carpet ∩ line z.val p.val)) v).trans hm
end

section
open Set Real MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

abbrev Col (n : ℕ) := Fin n → Fin 3

abbrev Row (d : Fin 3) := {e : Fin 3 // d ≠ 1 ∨ e ≠ 1}

abbrev Rows {n : ℕ} (a : Col n) := (i : Fin n) → Row (a i)

def cbox {n : ℕ} (a : Col n) : Set ℝ :=
  let u := ∑ i, (a i).val*((3:ℝ)^(i.val+1))⁻¹
  Icc u (u+scale n)

def tile {n : ℕ} (a : Col n) (b : Rows a) : Word n :=
  fun i => ⟨(a i,(b i).val),(b i).property⟩

def amount (d : Fin 3) : ℝ := if d=1 then 85 else 104

def factor {n : ℕ} (a : Col n) : ℝ := ∏ i, (amount (a i)*(3/293))

theorem vert_strict : vertExp < radialExp := by
  change logb 3 _ < logb 3 _
  exact (logb_lt_logb (by norm_num) (by norm_num) (by norm_num))

theorem vert_scale (n : ℕ) : (scale n)^(vertExp:ℝ) = ((180/293:ℝ)^n)^2 := by
  have h : (3:ℝ)^(vertExp:ℝ)=(293/180:ℝ)^2 := rpow_logb (by norm_num) (by norm_num) (by norm_num)
  rw [scale,Real.inv_rpow (by positivity),← Real.rpow_natCast_mul (by norm_num),mul_comm,Real.rpow_mul_natCast (by norm_num),h,← inv_pow,← inv_pow,pow_right_comm]
  norm_num

theorem amount_pos (d : Fin 3) : 0<amount d := by unfold amount;split <;> norm_num

theorem factor_pos {n : ℕ} (a : Col n) : 0<factor a := Finset.prod_pos fun i _ => mul_pos (amount_pos _) (by norm_num)

theorem rows_le {n : ℕ} (a : Col n) :
    (Fintype.card (Rows a):ℝ)*(scale n)^(vertExp:ℝ) ≤ (factor a)^2 := by
  rw [vert_scale,Fintype.card_pi,Nat.cast_prod]
  rw [show ((180/293:ℝ)^n)^2 = ∏ _ : Fin n,(180/293:ℝ)^2 by simp [pow_right_comm]]
  rw [← Finset.prod_mul_distrib,factor,← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro i _;positivity
  · intro i _
    have localBound (d : Fin 3) : (Fintype.card (Row d):ℝ)*(180/293:ℝ)^2 ≤ (amount d*(3/293))^2 := by
      have c : Fintype.card (Row d) = if d=1 then 2 else 3 := by
        fin_cases d <;> decide
      rw [c]
      by_cases hd : d=1 <;> norm_num [amount,hd]
    exact localBound (a i)

def colCost (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑ a : Col n,(cbox a).indicator (fun _ => ENNReal.ofReal (factor a)) x

theorem col_meas (n : ℕ) : Measurable (colCost n) :=
  Finset.measurable_fun_sum _ (fun _ _ => measurable_const.indicator measurableSet_Icc)

theorem col_integral (n : ℕ) : ∫⁻ x, colCost n x = 1 := by
  unfold colCost
  rw [lintegral_finsetSum (f:=fun (a : Col n) => (cbox a).indicator (fun _ => ENNReal.ofReal (factor a))) _ (fun _ _ => measurable_const.indicator measurableSet_Icc)]
  have each (a : Col n) := lintegral_indicator_const (μ:=volume) (s:=cbox a) measurableSet_Icc (ENNReal.ofReal (factor a))
  have vol (a : Col n) : volume (cbox a) = ENNReal.ofReal (scale n) := by rw [cbox,Real.volume_Icc]; simp
  simp_rw [each,vol]
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun a _ => (factor_pos a).le),← ENNReal.ofReal_mul (Finset.sum_nonneg fun a _ => (factor_pos a).le)]
  have total : ∑ a : Col n, factor a = (3:ℝ)^n := by
    unfold factor
    rw [← Fintype.prod_sum (fun (_ : Fin n) (d : Fin 3) => amount d*(3/293))]
    simp [Fin.sum_univ_three,amount]
    <;> norm_num
  rw [total,scale,mul_inv_cancel₀ (by positivity),ENNReal.ofReal_one]
end

section
open Set Real MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

def fiber (x : ℝ) := {p : Point | p∈carpet ∧ p.1=x}

def chosen (x : ℝ) (n : ℕ) (v : (a : Col n) × Rows a) : Set Point :=
  open Classical in if x∈cbox v.1 then square (tile v.1 v.2) else ∅

theorem chosen_cover (x : ℝ) (n : ℕ) : fiber x ⊆ ⋃ v, chosen x n v := by
  rintro p ⟨hc,he⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp (cover_carpet n hc)
  let a : Col n := fun i => (w i).val.1
  let b : Rows a := fun i => ⟨(w i).val.2,(w i).property⟩
  have hx : x∈cbox a := he ▸ hw.1
  have ht : tile a b = w := by funext i; apply Subtype.ext; exact Prod.ext rfl rfl
  exact mem_iUnion.mpr ⟨⟨a,b⟩,by simpa only [chosen,hx,if_true,ht] using hw⟩

theorem chosen_cost (x : ℝ) (n : ℕ) :
    ∑ v, (ediam (chosen x n v))^(vertExp:ℝ) ≤ (colCost n x)^2 := by
  have hpos : 0<(vertExp:ℝ) := logb_pos (by norm_num) (by norm_num)
  rw [Fintype.sum_sigma]
  apply le_trans _ (Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=fun a : Col n => (cbox a).indicator (fun _ => ENNReal.ofReal (factor a)) x) (fun _ _ => bot_le))
  apply Finset.sum_le_sum
  intro a _
  by_cases hx : x∈cbox a
  · simp only [Set.indicator_of_mem hx,chosen,hx,if_true]
    calc
      _ ≤ ∑ _ : Rows a, ENNReal.ofReal ((scale n)^(vertExp:ℝ)) := by
        apply Finset.sum_le_sum
        intro b _
        rw [← ENNReal.ofReal_rpow_of_nonneg (by dsimp [scale]; positivity) hpos.le]
        exact ENNReal.rpow_le_rpow (square_diam _) hpos.le
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_pow (factor_pos a).le]
        exact ENNReal.ofReal_le_ofReal (rows_le a)
  · simp [chosen,hx,show 0<vertExp from hpos]

theorem fiber_liminf (x : ℝ) :
    Measure.hausdorffMeasure (vertExp:ℝ) (fiber x) ≤ (liminf (fun n => colCost n x) atTop)^2 := by
  have shrink : Tendsto (fun n => ENNReal.ofReal (scale n)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.continuousAt.tendsto.comp scale_limit
  apply (Measure.hausdorffMeasure_le_liminf_sum (vertExp:ℝ) (fiber x) _ shrink (chosen x)
    (Eventually.of_forall fun n v => by dsimp [chosen]; split <;> first | exact square_diam _ | simp)
    (Eventually.of_forall (chosen_cover x))).trans
  refine (liminf_le_liminf (Eventually.of_forall (chosen_cost x)) (hu:=by isBoundedDefault) (hv:=by isBoundedDefault)).trans_eq ?_
  simp only [← ENNReal.rpow_natCast]
  change liminf (fun n => ENNReal.orderIsoRpow 2 (by norm_num) (colCost n x)) atTop = ENNReal.orderIsoRpow 2 (by norm_num) _
  refine (OrderIso.liminf_apply _ ?_ ?_ ?_ ?_).symm <;> isBoundedDefault

theorem vertical_ae : ∀ᵐ x : ℝ, dimH (fiber x) ≤ vertExp := by
  have h := lintegral_liminf_le (u:=atTop) (μ:=volume) col_meas
  simp_rw [col_integral,liminf_const] at h
  filter_upwards [ae_lt_top (Measurable.liminf col_meas) (h.trans_lt ENNReal.one_lt_top).ne] with x hx
  exact dimH_le_of_hausdorffMeasure_ne_top ((fiber_liminf x).trans_lt (ENNReal.pow_lt_top hx)).ne

theorem smallest_ae : ∀ᵐ z : Point, smallest z ≤ vertExp := by
  have h : ∀ᵐ z : Point, dimH (fiber z.1) ≤ vertExp :=
    Measure.quasiMeasurePreserving_fst.ae vertical_ae
  filter_upwards [h] with z hz
  let v : {p : Point // p≠0} := ⟨(0,1),by intro he; have := congrArg Prod.snd he;norm_num at this⟩
  refine (iInf_le (fun p : {p : Point // p≠0} => dimH (carpet ∩ line z p.val)) v).trans ((dimH_mono ?_).trans hz)
  rintro p ⟨hc,t,hx,_⟩
  exact ⟨hc,by simpa [v] using hx⟩
end

end
end OMA.S_mo_306651

open OMA.S_mo_306651 in
theorem OMA.solution : type_of% @OMA.S_mo_306651.main := by
  exact ⟨bounds,small_lower,smallest_ae,vert_strict⟩
