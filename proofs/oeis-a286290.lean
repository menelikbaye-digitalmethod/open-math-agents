import OMAStatements.S_oeis_a286290
namespace OMA.S_oeis_a286290
open Finset Filter
open Finset Filter Real
private theorem mex_not (S : Finset ℕ) : mex S ∉ S := Nat.find_spec (p := fun j => j ∉ S) _
private theorem mex_small (S : Finset ℕ) {j : ℕ} (h : j < mex S) : j∈S := by
  by_contra e
  exact h.not_ge (Nat.find_min' _ e)
private theorem stage_step (n : ℕ) :
    (stage (n+1)).used=insert (top (n+1)) (insert (bottom (n+1)) (stage n).used) := rfl
private theorem bottom_min (n : ℕ) : bottom (n+1) = mex (stage n).used := rfl
private theorem used_bot (n j : ℕ) (h : j≤bottom n) : j∈(stage n).used := by
  cases n with
  | zero =>
    change j ∈ ({0,1,2}:Finset ℕ); change j≤2 at h; interval_cases j <;> decide
  | succ n =>
    rw [stage_step]; apply Finset.mem_insert_of_mem
    rcases lt_or_eq_of_le h with e|rfl
    · exact Finset.mem_insert_of_mem (mex_small _ e)
    · exact Finset.mem_insert_self ..
private theorem bot_mono : StrictMono bottom := by
  apply strictMono_nat_of_lt_succ; intro n
  by_contra! h
  exact mex_not _ (used_bot n _ h)
private theorem bot_bound (n : ℕ) : n+2 ≤ bottom n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (bot_mono (Nat.lt_succ_self n)))
private theorem top_mono : StrictMono top := by
  apply strictMono_nat_of_lt_succ; intro n
  cases n with
  | zero => change 1 < bottom 0*bottom 1; have := bot_bound 0; have := bot_bound 1; nlinarith
  | succ n =>
    change bottom n * bottom (n+1) < bottom (n+1)*bottom (n+2)
    have h1 := bot_mono (show n<n+2 by omega)
    have h2 := bot_bound (n+1)
    simpa only [mul_comm] using Nat.mul_lt_mul_of_pos_left h1 (by omega : 0<bottom (n+1))
private theorem top_bound (n : ℕ) : (n+1)^2 ≤ top n := by
  cases n with
  | zero => decide
  | succ n =>
    change (n+1+1)^2 ≤ bottom n * bottom (n+1)
    rw [pow_two]
    exact Nat.mul_le_mul (bot_bound n) (by have := bot_bound (n+1); omega)
private theorem both_used (n : ℕ) :
    (stage n).used = insert 0 (((range (n+1)).image bottom) ∪ ((range (n+1)).image top)) := by
  induction n with
  | zero => change ({0,1,2}:Finset ℕ) = insert 0 (((range 1).image bottom) ∪ ((range 1).image top))
            simp [bottom,stage,top]; decide
  | succ n ih => rw [stage_step,ih,Finset.range_add_one (n := n+1)]; ext j; simp; grind
private theorem different (i j : ℕ) : bottom i ≠ top j := by
  by_cases h : j < i
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    intro e
    apply mex_not (stage l).used
    rw [← bottom_min,e,both_used]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_range.2 (by omega))))
  · cases j with
    | zero => have := bot_bound i; change _ ≠ 1; omega
    | succ j =>
      have hi : bottom i ≤ bottom (j+1) := bot_mono.monotone (by omega)
      have hj := bot_bound j
      have hj' := bot_bound (j+1)
      change _ ≠ bottom j*bottom (j+1)
      exact ne_of_lt (hi.trans_lt (by nlinarith [Nat.mul_le_mul_right (bottom (j+1)) (show 2≤bottom j by omega)]))

private theorem next_cross (n : ℕ) : bottom n < top (n+1) := by
  change bottom n < bottom n*bottom (n+1)
  have h1 := bot_bound n
  have h2 := bot_bound (n+1)
  nlinarith [Nat.mul_le_mul_left (bottom n) (show 2≤bottom (n+1) by omega)]
private noncomputable def cut (n : ℕ) := Nat.find (show ∃ j, bottom n < top j from ⟨_,next_cross n⟩)
private theorem cut_hi (n) : bottom n < top (cut n) := Nat.find_spec (p := fun i => bottom n < top i) _
private theorem cut_small (n j : ℕ) (h : j < cut n) : top j ≤ bottom n := by
  by_contra! he; exact h.not_ge (Nat.find_min' _ he)
private theorem cut_pos (n) : 0 < cut n := by
  by_contra! h
  have e := cut_hi n
  rw [show cut n=0 by omega] at e
  change bottom n < 1 at e
  have := bot_bound n; omega
private theorem cut_sq (n) : cut n ^ 2 ≤ bottom n := by
  have h := cut_small n (cut n-1) (by have := cut_pos n; omega)
  have h' := top_bound (cut n-1)
  rw [show cut n-1+1=cut n by have := cut_pos n; omega] at h'
  exact h'.trans h
private theorem cover (n : ℕ) :
    range (bottom n+1) = insert 0 (((range (n+1)).image bottom) ∪ ((range (cut n)).image top)) := by
  ext j
  simp only [mem_range,mem_insert,mem_union,mem_image]
  constructor
  · intro hh
    have hj := used_bot n j (by omega)
    rw [both_used] at hj
    simp only [mem_insert,mem_union,mem_image,mem_range] at hj
    rcases hj with rfl|hb|⟨i,_,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hb)
    · right; right; refine ⟨i,?_,rfl⟩
      by_contra! he
      exact (cut_hi n).not_ge ((top_mono.monotone he).trans (by omega))
  · rintro (rfl|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · omega
    · exact Nat.lt_succ_of_le (bot_mono.monotone (by omega))
    · exact Nat.lt_succ_of_le (cut_small n i hi)
private theorem rank_eq (n : ℕ) : bottom n = n+1+cut n := by
  let B := (range (n+1)).image bottom
  let A := (range (cut n)).image top
  have hDis : Disjoint B A := by
    apply Finset.disjoint_left.2; intro j hj ha
    obtain ⟨i,_,rfl⟩ := mem_image.1 hj
    obtain ⟨k,_,h⟩ := mem_image.1 ha
    exact different i k h.symm
  have hz : 0∉ B ∪ A := by
    rw [Finset.mem_union]; rintro (h|h)
    · obtain ⟨i,_,h⟩ := mem_image.1 h; have := bot_bound i; omega
    · obtain ⟨i,_,h⟩ := mem_image.1 h
      have h' := top_mono.monotone (Nat.zero_le i); change 1≤top i at h'; omega
  have h := congrArg Finset.card (cover n)
  change (range (bottom n+1)).card = (insert 0 (B ∪ A)).card at h
  rw [Finset.card_range, Finset.card_insert_of_notMem hz,Finset.card_union_of_disjoint hDis] at h
  dsimp [A,B] at h
  rw [Finset.card_image_of_injective _ bot_mono.injective,Finset.card_image_of_injective _ top_mono.injective,
      Finset.card_range,Finset.card_range] at h
  omega

private theorem Btop : Tendsto (fun n => (bottom n:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  exact Eventually.of_forall fun n => by change (n:ℝ) ≤ bottom n; exact_mod_cast (show n≤bottom n by have := bot_bound n; omega)
private theorem Rtop : Tendsto cut atTop atTop := by
  rw [tendsto_atTop]; intro K
  filter_upwards [eventually_ge_atTop (top K)] with n hn
  by_contra! hc
  have h := top_mono.monotone hc.le
  have hb := cut_hi n
  have hl := bot_bound n
  omega
private theorem cut_over_b : Tendsto (fun n => (cut n:ℝ)/bottom n) atTop (nhds 0) := by
  have ht := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp Btop)
  apply squeeze_zero (fun _ => by positivity) _ ht
  intro n
  have hn : (0:ℝ)<bottom n := by exact_mod_cast (show 0<bottom n by have := bot_bound n; omega)
  have h : (cut n:ℝ) ≤ Real.sqrt (bottom n) := (Real.le_sqrt (by positivity) (by positivity)).2
    (by exact_mod_cast cut_sq n)
  calc
    _ ≤ Real.sqrt (bottom n)/bottom n := div_le_div_of_nonneg_right h hn.le
    _ = (Real.sqrt (bottom n))⁻¹ := Real.sqrt_div_self
private theorem bot_ratio : Tendsto (fun n => (bottom n:ℝ)/n) atTop (nhds 1) := by
  have oneB := tendsto_inv_atTop_zero.comp Btop
  have he : Tendsto (fun n : ℕ => (n:ℝ)/bottom n) atTop (nhds 1) := by
    have hlim := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).sub (oneB.add cut_over_b)
    convert! hlim using 1
    · funext n
      have hn : (bottom n:ℝ)≠0 := by exact_mod_cast (show bottom n≠0 by have := bot_bound n; omega)
      have hr : (bottom n:ℝ) = n+1+cut n := by exact_mod_cast rank_eq n
      dsimp [Function.comp]; field_simp; linarith
    · norm_num
  simpa using he.inv₀ (by norm_num : (1:ℝ)≠0)
private theorem cut_over_root : Tendsto (fun n => (cut n:ℝ)/Real.sqrt (bottom n)) atTop (nhds 1) := by
  have hbottom := (bot_ratio.comp Rtop).inv₀ (by norm_num : (1:ℝ)≠0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => (cut n:ℝ)/bottom (cut n))
    (h := fun _ => (1:ℝ)) (by simpa using hbottom) tendsto_const_nhds
  · filter_upwards [] with n
    have hb := cut_hi n
    have hh : top (cut n) ≤ bottom (cut n)^2 := by
      generalize cut n = k
      cases k with
      | zero => decide
      | succ k => change bottom k*bottom (k+1) ≤ bottom (k+1)^2
                  rw [pow_two]; exact Nat.mul_le_mul_right _ (bot_mono.monotone (by omega))
    have h : Real.sqrt (bottom n) ≤ (bottom (cut n):ℝ) :=
      (Real.sqrt_le_iff).2 ⟨by positivity,by exact_mod_cast (hb.le.trans hh)⟩
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.sqrt_pos.2 (by
      exact_mod_cast (show 0<bottom n by have := bot_bound n; omega))) h
  · filter_upwards [] with n
    have h := (Real.le_sqrt (by positivity : 0≤(cut n:ℝ)) (Nat.cast_nonneg (bottom n))).2
      (by exact_mod_cast cut_sq n)
    apply (div_le_one _).2 h
    apply Real.sqrt_pos.2
    exact_mod_cast (show 0<bottom n by have := bot_bound n; omega)

private theorem natRootTop : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
private theorem invN : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
private theorem invRoot : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (nhds 0) :=
  tendsto_inv_atTop_zero.comp natRootTop
private theorem root_ratio : Tendsto (fun n : ℕ => Real.sqrt (bottom n)/Real.sqrt n) atTop (nhds 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp bot_ratio
  rw [Real.sqrt_one] at h
  exact h.congr (fun n => Real.sqrt_div (by positivity : 0≤(bottom n:ℝ)) n)
private theorem cut_ratio : Tendsto (fun n : ℕ => (cut n:ℝ)/Real.sqrt n) atTop (nhds 1) := by
  have h := cut_over_root.mul root_ratio
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hp : (0:ℝ)<bottom n := by exact_mod_cast (show 0<bottom n by have := bot_bound n; omega)
  field_simp
private theorem deviation : Tendsto (fun n : ℕ => ((bottom n:ℝ)-n)/Real.sqrt n) atTop (nhds 1) := by
  have h := invRoot.add cut_ratio
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hb : (bottom n:ℝ)=n+1+cut n := by exact_mod_cast rank_eq n
  dsimp only; rw [hb]; ring
private theorem shiftNat (k : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+k)/n) atTop (nhds 1) := by
  have h := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop:Filter ℕ))).add (invN.const_mul (k:ℝ))
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp
private theorem shiftRoot (k : ℕ) :
    Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ)+k)/Real.sqrt n) atTop (nhds 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp (shiftNat k)
  rw [Real.sqrt_one] at h
  exact h.congr (fun n => Real.sqrt_div (by positivity : 0≤(n:ℝ)+k) n)
private theorem product_coefficient :
    Tendsto (fun n : ℕ => ((top (n+1):ℝ)-(n:ℝ)^2)/((n:ℝ)*Real.sqrt n)) atTop (nhds 2) := by
  have hd : Tendsto (fun n : ℕ => ((bottom (n+1):ℝ)-n)/Real.sqrt n) atTop (nhds 1) := by
    have h := ((deviation.comp (tendsto_add_atTop_nat 1)).mul (shiftRoot 1)).add invRoot
    norm_num at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n _
    have hp : 0<Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.2 (by positivity)
    field_simp; ring
  have h := (bot_ratio.mul hd).add deviation
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hne : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  simp only [top,Nat.cast_mul]; field_simp; ring
private theorem correction :
    Tendsto (fun n : ℕ => ((a n:ℝ)-(n:ℝ)^2)/((n:ℝ)*Real.sqrt n)) atTop (nhds 2) := by
  apply (tendsto_add_atTop_iff_nat 2).1
  have q := ((invRoot.const_mul 4).add ((invN.mul invRoot).const_mul 4))
  have h := (product_coefficient.sub q).div ((shiftNat 2).mul (shiftRoot 2)) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs : 0<Real.sqrt n := Real.sqrt_pos.2 hn'
  have hs' : 0<Real.sqrt ((n:ℝ)+2) := Real.sqrt_pos.2 (by positivity)
  simp only [Pi.div_apply,a,Nat.reduceSubDiff,Nat.cast_add,Nat.cast_ofNat]
  field_simp; ring
theorem result : Statement := by
  refine ⟨?_,correction⟩
  have h := correction.mul invRoot
  rw [mul_zero] at h
  have hh := (h.add (tendsto_const_nhds (x := (1:ℝ)))).div
    ((tendsto_const_nhds (x := (1:ℝ))).add (invRoot.const_mul (3/2:ℝ))) (by norm_num)
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hs : 0<Real.sqrt n := Real.sqrt_pos.2 hn'
  have hsq := Real.sq_sqrt hn'.le
  simp only [Pi.div_apply]; field_simp; ring_nf; nlinarith

end OMA.S_oeis_a286290
theorem OMA.solution : type_of% @OMA.S_oeis_a286290.main := OMA.S_oeis_a286290.result
