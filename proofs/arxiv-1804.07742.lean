import OMAStatements.S_arxiv_1804_07742

namespace OMA.P_arxiv_1804_07742
open OMA.S_arxiv_1804_07742

open MeasureTheory

private noncomputable def bump (a y : ℝ) := expNegInvGlue (1 - (y-a)^2)

private theorem bSmooth (a : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bump a) :=
  expNegInvGlue.contDiff.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => 1 - (y-a)^2) by fun_prop)

private theorem bOff {a y : ℝ} (h : 1 ≤ |y-a|) : bump a y = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith [sq_abs (y-a),sq_nonneg (|y-a|-1)]

private theorem bPeak {a y : ℝ} (h : y ≠ a) : bump a y < bump a a := by
  have hd : 0 < (y-a)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  by_cases h1 : 0 < 1-(y-a)^2
  · simp only [bump,sub_self,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,
      expNegInvGlue,not_le.mpr h1,not_le.mpr (by norm_num : (0:ℝ)<1),if_false,Real.exp_lt_exp]
    field_simp
    nlinarith
  · rw [show bump a y = 0 from expNegInvGlue.zero_of_nonpos (not_lt.mp h1)]
    simpa [bump] using expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1)

private theorem bCompact (a : ℝ) : HasCompactSupport (bump a) := by
  apply HasCompactSupport.intro (K := Set.Icc (a-1) (a+1)) isCompact_Icc
  intro y hy
  apply bOff
  simp only [Set.mem_Icc,not_and_or,not_le] at hy
  rcases hy with h | h
  · exact le_abs_self (a-y) |> fun hh => by rw [abs_sub_comm]; linarith
  · linarith [le_abs_self (y-a)]

private def ctr {n : ℕ} (j : Fin n) : ℝ := 4 * (j.val : ℝ)

private theorem sep {n : ℕ} {i j : Fin n} (h : i ≠ j) : 2 ≤ |ctr i - ctr j| := by
  have hij : i.val ≠ j.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hij with hh | hh
  · have e : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast hh
    rw [abs_of_nonpos] <;> unfold ctr <;> linarith
  · have e : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast hh
    rw [abs_of_nonneg] <;> unfold ctr <;> linarith

private noncomputable def mix {n : ℕ} (w : Fin n → ℝ) (y : ℝ) :=
  ∑ j, w j * bump (ctr j) y

private theorem mAt {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    mix w (ctr i) = w i * expNegInvGlue 1 := by
  unfold mix
  rw [Finset.sum_eq_single i]
  · simp [bump]
  · intro j _ h
    rw [bOff (by linarith [sep h.symm] : 1 ≤ |ctr i - ctr j|),mul_zero]
  · simp

private theorem mPeak {n : ℕ} {w : Fin n → ℝ} {i : Fin n}
    (hpos : ∀ j, 0 ≤ w j) (hi : 0 < w i) (hmax : ∀ j, j ≠ i → w j < w i)
    (y : ℝ) (h : y ≠ ctr i) : mix w y < mix w (ctr i) := by
  rw [mAt]
  have hp := expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ)<1)
  by_cases he : ∃ j : Fin n, |y-ctr j| < 1
  · obtain ⟨j,hj⟩ := he
    have hh : mix w y = w j * bump (ctr j) y := by
      apply Finset.sum_eq_single j
      · intro l _ hl
        rw [bOff (by linarith [sep hl,abs_sub_le (ctr l) y (ctr j),abs_sub_comm (ctr l) y] : 1 ≤ |y-ctr l|),mul_zero]
      · simp
    rw [hh]
    by_cases heq : j = i
    · subst j
      simpa [bump] using mul_lt_mul_of_pos_left (bPeak h) hi
    · have hb : bump (ctr j) y ≤ expNegInvGlue 1 := expNegInvGlue.monotone (by nlinarith [sq_nonneg (y-ctr j)])
      exact (mul_le_mul_of_nonneg_left hb (hpos _)).trans_lt (mul_lt_mul_of_pos_right (hmax j heq) hp)
  · have hz : mix w y = 0 := Finset.sum_eq_zero fun j _ => by rw [bOff (not_lt.mp (fun h => he ⟨j,h⟩)),mul_zero]
    rw [hz]; positivity

private noncomputable def law {n : ℕ} (w : Fin n → ℝ) (i : Fin n)
    (hw : ∀ j, 0 ≤ w j) (hi : 0 < w i) (hm : ∀ j, j ≠ i → w j < w i) : Density := by
  classical
  have smooth : ContDiff ℝ (⊤ : ℕ∞) (mix w) := ContDiff.sum fun j _ => contDiff_const.mul (bSmooth _)
  have hc : HasCompactSupport (mix w) := by
    change HasCompactSupport (fun y => ∑ j, w j * bump (ctr j) y)
    rw [show (fun y => ∑ j, w j * bump (ctr j) y) = ∑ j, (fun y => w j * bump (ctr j) y) by funext y; simp]
    exact (HasCompactSupport.finset_sum (s := Finset.univ) (f := fun j y => w j * bump (ctr j) y) (fun j _ => (bCompact _).mul_left))
  have hnon (x : ℝ) : 0 ≤ mix w x := Finset.sum_nonneg fun j _ => mul_nonneg (hw _) (expNegInvGlue.nonneg _)
  have hpeak : 0 < mix w (ctr i) := by rw [mAt]; exact mul_pos hi (expNegInvGlue.pos_of_pos (by norm_num))
  have hmass : 0 < ∫ x, mix w x :=
    smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hnon hpeak.ne'
  let c := (∫ x, mix w x)⁻¹
  have hcp : 0 < c := inv_pos.mpr hmass
  refine ⟨fun x => c * mix w x,ctr i,contDiff_const.mul smooth,fun x => mul_nonneg hcp.le (hnon _),
    ⟨c * mix w (ctr i), fun y => ?_⟩,?_,fun y hy => mul_lt_mul_of_pos_left (mPeak hw hi hm y hy) hcp⟩
  · by_cases h : y = ctr i
    · rw [h]
    · exact (mul_lt_mul_of_pos_left (mPeak hw hi hm y h) hcp).le
  · rw [integral_const_mul]; exact inv_mul_cancel₀ hmass.ne'

private theorem law_scale {n : ℕ} (w : Fin n → ℝ) i hw hi hm :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ y, (law w i hw hi hm).pdf y = c * mix w y := by
  refine ⟨(∫ y, mix w y)⁻¹,?_,fun _ => rfl⟩
  intro hz
  have h := (law w i hw hi hm).mass
  change (∫ y, (∫ y, mix w y)⁻¹ * mix w y) = 1 at h
  simp [hz] at h

private theorem weighted {n : ℕ} (w : Fin n → ℝ) (s : ℝ → ℝ)
    (hs : ∀ j : Fin n, Integrable (fun y => bump (ctr j) y * s y)) :
    (∫ y, mix w y * s y) = ∑ j, w j * (∫ y, bump (ctr j) y * s y) := by
  simp only [mix,Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum _ fun j _ => (hs j).const_mul (w j)]
  simp only [integral_const_mul]

private theorem bumpIntegrable {n : ℕ} (s : ℝ → ℝ) (h : ∀ P : Density, Integrable (fun y => P.pdf y * s y))
    (i : Fin n) : Integrable (fun y => bump (ctr i) y * s y) := by
  classical
  let w : Fin n → ℝ := fun j => if j = i then 1 else 0
  have hw (j) : 0 ≤ w j := by dsimp [w]; split <;> norm_num
  have hi : 0 < w i := by simp [w]
  have hm (j) (hj : j ≠ i) : w j < w i := by simp [w,hj]
  let P := law w i hw hi hm
  obtain ⟨c,hc,he⟩ := law_scale w i hw hi hm
  have hp := (h P).const_mul c⁻¹
  simpa [P,he,mix,w,Finset.sum_ite_eq',← mul_assoc,hc] using hp

private theorem perturb {n k : ℕ} [NeZero n] (L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (hn : k+1 < n) :
    ∃ (v : Fin n → ℝ) (i : Fin n), L v = 0 ∧ v 0 = 0 ∧ v i = 1 ∧ ∀ j, |v j| ≤ 1 := by
  classical
  let T := L.prod (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) 0)
  have hni : ¬ Function.Injective T := by
    intro h
    have hdim := T.finrank_le_finrank_of_injective h
    simp [Module.finrank_prod] at hdim
    omega
  rw [← LinearMap.ker_eq_bot] at hni
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hni
  have hT : (L x,x 0) = 0 := hx
  have hL : L x = 0 := congrArg Prod.fst hT
  have h0 := congrArg Prod.snd hT
  obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  have hi : x i ≠ 0 := by
    intro hz; apply hne; funext j
    simpa [hz] using hm j (Finset.mem_univ _)
  refine ⟨(x i)⁻¹ • x,i,by simp [hL],by change (x i)⁻¹ * x 0 = 0; simp [show x 0 = 0 from h0],
    by change (x i)⁻¹ * x i = 1; simp [hi],?_⟩
  intro j
  change |(x i)⁻¹ * x j| ≤ 1
  rw [abs_mul,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr hi),mul_one]
  exact hm j (Finset.mem_univ _)

theorem main :
    ∀ k : ℕ, ¬ ∃ (report : Density → (Fin k → ℝ)) (link : (Fin k → ℝ) → ℝ)
      (V : (Fin k → ℝ) → ℝ → Fin k → ℝ),
      (∀ P, link (report P) = P.mode) ∧
      (∀ (P : Density) r j, Integrable (fun y => P.pdf y * V r y j)) ∧
      (∀ (P : Density) r, report P = r ↔ ∀ j, (∫ y, P.pdf y * V r y j) = 0) := by
  classical
  intro k
  rintro ⟨report,link,V,hlink,hint,hid⟩
  let n := k + 3
  letI : NeZero n := ⟨by dsimp [n]; omega⟩
  let w (i : Fin n) : ℝ := 2 - (i.val : ℝ) / (4 * n)
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hw0 : w 0 = 2 := by simp [w]
  have hw (i : Fin n) : 1 < w i ∧ w i ≤ 2 := by
    dsimp [w]
    have hlt : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    constructor
    · have h := (div_lt_iff₀ (show 0 < 4*(n:ℝ) by positivity)).mpr (show (i.val:ℝ) < 1*(4*n) by linarith)
      linarith
    · have := div_nonneg (Nat.cast_nonneg (α := ℝ) i.val) (show 0 ≤ 4*(n:ℝ) by positivity)
      linarith
  have hwnear (i : Fin n) : 2 - 1/4 < w i := by
    have hi : (i.val : ℝ) < n := by exact_mod_cast i.isLt
    dsimp [w]
    have hh := (div_lt_iff₀ (show 0 < 4*(n:ℝ) by positivity)).mpr (show (i.val:ℝ) < (1/4)*(4*n) by linarith)
    linarith
  have hinj : Function.Injective w := by
    intro i j h
    apply Fin.ext
    have he : (i.val : ℝ) = j.val := by
      dsimp [w] at h
      exact (div_left_inj' (show (4*(n:ℝ)) ≠ 0 by positivity)).mp (by linarith)
    exact_mod_cast he
  have wpos (i : Fin n) : 0 ≤ w i := by linarith [(hw i).1]
  have topw (i : Fin n) (hi : i ≠ 0) : w i < w 0 := lt_of_le_of_ne (hw0 ▸ (hw i).2) (hinj.ne hi)
  have pos0 : 0 < w 0 := by rw [hw0]; norm_num
  let P := law w 0 wpos pos0 topw
  let r := report P
  let A (i : Fin n) (j : Fin k) := ∫ y, bump (ctr i) y * V r y j
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun b j => ∑ i, b i * A i j
      map_add' := by intro b c; funext j; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intro c b; funext j; simp [Finset.mul_sum,mul_assoc] }
  have ident (b : Fin n → ℝ) i hb hi hm : report (law b i hb hi hm) = r ↔ L b = 0 := by
    obtain ⟨c,hc,hs⟩ := law_scale b i hb hi hm
    rw [hid]
    have ev (j : Fin k) : (∫ y, (law b i hb hi hm).pdf y * V r y j) = c * L b j := by
      simp_rw [hs,mul_assoc]
      rw [integral_const_mul,weighted b _ (bumpIntegrable _ (fun D => hint D r j))]
      rfl
    simpa [ev,hc,funext_iff]
  have hwker : L w = 0 := (ident w 0 wpos pos0 topw).mp rfl
  obtain ⟨d,idx,hker,hz,hd,hdle⟩ := perturb L (by dsimp [n]; omega)
  let bad := Finset.univ.image fun ij : Fin n × Fin n => (w ij.2 - w ij.1)/(d ij.1-d ij.2)
  obtain ⟨t,ht,hgood⟩ := (Set.Ioo_infinite (by norm_num : (1/4:ℝ)<1/2)).exists_notMem_finset bad
  let b := w + t • d
  have hb (j : Fin n) : 0 < b j := by
    change 0 < w j + t * d j
    have hj := (abs_le.mp (hdle j)).1
    nlinarith [(hw j).1,ht.1,ht.2,mul_nonneg (by linarith [ht.1] : 0 ≤ t) (by linarith : 0 ≤ d j + 1)]
  have hbi : Function.Injective b := by
    intro i j hij
    change w i + t*d i = w j + t*d j at hij
    by_cases hdij : d i = d j
    · apply hinj; rw [hdij] at hij; linarith
    · exfalso
      apply hgood
      apply Finset.mem_image.mpr
      refine ⟨(i,j),Finset.mem_univ _,?_⟩
      apply (div_eq_iff (sub_ne_zero.mpr hdij)).mpr
      linarith
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hpeak (j) (hj : j ≠ i) : b j < b i := lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hbi.ne hj)
  have hine : i ≠ 0 := by
    intro he
    have hh := hi idx (Finset.mem_univ _)
    rw [he] at hh
    change w idx + t*d idx ≤ w 0 + t*d 0 at hh
    rw [hd,hz,hw0] at hh
    linarith [hwnear idx,ht.1]
  let Q := law b i (fun j => (hb j).le) (hb i) hpeak
  have hq : report Q = r := (ident b i _ _ _).mpr (by dsimp [b]; simp [hwker,hker])
  have he : ctr i = ctr (0 : Fin n) := (hlink Q).symm.trans ((congrArg link hq).trans (hlink P))
  have := sep hine
  norm_num [he] at this

end OMA.P_arxiv_1804_07742

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07742.main := OMA.P_arxiv_1804_07742.main
