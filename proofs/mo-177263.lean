import OMAStatements.S_mo_177263

namespace OMA.ParticleReturn
open OMA.S_mo_177263 Set MeasureTheory
open scoped ENNReal BigOperators

/-- Pigeonhole on the simultaneous fractional parts of the first Q^n+1 multiples. -/
private theorem approx {n Q : ℕ} (hQ : 0<Q) (x : Fin n → ℝ) :
    ∃ k : ℕ, 0<k ∧ k≤Q^n ∧ ∀ i, ∃ m : ℤ, |(k:ℝ)*x i-m| ≤ 1/(Q:ℝ) := by
  classical
  have qpos : 0 < (Q:ℝ) := by exact_mod_cast hQ
  let part (t : ℕ) (i : Fin n) := Int.fract ((t:ℝ)*x i)
  let bin (t : Fin (Q^n+1)) (i : Fin n) : Fin Q :=
    ⟨⌊(Q:ℝ)*part t i⌋₊, (Nat.floor_lt (mul_nonneg qpos.le (Int.fract_nonneg _)) ).mpr
      (by nlinarith [mul_lt_mul_of_pos_left (Int.fract_lt_one ((t:ℝ)*x i)) qpos])⟩
  have hc : Fintype.card (Fin n → Fin Q) < Fintype.card (Fin (Q^n+1)) := by simp
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt bin hc
  have ordered (u v : Fin (Q^n+1)) (huv : u < v) (he : bin u=bin v) :
      ∃ k : ℕ, 0<k ∧ k≤Q^n ∧ ∀ i, ∃ m : ℤ, |(k:ℝ)*x i-m| ≤ 1/(Q:ℝ) := by
    refine ⟨v.val-u.val,Nat.sub_pos_of_lt huv,by have := v.isLt; omega,?_⟩
    intro i
    have hf : ⌊(Q:ℝ)*part u i⌋₊ = ⌊(Q:ℝ)*part v i⌋₊ := congrArg Fin.val (congrFun he i)
    have l₁ := Nat.floor_le (mul_nonneg qpos.le (Int.fract_nonneg ((u:ℝ)*x i)))
    have l₂ := Nat.floor_le (mul_nonneg qpos.le (Int.fract_nonneg ((v:ℝ)*x i)))
    have r₁ := Nat.lt_floor_add_one ((Q:ℝ)*part u i)
    have r₂ := Nat.lt_floor_add_one ((Q:ℝ)*part v i)
    change ((⌊(Q:ℝ)*part u i⌋₊ : ℕ):ℝ) ≤ _ at l₁
    change ((⌊(Q:ℝ)*part v i⌋₊ : ℕ):ℝ) ≤ _ at l₂
    rw [hf] at l₁ r₁
    refine ⟨⌊(v:ℝ)*x i⌋-⌊(u:ℝ)*x i⌋,?_⟩
    rw [Nat.cast_sub (by exact le_of_lt huv), Int.cast_sub]
    have dif : ((v:ℝ)-(u:ℝ))*x i - ((⌊(v:ℝ)*x i⌋:ℝ)-(⌊(u:ℝ)*x i⌋:ℝ)) =
        part v i - part u i := by unfold part Int.fract; ring
    rw [dif,abs_le]
    constructor
    · rw [← neg_div,div_le_iff₀ qpos]
      change _ ≤ (part v i - part u i)*(Q:ℝ)
      dsimp [part] at *
      nlinarith
    · rw [le_div_iff₀ qpos]
      dsimp [part] at *
      nlinarith
  rcases lt_or_gt_of_ne ne with h|h
  · exact ordered a b h eq
  · exact ordered b a h eq.symm

/-- At a multiple of one particle's period, approximate the other n phases. -/
private theorem period_return {n Q : ℕ} (hQ : 0<Q) (v : Speeds (n+1)) (j : Fin (n+1))
    (hj : 0<v j) :
    Returned v (1/(Q:ℝ)) ((Q:ℝ)^n / v j) := by
  obtain ⟨k,hk,hb,h⟩ := approx hQ (fun i : Fin n => v (j.succAbove i) / v j)
  choose m hm using h
  let z : Fin (n+1) → ℤ := j.succAboveCases k m
  refine ⟨(k:ℝ)/v j,⟨by positivity,div_le_div_of_nonneg_right (by exact_mod_cast hb) hj.le⟩,z,?_,?_⟩
  · intro e
    have ep := congrFun e j
    simp [z] at ep
    omega
  · intro i
    refine j.succAboveCases ?_ (fun i => ?_) i
    · simp [z,div_mul_cancel₀ _ hj.ne']
    · simpa [z,div_mul_eq_mul_div,mul_div_assoc,mul_comm,mul_left_comm,mul_assoc,div_eq_mul_inv] using hm i


private theorem cube_area (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (Icc (0:Speeds n) (fun _ => r)) = ENNReal.ofReal (r^n) := by
  rw [Real.volume_Icc_pi]
  simp [ENNReal.ofReal_pow hr]

private theorem tail_le_one (n : ℕ) (δ T : ℝ) : tail n δ T ≤ 1 := by
  apply (measure_mono sdiff_subset).trans
  change volume (Icc (0:Speeds n) (fun _ => (1:ℝ))) ≤ 1
  simpa using (cube_area n (r:=1) zero_le_one).le

private theorem tail_time {n : ℕ} (δ : ℝ) {s t : ℝ} (h : s≤t) : tail n δ t ≤ tail n δ s := by
  apply measure_mono
  rintro v ⟨vc,missing⟩
  refine ⟨vc,?_⟩
  rintro ⟨u,hu,m,hm,hit⟩
  exact missing ⟨u,⟨hu.1,hu.2.trans h⟩,m,hm,hit⟩

private theorem tail_width {n : ℕ} (T : ℝ) {δ ε : ℝ} (h : δ≤ε) : tail n ε T ≤ tail n δ T := by
  apply measure_mono
  rintro v ⟨vc,missing⟩
  refine ⟨vc,?_⟩
  rintro ⟨u,hu,m,hm,hit⟩
  exact missing ⟨u,hu,m,hm,fun i => (hit i).trans h⟩

private theorem tail_upper {n Q : ℕ} (hQ : 0<Q) {T : ℝ} (ht : 0<T) :
    tail (n+1) (1/(Q:ℝ)) T ≤ ENNReal.ofReal (((Q:ℝ)^n/T)^(n+1)) := by
  rw [← cube_area _ (by positivity)]
  apply measure_mono
  rintro v ⟨vc,missing⟩
  refine ⟨vc.1,?_⟩
  intro i
  by_contra! large
  have vi : 0<v i := (by positivity : 0<(Q:ℝ)^n/T).trans large
  obtain ⟨s,hs,m,hm,good⟩ := period_return hQ v i vi
  have elapsed : (Q:ℝ)^n/v i ≤ T := (div_le_iff₀ vi).mpr (by
    have b := (div_lt_iff₀ ht).mp large
    linarith)
  exact missing ⟨s,⟨hs.1,hs.2.trans elapsed⟩,m,hm,good⟩

/-- Arbitrarily slow velocity vectors force a polynomial tail at every fixed width. -/
theorem slow_tail (n : ℕ) {δ T : ℝ} (hd : δ ≤ 1/4) (ht : 1≤T) :
    ENNReal.ofReal ((1/(4*T))^n) ≤ tail n δ T := by
  have tp : 0<T := by linarith
  rw [← cube_area _ (by positivity)]
  apply measure_mono
  intro v hv
  refine ⟨⟨hv.1,fun i => (hv.2 i).trans (by
    change 1/(4*T) ≤ 1; rw [div_le_iff₀ (by positivity)]; linarith)⟩,?_⟩
  rintro ⟨s,hs,m,hm,h⟩
  apply hm
  funext i
  have p : 0 ≤ s*v i := mul_nonneg hs.1 (hv.1 i)
  have b : s*v i ≤ 1/4 := calc
    _ ≤ T*(1/(4*T)) := mul_le_mul hs.2 (hv.2 i) (hv.1 i) tp.le
    _ = _ := by field_simp
  have near := abs_le.mp (h i)
  have lo : (-1:ℝ)<(m i:ℝ) := by linarith [near.2]
  have hi : (m i:ℝ)<1 := by linarith [near.1]
  have l : (-1:ℤ) < m i := by exact_mod_cast lo
  have r : m i < 1 := by exact_mod_cast hi
  change m i = 0
  omega

private theorem measurable_returns (n : ℕ) (δ T : ℝ) :
    MeasurableSet (cube n ∩ {v | Returned v δ T}) := by
  let K := Icc (0:ℝ) T ×ˢ cube n
  have cK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let cell (m : Fin n → ℤ) : Set (ℝ × Speeds n) := {p | ∀ i, |p.1*p.2 i - m i| ≤ δ}
  have closed (m) : IsClosed (cell m) := by
    change IsClosed {p : ℝ × Speeds n | ∀ i, |p.1*p.2 i - m i| ≤ δ}
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro i
    apply isClosed_le _ continuous_const
    fun_prop
  have eq : cube n ∩ {v | Returned v δ T} =
      ⋃ m : {m : Fin n → ℤ // m ≠ 0}, Prod.snd '' (K ∩ cell m.1) := by
    ext v
    constructor
    · rintro ⟨vc,s,hs,m,nz,hit⟩
      exact mem_iUnion.mpr ⟨⟨m,nz⟩,(s,v),⟨⟨hs,vc⟩,hit⟩,rfl⟩
    · intro h
      obtain ⟨m,⟨s,v⟩,⟨⟨hs,vc⟩,hit⟩,rfl⟩ := mem_iUnion.mp h
      exact ⟨vc,s,hs,m.1,m.2,hit⟩
  rw [eq]
  exact MeasurableSet.iUnion (fun m => ((cK.inter_right (closed m.1)).image continuous_snd).measurableSet)


private theorem set_lintegral_le {S : Set ℝ} (hs : MeasurableSet S) {f g : ℝ → ℝ≥0∞}
    (h : ∀ t ∈ S, f t ≤ g t) : (∫⁻ t in S, f t) ≤ ∫⁻ t in S, g t :=
  lintegral_mono_ae ((ae_restrict_iff' hs).mpr (ae_of_all _ h))

/-- The random-speed average is finite in dimension at least two. -/
theorem mean_upper_grid {n Q : ℕ} (hn : 0<n) (hq : 0<Q) :
    mean (n+1) (1/(Q:ℝ)) ≤ ENNReal.ofReal (2*(Q:ℝ)^n) := by
  let P := (Q:ℝ)^n
  have pp : 0<P := by dsimp [P]; positivity
  let F := tail (n+1) (1/(Q:ℝ))
  have small : (∫⁻ t in Ioc 0 P, F t) ≤ ENNReal.ofReal P := by
    exact (set_lintegral_le measurableSet_Ioc (fun t _ => tail_le_one _ _ t)).trans_eq
      (by simp [Real.volume_Ioc])
  have pos (t : ℝ) (ht : t ∈ Ioi P) : 0<t := pp.trans ht
  let g (t : ℝ) := P^2 * t^(-2:ℝ)
  have int : IntegrableOn g (Ioi P) := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) pp).const_mul _
  have nonneg : 0 ≤ᵐ[volume.restrict (Ioi P)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (pos t ht).le _)
  have integral : (∫ t in Ioi P, g t) = P := by
    dsimp [g]
    rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) pp]
    norm_num
    field_simp
    simp [Real.rpow_neg_one,pp.ne']
  have large : (∫⁻ t in Ioi P, F t) ≤ ENNReal.ofReal P := by
    calc
      _ ≤ ∫⁻ t in Ioi P, ENNReal.ofReal (g t) := by
        apply set_lintegral_le measurableSet_Ioi
        intro t ht
        apply (tail_upper hq (pos t ht)).trans
        apply ENNReal.ofReal_le_ofReal
        change (P/t)^(n+1) ≤ P^2*t^(-2:ℝ)
        have ratio := pow_le_pow_of_le_one (div_nonneg pp.le (pos t ht).le)
          ((div_le_one (pos t ht)).mpr ht.le) (show 2≤n+1 by omega)
        calc
          _ ≤ (P/t)^2 := ratio
          _ = _ := by rw [Real.rpow_neg (pos t ht).le]; norm_num; ring
      _ = _ := (ofReal_integral_eq_lintegral_ofReal int nonneg).symm.trans (congrArg _ integral)
  have split : Ioi (0:ℝ) ⊆ Ioc 0 P ∪ Ioi P := fun t ht =>
    (le_or_gt t P).imp (fun h => ⟨ht,h⟩) id
  change (∫⁻ t in Ioi 0, F t) ≤ ENNReal.ofReal (2*P)
  calc
    _ ≤ _ := lintegral_mono_set split
    _ ≤ _ := lintegral_union_le F _ _
    _ ≤ ENNReal.ofReal P + ENNReal.ofReal P := add_le_add small large
    _ = _ := by rw [← ENNReal.ofReal_add pp.le pp.le]; congr 1; ring

theorem one_infinite {δ : ℝ} (hd : δ ≤ 1/4) : mean 1 δ = ⊤ := by
  by_contra ne
  let g (t : ℝ) := (1/4:ℝ)*t⁻¹
  have gpos : 0 ≤ᵐ[volume.restrict (Ioi (1:ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have tpos : 0<t := by exact lt_trans zero_lt_one ht
    dsimp [g]; positivity
  have h : (∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (g t)) ≤ mean 1 δ := by
    apply (set_lintegral_le measurableSet_Ioi (fun t ht => ?_)).trans
      (lintegral_mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1)))
    simpa [g,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using slow_tail 1 hd (show 1≤t from ht.le)
  have fin : HasFiniteIntegral g (volume.restrict (Ioi (1:ℝ))) :=
    (hasFiniteIntegral_iff_ofReal gpos).mpr (h.trans_lt (lt_top_iff_ne_top.mpr ne))
  have ig : IntegrableOn g (Ioi 1) := ⟨(by dsimp [g]; fun_prop : Measurable g).aestronglyMeasurable,fin⟩
  have inv : IntegrableOn (fun t : ℝ => t ^ (-1:ℝ)) (Ioi 1) := by
    simpa [IntegrableOn,g,Real.rpow_neg_one,← mul_assoc] using ig.const_mul (4:ℝ)
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).mp inv
  linarith


private noncomputable def count (Q k : ℕ) := ⌊(k:ℝ)/Q⌋₊+3
private def interval (Q k l : ℕ) : Set ℝ :=
  Icc (((Q:ℝ)*l-2)/k) (((Q:ℝ)*l+2)/k)
private def allowed (Q k : ℕ) : Set ℝ := ⋃ l : Fin (count Q k), interval Q k l
private def grid (n Q k : ℕ) : Set (Speeds n) :=
  if Q ≤ 2*k then Set.univ.pi (fun _ => allowed Q k) else ∅

private theorem interval_length (Q l : ℕ) {k : ℕ} :
    volume (interval Q k l) = ENNReal.ofReal (4/(k:ℝ)) := by
  rw [interval,Real.volume_Icc]
  congr 1
  ring

private theorem grid_volume (n : ℕ) {Q : ℕ} (hQ : 0<Q) (k : ℕ) :
    volume (grid n Q k) ≤ ENNReal.ofReal ((28/(Q:ℝ))^n) := by
  classical
  unfold grid
  split_ifs with enough
  · have hk : 0<k := by omega
    have kp : 0<(k:ℝ) := by exact_mod_cast hk
    have qp : 0<(Q:ℝ) := by exact_mod_cast hQ
    have bound : (count Q k : ℝ) ≤ 7*((k:ℝ)/Q) := by
      unfold count
      push_cast
      have rat : 1/2 ≤ (k:ℝ)/Q := (le_div_iff₀ qp).mpr (by nlinarith [show (Q:ℝ) ≤ 2*k by exact_mod_cast enough])
      linarith [Nat.floor_le (div_nonneg kp.le qp.le)]
    have len : volume (allowed Q k) ≤ ENNReal.ofReal (28/(Q:ℝ)) := by
      calc
        _ ≤ ∑ l : Fin (count Q k), volume (interval Q k l) := measure_iUnion_fintype_le _ _
        _ = ENNReal.ofReal ((count Q k : ℝ)*(4/k)) := by
          simp [interval_length,ENNReal.ofReal_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc
            _ ≤ 7*((k:ℝ)/Q)*(4/k) := mul_le_mul_of_nonneg_right bound (by positivity)
            _ = _ := by field_simp; ring
    rw [volume_pi_pi]
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left' len n
  · simp

private theorem hit_grid {n Q : ℕ} (hq : 4 ≤ Q) {v : Speeds n} (vc : v ∈ cube n)
    {T : ℝ} (ret : Returned v (1/(Q:ℝ)) T) :
    ∃ k : Fin (⌊(Q:ℝ)*T⌋₊+1), v ∈ grid n Q k := by
  obtain ⟨s,hs,m,ne,hit⟩ := ret
  have qp : 0<(Q:ℝ) := by exact_mod_cast (by omega : 0<Q)
  have q4 : (4:ℝ)≤Q := by exact_mod_cast hq
  have dw : 1/(Q:ℝ) ≤ 1/4 := by rw [div_le_div_iff₀ qp (by norm_num)]; linarith
  let k := ⌊(Q:ℝ)*s⌋₊
  have kl : (k:ℝ) ≤ Q*s := Nat.floor_le (mul_nonneg qp.le hs.1)
  have ku : (Q:ℝ)*s < k+1 := Nat.lt_floor_add_one _
  have posm (i) : 0 ≤ m i := by
    by_contra! hn
    have b : (m i:ℝ) ≤ -1 := by exact_mod_cast (show m i ≤ -1 by omega)
    have := (abs_le.mp (hit i)).2
    nlinarith [mul_nonneg hs.1 (vc.1 i)]
  obtain ⟨j,nz⟩ : ∃ j, m j ≠ 0 := by
    by_contra! allz
    exact ne (funext allz)
  have one : (1:ℝ) ≤ m j := by exact_mod_cast (show 1 ≤ m j by have := posm j; omega)
  have smin : 1-1/(Q:ℝ) ≤ s := by
    have a := (abs_le.mp (hit j)).1
    have b := mul_le_mul_of_nonneg_left (vc.2 j) hs.1
    change s*v j ≤ s*1 at b
    linarith
  have step : (Q:ℝ)-1 ≤ Q*s := by
    have h := mul_le_mul_of_nonneg_left smin qp.le
    field_simp at h ⊢
    nlinarith
  have enough : Q ≤ 2*k := by
    have h : (Q:ℝ) < k+2 := by linarith
    have h' : Q < k+2 := by exact_mod_cast h
    omega
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hle : k ≤ ⌊(Q:ℝ)*T⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_left hs.2 qp.le)
  refine ⟨⟨k,by omega⟩,?_⟩
  simp only [grid,if_pos enough]
  intro i _
  have ea := abs_le.mp (hit i)
  have l := mul_le_mul_of_nonneg_left ea.1 qp.le
  have u := mul_le_mul_of_nonneg_left ea.2 qp.le
  have e : (Q:ℝ)*(1/Q) = 1 := by field_simp
  have e' : (Q:ℝ)*(-(1/Q)) = -1 := by rw [mul_neg,e]
  rw [e'] at l
  rw [e] at u
  have scaledL := mul_le_mul_of_nonneg_right kl (vc.1 i)
  have scaledU := mul_le_mul_of_nonneg_right ku.le (vc.1 i)
  have zero : 0 ≤ v i := vc.1 i
  have one' : v i ≤ 1 := vc.2 i
  have low : (Q:ℝ)*(m i)-2 ≤ k*v i := by nlinarith
  have high : (k:ℝ)*v i ≤ Q*(m i)+2 := by nlinarith
  let a := (m i).toNat
  have aa : (a:ℝ) = m i := by exact_mod_cast (Int.toNat_of_nonneg (posm i))
  have amid : (a:ℝ) ≤ (k:ℝ)/Q+1 := by
    rw [aa]
    have b := mul_le_mul_of_nonneg_left one' kp.le
    have h := (le_div_iff₀ qp).mpr (show ((m i:ℝ)-1)*Q ≤ k by nlinarith)
    linarith
  have ai : a < count Q k := by
    have b := Nat.lt_floor_add_one ((k:ℝ)/Q)
    have c : (a:ℝ)<(⌊(k:ℝ)/Q⌋₊:ℕ)+3 := by linarith
    exact_mod_cast c
  apply mem_iUnion.mpr
  refine ⟨⟨a,ai⟩,?_⟩
  change ((Q:ℝ)*a-2)/k ≤ v i ∧ v i ≤ ((Q:ℝ)*a+2)/k
  rw [aa,div_le_iff₀ kp,le_div_iff₀ kp]
  constructor <;> nlinarith


private noncomputable def benchmark (n Q : ℕ) : ℝ := (Q:ℝ)^n / (4*28^(n+1))

private theorem half_survive (n : ℕ) {Q : ℕ} (hQ : 112 ≤ Q) :
    ENNReal.ofReal (1/2) ≤ tail (n+1) (1/(Q:ℝ)) (benchmark n Q) := by
  classical
  have qp : 0<(Q:ℝ) := by exact_mod_cast (by omega : 0<Q)
  let t := benchmark n Q
  have tp : 0<t := by dsimp [t,benchmark]; positivity
  let K := ⌊(Q:ℝ)*t⌋₊+1
  let G := ⋃ k : Fin K, grid (n+1) Q k
  have small : (28/(Q:ℝ))^(n+1) ≤ 1/4 := by
    have r : 28/(Q:ℝ) ≤ 1/4 := (div_le_iff₀ qp).mpr
      (by nlinarith [show (112:ℝ)≤Q by exact_mod_cast hQ])
    exact (pow_le_pow_of_le_one (by positivity) (r.trans (by norm_num)) (show 1 ≤ n+1 by omega)).trans
      (by simpa using r)
  have price : (Q:ℝ)*t*(28/(Q:ℝ))^(n+1) = 1/4 := by
    dsimp [t,benchmark]
    rw [div_pow,pow_succ (Q:ℝ)]
    field_simp
  have union_bound : volume G ≤ ENNReal.ofReal (1/2) := by
    calc
      _ ≤ ∑ k : Fin K, volume (grid (n+1) Q k) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _k : Fin K, ENNReal.ofReal ((28/(Q:ℝ))^(n+1)) :=
        Finset.sum_le_sum fun k _ => grid_volume _ (by omega) _
      _ = ENNReal.ofReal ((K:ℝ)*(28/(Q:ℝ))^(n+1)) := by simp [ENNReal.ofReal_mul]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have kbound : (K:ℝ) ≤ Q*t+1 := by
          dsimp [K]; push_cast; linarith [Nat.floor_le (mul_nonneg qp.le tp.le)]
        nlinarith [mul_le_mul_of_nonneg_right kbound (by positivity : 0 ≤ (28/(Q:ℝ))^(n+1))]
  let S := cube (n+1) \ {v | Returned v (1/(Q:ℝ)) t}
  have cover : cube (n+1) ⊆ S ∪ G := by
    intro v hv
    by_cases ret : Returned v (1/(Q:ℝ)) t
    · obtain ⟨k,h⟩ := hit_grid (by omega : 4≤Q) hv ret
      exact Or.inr (mem_iUnion.mpr ⟨k,h⟩)
    · exact Or.inl ⟨hv,ret⟩
  have cube_one : volume (cube (n+1)) = 1 := by
    change volume (Icc (0:Speeds (n+1)) (fun _ => (1:ℝ))) = 1
    simpa using cube_area (n+1) (r:=1) zero_le_one
  have e := (measure_mono (μ:=volume) cover).trans ((measure_union_le S G).trans
    (add_le_add le_rfl union_bound))
  rw [cube_one] at e
  change ENNReal.ofReal (1/2) ≤ volume S
  have finite : volume S ≠ ⊤ := (lt_of_le_of_lt (tail_le_one (n+1) (1/(Q:ℝ)) t) (by norm_num)).ne
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite,ENNReal.ofReal_ne_top⟩) e
  rw [ENNReal.toReal_add finite ENNReal.ofReal_ne_top,ENNReal.toReal_one,ENNReal.toReal_ofReal (by norm_num)] at h
  rw [← ENNReal.ofReal_toReal finite]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem mean_lower_grid (n : ℕ) {Q : ℕ} (hQ : 112 ≤ Q) :
    ENNReal.ofReal ((Q:ℝ)^n/(8*28^(n+1))) ≤ mean (n+1) (1/(Q:ℝ)) := by
  let t := benchmark n Q
  have tp : 0 ≤ t := by dsimp [t,benchmark]; positivity
  calc
    _ = ∫⁻ _s in Ioc 0 t, ENNReal.ofReal (1/2) := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤1/2)]
      congr 1
      dsimp [t,benchmark]
      ring
    _ ≤ ∫⁻ s in Ioc 0 t, tail (n+1) (1/(Q:ℝ)) s := set_lintegral_le measurableSet_Ioc
      (fun s hs => (half_survive n hQ).trans (tail_time _ hs.2))
    _ ≤ _ := lintegral_mono_set (fun _ h => h.1)


private theorem mean_width (n : ℕ) {δ ε : ℝ} (h : δ ≤ ε) : mean n ε ≤ mean n δ :=
  lintegral_mono (fun t => tail_width t h)

/-- For every N=n+1 at least two the sharp mean order is δ^(-n). -/
theorem mean_order {n : ℕ} (hn : 0<n) {δ : ℝ} (hd : δ ∈ Ioo 0 (1/224 : ℝ)) :
    ENNReal.ofReal ((1/(8*28^(n+1)*2^n))/δ^n) ≤ mean (n+1) δ ∧
    mean (n+1) δ ≤ ENNReal.ofReal ((2*2^n)/δ^n) := by
  have dp := hd.1
  have big : (224:ℝ) < 1/δ := (lt_div_iff₀ dp).mpr (by linarith [hd.2])
  let L := ⌊1/δ⌋₊
  let U := ⌈1/δ⌉₊
  have ll : (L:ℝ) ≤ 1/δ := Nat.floor_le (by positivity)
  have lr : 1/δ < L+1 := Nat.lt_floor_add_one _
  have ul : 1/δ ≤ U := Nat.le_ceil _
  have ur : (U:ℝ) < 1/δ+1 := Nat.ceil_lt_add_one (by positivity)
  have enough : 112 ≤ L := by exact_mod_cast (show (112:ℝ) ≤ L by linarith)
  have lp : 0<(L:ℝ) := by linarith
  have up : 0<(U:ℝ) := by linarith
  have a : δ ≤ 1/(L:ℝ) := (le_div_iff₀ lp).mpr (by linarith [(le_div_iff₀ dp).mp ll])
  have b : 1/(U:ℝ) ≤ δ := (div_le_iff₀ up).mpr (by linarith [(div_le_iff₀ dp).mp ul])
  constructor
  · apply le_trans _ ((mean_lower_grid n enough).trans (mean_width _ a))
    apply ENNReal.ofReal_le_ofReal
    have h : (1/(2*δ))^n ≤ (L:ℝ)^n := pow_le_pow_left₀ (by positivity)
      (by rw [show 1/(2*δ) = (1/δ)/2 by ring]; linarith) n
    calc
      _ = (1/(2*δ))^n / (8*28^(n+1)) := by rw [div_pow,mul_pow,one_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)
  · apply ((mean_width _ b).trans (mean_upper_grid hn (by exact_mod_cast up))).trans
    apply ENNReal.ofReal_le_ofReal
    have h : (U:ℝ)^n ≤ (2/δ)^n := pow_le_pow_left₀ up.le (by
      rw [show (2:ℝ)/δ = 1/δ + 1/δ by ring]; linarith) n
    rw [div_pow] at h
    calc
      _ ≤ 2*(2^n/δ^n) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = _ := by ring

open scoped Pointwise in
private theorem slower {n : ℕ} {δ T r : ℝ} (rpos : 0<r) (rle : r≤1) :
    ENNReal.ofReal (r^n)*tail n δ T ≤ tail n δ (T/r) := by
  let S := cube n \ {v | Returned v δ T}
  have sub : r • S ⊆ cube n \ {v | Returned v δ (T/r)} := by
    rintro _ ⟨v,⟨vc,missing⟩,rfl⟩
    refine ⟨⟨fun i => mul_nonneg rpos.le (vc.1 i),fun i => ?_⟩,?_⟩
    · change r*v i ≤ 1
      have h := mul_le_mul_of_nonneg_left (vc.2 i) rpos.le
      change r*v i ≤ r*1 at h
      linarith
    · rintro ⟨s,hs,m,ne,hit⟩
      apply missing
      refine ⟨s*r,⟨mul_nonneg hs.1 rpos.le,(le_div_iff₀ rpos).mp hs.2⟩,m,ne,?_⟩
      intro i
      have hi := hit i
      change |s*(r*v i) - (m i:ℝ)| ≤ δ at hi
      simpa [mul_assoc] using hi
  have v := measure_mono (μ:=volume) sub
  rw [Measure.addHaar_smul_of_nonneg volume rpos.le] at v
  simpa only [S,tail,Speeds,Module.finrank_fin_fun] using v

/-- A polynomial lower bound for survival at multiples of the mean, uniform
in the target width. -/
theorem normalized_tail {n Q : ℕ} (hn : 0<n) (hQ : 112≤Q) {x : ℝ} (hx : 1≤x) :
    ENNReal.ofReal (((1/(8*28^(n+1)))^(n+1)/2)/x^(n+1)) ≤
      tail (n+1) (1/(Q:ℝ)) (x*(mean (n+1) (1/(Q:ℝ))).toReal) := by
  let r := 1/(8*28^(n+1)*x)
  have xp : 0<x := by linarith
  have rp : 0<r := by dsimp [r]; positivity
  have rl : r≤1 := by
    dsimp [r]; rw [div_le_iff₀ (by positivity)]
    have h : (1:ℝ) ≤ 28^(n+1) := one_le_pow₀ (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h xp.le]
  have lower := mul_le_mul_of_nonneg_left (half_survive n hQ) (show 0 ≤ ENNReal.ofReal (r^(n+1)) from bot_le)
  have e := lower.trans (slower (T:=benchmark n Q) rp rl)
  have maxmean := ENNReal.toReal_mono ENNReal.ofReal_ne_top (mean_upper_grid hn (Q:=Q) (by omega))
  rw [ENNReal.toReal_ofReal (by positivity)] at maxmean
  have bound : x*(mean (n+1) (1/(Q:ℝ))).toReal ≤ benchmark n Q / r := by
    calc
      _ ≤ x*(2*(Q:ℝ)^n) := mul_le_mul_of_nonneg_left maxmean xp.le
      _ = _ := by dsimp [benchmark,r]; field_simp; ring
  apply le_trans _ (e.trans (tail_time _ bound))
  rw [← ENNReal.ofReal_mul (pow_nonneg rp.le _)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [r]
  rw [show 1/(8*28^(n+1)*x) = (1/(8*28^(n+1)))/x by ring,div_pow (1/(8*28^(n+1)):ℝ) x (n+1)]
  generalize (1/(8*28^(n+1)):ℝ)^(n+1) = a
  exact le_of_eq (by ring)

/-- Even along inverse integer target widths, normalization by the mean
cannot give an exponential limiting survival distribution at any rate. -/
theorem not_exponential {n : ℕ} (hn : 0<n) :
    ¬ ∃ b > (0:ℝ), ∀ x ≥ (1:ℝ), Filter.Tendsto
      (fun Q : ℕ => (tail (n+1) (1/(Q:ℝ)) (x*(mean (n+1) (1/(Q:ℝ))).toReal)).toReal)
      Filter.atTop (nhds (Real.exp (-b*x))) := by
  rintro ⟨b,bp,limit⟩
  let c := (1/(8*28^(n+1)):ℝ)^(n+1)/2
  have cp : 0<c := by dsimp [c]; positivity
  have bound (x : ℝ) (hx : 1≤x) : c ≤ x^(n+1)*Real.exp (-b*x) := by
    have xp : 0<x := by linarith
    have h : c/x^(n+1) ≤ Real.exp (-b*x) := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds (limit x hx)
      filter_upwards [Filter.eventually_ge_atTop (112:ℕ)] with Q hQ
      have s := normalized_tail hn hQ hx
      have fin := lt_of_le_of_lt (tail_le_one (n+1) (1/(Q:ℝ)) (x*(mean (n+1) (1/(Q:ℝ))).toReal))
        (show (1:ℝ≥0∞)<⊤ by norm_num)
      have v := ENNReal.toReal_mono fin.ne s
      simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ((1/(8*28^(n+1)):ℝ)^(n+1)/2)/x^(n+1))] using v
    have est := (div_le_iff₀ (pow_pos xp _)).mp h
    linarith
  have decay : Filter.Tendsto (fun x : ℝ => x^(n+1)*Real.exp (-b*x)) Filter.atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n+1:ℕ):ℝ) b bp
  have absurd : c ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds decay
    ((Filter.eventually_ge_atTop (1:ℝ)).mono (fun x hx => bound x hx))
  linarith

end OMA.ParticleReturn

open OMA.S_mo_177263 OMA.ParticleReturn Set in
theorem OMA.solution : type_of% @OMA.S_mo_177263.main := by
  rintro (_|n) hn
  · omega
  cases n with
  | zero => exact Or.inl ⟨1/4,by norm_num,fun δ h => one_infinite h.2.le⟩
  | succ n =>
    exact Or.inr ⟨n+1,_,by positivity,_,by positivity,1/224,by norm_num,
      fun δ hd => mean_order (by omega : 0<n+1) hd⟩
