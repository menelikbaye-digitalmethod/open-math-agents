import OMAStatements.S_mo_470400
open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_470400

private theorem ray_mvt {R a b : ℝ} {v d : ℝ → ℝ}
    (hd : ∀ x ≥ R, HasDerivWithinAt v (d x) (Ici R) x)
    (ha : R ≤ a) (hb : a < b) :
    ∃ c ∈ Ioo a b, v b - v a = (b - a) * d c := by
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope v d hb
    (fun x hx => ((hd x (ha.trans hx.1)).mono (fun _ hy => ha.trans hy.1)).continuousWithinAt)
    (fun x hx => (hd x (ha.trans hx.1.le)).hasDerivAt (Ici_mem_nhds (ha.trans_lt hx.1)))
  exact ⟨c,hc,by have := (eq_div_iff (sub_ne_zero.mpr hb.ne')).mp e; linarith⟩

private theorem ray_nonpos {R : ℝ} (hR : 1 < R) {v d g e : ℝ → ℝ}
    (hd : ∀ x ≥ R, HasDerivWithinAt v (d x) (Ici R) x)
    (he : ∀ x ≥ R, HasDerivWithinAt g (e x) (Ici R) x)
    (hg : ∀ x ≥ R, g x = (x^2-1)*d x)
    (hp : ∀ x ≥ R, 0 < v x → 0 < e x)
    (hstart : v R ≤ 0) (hend : Tendsto v atTop (𝓝 0)) :
    ∀ x ≥ R, v x ≤ 0 := by
  intro x hx
  by_contra! hpos
  obtain ⟨S,hS,hvS⟩ := ((eventually_gt_atTop x).and (hend.eventually_lt_const hpos)).exists
  have hc : ContinuousOn v (Icc R S) := fun t ht =>
    ((hd t ht.1).mono (fun _ hy => hy.1)).continuousWithinAt
  obtain ⟨m,hm,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx,hS.le⟩ hc
  have hxm : v x ≤ v m := hmax (show x ∈ Icc R S from ⟨hx,hS.le⟩)
  have hRm : R < m := lt_of_le_of_ne hm.1 (by rintro rfl; linarith)
  have hmS : m < S := lt_of_le_of_ne hm.2 (by rintro rfl; linarith)
  have hmpos : 0 < v m := hpos.trans_le hxm
  have hdAt := (hd m hRm.le).hasDerivAt (Ici_mem_nhds hRm)
  have hzero := (hmax.isLocalMax (Icc_mem_nhds hRm hmS)).hasDerivAt_eq_zero hdAt
  have hgzero : g m = 0 := by rw [hg m hRm.le,hzero,mul_zero]
  obtain ⟨l,b,hlb,hb⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {z | 0 < v z} ∈ 𝓝 m from hdAt.continuousAt (Ioi_mem_nhds hmpos))
  obtain ⟨z,hz,hz'⟩ := exists_between (lt_min hlb.2 hmS)
  obtain ⟨c,hc',hcEq⟩ := ray_mvt hd hRm.le hz
  obtain ⟨t,ht,htEq⟩ := ray_mvt he hRm.le hc'.1
  have htpos : 0 < e t := hp t (by linarith [ht.1]) (hb ⟨hlb.1.trans ht.1,
    ht.2.trans (hc'.2.trans (hz'.trans_le (min_le_left ..)))⟩)
  have hgc : 0 < g c := by rw [hgzero,sub_zero] at htEq; rw [htEq]; exact mul_pos (sub_pos.mpr hc'.1) htpos
  have hc1 : 1 < c := hR.trans (hRm.trans hc'.1)
  rw [hg c (hRm.trans hc'.1).le] at hgc
  have hdc : 0 < d c := pos_of_mul_pos_right hgc (by nlinarith)
  have : v z ≤ v m := hmax (show z ∈ Icc R S from ⟨(hRm.trans hz).le,(hz'.trans_le (min_le_right ..)).le⟩)
  nlinarith [mul_pos (sub_pos.mpr hz) hdc]

private theorem compare_ray {R L B : ℝ} (hR : 1 < R) (hL : 0 < L) (hB : 0 ≤ B)
    {u du f : ℝ → ℝ} (hu : ∀ x ≥ R, HasDerivWithinAt u (du x) (Ici R) x)
    (hflux : ∀ x ≥ R, HasDerivWithinAt (fun r => (r^2-1)*du r) (f x+L*u x) (Ici R) x)
    (hf : ∀ x ≥ R, -(L*B) ≤ x*f x) (ha : R*u R ≤ B) (hend : Tendsto u atTop (𝓝 0)) :
    ∀ x ≥ R, x*u x ≤ B := by
  let v := fun x => u x - B/x
  let d := fun x => du x + B/x^2
  let g := fun (x : ℝ) => (x^2-1)*du x + (B - B/x^2)
  let e := fun x => f x+L*u x+2*B/x^3
  have hd : ∀ x ≥ R, HasDerivWithinAt v (d x) (Ici R) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    convert! (hu x hx).sub (((hasDerivAt_const x B).div (hasDerivAt_id x) hx0).hasDerivWithinAt) using 1
    simp [d]; ring
  have he : ∀ x ≥ R, HasDerivWithinAt g (e x) (Ici R) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hsq := (hasDerivAt_id x).pow 2
    have hh := (hasDerivAt_const x B).sub ((hasDerivAt_const x B).div hsq (pow_ne_zero 2 hx0))
    convert! (hflux x hx).add hh.hasDerivWithinAt using 1
    simp [e,Pi.pow_apply]; field_simp [hx0]
  have hg (x : ℝ) (hx : R ≤ x) : g x = (x^2-1)*d x := by
    dsimp [g,d]; field_simp [show x ≠ 0 by linarith]
  have hp (x : ℝ) (hx : R ≤ x) (hv : 0 < v x) : 0 < e x := by
    have hx0 : 0 < x := by linarith
    have hBu : B < u x*x := (div_lt_iff₀ hx0).mp (sub_pos.mp hv)
    have hfu : 0 < f x + L*u x := by
      apply pos_of_mul_pos_right (a := x) _ hx0.le
      nlinarith [hf x hx, mul_lt_mul_of_pos_left hBu hL]
    exact add_pos_of_pos_of_nonneg hfu (by positivity)
  have h0 : v R ≤ 0 := sub_nonpos.mpr ((le_div_iff₀ (by linarith : 0 < R)).mpr (by linarith))
  have hlim : Tendsto v atTop (𝓝 0) := by
    simpa [v] using hend.sub (tendsto_id.const_div_atTop B)
  intro x hx
  have hh := ray_nonpos hR hd he hg hp h0 hlim x hx
  have := (le_div_iff₀ (show 0 < x by linarith)).mp (sub_nonpos.mp hh)
  linarith

private theorem flux_bound {R k L M B : ℝ} (hR : 1 < R) (hk : 1 ≤ k)
    (hL : L = k*(k+1)) {u du f : ℝ → ℝ}
    (hu : ∀ x ≥ R, HasDerivWithinAt u (du x) (Ici R) x)
    (hflux : ∀ x ≥ R, HasDerivWithinAt (fun r => (r^2-1)*du r) (f x+L*u x) (Ici R) x)
    (hub : ∀ x ≥ R, x*|u x| ≤ B) (hfb : ∀ x ≥ R, x*|f x| ≤ M) :
    ∀ x ≥ R, |(x^2-1)*du x| ≤ 10*k*B+M/k := by
  intro x hx
  let h := x/k
  let g := fun (r : ℝ) => (r^2-1)*du r
  have hk0 : 0 < k := by linarith
  have hx0 : 0 < x := by linarith
  have hpos : 0 < h := div_pos hx0 hk0
  have hkh : k*h = x := by dsimp [h]; field_simp
  have hhx : h ≤ x := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hpos.le]
  obtain ⟨y,hy,hye⟩ := ray_mvt hu hx (show x < x+h by linarith)
  have hy1 := hy.1
  have hy2 := hy.2
  have hyR := hx.trans hy1.le
  have hsq : |y^2-1| ≤ 4*x^2 := by
    rw [abs_of_nonneg (by nlinarith [show 1 < y by linarith])]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*x-y) (by linarith : 0 ≤ 2*x+y)]
  have hyd : h*|du y| = |u (x+h)-u x| := by
    rw [hye,abs_mul,show x+h-x = h by ring,abs_of_pos hpos]
  have hxs : x*|u (x+h)-u x| ≤ 2*B := calc
    _ ≤ x*(|u (x+h)|+|u x|) := by gcongr; exact abs_sub .. 
    _ ≤ 2*B := by
      nlinarith [hub x hx, hub (x+h) (by linarith), mul_nonneg hpos.le (abs_nonneg (u (x+h)))]
  have hgy : |g y| ≤ 8*k*B := calc
    _ ≤ 4*x^2*|du y| := by dsimp [g]; rw [abs_mul]; gcongr
    _ = (4*k)*(x*(h*|du y|)) := by rw [show 4*k*(x*(h*|du y|)) = 4*x*(k*h)*|du y| by ring,hkh]; ring
    _ ≤ (4*k)*(2*B) := by rw [hyd]; gcongr
    _ = _ := by ring
  obtain ⟨t,ht,hte⟩ := ray_mvt hflux hx hy1
  have htR := hx.trans ht.1.le
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have het : x*|f t+L*u t| ≤ M+L*B := calc
    _ ≤ t*(|f t|+L*|u t|) := by
      gcongr
      · exact (hx0.trans ht.1).le
      · exact ht.1.le
      · simpa [abs_mul,abs_of_nonneg hL0] using abs_add_le (f t) (L*u t)
    _ ≤ _ := by nlinarith [hfb t htR,mul_le_mul_of_nonneg_left (hub t htR) hL0]
  have hvar : k*|g y-g x| ≤ M+L*B := calc
    _ = k*((y-x)*|f t+L*u t|) := by dsimp [g]; rw [hte,abs_mul,abs_of_pos (sub_pos.mpr hy1)]
    _ ≤ k*(h*|f t+L*u t|) := by gcongr; linarith
    _ = x*|f t+L*u t| := by rw [← mul_assoc,hkh]
    _ ≤ _ := het
  have hadd : |g x| ≤ |g y| + |g y-g x| := by
    calc |g x| = |g y - (g y-g x)| := by ring_nf
         _ ≤ _ := abs_sub .. 
  have hB0 : 0 ≤ B := (mul_nonneg hx0.le (abs_nonneg _)).trans (hub x hx)
  have hvar' : |g y-g x| ≤ M/k + (k+1)*B := by
    have hh := (le_div_iff₀ hk0).mpr (show |g y-g x| * k ≤ M+L*B by linarith)
    convert! hh using 1
    rw [hL]; field_simp [hk0.ne']
  change |g x| ≤ _
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) hB0]

end OMA.S_mo_470400

open OMA.S_mo_470400 in
theorem OMA.solution : type_of% @OMA.S_mo_470400.main := by
  intro R hR
  let D := 1 + 1/(R^2-1)
  have hR0 : 0 < R := by linarith
  have hR2 : 0 < R^2 - 1 := by nlinarith
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨R + (10*R+1)*D,by positivity,?_⟩
  intro ell hell a f u du ddu _ _ hb hdiff ha hinf
  let k : ℝ := ell
  have hk : 1 ≤ k := by dsimp [k]; exact_mod_cast (show 1 ≤ ell from hell)
  have hk0 : 0 < k := by linarith
  let L := k*(k+1)
  have hL : 0 < L := by dsimp [L]; positivity
  let M := sSup ((fun r : ℝ => r*|f r|) '' Ici R)
  have hfb (x : ℝ) (hx : R ≤ x) : x*|f x| ≤ M := by
    exact le_csSup (hb.mono (image_mono (Ici_subset_Ici.mpr hR.le))) ⟨x,hx,rfl⟩
  have hM : 0 ≤ M := (mul_nonneg hR0.le (abs_nonneg _)).trans (hfb R le_rfl)
  let B := R*|a|+M/L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hMB : M ≤ L*B := by
    dsimp [B]; rw [mul_add, mul_div_cancel₀ M hL.ne']; exact le_add_of_nonneg_left (mul_nonneg hL.le (mul_nonneg hR0.le (abs_nonneg a)))
  have hBa : R*|a| ≤ B := by exact le_add_of_nonneg_right (div_nonneg hM hL.le)
  have hu (x : ℝ) (hx : R ≤ x) := (hdiff x hx).1
  have hflux (x : ℝ) (hx : R ≤ x) :
      HasDerivWithinAt (fun r => (r^2-1)*du r) (f x+L*u x) (Ici R) x := by
    have hh := ((((hasDerivAt_id x).pow 2).sub (hasDerivAt_const x 1)).hasDerivWithinAt (s := Ici R)).mul (hdiff x hx).2.1
    convert! hh using 1
    simp
    have heq := (hdiff x hx).2.2
    change (x^2-1)*ddu x+2*x*du x-L*u x=f x at heq
    linarith
  have htwo (x : ℝ) (hx : R ≤ x) : |x*f x| ≤ L*B := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ x)]
    exact (hfb x hx).trans hMB
  have hupper := compare_ray hR hL hB hu hflux (fun x hx => (abs_le.mp (htwo x hx)).1)
    (show R*u R ≤ B by rw [ha]; exact (mul_le_mul_of_nonneg_left (le_abs_self a) hR0.le).trans hBa) hinf
  have hnegflux (x : ℝ) (hx : R ≤ x) :
      HasDerivWithinAt (fun r => (r^2-1)*(-du r)) (-f x+L*(-u x)) (Ici R) x := by
    convert! (hflux x hx).neg using 1
    · funext r; simp
    · ring
  have hlower := compare_ray hR hL hB (u := fun r => -u r) (du := fun r => -du r)
    (f := fun r => -f r) (fun x hx => (hu x hx).neg) hnegflux
    (fun x hx => by simpa using neg_le_neg (abs_le.mp (htwo x hx)).2)
    (show R*(-u R) ≤ B by rw [ha]; exact (mul_le_mul_of_nonneg_left (neg_le_abs a) hR0.le).trans hBa)
    (by simpa only [neg_zero] using hinf.neg)
  have hub (x : ℝ) (hx : R ≤ x) : x*|u x| ≤ B := by
    rw [show x*|u x| = |x*u x| by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ x)]]
    exact abs_le.mpr ⟨by have hh := hlower x hx; linarith,hupper x hx⟩
  have hg := flux_bound hR hk (L := L) rfl hu hflux hub hfb
  have hder (x : ℝ) (hx : R ≤ x) : x^2*|du x| ≤ D*(10*k*B+M/k) := by
    have hx2 : R^2 ≤ x^2 := by gcongr
    have hratio : x^2 ≤ D*(x^2-1) := by
      dsimp [D]; rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
      have : 1 ≤ (x^2-1)/(R^2-1) := (one_le_div hR2).mpr (by linarith)
      linarith
    calc _ ≤ (D*(x^2-1))*|du x| := by gcongr
         _ = D*|(x^2-1)*du x| := by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ x^2-1),mul_assoc]
         _ ≤ _ := by gcongr; exact hg x hx
  have hsu : sSup ((fun r : ℝ => r*|u r|) '' Ici R) ≤ B :=
    csSup_le (nonempty_Ici.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hub x hx)
  have hsd : sSup ((fun r : ℝ => r^2*|du r|) '' Ici R) ≤ D*(10*k*B+M/k) :=
    csSup_le (nonempty_Ici.image _) (by rintro _ ⟨x,hx,rfl⟩; exact hder x hx)
  let T := M/k+k*|a|
  have hmdiv : 0 ≤ M/k := div_nonneg hM hk0.le
  have hT : M/k ≤ T := le_add_of_nonneg_right (mul_nonneg hk0.le (abs_nonneg _))
  have hkb : k*B ≤ R*T := by
    have heq : k*(M/L) = M/(k+1) := by dsimp [L]; field_simp
    have hmle : M/(k+1) ≤ M/k := div_le_div_of_nonneg_left hM hk0 (by linarith)
    dsimp [B,T]; rw [mul_add,heq]
    nlinarith [mul_nonneg (sub_nonneg.mpr hR.le) hmdiv]
  change k*_+_ ≤ (R+(10*R+1)*D)*(k⁻¹*M + k⁻¹*_ + k*|a|)
  calc _ ≤ k*B + D*(10*k*B+M/k) := add_le_add (mul_le_mul_of_nonneg_left hsu hk0.le) hsd
       _ ≤ R*T + D*(10*(R*T)+T) := by
         apply add_le_add hkb
         apply mul_le_mul_of_nonneg_left _ hD.le
         linarith only [hkb,hT]
       _ = (R+(10*R+1)*D)*T := by ring
       _ ≤ _ := by
         gcongr
         dsimp [T]; rw [div_eq_inv_mul]
         linarith only [mul_nonneg (inv_nonneg.mpr hk0.le) (ENNReal.toReal_nonneg (a := eLpNorm f 2 (volume.restrict (Ici (1 : ℝ)))))]
