import OMAStatements.S_mo_429458

namespace SphericalCounterexample
open MeasureTheory Set OMA.S_mo_429458
open scoped Interval
private abbrev Plane := ℝ×ℝ
private abbrev Fun := C(Plane,ℝ)

private theorem well (f:Fun) : IntegrableOn (fun p:Plane => 2*p.1*f p) square (volume.prod volume) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  exact (by fun_prop : Continuous (fun p:Plane=>2*p.1*f p)).continuousOn

private noncomputable def L : Fun→ₗ[ℝ] ℝ where
  toFun f := avg f
  map_add' f g := by
    change (∫p in square,2*p.1*(f p+g p) ∂(volume.prod volume))=_
    simp only [mul_add]; exact integral_add (well f) (well g)
  map_smul' c f := by
    change (∫p in square,2*p.1*(c*f p) ∂(volume.prod volume))=c*_
    simp_rw [mul_left_comm (2*_) c]; exact integral_const_mul _ _

private theorem mono (f g:Fun) (h:∀p∈square,f p≤g p) : L f≤L g := by
  apply integral_mono_ae (well f) (well g)
  filter_upwards [ae_restrict_mem (μ:=volume.prod volume) (s:=square) measurableSet_Icc] with p hp
  exact mul_le_mul_of_nonneg_left (h p hp) (by have a:=hp.1.1; dsimp at a; positivity)

private noncomputable def mon (i j:ℕ) : Fun := ⟨fun p=>p.1^i*p.2^j,by fun_prop⟩
private theorem moment (i j:ℕ) : L (mon i j)=2/((i:ℝ)+2)/((j:ℝ)+1) := by
  have powInt (k:ℕ) : (∫x in Set.Icc (0:ℝ) 1, x^k)=1/((k:ℝ)+1) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one,integral_pow]
    simp
  change (∫p in square,2*p.1*(p.1^i*p.2^j) ∂(volume.prod volume))=_
  have integrand (p:Plane) : 2*p.1*(p.1^i*p.2^j)=(2*p.1^(i+1))*p.2^j := by rw [pow_succ]; ring
  simp_rw [integrand]
  rw [square,←Icc_prod_Icc,setIntegral_prod_mul (fun x:ℝ=>2*x^(i+1)) (fun y:ℝ=>y^j),integral_const_mul,powInt,powInt]
  push_cast; ring

private noncomputable def con (a:ℝ) : Fun := a • mon 0 0
private theorem conval (a:ℝ) (p:Plane) : con a p=a := by simp [con,mon]
private theorem Lcon (a:ℝ) : L (con a)=a := by rw [con,map_smul,moment]; norm_num
private noncomputable def xf (c:ℝ) : Fun := ⟨px c,by unfold px; fun_prop⟩
private noncomputable def yf (h:ℝ) : Fun := ⟨py h,by unfold py; fun_prop⟩
private noncomputable def rr (c h:ℝ) : Fun := (xf c)^2+(yf h)^2
private theorem LX (c:ℝ) : L (xf c)=(1+c)/3 := by
  have e : xf c=mon 1 0+(c-1) • mon 1 1 := by ext p; simp [xf,px,mon]; ring
  rw [e,map_add,map_smul,moment,moment]; norm_num; ring
private theorem LY (h:ℝ) : L (yf h)=h/3 := by
  have e : yf h=h • mon 1 1 := by ext p; simp [yf,py,mon]; ring
  rw [e,map_smul,moment]; norm_num; ring
private theorem LR (c h:ℝ) : L (rr c h)=(1+c+c^2+h^2)/6 := by
  have e : rr c h=mon 2 0+(2*(c-1)) • mon 2 1+((c-1)^2+h^2) • mon 2 2 := by
    ext p; simp [rr,xf,yf,px,py,mon]; ring
  rw [e,map_add,map_add,map_smul,map_smul,moment,moment,moment]; norm_num; ring

private theorem boundsXY {c h:ℝ} (hc:0≤c) (c1:c≤1) (hh:0≤h) (h1:h≤1)
    (p:Plane) (hp:p∈square) : 0≤xf c p ∧ xf c p≤1 ∧ 0≤yf h p ∧ yf h p≤1 := by
  have ps : 0≤p.1 ∧ p.1≤1 := ⟨hp.1.1,hp.2.1⟩
  have pt : 0≤p.2 ∧ p.2≤1 := ⟨hp.1.2,hp.2.2⟩
  have low : 0≤1+(c-1)*p.2 := by nlinarith [mul_nonneg hc pt.1]
  have high : 1+(c-1)*p.2≤1 := by nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : c-1≤0) pt.1]
  change 0≤p.1*(1+(c-1)*p.2) ∧ _ ∧ 0≤p.1*h*p.2 ∧ p.1*h*p.2≤1
  have ph : p.1*h≤1 := by simpa using mul_le_mul ps.2 h1 hh zero_le_one
  have highy : p.1*h*p.2≤1 := by simpa using mul_le_mul ph pt.2 pt.1 zero_le_one
  exact ⟨mul_nonneg ps.1 low,(mul_le_mul ps.2 high low zero_le_one).trans_eq (by ring),
    mul_nonneg (mul_nonneg ps.1 hh) pt.1,highy⟩

private theorem radpos (T:Triangle) (p:Plane) : 0<radius T p := by
  dsimp [radius]; positivity
private noncomputable def W (T:Triangle) (k:ℕ) : Fun :=
  ⟨fun p=>1/(radius T p)^k,by
    apply Continuous.div continuous_const
    · unfold radius px py; fun_prop
    · exact fun p=>pow_ne_zero _ (radpos T p).ne'⟩

private theorem rationalBounds {r u:ℝ} (hr:1≤r) (eq:r^2=1+u) :
    (1-3*u/2≤1/r^3 ∧ 1/r^3≤1-3*u/2+3*u^2) ∧
    (1-2*u≤1/r^4 ∧ 1/r^4≤1-2*u+3*u^2) := by
  let s := r-1
  have hs : 0≤ s := by dsimp [s]; linarith
  have er : r=1+s := by dsimp [s]; ring
  have eu : u=(1+s)^2-1 := by rw [←er,eq]; ring
  rw [er,eu]
  have a : 0<(1+s)^3 := by positivity
  have b : 0<(1+s)^4 := by positivity
  rw [le_div_iff₀ a,div_le_iff₀ a,le_div_iff₀ b,div_le_iff₀ b]
  constructor <;> constructor <;> apply sub_nonneg.mp <;> ring_nf <;> positivity

private noncomputable abbrev ε : ℝ := 1/10000
private noncomputable abbrev η : ℝ := 12*ε^2
private theorem weights (c h:ℝ) (hc:0≤c) (c1:c≤1) (hh:0≤h) (h1:h≤1) (p:Plane) (hp:p∈square) :
    let T:Triangle := ⟨1/100,c,h⟩
    let u:=ε*rr c h p
    (1-3*u/2≤W T 3 p ∧ W T 3 p≤1-3*u/2+η) ∧
    (1-2*u≤W T 4 p ∧ W T 4 p≤1-2*u+η) ∧
    (1-4*ε≤W T 4 p ∧ W T 4 p≤1) := by
  obtain ⟨x0,x1,y0,y1⟩ := boundsXY hc c1 hh h1 p hp
  let T:Triangle := ⟨1/100,c,h⟩
  let u:=ε*rr c h p
  have rbound : 0≤rr c h p ∧ rr c h p≤2 := by
    change 0≤(xf c p)^2+(yf h p)^2 ∧ _; constructor
    · positivity
    · change (xf c p)^2+(yf h p)^2≤2
      nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1),mul_nonneg y0 (sub_nonneg.mpr y1)]
  have u0 : 0≤u := mul_nonneg (by norm_num) rbound.1
  have u1 : u≤2*ε := by simpa only [u,mul_comm (2:ℝ) ε] using mul_le_mul_of_nonneg_left rbound.2 (show 0≤ε by norm_num)
  have ee : (radius T p)^2=1+u := by
    unfold radius; rw [Real.sq_sqrt (by positivity)]
    change 1+(1/100:ℝ)^2*(_+_)=1+ε*(_+_); norm_num; rfl
  have rad := radpos T p
  have ge : 1≤radius T p := by nlinarith
  obtain ⟨⟨a,b⟩,⟨d,e⟩⟩ := rationalBounds ge ee
  have e2 : 3*u^2≤η := by nlinarith [sq_le_sq' (show -(2*ε)≤u by linarith) u1]
  change (1-3*u/2≤1/(radius T p)^3 ∧ 1/(radius T p)^3≤1-3*u/2+η) ∧ (1-2*u≤1/(radius T p)^4 ∧ 1/(radius T p)^4≤1-2*u+η) ∧ (1-4*ε≤1/(radius T p)^4 ∧ 1/(radius T p)^4≤1)
  refine ⟨⟨a,b.trans (add_le_add_right e2 _)⟩,⟨d,e.trans (add_le_add_right e2 _)⟩,(show 1-4*ε≤1-2*u by linarith only [u1]).trans d,?_⟩
  exact (div_le_one (pow_pos rad _)).mpr (one_le_pow₀ ge)

private noncomputable def mx (c:ℝ) := (1+c)/3
private noncomputable def my (h:ℝ) := h/3
private noncomputable def mr (c h:ℝ) := (1+c+c^2+h^2)/6
private noncomputable def zlo (r:ℝ) := 1-3*ε*r/2
private noncomputable def vlo (r:ℝ) := 1-2*ε*r
private noncomputable def tlo (x:ℝ) := (1-4*ε)*x
private noncomputable def lower (x y r:ℝ) := (ε*((tlo x)^2+(tlo y)^2)+(vlo r)^2)/(zlo r+η)^2
private noncomputable def upper (x y r:ℝ) := (ε*(x^2+y^2)+(vlo r+η)^2)/(zlo r)^2

private theorem meanBounds (c h:ℝ) (hc:0≤c) (c1:c≤1) (hh:0≤h) (h1:h≤1) :
    let T:Triangle := ⟨1/100,c,h⟩
    lower (mx c) (my h) (mr c h)≤normSq (centroid T) ∧
    normSq (centroid T)≤upper (mx c) (my h) (mr c h) := by
  let T:Triangle := ⟨1/100,c,h⟩
  let R := rr c h
  let Z := L (W T 3); let V := L (W T 4)
  let A := L (xf c*W T 4); let B := L (yf h*W T 4)
  let r:=mr c h; let x:=mx c; let y:=my h
  have zw (p) (hp:p∈square) := weights c h hc c1 hh h1 p hp
  have affine (b d:ℝ) : L (con b-d • R)=b-d*r := by
    rw [map_sub,map_smul,Lcon,show L R=r from LR c h]; rfl
  have z1 : zlo r≤Z := by
    have H := mono (con 1-(3*ε/2) • R) (W T 3) (fun p hp=>by
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,conval]
      linarith [(zw p hp).1.1])
    rw [affine] at H; dsimp only [zlo]; linarith
  have z2 : Z≤zlo r+η := by
    have H := mono (W T 3) (con (1+η)-(3*ε/2) • R) (fun p hp=>by
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,conval]
      linarith [(zw p hp).1.2])
    rw [affine] at H; dsimp only [zlo]; linarith
  have v1 : vlo r≤V := by
    have H := mono (con 1-(2*ε) • R) (W T 4) (fun p hp=>by
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,conval]
      simpa only [R,T,mul_assoc] using (zw p hp).2.1.1)
    rw [affine] at H; dsimp only [vlo]; linarith
  have v2 : V≤vlo r+η := by
    have H := mono (W T 4) (con (1+η)-(2*ε) • R) (fun p hp=>by
      simp only [ContinuousMap.sub_apply,ContinuousMap.smul_apply,smul_eq_mul,conval]
      convert (zw p hp).2.1.2 using 1 <;> dsimp only [R,T] <;> ring)
    rw [affine] at H; dsimp only [vlo]; linarith
  have axis (f:Fun) (m:ℝ) (val:L f=m) (pos:∀p∈square,0≤f p) :
      tlo m≤L (f*W T 4) ∧ L (f*W T 4)≤ m := by
    constructor
    · have H := mono ((1-4*ε) • f) (f*W T 4) (fun p hp=>by
        change (1-4*ε)*f p≤f p*W T 4 p
        rw [mul_comm (1-4*ε)]; exact mul_le_mul_of_nonneg_left (zw p hp).2.2.1 (pos p hp))
      simpa only [map_smul,smul_eq_mul,val,tlo] using H
    · rw [←val]; apply mono
      intro p hp; change f p*W T 4 p≤f p
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (zw p hp).2.2.2 (pos p hp)
  obtain ⟨a1,a2⟩ := axis (xf c) x (LX c) (fun p hp=>(boundsXY hc c1 hh h1 p hp).1)
  obtain ⟨b1,b2⟩ := axis (yf h) y (LY h) (fun p hp=>(boundsXY hc c1 hh h1 p hp).2.2.1)
  change tlo x≤A at a1; change A≤x at a2; change tlo y≤B at b1; change B≤y at b2
  have r2 : r≤2 := by dsimp [r,mr]; nlinarith [mul_nonneg hc (sub_nonneg.mpr c1),mul_nonneg hh (sub_nonneg.mpr h1)]
  have zp : 0<zlo r := by dsimp [zlo]; linarith
  have vp : 0<vlo r := by dsimp [vlo,ε]; linarith only [r2]
  have xp : 0≤tlo x := by dsimp [tlo,x,mx]; positivity
  have yp : 0≤tlo y := by dsimp [tlo,y,my]; positivity
  have zpos := lt_of_lt_of_le zp z1
  have coordX : (avg fun p=>px c p/(radius T p)^4)=A := by
    change avg _=avg _; congr 1; funext p; change _=px c p*(1/(radius T p)^4); ring
  have coordY : (avg fun p=>py h p/(radius T p)^4)=B := by
    change avg _=avg _; congr 1; funext p; change _=py h p*(1/(radius T p)^4); ring
  have value : normSq (centroid T)=(ε*(A^2+B^2)+V^2)/Z^2 := by
    change ((1/100:ℝ)*(avg fun p=>px c p/(radius T p)^4)/Z)^2+
      ((1/100:ℝ)*(avg fun p=>py h p/(radius T p)^4)/Z)^2+(V/Z)^2=_
    rw [coordX,coordY]; ring
  change lower x y r≤normSq (centroid T) ∧ normSq (centroid T)≤upper x y r
  have ap : 0≤A := xp.trans a1
  have bp : 0≤B := yp.trans b1
  have Vp : 0≤V := vp.le.trans v1
  rw [value]; constructor
  · unfold lower
    calc
      _ ≤ (ε*((tlo x)^2+(tlo y)^2)+(vlo r)^2)/Z^2 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos zpos _) (by gcongr)
      _ ≤ _ := by apply div_le_div_of_nonneg_right _ (sq_nonneg Z); gcongr
  · unfold upper
    calc
      _ ≤ (ε*(x^2+y^2)+(vlo r+η)^2)/Z^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg Z); gcongr
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos zp _) (by gcongr)

private theorem yRatio (x y:ℝ) : liftPoint x y 1/liftPoint x y 2=y := by
  have hn : Real.sqrt (1+x^2+y^2)≠0 := ne_of_gt (by positivity)
  simp [liftPoint,hn]
private theorem onSphere (x y:ℝ) : normSq (liftPoint x y)=1 ∧ 0<liftPoint x y 2 := by
  have pos : 0<Real.sqrt (1+x^2+y^2) := by positivity
  constructor
  · simp [normSq,liftPoint,div_pow]; rw [Real.sq_sqrt (by positivity)]
    field_simp; ring
  · simpa [liftPoint] using one_div_pos.mpr pos

private theorem nested : region inner ⊂ region outer := by
  constructor
  · rintro z ⟨u,v,hu,hv,hs,rfl⟩
    refine ⟨u,v/5,hu,by positivity,by linarith,?_⟩
    congr 1 <;> dsimp [OMA.S_mo_429458.inner,outer] <;> ring
  · intro reverse
    let z := liftPoint ((1/100:ℝ)*(1/2)) ((1/100:ℝ)*(1/10))
    have hz : z∈region outer := ⟨0,1,by norm_num,by norm_num,by norm_num,by simp [z,outer]⟩
    obtain ⟨u,v,hu,hv,hs,eq⟩ := reverse hz
    have hy := congrArg (fun w:Fin 3→ℝ=>w 1/w 2) eq
    simp only [z,OMA.S_mo_429458.inner,yRatio] at hy
    linarith

end SphericalCounterexample

open OMA.S_mo_429458 SphericalCounterexample in
theorem OMA.solution : type_of% @OMA.S_mo_429458.main := by
  refine ⟨nested,?_,?_⟩
  · rintro z ⟨u,v,_,_,_,rfl⟩; exact onSphere _ _
  · have H := meanBounds (1/10) (1/50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have G := meanBounds (1/2) (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_of_le_of_lt H.2 (lt_of_lt_of_le (by norm_num [lower,upper,mx,my,mr,zlo,vlo,tlo,ε,η]) G.1)
