import OMAStatements.S_arxiv_2610_01216
/-!
Peter Master with OpenAI Codex, 29 November 2026. Tran, arXiv:2610.01216,
Theorem 2.3 and Proposition 3.1 supply the regularity and reflection tests.
The implicit function theorem gives two unequal-axis weights on every
sufficiently large consecutive rectangular grid. The tail reduces the
remaining consecutive rectangles to checking descent at finitely many sizes.
The independent square-grid proof is included here.
-/
open Matrix BigOperators Filter OMA.S_arxiv_2610_01216
open scoped Kronecker Topology

namespace OMA.R_arxiv_2610_01216_R2

def H1 : Prop :=
  ∀ q : ℕ, 6 ≤ q*(q+1)-1 →
    (∃ K : ShapeMatrix ((q+1)*(q+2)-1), HasRegularMorley K ∧ NoReflection K) →
    ∃ K : ShapeMatrix (q*(q+1)-1), HasRegularMorley K ∧ NoReflection K

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n →
    (∀ q : ℕ, 8 ≤ q → n ≠ q^2-1) →
    (∀ q : ℕ, n ≠ q*(q+1)-1) →
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K

section

private theorem rook_env_phi_order :
    let phi (z : ℝ) := (3*z-z^3)/2
    ∀ {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : phi a < phi b),
      b < a := by
  classical
  intro phi a b ha hb h
  by_contra! hab
  have mm {y z : ℝ} (hy : 1 ≤ y) (hz : 1 ≤ z) : 1 ≤ y*z := by
    calc
      1 = 1*1 := by norm_num
      _ ≤ y*z := mul_le_mul hy hz (by norm_num) (by linarith)
  have prod := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ a*a+a*b+b*b-3 by linarith [mm ha ha, mm ha hb, mm hb hb])
  unfold phi at h
  nlinarith only [prod,h]

private theorem rook_env_G_mono :
    let G (x s p r : ℝ) := ((1+x)/2-s*x)*(1-2*p+r)^2-2*s*(p-r+x*(1-p))^2
    ∀ {x s p₀ r₀ p₁ r₁ : ℝ} (hx : x ≤ 1) (hs : 0 ≤ s)
    (ha : 0 ≤ (1+x)/2-s*x) (hp : p₀ ≤ p₁) (hr : r₁ ≤ r₀)
    (hb : 0 ≤ 2*p₀-1-r₀) (hc : 0 ≤ r₁-p₁+x*(p₁-1)),
      G x s p₀ r₀ ≤ G x s p₁ r₁ := by
  classical
  intro G x s p₀ r₀ p₁ r₁ hx hs ha hp hr hb hc
  have db : 2*p₀-1-r₀ ≤ 2*p₁-1-r₁ := by linarith
  have dc : r₁-p₁+x*(p₁-1) ≤ r₀-p₀+x*(p₀-1) := by
    nlinarith only [hr,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hx)]
  have hh := sub_le_sub
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb db 2) ha)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc dc 2) (show 0 ≤ 2*s by positivity))
  have repr (p r : ℝ) : G x s p r =
      ((1+x)/2-s*x)*(2*p-1-r)^2-2*s*(r-p+x*(p-1))^2 := by
    unfold G
    ring
  rw [repr,repr]
  exact hh

private theorem rook_env_left :
    let phi (z : ℝ) := (3*z-z^3)/2
    let G (x s p r : ℝ) := ((1+x)/2-s*x)*(1-2*p+r)^2-2*s*(p-r+x*(1-p))^2
    ∀ {x p r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/7)
    (hp : 3/2 < p) (hpr : p < r) (hr : r < 2)
    (hu : phi p = ((1-x)/2-(1/10 : ℝ)*x)) (hv : phi r = (-x+2*(1/10 : ℝ)*x^2)),
      0 < G x (1/10 : ℝ) p r := by
  classical
  intro phi G x p r hx hx' hp hpr hr hu hv
  let pE : ℝ := (383/250 : ℝ)+(7/25 : ℝ)*x
  let rE : ℝ := (1733/1000 : ℝ)+(167/500 : ℝ)*x
  have hz : 0 ≤ 1-7*x := by linarith
  have h0 : 0 < phi pE - ((1-x)/2-(1/10 : ℝ)*x) := by
    calc
      (0 : ℝ) < (5613/31250000 : ℝ) +
          (107031/21875000 : ℝ)*(7*x)^1*(1-7*x)^2 +
          (16704/2734375 : ℝ)*(7*x)^2*(1-7*x)^1 +
          (25901/21875000 : ℝ)*(7*x)^3*(1-7*x)^0 := by positivity
      _ = phi pE - ((1-x)/2-(1/10 : ℝ)*x) := by dsimp [pE,rE,phi,G]; ring
  have h1 : 0 < (-x+2*(1/10 : ℝ)*x^2) - phi rE := by
    calc
      (0 : ℝ) < (5699837/2000000000 : ℝ) +
          (3647789/7000000000 : ℝ)*(7*x)^1*(1-7*x)^2 +
          (19323531/1750000000 : ℝ)*(7*x)^2*(1-7*x)^1 +
          (3627300267/343000000000 : ℝ)*(7*x)^3*(1-7*x)^0 := by positivity
      _ = (-x+2*(1/10 : ℝ)*x^2) - phi rE := by dsimp [pE,rE,phi,G]; ring
  have h2 : 0 < G x (1/10 : ℝ) pE rE := by
    calc
      (0 : ℝ) < (467003/10000000 : ℝ) +
          (17879/1750000 : ℝ)*(7*x)^1*(1-7*x)^3 +
          (3740069/122500000 : ℝ)*(7*x)^2*(1-7*x)^2 +
          (3245729/107187500 : ℝ)*(7*x)^3*(1-7*x)^1 +
          (8540459/857500000 : ℝ)*(7*x)^4*(1-7*x)^0 := by positivity
      _ = G x (1/10 : ℝ) pE rE := by dsimp [pE,rE,phi,G]; ring
  have pe : 1 ≤ pE := by dsimp [pE]; linarith
  have re : 1 ≤ rE := by dsimp [rE]; linarith
  have pp : pE < p := rook_env_phi_order (by linarith) pe (show phi p < phi pE by linarith only [hu,h0])
  have rr : r < rE := rook_env_phi_order re (by linarith) (show phi rE < phi r by linarith only [hv,h1])
  exact lt_of_lt_of_le h2 (rook_env_G_mono (by linarith) (by norm_num) (by linarith)
    pp.le rr.le (by dsimp [pE,rE]; linarith)
    (by nlinarith only [hpr,mul_nonneg hx (show 0 ≤ p-1 by linarith)]))

private theorem rook_env_right :
    let phi (z : ℝ) := (3*z-z^3)/2
    let G (x s p r : ℝ) := ((1+x)/2-s*x)*(1-2*p+r)^2-2*s*(p-r+x*(1-p))^2
    ∀ {x p r : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/7)
    (hp : 3/2 < p) (hpr : p < r) (hr : r < 2)
    (hu : phi p = ((1-x)/2-(3/2 : ℝ)*x)) (hv : phi r = (-x+2*(3/2 : ℝ)*x^2)),
      G x (3/2 : ℝ) p r < 0 := by
  classical
  intro phi G x p r hx hx' hp hpr hr hu hv
  let pE : ℝ := (1547/1000 : ℝ)+(153/200 : ℝ)*x
  let rE : ℝ := (433/250 : ℝ)+(37/200 : ℝ)*x
  have hz : 0 ≤ 1-7*x := by linarith
  have h0 : 0 < ((1-x)/2-(3/2 : ℝ)*x) - phi pE := by
    calc
      (0 : ℝ) < (17503567/10500000000 : ℝ) +
          (243433303/8400000000 : ℝ)*(7*x)^0*(1-7*x)^3 +
          (41458117/1400000000 : ℝ)*(7*x)^1*(1-7*x)^2 +
          (2040931/102900000000 : ℝ)*(7*x)^3*(1-7*x)^0 := by positivity
      _ = ((1-x)/2-(3/2 : ℝ)*x) - phi pE := by dsimp [pE,rE,phi,G]; ring
  have h1 : 0 < phi rE - (-x+2*(3/2 : ℝ)*x^2) := by
    calc
      (0 : ℝ) < (4763/31250000 : ℝ) +
          (11126221/175000000 : ℝ)*(7*x)^1*(1-7*x)^2 +
          (314176721/4900000000 : ℝ)*(7*x)^2*(1-7*x)^1 +
          (72724599/137200000000 : ℝ)*(7*x)^3*(1-7*x)^0 := by positivity
      _ = phi rE - (-x+2*(3/2 : ℝ)*x^2) := by dsimp [pE,rE,phi,G]; ring
  have h2 : 0 < -G x (3/2 : ℝ) pE rE := by
    calc
      (0 : ℝ) < (26212371/4802000000 : ℝ) +
          (30439267/960400000 : ℝ)*(7*x)^0*(1-7*x)^4 +
          (84886701/1200500000 : ℝ)*(7*x)^1*(1-7*x)^3 +
          (195787483/4802000000 : ℝ)*(7*x)^2*(1-7*x)^2 +
          (153927/150062500 : ℝ)*(7*x)^3*(1-7*x)^1 := by positivity
      _ = -G x (3/2 : ℝ) pE rE := by dsimp [pE,rE,phi,G]; ring
  have pe : 1 ≤ pE := by dsimp [pE]; linarith
  have re : 1 ≤ rE := by dsimp [rE]; linarith
  have pp : p < pE := rook_env_phi_order pe (by linarith) (show phi pE < phi p by linarith only [hu,h0])
  have rr : rE < r := rook_env_phi_order (by linarith) re (show phi r < phi rE by linarith only [hv,h1])
  apply lt_of_le_of_lt (rook_env_G_mono (x:=x) (s:=(3/2 : ℝ)) (by linarith) (by norm_num)
    (by linarith) pp.le rr.le (by linarith) ?_) (neg_pos.mp h2)
  dsimp [rE,pE]
  nlinarith only [hx,hx',sq_nonneg x]

private theorem rook_psi_spec :
    let phi (a : ℝ) := (3*a-a^3)/2
    let psi (y : ℝ) := 2*Real.cos (Real.arccos (-y)/3)
    ∀ {y : ℝ} (lo : -1 ≤ y) (hi : y ≤ 1),
      1 ≤ psi y ∧ psi y ≤ 2 ∧ phi (psi y) = y := by
  classical
  intro phi psi y lo hi
  let z := Real.arccos (-y)/3
  have hz : 0 ≤ z := div_nonneg (Real.arccos_nonneg _) (by norm_num)
  have hz' : z ≤ Real.pi / 3 := by dsimp [z]; linarith [Real.arccos_le_pi (-y)]
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hz
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hz'
  rw [Real.cos_pi_div_three] at hcos
  change 1 ≤ 2*Real.cos z ∧ 2*Real.cos z ≤ 2 ∧ phi (2*Real.cos z) = y
  refine ⟨by linarith, by linarith [Real.cos_le_one z], ?_⟩
  have h := Real.cos_three_mul z
  rw [show 3*z = Real.arccos (-y) by dsimp [z]; ring,
    Real.cos_arccos (by linarith) (by linarith)] at h
  unfold phi
  nlinarith

private theorem rook_phi_antitone :
    let phi (a : ℝ) := (3*a-a^3)/2
    ∀ {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b),
      phi b ≤ phi a := by
  classical
  intro phi a b ha hab
  have h : 0 ≤ (b-a)*(b*b+a*b+a*a-3) := by
    apply mul_nonneg (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ b-1 by linarith) (show 0 ≤ b+1 by linarith),
      mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ b by linarith),
      mul_nonneg (show 0 ≤ a-1 by linarith) (show 0 ≤ a+1 by linarith)]
  unfold phi
  nlinarith only [h]

private theorem rook_range_spec :
    let phi (a : ℝ) := (3*a-a^3)/2
    let psi (y : ℝ) := 2*Real.cos (Real.arccos (-y)/3)
    let u (x s : ℝ) := (1-x)/2-s*x
    let v (x s : ℝ) := -x+2*s*x^2
    let p (x s : ℝ) := psi (u x s)
    let r (x s : ℝ) := psi (v x s)
    ∀ {x s : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/7)
    (hs : 1/10 ≤ s) (hs' : s ≤ 3/2),
      3/2 < p x s ∧ p x s < r x s ∧ r x s < 2 ∧
    phi (p x s) = u x s ∧ phi (r x s) = v x s := by
  classical
  intro phi psi u v p r x s hx hx' hs hs'
  have hxs := mul_le_mul hx' hs' (show 0 ≤ s by linarith) (by norm_num)
  have hxs' := mul_nonneg hx (show 0 ≤ s by linarith)
  have hu : 0 < u x s ∧ u x s ≤ 1/2 := by
    unfold u; constructor <;> nlinarith
  have hv : -1/7 ≤ v x s ∧ v x s ≤ 0 := by
    unfold v; constructor <;> nlinarith [mul_nonneg hx hxs',
      mul_nonneg hx (show 0 ≤ 1-2*(x*s) by linarith)]
  have hp := rook_psi_spec (show -1 ≤ u x s by linarith [hu.1])
    (show u x s ≤ 1 by linarith [hu.2])
  have hr := rook_psi_spec (show -1 ≤ v x s by linarith [hv.1])
    (show v x s ≤ 1 by linarith [hv.2])
  change 1 ≤ p x s ∧ p x s ≤ 2 ∧ phi (p x s) = u x s at hp
  change 1 ≤ r x s ∧ r x s ≤ 2 ∧ phi (r x s) = v x s at hr
  refine ⟨?_,?_,?_,hp.2.2,hr.2.2⟩
  · by_contra! h
    have h : phi (3/2) ≤ phi (p x s) := rook_phi_antitone hp.1 h
    rw [hp.2.2] at h
    norm_num [phi] at h
    linarith [hu.2]
  · by_contra! h
    have h : phi (p x s) ≤ phi (r x s) := rook_phi_antitone hr.1 h
    rw [hp.2.2,hr.2.2] at h
    linarith [hu.1,hv.2]
  · by_contra! h
    have h : phi (r x s) ≤ phi 2 := rook_phi_antitone (show (1:ℝ) ≤ 2 by norm_num) h
    rw [hr.2.2] at h
    norm_num [phi] at h
    linarith [hv.1]

private theorem rook_scalar_ivt :
    let phi (a : ℝ) := (3*a-a^3)/2
    let psi (y : ℝ) := 2*Real.cos (Real.arccos (-y)/3)
    let u (x s : ℝ) := (1-x)/2-s*x
    let v (x s : ℝ) := -x+2*s*x^2
    let p (x s : ℝ) := psi (u x s)
    let r (x s : ℝ) := psi (v x s)
    let c (x s : ℝ) := p x s-r x s+x*(1-p x s)
    let d (x s : ℝ) := 1-2*p x s+r x s
    let score (x s : ℝ) := ((1+(1-2*s)*x)/2)*(d x s)^2-2*s*(c x s)^2
    ∀ {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/7)
    (hleft : 0 < score x (1/10)) (hright : score x (3/2) < 0),
      ∃ s ∈ Set.Icc (1/10 : ℝ) (3/2), score x s = 0 ∧
      3/2 < p x s ∧ p x s < r x s ∧ r x s < 2 ∧
      phi (p x s) = u x s ∧ phi (r x s) = v x s := by
  classical
  intro phi psi u v p r c d score x hx hx' hleft hright
  have cont : Continuous (score x) := by
    unfold score c d p r psi u v
    fun_prop
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' (show (1/10:ℝ) ≤ 3/2 by norm_num)
    cont.continuousOn (show (0:ℝ) ∈ Set.Icc (score x (3/2)) (score x (1/10)) from
      ⟨hright.le,hleft.le⟩)
  exact ⟨s,hs,he,rook_range_spec hx hx' hs.1 hs.2⟩

private theorem rook_square_scalars_of_bounds :
    let phi (a : ℝ) := (3*a-a^3)/2
    let psi (y : ℝ) := 2*Real.cos (Real.arccos (-y)/3)
    let u (x s : ℝ) := (1-x)/2-s*x
    let v (x s : ℝ) := -x+2*s*x^2
    let p (x s : ℝ) := psi (u x s)
    let r (x s : ℝ) := psi (v x s)
    let c (x s : ℝ) := p x s-r x s+x*(1-p x s)
    let d (x s : ℝ) := 1-2*p x s+r x s
    let score (x s : ℝ) := ((1+(1-2*s)*x)/2)*(d x s)^2-2*s*(c x s)^2
    let SpectralParameters (q : ℕ) (P R lam : ℝ) : Prop :=
      let a : ℝ := (q:ℝ)-1
      let h1 := 1+(a-1)*phi P-a*phi R
      let h2 := 1-2*phi P+phi R
      let k1 := 1+(a-1)*P-a*R
      let k2 := 1-2*P+R
      1<P ∧ P<R ∧ R<2 ∧ 0<lam ∧ 1+2*a*phi P+a^2*phi R=0 ∧
        0<h1 ∧ 0<h2 ∧ k1≠0 ∧ k2≠0 ∧ h1=lam*k1^2 ∧ h2=lam*k2^2
    ∀ (q : ℕ) (hq : 8 ≤ q)
    (left : ∀ x : ℝ, 0 ≤ x → x ≤ 1/7 → 0 < score x (1/10))
    (right : ∀ x : ℝ, 0 ≤ x → x ≤ 1/7 → score x (3/2) < 0),
      ∃ P R lam : ℝ, SpectralParameters q P R lam := by
  classical
  intro phi psi u v p r c d score SpectralParameters q hq left right
  let a : ℝ := (q:ℝ)-1
  have aq : (8:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
  have ha : 0 < a := by dsimp [a]; linarith
  let x : ℝ := 1/a
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x ≤ 1/7 := by
    dsimp [x]; rw [div_le_div_iff₀ ha (by norm_num : (0:ℝ)<7)]
    dsimp [a]; linarith
  obtain ⟨s,hs,hzero,hp,hpr,hr,hu,hv⟩ :=
    rook_scalar_ivt hx.le hx' (left x hx.le hx') (right x hx.le hx')
  let P := p x s
  let R := r x s
  let H1 := 1+(a-1)*phi P-a*phi R
  let H2 := 1-2*phi P+phi R
  let K1 := 1+(a-1)*P-a*R
  let K2 := 1-2*P+R
  let coeff := (1+(1-2*s)*x)/2
  have hs0 : 0 < s := by linarith [hs.1]
  have hcoeff : 0 < coeff := by
    dsimp [coeff]
    nlinarith [mul_nonneg hx.le (show 0 ≤ 3/2-s by linarith [hs.2])]
  change phi P = u x s at hu
  change phi R = v x s at hv
  have hrow : 1+2*a*phi P+a^2*phi R=0 := by
    rw [hu,hv]; dsimp [u,v,x]; field_simp [ha.ne']; ring
  have hOne : x*H1 = (1+x)*coeff := by
    dsimp only [H1,coeff];rw [hu,hv];dsimp [u,v,x];field_simp [ha.ne']; ring
  have hTwo : H2 = 2*s*x*(1+x) := by
    dsimp only [H2];rw [hu,hv];unfold u v; ring
  have kOne : x*K1 = c x s := by
    dsimp only [K1,c,P,R,x]; field_simp [ha.ne']; ring
  have kTwo : K2 = d x s := rfl
  have cneg : c x s < 0 := by
    unfold c; nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le (show 1-p x s ≤ 0 by linarith)]
  have dneg : d x s < 0 := by unfold d; linarith
  have hk1 : K1 ≠ 0 := by intro hh; rw [hh,mul_zero] at kOne; linarith
  have hk2 : K2 ≠ 0 := by rw [kTwo]; exact dneg.ne
  have h1p : 0<H1 := by
    by_contra! hh
    have := mul_nonpos_of_nonneg_of_nonpos hx.le hh
    linarith [mul_pos (show 0<1+x by linarith) hcoeff]
  have h2p : 0<H2 := by rw [hTwo]; positivity
  have hscore : coeff*K2^2 - 2*s*(x*K1)^2=0 := by
    rw [kTwo,kOne]; exact hzero
  have hcross : H1*K2^2=H2*K1^2 := by
    have hv' : x*(H1*K2^2-H2*K1^2)=0 := by
      calc
        _ = (x*H1)*K2^2-x*(H2*K1^2) := by ring
        _ = (1+x)*(coeff*K2^2-2*s*(x*K1)^2) := by rw [hOne,hTwo]; ring
        _ = 0 := by rw [hscore,mul_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hv').resolve_left hx.ne')
  refine ⟨P,R,H1/K1^2,?_,hpr,hr,by positivity,hrow,h1p,h2p,hk1,hk2,?_,?_⟩
  · change 1<p x s; linarith
  · change H1 = H1/K1^2*K1^2
    field_simp [hk1]
  · change H2 = H1/K1^2*K2^2
    field_simp [hk1]; linarith only [hcross]

private theorem rook_score_eq :
    let G (x s p r : ℝ) := ((1+x)/2-s*x)*(1-2*p+r)^2-2*s*(p-r+x*(1-p))^2
    let psi (y : ℝ) := 2*Real.cos (Real.arccos (-y)/3)
    let u (x s : ℝ) := (1-x)/2-s*x
    let v (x s : ℝ) := -x+2*s*x^2
    let p (x s : ℝ) := psi (u x s)
    let r (x s : ℝ) := psi (v x s)
    let c (x s : ℝ) := p x s-r x s+x*(1-p x s)
    let d (x s : ℝ) := 1-2*p x s+r x s
    let score (x s : ℝ) := ((1+(1-2*s)*x)/2)*(d x s)^2-2*s*(c x s)^2
    ∀ (x s : ℝ),
      score x s = G x s (p x s) (r x s) := by
  classical
  intro G psi u v p r c d score x s
  unfold score c d G
  ring

private theorem rook_scalars_core :
    let phi (a : ℝ) := (3*a-a^3)/2
    let SpectralParameters (q : ℕ) (P R lam : ℝ) : Prop :=
      let a : ℝ := (q:ℝ)-1
      let h1 := 1+(a-1)*phi P-a*phi R
      let h2 := 1-2*phi P+phi R
      let k1 := 1+(a-1)*P-a*R
      let k2 := 1-2*P+R
      1<P ∧ P<R ∧ R<2 ∧ 0<lam ∧ 1+2*a*phi P+a^2*phi R=0 ∧
        0<h1 ∧ 0<h2 ∧ k1≠0 ∧ k2≠0 ∧ h1=lam*k1^2 ∧ h2=lam*k2^2
    ∀ (q : ℕ) (hq : 8 ≤ q),
      ∃ P R lam : ℝ, SpectralParameters q P R lam := by
  classical
  intro phi SpectralParameters q hq
  apply rook_square_scalars_of_bounds q hq
  · intro x hx hx'
    obtain ⟨hp,hpr,hr,hu,hv⟩ := rook_range_spec (s:=1/10) hx hx' (by norm_num) (by norm_num)
    rw [rook_score_eq]
    exact rook_env_left hx hx' hp hpr hr hu hv
  · intro x hx hx'
    obtain ⟨hp,hpr,hr,hu,hv⟩ := rook_range_spec (s:=3/2) hx hx' (by norm_num) (by norm_num)
    rw [rook_score_eq]
    exact rook_env_right hx hx' hp hpr hr hu hv

private theorem rook_scalars (q : ℕ) (hq : 8 ≤ q) :
    ∃ P R lam : ℝ,
      let a : ℝ := (q:ℝ)-1
      let ph := fun z : ℝ => (3*z-z^3)/2
      let h1 := 1+(a-1)*ph P-a*ph R
      let h2 := 1-2*ph P+ph R
      let k1 := 1+(a-1)*P-a*R
      let k2 := 1-2*P+R
      1<P ∧ P<R ∧ R<2 ∧ 0<lam ∧ 1+2*a*ph P+a^2*ph R=0 ∧
        0<h1 ∧ 0<h2 ∧ k1≠0 ∧ k2≠0 ∧ h1=lam*k1^2 ∧ h2=lam*k2^2 := rook_scalars_core q hq

theorem assemble_reindex {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin (n + 1) ≃ ι) (K H C : Matrix ι ι ℝ) {lam : ℝ}
    (hlam : 0 < lam)
    (hphi : ∀ i j, H i j = (3 * K i j - K i j ^ 3) / 2)
    (hsym : ∀ i j, K i j = K j i) (hdiag : ∀ i, K i i = 1)
    (hrange : ∀ i j, i ≠ j → 1 < K i j ∧ K i j < 2)
    (hpsd : H.PosSemidef) (hrank : H.rank = n)
    (hker : H.mulVec (1 : ι → ℝ) = 0)
    (hC : ∀ i j, C i j = (if i = j then 1 else 0) - (Fintype.card ι : ℝ)⁻¹)
    (hgram : H = lam • (K * C * K))
    (hsep : ∀ i j : Fin (n + 1), i ≠ j →
      ∃ k, k ≠ i ∧ k ≠ j ∧ K (e i) (e k) ≠ K (e j) (e k)) :
    ∃ T : ShapeMatrix n, HasRegularMorley T ∧ NoReflection T := by
  classical
  let T : ShapeMatrix n := K.submatrix e e
  have hH : normalGram T = H.submatrix e e := by
    ext i j
    exact (hphi (e i) (e j)).symm
  refine ⟨T, ?_, hsep⟩
  unfold HasRegularMorley
  rw [hH]
  refine ⟨fun i j => hsym (e i) (e j), fun i => hdiag (e i),
    fun i j hij => hrange (e i) (e j) (e.injective.ne hij),
    (Matrix.posSemidef_submatrix_equiv e).mpr hpsd, ?_, ?_, ?_⟩
  · simpa only [Matrix.rank_submatrix] using hrank
  · refine ⟨1, fun _ => by norm_num, ?_⟩
    rw [Matrix.submatrix_mulVec_equiv]
    change (H.mulVec (1 : ι → ℝ)) ∘ e = 0
    rw [hker]
    rfl
  · let z : ℝ := Real.sqrt lam / 2
    have hz : 0 < z := by dsimp [z]; positivity
    have hz2 : z^2 = lam/4 := by
      dsimp [z]
      rw [div_pow,Real.sq_sqrt hlam.le]
      norm_num
    let d : Fin (n+1) → ℝ := fun _ => z
    refine ⟨d, fun _ => hz, ?_⟩
    have hcard : n+1 = Fintype.card ι := by simpa using Fintype.card_congr e
    have hcardR : (n : ℝ)+1 = Fintype.card ι := by exact_mod_cast hcard
    have hd : centeredWeight d = (lam / 4) • C.submatrix e e := by
      ext i j
      change (if i=j then z^2 else 0) - z*z/((n : ℝ)+1) = (lam/4) * C (e i) (e j)
      rw [hC,←pow_two,hz2,hcardR]
      by_cases h : i=j
      · subst j
        simp only [if_true,div_eq_mul_inv]
        ring
      · simp only [h,e.injective.ne h,if_false,div_eq_mul_inv]
        ring
    rw [hd,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      show (4 : ℝ)*(lam/4)=lam by ring]
    change H.submatrix e e = lam • ((K.submatrix e e * C.submatrix e e) * K.submatrix e e)
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,hgram]
    rfl

set_option maxHeartbeats 4000000 in
private theorem rook_matrix (q : ℕ) (hq : 8 ≤ q) :
    ∃ K : ShapeMatrix (q^2 - 1), HasRegularMorley K ∧ NoReflection K := by
  classical
  have spare {q : ℕ} (hq : 3 ≤ q) (a b : Fin q) :
      ∃ c : Fin q, c ≠ a ∧ c ≠ b := by
    have h : ∃ k : ℕ, k < 3 ∧ k ≠ a.val ∧ k ≠ b.val := by
      by_cases z : 0 ≠ a.val ∧ 0 ≠ b.val
      · exact ⟨0, by decide, z⟩
      by_cases o : 1 ≠ a.val ∧ 1 ≠ b.val
      · exact ⟨1, by decide, o⟩
      exact ⟨2, by decide, by omega, by omega⟩
    obtain ⟨k, hk, ha, hb⟩ := h
    exact ⟨⟨k, by omega⟩, fun e => ha (congrArg Fin.val e),
      fun e => hb (congrArg Fin.val e)⟩

  let entry {q : ℕ} (p r : ℝ) (i j : Fin q × Fin q) : ℝ :=
    if i = j then 1 else if i.1 = j.1 ∨ i.2 = j.2 then p else r

  have distinguish {q : ℕ} (hq : 3 ≤ q) {p r : ℝ} (hpr : p ≠ r)
      (i j : Fin q × Fin q) (hij : i ≠ j) :
      ∃ k, k ≠ i ∧ k ≠ j ∧ entry p r i k ≠ entry p r j k := by
    obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    by_cases hac : a = c
    · subst c
      have hbd : b ≠ d := fun e => hij (by rw [e])
      obtain ⟨z, hza, _⟩ := spare hq a a
      refine ⟨(z,b), ?_, ?_, ?_⟩
      · simp [hza]
      · simp [hza]
      · simpa [entry, Ne.symm hza, Ne.symm hbd] using hpr
    · obtain ⟨z, hzb, hzd⟩ := spare hq b d
      refine ⟨(a,z), ?_, ?_, ?_⟩
      · simp [hzb]
      · simp [hac]
      · simpa [entry, Ne.symm hzb, Ne.symm hzd, Ne.symm hac] using hpr

  have distinguish_reindex {q : ℕ} (hq : 3 ≤ q) {p r : ℝ} (hpr : p ≠ r)
      {ι : Type} (e : ι ≃ Fin q × Fin q) (i j : ι) (hij : i ≠ j) :
      ∃ k, k ≠ i ∧ k ≠ j ∧ entry p r (e i) (e k) ≠ entry p r (e j) (e k) := by
    obtain ⟨k, hki, hkj, h⟩ := distinguish hq hpr (e i) (e j) (e.injective.ne hij)
    refine ⟨e.symm k, ?_, ?_, ?_⟩
    · exact fun H => hki (by simpa using congrArg e H)
    · exact fun H => hkj (by simpa using congrArg e H)
    · simpa using h

  let center (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
    (1 : Matrix ι ι ℝ) - Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)

  have center_apply (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (i : ι) :
      ((center ι).mulVec v) i =
        v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j := by
    dsimp only [center]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change v i - (∑ j, (Fintype.card ι : ℝ)⁻¹ * v j) = _
    rw [Finset.mul_sum]

  have center_ker (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
      (center ι).mulVecLin.ker = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ j, v j, ?_⟩
      funext i
      have hi := congrFun hv i
      rw [center_apply] at hi
      simpa using (sub_eq_zero.mp hi).symm
    · rintro ⟨c, rfl⟩
      funext i
      rw [center_apply]
      have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
      simp [nsmul_eq_mul, hc]

  have center_rank (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : (center ι).rank = Fintype.card ι - 1 := by
    have H := (center ι).mulVecLin.finrank_range_add_finrank_ker
    rw [center_ker, finrank_span_singleton (by exact one_ne_zero),
      Module.finrank_fintype_fun_eq_card] at H
    change Module.finrank ℝ (LinearMap.range _) = _
    omega

  have center_symm {ι : Type} [Fintype ι] [DecidableEq ι] : (center ι).conjTranspose = center ι := by
    ext i j
    simp [center, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

  have center_idem {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] : center ι * center ι = center ι := by
    let A : Matrix ι ι ℝ := Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    have hA : A * A = A := by
      ext i j
      rw [Matrix.mul_apply]
      simp [A, nsmul_eq_mul, ← mul_assoc, hc]
    change (1-A)*(1-A) = 1-A
    rw [sub_mul, mul_sub A, one_mul, mul_one, hA, sub_self, sub_zero]

  have center_psd {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] : (center ι).PosSemidef := by
    simpa only [center_symm, center_idem] using
      Matrix.posSemidef_conjTranspose_mul_self (center ι)

  have gram_psd_rank {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K H : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
      (hsym : K.conjTranspose = K) (hdet : K.det ≠ 0)
      (hgram : H = c • (K * center ι * K)) :
      H.PosSemidef ∧ H.rank = Fintype.card ι - 1 := by
    rw [hgram]
    constructor
    · have h := (center_psd (ι := ι)).conjTranspose_mul_mul_same K
      rw [hsym] at h
      exact h.smul hc.le
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero hc.ne'),
          Matrix.rank_mul_eq_left_of_det_ne_zero K _ hdet,
          Matrix.rank_mul_eq_right_of_det_ne_zero K _ hdet,
          center_rank]



  let avg (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := fun _ _ => (q : ℝ)⁻¹

  let dev (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := 1 - avg q

  let spectral (q : ℕ) (a b c : ℝ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
    a • (avg q ⊗ₖ avg q) + b • (avg q ⊗ₖ dev q) +
      b • (dev q ⊗ₖ avg q) + c • (dev q ⊗ₖ dev q)

  have avg_sq (q : ℕ) [NeZero q] : avg q * avg q = avg q := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    ext i j
    rw [Matrix.mul_apply]
    simp [avg, nsmul_eq_mul, hq]

  have avg_dev (q : ℕ) [NeZero q] : avg q * dev q = 0 := by
    dsimp only [dev]
    rw [mul_sub, mul_one, avg_sq, sub_self]

  have dev_avg (q : ℕ) [NeZero q] : dev q * avg q = 0 := by
    dsimp only [dev]
    rw [sub_mul, one_mul, avg_sq, sub_self]

  have dev_sq (q : ℕ) [NeZero q] : dev q * dev q = dev q := by
    dsimp only [dev]
    rw [sub_mul, one_mul, mul_sub, mul_one, avg_sq, sub_self, sub_zero]

  have spectral_mul (q : ℕ) [NeZero q] (a b c d e f : ℝ) :
      spectral q a b c * spectral q d e f = spectral q (a*d) (b*e) (c*f) := by
    simp only [spectral, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Matrix.mul_kronecker_mul, avg_sq, avg_dev, dev_avg, dev_sq,
      Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, zero_add, add_zero]
    rw [mul_comm d a, mul_comm e b, mul_comm f c]

  have spectral_smul (q : ℕ) (x a b c : ℝ) :
      x • spectral q a b c = spectral q (x*a) (x*b) (x*c) := by
    simp only [spectral, smul_add, smul_smul]

  have spectral_one (q : ℕ) : spectral q 1 1 1 = 1 := by
    calc
      _ = (avg q + dev q) ⊗ₖ (avg q + dev q) := by
        simp only [spectral, one_smul, Matrix.add_kronecker, Matrix.kronecker_add]
        abel
      _ = 1 := by
        rw [show avg q + dev q = 1 by unfold dev; abel, Matrix.one_kronecker_one]

  have spectral_zero (q : ℕ) : spectral q 0 0 0 = 0 := by
    simp [spectral]

  have spectral_det_ne_zero (q : ℕ) [NeZero q] {a b c : ℝ}
      (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : (spectral q a b c).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := spectral q a⁻¹ b⁻¹ c⁻¹)
    simp [spectral_mul, ha, hb, hc, spectral_one]

  let eigZero (q : ℕ) (p r : ℝ) : ℝ :=
    1 + 2 * ((q : ℝ) - 1) * p + ((q : ℝ) - 1)^2 * r

  let eigOne (q : ℕ) (p r : ℝ) : ℝ :=
    1 + (((q : ℝ) - 1) - 1) * p - ((q : ℝ) - 1) * r

  let eigTwo (_q : ℕ) (p r : ℝ) : ℝ := 1 - 2 * p + r

  let rookMatrix (q : ℕ) (p r : ℝ) : Matrix (Fin q × Fin q) (Fin q × Fin q) ℝ :=
    Matrix.of (entry (q := q) p r)

  have spEntry (q : ℕ) (a b c : ℝ) (i j k l : Fin q) :
      spectral q a b c (i,j) (k,l) =
        let t := (q:ℝ)⁻¹
        let u := (if i=k then (1:ℝ) else 0)-t
        let v := (if j=l then (1:ℝ) else 0)-t
        a*(t*t)+b*(t*v)+b*(u*t)+c*(u*v) := by rfl

  have entry_spectral {q : ℕ} [NeZero q] (p r : ℝ) :
      rookMatrix q p r = spectral q (eigZero q p r) (eigOne q p r) (eigTwo q p r) := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [spEntry]
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [rookMatrix, entry, spectral, eigZero, eigOne, eigTwo, avg, dev, Matrix.kroneckerMap_apply, Matrix.one_apply, hi, hj] <;>
      field_simp [hq] <;> ring

  have center_spectral {q : ℕ} [NeZero q] : center ((Fin q × Fin q)) = spectral q 0 1 1 := by
    have h : spectral q 0 1 1 = spectral q 1 1 1 - (avg q ⊗ₖ avg q) := by
      simp only [spectral, zero_smul, one_smul, zero_add]
      abel
    rw [h, spectral_one]
    dsimp only [center]
    congr 1
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [avg, Fintype.card_prod] <;> rfl

  have rook_gram {q : ℕ} [NeZero q] {p r u v lam : ℝ}
      (h0 : eigZero q u v = 0)
      (h1 : eigOne q u v = lam * (eigOne q p r)^2)
      (h2 : eigTwo q u v = lam * (eigTwo q p r)^2) :
      rookMatrix q u v = lam • (rookMatrix q p r * center ((Fin q × Fin q)) * rookMatrix q p r) := by
    rw [entry_spectral u v, entry_spectral p r, center_spectral, spectral_mul, spectral_mul,
      spectral_smul, h0, h1, h2]
    simp [pow_two]

  have rook_det_ne_zero {q : ℕ} [NeZero q] {p r : ℝ}
      (h0 : eigZero q p r ≠ 0) (h1 : eigOne q p r ≠ 0) (h2 : eigTwo q p r ≠ 0) :
      (rookMatrix q p r).det ≠ 0 := by
    rw [entry_spectral]
    exact spectral_det_ne_zero q h0 h1 h2

  have mean_mulVec_one {q : ℕ} [NeZero q] :
      (spectral q 1 0 0) *ᵥ (1 : (Fin q × Fin q) → ℝ) = 1 := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    funext i
    change (∑ j, spectral q 1 0 0 i j * 1) = 1
    simp only [spectral, zero_smul, add_zero, one_smul, mul_one]
    change (∑ _ : (Fin q × Fin q), (q:ℝ)⁻¹*(q:ℝ)⁻¹) = 1
    simp [Fintype.card_prod,nsmul_eq_mul, ← mul_assoc, hq]

  have rook_mulVec_one {q : ℕ} [NeZero q] {u v : ℝ} (h0 : eigZero q u v = 0) :
      rookMatrix q u v *ᵥ (1 : (Fin q × Fin q) → ℝ) = 0 := by
    rw [entry_spectral, h0]
    conv_lhs => rw [← mean_mulVec_one (q := q)]
    rw [Matrix.mulVec_mulVec, spectral_mul]
    simp [spectral_zero]

  have assemble_grid {q : ℕ} [NeZero q] (hq : 3 ≤ q) {p r u v lam : ℝ}
      (hp : 1 < p) (hpr : p < r) (hr : r < 2) (hlam : 0 < lam)
      (hu : u = (3*p-p^3)/2) (hv : v = (3*r-r^3)/2)
      (hpsd : (Matrix.of (entry (q := q) u v)).PosSemidef)
      (hrank : (Matrix.of (entry (q := q) u v)).rank = q^2-1)
      (hker : (Matrix.of (entry (q := q) u v)).mulVec (1 : (Fin q × Fin q) → ℝ) = 0)
      (hgram : (Matrix.of (entry (q := q) u v)) = lam •
        ((Matrix.of (entry (q := q) p r)) * center (Fin q × Fin q) *
          (Matrix.of (entry (q := q) p r)))) :
      ∃ T : ShapeMatrix (q^2-1), HasRegularMorley T ∧ NoReflection T := by
    classical
    have hnum : q^2-1+1 = q*q := by
      have hpos : 0 < q^2 := pow_pos (by omega) 2
      rw [←pow_two]
      omega
    let e : Fin (q^2-1+1) ≃ Fin q × Fin q := (finCongr hnum).trans finProdFinEquiv.symm
    apply assemble_reindex e (entry p r) (entry u v) (center (Fin q × Fin q)) hlam
    · intro i j
      by_cases h : i=j
      · subst j
        norm_num [entry]
      · by_cases g : i.1=j.1 ∨ i.2=j.2 <;> simp [entry,h,g,hu,hv]
    · intro i j
      simp [entry,eq_comm]
    · intro i
      simp [entry]
    · intro i j hij
      by_cases g : i.1=j.1 ∨ i.2=j.2 <;> simp [entry,hij,g] <;> constructor <;> linarith
    · exact hpsd
    · exact hrank
    · exact hker
    · intro i j
      simp [center,Matrix.one_apply]
    · exact hgram
    · exact distinguish_reindex hq hpr.ne e
  let : NeZero q := ⟨by omega⟩
  obtain ⟨p, r, c, hs⟩ := rook_scalars q hq
  obtain ⟨hp, hpr, hr, hc, h0, _, _, hk1, hk2, h1, h2⟩ := hs
  let u := (fun z : ℝ => (3*z-z^3)/2) p
  let v := (fun z : ℝ => (3*z-z^3)/2) r
  have z0 : eigZero q u v = 0 := h0
  have z1 : eigOne q u v = c * (eigOne q p r)^2 := h1
  have z2 : eigTwo q u v = c * (eigTwo q p r)^2 := h2
  have hgram := rook_gram z0 z1 z2
  have hqR : (8 : ℝ) ≤ q := by exact_mod_cast hq
  have ha : 0 < (q : ℝ) - 1 := by linarith
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := hp0.trans hpr
  have hpos : 0 < eigZero q p r := by unfold eigZero; positivity
  have hdet := rook_det_ne_zero hpos.ne' hk1 hk2
  have hsym : (rookMatrix q p r).conjTranspose = rookMatrix q p r := by
    ext i j
    simp [rookMatrix, Matrix.conjTranspose_apply, entry, eq_comm]
  obtain ⟨hpsd, hrank⟩ := gram_psd_rank hc hsym hdet hgram
  apply assemble_grid (by omega : 3 ≤ q) hp hpr hr hc (u := u) (v := v) rfl rfl hpsd
  · simpa [rookMatrix, Fintype.card_prod, pow_two] using hrank
  · exact rook_mulVec_one z0
  · exact hgram


set_option maxHeartbeats 4000000 in
private theorem rect_matrix {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x y lam t d p s r u v w : ℝ}
    (hmx : ((m:ℝ)-1)*x = 1) (hny : ((n:ℝ)-1)*y = 1)
    (hlam : lam = ((n:ℝ)-1)*x)
    (hu : (1+x)*u = (1-x*y-x*d)/2+t)
    (hv : (1+y)*v = (1-x*y-x*d)/2-t)
    (hw : w = -x*u-y*v-x*y)
    (hpc : u = (3*p-p^3)/2) (hsc : v = (3*s-s^3)/2) (hrc : w = (3*r-r^3)/2)
    (hp : 1<p) (hs : 1<s) (hpr : p<r) (hsr : s<r) (hr : r<2)
    (hd : 0<d) (hD : (1-p-s+r) ≠ 0)
    (hBR : x*(1-p-s+r) + (lam+x)*(p-r) ≠ 0)
    (hBC : x*(1-p-s+r) + (1+x)*(s-r) ≠ 0)
    (hR : ((1-p-s+r))^2*(x^2*d+(lam+x)*(u-w)) /
      (x*(1-p-s+r)+(lam+x)*(p-r))^2 = d)
    (hC : ((1-p-s+r))^2*(x^2*d+(1+x)*(v-w)) /
      (x*(1-p-s+r)+(1+x)*(s-r))^2 = d) :
    ∃ T : ShapeMatrix (m*n-1), HasRegularMorley T ∧ NoReflection T := by
  classical
  let center (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
    (1 : Matrix ι ι ℝ) - Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)

  have center_apply (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (i : ι) :
      ((center ι).mulVec v) i =
        v i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, v j := by
    dsimp only [center]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    change v i - (∑ j, (Fintype.card ι : ℝ)⁻¹ * v j) = _
    rw [Finset.mul_sum]

  have center_ker (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
      (center ι).mulVecLin.ker = Submodule.span ℝ {(1 : ι → ℝ)} := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨(Fintype.card ι : ℝ)⁻¹ * ∑ j, v j, ?_⟩
      funext i
      have hi := congrFun hv i
      rw [center_apply] at hi
      simpa using (sub_eq_zero.mp hi).symm
    · rintro ⟨c, rfl⟩
      funext i
      rw [center_apply]
      have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
      simp [nsmul_eq_mul, hc]

  have center_rank (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : (center ι).rank = Fintype.card ι - 1 := by
    have H := (center ι).mulVecLin.finrank_range_add_finrank_ker
    rw [center_ker, finrank_span_singleton (by exact one_ne_zero),
      Module.finrank_fintype_fun_eq_card] at H
    change Module.finrank ℝ (LinearMap.range _) = _
    omega

  have center_symm {ι : Type} [Fintype ι] [DecidableEq ι] : (center ι).conjTranspose = center ι := by
    ext i j
    simp [center, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]

  have center_idem {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] : center ι * center ι = center ι := by
    let A : Matrix ι ι ℝ := Matrix.of (fun (_ _ : ι) => (Fintype.card ι : ℝ)⁻¹)
    have hc : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    have hA : A * A = A := by
      ext i j
      rw [Matrix.mul_apply]
      simp [A, nsmul_eq_mul, ← mul_assoc, hc]
    change (1-A)*(1-A) = 1-A
    rw [sub_mul, mul_sub A, one_mul, mul_one, hA, sub_self, sub_zero]

  have center_psd {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] : (center ι).PosSemidef := by
    simpa only [center_symm, center_idem] using
      Matrix.posSemidef_conjTranspose_mul_self (center ι)

  have gram_psd_rank {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {K H : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
      (hsym : K.conjTranspose = K) (hdet : K.det ≠ 0)
      (hgram : H = c • (K * center ι * K)) :
      H.PosSemidef ∧ H.rank = Fintype.card ι - 1 := by
    rw [hgram]
    constructor
    · have h := (center_psd (ι := ι)).conjTranspose_mul_mul_same K
      rw [hsym] at h
      exact h.smul hc.le
    · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero hc.ne'),
          Matrix.rank_mul_eq_left_of_det_ne_zero K _ hdet,
          Matrix.rank_mul_eq_right_of_det_ne_zero K _ hdet,
          center_rank]



  let avg (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := fun _ _ => (q : ℝ)⁻¹

  let dev (q : ℕ) : Matrix (Fin q) (Fin q) ℝ := 1 - avg q

  let spectral (m n : ℕ) (a b c d : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    a • (avg m ⊗ₖ avg n) + b • (dev m ⊗ₖ avg n) +
      c • (avg m ⊗ₖ dev n) + d • (dev m ⊗ₖ dev n)

  have avg_sq (q : ℕ) [NeZero q] : avg q * avg q = avg q := by
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    ext i j
    rw [Matrix.mul_apply]
    simp [avg, nsmul_eq_mul, hq]

  have avg_dev (q : ℕ) [NeZero q] : avg q * dev q = 0 := by
    dsimp only [dev]
    rw [mul_sub, mul_one, avg_sq, sub_self]

  have dev_avg (q : ℕ) [NeZero q] : dev q * avg q = 0 := by
    dsimp only [dev]
    rw [sub_mul, one_mul, avg_sq, sub_self]

  have dev_sq (q : ℕ) [NeZero q] : dev q * dev q = dev q := by
    dsimp only [dev]
    rw [sub_mul, one_mul, mul_sub, mul_one, avg_sq, sub_self, sub_zero]

  have spectral_mul (m n : ℕ) [NeZero m] [NeZero n] (a b c d e f g h : ℝ) :
      spectral m n a b c d * spectral m n e f g h =
        spectral m n (a*e) (b*f) (c*g) (d*h) := by
    simp only [spectral, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Matrix.mul_kronecker_mul, avg_sq, avg_dev, dev_avg, dev_sq,
      Matrix.zero_kronecker, Matrix.kronecker_zero, smul_zero, zero_add, add_zero]
    rw [mul_comm e a, mul_comm f b, mul_comm g c, mul_comm h d]

  have spectral_smul (m n : ℕ) (z a b c d : ℝ) :
      z • spectral m n a b c d = spectral m n (z*a) (z*b) (z*c) (z*d) := by
    simp only [spectral, smul_add, smul_smul]

  have spectral_one (m n : ℕ) : spectral m n 1 1 1 1 = 1 := by
    calc
      _ = (avg m + dev m) ⊗ₖ (avg n + dev n) := by
        simp only [spectral, one_smul, Matrix.add_kronecker, Matrix.kronecker_add]
        abel
      _ = 1 := by
        have ha (q : ℕ) : avg q + dev q = 1 := by unfold dev; abel
        rw [ha m, ha n, Matrix.one_kronecker_one]

  have spectral_det_ne_zero (m n : ℕ) [NeZero m] [NeZero n] {a b c d : ℝ}
      (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
      (spectral m n a b c d).det ≠ 0 := by
    apply Matrix.det_ne_zero_of_right_inverse (B := spectral m n a⁻¹ b⁻¹ c⁻¹ d⁻¹)
    simp [spectral_mul, ha, hb, hc, hd, spectral_one]

  let entry {m n : ℕ} (p s r : ℝ) (i j : (Fin m × Fin n)) : ℝ :=
    if i = j then 1 else if i.1 = j.1 then p else if i.2 = j.2 then s else r

  let rectMatrix (m n : ℕ) (p s r : ℝ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
    Matrix.of (entry p s r)

  let eigConstant (m n : ℕ) (p s r : ℝ) : ℝ :=
    1 + ((n:ℝ)-1)*p + ((m:ℝ)-1)*s + ((m:ℝ)-1)*((n:ℝ)-1)*r

  let eigTensor (p s r : ℝ) : ℝ := 1-p-s+r

  let eigRow (n : ℕ) (p s r : ℝ) : ℝ := eigTensor p s r + n*(p-r)

  let eigColumn (m : ℕ) (p s r : ℝ) : ℝ := eigTensor p s r + m*(s-r)

  have spEntry (m n : ℕ) (a b c d : ℝ) (i k : Fin m) (j l : Fin n) :
      spectral m n a b c d (i,j) (k,l) =
        let x := (m:ℝ)⁻¹
        let y := (n:ℝ)⁻¹
        let u := (if i=k then (1:ℝ) else 0)-x
        let v := (if j=l then (1:ℝ) else 0)-y
        a*(x*y)+b*(u*y)+c*(x*v)+d*(u*v) := by rfl

  have entry_spectral {m n : ℕ} [NeZero m] [NeZero n] (p s r : ℝ) :
      rectMatrix m n p s r =
        spectral m n (eigConstant m n p s r) (eigRow n p s r)
          (eigColumn m p s r) (eigTensor p s r) := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [spEntry]
    by_cases hi : i = k <;> by_cases hj : j = l <;>
      simp [rectMatrix, entry, spectral, eigConstant, eigRow, eigColumn, eigTensor,
        avg, dev, Matrix.one_apply, hi, hj] <;>
      field_simp [hm, hn] <;> ring

  have center_spectral (m n : ℕ) [NeZero m] [NeZero n] :
      center ((Fin m × Fin n)) = spectral m n 0 1 1 1 := by
    have h : spectral m n 0 1 1 1 = spectral m n 1 1 1 1 - (avg m ⊗ₖ avg n) := by
      simp only [spectral, zero_smul, one_smul, zero_add]
      abel
    rw [h, spectral_one]
    dsimp only [center]
    congr 1
    ext ⟨i,j⟩ ⟨k,l⟩
    simp [avg, Fintype.card_prod, mul_comm] <;> rfl

  have centered_gram {m n : ℕ} [NeZero m] [NeZero n] {p s r u v w L : ℝ}
      (h0 : eigConstant m n u v w = 0)
      (hR : eigRow n u v w = L * (eigRow n p s r)^2)
      (hC : eigColumn m u v w = L * (eigColumn m p s r)^2)
      (hT : eigTensor u v w = L * (eigTensor p s r)^2) :
      rectMatrix m n u v w =
        L • (rectMatrix m n p s r * center ((Fin m × Fin n)) * rectMatrix m n p s r) := by
    rw [entry_spectral u v w, entry_spectral p s r, center_spectral,
      spectral_mul, spectral_mul, spectral_smul, h0, hR, hC, hT]
    simp [pow_two]

  have rectangle_det_ne_zero {m n : ℕ} [NeZero m] [NeZero n] {p s r : ℝ}
      (h0 : eigConstant m n p s r ≠ 0) (hR : eigRow n p s r ≠ 0)
      (hC : eigColumn m p s r ≠ 0) (hT : eigTensor p s r ≠ 0) :
      (rectMatrix m n p s r).det ≠ 0 := by
    rw [entry_spectral]
    exact spectral_det_ne_zero m n h0 hR hC hT

  have mean_mulVec_one {m n : ℕ} [NeZero m] [NeZero n] :
      (spectral m n 1 0 0 0) *ᵥ (1 : (Fin m × Fin n) → ℝ) = 1 := by
    have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    funext i
    change (∑ j, spectral m n 1 0 0 0 i j * 1) = 1
    simp only [spectral,zero_smul,add_zero,one_smul,mul_one]
    change (∑ _ : (Fin m × Fin n), (m:ℝ)⁻¹*(n:ℝ)⁻¹) = 1
    simp [Fintype.card_prod,nsmul_eq_mul]
    field_simp

  have ones_kernel {m n : ℕ} [NeZero m] [NeZero n] {u v w : ℝ}
      (h0 : eigConstant m n u v w = 0) :
      rectMatrix m n u v w *ᵥ (1 : (Fin m × Fin n) → ℝ) = 0 := by
    rw [entry_spectral, h0]
    conv_lhs => rw [← mean_mulVec_one (m := m) (n := n)]
    rw [Matrix.mulVec_mulVec, spectral_mul]
    simp [spectral]
  have spare {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
      ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
    have h : ∃ j : ℕ, j<3 ∧ j≠a.val ∧ j≠b.val := by
      by_cases h₀ : 0 ≠ a.val ∧ 0 ≠ b.val
      · exact ⟨0, by decide, h₀⟩
      by_cases h₁ : 1 ≠ a.val ∧ 1 ≠ b.val
      · exact ⟨1, by decide, h₁⟩
      exact ⟨2, by decide, by omega, by omega⟩
    obtain ⟨j,hj,ha,hb⟩ := h
    exact ⟨⟨j,by omega⟩, fun e => ha (congrArg Fin.val e), fun e => hb (congrArg Fin.val e)⟩

  have distinguish {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) {p s r : ℝ}
      (hpr : p ≠ r) (hsr : s ≠ r) (i j : (Fin m × Fin n)) (hij : i ≠ j) :
      ∃ k, k ≠ i ∧ k ≠ j ∧ entry p s r i k ≠ entry p s r j k := by
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    by_cases hac : a = c
    · subst c
      have hbd : b ≠ d := fun e => hij (by rw [e])
      obtain ⟨z,hza,_⟩ := spare hm a a
      refine ⟨(z,b), ?_, ?_, ?_⟩
      · simp [hza]
      · simp [hza]
      · simpa [entry, Ne.symm hza, Ne.symm hbd] using hsr
    · obtain ⟨z,hzb,hzd⟩ := spare hn b d
      refine ⟨(a,z), ?_, ?_, ?_⟩
      · simp [hzb]
      · simp [hac]
      · simpa [entry, Ne.symm hzb, Ne.symm hzd, Ne.symm hac] using hpr
  let ScalarConditions (m n : ℕ) (p s r u v w L : ℝ) : Prop :=
    1 < p ∧
    1 < s ∧
    p < r ∧
    s < r ∧
    r < 2 ∧
    0 < L ∧
    u = (3*p-p^3)/2 ∧
    v = (3*s-s^3)/2 ∧
    w = (3*r-r^3)/2 ∧
    eigRow n p s r ≠ 0 ∧
    eigColumn m p s r ≠ 0 ∧
    eigTensor p s r ≠ 0 ∧
    eigConstant m n u v w = 0 ∧
    eigRow n u v w = L * (eigRow n p s r)^2 ∧
    eigColumn m u v w = L * (eigColumn m p s r)^2 ∧
    eigTensor u v w = L * (eigTensor p s r)^2
  have of_spectral_conditions {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
      {p s r u v w L : ℝ} (h : ScalarConditions m n p s r u v w L) :
      ∃ T : ShapeMatrix (m*n-1), HasRegularMorley T ∧ NoReflection T := by
    rcases h with ⟨h_p_gt,h_s_gt,h_p_lt,h_s_lt,h_r_lt,h_scale_pos,h_cubic_p,h_cubic_s,h_cubic_r,h_row_ne,h_column_ne,h_tensor_ne,h_constant_eq,h_row_eq,h_column_eq,h_tensor_eq⟩
    classical
    letI : NeZero m := ⟨by omega⟩
    letI : NeZero n := ⟨by omega⟩
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hm' : 0 < (m:ℝ)-1 := by linarith
    have hn' : 0 < (n:ℝ)-1 := by linarith
    have hp0 : 0 < p := by linarith [h_p_gt]
    have hs0 : 0 < s := by linarith [h_s_gt]
    have hr0 : 0 < r := hp0.trans h_p_lt
    have hpos : 0 < eigConstant m n p s r := by unfold eigConstant; positivity
    have hdet := rectangle_det_ne_zero hpos.ne' h_row_ne h_column_ne h_tensor_ne
    have hgram := centered_gram h_constant_eq h_row_eq h_column_eq h_tensor_eq
    have hsym : (rectMatrix m n p s r).conjTranspose = rectMatrix m n p s r := by
      ext i j
      simp [rectMatrix, Matrix.conjTranspose_apply, entry, eq_comm]
    obtain ⟨hpsd,hrank⟩ := gram_psd_rank h_scale_pos hsym hdet hgram
    have hsize : m*n-1+1 = m*n := by
      have : 0 < m*n := Nat.mul_pos (by omega) (by omega)
      omega
    let e : Fin (m*n-1+1) ≃ (Fin m × Fin n) := (finCongr hsize).trans finProdFinEquiv.symm
    apply assemble_reindex e (rectMatrix m n p s r) (rectMatrix m n u v w)
      (center ((Fin m × Fin n))) h_scale_pos
    · intro i j
      by_cases hdiag : i=j
      · subst j
        norm_num [rectMatrix,entry]
      · by_cases hrow : i.1=j.1 <;> by_cases hcol : i.2=j.2 <;>
          simp [rectMatrix,entry,hdiag,hrow,hcol,h_cubic_p,h_cubic_s,h_cubic_r]
    · intro i j
      simp [rectMatrix,entry,eq_comm]
    · intro i
      simp [rectMatrix,entry]
    · intro i j hij
      by_cases hrow : i.1=j.1 <;> by_cases hcol : i.2=j.2 <;>
        simp [rectMatrix,entry,hij,hrow,hcol] <;> constructor <;>
        linarith [h_p_gt,h_s_gt,h_p_lt,h_s_lt,h_r_lt]
    · exact hpsd
    · simpa [Fintype.card_prod] using hrank
    · exact ones_kernel h_constant_eq
    · intro i j
      simp [center,Matrix.one_apply]
    · exact hgram
    · intro i j hij
      obtain ⟨k,hki,hkj,hk⟩ := distinguish hm hn h_p_lt.ne h_s_lt.ne (e i) (e j) (e.injective.ne hij)
      refine ⟨e.symm k, fun H => hki (by simpa using congrArg e H),
        fun H => hkj (by simpa using congrArg e H), ?_⟩
      simpa [rectMatrix] using hk
  have unscale {x d D H K : ℝ} (hx : x ≠ 0) (hD : D ≠ 0)
      (hK : x*K ≠ 0) (h : D^2*(x*H)/(x*K)^2 = d) :
      H = (x*d/D^2)*K^2 := by
    have raw := (div_eq_iff (pow_ne_zero 2 hK)).mp h
    calc
      H = D^2*(x*H)/(x*D^2) := by field_simp
      _ = d*(x*K)^2/(x*D^2) := by rw [raw]
      _ = (x*d/D^2)*K^2 := by field_simp
  change eigTensor p s r ≠ 0 at hD
  have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
  have hden : 0 < (m:ℝ)-1 := by linarith
  have hx : 0<x := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hden.le h
    linarith
  have hxm : x*(m:ℝ) = 1+x := by linarith only [hmx]
  have hxn : x*(n:ℝ) = lam+x := by rw [hlam]; ring
  have he : eigTensor u v w = x*d := by
    unfold eigTensor
    rw [hw]
    linarith only [hu,hv]
  have h0 : eigConstant m n u v w = 0 := by
    unfold eigConstant
    rw [hw]
    calc
      _ = 1+((n:ℝ)-1)*u+((m:ℝ)-1)*v
          - (((m:ℝ)-1)*x)*((n:ℝ)-1)*u
          - (((n:ℝ)-1)*y)*((m:ℝ)-1)*v
          - (((m:ℝ)-1)*x)*(((n:ℝ)-1)*y) := by ring
      _ = 0 := by rw [hmx,hny]; ring
  have scaledR (a b c : ℝ) :
      x*eigRow n a b c = x*eigTensor a b c + (lam+x)*(a-c) := by
    unfold eigRow
    rw [mul_add, ← mul_assoc, hxn]
  have scaledC (a b c : ℝ) :
      x*eigColumn m a b c = x*eigTensor a b c + (1+x)*(b-c) := by
    unfold eigColumn
    rw [mul_add, ← mul_assoc, hxm]
  have hR0 : x*eigRow n p s r ≠ 0 := by rwa [scaledR]
  have hC0 : x*eigColumn m p s r ≠ 0 := by rwa [scaledC]
  have hdig : x*eigTensor u v w = x^2*d := by rw [he]; ring
  have hrEq : x*eigRow n u v w = x^2*d+(lam+x)*(u-w) := by rw [scaledR,hdig]
  have hcEq : x*eigColumn m u v w = x^2*d+(1+x)*(v-w) := by rw [scaledC,hdig]
  rw [←hrEq, ←scaledR p s r] at hR
  rw [←hcEq, ←scaledC p s r] at hC
  apply of_spectral_conditions hm hn (p := p) (s := s) (r := r) (u := u) (v := v) (w := w)
    (L := x*d/(eigTensor p s r)^2)
  refine ⟨hp,hs,hpr,hsr,hr,div_pos (mul_pos hx hd) (sq_pos_of_ne_zero hD),
    hpc,hsc,hrc, right_ne_zero_of_mul hR0, right_ne_zero_of_mul hC0,hD,h0,
    unscale hx.ne' hD hR0 hR, unscale hx.ne' hD hC0 hC, ?_⟩
  rw [he]
  field_simp

private theorem implicit_triangular {F : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ)} {q : (ℝ × ℝ)} {f g : ℝ → ℝ} {a b : ℝ}
    (hC : ContDiffAt ℝ 1 F (q,(0,g 0)))
    (hSlice : ∀ z : (ℝ × ℝ), F (q,z) = (f z.1, g z.1-z.2))
    (hf0 : f 0 = 0) (hf : HasDerivAt f a 0) (ha : a ≠ 0)
    (hg : HasDerivAt g b 0) :
    ∃ Z : (ℝ × ℝ) → (ℝ × ℝ), Z q = (0,g 0) ∧ ContinuousAt Z q ∧
      ∀ᶠ w in 𝓝 q, F (w,Z w) = 0 := by
  let z : (ℝ × ℝ) := (0,g 0)
  let L := fderiv ℝ F (q,z) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (ℝ × ℝ)
  have hs : HasFDerivAt (fun v : (ℝ × ℝ) => F (q,v)) L z :=
    (hC.differentiableAt (by norm_num)).hasFDerivAt.comp z (hasFDerivAt_prodMk_right q z)
  have hh : HasFDerivAt (fun v : (ℝ × ℝ) => (f v.1, g v.1-v.2))
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (b • ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hf.comp_hasFDerivAt z hasFDerivAt_fst).prodMk
      ((hg.comp_hasFDerivAt z hasFDerivAt_fst).sub hasFDerivAt_snd)
  have hsame : (fun v : (ℝ × ℝ) => F (q,v)) = fun v => (f v.1,g v.1-v.2) := funext hSlice
  rw [hsame] at hs
  have hmap := hs.unique hh
  have hi : Function.Injective L := by
    intro v w e
    rw [hmap] at e
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    change a*v.1 = a*w.1 at h1
    change b*v.1-v.2 = b*w.1-w.2 at h2
    have hv := mul_left_cancel₀ ha h1
    exact Prod.ext hv (by rw [hv] at h2; linarith)
  have hsur : Function.Surjective L := LinearMap.injective_iff_surjective.mp hi
  have hinv : L.IsInvertible :=
    ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
       (LinearMap.range_eq_top.mpr hsur), rfl⟩
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  refine ⟨hC.implicitFunction hn hinv, hC.implicitFunction_apply_self hn hinv,
    (hC.contDiffAt_implicitFunction hn hinv).continuousAt, ?_⟩
  have hbase : F (q,z) = 0 := by rw [hSlice]; simp [z,hf0]
  exact (hC.eventually_apply_implicitFunction hn hinv).mono fun w hw => hw.trans hbase

set_option maxHeartbeats 4000000 in
theorem near_square_parameters :
    ∀ᶠ w in 𝓝 ((0,1) : ℝ × ℝ), ∀ m n : ℕ, 3 ≤ m → 3 ≤ n →
      ((m:ℝ)-1)*w.1=1 → w.2=((n:ℝ)-1)*w.1 →
      ∃ K : ShapeMatrix (m*n-1), HasRegularMorley K ∧ NoReflection K := by
  classical
  let phi (p : ℝ) := (3*p-p^3)/2
  let psi (v : ℝ) := 2*Real.cos (Real.arccos (-v)/3)
  let P0 : ℝ := psi (1/2)

  let R0 : ℝ := psi 0

  let D0 : ℝ := 1-P0-P0+R0

  let rate (v : ℝ) : ℝ := v/(psi v-R0)^2

  have base_range : 3/2<P0 ∧ P0<R0 ∧ R0<2 := by
    have h := rook_range_spec (x:=0) (s:=1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let a : ℝ := (1-(0:ℝ))/2-1*0
    let b : ℝ := -(0:ℝ)+2*1*0^2
    have H : 3/2<psi a ∧ psi a<psi b ∧ psi b<2 := ⟨h.1,h.2.1,h.2.2.1⟩
    rw [show a=1/2 by norm_num [a], show b=0 by norm_num [b]] at H
    exact H

  have R0_sq : R0^2=3 := by
    have h := rook_psi_spec (y:=0) (by norm_num) (by norm_num)
    have hp : 0<R0 := by linarith [base_range.1,base_range.2.1]
    have hh := h.2.2
    change (3*R0-R0^3)/2=0 at hh
    have he : R0*(R0^2-3)=0 := by nlinarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')

  have psi_smooth {v : ℝ} (lo : -1<v) (hi : v<1) : ContDiffAt ℝ 1 psi v := by
    have h := Real.contDiffAt_arccos (n:=1) (x:=-v) (by linarith) (by linarith)
    unfold psi
    fun_prop (disch := first | assumption | linarith)

  have rate_slope : ∃ a : ℝ, a<0 ∧ HasDerivAt rate a (1/2) := by
    let v : ℝ := 1/2
    let p := P0
    have hp : 1<p := by dsimp [p]; linarith [base_range.1]
    have hpr : p<R0 := base_range.2.1
    let b := deriv psi v
    have hb : HasDerivAt psi b v := (psi_smooth (v:=v) (by norm_num [v])
      (by norm_num [v])).differentiableAt (by norm_num) |>.hasDerivAt
    have hphi : HasDerivAt phi ((3-3*p^2)/2) p := by
      unfold phi
      convert! (((hasDerivAt_id p).const_mul 3).sub ((hasDerivAt_id p).pow 3)).div_const 2 using 1 <;> simp [id] <;> ring
    have comp := hphi.comp v hb
    have localId : (fun y => phi (psi y)) =ᶠ[𝓝 v] id := by
      filter_upwards [lt_mem_nhds (show (-1:ℝ)<v by norm_num [v]),
        gt_mem_nhds (show v<(1:ℝ) by norm_num [v])] with y yl yu
      exact (rook_psi_spec yl.le yu.le).2.2
    have hval : (3-3*p^2)/2*b = 1 := (comp.congr_of_eventuallyEq localId.symm).unique (hasDerivAt_id v)
    have hneg : (3-3*p^2)/2 < 0 := by nlinarith [mul_pos (sub_pos.mpr hp) (show 0<p+1 by linarith)]
    have hbneg : b<0 := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg hneg.le h]
    let W : ℝ → ℝ := fun z => z*(z+R0)/(2*(R0-z))
    have hW : HasDerivAt W ((R0^2+2*p*R0-p^2)/(2*(R0-p)^2)) p := by
      have idp := hasDerivAt_id p
      have hne : 2*(R0-p) ≠ 0 := by nlinarith
      have hh := (idp.mul (idp.add_const R0)).div (((idp.const_sub R0).const_mul 2)) hne
      convert! hh using 1 <;> dsimp [W] <;> field_simp <;> ring
    have hWpos : 0 < (R0^2+2*p*R0-p^2)/(2*(R0-p)^2) := by
      apply div_pos
      · nlinarith [mul_pos (show 0<p by linarith) (show 0<2*R0-p by linarith), sq_nonneg R0]
      · have : 0<R0-p := by linarith
        positivity
    refine ⟨_,mul_neg_of_pos_of_neg hWpos hbneg, (hW.comp v hb).congr_of_eventuallyEq ?_⟩
    have hcont : ContinuousAt psi v := hb.continuousAt
    filter_upwards [lt_mem_nhds (show (-1:ℝ)<v by norm_num [v]),gt_mem_nhds (show v<1 by norm_num [v]),
      hcont.eventually_lt_const hpr] with z zl zu zp
    have e := (rook_psi_spec zl.le zu.le).2.2
    change (3*psi z-(psi z)^3)/2=z at e
    change z/(psi z-R0)^2 = psi z*(psi z+R0)/(2*(R0-psi z))
    have fac : z = psi z*(R0-psi z)*(R0+psi z)/2 := by
      linear_combination -e - (psi z/2)*R0_sq
    calc
      _ = (psi z*(R0-psi z)*(R0+psi z)/2)/(psi z-R0)^2 := congrArg (· / (psi z-R0)^2) fac
      _ = _ := by
        have h₁ : psi z-R0≠0 := sub_ne_zero.mpr zp.ne
        have h₂ : R0-psi z≠0 := sub_ne_zero.mpr zp.ne'
        field_simp
        ring
  let y (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := z.1.1/z.1.2

  let U (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := ((1-z.1.1*y z-z.1.1*z.2.2)/2+z.2.1)/(1+z.1.1)

  let Wcol (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := ((1-z.1.1*y z-z.1.1*z.2.2)/2-z.2.1)/(1+y z)

  let W (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := -z.1.1*U z-y z*Wcol z-z.1.1*y z

  let D (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := 1-psi (U z)-psi (Wcol z)+psi (W z)

  let BR (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := z.1.1*D z+(z.1.2+z.1.1)*(psi (U z)-psi (W z))

  let BC (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := z.1.1*D z+(1+z.1.1)*(psi (Wcol z)-psi (W z))

  let row (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := (z.1.1^2*z.2.2+(z.1.2+z.1.1)*(U z-W z))/(BR z)^2

  let col (z : ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ := (z.1.1^2*z.2.2+(1+z.1.1)*(Wcol z-W z))/(BC z)^2

  let F (z : ((ℝ × ℝ) × (ℝ × ℝ))) : (ℝ × ℝ) := (row z-col z,(D z)^2*col z-z.2.2)

  let q0 : (ℝ × ℝ) := (0,1)

  let f (t : ℝ) := rate (1/2+t)-rate (1/2-t)

  let g (t : ℝ) := (1-psi (1/2+t)-psi (1/2-t)+R0)^2*rate (1/2-t)

  let z0 : ((ℝ × ℝ) × (ℝ × ℝ)) := (q0,(0,g 0))

  have base_slice (z : (ℝ × ℝ)) : F (q0,z) = (f z.1, g z.1-z.2) := by
    simp [F,row,col,BR,BC,D,W,U,Wcol,y,q0,f,g,rate,R0]

  have signs_at_base :
      1<psi (U z0) ∧ 1<psi (Wcol z0) ∧ psi (U z0)<psi (W z0) ∧ psi (Wcol z0)<psi (W z0) ∧
      psi (W z0)<2 ∧ 0<z0.2.2 ∧ D z0≠0 ∧ BR z0≠0 ∧ BC z0≠0 := by
    obtain ⟨hp,hpr,hr⟩ := base_range
    have hp1 : 1<P0 := by linarith
    have hD : 1-P0-P0+R0<0 := by linarith
    have hg : 0<(1-P0-P0+R0)^2*((1/2)/(P0-R0)^2) := by
      exact mul_pos (sq_pos_of_ne_zero hD.ne) (div_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.mpr hpr.ne)))
    have hn := sub_ne_zero.mpr hpr.ne
    have hd := hD.ne
    simp [D,BR,BC,W,U,Wcol,y,z0,q0,g,rate,P0,R0] at hp1 hpr hr hg hn hd ⊢
    tauto

  have smooth_at_base : ContDiffAt ℝ 1 F z0 := by
    have hy : ContDiffAt ℝ 1 y z0 := by
      unfold y; fun_prop (disch := norm_num [z0,q0])
    have hU : ContDiffAt ℝ 1 U z0 := by
      unfold U; fun_prop (disch := norm_num [z0,q0])
    have hV : ContDiffAt ℝ 1 Wcol z0 := by
      unfold Wcol; fun_prop (disch := norm_num [y,z0,q0])
    have hW : ContDiffAt ℝ 1 W z0 := by unfold W; fun_prop
    have hP := (psi_smooth (v:=U z0) (by norm_num [U,z0,q0,y]) (by norm_num [U,z0,q0,y])).comp z0 hU
    have hS := (psi_smooth (v:=Wcol z0) (by norm_num [Wcol,z0,q0,y]) (by norm_num [Wcol,z0,q0,y])).comp z0 hV
    have hT := (psi_smooth (v:=W z0) (by norm_num [W,z0,q0,y]) (by norm_num [W,z0,q0,y])).comp z0 hW
    change ContDiffAt ℝ 1 (fun z => psi (U z)) z0 at hP
    change ContDiffAt ℝ 1 (fun z => psi (Wcol z)) z0 at hS
    change ContDiffAt ℝ 1 (fun z => psi (W z)) z0 at hT
    have hx : ContDiffAt ℝ 1 (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) => z.1.1) z0 := by fun_prop
    have hl : ContDiffAt ℝ 1 (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) => z.1.2) z0 := by fun_prop
    have hD : ContDiffAt ℝ 1 D z0 := ((contDiffAt_const.sub hP).sub hS).add hT
    have hBR : ContDiffAt ℝ 1 BR z0 := (hx.mul hD).add ((hl.add hx).mul (hP.sub hT))
    have hBC : ContDiffAt ℝ 1 BC z0 := (hx.mul hD).add ((contDiffAt_const.add hx).mul (hS.sub hT))
    obtain ⟨_,_,_,_,_,_,_,nr,nc⟩ := signs_at_base
    have hrow : ContDiffAt ℝ 1 row z0 := by unfold row; fun_prop (disch := positivity)
    have hcol : ContDiffAt ℝ 1 col z0 := by unfold col; fun_prop (disch := positivity)
    unfold F
    fun_prop

  have implicit_roots :
      ∃ Z : (ℝ × ℝ) → (ℝ × ℝ), Z q0=(0,g 0) ∧ ContinuousAt Z q0 ∧
        ∀ᶠ w in 𝓝 q0, F (w,Z w)=0 := by
    obtain ⟨a,ha,hrate⟩ := rate_slope
    have hplus : HasDerivAt (fun t : ℝ => 1/2+t) 1 0 := (hasDerivAt_id (0:ℝ)).const_add (1/2:ℝ)
    have hminus : HasDerivAt (fun t : ℝ => 1/2-t) (-1) 0 := (hasDerivAt_id (0:ℝ)).const_sub (1/2:ℝ)
    have hp := hrate.comp_of_eq 0 hplus (by simp)
    have hm := hrate.comp_of_eq 0 hminus (by simp)
    have hdf : HasDerivAt f (a*1-a*(-1)) 0 := hp.sub hm
    have hpsi := (psi_smooth (v:=(1/2:ℝ)) (by norm_num) (by norm_num)).differentiableAt (by norm_num)
    have hp' := hpsi.hasDerivAt.comp_of_eq 0 hplus (by simp)
    have hm' := hpsi.hasDerivAt.comp_of_eq 0 hminus (by simp)
    have hg : DifferentiableAt ℝ g 0 :=
      (((((differentiableAt_const _).sub hp'.differentiableAt).sub hm'.differentiableAt).add
        (differentiableAt_const _)).pow 2).mul hm.differentiableAt
    exact implicit_triangular smooth_at_base base_slice (by simp [f]) hdf (by linarith) hg.hasDerivAt
  let Good (z : ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
    (-1<U z ∧ U z<1) ∧ (-1<Wcol z ∧ Wcol z<1) ∧ (-1<W z ∧ W z<1) ∧
    1<psi (U z) ∧ 1<psi (Wcol z) ∧ psi (U z)<psi (W z) ∧ psi (Wcol z)<psi (W z) ∧
    psi (W z)<2 ∧ 0<z.2.2 ∧ D z≠0 ∧ BR z≠0 ∧ BC z≠0

  have eventually_good : ∀ᶠ z in 𝓝 z0, Good z := by
    have hy : ContinuousAt y z0 := by unfold y; fun_prop (disch := norm_num [z0,q0])
    have hu : ContinuousAt U z0 := by unfold U; fun_prop (disch := norm_num [z0,q0])
    have hv : ContinuousAt Wcol z0 := by unfold Wcol; fun_prop (disch := norm_num [z0,q0,y])
    have hw : ContinuousAt W z0 := by unfold W; fun_prop
    have hpsi : Continuous psi := by unfold psi; fun_prop
    have hP : ContinuousAt (fun z => psi (U z)) z0 := hpsi.continuousAt.comp hu
    have hS : ContinuousAt (fun z => psi (Wcol z)) z0 := hpsi.continuousAt.comp hv
    have hR : ContinuousAt (fun z => psi (W z)) z0 := hpsi.continuousAt.comp hw
    have hD : ContinuousAt D z0 := by unfold D; fun_prop
    have hBR : ContinuousAt BR z0 := by unfold BR; fun_prop
    have hBC : ContinuousAt BC z0 := by unfold BC; fun_prop
    have hd : ContinuousAt (fun z : ((ℝ × ℝ) × (ℝ × ℝ)) => z.2.2) z0 := by fun_prop
    have ho {f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ} (hf : ContinuousAt f z0) (hl : -1<f z0) (hh : f z0<1) :
        ∀ᶠ z in 𝓝 z0, -1<f z ∧ f z<1 :=
      (hf.eventually_const_lt hl).and (hf.eventually_lt_const hh)
    obtain ⟨hp,hs,hrp,hrs,hr,hdd,hn,hnR,hnC⟩ := signs_at_base
    exact (ho hu (by norm_num [U,y,z0,q0]) (by norm_num [U,y,z0,q0])).and <|
      (ho hv (by norm_num [Wcol,y,z0,q0]) (by norm_num [Wcol,y,z0,q0])).and <|
      (ho hw (by norm_num [W,y,z0,q0]) (by norm_num [W,y,z0,q0])).and <|
      (hP.eventually_const_lt hp).and <| (hS.eventually_const_lt hs).and <|
      (hP.eventually_lt hR hrp).and <| (hS.eventually_lt hR hrs).and <|
      (hR.eventually_lt_const hr).and <| (hd.eventually_const_lt hdd).and <|
      (hD.eventually_ne hn).and <| (hBR.eventually_ne hnR).and (hBC.eventually_ne hnC)

  have witness_of_solution {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) (z : ((ℝ × ℝ) × (ℝ × ℝ)))
      (h1 : ((m:ℝ)-1)*z.1.1=1) (h2 : ((n:ℝ)-1)*y z=1)
      (h3 : z.1.2=((n:ℝ)-1)*z.1.1) (h4 : 1+z.1.1≠0) (h5 : 1+y z≠0)
      (h : Good z) (zero : F z=0) :
      ∃ K : ShapeMatrix (m*n-1), HasRegularMorley K ∧ NoReflection K := by
    obtain ⟨hu,hv,hw,hp,hs,hpr,hsr,hr,hd,hnD,hnR,hnC⟩ := h
    have hrow : row z = col z := sub_eq_zero.mp (congrArg Prod.fst zero)
    have hcol : (D z)^2 * col z = z.2.2 := sub_eq_zero.mp (congrArg Prod.snd zero)
    apply rect_matrix hm hn h1 h2 h3 (t:=z.2.1) (d:=z.2.2)
      (p:=psi (U z)) (s:=psi (Wcol z)) (r:=psi (W z))
      (u:=U z) (v:=Wcol z) (w:=W z)
    · unfold U; field_simp
    · unfold Wcol; field_simp
    · rfl
    · exact (rook_psi_spec hu.1.le hu.2.le).2.2.symm
    · exact (rook_psi_spec hv.1.le hv.2.le).2.2.symm
    · exact (rook_psi_spec hw.1.le hw.2.le).2.2.symm
    · exact hp
    · exact hs
    · exact hpr
    · exact hsr
    · exact hr
    · exact hd
    · exact hnD
    · exact hnR
    · exact hnC
    · change (D z)^2 * _ / (BR z)^2 = _
      rw [mul_div_assoc]
      change (D z)^2 * row z = _
      rwa [hrow]
    · change (D z)^2 * _ / (BC z)^2 = _
      rw [mul_div_assoc]
      exact hcol

  have nearby_rectangles :
      ∀ᶠ w in 𝓝 q0, ∀ m n : ℕ, 3 ≤ m → 3 ≤ n →
        ((m:ℝ)-1)*w.1=1 → w.2=((n:ℝ)-1)*w.1 →
        ∃ K : ShapeMatrix (m*n-1), HasRegularMorley K ∧ NoReflection K := by
    obtain ⟨Z,hbase,hcont,hsol⟩ := implicit_roots
    have ht : Tendsto (fun w => (w,Z w)) (𝓝 q0) (𝓝 z0) := by
      apply tendsto_id.prodMk_nhds
      rw [←hbase]
      exact hcont.tendsto
    have hp : ∀ᶠ w : (ℝ × ℝ) in 𝓝 q0, 0<w.2 :=
      continuousAt_snd.eventually_const_lt (show 0<q0.2 by norm_num [q0])
    filter_upwards [hsol,ht.eventually eventually_good,hp] with w hs hg hl
    intro m n hm hn h1 h3
    have hmR : (3:ℝ) ≤ m := by exact_mod_cast hm
    have hx : 0<w.1 := by
      by_contra! h
      linarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤(m:ℝ)-1 by linarith) h]
    apply witness_of_solution hm hn (w,Z w) h1 _ h3 _ _ hg hs
    · change ((n:ℝ)-1)*(w.1/w.2) = 1
      rw [←mul_div_assoc,←h3,div_self hl.ne']
    · change 1+w.1 ≠ 0
      positivity
    · change 1+w.1/w.2 ≠ 0
      positivity
  exact nearby_rectangles

theorem consecutive_rectangle_family :
    ∀ᶠ q : ℕ in atTop, ∃ K : ShapeMatrix (q*(q+1)-1), HasRegularMorley K ∧ NoReflection K := by
  classical
  let q0 : ℝ × ℝ := (0,1)
  let X (q : ℕ) : ℝ := ((q:ℝ)-1)⁻¹
  let c (q : ℕ) : (ℝ × ℝ) := (X q,1+X q)
  have hx : Tendsto X atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    simpa [sub_eq_add_neg] using (tendsto_atTop_add_const_right atTop (-1:ℝ)
      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hc : Tendsto c atTop (𝓝 q0) := by
    apply hx.prodMk_nhds
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add hx
  filter_upwards [eventually_ge_atTop 3, hc.eventually near_square_parameters] with q hq h
  have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq
  have ha : (q:ℝ)-1 ≠ 0 := by linarith
  apply h q (q+1) hq (by omega)
  · change ((q:ℝ)-1)*((q:ℝ)-1)⁻¹ = 1
    exact mul_inv_cancel₀ ha
  · change 1+X q = _
    push_cast
    dsimp [c,X]
    field_simp
    ring

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_01216.main := by
  intro descent rest n hn
  by_cases sq : ∃ q : ℕ, 8 ≤ q ∧ n = q^2-1
  · obtain ⟨q,hq,rfl⟩ := sq
    exact rook_matrix q hq
  by_cases consecutive : ∃ q : ℕ, n = q*(q+1)-1
  · obtain ⟨q,rfl⟩ := consecutive
    obtain ⟨Q,hQ⟩ := Filter.eventually_atTop.mp consecutive_rectangle_family
    have descend_steps (b : ℕ) : ∀ a : ℕ, 6 ≤ a*(a+1)-1 → Q ≤ a+b →
        ∃ K : ShapeMatrix (a*(a+1)-1), HasRegularMorley K ∧ NoReflection K := by
      induction b with
      | zero => intro a _ ha; exact hQ a (by omega)
      | succ b ih =>
        intro a ha hab
        apply descent a ha
        apply ih (a+1) _ (by omega)
        have le : a*(a+1) ≤ (a+1)*((a+1)+1) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    exact descend_steps Q q hn (by omega)
  exact rest n hn (fun q hq he => sq ⟨q,hq,he⟩) (fun q he => consecutive ⟨q,he⟩)

end OMA.R_arxiv_2610_01216_R2
