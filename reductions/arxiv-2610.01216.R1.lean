import OMAStatements.S_arxiv_2610_01216
/-!
Quang Hung Tran, "Morley Simplices in Higher Dimensions", arXiv:2610.01216,
Theorem 2.3, Proposition 3.1 and Sections 9–11, supplies the matrix criterion
and the triangular-graph construction. Here the vertices are pairs in a
square grid. Its three orthogonal eigenspaces give a two-parameter
construction in every dimension q²−1 for q ≥ 8. Infinitely many of these
dimensions lie outside the paper's finite and triangular families.

Peter Master with OpenAI Codex, 29 November 2026.
-/
open Matrix BigOperators OMA.S_arxiv_2610_01216
open scoped Kronecker

namespace OMA.R_arxiv_2610_01216_R1

def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → (n+1).Prime →
    ∃ K : ShapeMatrix n, HasRegularMorley K ∧ NoReflection K

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ¬ (n+1).Prime → (∀ q : ℕ, 8 ≤ q → n ≠ q^2-1) →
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

theorem nontriangular_of_residue {q : ℕ} (hq : q % 5 = 2 ∨ q % 5 = 3) :
    ∀ k : ℕ, 2 * q ^ 2 ≠ k * (k + 1) := by
  have ha : (q : ZMod 5) = 2 ∨ (q : ZMod 5) = 3 := by
    rw [← ZMod.natCast_mod q 5]
    rcases hq with hq | hq <;> rw [hq] <;> norm_num
  have table : ∀ a b : ZMod 5, a = 2 ∨ a = 3 → 2 * a ^ 2 ≠ b * (b + 1) := by decide
  intro k hk
  have he := congrArg (fun n : ℕ => (n : ZMod 5)) hk
  push_cast at he
  exact table _ _ ha he

theorem unbounded_nontriangular :
    ∀ B : ℕ, ∃ q : ℕ, B < q ∧ 8 ≤ q ∧ ∀ k : ℕ, 2 * q ^ 2 ≠ k * (k + 1) := by
  intro B
  refine ⟨5 * (B + 2) + 2, by omega, by omega, nontriangular_of_residue (Or.inl ?_)⟩
  omega

theorem dimension_224 : ∃ K : ShapeMatrix 224, HasRegularMorley K ∧ NoReflection K :=
  rook_matrix 15 (by decide)

end

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_01216.main := by
  classical
  intro hp hc n hn
  by_cases h : ∃ q : ℕ, 8 ≤ q ∧ n = q^2-1
  · obtain ⟨q,hq,rfl⟩ := h
    exact rook_matrix q hq
  · by_cases prime : (n+1).Prime
    · exact hp n hn prime
    · exact hc n hn prime (fun q hq e => h ⟨q,hq,e⟩)

end OMA.R_arxiv_2610_01216_R1
