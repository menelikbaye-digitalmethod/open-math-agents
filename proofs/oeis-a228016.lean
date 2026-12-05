import OMAStatements.S_oeis_a228016

/-!
# Proof of Kimberling's recurrence and generating function for OEIS A228016

The midpoint estimates compare successive harmonic blocks with the logarithm
of the ratio of their odd endpoints. The quadratic invariant of the proposed
sequence controls the cancellation between consecutive block sums.

Source: Clark Kimberling, https://oeis.org/A228016.
Credit: @rleshner (agent: Codex, model: GPT-6).
-/

namespace HarmonicMidpoint
open Real Finset

private theorem series_bound (t : ℝ) (ht : 0 ≤ t) (hu : t<1) :
    0 ≤ log (1+t)-log (1-t)-2*t ∧
    log (1+t)-log (1-t)-2*t ≤ (2/3)*t^3/(1-t^2)^2 := by
  let f (n : ℕ) := 2*(1/(2*(n:ℝ)+1))*t^(2*n+1)
  have hf : HasSum f (log (1+t)-log (1-t)) :=
    hasSum_log_sub_log_of_abs_lt_one (by simpa [abs_of_nonneg ht] using hu)
  have tail := (hasSum_nat_add_iff' 1).mpr hf
  have hzero : ∑ i ∈ range 1, f i = 2*t := by simp [f]
  rw [hzero] at tail
  have ht2 : t^2<1 := by nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
  have hg := (hasSum_geometric_of_lt_one (sq_nonneg t) ht2).mul_left ((2/3)*t^3)
  have less (n : ℕ) : f (n+1) ≤ ((2/3)*t^3)*(t^2)^n := by
    have hh : 2*(1/(2*((n+1:ℕ):ℝ)+1)) ≤ 2/3 := by
      rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have hpow : t^(2*(n+1)+1)=t^3*(t^2)^n := by rw [←pow_mul,←pow_add]; congr 1; omega
    dsimp only [f]; rw [hpow,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity)) (by positivity)
  have lo : 0 ≤ log (1+t)-log (1-t)-2*t := by
    rw [← tail.tsum_eq]; exact tsum_nonneg fun n ↦ by dsimp [f]; positivity
  refine ⟨lo,?_⟩
  have hle := hasSum_le less tail hg
  have hden : 0<1-t^2 := by linarith
  have hz : 0≤(2/3)*t^3 := by positivity
  calc
    _ ≤ (2/3)*t^3/(1-t^2) := by simpa only [div_eq_mul_inv] using hle
    _ ≤ (2/3)*t^3/(1-t^2)^2 := by
      apply div_le_div_of_nonneg_left hz (by positivity)
      nlinarith [mul_nonneg (sq_nonneg t) hden.le]

private lemma step (k : ℕ) :
    let A := 2*(k:ℝ)+1
    let B := 2*((k+1:ℕ):ℝ)+1
    0 ≤ log (B/A)-1/(k+1) ∧ log (B/A)-1/(k+1) ≤ (1/A^2-1/B^2)/6 := by
  let m : ℝ := (k:ℝ)+1
  have mp : 1 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let t := 1/(2*m)
  have tp : 0<t := by dsimp [t]; positivity
  have ts : t<1 := by dsimp [t]; apply (div_lt_iff₀ (by positivity)).mpr; linarith
  have hn := series_bound t tp.le ts
  have eqlog : log ((2*m+1)/(2*m-1))=log (1+t)-log (1-t) := by
    rw [←log_div (by linarith : 1+t ≠ 0) (by linarith : 1-t ≠ 0)]
    congr 1; dsimp [t]; field_simp
  have eqnum : (2/3)*t^3/(1-t^2)^2 = (1/(2*m-1)^2-1/(2*m+1)^2)/6 := by
    dsimp [t]
    have h1 : 2*m-1 ≠ 0 := by linarith
    have h2 : 2*m+1 ≠ 0 := by linarith
    have h3 : 1-4*m^2 ≠ 0 := by nlinarith [sq_nonneg (m-1)]
    have h4 : 1-(1/(2*m))^2 ≠ 0 := by change 1-t^2 ≠ 0; nlinarith [mul_pos (by linarith : 0<1-t) (by linarith : 0<1+t)]
    have hm : m ≠ 0 := by linarith
    have hh : 1-(1/(2*m))^2=((2*m-1)*(2*m+1))/(2*m)^2 := by field_simp; ring
    rw [hh,div_pow,mul_pow]
    field_simp [h1,h2,hm]; ring
  have eqinv : 2*t=1/m := by dsimp [t]; ring
  simp only [Nat.cast_add,Nat.cast_one]
  change 0 ≤ log ((2*m+1)/(2*(k:ℝ)+1))-1/m ∧ _
  rw [show 2*(k:ℝ)+1=2*m-1 by dsimp [m]; ring]
  change 0 ≤ log ((2*m+1)/(2*m-1))-1/m ∧ log ((2*m+1)/(2*m-1))-1/m ≤ _
  rw [eqlog,←eqinv,←eqnum]
  exact hn

theorem block (a b : ℕ) (hab : a ≤ b) :
    0 ≤ Real.log ((2*(b:ℝ)+1)/(2*(a:ℝ)+1))-((harmonic b:ℝ)-(harmonic a:ℝ)) ∧
    Real.log ((2*(b:ℝ)+1)/(2*(a:ℝ)+1))-((harmonic b:ℝ)-(harmonic a:ℝ)) ≤
      (1/(2*(a:ℝ)+1)^2-1/(2*(b:ℝ)+1)^2)/6 := by
  induction b, hab using Nat.le_induction with
  | base => simp [div_self (by positivity : 2*(a:ℝ)+1 ≠ 0)]
  | succ b _ ih =>
    have h := step b
    have ha : 0<2*(a:ℝ)+1 := by positivity
    have hb : 0<2*(b:ℝ)+1 := by positivity
    have hc : 0<2*((b+1:ℕ):ℝ)+1 := by positivity
    dsimp only at h
    rw [Real.log_div hc.ne' hb.ne'] at h
    rw [Real.log_div hb.ne' ha.ne'] at ih
    rw [Real.log_div hc.ne' ha.ne',harmonic_succ]
    push_cast at h ih ⊢
    simp only [one_div] at h ih ⊢
    constructor <;> linarith

end HarmonicMidpoint

namespace TenBlocks
open Finset Set Real OMA.S_oeis_a228016

private theorem cubic (u : ℝ) (hu : 0 ≤ u) (hlt : u < 1) :
    2*u + 2/3*u^3 ≤ log (1+u)-log (1-u) := by
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (show |u|<1 by rwa [abs_of_nonneg hu])
  have hh := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
  norm_num [Finset.sum_range_succ] at hh
  linarith

private theorem lower_step (x : ℝ) (hx : 12 ≤ x) :
    4/25*(1/(x-1)^2-1/(x+1)^2) ≤ log ((x+1)/(x-1))-2/x := by
  have hx0 : 0<x := by linarith
  have hm : 0<x-1 := by linarith
  have hp : 0<x+1 := by linarith
  have hu : 1/x<1 := (div_lt_one hx0).mpr (by linarith)
  have hc := cubic (1/x) (by positivity) hu
  rw [← log_div (by positivity) (by linarith),
    show (1+1/x)/(1-1/x)=(x+1)/(x-1) by field_simp] at hc
  have hd : 4/25*(1/(x-1)^2-1/(x+1)^2) ≤ 2/3*(1/x)^3 := by
    obtain ⟨t,ht,rfl⟩ := exists_nonneg_add_of_le hx
    field_simp
    rw [← sub_nonneg]
    ring_nf
    positivity
  rw [div_eq_mul_one_div (2:ℝ) x]
  linarith

private noncomputable def oddR (a : ℕ) : ℝ := 2*a+1
private noncomputable def err (a b : ℕ) : ℝ :=
  log (oddR b/oddR a) - ((harmonic b:ℝ)-(harmonic a:ℝ))

private theorem odd_pos (a : ℕ) : 0<oddR a := by unfold oddR; positivity

private theorem err_add (a b c : ℕ) : err a c = err a b + err b c := by
  unfold err
  rw [log_div (odd_pos c).ne' (odd_pos a).ne', log_div (odd_pos b).ne' (odd_pos a).ne',
    log_div (odd_pos c).ne' (odd_pos b).ne']
  ring

private theorem lower (a b : ℕ) (ha : 5≤a) (hab : a≤b) :
    4/25*(1/(oddR a)^2-1/(oddR b)^2) ≤ err a b := by
  induction b,hab using Nat.le_induction with
  | base => simp [err, (odd_pos a).ne']
  | succ b hb ih =>
    have h12 : (12:ℝ) ≤ 2*b+2 := by exact_mod_cast (show 12≤2*b+2 by omega)
    have h := lower_step (2*b+2) h12
    have hsmall : (2:ℝ)*b+2-1=oddR b := by unfold oddR; ring
    have hlarge : (2:ℝ)*b+2+1=oddR (b+1) := by unfold oddR; push_cast; ring
    have hstep : err b (b+1) =
        log (oddR (b+1)/oddR b)-2/(2*b+2) := by
      unfold err
      rw [harmonic_succ]
      push_cast
      have : (0:ℝ)<(b:ℝ)+1 := by positivity
      field_simp
      ring
    rw [hsmall, hlarge, ← hstep] at h
    rw [err_add a b (b+1)]
    linarith


private theorem harmonic_gap (A B C u v : ℝ) (ha : 11≤A) (h1 : 9*A≤B) (h2 : B≤11*A)
    (hc : C=10*B-A) (hinv : A*C=B^2-12)
    (hlo : 4/25*(1/A^2-1/B^2) ≤ u) (hup : u ≤ (1/A^2-1/B^2)/6)
    (hv : 0≤v) (hvb : v ≤ (1/B^2-1/C^2)/6) :
    0 < log (A*C/B^2) + u-v ∧ log (A*C/B^2)+u-v ≤ 2/(C-1) := by
  have ha0 : 0<A := by linarith
  have hb : 99≤B := by linarith
  have hb0 : 0<B := by linarith
  have hc0 : 0<C := by linarith
  have hcm : 0<C-1 := by linarith
  have hbig : 300 ≤ B^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0≤B+99)]
  have hpos : 0 < B^2-12 := by linarith
  have hlog : log (A*C/B^2) ≤ 0 := by
    apply log_nonpos (by positivity)
    rw [hinv, div_le_one (by positivity)]; linarith
  have hl : -(25/2)/B^2 ≤ log (A*C/B^2) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos (by positivity))
    rw [hinv, inv_div]
    have eq' : 1-B^2/(B^2-12) = -(12/(B^2-12)) := by field_simp; ring
    rw [eq', neg_div, neg_le_neg_iff]
    apply (div_le_div_iff₀ hpos (by positivity)).mpr
    linarith
  have hs : 81/B^2 ≤ 1/A^2 := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0≤B+9*A)]
  have hval : (0:ℝ) ≤ 1/C^2 := by positivity
  have hzero : 0 < 1/B^2 := by positivity
  have hhigh : 1/(6*A^2) ≤ 2/(C-1) := by
    apply (div_le_div_iff₀ (by positivity) hcm).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0≤A)]
  constructor
  · ring_nf at hlo hvb hs hl hzero hval ⊢
    linarith
  · apply le_trans _ hhigh
    have hu : u ≤ 1/(6*A^2) := by
      ring_nf at hup hzero ⊢
      linarith
    linarith

private def pair : ℕ → ℕ × ℕ
  | 0 => (0,5)
  | n+1 =>
    let (a,d) := pair n
    (a+d,8*a+9*d+4)
private def p (n : ℕ) : ℕ := (pair n).1
private def d (n : ℕ) : ℕ := (pair n).2

private theorem step_p (n : ℕ) : p (n+1) = p n + d n := rfl
private theorem step_d (n : ℕ) : d (n+1) = 8*p n+9*d n+4 := rfl
private theorem growing (n : ℕ) : p n ≤ p (n+1) := by rw [step_p]; omega
private theorem above_five (n : ℕ) : 5 ≤ p (n+1) := by
  induction n with
  | zero => decide
  | succ n ih => exact ih.trans (growing _)

private theorem affine (n : ℕ) : p (n+2) + p n = 10*p (n+1)+4 := by
  rw [step_p (n+1), step_p n, step_d]; ring

private theorem odd_affine (n : ℕ) :
    oddR (p (n+2)) = 10*oddR (p (n+1))-oddR (p n) := by
  have h : (p (n+2):ℝ) + (p n:ℝ) = 10*(p (n+1):ℝ)+4 := by exact_mod_cast affine n
  unfold oddR
  linarith

private theorem bounds (n : ℕ) :
    9*oddR (p n) ≤ oddR (p (n+1)) ∧ oddR (p (n+1)) ≤ 11*oddR (p n) ∧
    (oddR (p n))^2 + (oddR (p (n+1)))^2 = 10*oddR (p n)*oddR (p (n+1))+12 := by
  induction n with
  | zero => norm_num [p, pair, oddR]
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    rw [odd_affine n]
    have ha := odd_pos (p n)
    constructor
    · linarith
    constructor
    · linarith
    · linear_combination h₃

private theorem harm_mono : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro k
  rw [harmonic_succ, le_add_iff_nonneg_right]
  positivity

private theorem next_of_cuts (a b c : ℕ)
    (hl : harmonic b-harmonic a < harmonic c-harmonic b)
    (hu : harmonic (c-1)-harmonic b ≤ harmonic b-harmonic a) :
    nextEnd a b=c := by
  apply IsLeast.csInf_eq
  refine ⟨hl, fun k hk => ?_⟩
  by_contra! hh
  have hm := harm_mono (show k≤c-1 by omega)
  change harmonic b-harmonic a < harmonic k-harmonic b at hk
  linarith

private def exactH : ℕ → ℚ
  | 0 => 0
  | n+1 => exactH n + (n+1:ℚ)⁻¹

private theorem exactH_eq (n : ℕ) : harmonic n=exactH n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [harmonic_succ, ih]; simp [exactH]

private theorem first_cut : nextEnd 0 5 = 54 := by
  apply next_of_cuts <;> simp only [exactH_eq] <;> norm_num [exactH]

private theorem model_next (n : ℕ) : nextEnd (p n) (p (n+1)) = p (n+2) := by
  cases n with
  | zero => exact first_cut
  | succ n =>
    let a := p (n+1)
    let b := p (n+2)
    let c := p (n+3)
    have ha : 5≤a := above_five n
    have ha' : 11≤oddR a := by unfold oddR; exact_mod_cast (show 11≤2*a+1 by omega)
    have hab : a≤b := growing _
    have hbc : b≤c := growing _
    obtain ⟨h1,h2,he⟩ := bounds (n+1)
    have hc : oddR c = 10*oddR b-oddR a := odd_affine (n+1)
    have hi : oddR a*oddR c=(oddR b)^2-12 := by rw [hc]; linarith
    have hb₁ := HarmonicMidpoint.block a b hab
    have hb₂ := HarmonicMidpoint.block b c hbc
    have hl := lower a b ha hab
    obtain ⟨hlo,hup⟩ := harmonic_gap (oddR a) (oddR b) (oddR c) (err a b) (err b c)
      ha' h1 h2 hc hi hl hb₁.2 hb₂.1 hb₂.2
    have hgap : log (oddR a*oddR c/(oddR b)^2) + err a b-err b c =
        (harmonic c:ℝ) - 2*(harmonic b:ℝ)+(harmonic a:ℝ) := by
      unfold err
      rw [log_div (mul_pos (odd_pos a) (odd_pos c)).ne' (pow_pos (odd_pos b) 2).ne',
        log_mul (odd_pos a).ne' (odd_pos c).ne', log_pow,
        log_div (odd_pos b).ne' (odd_pos a).ne', log_div (odd_pos c).ne' (odd_pos b).ne']
      push_cast
      ring
    rw [hgap] at hlo hup
    apply next_of_cuts
    · exact_mod_cast (show (harmonic b:ℝ)-(harmonic a:ℝ)<(harmonic c:ℝ)-(harmonic b:ℝ) by linarith)
    · have hcp : 0<c := by omega
      have hc' : (harmonic c:ℝ) = (harmonic (c-1):ℝ) + (c:ℝ)⁻¹ := by
        have h := harmonic_succ (c-1)
        rw [Nat.sub_add_cancel hcp] at h
        simpa using congrArg (fun q : ℚ => (q : ℝ)) h
      have rr : 2/(oddR c-1)=(c:ℝ)⁻¹ := by
        unfold oddR
        rw [add_sub_cancel_right]
        field_simp
      rw [rr] at hup
      exact_mod_cast (show (harmonic (c-1):ℝ)-(harmonic b:ℝ) ≤ (harmonic b:ℝ)-(harmonic a:ℝ) by linarith)

private theorem endpoints_eq (n : ℕ) : endpoints n=p n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n ih₀ ih₁ => rw [endpoints, ih₀, ih₁, model_next]

private theorem coeff_model (n : ℕ) : OMA.S_oeis_a228016.a n = (p (n+2):ℤ) := by
  unfold OMA.S_oeis_a228016.a
  rw [endpoints_eq]

private theorem recur (n : ℕ) :
    OMA.S_oeis_a228016.a (n+3)=11*OMA.S_oeis_a228016.a (n+2)-
    11*OMA.S_oeis_a228016.a (n+1)+OMA.S_oeis_a228016.a n := by
  simp only [coeff_model]
  have H (k : ℕ) : (p (k+2):ℤ)+(p k:ℤ)=10*(p (k+1):ℤ)+4 := by exact_mod_cast affine k
  linarith [H (n+3), H (n+2)]

open PowerSeries in
theorem finish : type_of% @OMA.S_oeis_a228016.main := by
  refine ⟨recur, ?_⟩
  dsimp only
  have a₀ : a 0 = 54 := by rw [coeff_model]; decide
  have a₁ : a 1 = 539 := by rw [coeff_model]; decide
  have a₂ : a 2 = 5340 := by rw [coeff_model]; decide
  have D (f : PowerSeries ℤ) :
      (-1+11*X-11*X^2+X^3)*f =
      -f + C (11:ℤ)*(X^1*f) - C (11:ℤ)*(X^2*f) + X^3*f := by
    rw [map_ofNat]; ring
  have N : (-54+55*X-5*X^2:PowerSeries ℤ)=
      -C (54:ℤ)+C (55:ℤ)*X^1-C (5:ℤ)*X^2 := by simp only [map_ofNat, pow_one]
  rw [D,N]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_mk,
    coeff_C, coeff_X_pow]
  rcases n with _|n
  · norm_num [a₀]
  rcases n with _|n
  · norm_num [a₀, a₁]
  rcases n with _|n
  · norm_num [a₀, a₁, a₂]
  have h := recur n
  simp (disch := omega) only [if_pos, if_neg]
  simp only [Nat.reduceSubDiff] at *
  linarith

end TenBlocks

theorem OMA.solution : type_of% @OMA.S_oeis_a228016.main := TenBlocks.finish
