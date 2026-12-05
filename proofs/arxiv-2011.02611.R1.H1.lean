import OMAReductions.R_arxiv_2011_02611_R1

-- Credit: @JohannesDav

namespace SlowJacobi
def oddDistance (t x : ℤ) : ℤ := |x % (2 * t) - t|

def badCount (t m b r : ℤ) : ℕ :=
  ((2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 +
     8 * m * t - 1) / (8 * m * t)).toNat

theorem bad_iff_lt_badCount (t m b r : ℤ) (N : ℕ) (ht : 0 < t) (hm : 0 < m) :
    2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ N < badCount t m b r := by
  unfold badCount
  rw [Int.lt_toNat]
  have hden : 0 < 8 * m * t := by positivity
  set D := 8 * m * t
  set A := 2 * m * r ^ 2 + t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2
  have hh : 2 * m * (4 * t * (N : ℤ) - r ^ 2) <
      t * (m - 2 * b ^ 2) - oddDistance t (b * r) ^ 2 ↔ (N : ℤ) * D < A := by
    dsimp [D, A]
    constructor <;> intro h <;> linarith only [h]
  rw [hh]
  change _ ↔ _ < (A + D - 1) / D
  conv_rhs => rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hden, add_mul, one_mul]
  omega


end SlowJacobi

namespace SlowJacobiFourier
open Finset ZMod
open scoped ComplexConjugate

private theorem conj_std {n : ℕ} [NeZero n] (x : ZMod n) :
    conj (stdAddChar x) = stdAddChar (-x) := by
  change conj (toCircle x : ℂ) = (toCircle (-x) : ℂ)
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem count_ker {n : ℕ} [NeZero n] (k : ℕ) :
    (univ.filter fun d : ZMod n => (k : ZMod n) * d = 0).card = n.gcd k := by
  classical
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod n) k
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ZMod.card] at h
  rw [← h, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine {toFun := fun x => ⟨x.val,?_⟩, invFun := fun x => ⟨x.val,?_⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl}
  · simpa [AddMonoidHom.mem_ker,nsmul_eq_mul] using x.property
  · have hx : (nsmulAddMonoidHom k) x.val = 0 := x.property
    simpa only [nsmulAddMonoidHom_apply,nsmul_eq_mul] using hx

/-- Weyl differencing and orthogonality bound the complete quadratic Gauss sum. -/
theorem full_gauss_sq (n h : ℕ) [NeZero n] :
    ‖∑ x : ZMod n, stdAddChar ((h : ZMod n) * x^2)‖ ^ 2 ≤
      (n : ℝ) * (n.gcd (2*h) : ℕ) := by
  classical
  let ψ : ZMod n → ℂ := stdAddChar
  let f (x : ZMod n) := ψ ((h : ZMod n)*x^2)
  have inner (d : ZMod n) :
      (∑ y : ZMod n, f (d+y) * conj (f y)) =
      ψ ((h : ZMod n)*d^2) * (if (2*(h : ZMod n))*d=0 then (n:ℂ) else 0) := by
    have oneTerm (y : ZMod n) : f (d+y) * conj (f y) =
        ψ ((h : ZMod n)*d^2) * ψ (y*((2*(h : ZMod n))*d)) := by
      dsimp [f,ψ]
      rw [conj_std,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [oneTerm]
    rw [← Finset.mul_sum]
    congr 1
    simpa [ψ] using AddChar.sum_mulShift ((2*(h : ZMod n))*d) (isPrimitive_stdAddChar n)
  have shift (y : ZMod n) :
      (∑ x : ZMod n, f x * conj (f y)) = ∑ d : ZMod n, f (d+y) * conj (f y) :=
    (Equiv.sum_comp (Equiv.addRight y) (fun x => f x * conj (f y))).symm
  have idsum : (∑ x, f x) * conj (∑ y, f y) =
      ∑ d : ZMod n, ψ ((h : ZMod n)*d^2) *
        (if (2*(h : ZMod n))*d=0 then (n:ℂ) else 0) := by
    rw [map_sum,Finset.mul_sum]
    simp_rw [Finset.sum_mul,shift]
    rw [Finset.sum_comm]
    simp_rw [inner]
  change ‖∑ x, f x‖^2 ≤ _
  have idnorm : ‖∑ x, f x‖^2 = ‖(∑ x, f x) * conj (∑ y, f y)‖ := by
    rw [norm_mul,Complex.norm_conj,pow_two]
  calc
    _ = ‖(∑ x, f x) * conj (∑ y, f y)‖ := idnorm
    _ ≤ ∑ d : ZMod n, ‖ψ ((h : ZMod n)*d^2) *
        (if (2*(h : ZMod n))*d=0 then (n:ℂ) else 0)‖ := by
      rw [idsum]
      exact norm_sum_le _ _
    _ = (n : ℝ) * (n.gcd (2*h) : ℕ) := by
      have oneNorm (d : ZMod n) : ‖ψ ((h : ZMod n)*d^2)‖ = 1 :=
        Circle.norm_coe _
      simp_rw [norm_mul,oneNorm,one_mul]
      simp only [apply_ite norm,Complex.norm_natCast,norm_zero]
      rw [Finset.sum_ite]
      simp only [Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul]
      rw [mul_comm]
      norm_cast
      exact congrArg (n * ·) (count_ker (n:=n) (2*h))

private theorem char_range {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    (∑ x : ZMod n, f x) = ∑ j ∈ range n, f j := by
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv f,
    ← Fin.sum_univ_eq_sum_range (fun j => f (j:ℕ)) n]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    apply ZMod.val_injective
    change j.val = (j.val : ZMod (n+1)).val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]

private theorem quarter {t : ℕ} (ht : 0<t) (f : ℕ → ℂ)
    (hp : ∀ j, f (2*t+j) = f j)
    (hs : ∀ j ≤ 2*t, f (2*t-j) = f j) :
    (∑ j ∈ range (4*t),f j) = 4*(∑ j ∈ Ico 1 t, f j) + 2*(f 0+ f t) := by
  have hdup : (∑ j ∈ range (4*t),f j) = 2 * ∑ j ∈ range (2*t), f j := by
    rw [show 4*t = 2*t+2*t by omega,Finset.sum_range_add]
    simp_rw [hp]
    ring
  rw [hdup]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  have href : (∑ j ∈ range s,f (s+1+(j+1))) = ∑ j ∈ range s,f (j+1) := by
    rw [← sum_range_reflect (fun j => f (j+1)) s]
    apply Finset.sum_congr rfl
    intro j hj
    have hjs := mem_range.mp hj
    have he := hs (s+1+(j+1)) (by omega)
    simpa only [show 2*(s+1)-(s+1+(j+1)) = s-1-j+1 by omega] using he.symm
  rw [Finset.sum_Ico_eq_sum_range,show s.succ-1 = s by omega,
    show 2*s.succ = s.succ+s.succ by omega, Finset.sum_range_add,
    Finset.sum_range_succ' f,Finset.sum_range_succ' (fun j => f (s.succ+j))]
  simp only [Nat.add_zero, Nat.succ_eq_add_one] at *
  rw [href]
  simp_rw [Nat.add_comm 1]
  ring

/-- Bound the one-sided incomplete quadratic sum by reflecting to the full residue system. -/
theorem short_gauss (t h : ℕ) (ht : 0<t) (hh : 0<h) [NeZero (4*t)] :
    ‖∑ r ∈ Ico 1 t, stdAddChar ((h : ZMod (4*t)) * (r:ZMod (4*t))^2)‖ ≤
        Real.sqrt ((t:ℝ)*h/2) + 1 := by
  classical
  let f (j : ℕ) := stdAddChar ((h : ZMod (4*t)) * (j : ZMod (4*t))^2)
  have hz : (4 : ZMod (4*t)) * (t : ZMod (4*t)) = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (ZMod.natCast_self (4*t))
  have hp (j : ℕ) : f (2*t+j) = f j := by
    dsimp [f]
    apply congrArg
    push_cast
    linear_combination (h : ZMod (4*t))*(t+j)*hz
  have hs (j : ℕ) (hj : j ≤ 2*t) : f (2*t-j) = f j := by
    dsimp [f]
    apply congrArg
    rw [Nat.cast_sub hj]
    push_cast
    linear_combination (h : ZMod (4*t))*(t-j)*hz
  let S := ∑ r ∈ Ico 1 t, f r
  let G := ∑ r ∈ range (4*t), f r
  have heq : G = 4*S +2*(f 0+f t) := quarter ht f hp hs
  have hnorm : ‖G‖^2 ≤ (4*t : ℕ) * (Nat.gcd (4*t) (2*h) : ℝ) := by
    have hb := full_gauss_sq (4*t) h
    rw [char_range] at hb
    exact hb
  have hle : Nat.gcd (4*t) (2*h) ≤ 2*h := Nat.gcd_le_right _ (by omega)
  have hnorm' : ‖G‖^2 ≤ 8*(t:ℝ)*h := by
    calc _ ≤ ((4*t : ℕ):ℝ) * ((2*h:ℕ):ℝ) :=
          hnorm.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity))
         _ = _ := by push_cast; ring
  have hrt := Real.sq_sqrt (show 0 ≤ (t:ℝ)*h/2 by positivity)
  have hr : ‖G‖ ≤ 4*Real.sqrt ((t:ℝ)*h/2) := by
    nlinarith [Real.sqrt_nonneg ((t:ℝ)*h/2),norm_nonneg G]
  have hfun (j : ℕ) : ‖f j‖ = 1 := Circle.norm_coe _
  have he : 4*S = G - 2*(f 0+f t) := by rw [heq]; ring
  have htriangle := norm_sub_le G (2*(f 0+f t))
  rw [← he,norm_mul,norm_mul] at htriangle
  norm_num at htriangle
  have hends := norm_add_le (f 0) (f t)
  rw [hfun,hfun] at hends
  change ‖S‖ ≤ _
  linarith

end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real ZMod

theorem short_cos (t h : ℕ) (ht : 0<t) (hh : 0<h) (a : ℝ) :
    |∑ r ∈ Ico 1 t, Real.cos (2*π*h*((r:ℝ)^2/(4*t)-a))| ≤
        Real.sqrt ((t:ℝ)*h/2) + 1 := by
  let _ : NeZero (4*t) := ⟨by omega⟩
  let ψ (r : ℕ) := stdAddChar ((h : ZMod (4*t)) * (r : ZMod (4*t))^2)
  let C := Complex.exp (((-(2*π*h*a) : ℝ) : ℂ)*Complex.I)
  have hc : ‖C‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have he (r : ℕ) : Complex.exp (((2*π*h*((r:ℝ)^2/(4*t)-a):ℝ):ℂ)*Complex.I) = C * ψ r := by
    have hh' : ψ r = Complex.exp (2*(π:ℂ)*Complex.I*((h*r^2:ℕ):ℂ)/(4*t)) := by
      change stdAddChar _ = _
      rw [stdAddChar_apply, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.toCircle_natCast]
      push_cast
      rfl
    rw [hh']
    unfold C
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hre (r : ℕ) : Real.cos (2*π*h*((r:ℝ)^2/(4*t)-a)) = (C*ψ r).re := by
    rw [← he,Complex.exp_ofReal_mul_I_re]
  calc
    _ = |(C*∑ r ∈ Ico 1 t, ψ r).re| := by
      simp_rw [hre]
      rw [mul_sum,Complex.re_sum]
    _ ≤ ‖C*(∑ r ∈ Ico 1 t, ψ r)‖ := Complex.abs_re_le_norm _
    _ = ‖∑ r ∈ Ico 1 t, ψ r‖ := by rw [norm_mul,hc,one_mul]
    _ ≤ _ := short_gauss t h ht hh
end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real Filter Set
open scoped Topology

noncomputable def b₂ (x : ℝ) : ℝ := (Int.fract x)^2 - Int.fract x + 6⁻¹

theorem bernoulli_cos (x : ℝ) :
    HasSum (fun h : ℕ => (1/(h:ℝ)^2) * Real.cos (2*π*h*x)) (π^2*b₂ x) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k:=1) (by decide)
    (x:=Int.fract x) ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  change HasSum _ (_ * bernoulliFun 2 (Int.fract x)) at h
  norm_num [bernoulliFun_two] at h
  have hc (n : ℕ) : Real.cos (2*π*n*Int.fract x) = Real.cos (2*π*n*x) := by
    rw [Int.fract,show 2*π*n*(x-⌊x⌋) = 2*π*n*x-((n:ℤ)*⌊x⌋:ℤ)*(2*π) by push_cast; ring]
    exact Real.cos_sub_int_mul_two_pi _ _
  simp_rw [hc] at h
  convert h using 1
  · ext n
    ring
  · unfold b₂
    ring

theorem b₂_shift_minorant (x : ℝ) :
    11/24 + 6*(b₂ (x+1/12)-b₂ x) ≤ Int.fract x := by
  have h0 := Int.fract_nonneg x
  have h1 := Int.fract_lt_one x
  have h : Int.fract (x+1/12) = Int.fract (Int.fract x+1/12) := by
    rw [show x+1/12 = (Int.fract x+1/12)+(⌊x⌋:ℝ) by
      linarith [Int.fract_add_floor x],Int.fract_add_intCast]
  unfold b₂
  rw [h]
  by_cases hx : Int.fract x+1/12 < 1
  · rw [Int.fract_eq_self.mpr ⟨by linarith,hx⟩]
    linarith
  · rw [← Int.fract_sub_one (Int.fract x+1/12),Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
    nlinarith
end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real

private theorem next_sqrt (x : ℝ) (hx : 1 ≤ x) :
    √(x+1)/(x+1)^2 ≤ 2/√x-2/√(x+1) := by
  have a : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have b : 0 < √(x+1) := Real.sqrt_pos.mpr (by linarith)
  have hle : √x ≤ √(x+1) := Real.sqrt_le_sqrt (by linarith)
  have ha := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hb := Real.sq_sqrt (show 0 ≤ x+1 by linarith)
  let A := √x
  let B := √(x+1)
  have hab : B^2 - A^2 = 1 := by dsimp [A,B]; linarith
  have hfac : (B-A)*(B+A)=1 := by nlinarith
  have ha' : 0<A := a
  have hb' : 0<B := b
  have hle' : A ≤ B := hle
  have hs : B / (x+1)^2 = 1/B^3 := by
    change B^2=x+1 at hb
    rw [← hb]
    field_simp
  rw [show √(x+1)/(x+1)^2 = 1/B^3 from hs]
  change 1 / B^3 ≤ 2 / A - 2 / B
  rw [div_sub_div _ _ ha'.ne' hb'.ne']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have eq : (2*B-2*A)*B^3*(B+A) = 2*B^3 := by
    calc _ = 2*B^3*((B-A)*(B+A)) := by ring
         _ = _ := by rw [hfac];ring
  apply (le_of_mul_le_mul_right (a:=B+A) ?_ (by positivity))
  rw [mul_comm A 2,eq]
  nlinarith [mul_le_mul hle' hle' ha'.le hb'.le,
    mul_le_mul_of_nonneg_right (mul_le_mul hle' hle' ha'.le hb'.le) hb'.le,
    mul_le_mul_of_nonneg_right hle' (sq_nonneg B)]

private theorem next_square (x : ℝ) (hx : 1 ≤ x) :
    1/(x+1)^2 ≤ 1/x - 1/(x+1) := by
  have h : 0 < x := by linarith
  rw [div_sub_div _ _ h.ne' (by positivity)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem root_partial (n : ℕ) :
    (∑ h ∈ range n, Real.sqrt (h:ℝ) / (h:ℝ)^2) ≤ 3 := by
  have aux (m : ℕ) : (∑ h ∈ range (m+2), Real.sqrt (h:ℝ)/(h:ℝ)^2) ≤ 3-2/√((m:ℝ)+1) := by
    induction m with
    | zero => norm_num [sum_range_succ]
    | succ m ih =>
      rw [show m.succ+2 = (m+2)+1 by omega,sum_range_succ]
      have hm := next_sqrt ((m:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
      push_cast
      rw [show (m:ℝ)+2 = m+1+1 by ring]
      linarith
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => exact (aux n).trans (by linarith [show 0 ≤ 2/√((n:ℝ)+1) by positivity])

theorem square_partial (n : ℕ) : (∑ h ∈ range n, 1/(h:ℝ)^2) ≤ 2 := by
  have aux (m : ℕ) : (∑ h ∈ range (m+2), 1/(h:ℝ)^2) ≤ 2-1/((m:ℝ)+1) := by
    induction m with
    | zero => norm_num [sum_range_succ]
    | succ m ih =>
      rw [show m.succ+2 = (m+2)+1 by omega,sum_range_succ]
      have hm := next_square ((m:ℝ)+1) (by linarith [Nat.cast_nonneg (α:=ℝ) m])
      push_cast
      rw [show (m:ℝ)+2 = m+1+1 by ring]
      linarith
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => simp
    | succ n => exact (aux n).trans (by linarith [show 0 ≤ 1/((n:ℝ)+1) by positivity])
end SlowJacobiFourier

namespace SlowJacobiFourier
open Finset Real Filter
open scoped Topology

private theorem bernoulli_trace (t : ℕ) (ht : 0 < t) (a : ℝ) :
    |π^2 * ∑ r ∈ Ico 1 t, b₂ ((r:ℝ)^2/(4*t)-a)| ≤ 3 * √((t:ℝ)/2) + 2 := by
  let x (r : ℕ) := (r:ℝ)^2/(4*t)-a
  let c (h : ℕ) := ∑ r ∈ Ico 1 t, Real.cos (2*π*h*x r)
  let s (n : ℕ) := ∑ h ∈ range n, 1/(h:ℝ)^2 * c h
  have lim : Tendsto s atTop (𝓝 (π^2 * ∑ r ∈ Ico 1 t, b₂ (x r))) := by
    have aux (r : ℕ) (_ : r ∈ Ico 1 t) := (bernoulli_cos (x r)).tendsto_sum_nat
    have hlim := tendsto_finsetSum (Ico 1 t) aux
    rw [mul_sum]
    convert hlim using 1
    ext n
    dsimp [s,c]
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
  have bound (n : ℕ) : |s n| ≤ 3 * √((t:ℝ)/2) + 2 := by
    calc
      _ ≤ ∑ h ∈ range n, |1/(h:ℝ)^2*c h| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ h ∈ range n, (√((t:ℝ)/2) * (√(h:ℝ)/(h:ℝ)^2) + 1/(h:ℝ)^2) := by
        apply sum_le_sum
        intro h _
        by_cases hh : h=0
        · simp [hh]
        · have hc := short_cos t h ht (Nat.pos_of_ne_zero hh) a
          change |c h| ≤ √((t:ℝ)*h/2)+1 at hc
          have hw : (0:ℝ) ≤ 1/(h:ℝ)^2 := by positivity
          rw [abs_mul,abs_of_nonneg hw]
          have he : √((t:ℝ)*h/2) = √((t:ℝ)/2) * √(h:ℝ) := by
            rw [← Real.sqrt_mul (by positivity : 0 ≤ (t:ℝ)/2)]
            congr 1
            ring
          rw [he] at hc
          exact (mul_le_mul_of_nonneg_left hc hw).trans_eq (by ring)
      _ = √((t:ℝ)/2) * (∑ h ∈ range n, √(h:ℝ)/(h:ℝ)^2) + ∑ h ∈ range n, 1/(h:ℝ)^2 := by
        rw [sum_add_distrib,mul_sum]
      _ ≤ _ := by
        have hroot := mul_le_mul_of_nonneg_left (root_partial n) (Real.sqrt_nonneg ((t:ℝ)/2))
        linarith [square_partial n]
  exact le_of_tendsto lim.abs (Filter.Eventually.of_forall bound)

theorem rounding (t : ℕ) (ht : 0 < t) (a : ℝ) :
    11/24*((t:ℝ)-1) - 3*Real.sqrt t - 3 ≤
      ∑ r ∈ Ico 1 t, Int.fract ((r:ℝ)^2/(4*t)-a) := by
  let x (r : ℕ) := (r:ℝ)^2/(4*t)-a
  let B (u : ℝ) := ∑ r ∈ Ico 1 t, b₂ (x r + u)
  have hb (u : ℝ) : |π^2 * B u| ≤ 3 * √((t:ℝ)/2) + 2 := by
    have h := bernoulli_trace t ht (a-u)
    simpa only [B,x,sub_sub_eq_add_sub,sub_add_eq_add_sub] using h
  have hm : (11/24*((t:ℝ)-1) + 6*(B (1/12)-B 0)) ≤ ∑ r ∈ Ico 1 t, Int.fract (x r) := by
    have h := sum_le_sum (s:=Ico 1 t) (fun r _ => b₂_shift_minorant (x r))
    rw [sum_add_distrib,← mul_sum,Finset.sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico] at h
    have hcast : ((t-1:ℕ):ℝ) = (t:ℝ)-1 := by rw [Nat.cast_sub ht];norm_num
    simpa [B,hcast,mul_comm] using h
  have hpi : 9 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  have hrt : √((t:ℝ)/2) ≤ (3/4:ℝ)*√(t:ℝ) := by
    have h1 := Real.sq_sqrt (show 0 ≤ (t:ℝ)/2 by positivity)
    have h2 := Real.sq_sqrt (show 0 ≤ (t:ℝ) by positivity)
    nlinarith [Real.sqrt_nonneg ((t:ℝ)/2),Real.sqrt_nonneg (t:ℝ)]
  have hleft := (abs_le.mp (hb (1/12))).1
  have hright := (abs_le.mp (hb 0)).2
  have hx : -(3*√(t:ℝ)+3) ≤ 6*(B (1/12)-B 0) := by
    apply le_of_mul_le_mul_left (a:=π^2) _ (by positivity)
    have hp := mul_le_mul_of_nonneg_right hpi
      (show 0 ≤ 3*√(t:ℝ)+3 by positivity)
    linarith
  linarith

end SlowJacobiFourier

namespace SlowJacobiFinite

/-- Number of vanishing conditions at a single charge. -/
def bad (t m b r : ℤ) : ℕ :=
  ((2*m*r^2 + t*(m-2*b^2) - |(b*r) % (2*t) - t|^2 + 8*m*t-1) / (8*m*t)).toNat

def dim (t : ℕ) := ((t + 2)^2 + 6) / 12 - 1

/-- Integer upper bound for one coefficient count when t ≤ 3m/20. -/
def upperTerm (t r : ℕ) := (5*r^2 + 14*t - 1) / (20*t)

theorem bad_le_upper {m t d r : ℕ} (ht : 0 < t) (hm : m = t + 2*d^2) (hs : 20*t ≤ 3*m) :
    bad t m (2*(d:ℤ)) r ≤ upperTerm t r := by
  have htm : 0 < m := by omega
  have hm' : (m : ℤ) = (t : ℤ) + 2*(d : ℤ)^2 := by exact_mod_cast hm
  have hs' : 20*(t:ℤ) ≤ 3*(m:ℤ) := by exact_mod_cast hs
  let A := 2*(m:ℤ)*(r:ℤ)^2 + (t:ℤ)*((m:ℤ)-2*(2*(d:ℤ))^2) -
    |(2*(d:ℤ))*(r:ℤ) % (2*(t:ℤ)) - (t:ℤ)|^2
  let D := 8*(m:ℤ)*(t:ℤ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hup : (upperTerm t r : ℤ) = (5*(r:ℤ)^2+14*(t:ℤ)-1) / (20*(t:ℤ)) := by
    unfold upperTerm
    push_cast [Nat.cast_sub (by omega : 1 ≤ 5*r^2+14*t)]
    rfl
  have hscale : 5*A ≤ 2*(m:ℤ)*(5*(r:ℤ)^2-6*(t:ℤ)) := by
    unfold A
    have h : 20*(t:ℤ)^2 ≤ 3*(m:ℤ)*(t:ℤ) := by
      nlinarith only [mul_le_mul_of_nonneg_right hs' (Int.natCast_nonneg t)]
    have hmt := congrArg (fun x : ℤ => 20*(t:ℤ)*x) hm'
    nlinarith only [h, hmt, sq_nonneg (|(2*(d:ℤ))*(r:ℤ) % (2*(t:ℤ))-(t:ℤ)|)]
  by_contra! h
  change upperTerm t r < ((A+D-1)/D).toNat at h
  rw [Int.lt_toNat, Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le hD] at h
  have hlt : (upperTerm t r : ℤ)*D < A := by linarith only [h]
  have hlt' : (upperTerm t r : ℤ)*(20*(t:ℤ)) < 5*(r:ℤ)^2-6*(t:ℤ) := by
    apply lt_of_mul_lt_mul_left (a := 2*(m:ℤ))
    · dsimp [D] at hlt
      nlinarith only [hlt, hscale]
    · positivity
  have hP : 0 < 20*(t:ℤ) := by positivity
  have hquot := Int.lt_mul_ediv_self_add (x := 5*(r:ℤ)^2+14*(t:ℤ)-1) hP
  rw [hup] at hlt'
  nlinarith only [hquot, hlt']

/-- Sum the entries at charges 1 through n. -/
def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumUp f n + f (n+1)

theorem sumUp_eq (f : ℕ → ℕ) (n : ℕ) : sumUp f n = ∑ i ∈ Finset.range n, f (i+1) := by
  induction n with
  | zero => simp [sumUp]
  | succ n ih => simp [sumUp, ih, Finset.sum_range_succ]

theorem sum_Ico_eq (f : ℕ → ℕ) (t : ℕ) : ∑ i ∈ Finset.Ico 1 t, f i = sumUp f (t - 1) := by
  rw [Finset.sum_Ico_eq_sum_range, sumUp_eq]
  simp [Nat.add_comm]

/-- Table of even torsion orders divided by two, in increasing order of the
index starting at 63. The entry for 94 is unused. -/
private def choices : List ℕ := [
  3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
  4, 4, 4, 4, 4, 4, 4, 0, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
  5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
  6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
  7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
  8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9,
  9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]

private abbrev DirectChoice (m d : ℕ) : Prop :=
  let t := m - 2*d^2
  0 < d ∧ (2*d)^2 ≤ m ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
    sumUp (fun r => bad t m (2*(d:ℤ)) r) (t-1) < dim t

/-- Each certificate checks a short interval, keeping kernel memory bounded. -/
private def allFrom (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => f (lo+n) && allFrom f lo n

private theorem allFrom_spec {f : ℕ → Bool} {lo n : ℕ} (h : allFrom f lo n = true) :
    ∀ i, lo ≤ i → i < lo+n → f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro i hi hi'
    rcases lt_or_eq_of_le (show i ≤ lo+n by omega) with hlt | heq
    · exact ih hb i hi hlt
    · simpa [heq] using ha

private def smallTest (i : ℕ) : Bool :=
  decide (279 ≤ i ∨ 63+i = 94 ∨ DirectChoice (63+i) (choices[i]?.getD 0))

private theorem upperTerm_succ_le (t r : ℕ) (ht : 0 < t) :
    upperTerm (t+1) r ≤ upperTerm t r := by
  unfold upperTerm
  let q := (5*r^2+14*(t+1)-1)/(20*(t+1))
  change q ≤ _
  by_cases hq : q=0
  · simp [hq]
  · apply (Nat.le_div_iff_mul_le (by omega : 0 < 20*t)).mpr
    have h := Nat.div_mul_le_self (5*r^2+14*(t+1)-1) (20*(t+1))
    change q*(20*(t+1)) ≤ _ at h
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add] at h
    omega

private theorem upper_succ (t : ℕ) (ht : 0 < t) :
    sumUp (upperTerm (t+1)) t ≤ sumUp (upperTerm t) (t-1) + upperTerm t t := by
  calc
    sumUp (upperTerm (t+1)) t ≤ sumUp (upperTerm t) t := by
      simp only [sumUp_eq]
      exact Finset.sum_le_sum fun i _ => upperTerm_succ_le t (i+1) ht
    _ = _ := by cases t <;> simp_all [sumUp]

/-- The odd index follows by monotonicity from its even predecessor. -/
private def upperTest (i : ℕ) : Bool :=
  let t := 2*i+4
  let u := sumUp (upperTerm t) (t-1)
  decide (u < dim t ∧ u + upperTerm t t < dim (t+1))

set_option maxRecDepth 4096 in
private theorem smallBlock0 : allFrom smallTest 0 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock1 : allFrom smallTest 32 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock2 : allFrom smallTest 64 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock3 : allFrom smallTest 96 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock4 : allFrom smallTest 128 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock5 : allFrom smallTest 160 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock6 : allFrom smallTest 192 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock7 : allFrom smallTest 224 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem smallBlock8 : allFrom smallTest 256 32 = true := by decide +kernel

private theorem smallBlocks (k : Fin 9) : allFrom smallTest (k.val*32) 32 = true := by
  fin_cases k
  · exact smallBlock0
  · exact smallBlock1
  · exact smallBlock2
  · exact smallBlock3
  · exact smallBlock4
  · exact smallBlock5
  · exact smallBlock6
  · exact smallBlock7
  · exact smallBlock8

set_option maxRecDepth 4096 in
private theorem upperBlock0 : allFrom upperTest 0 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock1 : allFrom upperTest 32 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock2 : allFrom upperTest 64 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock3 : allFrom upperTest 96 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock4 : allFrom upperTest 128 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock5 : allFrom upperTest 160 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock6 : allFrom upperTest 192 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock7 : allFrom upperTest 224 32 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem upperBlock8 : allFrom upperTest 256 32 = true := by decide +kernel

private theorem upperBlocks (k : Fin 9) : allFrom upperTest (k.val*32) 32 = true := by
  fin_cases k
  · exact upperBlock0
  · exact upperBlock1
  · exact upperBlock2
  · exact upperBlock3
  · exact upperBlock4
  · exact upperBlock5
  · exact upperBlock6
  · exact upperBlock7
  · exact upperBlock8

private theorem small_table (i : Fin 279) :
    63+i.val = 94 ∨ DirectChoice (63+i.val) (choices[i.val]?.getD 0) := by
  let k : Fin 9 := ⟨i.val/32, by omega⟩
  have hh := allFrom_spec (smallBlocks k) i.val
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  exact (of_decide_eq_true hh).resolve_left (by omega)

private theorem upper_table (i : Fin 567) :
    sumUp (upperTerm (i.val+4)) (i.val+4-1) < dim (i.val+4) := by
  let k : Fin 9 := ⟨i.val/2/32, by omega⟩
  have hh := allFrom_spec (upperBlocks k) (i.val/2)
    (by dsimp [k]; omega) (by dsimp [k]; omega)
  let t := 2*(i.val/2)+4
  have hp : sumUp (upperTerm t) (t-1) < dim t ∧
      sumUp (upperTerm t) (t-1) + upperTerm t t < dim (t+1) := of_decide_eq_true hh
  have he : i.val+4 = t ∨ i.val+4 = t+1 := by dsimp [t]; omega
  rcases he with h | h
  · rw [h]
    exact hp.1
  · rw [h, Nat.add_sub_cancel]
    exact lt_of_le_of_lt (upper_succ t (by dsimp [t]; omega)) hp.2

theorem finite_witness (m : ℕ) (hm : 61 < m) (h62 : m ≠ 62) (h94 : m ≠ 94)
    (hmax : m < 40000) :
    ∃ d t : ℕ, 0 < d ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
      (∑ r ∈ Finset.Ico 1 t, bad t m (2*(d:ℤ)) r) < dim t := by
  by_cases hsmall : m < 342
  · let i : Fin 279 := ⟨m-63, by omega⟩
    have hi : 63 + i.val = m := by dsimp [i]; omega
    have hs := small_table i
    rw [hi] at hs
    obtain ⟨hd, _, ht, hmt, hgap⟩ := hs.resolve_left h94
    exact ⟨_, _, hd, ht, hmt, (sum_Ico_eq _ _).symm ▸ hgap⟩
  · let d := ((m-4)/2).sqrt
    let t := m - 2*d^2
    have hd₀ : 13 ≤ d := by
      apply Nat.le_sqrt.mpr
      omega
    have hlow : d^2 ≤ (m-4)/2 := Nat.sqrt_le' _
    have hhi : (m-4)/2 < (d+1)^2 := Nat.lt_succ_sqrt' _
    have ht₀ : 4 ≤ t := by dsimp [t]; omega
    have hmt : m = t + 2*d^2 := by dsimp [t]; omega
    have hd₁ : d ≤ 141 := by
      by_contra! h
      have hsq : (142 : ℕ)^2 ≤ d^2 := by
        simp only [sq]
        exact Nat.mul_self_le_mul_self (by omega)
      norm_num at hsq
      omega
    have ht₁ : t ≤ 4*d+5 := by
      rw [add_sq] at hhi
      omega
    have ht₂ : 20*t ≤ 3*m := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hd₀
      rw [hj] at ht₁ hmt
      nlinarith only [ht₁, hmt, Nat.zero_le j, Nat.zero_le (j^2)]
    refine ⟨d, t, by omega, by omega, hmt, ?_⟩
    let i : Fin 567 := ⟨t-4, by omega⟩
    have hi : i.val+4=t := by dsimp [i]; omega
    have hup := upper_table i
    rw [hi, ← sum_Ico_eq] at hup
    apply lt_of_le_of_lt _ hup
    apply Finset.sum_le_sum
    intro r _
    exact bad_le_upper (by omega) hmt ht₂

end SlowJacobiFinite

namespace SlowJacobi
open Finset

private theorem large_parameters (m : ℕ) (hm : 40000 ≤ m) :
    ∃ d t : ℕ, 0 < d ∧ 20000 ≤ t ∧ m = t+2*d^2 ∧ 19*m ≤ 20*(2*d)^2 := by
  let d := m.sqrt / 2
  have hs : 200 ≤ m.sqrt := Nat.le_sqrt'.mpr (by simpa using hm)
  have h0 : 100 ≤ d := by dsimp [d]; omega
  have h1 : 2*d ≤ m.sqrt := by dsimp [d]; omega
  have h2 : m.sqrt+1 ≤ 2*d+2 := by dsimp [d]; omega
  have hb := (Nat.pow_le_pow_left h1 2).trans (Nat.sqrt_le' m)
  have hc := (Nat.lt_succ_sqrt' m).trans_le (Nat.pow_le_pow_left h2 2)
  have hd : 2*d^2 ≤ m := by nlinarith
  refine ⟨d, m-2*d^2, by omega, ?_, ?_, ?_⟩
  · have : 2*(2*d^2) ≤ m := by nlinarith
    omega
  · omega
  · nlinarith [Nat.mul_le_mul h0 (by omega : 1 ≤ d)]

private theorem round_cost (t m b r : ℕ) (ht : 0 < t) (hm : 0 < m)
    (hbm : 19*m ≤ 20*b^2) :
    (badCount t m b r : ℝ) ≤
      ((r:ℝ)^2/(4*t)-9/80) + 1 - Int.fract ((r:ℝ)^2/(4*t)-9/80) := by
  let x : ℝ := (r:ℝ)^2/(4*t)-9/80
  change _ ≤ x + 1 - Int.fract x
  rw [Int.fract]
  have htR : 0 < (t:ℝ) := by exact_mod_cast ht
  suffices H : ((badCount t m b r : ℕ):ℤ) ≤ ⌊x⌋ + 1 by
    have := (Int.cast_le (R:=ℝ)).mpr H
    push_cast at this
    linarith
  by_cases hb : badCount t m b r = 0
  · rw [hb]
    have hx : -1 ≤ x := by
      dsimp [x]
      have : 0 ≤ (r:ℝ)^2/(4*t) := by positivity
      linarith
    have fl := (Int.le_floor.mpr (by simpa using hx) : (-1:ℤ) ≤ ⌊x⌋)
    omega
  · let N := badCount t m b r - 1
    have hn : N < badCount t m b r := by dsimp [N]; omega
    have h := (bad_iff_lt_badCount (t:ℤ) m b r N (by exact_mod_cast ht)
      (by exact_mod_cast hm)).mpr hn
    have hbI : (19:ℤ)*m ≤ 20*(b:ℤ)^2 := by exact_mod_cast hbm
    have htI : 0 < (t:ℤ) := by exact_mod_cast ht
    have hmI : 0 < (m:ℤ) := by exact_mod_cast hm
    have hh : 2*(m:ℤ)*(80*(4*(t:ℤ)*(N:ℤ) - (r:ℤ)^2)+36*t) < 0 := by
      nlinarith only [h, sq_nonneg (oddDistance (t:ℤ) ((b:ℤ)*r)),
        mul_le_mul_of_nonneg_left hbI htI.le]
    have hnI : 80*(4*(t:ℤ)*(N:ℤ) - (r:ℤ)^2)+36*t < 0 :=
      neg_of_mul_neg_right hh (by positivity)
    have hnR : 80*(4*(t:ℝ)*(N:ℝ) - (r:ℝ)^2)+36*t < 0 := by exact_mod_cast hnI
    have hnX : (N:ℝ) ≤ x := by
      dsimp [x]
      apply le_of_lt
      apply (lt_sub_iff_add_lt).2
      apply (lt_div_iff₀ (by positivity : 0 < 4*(t:ℝ))).2
      linarith
    have fl := (Int.le_floor.mpr (by exact_mod_cast hnX) : (N:ℤ) ≤ ⌊x⌋)
    dsimp [N] at fl
    omega

private theorem sum_squares (t : ℕ) (ht : 0 < t) :
    (∑ r ∈ Ico 1 t, (r:ℝ)^2) = (t:ℝ)*(t-1)*(2*t-1)/6 := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : t = 0
    · subst t; norm_num
    · rw [sum_Ico_succ_top (by omega : 1 ≤ t), ih (by omega)]
      push_cast
      ring

private theorem dim_bound (t : ℕ) (ht : 2 ≤ t) :
    (t+2:ℝ)^2/12-3/2 ≤ (((((t+2)^2+6)/12-1 : ℕ)):ℝ) := by
  have hpos : 12 ≤ (t+2)^2+6 := by nlinarith
  have hq : (t+2)^2+6 ≤ 12*(((t+2)^2+6)/12-1)+23 := by omega
  have H := (Nat.cast_le (α:=ℝ)).mpr hq
  push_cast only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at H
  linarith
theorem large_gap (m : ℕ) (hm : 40000 ≤ m)
    (hround : ∀ (t : ℕ), 0 < t → ∀ a : ℝ,
      11/24*((t:ℝ)-1)-3*Real.sqrt t-3 ≤
        ∑ r ∈ Ico 1 t, Int.fract ((r:ℝ)^2/(4*(t:ℝ))-a)) :
    ∃ d t : ℕ, 0 < d ∧ 2 ≤ t ∧ m = t+2*d^2 ∧
      (∑ r ∈ Ico 1 t, badCount t m (2*d) r) < ((t+2)^2+6)/12-1 := by
  obtain ⟨d,t,hd,ht,hmt,hbm⟩ := large_parameters m hm
  refine ⟨d,t,hd,by omega,hmt,?_⟩
  have ht0 : 0 < t := by omega
  have htm : (20000:ℝ) ≤ t := by exact_mod_cast ht
  have htp : 0 < (t:ℝ) := by positivity
  let x (r : ℕ) : ℝ := (r:ℝ)^2/(4*t)-9/80
  have hcost : (∑ r ∈ Ico 1 t, (badCount t m (2*d) r : ℝ)) ≤
      ∑ r ∈ Ico 1 t, (x r + 1 - Int.fract (x r)) :=
    sum_le_sum fun r _ => round_cost t m (2*d) r ht0 (by omega) hbm
  have hfract := hround t ht0 (9/80)
  change _ ≤ ∑ r ∈ Ico 1 t, Int.fract (x r) at hfract
  have hc : ((Ico 1 t).card:ℝ) = t-1 := by
    simp only [Nat.card_Ico]
    rw [Nat.cast_sub (by omega : 1 ≤ t)]
    norm_num
  have hs : (∑ r ∈ Ico 1 t, x r) =
      ((t:ℝ)-1)*(2*t-1)/24 - ((t:ℝ)-1)*(9/80) := by
    simp only [x, sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul, hc, sum_squares t ht0]
    field_simp
    ring
  rw [sum_sub_distrib, sum_add_distrib, hs, sum_const, nsmul_eq_mul, hc, mul_one] at hcost
  have hdim := dim_bound t (by omega)
  have hr : 140 ≤ Real.sqrt (t:ℝ) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hsqt := Real.sq_sqrt (show (0:ℝ) ≤ t by positivity)
  have hmargin : 0 < 7*(t:ℝ)/240-3*Real.sqrt t-4 := by
    nlinarith only [hr, hsqt, mul_self_nonneg (Real.sqrt t-140)]
  have hall : (∑ r ∈ Ico 1 t, (badCount t m (2*d) r : ℝ)) <
      (((((t+2)^2+6)/12-1 : ℕ)):ℝ) := by
    nlinarith only [hcost,hfract,hdim,hmargin]
  exact_mod_cast hall

end SlowJacobi

theorem OMA.solution : OMA.R_arxiv_2011_02611_R1.H1 := by
  intro m hm h62 h94
  by_cases h : m < 40000
  · simpa [SlowJacobiFinite.bad, SlowJacobiFinite.dim, Nat.cast_mul] using
      SlowJacobiFinite.finite_witness m hm h62 h94 h
  · simpa [SlowJacobi.badCount, SlowJacobi.oddDistance, Nat.cast_mul] using
      SlowJacobi.large_gap m (by omega) SlowJacobiFourier.rounding
