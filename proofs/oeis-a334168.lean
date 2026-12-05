import OMAStatements.S_oeis_a334168

/-!
# The two decimal self-root conjectures, OEIS A334168

STATUS: NEW. A block of d decimal digits contains precisely one positive integer m
satisfying the digit condition on its own m-th root. This gives the two formulas
in OEIS A334168 proposed by Alaa A. Nasr and David A. Corneth in 2020.

The analytic proof isolates the two floor operations. One rational approximation
and a power-series enclosure certify the finite range of denominators. For all
larger denominators, a classical three-node Hermite–Padé construction gives an
elementary lower bound on the distance from a rational to the natural logarithm
of 10. The file includes the nonvanishing, integer scaling and exponential
remainder estimates for this construction.

OEIS: https://oeis.org/A334168 .
Related estimates: https://doi.org/10.1016/0377-0427(95)00106-9 and
https://publi.math.unideb.hu/paper/613/download/10_5486_PMD_2000_2324.pdf .
The earlier written proof used the stronger Nesterenko–Waldschmidt bound.
-/

namespace NasrHermite

private theorem amplification_decay (m : ℕ) (hm : 64 ≤ m) :
    1024 * 55296^m < 65536^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih =>
    rw [pow_succ, pow_succ, ← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right ih (by decide)).trans_le
      (Nat.mul_le_mul_left _ (by decide))

private theorem dyadic_slope (r : ℕ) (hr : 14 ≤ r) :
    256*(3*r+16)+1 ≤ 2^r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih => rw [pow_succ]; omega

/-- Choose the Hermite interpolation order. Both estimates use integers only. -/
theorem dyadic_bounds (n : ℕ) (hn : 10^9 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ 1024*(13824*n)^m < (m^2)^m ∧
      2*(2^(3*m)*m.factorial*n^m)*2^(3*m)*2^15 ≤ 2^n := by
  let r := Nat.log 4 n
  let u := 2^r
  let m := 256*u
  have nn : n ≠ 0 := by omega
  have hr : 14 ≤ r := Nat.le_log_of_pow_le (by decide) (by exact (by decide : 4^14≤10^9) |>.trans hn)
  have lo := Nat.pow_log_le_self 4 nn
  have hi := Nat.lt_pow_succ_log_self (by decide : 1<4) n
  change 4^r ≤ n at lo
  change n < 4^(r+1) at hi
  have relation : 4^r = u^2 := by
    dsimp [u]
    rw [←pow_mul, Nat.mul_comm r 2, pow_mul]
    rfl
  rw [pow_succ,relation] at hi
  rw [relation] at lo
  have hu : 1 ≤ u := by exact Nat.one_le_two_pow
  have hm : 64 ≤ m := by dsimp [m]; omega
  refine ⟨m, by omega, ?_, ?_⟩
  · calc
      1024*(13824*n)^m ≤ 1024*(55296*u^2)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (1024*55296^m)*(u^2)^m := by rw [mul_pow]; ring
      _ < 65536^m * (u^2)^m := Nat.mul_lt_mul_of_pos_right (amplification_decay m hm) (by positivity)
      _ = (m^2)^m := by rw [←mul_pow]; dsimp [m]; ring
  · have me : m = 2^(r+8) := by dsimp [m,u]; rw [pow_add]; ring
    have ne : n ≤ 2^(2*r+2) := by
      rw [pow_add, pow_mul]
      change n ≤ 4^r * 4
      rw [relation]
      exact hi.le
    have exponent : (3*r+16)*m+16 ≤ n := by
      have slope := dyadic_slope r hr
      change 256*(3*r+16)+1 ≤ u at slope
      have large : 16 ≤ u := by omega
      have hs := Nat.mul_le_mul_right u slope
      dsimp [m]
      nlinarith only [hs,lo,large]
    calc
      2*(2^(3*m)*m.factorial*n^m)*2^(3*m)*2^15
          ≤ 2*(2^(3*m)*(2^(r+8))^m*(2^(2*r+2))^m)*2^(3*m)*2^15 := by
              gcongr
              · calc m.factorial ≤ m^m := Nat.factorial_le_pow _
                     _ = _ := congrArg (fun x : ℕ => x^m) me
      _ = 2^((3*r+16)*m+16) := by
        conv_lhs => lhs; lhs; lhs; rw [show 2 = (2:ℕ)^1 by decide]
        rw [←pow_mul,←pow_mul]
        repeat rw [←pow_add]
        congr 1; ring
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) exponent
end NasrHermite

namespace NasrHermite

/-- Normalized Newton divided difference with a, b, c copies of nodes 0, 1, 2. -/
noncomputable def diff (v : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, 0, 0 => 0
  | a+1, 0, 0 => v 0 a
  | 0, b+1, 0 => v 1 b
  | 0, 0, c+1 => v 2 c
  | a+1, b+1, 0 => diff v a (b+1) 0 - diff v (a+1) b 0
  | 0, b+1, c+1 => diff v 0 b (c+1) - diff v 0 (b+1) c
  | a+1, b, c+1 => (diff v a b (c+1) - diff v (a+1) b c)/2
termination_by a b c => a+b+c

/-- A derivative of exp(jx), normalized in the node variable j. -/
noncomputable def eJet (x : ℝ) (j h : ℕ) : ℝ :=
  Real.exp (j*x)*x^h/h.factorial

/-- Jets after replacing the three exponential values by 1, 10 and 100. -/
noncomputable def iJet (x : ℝ) (j h : ℕ) : ℝ :=
  (10:ℝ)^j*x^h/h.factorial

end NasrHermite

namespace NasrHermite

private theorem walk (v u : ℕ → ℕ → ℝ) (m : ℕ) (P : ℕ → ℝ → ℝ → Prop)
    (zero : ∀ d, P d 0 0)
    (leaf : ∀ j < 3, ∀ h ≤ m, ∀ d ≥ h, P d (v j h) (u j h))
    (sub : ∀ d x y z w, P d x z → P d y w → P (d+1) (x-y) (z-w))
    (half : ∀ d x y z w, P d x z → P d y w → P (d+1) ((x-y)/2) ((z-w)/2))
    (a b c : ℕ) :
    ∀ d, a ≤ m+1 → b ≤ m+1 → c ≤ m+1 → a+b+c ≤ d+1 → P d (diff v a b c) (diff u a b c) := by
  induction a,b,c using diff.induct with
  | case1 => simpa only [diff] using fun d _ _ _ _ => zero d
  | case2 a =>
    intro d ha _ _ hn
    simpa only [diff] using leaf 0 (by decide) a (by omega) d (by omega)
  | case3 b =>
    intro d _ hb _ hn
    simpa only [diff] using leaf 1 (by decide) b (by omega) d (by omega)
  | case4 c =>
    intro d _ _ hc hn
    simpa only [diff] using leaf 2 (by decide) c (by omega) d (by omega)
  | case5 a b left right =>
    intro d ha hb hc hn
    cases d with
    | zero => omega
    | succ d =>
      simp only [diff.eq_5]
      exact sub d _ _ _ _ (left d (by omega) hb hc (by omega)) (right d ha (by omega) hc (by omega))
  | case6 b c left right =>
    intro d ha hb hc hn
    cases d with
    | zero => omega
    | succ d =>
      simp only [diff.eq_6]
      exact sub d _ _ _ _ (left d ha (by omega) hc (by omega)) (right d ha hb (by omega) (by omega))
  | case7 a b c left right =>
    intro d ha hb hc hn
    cases d with
    | zero => omega
    | succ d =>
      simp only [diff.eq_7]
      exact half d _ _ _ _ (left d (by omega) hb hc (by omega)) (right d ha hb (by omega) (by omega))

theorem stability (v u : ℕ → ℕ → ℝ) {m a b c : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hj : ∀ j < 3, ∀ h ≤ m, |v j h-u j h| ≤ B)
    (ha : a ≤ m+1) (hb : b ≤ m+1) (hc : c ≤ m+1) (hn : a+b+c ≤ 3*m+1) :
    |diff v a b c - diff u a b c| ≤ (2:ℝ)^(3*m)*B := by
  have base (d : ℕ) : B ≤ (2:ℝ)^d*B :=
    le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num))
  have S (d : ℕ) (x y z w : ℝ) (hx : |x-z| ≤ 2^d*B) (hy : |y-w| ≤ 2^d*B) :
      |(x-y)-(z-w)| ≤ 2^(d+1)*B := by
    have H := abs_sub_le (x-z) 0 (y-w)
    rw [sub_zero,zero_sub,abs_neg] at H
    rw [show x-y-(z-w)=(x-z)-(y-w) by ring, pow_succ]
    linarith
  apply walk v u m (fun d x y => |x-y| ≤ (2:ℝ)^d*B) _ _ S _ a b c (3*m) ha hb hc hn
  · intro d
    simpa using hB.trans (base d)
  · intro j hj' h hh d _
    exact (hj j hj' h hh).trans (base d)
  · intro d x y z w hx hy
    rw [←sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (by linarith only [abs_nonneg ((x-y)-(z-w)),S d x y z w hx hy])

theorem integral_row {p : ℤ} {n m a b c : ℕ} (hn : 0<n)
    (ha : a ≤ m+1) (hb : b ≤ m+1) (hc : c ≤ m+1) (hlen : a+b+c ≤ 3*m+1) :
    ∃ z : ℤ, (z:ℝ) = 2^(3*m)*(m.factorial:ℝ)*(n:ℝ)^m*
      diff (iJet ((p:ℝ)/n)) a b c := by
  let F : ℝ := m.factorial*(n:ℝ)^m
  let P := fun (d:ℕ) (x _ : ℝ) => ∃ z:ℤ, (z:ℝ) = 2^d*F*x
  have W := walk (iJet ((p:ℝ)/n)) (fun _ _ => 0) m P
  have aux : P (3*m) (diff (iJet ((p:ℝ)/n)) a b c) (diff (fun _ _ => 0) a b c) := by
    apply W _ _ _ _ a b c (3*m) ha hb hc hlen
    · intro d; exact ⟨0,by simp⟩
    · intro j _ h hh d _
      obtain ⟨k,hk⟩ := Nat.factorial_dvd_factorial hh
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hh
      refine ⟨(2:ℤ)^d * k * 10^j * p^h * (n:ℤ)^s, ?_⟩
      dsimp [F,iJet]
      rw [hk,hs,pow_add,div_pow]
      push_cast
      have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
      field_simp
    · rintro d x y z w ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨2*(i-j),?_⟩
      push_cast
      rw [hi,hj,pow_succ]
      ring
    · rintro d x y z w ⟨i,hi⟩ ⟨j,hj⟩
      refine ⟨i-j,?_⟩
      push_cast
      rw [hi,hj,pow_succ]
      ring
  simpa only [P,F,mul_assoc] using aux

end NasrHermite

namespace NasrHermite

private theorem factorial_scale (m : ℕ) :
    m.factorial*(m^2)^m ≤ (3*m).factorial := by
  rw [←pow_mul,show 3*m=m+2*m by omega, ←Nat.factorial_mul_ascFactorial]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ m) _).trans
    (Nat.pow_succ_le_ascFactorial (m+1) (2*m)))

theorem scaled_remainder (n m : ℕ) (hgap : 1024*(13824*n)^m < (m^2)^m) :
    (2:ℝ)^(3*m)*m.factorial*n^m *
    (2^(3*m)*(512*2^(3*m)*3^(3*m)/(3*m).factorial)) < 1/2 := by
  have h := Nat.mul_lt_mul_of_pos_left hgap (Nat.factorial_pos m)
  have h' := h.trans_le (factorial_scale m)
  have hℝ : (m.factorial:ℝ)*(1024*(13824*n:ℝ)^m) < (3*m).factorial := by exact_mod_cast h'
  have collect : (2:ℝ)^(3*m)*2^(3*m)*2^(3*m)*3^(3*m)*n^m = (13824*n:ℝ)^m := by
    rw [mul_pow, pow_mul, pow_mul]
    repeat rw [←mul_pow]
    norm_num
  have hf : 0 < (((3*m).factorial:ℕ):ℝ) := by positivity
  calc
    _ = ((m.factorial:ℝ)*512*(13824*n:ℝ)^m)/(3*m).factorial := by rw [←collect]; ring
    _ < _ := by rw [div_lt_div_iff₀ hf (by norm_num)]; linarith only [hℝ]

end NasrHermite

open Polynomial
namespace NasrHermite
/-- The coefficient of the h-th power in the expansion about node j. -/
noncomputable def polyJet (P : ℝ[X]) (j h : ℕ) : ℝ :=
  (Polynomial.taylor (j:ℝ) P).coeff h
end NasrHermite

open Polynomial
namespace NasrHermite
private noncomputable def expPoly (x : ℝ) (N : ℕ) : ℝ[X] :=
  taylor (-1) (∑ k ∈ Finset.range N, monomial k (Real.exp x * x^k / k.factorial))

private theorem series_tail (u : ℝ) (hu : |u| ≤ 3) (d : ℕ) :
    |Real.exp u - ∑ k ∈ Finset.range d, u^k/k.factorial| ≤
      (3:ℝ)^d/d.factorial * Real.exp 3 := by
  have s := NormedSpace.expSeries_div_hasSum_exp u
  have t := NormedSpace.expSeries_div_hasSum_exp (3:ℝ)
  rw [←Real.exp_eq_exp_ℝ] at s t
  have hsum := s.summable.sum_add_tsum_nat_add d
  rw [s.tsum_eq] at hsum
  rw [show Real.exp u - ∑ k ∈ Finset.range d, u^k/k.factorial =
      ∑' i : ℕ, u^(i+d)/(i+d).factorial by linarith]
  have su := (summable_nat_add_iff d).mpr s.summable
  calc
    _ ≤ ∑' i : ℕ, ‖u^(i+d)/((i+d).factorial:ℝ)‖ := norm_tsum_le_tsum_norm su.norm
    _ ≤ ∑' i : ℕ, ((3:ℝ)^d/d.factorial)*(3^i/i.factorial) := by
      apply su.norm.tsum_mono (t.summable.mul_left _)
      intro i
      dsimp only
      rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (show (0:ℝ)≤(i+d).factorial by positivity)]
      have F : (i.factorial:ℝ)*d.factorial ≤ (i+d).factorial := by
        exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add i d)
      calc
        _ ≤ (3:ℝ)^(i+d)/(i+d).factorial := by gcongr
        _ ≤ 3^(i+d)/(i.factorial*d.factorial : ℝ) := by gcongr
        _ = _ := by rw [pow_add]; ring
    _ = _ := by rw [t.summable.tsum_mul_left,t.tsum_eq]

private theorem poly_jet_formula (x : ℝ) (j h d : ℕ) :
    polyJet (expPoly x (h+d)) j h =
      (Real.exp x*x^h/h.factorial) *
        ∑ i ∈ Finset.range d, (((j:ℝ)-1)*x)^i/i.factorial := by
  unfold polyJet expPoly
  rw [taylor_taylor, taylor_coeff]
  simp only [map_sum,eval_finsetSum,hasseDeriv_monomial,eval_monomial]
  rw [Finset.sum_range_add]
  have zero : (∑ k ∈ Finset.range h,
    ((k.choose h:ℝ) * (Real.exp x*x^k/k.factorial)) * ((j:ℝ)+ -1)^(k-h))=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  rw [zero,zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have fac : ((h+i).choose h:ℝ)*h.factorial*i.factorial = (h+i).factorial := by
    exact_mod_cast (by simpa using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right h i))
  simp only [Nat.add_sub_cancel_left,pow_add,mul_pow]
  field_simp
  linear_combination (x^h*x^i*((j:ℝ)-1)^i)*fac

private theorem expPoly_degree (x : ℝ) {N : ℕ} (hN : 0<N) : (expPoly x N).natDegree < N := by
  unfold expPoly
  rw [natDegree_taylor]
  have d : (∑ k ∈ Finset.range N, monomial k (Real.exp x * x^k / k.factorial)).natDegree ≤ N-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_monomial_le _).trans (by have := Finset.mem_range.mp hi; omega)
  omega

/-- Simultaneous approximation of the normalized exponential jets at 0, 1 and 2. -/
theorem exists_exp_approx (m : ℕ) (hm : 0 < m) (x : ℝ) (hx : 0≤x) (hx' : x ≤ 3) :
    ∃ P : ℝ[X], P.natDegree < 3*m ∧ ∀ j h : ℕ, j < 3 → h ≤ m →
      |eJet x j h - polyJet P j h| ≤ (512:ℝ)*2^(3*m)*3^(3*m)/(3*m).factorial := by
  use expPoly x (3*m), expPoly_degree _ (by omega)
  intro j h hj hh
  let d := 3*m-h
  have sumhd : h+d = 3*m := by dsimp [d];omega
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast (by omega : j≤2)
  have ubd : |((j:ℝ)-1)*x|≤3 := by
    rw [abs_mul,abs_of_nonneg hx]
    have H : |(j:ℝ)-1| ≤ 1 := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],by linarith⟩
    exact (mul_le_mul_of_nonneg_right H hx).trans (by linarith)
  have err := series_tail _ ubd d
  have jet := poly_jet_formula x j h d
  rw [sumhd] at jet
  have pos : 0≤ Real.exp x*x^h/h.factorial := by positivity
  have ee : Real.exp ((j:ℝ)*x) = Real.exp x*Real.exp (((j:ℝ)-1)*x) := by
    rw [←Real.exp_add]; congr 1; ring
  have eqdiff : eJet x j h - polyJet (expPoly x (3*m)) j h =
      (Real.exp x*x^h/h.factorial) *
        (Real.exp (((j:ℝ)-1)*x) - ∑ i ∈ Finset.range d, (((j:ℝ)-1)*x)^i/i.factorial) := by
    rw [eJet,jet,ee]; ring
  rw [eqdiff,abs_mul,abs_of_nonneg pos]
  apply (mul_le_mul_of_nonneg_left err pos).trans
  have fac : ((3*m).choose h : ℝ)*h.factorial*d.factorial = (3*m).factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show h≤3*m by omega)
  have chooseBound : ((3*m).choose h : ℝ) ≤ 2^(3*m) := by exact_mod_cast Nat.choose_le_two_pow (3*m) h
  have expbound : Real.exp 3 * Real.exp 3 ≤ 512 := by
    rw [←Real.exp_add,show (3:ℝ)+3=(6:ℕ)*1 by norm_num,Real.exp_nat_mul]
    calc _ ≤ (2.8:ℝ)^6 := by gcongr; linarith [Real.exp_one_lt_d9]
         _ ≤ _ := by norm_num
  have A : Real.exp x * Real.exp 3 ≤ 512 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx') (Real.exp_pos _).le).trans expbound
  have B : x^h*3^d ≤ (3:ℝ)^(3*m) := by rw [←sumhd,pow_add];gcongr
  have Fpos : (0:ℝ)<(3*m).factorial := by positivity
  calc
    _ = (Real.exp x * Real.exp 3)*(x^h * 3^d)*((3*m).choose h : ℝ)/(3*m).factorial := by
      field_simp
      linear_combination (x^h)*(-fac)
    _ ≤ (512:ℝ)*3^(3*m)*2^(3*m)/(3*m).factorial := by gcongr
    _ = _ := by ring

end NasrHermite

namespace NasrHermite
open Polynomial

theorem bound_of_row {n : ℕ} (p : ℤ) (hn : 10^9 ≤ n)
    (hx : 0 ≤ (p:ℝ)/n) (hx' : (p:ℝ)/n ≤ 3)
    (nonzero : ∀ (m:ℕ), (0 < m) → (p:ℝ)/n ≠ 0 →
      ∃ a b c : ℕ, a ≤ m + 1 ∧ b ≤ m + 1 ∧ c ≤ m + 1 ∧ a + b + c = 3 * m + 1 ∧
        diff (iJet ((p:ℝ)/n)) a b c ≠ 0)
    (annul : ∀ (m a b c : ℕ) (Q : ℝ[X]), a + b + c = 3 * m + 1 →
      (Q.natDegree < 3*m) → diff (polyJet Q) a b c = 0)
    (close : ∀ (j h : ℕ), (j < 3) → |eJet ((p:ℝ)/n) j h-iJet ((p:ℝ)/n) j h| ≤
      2^15*|(p:ℝ)/n-Real.log 10|) :
    1/(2:ℝ)^n ≤ |(p:ℝ)/n-Real.log 10| := by
  let x := (p:ℝ)/n
  change 1/(2:ℝ)^n ≤ |x-Real.log 10|
  have np : 0<n := by omega
  by_cases xz : x = 0
  · have hl : 1 < Real.log 10 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr
      (Real.exp_one_lt_three.trans (by norm_num))
    rw [xz,zero_sub,abs_neg,abs_of_pos (by linarith : 0 < Real.log 10)]
    exact (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)).trans hl.le
  obtain ⟨m,hm,hsmall,hslope⟩ := dyadic_bounds n hn
  obtain ⟨a,b,c,ha,hb,hc,hsize,hnz⟩ := nonzero m hm xz
  let S := (2:ℝ)^(3*m)*m.factorial*n^m
  have Spos : 0 < S := by dsimp [S]; positivity
  obtain ⟨z,hz⟩ := integral_row (p := p) np ha hb hc hsize.le
  change (z:ℝ) = S*diff (iJet x) a b c at hz
  have zne : z ≠ 0 := by
    intro h
    have e : S*diff (iJet x) a b c ≠ 0 := mul_ne_zero Spos.ne' hnz
    exact e (by rw [←hz,h]; simp)
  have zone : (1:ℝ) ≤ |(z:ℝ)| := by
    exact_mod_cast (Int.add_one_le_iff.mpr (abs_pos.mpr zne))
  rw [hz,abs_mul,abs_of_pos Spos] at zone
  obtain ⟨Q,hdeg,hjet⟩ := exists_exp_approx m hm x hx hx'
  have herr := stability (eJet x) (polyJet Q) (B := (512:ℝ)*2^(3*m)*3^(3*m)/(3*m).factorial) (by positivity) (fun j hj h hh => hjet j h hj hh) ha hb hc hsize.le
  rw [annul m a b c Q hsize hdeg,sub_zero] at herr
  have tiny : S*|diff (eJet x) a b c| < 1/2 :=
    (mul_le_mul_of_nonneg_left herr Spos.le).trans_lt (scaled_remainder n m hsmall)
  have gap := stability (eJet x) (iJet x) (B := (2:ℝ)^15*|x-Real.log 10|) (by positivity)
    (fun j hj h _ => close j h hj) ha hb hc hsize.le
  have slope : 2*S*2^(3*m)*2^15 ≤ (2:ℝ)^n := by dsimp [S]; exact_mod_cast hslope
  have D : (0:ℝ)<2^n := by positivity
  let C := S*2^(3*m)*2^15
  have Cp : 0<C := by dsimp [C]; positivity
  have Cs : C*(1/2^n) ≤ 1/2 := by
    rw [mul_one_div,div_le_div_iff₀ D (by norm_num : 0<(2:ℝ))]
    dsimp [C]; linarith only [slope]
  by_contra! hh
  have middle : S*|diff (eJet x) a b c-diff (iJet x) a b c| < 1/2 := by
    calc
      _ ≤ S*(2^(3*m)*(2^15*|x-Real.log 10|)) := mul_le_mul_of_nonneg_left gap Spos.le
      _ = C*|x-Real.log 10| := by dsimp [C]; ring
      _ < C*(1/2^n) := mul_lt_mul_of_pos_left hh Cp
      _ ≤ _ := Cs
  have triangle := abs_sub_le (diff (iJet x) a b c) (diff (eJet x) a b c) 0
  simp only [sub_zero] at triangle
  rw [abs_sub_comm (diff (iJet x) a b c)] at triangle
  have last := mul_le_mul_of_nonneg_left triangle Spos.le
  linarith only [zone, tiny, middle,last]
end NasrHermite

namespace NasrHermite
open Polynomial
private def lo (a b : ℕ) : ℝ := if a=0 then (if b=0 then 2 else 1) else 0
private def hi (b c : ℕ) : ℝ := if c=0 then (if b=0 then 0 else 1) else 2
private noncomputable def ld (v : ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
  if a=0 then (if b=0 then diff v 0 0 (c-1) else diff v 0 (b-1) c) else diff v (a-1) b c
private noncomputable def rd (v : ℕ → ℕ → ℝ) (a b c : ℕ) : ℝ :=
  if c=0 then (if b=0 then diff v (a-1) 0 0 else diff v a (b-1) 0) else diff v a b (c-1)
private def sx (v : ℕ → ℕ → ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => j*v j 0
  | k+1 => j*v j (k+1)+v j k

private theorem shift (v : ℕ → ℕ → ℝ) (a b c : ℕ) :
    diff (sx v) a b c = lo a b * diff v a b c + ld v a b c ∧
    diff (sx v) a b c = hi b c * diff v a b c + rd v a b c := by
  match a,b,c with
  | 0,0,0 => simp [diff,lo,hi,ld,rd]
  | a+1,0,0 => cases a <;> simp [diff,lo,hi,ld,rd,sx]
  | 0,b+1,0 => cases b <;> simp [diff,lo,hi,ld,rd,sx]
  | 0,0,c+1 => cases c <;> simp [diff,lo,hi,ld,rd,sx]
  | a+1,b+1,0 =>
    have left := (shift v a (b+1) 0).2
    have right := (shift v (a+1) b 0).1
    simp [hi,lo,rd,ld] at left right
    rw [diff.eq_5,diff.eq_5,left,right]
    simp [hi,lo,rd,ld]
  | 0,b+1,c+1 =>
    have left := (shift v 0 b (c+1)).2
    have right := (shift v 0 (b+1) c).1
    simp [hi,lo,rd,ld] at left right
    rw [diff.eq_6,diff.eq_6,left,right]
    simp [hi,lo,rd,ld]; constructor <;> ring
  | a+1,b,c+1 =>
    have left := (shift v a b (c+1)).2
    have right := (shift v (a+1) b c).1
    simp [hi,lo,rd,ld] at left right
    rw [diff.eq_7,diff.eq_7,left,right]
    simp [hi,lo,rd,ld]; ring
termination_by a+b+c

private theorem x_jet (P : ℝ[X]) : polyJet (X*P)=sx (polyJet P) := by
  funext j h
  cases h <;> simp [polyJet,sx,taylor_mul,add_mul,coeff_X_mul,add_comm]

private theorem linearity (u v : ℕ → ℕ → ℝ) (s : ℝ) (a b c : ℕ) :
    diff (fun j h => u j h+s*v j h) a b c=diff u a b c+s*diff v a b c := by
  fun_induction diff u a b c <;> simp only [diff] at * <;> grind

private theorem d_zero (a b c : ℕ) : diff (fun _ _ => 0) a b c=0 := by
  fun_induction diff (fun _ _ => 0) a b c <;> simp_all

private theorem d_one (a b c : ℕ) : diff (polyJet 1) a b c = if a+b+c=1 then 1 else 0 := by
  fun_induction diff (polyJet 1) a b c <;>
    simp_all [polyJet,Polynomial.coeff_one] <;> split_ifs <;> first | (exfalso; omega) | simp_all

private theorem monomial_lead (k a b c : ℕ) (h : k<a+b+c) :
    diff (polyJet (X^k)) a b c = if k+1=a+b+c then 1 else 0 := by
  induction k generalizing a b c with
  | zero => simpa [eq_comm] using d_one a b c
  | succ k ih =>
    rw [pow_succ', x_jet, (shift (polyJet (X^k)) a b c).1, ih a b c (by omega),
      if_neg (by omega : ¬k+1=a+b+c),mul_zero,zero_add]
    simp only [ld]
    split <;> rename_i ha
    · split <;> rename_i hb
      · rw [ih (h:=by omega)]
        split_ifs <;> first | rfl | (exfalso; omega)
      · rw [ih (h:=by omega)]
        split_ifs <;> first | rfl | (exfalso; omega)
    · rw [ih (h:=by omega)]
      split_ifs <;> first | rfl | (exfalso; omega)

private noncomputable def dlin (a b c : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun P := diff (polyJet P) a b c
  map_add' P Q := by
    have e : polyJet (P+Q)=fun j h => polyJet P j h + 1*polyJet Q j h := by
      funext j h; simp [polyJet,coeff_add]
    rw [e,linearity,one_mul]
  map_smul' s P := by
    have e : polyJet (s • P)=fun j h => 0+s*polyJet P j h := by
      funext j h; simp [polyJet,coeff_smul]
    rw [e,linearity,d_zero,zero_add]
    rfl

theorem diff_poly_lead (P : ℝ[X]) (a b c : ℕ) (h : P.natDegree<a+b+c) :
    diff (polyJet P) a b c=P.coeff (a+b+c-1) := by
  change dlin a b c P=_
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' h]
  rw [map_sum]
  simp_rw [←smul_eq_C_mul,LinearMap.map_smul,smul_eq_mul]
  change (∑ i ∈ Finset.range (a+b+c),P.coeff i*diff (polyJet (X^i)) a b c)=_
  rw [Finset.sum_eq_single (a+b+c-1)]
  · rw [monomial_lead (h:=by omega),if_pos (by omega),mul_one]
  · intro j hj he
    rw [monomial_lead (h:=Finset.mem_range.mp hj),if_neg (by omega),mul_zero]
  · simp; omega

theorem diff_poly_zero (P : ℝ[X]) (a b c : ℕ) (h : P.natDegree<a+b+c-1) :
    diff (polyJet P) a b c=0 := by
  rw [diff_poly_lead P a b c (by omega),coeff_eq_zero_of_natDegree_lt h]

end NasrHermite

namespace NasrHermite

private theorem exp_slope {u v : ℝ} (hu : u ≤ 6) (hv : v ≤ 6) :
    |Real.exp u-Real.exp v| ≤ Real.exp 6 * |u-v| := by
  have one_side : ∀ a b : ℝ, a ≤ b → b ≤ 6 →
      Real.exp b - Real.exp a ≤ Real.exp 6*(b-a) := by
    intro a b h hb
    have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
    rw [←Real.exp_add, show b+(a-b)=a by ring] at t
    calc
      Real.exp b - Real.exp a ≤ Real.exp b*(b-a) := by linarith
      _ ≤ Real.exp 6*(b-a) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (sub_nonneg.mpr h)
  rcases le_total u v with h|h
  · simpa [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),abs_of_nonpos (sub_nonpos.mpr h)]
      using one_side u v h hv
  · simpa [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),abs_of_nonneg (sub_nonneg.mpr h)]
      using one_side v u h hu

theorem jet_close {x : ℝ} (hx : 0≤x) (hx' : x≤3) {j h : ℕ} (hj : j≤2) :
    |eJet x j h-iJet x j h| ≤ 2^15*|x-Real.log 10| := by
  have jpos : 0 ≤ (j:ℝ) := by positivity
  have jle : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have e3 : Real.exp 3 ≤ 32 := by
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 3]
  have e6 : Real.exp 6 ≤ 512 := by
    rw [show (6:ℝ)=(6:ℕ)*1 by norm_num,Real.exp_nat_mul]
    have small : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
    linarith [pow_le_pow_left₀ (Real.exp_pos 1).le small 6]
  have l3 : Real.log 10 ≤ 3 := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<10)).mpr
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    have low : (5/2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) low 3]
  have t := exp_slope (u:=j*x) (v:=j*Real.log 10)
    (by nlinarith [mul_nonneg jpos (sub_nonneg.mpr hx')])
    (by nlinarith [mul_nonneg jpos (sub_nonneg.mpr l3)])
  rw [Real.exp_nat_mul (Real.log 10) j,Real.exp_log (by norm_num : (0:ℝ)<10),←mul_sub,abs_mul,abs_of_nonneg jpos] at t
  have coeff := (Real.pow_div_factorial_le_exp x hx h).trans ((Real.exp_le_exp.mpr hx').trans e3)
  have cc : 0 ≤ x^h/(h.factorial:ℝ) := by positivity
  change |Real.exp (j*x)*x^h/h.factorial - 10^j*x^h/h.factorial| ≤ _
  rw [show Real.exp (j*x)*x^h/h.factorial - 10^j*x^h/h.factorial =
      (Real.exp (j*x)-10^j)*(x^h/h.factorial) by ring,abs_mul,abs_of_nonneg cc]
  calc _ ≤ (512*(2*|x-Real.log 10|))*32 :=
          mul_le_mul (t.trans (by gcongr)) coeff cc (by positivity)
       _ = _ := by ring
end NasrHermite

namespace NasrHermite

theorem central_of_nonzero
    (hnz : ∀ (x : ℝ), x ≠ 0 → ∀ m : ℕ, 0 < m →
      diff (iJet x) (m+1) m m ≠ 0 ∨ diff (iJet x) m (m+1) m ≠ 0 ∨
      diff (iJet x) m m (m+1) ≠ 0)
    (n : ℕ) (hn : 10^9 ≤ n) (j : ℤ) (hx : 0 ≤ (j:ℝ)/n) (hx' : (j:ℝ)/n ≤ 3) :
    1/(2:ℝ)^n ≤ |(j:ℝ)/n-Real.log 10| := by
  apply bound_of_row j hn hx hx'
  · intro m hm hpos
    rcases hnz _ hpos m hm with h|h|h
    · exact ⟨m+1,m,m,by omega,by omega,by omega,by omega,h⟩
    · exact ⟨m,m+1,m,by omega,by omega,by omega,by omega,h⟩
    · exact ⟨m,m,m+1,by omega,by omega,by omega,by omega,h⟩
  · intro m a b c Q hsize hdeg
    exact diff_poly_zero Q a b c (by omega)
  · intro i h hi
    exact jet_close hx hx' (by omega)

end NasrHermite

open Polynomial
namespace NasrHermite

private noncomputable def node (j : ℕ) : ℝ[X] := X-C (j:ℝ)
private noncomputable def modulus (a b c : ℕ) : ℝ[X] := node 0^a*node 1^b*node 2^c
private theorem jm (a b c : ℕ) : (modulus a b c).Monic :=
  (((monic_X_sub_C _).pow a).mul ((monic_X_sub_C _).pow b)).mul ((monic_X_sub_C _).pow c)
private theorem jd (a b c : ℕ) : (modulus a b c).natDegree=a+b+c := by
  have ne (j : ℕ) : node j≠0 := X_sub_C_ne_zero _
  rw [modulus,natDegree_mul (mul_ne_zero (pow_ne_zero _ (ne _)) (pow_ne_zero _ (ne _))) (pow_ne_zero _ (ne _)),
    natDegree_mul (pow_ne_zero _ (ne _)) (pow_ne_zero _ (ne _))]
  simp only [natDegree_pow,node,natDegree_X_sub_C,mul_one]
private theorem jc {j k : ℕ} (h : j≠k) (a b : ℕ) : IsCoprime (node j^a) (node k^b) := by
  apply IsCoprime.pow
  apply isCoprime_X_sub_C_of_isUnit_sub
  apply isUnit_iff_ne_zero.mpr
  apply sub_ne_zero.mpr; exact_mod_cast h

private theorem jet_vanish (P : ℝ[X]) (j m : ℕ) :
    node j^m ∣ P ↔ ∀ k < m, polyJet P j k=0 := by
  change _ ↔ ∀ k < m,(taylor (j:ℝ) P).coeff k=0
  rw [←X_pow_dvd_iff]
  constructor
  · rintro ⟨Q,rfl⟩
    refine ⟨taylor (j:ℝ) Q,?_⟩
    simp only [node,taylor_mul,taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  · rintro ⟨Q,e⟩
    refine ⟨taylor (-(j:ℝ)) Q,?_⟩
    have z:=congrArg (taylor (-(j:ℝ))) e
    simpa [node,taylor_taylor,taylor_mul,sub_eq_add_neg] using z

/-- All the given Taylor coefficients, including empty ranges. -/
def agrees (P : ℝ[X]) (v : ℕ → ℕ → ℝ) (a b c : ℕ) : Prop :=
  (∀ h<a,polyJet P 0 h=v 0 h) ∧
  (∀ h<b,polyJet P 1 h=v 1 h) ∧ (∀ h<c,polyJet P 2 h=v 2 h)

private theorem jet_unique {P Q : ℝ[X]} {j m : ℕ} :
    node j^m∣P-Q ↔ ∀ h < m,polyJet P j h=polyJet Q j h := by
  simp only [jet_vanish,polyJet,map_sub,coeff_sub,sub_eq_zero]

theorem jet_unicity {P Q : ℝ[X]} {v : ℕ → ℕ → ℝ} {a b c : ℕ}
    (p : agrees P v a b c) (q : agrees Q v a b c)
    (pd : P.natDegree<a+b+c) (qd : Q.natDegree<a+b+c) : P=Q := by
  have h0 := (jet_unique (P:=P) (Q:=Q) (j:=0) (m:=a)).2 (fun k hk => (p.1 k hk).trans (q.1 k hk).symm)
  have h1 := (jet_unique (P:=P) (Q:=Q) (j:=1) (m:=b)).2 (fun k hk => (p.2.1 k hk).trans (q.2.1 k hk).symm)
  have h2 := (jet_unique (P:=P) (Q:=Q) (j:=2) (m:=c)).2 (fun k hk => (p.2.2 k hk).trans (q.2.2 k hk).symm)
  have dd : modulus a b c ∣ P-Q := ((jc (by decide : 0≠2) a c).mul_left (jc (by decide : 1≠2) b c)).mul_dvd
    ((jc (by decide : 0≠1) a b).mul_dvd h0 h1) h2
  by_contra e
  have ans:=natDegree_le_of_dvd dd (sub_ne_zero.mpr e)
  rw [jd] at ans
  exact (not_lt_of_ge ans) ((natDegree_sub_le ..).trans_lt (max_lt pd qd))

private theorem two_moduli (A B P Q : ℝ[X]) (cop : IsCoprime A B) :
    ∃ R, A∣R-P ∧ B∣R-Q := by
  obtain ⟨u,v,e⟩:=cop
  refine ⟨v*B*P+u*A*Q,⟨u*(Q-P),?_⟩,⟨v*(P-Q),?_⟩⟩
  · linear_combination P*e
  · linear_combination Q*e

private noncomputable def truncation (v : ℕ → ℕ → ℝ) (j m : ℕ) : ℝ[X] :=
  taylor (-(j:ℝ)) (∑ i ∈ Finset.range m, monomial i (v j i))
private theorem trunc_jet {j m h : ℕ} (v : ℕ → ℕ → ℝ) (hm : h < m) :
    polyJet (truncation v j m) j h=v j h := by
  unfold polyJet truncation
  rw [taylor_taylor,add_neg_cancel,taylor_zero]
  simp [finsetSum_coeff,coeff_monomial,hm]

theorem interpolate (v : ℕ → ℕ → ℝ) (a b c : ℕ) (hs : 0<a+b+c) :
    ∃ P : ℝ[X], agrees P v a b c ∧ P.natDegree<a+b+c := by
  obtain ⟨R,r0,r1⟩:=two_moduli _ _ (truncation v 0 a) (truncation v 1 b) (jc (by decide : 0≠1) a b)
  obtain ⟨T,t01,t2⟩:=two_moduli _ _ R (truncation v 2 c)
    ((jc (by decide : 0≠2) a c).mul_left (jc (by decide : 1≠2) b c))
  let M:=modulus a b c
  have mono : M.Monic:=jm ..
  have nm : M≠1 := by intro e; have hh:=congrArg natDegree e; rw [natDegree_one] at hh; exact (Nat.ne_of_gt hs) ((jd ..).symm.trans hh)
  let P:=T %ₘ M
  have D : M∣P-T := by
    refine ⟨-(T /ₘ M),?_⟩
    dsimp [P]; rw [modByMonic_eq_sub_mul_div]; ring
  have t0 := (dvd_mul_right (node 0^a) (node 1^b)).trans t01
  have t1 := (dvd_mul_left (node 1^b) (node 0^a)).trans t01
  have c0 : node 0^a∣P-T := (dvd_mul_right ..).trans ((dvd_mul_right ..).trans D)
  have c1 : node 1^b∣P-T := (dvd_mul_left ..).trans ((dvd_mul_right ..).trans D)
  have c2 : node 2^c∣P-T := (dvd_mul_left ..).trans D
  have add {A X Y Z : ℝ[X]} (a:A∣X-Y) (b:A∣Y-Z) : A∣X-Z := by simpa using dvd_add a b
  refine ⟨P,⟨?_,?_,?_⟩,(natDegree_modByMonic_lt T mono nm).trans_eq (jd ..)⟩
  · intro i hi; exact (jet_unique.mp (add c0 (add t0 r0)) i hi).trans (trunc_jet v hi)
  · intro i hi; exact (jet_unique.mp (add c1 (add t1 r1)) i hi).trans (trunc_jet v hi)
  · intro i hi; exact (jet_unique.mp (add c2 t2) i hi).trans (trunc_jet v hi)
end NasrHermite

namespace NasrHermite
open Polynomial

private theorem jet_deriv (P : ℝ[X]) (j h : ℕ) :
    polyJet P.derivative j h = polyJet P j (h+1) * (h+1:ℝ) := by
  have d : taylor (j:ℝ) P.derivative = (taylor (j:ℝ) P).derivative := by
    simp [taylor_apply,derivative_comp]
  simp [polyJet,d,coeff_derivative]

private theorem iJet_succ (x : ℝ) (j h : ℕ) :
    iJet x j (h+1) * (h+1:ℝ) = x*iJet x j h := by
  simp only [iJet,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem no_perfect_of_unique
    (unique : ∀ (A B : ℝ[X]) (m : ℕ), A.natDegree < 3*m → B.natDegree < 3*m →
      (∀ j : ℕ, j < 3 → ∀ h : ℕ, h < m → polyJet A j h = polyJet B j h) → A=B)
    (x : ℝ) (hx : x≠0) (m : ℕ) (hm : 0 < m) (P : ℝ[X]) (pd : P.natDegree < 3*m)
    (h : ∀ j : ℕ, j < 3 → ∀ h : ℕ, h ≤ m → polyJet P j h = iJet x j h) : False := by
  have eq : P.derivative = C x * P := by
    apply unique _ _ m ((natDegree_derivative_le P).trans_lt (by omega))
      ((natDegree_C_mul_le x P).trans_lt pd)
    intro j hj i hi
    rw [jet_deriv,h j hj (i+1) (by omega),iJet_succ,←h j hj i hi.le]
    simp [polyJet,taylor_mul,coeff_C_mul]
  have zero : P=0 := by
    have top := congrArg (fun Q : ℝ[X] => Q.coeff P.natDegree) eq
    simp only [coeff_derivative, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _),
      zero_mul, coeff_C_mul,coeff_natDegree, eq_comm (a:=(0:ℝ)), mul_eq_zero, hx,
      false_or, leadingCoeff_eq_zero] at top
    exact top
  have bad := h 0 (by decide) 0 (by omega)
  simp [zero,polyJet,iJet] at bad
end NasrHermite

namespace NasrHermite
open Polynomial
private theorem restrict {P : ℝ[X]} {v : ℕ → ℕ → ℝ} {a b c A B C : ℕ}
    (h : agrees P v A B C) (ha:a≤A) (hb:b≤B) (hc:c≤C) : agrees P v a b c :=
  ⟨fun k hk=>h.1 k (hk.trans_le ha),fun k hk=>h.2.1 k (hk.trans_le hb),
    fun k hk=>h.2.2 k (hk.trans_le hc)⟩

private theorem read_diff (P : ℝ[X]) (v : ℕ → ℕ → ℝ) (a b c : ℕ) (h : agrees P v a b c) :
    diff (polyJet P) a b c=diff v a b c := by
  match a,b,c with
  | 0,0,0 => simp [diff]
  | a+1,0,0 => simpa only [diff] using h.1 a (by omega)
  | 0,b+1,0 => simpa only [diff] using h.2.1 b (by omega)
  | 0,0,c+1 => simpa only [diff] using h.2.2 c (by omega)
  | a+1,b+1,0 =>
    rw [diff.eq_5,diff.eq_5,read_diff P v a (b+1) 0 (restrict h (by omega) le_rfl le_rfl),
      read_diff P v (a+1) b 0 (restrict h le_rfl (by omega) le_rfl)]
  | 0,b+1,c+1 =>
    rw [diff.eq_6,diff.eq_6,read_diff P v 0 b (c+1) (restrict h le_rfl (by omega) le_rfl),
      read_diff P v 0 (b+1) c (restrict h le_rfl le_rfl (by omega))]
  | a+1,b,c+1 =>
    rw [diff.eq_7,diff.eq_7,read_diff P v a b (c+1) (restrict h (by omega) le_rfl le_rfl),
      read_diff P v (a+1) b c (restrict h le_rfl le_rfl (by omega))]
termination_by a+b+c

private theorem short_interp (v : ℕ → ℕ → ℝ) (a b c : ℕ) (hp : 1<a+b+c)
    (zero : diff v a b c=0) : ∃ P, agrees P v a b c ∧ P.natDegree<a+b+c-1 := by
  obtain ⟨P,h,d⟩:=interpolate v a b c (by omega)
  refine ⟨P,h,?_⟩
  have e : P.coeff (a+b+c-1)=0 := (diff_poly_lead P a b c d).symm.trans ((read_diff P v a b c h).trans zero)
  by_contra! ng
  have de : a+b+c-1=P.natDegree := by omega
  rw [de,coeff_natDegree,leadingCoeff_eq_zero] at e
  subst P; simp at ng; omega

theorem some_nonzero (x : ℝ) (hx : x≠0) (m : ℕ) (hm : 0 < m) :
    diff (iJet x) (m+1) m m≠0 ∨ diff (iJet x) m (m+1) m≠0 ∨ diff (iJet x) m m (m+1)≠0 := by
  by_contra! z
  obtain ⟨P,hP,dp⟩:=short_interp _ _ _ _ (by omega) z.1
  obtain ⟨Q,hQ,dq⟩:=short_interp _ _ _ _ (by omega) z.2.1
  obtain ⟨R,hR,dr⟩:=short_interp _ _ _ _ (by omega) z.2.2
  have bP : agrees P (iJet x) m m m := restrict hP (by omega) le_rfl le_rfl
  have bQ : agrees Q (iJet x) m m m := restrict hQ le_rfl (by omega) le_rfl
  have bR : agrees R (iJet x) m m m := restrict hR le_rfl le_rfl (by omega)
  obtain rfl := jet_unicity bP bQ (by omega) (by omega)
  obtain rfl := jet_unicity bP bR (by omega) (by omega)
  apply no_perfect_of_unique _ x hx m hm P (by omega)
  · intro j hj n hn
    interval_cases j
    · exact hP.1 n (by omega)
    · exact hQ.2.1 n (by omega)
    · exact hR.2.2 n (by omega)
  · intro A B m a b h
    apply jet_unicity (v:=polyJet B) (a:=m) (b:=m) (c:=m)
    · exact ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide)⟩
    · exact ⟨fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩
    · omega
    · omega
end NasrHermite

namespace NasrHermite

/-- Weak exponential separation of the logarithm of ten from rational numbers. -/
theorem central (n : ℕ) (hn : 10^9 ≤ n) (j : ℤ)
    (hx : 0 ≤ (j:ℝ)/n) (hx' : (j:ℝ)/n ≤ 3) :
    1/(2:ℝ)^n ≤ |(j:ℝ)/n-Real.log 10| :=
  central_of_nonzero some_nonzero n hn j hx hx'

end NasrHermite

namespace NasrFinite

private def partialLog (x : ℚ) (s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range s, x^(i+1)/(i+1)

private theorem partial_bound (x : ℚ) (s : ℕ) (hx : 0 ≤ x) (h1 : x < 1) :
    |(partialLog x s : ℝ) + Real.log (1-(x : ℝ))| ≤
      ((x^(s+1)/(1-x) : ℚ):ℝ) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := (x:ℝ))
    (by rw [abs_of_nonneg (by exact_mod_cast hx)]; exact_mod_cast h1) s
  simp only [abs_of_nonneg (show 0 ≤ (x:ℝ) by exact_mod_cast hx)] at h
  simpa [partialLog] using h

private theorem squeeze_logs {a b u v e f L low high : ℝ}
    (ha : |a+u| ≤ e) (hb : |b+v| ≤ f) (eqn : -3*u-v=L)
    (hl : low < 3*(a-e)+(b-f)) (hh : 3*(a+e)+(b+f)<high) :
    low < L ∧ L < high := by
  rcases abs_le.mp ha with ⟨a₁,a₂⟩
  rcases abs_le.mp hb with ⟨b₁,b₂⟩
  constructor <;> linarith

/-- An interval for log 10 with rational endpoints and width 10⁻²³. -/
theorem log_band :
    (230258509299404568401799 : ℝ)/10^23 < Real.log 10 ∧
      Real.log 10 < (230258509299404568401800 : ℝ)/10^23 := by
  let x : ℚ := 1/2
  let y : ℚ := 1/5
  let a := partialLog x 90
  let b := partialLog y 40
  let ea := x^91/(1-x)
  let eb := y^41/(1-y)
  have hlo : (230258509299404568401799:ℚ)/10^23 < 3*(a-ea)+(b-eb) := by decide +kernel
  have hhi : 3*(a+ea)+(b+eb) < (230258509299404568401800:ℚ)/10^23 := by decide +kernel
  have ha : |(a:ℝ) + Real.log (1-(x:ℝ))| ≤ (ea:ℝ) := partial_bound x 90 (by norm_num [x]) (by norm_num [x])
  have hb : |(b:ℝ) + Real.log (1-(y:ℝ))| ≤ (eb:ℝ) := partial_bound y 40 (by norm_num [y]) (by norm_num [y])
  have ab : -3*Real.log (1-(x:ℝ))-Real.log (1-(y:ℝ))=Real.log 10 := by
    have h : ((1-(x:ℝ))^3*(1-(y:ℝ)))⁻¹ = 10 := by norm_num [x,y]
    rw [←h,Real.log_inv,Real.log_mul (by norm_num [x]) (by norm_num [y]),Real.log_pow]
    ring
  have low := (Rat.cast_lt (K := ℝ)).mpr hlo
  have high := (Rat.cast_lt (K := ℝ)).mpr hhi
  push_cast at low high
  exact squeeze_logs ha hb ab low high

end NasrFinite

namespace NasrHermite

theorem all_dyadic_gap
    (central : ∀ (n : ℕ), 10^9 ≤ n → ∀ j : ℤ,
      0 ≤ (j:ℝ)/(n:ℝ) → (j:ℝ)/(n:ℝ) ≤ 3 →
      1/(2:ℝ)^n ≤ |(j:ℝ)/(n:ℝ) - Real.log 10|) :
    ∀ n : ℕ, 10^9 ≤ n → ∀ j : ℤ,
      1/(2:ℝ)^n ≤ |Real.log 10 - (j:ℝ)/(n:ℝ)| := by
  intro n hn j
  have half : 1/(2:ℝ)^n ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 1≤n by omega))
  by_cases lo : 0 ≤ (j:ℝ)/(n:ℝ)
  · by_cases hi : (j:ℝ)/(n:ℝ) ≤ 3
    · rw [abs_sub_comm]; exact central n hn j lo hi
    · rw [abs_sub_comm, abs_of_pos (by linarith [NasrFinite.log_band.2] :
           0 < (j:ℝ)/(n:ℝ) - Real.log 10)]
      linarith [NasrFinite.log_band.2, half]
  · rw [abs_of_pos (by linarith [NasrFinite.log_band.1] : 0 < Real.log 10 - (j:ℝ)/(n:ℝ))]
    linarith [NasrFinite.log_band.1, half]
theorem weak_gap_of_central
    (central : ∀ (n : ℕ), 10^9 ≤ n → ∀ j : ℤ,
      0 ≤ (j:ℝ)/(n:ℝ) → (j:ℝ)/(n:ℝ) ≤ 3 →
      1/(2:ℝ)^n ≤ |(j:ℝ)/(n:ℝ) - Real.log 10|) :
    ∀ n : ℕ, 10^9 ≤ n → ∀ j : ℤ,
      Real.exp (-(n:ℝ)) ≤ |Real.log 10 - (j:ℝ)/(n:ℝ)| := by
  intro n hn j
  have small : Real.exp (-(n:ℝ)) ≤ 1/(2:ℝ)^n := by
    rw [Real.exp_neg, ← one_div, show (n:ℝ) = n*(1:ℝ) by ring, Real.exp_nat_mul]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) n)
  exact small.trans (all_dyadic_gap central n hn j)
end NasrHermite

namespace NasrHermite

theorem separation_of_central
    (central : ∀ (n : ℕ), 10^9 ≤ n → ∀ j : ℤ,
      0 ≤ (j:ℝ)/(n:ℝ) → (j:ℝ)/(n:ℝ) ≤ 3 →
      1/(2:ℝ)^n ≤ |(j:ℝ)/(n:ℝ) - Real.log 10|) :
    ∀ n : ℕ, 10^9 ≤ n → ∀ j : ℤ,
      9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10 - (j:ℝ)| := by
  intro n hn j
  have gap := all_dyadic_gap central n hn j
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have h5 : ∀ t : ℕ, 2 ≤ t → 9*t < 5^t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have big : 9*(n:ℝ) < (5:ℝ)^n := by exact_mod_cast h5 n (by omega)
  have margin : 9*(n:ℝ)^2 / (10:ℝ)^n < (n:ℝ)*(1/(2:ℝ)^n) := by
    rw [show (10:ℝ)=2*5 by norm_num,mul_pow, div_lt_iff₀ (by positivity)]
    field_simp
    nlinarith [mul_lt_mul_of_pos_right big np]
  have eqn : |(n:ℝ)*Real.log 10-(j:ℝ)|=(n:ℝ)*|Real.log 10-(j:ℝ)/(n:ℝ)| := by
    calc _ = |(n:ℝ)*(Real.log 10 - (j:ℝ)/(n:ℝ))| := by congr 1; field_simp
         _ = _ := by rw [abs_mul, abs_of_pos np]
  rw [eqn]
  exact margin.trans_le (mul_le_mul_of_nonneg_left gap np.le)
end NasrHermite

namespace RootDigits
open Real

theorem log_div_antitone : AntitoneOn (fun x : ℝ => Real.log x/x) (Set.Ici 10) :=
  Real.log_div_self_antitoneOn.mono (Set.Ici_subset_Ici.mpr (by linarith [Real.exp_one_lt_three]))

private theorem exp_upper {y : ℝ} (hy : 0≤y) (hy' : y≤1) :
    Real.exp y ≤ 1+y+y^2 := by
  have h:=Real.exp_bound' (n:=2) hy hy' (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  nlinarith [sq_nonneg y]

theorem root_bounds {t b : ℝ} (ht : 10≤t) (hb : 0≤b) (hb' : b≤Real.log t) :
    t+Real.log t-(Real.log t)^2/t ≤ t*Real.exp (Real.log (t+b)/(t+b)) ∧
    t*Real.exp (Real.log (t+b)/(t+b)) ≤ t+Real.log t+(Real.log t)^2/t := by
  have tp : 0<t := by linarith
  have xp : 0<t+b := by linarith
  have lp : 0≤log t := hb.trans hb'
  have ld : log t≤log (t+b) := Real.log_le_log tp (by linarith)
  constructor
  · calc
      _ ≤ t*(1+log t/(t+b)) := by
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hb') (mul_nonneg lp tp.le),
          mul_nonneg (sq_nonneg (log t)) hb]
      _ ≤ t*(1+log (t+b)/(t+b)) := by gcongr
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp (Real.log (t+b)/(t+b))]
  · have anti : log (t+b)/(t+b) ≤ log t/t :=
      log_div_antitone ht (show 10≤t+b by linarith) (by linarith)
    have ub : log t/t≤1 := (div_le_one tp).mpr (by linarith [Real.log_le_sub_one_of_pos tp])
    calc
      _ ≤ t*Real.exp (log t/t) := by gcongr
      _ ≤ t*(1+log t/t+(log t/t)^2) := by gcongr; exact exp_upper (by positivity) ub
      _ = _ := by field_simp
end RootDigits

namespace RootDigits
open OMA.S_oeis_a334168

def inBlock (m n : ℕ) : Prop := 10^n ≤ m ∧ m < 10^(n+1)

def hit (m n : ℕ) : Prop :=
  (m:ℝ) ≤ (10:ℝ)^n * Real.exp (Real.log m/m) ∧
  (10:ℝ)^n * Real.exp (Real.log m/m) < (m:ℝ)+1

theorem block_length {m n : ℕ} (h : inBlock m n) :
    (Nat.digits 10 m).length = n+1 := by
  have hl := (Nat.lt_digits_length_iff (by decide : 1 < 10) m).2 h.1
  have hu := (Nat.digits_length_le_iff (by decide : 1 < 10) m).2 h.2
  omega

theorem source_iff {m n : ℕ} (h : inBlock m n) : P m ↔ hit m n := by
  have hm : 0 < m := lt_of_lt_of_le (by positivity : 0 < 10^n) h.1
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have ep : Real.exp (Real.log m / m) ^ m = (m:ℝ) := by
    rw [← Real.exp_nat_mul, show (m:ℝ)*(Real.log m/m)=Real.log m by field_simp, Real.exp_log hmr]
  have power : ((10:ℝ)^n * Real.exp (Real.log m/m))^m = (m:ℝ)*((10:ℝ)^n)^m := by
    rw [mul_pow, ep, mul_comm]
  unfold P hit
  rw [block_length h, Nat.add_sub_cancel]
  rw [← pow_le_pow_iff_left₀ (by positivity : (0:ℝ) ≤ m) (by positivity) hm.ne',
    ← pow_lt_pow_iff_left₀ (by positivity) (by positivity : (0:ℝ) ≤ m+1) hm.ne',power]
  exact_mod_cast Iff.rfl

theorem hit_unique {x y n : ℕ} (hx : inBlock x n) (hy : inBlock y n)
    (hitx : hit x n) (hity : hit y n) : x = y := by
  have shared : ∀ a b : ℕ, inBlock a n → inBlock b n → hit a n → hit b n → ¬ a < b := by
    intro a b ha hb fa fb hab
    by_cases hn : n = 0
    · subst n
      have ha' := (source_iff ha).2 fa
      have hb' := (source_iff hb).2 fb
      have small : ∀ m : ℕ, inBlock m 0 → P m → m = 1 := by
        intro m h hp
        have lm := h.1
        have um := h.2
        norm_num at lm um
        interval_cases m <;> first | rfl | exact absurd hp (by unfold P; decide)
      exact (Nat.ne_of_lt hab) ((small a ha ha').trans (small b hb hb').symm)
    · have ht : 10 ≤ (10:ℕ)^n := by
        simpa using Nat.pow_le_pow_right (by decide : 0<10) (show 1≤n by omega)
      have ra : (10:ℝ) ≤ a := by exact_mod_cast ht.trans ha.1
      have rb : (10:ℝ) ≤ b := by exact_mod_cast ht.trans hb.1
      have ab : (a:ℝ)+1 ≤ b := by exact_mod_cast hab
      have hlog := log_div_antitone ra rb (by linarith : (a:ℝ)≤b)
      have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) (by positivity : 0 ≤ (10:ℝ)^n)
      exact False.elim ((not_lt_of_ge (fb.1.trans hm)) (fa.2.trans_le ab))
  exact le_antisymm (Nat.le_of_not_gt (shared y x hy hx hity hitx))
    (Nat.le_of_not_gt (shared x y hx hy hitx hity))

end RootDigits

namespace RootDigits
open OMA.S_oeis_a334168

theorem enumeration (f : ℕ → ℕ) (width : ∀ n, inBlock (f n) n) (hf : ∀ n, hit (f n) n) :
    ∀ n, Nat.nth P n = f n := by
  have mono : StrictMono f := strictMono_nat_of_lt_succ fun n =>
    (width n).2.trans_le (width (n+1)).1
  have value : ∀ n, P (f n) := fun n => (source_iff (width n)).2 (hf n)
  have infinite : (Set.ofPred P).Infinite :=
    (Set.infinite_range_of_injective mono.injective).mono (by rintro _ ⟨i,rfl⟩; exact value i)
  have eligible : ∀ i : ℕ, ∀ hfin : (Set.ofPred P).Finite, i < hfin.toFinset.card :=
    fun _ hfin => (infinite hfin).elim
  apply fun n => Eq.symm (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p:=P) f ?_ (fun i _ => value i)
    (mono.strictMonoOn _) (eligible n))
  intro m hp
  have pm : P m := hp
  have mpos : m ≠ 0 := by
    rintro rfl
    exact absurd pm (by unfold P; decide)
  let n := (Nat.digits 10 m).length - 1
  have hlength : 0 < (Nat.digits 10 m).length := by
    have p := (Nat.lt_digits_length_iff (k:=0) (by decide : 1 < 10) m).2
    apply p
    simp; omega
  have lens : n + 1 = (Nat.digits 10 m).length := by dsimp [n]; omega
  have hm : inBlock m n := by
    refine ⟨?_,?_⟩
    · apply (Nat.lt_digits_length_iff (by decide : 1 < 10) m).1
      omega
    · rw [lens]; exact Nat.lt_base_pow_length_digits (by decide)
  exact ⟨n, eligible n, hit_unique (width n) hm (hf n) ((source_iff hm).1 pm)⟩

end RootDigits

namespace RootDigits
open Real
noncomputable def cand (n : ℕ) : ℕ := 10^n+⌊(n:ℝ)*Real.log 10⌋₊
def Sep : Prop := ∀ n : ℕ, 2≤n → ∀ j : ℤ,
  9*(n:ℝ)^2/(10:ℝ)^n < |(n:ℝ)*Real.log 10-(j:ℝ)|

theorem log_ten_interval : 2<Real.log 10 ∧ Real.log 10<3 := by
  constructor
  · apply (Real.lt_log_iff_exp_lt (by norm_num : (0:ℝ)<10)).2
    rw [show (2:ℝ)=(2:ℕ)*1 by norm_num,Real.exp_nat_mul]
    calc _ ≤ (3:ℝ)^2 := by gcongr; exact Real.exp_one_lt_three.le
         _ < _ := by norm_num
  · apply (Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ)<10)).2
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num,Real.exp_nat_mul]
    calc _ < (5/2:ℝ)^3 := by norm_num
         _ ≤ _ := by gcongr; linarith [Real.exp_one_gt_d9]

private theorem cand_one : cand 1=12 := by
  have f : ⌊Real.log 10⌋₊=2 := (Nat.floor_eq_iff <| by linarith [log_ten_interval.1]).mpr
    ⟨log_ten_interval.1.le,by norm_num; exact log_ten_interval.2⟩
  norm_num [cand,f]

private theorem ten_root {u n : ℕ} (hu : 0<u) (hn : 0<n)
    (lower : 12^n≤10^n*u) (upper : 10^n*u<13^n) :
    12≤10*Real.exp (Real.log (u:ℝ)/n) ∧ 10*Real.exp (Real.log (u:ℝ)/n)<13 := by
  have hn' : (n:ℝ)≠0 := by positivity
  have eqn : (10*Real.exp (Real.log (u:ℝ)/n))^n = (10:ℝ)^n*u := by
    rw [mul_pow,←Real.exp_nat_mul,show (n:ℝ)*(Real.log (u:ℝ)/n)=Real.log u by field_simp,
      Real.exp_log (by positivity)]
  constructor
  · apply (pow_le_pow_iff_left₀ (by norm_num : (0:ℝ)≤12) (by positivity) hn.ne').mp
    rw [eqn]; exact_mod_cast lower
  · apply (pow_lt_pow_iff_left₀ (by positivity) (by norm_num : (0:ℝ)≤13) hn.ne').mp
    rw [eqn]; exact_mod_cast upper

private theorem separated {n : ℕ} (sep : Sep) (hn : 2≤n) {v : ℝ}
    (hv : 0≤v) (hv' : v≤(n:ℝ)*Real.log 10) :
    (cand n:ℝ) ≤ (10:ℝ)^n*Real.exp (Real.log ((10:ℝ)^n+v)/((10:ℝ)^n+v)) ∧
    (10:ℝ)^n*Real.exp (Real.log ((10:ℝ)^n+v)/((10:ℝ)^n+v)) < (cand n:ℝ)+1 := by
  let L:=(n:ℝ)*Real.log 10
  let t:=(10:ℝ)^n
  let b:=⌊L⌋₊
  have tp : 0<t := by dsimp [t]; positivity
  have lp : 0≤L := hv.trans hv'
  have floorL : (b:ℝ)≤L := Nat.floor_le lp
  have ceilL : L<(b:ℝ)+1 := Nat.lt_floor_add_one L
  have ht : 10≤t := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (show 1≤n by omega))
  have logt : Real.log t=L := Real.log_pow ..
  have bb:=root_bounds (t:=t) (b:=v) ht hv (by simpa only [logt] using hv')
  rw [logt] at bb
  have sq : L^2/t ≤ 9*(n:ℝ)^2/t := by
    apply div_le_div_of_nonneg_right _ tp.le
    have L3 : L≤3*n := by
      dsimp [L]; nlinarith [mul_nonneg (show (0:ℝ)≤n by positivity) (sub_nonneg.mpr log_ten_interval.2.le)]
    nlinarith [mul_nonneg (sub_nonneg.mpr L3) (show 0≤3*(n:ℝ)+L by positivity)]
  have lo:=sep n hn (b:ℤ)
  change 9*(n:ℝ)^2/t < |L-((b:ℤ):ℝ)| at lo
  push_cast at lo
  rw [abs_of_nonneg (sub_nonneg.mpr floorL)] at lo
  have hi:=sep n hn ((b:ℤ)+1)
  change 9*(n:ℝ)^2/t < |L-(((b:ℤ)+1:ℤ):ℝ)| at hi
  push_cast at hi
  rw [abs_of_neg (sub_neg.mpr ceilL)] at hi
  have c : (cand n:ℝ)=t+b := by simp [cand,t,b,L]
  change (cand n:ℝ)≤t*Real.exp (Real.log (t+v)/(t+v)) ∧ t*Real.exp (Real.log (t+v)/(t+v))<(cand n:ℝ)+1
  rw [c]
  exact ⟨by linarith [bb.1],by linarith [bb.2]⟩

theorem root_hits (sep : Sep) (n : ℕ) :
    (cand n:ℝ) ≤ (10:ℝ)^n*Real.exp (Real.log (cand n)/(cand n)) ∧
    (10:ℝ)^n*Real.exp (Real.log (cand n)/(cand n)) < (cand n:ℝ)+1 := by
  match n with
  | 0 => norm_num [cand]
  | 1 => rw [cand_one]; norm_num only [Nat.cast_ofNat,pow_one]
         exact_mod_cast ten_root (u:=12) (n:=12) (by decide) (by decide) (by decide) (by decide)
  | n+2 =>
    let L:=((n+2:ℕ):ℝ)*Real.log 10
    let b:=⌊L⌋₊
    have lp : 0≤L := by dsimp [L]; positivity
    have c : (10:ℝ)^(n+2)+(b:ℝ)=(cand (n+2):ℝ) := by simp [b,L,cand]
    simpa only [c] using separated (n:=n+2) sep (by omega) (v:=(b:ℝ)) (by positivity) (Nat.floor_le lp)

theorem outer_floor (sep : Sep) (n : ℕ) :
    cand n=⌊(10:ℝ)^((n:ℝ)/(10:ℝ)^n)*(10:ℝ)^n⌋₊ := by
  apply Eq.symm
  apply (Nat.floor_eq_iff (by positivity)).mpr
  rw [Real.rpow_def_of_pos (by norm_num),mul_comm (Real.exp _)]
  match n with
  | 0 => norm_num [cand]
  | 1 =>
    rw [cand_one]; norm_num only [Nat.cast_ofNat,pow_one,one_div]
    convert ten_root (u:=10) (n:=10) (by decide) (by decide) (by decide) (by decide) using 1 <;> norm_num [div_eq_mul_inv]
  | n+2 =>
    have h:=separated (n:=n+2) sep (by omega) (v:=0) (by norm_num) (by positivity)
    simp only [add_zero, Real.log_pow] at h
    convert h using 1 <;> ring_nf
end RootDigits

namespace RootDigits
open OMA.S_oeis_a334168

theorem cand_width (n : ℕ) : inBlock (cand n) n := by
  have bound : Real.log ((10:ℝ)^n) < (10:ℝ)^n := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (10:ℝ)^n)]
  rw [Real.log_pow] at bound
  have f : ⌊(n:ℝ)*Real.log 10⌋₊ < (10:ℕ)^n := by
    apply (Nat.floor_lt (by positivity : 0 ≤ (n:ℝ)*Real.log 10)).mpr
    exact_mod_cast bound
  unfold inBlock cand
  rw [pow_succ]
  omega

theorem solution_of_sep (sep : Sep) : type_of% @OMA.S_oeis_a334168.main := by
  have eqn := enumeration cand cand_width (root_hits sep)
  constructor
  · intro n hn
    exact eqn (n-1) |>.trans (by
      unfold cand
      rw [Nat.cast_sub hn]
      norm_num)
  · intro n
    simpa [a] using (eqn n).trans (outer_floor sep n)
end RootDigits

namespace NasrFinite

private theorem small (n : ℕ) (hn : 2 ≤ n) (hn' : n < 16) (j : ℤ) :
    9*(n:ℝ)^2/10^n < |(n:ℝ)*Real.log 10-j| := by
  let k := n*23025/10000
  have h : (k:ℝ)+9*(n:ℝ)^2/10^n < (n:ℝ)*23025/10000 ∧
      (n:ℝ)*23026/10000 + 9*(n:ℝ)^2/10^n < k+1 := by
    dsimp [k]
    interval_cases n <;> norm_num
  have hl : 23025/10000 < Real.log 10 := by linarith only [log_band.1]
  have hu : Real.log 10 < 23026/10000 := by linarith only [log_band.2]
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have lo := mul_lt_mul_of_pos_left hl np
  have hi := mul_lt_mul_of_pos_left hu np
  by_cases hj : j ≤ (k:ℤ)
  · have hj' : (j:ℝ) ≤ (k:ℝ) := by exact_mod_cast hj
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [lo,h.1,hj']
  · have hj' : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (by omega : (k:ℤ)+1≤j)
    apply lt_of_lt_of_le _ (neg_le_abs _)
    linarith only [hi,h.2,hj']

private theorem rate (n : ℕ) (hn : 16 ≤ n) :
    1704129202836 * n^2 < 10^n := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h : (k+1)^2 ≤ 10*k^2 := by nlinarith [Nat.zero_le ((k-1)^2)]
    calc
      1704129202836*(k+1)^2 ≤ 1704129202836*(10*k^2) := Nat.mul_le_mul_left _ h
      _ = (1704129202836*k^2)*10 := by ring
      _ < 10^k*10 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ = 10^(k+1) := (pow_succ ..).symm

private theorem copr_region {a b x : ℤ} (j : ℤ) (hb : IsCoprime b a) (hx : 0 < x) (hl : x < b) :
    x*a-j*b ≠ 0 := by
  intro e
  have div : b ∣ x*a := ⟨j, (sub_eq_zero.mp e).trans (mul_comm j b)⟩
  exact (not_le.mpr hl) (Int.le_of_dvd hx (hb.dvd_of_dvd_mul_right div))
private theorem concrete_copr : IsCoprime (94673844602:ℤ) 217994583277 :=
  ⟨-86840968031,37714553219,by norm_num⟩
private theorem det_nonzero (n : ℕ) (j : ℤ) (hn : 0<n) (hu : n<10^9) :
    (n:ℤ)*217994583277 - j*94673844602 ≠ 0 := by
  apply copr_region j concrete_copr (by exact_mod_cast hn)
  exact_mod_cast (hu.trans (by decide : (10:ℕ)^9 < 94673844602))

/-- Finite separation for all integers j, including coincident reduced numerators. -/
theorem finite_separation (n : ℕ) (hn : 2 ≤ n) (hu : n < 10^9) (j : ℤ) :
    9*(n:ℝ)^2/10^n < |(n:ℝ)*Real.log 10-j| := by
  by_cases h : n<16
  · exact small n hn h j
  have hstep := rate n (by omega)
  have step : 9*(n:ℝ)^2/(10:ℝ)^n < 1/(2*94673844602) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have : (1704129202836:ℝ)*n^2 < (10:ℝ)^n := by exact_mod_cast hstep
    linarith only [this]
  have err : |94673844602*Real.log 10-217994583277| < 1/(2*10^9) := by
    rw [abs_lt]
    constructor <;> linarith only [log_band.1,log_band.2]
  apply step.trans_le
  by_contra! too_small
  have H : |(n:ℝ)*217994583277-j*94673844602| < 1 := by
    have det : (n:ℝ)*217994583277-j*94673844602 =
        94673844602*(n*Real.log 10-j)-n*(94673844602*Real.log 10-217994583277) := by ring
    rw [det]
    have A := abs_sub_le (94673844602*((n:ℝ)*Real.log 10-j)) 0
      ((n:ℝ)*(94673844602*Real.log 10-217994583277))
    simp only [sub_zero,zero_sub,abs_neg,abs_mul] at A
    simp only [abs_of_nonneg (by norm_num : 0≤(94673844602:ℝ)),
      abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)] at A
    have t₁ := mul_lt_mul_of_pos_left too_small (by norm_num : 0<(94673844602:ℝ))
    have t₂ := mul_lt_mul_of_pos_left err (by exact_mod_cast (by omega : 0<n) : (0:ℝ)<n)
    have nlt : (n:ℝ) < 10^9 := by exact_mod_cast hu
    linarith only [A,t₁,t₂,nlt]
  have smallZ : |(n:ℤ)*217994583277-j*94673844602| < 1 := by exact_mod_cast H
  exact (not_lt.mpr (Int.add_one_le_iff.mpr (abs_pos.mpr (det_nonzero n j (by omega) hu)))) smallZ

end NasrFinite

theorem OMA.solution : type_of% @OMA.S_oeis_a334168.main := by
  apply RootDigits.solution_of_sep
  intro n hn j
  by_cases h : n < 10^9
  · exact NasrFinite.finite_separation n hn h j
  · exact NasrHermite.separation_of_central NasrHermite.central n (by omega) j
