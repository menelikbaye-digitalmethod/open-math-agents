import OMAStatements.S_mo_405593
import Mathlib

/-!
# The multiplication-table polynomials

For a root of unity of order m, reflection of the two finite sine sums gives a
strict sign at the canonical embedding unless m divides n or n+1. This yields
the exact list of cyclotomic factors of every rational shift of the polynomial.

The Mahler measure bound H1, Kronecker's theorem and the unshifted exclusion
then force every nonconstant monic integral factor to have constant term greater
than one. Positivity on the real interval starting at -1 gives the sign.
Since the coefficient of X is one, the two constants in a proper factorization
are coprime. For each remaining split of 2n+1, H2 requests a finite-field
obstruction to the proposed degree and constant of the smaller-degree factor.
For even n, every real polynomial divisor defined over the rationals has even
degree, which removes odd candidate degrees. H2 has no cases when 2n+1 is a
prime power.

Source: https://mathoverflow.net/questions/405593 . The previous desk note by
@samyycX recorded the unshifted cyclotomic exclusion and a house bound.
-/
-- Credit: @masmt555


namespace Erdos405593
open Finset Polynomial OMA.S_mo_405593

theorem eval_real (n : ℕ) (x : ℝ) :
    (erdosPoly n).aeval x=∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (x^i)^j := by
  simp [erdosPoly,pow_mul]

theorem even_positive {n : ℕ} (hn : Even n) (x : ℝ) : 0 < (erdosPoly n).aeval x := by
  rw [eval_real]
  apply sum_pos (fun i _ => (hn.add_one).geom_sum_pos) (by simp)

theorem positive_of_neg_one_le {n : ℕ} {x : ℝ} (hx : -1 ≤ x) :
    0 < (erdosPoly n).aeval x := by
  by_cases z : 0 ≤ x
  · rw [eval_real]
    exact sum_pos (fun i _ => geom_sum_pos (pow_nonneg z i) (Nat.succ_ne_zero n)) (by simp)
  rw [eval_real]
  apply Finset.sum_pos' ?_ ⟨0,by simp,by simp; positivity⟩
  intro i _
  have ax : |x| ≤ 1 := abs_le.mpr ⟨hx,by linarith⟩
  have low : -1 ≤ x^i := (abs_le.mp (show |x^i| ≤ 1 by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) ax)).1
  exact le_of_not_gt (fun bad => not_lt_of_ge (by linarith : 0 ≤ x^i+1) ((geom_sum_neg_iff (n:=n+1) (by omega)).mp bad).2)

theorem odd_real_root (P : ℝ[X]) (hd : Odd P.natDegree) : ∃ x, P.eval x=0 := by
  have aux (p : ℝ[X]) (hp : Odd p.natDegree) (hl : 0≤p.leadingCoeff) : ∃ x, p.eval x=0 := by
    have hdeg : 0<p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hp.pos
    have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hl
    have hl' : (p.comp (-X)).leadingCoeff = -p.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by simp)]
      simp [hp.neg_one_pow]
    have hb := (p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos (by simpa using hdeg)
      (by rw [hl']; linarith)
    obtain ⟨a,ha⟩ := (hb.eventually_le_atBot 0).exists
    obtain ⟨b,hb'⟩ := (ht.eventually_ge_atTop 0).exists
    have neg : p.eval (-a) ≤ 0 := by simpa using ha
    exact intermediate_value_univ (-a) b p.continuous ⟨neg,hb'⟩
  by_cases h : 0≤P.leadingCoeff
  · exact aux P hd h
  · obtain ⟨x,hx⟩ := aux (-P) (by simpa using hd) (by simp; linarith)
    exact ⟨x,by simpa using hx⟩

theorem even_degree_of_factor {n : ℕ} (hn : Even n) (g : ℚ[X]) (hg : g ∣ erdosPoly n) :
    Even g.natDegree := by
  by_contra h
  have odd := Nat.not_even_iff_odd.mp h
  let G := g.map (algebraMap ℚ ℝ)
  have hG : Odd G.natDegree := by simpa [G,Polynomial.natDegree_map] using odd
  obtain ⟨x,hx⟩ := odd_real_root G hG
  obtain ⟨f,hf⟩ := hg
  have he := even_positive hn x
  rw [hf,map_mul] at he
  have hz : g.aeval x=0 := by simpa [G,Polynomial.IsRoot,Polynomial.eval_map_algebraMap] using hx
  simp [hz] at he

theorem erdos_top_coeff (n : ℕ) (hn : 0<n) : (erdosPoly n).coeff (n*n)=1 := by
  unfold erdosPoly
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem n (by simp)]
  · rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem n (by simp)]
    · simp
    · intro j hj hjn
      have b : j<n := by have := Finset.mem_range.mp hj; omega
      have e := Nat.mul_lt_mul_of_pos_left b hn
      simp [Polynomial.coeff_X_pow,ne_of_gt e]
  · intro i hi hin
    rw [Polynomial.finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have bi : i<n := by have := Finset.mem_range.mp hi; omega
    have bj : j≤n := by have := Finset.mem_range.mp hj; omega
    have e := (Nat.mul_le_mul_left i bj).trans_lt (Nat.mul_lt_mul_of_pos_right bi hn)
    simp [Polynomial.coeff_X_pow,ne_of_gt e]

theorem erdos_natDegree (n : ℕ) (hn : 0<n) : (erdosPoly n).natDegree=n*n := by
  have top := erdos_top_coeff n hn
  apply le_antisymm _ (Polynomial.le_natDegree_of_ne_zero (top.trans_ne (by decide)))
  unfold erdosPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  simpa using Nat.mul_le_mul (show i≤n by have := Finset.mem_range.mp hi; omega)
    (show j≤n by have := Finset.mem_range.mp hj; omega)

theorem erdos_monic (n : ℕ) : (erdosPoly n).Monic := by
  cases n with
  | zero => simp [erdosPoly]
  | succ k =>
    change (erdosPoly (k+1)).coeff (erdosPoly (k+1)).natDegree = 1
    rw [erdos_natDegree (k+1) (by omega)]
    exact erdos_top_coeff (k+1) (by omega)

end Erdos405593


namespace Erdos405593
open Real Finset
open scoped BigOperators

theorem row_product (r : ℕ) (x : ℝ) :
    sin x*(∑ j ∈ Icc 1 r, sin ((2*x)*j))=sin ((r:ℝ)*x)*sin (((r:ℝ)+1)*x) := by
  have seteq : Icc 1 r = (range (r+1)).erase 0 := by ext i; simp; omega
  have h := Real.sin_mul_sum_sin (r+1) (2*x) 0
  simp only [Nat.cast_add,Nat.cast_one,add_zero,add_sub_cancel_right] at h
  rw [show 2*x/2=x by ring,show ((r:ℝ)+1)*(2*x)/2=((r:ℝ)+1)*x by ring,
    show (r:ℝ)*(2*x)/2=(r:ℝ)*x by ring,mul_comm (sin (((r:ℝ)+1)*x))] at h
  rw [seteq,Finset.sum_erase (f := fun j : ℕ => sin ((2*x)*j)) _ (by simp : sin ((2*x)*(0:ℕ))=0)]
  exact h

theorem row_lower (r : ℕ) {x : ℝ} (hx : 0<x) (hu : x≤π/2) :
    -x/2 ≤ ∑ j ∈ Icc 1 r, sin ((2*x)*j) := by
  have prod := row_product r x
  have diff := Real.cos_sub_cos x ((2*(r:ℝ)+1)*x)
  rw [show (x+(2*(r:ℝ)+1)*x)/2=((r:ℝ)+1)*x by ring,
      show (x-(2*(r:ℝ)+1)*x)/2= -((r:ℝ)*x) by ring,sin_neg] at diff
  have c : 1/2 ≤ cos (x/2) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
  have s : 0 ≤ sin (x/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have sx : sin (x/2) ≤ x*cos (x/2) := by
    have le := Real.sin_le (show 0 ≤ x/2 by positivity)
    nlinarith [mul_nonneg hx.le (sub_nonneg.mpr c)]
  have cosx : cos x=1-2*sin (x/2)^2 := by
    have h := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (x/2)]
  have sinx : sin x=2*sin (x/2)*cos (x/2) := by simpa only [show 2*(x/2)=x by ring] using Real.sin_two_mul (x/2)
  have hbound : 1-cos x ≤ x*sin x := by
    rw [cosx,sinx]
    nlinarith [mul_nonneg s (sub_nonneg.mpr sx)]
  have pos := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  apply le_of_mul_le_mul_left (a:=2*sin x) _ (by positivity)
  nlinarith only [prod,diff,hbound,Real.cos_le_one ((2*(r:ℝ)+1)*x)]

theorem first_row (m r : ℕ) (hm : 3 ≤ m) (h : 2*r+1 ≤ m) :
    4*(r:ℝ)^2/(π*m) ≤ ∑ j ∈ Icc 1 r, sin ((2*(π/m))*j) := by
  let x := π/(m:ℝ)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hx : 0<x := by dsimp [x]; positivity
  have em : (m:ℝ)*x=π := by dsimp [x]; field_simp
  have er : (2*(r:ℝ)+1)*x ≤ π := by
    rw [← em]
    gcongr
    exact_mod_cast h
  have rp : 0 ≤ (r:ℝ)*x := by positivity
  have chord (t : ℝ) (ht : (r:ℝ)*x ≤ t) (ht' : t ≤ π-(r:ℝ)*x) :
      2*(r:ℝ)/(m:ℝ) ≤ sin t := by
    have eq : 2*(r:ℝ)/(m:ℝ)=(2/π)*((r:ℝ)*x) := by
      dsimp [x]
      field_simp
    rw [eq]
    by_cases hh : t ≤ π/2
    · exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (Real.mul_le_sin (rp.trans ht) hh)
    · rw [← Real.sin_pi_sub t]
      exact (mul_le_mul_of_nonneg_left (by linarith : (r:ℝ)*x ≤ π-t) (by positivity)).trans
        (Real.mul_le_sin (by linarith) (by linarith))
  have a := chord ((r:ℝ)*x) le_rfl (by linarith)
  have b := chord (((r:ℝ)+1)*x) (by nlinarith) (by nlinarith)
  have z : 0 ≤ 2*(r:ℝ)/(m:ℝ) := by positivity
  have ab := mul_le_mul a b z (z.trans a)
  have prod := row_product r x
  have sx := Real.sin_pos_of_pos_of_lt_pi hx (by
    dsimp [x]
    rw [div_lt_iff₀ hm0]
    have mm : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
    nlinarith [mul_pos pi_pos (sub_pos.mpr mm)])
  have posrow : 0 ≤ ∑ j ∈ Icc 1 r, sin ((2*x)*j) := by
    apply nonneg_of_mul_nonneg_right _ sx
    rw [prod]
    exact mul_nonneg (z.trans a) (z.trans b)
  have lower : (2*(r:ℝ)/m)*(2*(r:ℝ)/m) ≤ x*(∑ j ∈ Icc 1 r, sin ((2*x)*j)) :=
    (ab.trans (le_of_eq prod.symm)).trans (mul_le_mul_of_nonneg_right (Real.sin_le hx.le) posrow)
  change 4*(r:ℝ)^2/(π*m) ≤ ∑ j ∈ Icc 1 r, sin ((2*x)*j)
  apply (div_le_iff₀ (mul_pos pi_pos hm0)).mpr
  have clear (Y : ℝ) (H : (2*(r:ℝ)/m)*(2*(r:ℝ)/m) ≤ (π/m)*Y) :
      4*(r:ℝ)^2 ≤ Y*(π*m) := by
    field_simp at H
    nlinarith only [H]
  exact clear _ lower

theorem two_sum_indices (r : ℕ) : 2*(∑ i ∈ Icc 1 r,(i:ℝ))=(r:ℝ)*((r:ℝ)+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ r+1)]
    push_cast
    linarith

theorem combine_rows {m r : ℕ} (hm : 0 < m) (hr : 1 ≤ r) (R : ℕ → ℝ)
    (h1 : 4*(r:ℝ)^2/(π*m) ≤ R 1)
    (hrow : ∀ i ∈ Icc 2 r,-(π*i)/(2*m) ≤ R i) :
    0 < ∑ i ∈ Icc 1 r,R i := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have mem : 1 ∈ Icc 1 r := by simp [hr]
  have erase : (Icc 1 r).erase 1=Icc 2 r := by ext i; simp; omega
  have addrow := Finset.add_sum_erase (Icc 1 r) R mem
  have addi := Finset.add_sum_erase (Icc 1 r) (fun i:ℕ => (i:ℝ)) mem
  rw [erase] at addrow addi
  push_cast at addi
  have sumle : (∑ i ∈ Icc 2 r,(i:ℝ)) ≤ 2*(r:ℝ)^2/3 := by
    nlinarith only [addi,two_sum_indices r,sq_nonneg ((r:ℝ)-3/2)]
  have sumrows : -(π/(2*m))*(∑ i ∈ Icc 2 r,(i:ℝ)) ≤ ∑ i ∈ Icc 2 r,R i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact (le_of_eq (by ring)).trans (hrow i hi)
  have sg : π/(2*m) * (∑ i ∈ Icc 2 r,(i:ℝ)) ≤ π/(2*m) * (2*(r:ℝ)^2/3) :=
    mul_le_mul_of_nonneg_left sumle (by positivity)
  have pi2 : π^2 < 12 := by
    have t := mul_pos (sub_pos.mpr Real.pi_lt_d2) (show 0 < (3.15:ℝ)+π by positivity)
    nlinarith only [t]
  have pos : 0 < 4*(r:ℝ)^2/(π*m)-π/(2*m)*(2*(r:ℝ)^2/3) := by
    rw [sub_pos]
    field_simp
    nlinarith only [mul_pos (sq_pos_of_pos hr0) (sub_pos.mpr pi2)]
  linarith only [h1,sg,pos,sumrows,addrow]

theorem sine_sum_positive {m r : ℕ} (hm : 3 ≤ m) (hr : 1 ≤ r) (h : 2*r+1 ≤ m) :
    0 < ∑ i ∈ Icc 1 r, ∑ j ∈ Icc 1 r, sin ((i:ℝ)*j*(2*π/m)) := by
  let R (i : ℕ) := ∑ j ∈ Icc 1 r,sin ((2*((i:ℝ)*(π/m)))*j)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pass := combine_rows (m:=m) (r:=r) (by omega) hr R
    (by simpa [R] using first_row m r hm h) (by
      intro i hi
      have i1 : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by have := (Finset.mem_Icc.mp hi).1; omega)
      have xx : (i:ℝ)*(π/m) ≤ π/2 := by
        rw [← mul_div_assoc,div_le_iff₀ hm0]
        have ii : 2*(i:ℝ) ≤ m := by exact_mod_cast (show 2*i ≤ m by have := (Finset.mem_Icc.mp hi).2; omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr ii) pi_pos.le]
      have e := row_lower r (show 0<(i:ℝ)*(π/m) by positivity) xx
      exact (le_of_eq (by ring)).trans e)
  convert pass using 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  ring

end Erdos405593

namespace ErdosPhase
open Polynomial Finset OMA.S_mo_405593
theorem shifted_cyclotomics (M N : ℕ) (hM : 0 < M) (C₀ : ℚ) :
    cyclotomic M ℚ ∣ erdosPoly N-C C₀ ↔
      (∃ q : ℕ, N=q*M ∧ C₀=M*(q:ℚ)*(q+2)+1) ∨
      (∃ q : ℕ, N+1=q*M ∧ C₀=M*(q:ℚ)^2) := by
  let part (f : ℕ → ℝ) (r : ℕ) : ℝ := ∑ j ∈ range r, f (j+1)

  have split_reflect {m : ℕ} (f : ℕ → ℝ)
      (flip : ∀ j, j ≤ m → f (m-j) = -f j)
      (r s : ℕ) (hrs : r+s+1=m) : part f (r+s)=part f r-part f s := by
    unfold part
    rw [sum_range_add]
    have ht : ∑ j ∈ range s, f (r+j+1) = -(∑ j ∈ range s, f (j+1)) := by
      calc
        _ = ∑ j ∈ range s, -f ((s-1-j)+1) := by
          apply sum_congr rfl
          intro j hj
          have hj := mem_range.mp hj
          have := flip (r+j+1) (by omega)
          rw [show m-(r+j+1) = s-1-j+1 by omega] at this
          linarith
        _ = _ := by rw [sum_neg_distrib, ← sum_range_reflect (fun j => f (j+1)) s]
    linarith

  let folded (m n : ℕ) := min (n%m) (m-1-n%m)

  have fold_part {m : ℕ} (hm : 0 < m) (f : ℕ → ℝ) (f0 : f 0=0)
      (per : ∀ j, f (m+j)=f j) (flip : ∀ j, j ≤ m → f (m-j) = -f j)
      (n : ℕ) : part f n = part f (folded m n) := by
    have rest : part f (m-1)=0 := by
      have := split_reflect f flip 0 (m-1) (by omega)
      simp [part] at this ⊢
      linarith
    have whole : part f m=0 := by
      have h : part f ((m-1)+1) = part f (m-1)+f ((m-1)+1) := by
        simp [part,sum_range_succ]
      rw [show m-1+1=m by omega,rest,show f m=0 by simpa [f0] using per 0] at h
      simpa using h
    have step (a : ℕ) : part f (m+a)=part f a := by
      unfold part
      rw [sum_range_add]
      change part f m + _ = _
      rw [whole,zero_add]
      exact sum_congr rfl (fun j _ => by simpa only [Nat.add_assoc] using per (j+1))
    have iter (a k : ℕ) : part f (a+m*k)=part f a := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,show a+(m*k+m)=m+(a+m*k) by omega,step,ih]
    have hmod := iter (n%m) (n/m)
    rw [Nat.mod_add_div] at hmod
    rw [hmod]
    unfold folded
    by_cases low : n%m ≤ m-1-n%m
    · rw [min_eq_left low]
    · rw [min_eq_right (by omega)]
      have hr := Nat.mod_lt n hm
      have h := split_reflect f flip (n%m) (m-1-n%m) (by omega)
      rw [show n%m+(m-1-n%m)=m-1 by omega,rest] at h
      linarith

  let phase (m i j : ℕ) := Real.sin ((i:ℝ)*j*(2*Real.pi/m))

  have fold_row (m i n : ℕ) (hm : 0 < m) :
      part (phase m i) n = part (phase m i) (folded m n) := by
    apply fold_part hm
    · simp [phase]
    · intro j
      unfold phase
      push_cast
      have hm' : (m:ℝ)≠0 := by positivity
      rw [show (i:ℝ)*(m+j)*(2*Real.pi/m)=i*j*(2*Real.pi/m)+i*(2*Real.pi) by field_simp; ring]
      exact Real.sin_add_nat_mul_two_pi _ _
    · intro j hj
      simp only [phase,Nat.cast_sub hj]
      have hm' : (m:ℝ)≠0 := by positivity
      rw [show (i:ℝ)*(m-j)*(2*Real.pi/m)=i*(2*Real.pi)-i*j*(2*Real.pi/m) by field_simp]
      exact Real.sin_nat_mul_two_pi_sub _ _

  have rect_fold (m n : ℕ) (hm : 0 < m) :
      part (fun i => part (phase m i) n) n =
        part (fun i => part (phase m i) (folded m n)) (folded m n) := by
    let r := folded m n
    have swap (a b : ℕ) : part (fun i => part (phase m i) b) a =
        part (fun j => part (phase m j) a) b := by
      unfold part
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      simp only [phase,mul_comm (((j+1:ℕ):ℝ)) (((i+1:ℕ):ℝ))]
    have shrink (a : ℕ) : part (fun i => part (phase m i) n) a =
        part (fun i => part (phase m i) r) a :=
      congrArg (fun f => part f a) (funext (fun i => fold_row m i n hm))
    exact (shrink n).trans ((swap n r).trans (shrink r))

  let canonical (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

  have component (m i j : ℕ) : ((canonical m)^(i*j)).im = phase m i j := by
    simp only [canonical]
    rw [← Complex.exp_nat_mul,Complex.exp_im]
    simp [phase,Complex.div_natCast_re,Complex.div_natCast_im]

  have part_icc (f : ℕ → ℝ) (n : ℕ) : part f n = ∑ i ∈ Icc 1 n, f i := by
    have e : Icc 1 n=Ico 1 (n+1) := by ext; simp
    rw [e,sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel,part,add_comm 1]

  have imaginary (m n : ℕ) : (aeval (canonical m) (erdosPoly n)).im =
      part (fun i => part (phase m i) n) n := by
    simp only [erdosPoly,map_sum,map_pow,aeval_X,Complex.im_sum,component]
    have dropZero (f : ℕ → ℝ) (h : f 0 = 0) :
        ∑ i ∈ range (n+1), f i = part f n := by
      rw [sum_range_succ']
      simp [part,h]
    simp_rw [dropZero (phase m _) (by simp [phase])]
    apply dropZero
    simp [part,phase]

  have boundary_iff (m n : ℕ) (hm : 0 < m) :
      folded m n = 0 ↔ m ∣ n ∨ m ∣ n+1 := by
    have hr := Nat.mod_lt n hm
    have eq : n+1 = m*(n/m)+(n%m+1) := by have := Nat.mod_add_div n m; omega
    have right : m ∣ n+1 ↔ n%m+1=m := by
      rw [eq,Nat.dvd_add_right (dvd_mul_right m (n/m))]
      constructor
      · intro hd
        have := Nat.le_of_dvd (by omega : 0 < n%m+1) hd
        omega
      · rintro he
        rw [he]
    rw [right,Nat.dvd_iff_mod_eq_zero]
    unfold folded
    omega

  have positive_iff (m n : ℕ) (hm : 0 < m) :
      0 < (aeval (canonical m) (erdosPoly n)).im ↔ ¬ m ∣ n ∧ ¬ m ∣ n+1 := by
    rw [imaginary,rect_fold m n hm]
    have hr := Nat.mod_lt n hm
    have boundary := boundary_iff m n hm
    by_cases h0 : folded m n=0
    · rw [h0]
      simp [part]
      tauto
    · have hle : 2*folded m n+1 ≤ m := by unfold folded; omega
      have hpos := Erdos405593.sine_sum_positive (m:=m) (r:=folded m n) (by omega) (by omega) hle
      simp_rw [part_icc]
      exact ⟨fun _ => by tauto,fun _ => hpos⟩

  have real_iff (m n : ℕ) (hm : 0 < m) :
      (aeval (canonical m) (erdosPoly n)).im=0 ↔ m ∣ n ∨ m ∣ n+1 := by
    constructor
    · intro h
      by_contra! contra
      have := (positive_iff m n hm).mpr contra
      linarith
    · intro h
      have h0 := (boundary_iff m n hm).mpr h
      rw [imaginary, rect_fold m n hm,h0]
      simp [part]

  let polyValue (n : ℕ) (z : ℂ) : ℂ := aeval z (erdosPoly n)

  have value_sum (n : ℕ) (z : ℂ) : polyValue n z =
      ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), z^(i*j) := by
    simp [polyValue, erdosPoly]

  have full_geom {w : ℂ} {t : ℕ} (h : w^t=1) :
      ∑ j ∈ range t, w^j = if w=1 then (t:ℂ) else 0 := by
    split_ifs with he
    · simp [he]
    · have g := geom_sum_mul w t
      rw [h,sub_self] at g
      exact (mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr he)

  have val_at_multiple {z : ℂ} {m : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m) (q : ℕ) :
      polyValue (q*m) z = m*(q:ℂ)*(q+2)+1 := by
    have hp i : (z^i)^(q*m)=1 := by
      rw [← pow_mul,show i*(q*m)=m*(i*q) by ring,pow_mul,hz.pow_eq_one,one_pow]
    have row i : ∑ j ∈ range (q*m+1), z^(i*j) =
        (if m ∣ i then (q*m:ℕ) else 0 : ℕ) + (1:ℂ) := by
      simp only [pow_mul,sum_range_succ,full_geom (hp i),hp i,hz.pow_eq_one_iff_dvd]
      split_ifs <;> simp
    rw [value_sum]
    simp_rw [row,sum_add_distrib]
    have cnt : (∑ i ∈ range (q*m+1), if m ∣ i then (1:ℂ) else 0) = q+1 := by
      clear hp row
      induction q with
      | zero => rw [Nat.zero_mul,Nat.zero_add,Finset.sum_range_one]; simp
      | succ q ih =>
        rw [show (q+1)*m+1=(q*m+1)+m by ring,sum_range_add,ih]
        have block : ∑ x ∈ range m, (if m ∣ q*m+1+x then (1:ℂ) else 0) = 1 := by
          rw [sum_eq_single (m-1)]
          · simp [show q*m+1+(m-1)=(q+1)*m by rw [Nat.add_mul,one_mul]; omega, dvd_mul_left] 
          · intro b hb hne
            have hlt := mem_range.mp hb
            have hn : ¬m ∣ 1+b := by
              exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
            simp [show q*m+1+b=q*m+(1+b) by omega, Nat.dvd_add_right (dvd_mul_left m q),hn]
          · intro bad
            exact (bad (mem_range.mpr (by omega))).elim
        rw [block]
        push_cast
        ring
    have weight : (∑ i ∈ range (q*m+1), ((if m ∣ i then q*m else 0:ℕ):ℂ)) =
        (q*m:ℕ)*(∑ i ∈ range (q*m+1), if m ∣ i then (1:ℂ) else 0) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      split_ifs <;> simp
    rw [weight,cnt]
    simp
    ring

  have val_before_multiple {z : ℂ} {m q n : ℕ} (hm : 0 < m) (hz : IsPrimitiveRoot z m)
      (hn : n+1=q*m) : polyValue n z=m*(q:ℂ)^2 := by
    have hp : z^(n+1)=1 := by rw [hn,Nat.mul_comm,pow_mul,hz.pow_eq_one,one_pow]
    have extra : polyValue (n+1) z = polyValue n z + 2*(n:ℂ)+3 := by
      rw [value_sum,value_sum]
      rw [sum_range_succ]
      have last (i : ℕ) : z^(i*(n+1))=1 := by rw [Nat.mul_comm,pow_mul,hp,one_pow]
      simp_rw [sum_range_succ (f:=fun j => z^(_*j)),last]
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,pow_mul,hp,one_pow]
      push_cast
      ring
    rw [hn,val_at_multiple hm hz] at extra
    have hn' : (n:ℂ)+1=q*m := by exact_mod_cast hn
    linear_combination -extra - 2*hn'

  have classify (m n : ℕ) (hm : 0 < m) (c : ℚ) :
    cyclotomic m ℚ ∣ erdosPoly n-C c ↔
      (∃ q : ℕ, n=q*m ∧ c=m*(q:ℚ)*(q+2)+1) ∨
      (∃ q : ℕ, n+1=q*m ∧ c=m*(q:ℚ)^2) := by
    have prim : IsPrimitiveRoot (canonical m) m := Complex.isPrimitiveRoot_exp m hm.ne'
    rw [cyclotomic_eq_minpoly_rat prim hm,minpoly.dvd_iff,map_sub,aeval_C,sub_eq_zero]
    change polyValue n (canonical m) = (c:ℂ) ↔ _
    constructor
    · intro hv
      have hi : (aeval (canonical m) (erdosPoly n)).im = 0 := by
        change (polyValue n (canonical m)).im = 0
        rw [hv]
        simp
      rcases (real_iff m n hm).mp hi with ⟨q,hq⟩|⟨q,hq⟩
      · rw [Nat.mul_comm] at hq
        left
        refine ⟨q,hq,?_⟩
        rw [hq,val_at_multiple hm prim] at hv
        exact_mod_cast hv.symm
      · rw [Nat.mul_comm] at hq
        right
        refine ⟨q,hq,?_⟩
        rw [val_before_multiple hm prim hq] at hv
        exact_mod_cast hv.symm
    · rintro (⟨q,rfl,rfl⟩|⟨q,hq,rfl⟩)
      · rw [val_at_multiple hm prim]
        push_cast
        rfl
      · rw [val_before_multiple hm prim hq]
        push_cast
        rfl
  exact classify M N hM C₀
end ErdosPhase

namespace OMA.R_mo_405593_R1
open Polynomial Finset OMA.S_mo_405593

/-- The unit-disk bound in terms of the Mahler measure. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
    ((erdosPoly n).map (algebraMap ℚ ℂ)).mahlerMeasure ≤ 2*n+1

/-- For every coprime split of the constant term into nontrivial positive factors,
some finite-field calculation excludes the candidate degree and constant. -/
def H2 : Prop := ∀ (n : ℕ), 0 < n → ∀ (a b : ℤ),
    1 < a → 1 < b → a*b=2*n+1 → IsCoprime a b → ∀ d : ℕ,
    0 < d → 2*d ≤ n*n → (Even n → Even d) →
    ∃ p : ℕ, p.Prime ∧ ∀ A : (ZMod p)[X], A.Monic → A.natDegree=d →
      A.coeff 0=(a : ZMod p) →
      ¬ A ∣ ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), X^(i*j)

theorem main : H1 → H2 → type_of% @OMA.S_mo_405593.main := by
  let integral (n : ℕ) : ℤ[X] :=
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), X^(i*j)

  have integral_map (n : ℕ) : (integral n).map (Int.castRingHom ℚ)=erdosPoly n := by
    simp [integral,erdosPoly,Polynomial.map_sum]

  have integral_zero (n : ℕ) : (integral n).coeff 0=2*(n:ℤ)+1 := by
    simp only [integral,finsetSum_coeff]
    rw [sum_range_succ']
    simp only [Nat.zero_mul,pow_zero,coeff_one_zero,sum_const,card_range,nsmul_eq_mul,mul_one]
    have rows (i : ℕ) : ∑ j ∈ range (n+1), (X^((i+1)*j):ℤ[X]).coeff 0 = 1 := by
      rw [sum_range_succ']
      simp [coeff_X_pow]
    simp_rw [rows]
    simp
    ring

  have integral_linear (n : ℕ) (hn : 0 < n) : (integral n).coeff 1=1 := by
    simp only [integral,finsetSum_coeff]
    rw [sum_eq_single 1]
    · rw [sum_eq_single 1]
      · simp
      · intro b _ h
        simp [coeff_X_pow,Ne.symm h]
      · simp [mem_range,hn]
    · intro b _ hb
      apply sum_eq_zero
      intro j _
      rw [coeff_X_pow,if_neg (show 1 ≠ b*j by
        intro h
        exact hb (Nat.eq_one_of_dvd_one ⟨j,h⟩))]
    · simp [mem_range,hn]

  have no_cyclotomic (m n : ℕ) (hm : 0 < m) : ¬ cyclotomic m ℤ ∣ integral n := by
    intro d
    have z := Polynomial.map_dvd (Int.castRingHom ℚ) d
    rw [map_cyclotomic_int,integral_map] at z
    have h := (ErdosPhase.shifted_cyclotomics m n hm 0).mp (by simpa using z)
    rcases h with ⟨q,_,e⟩|⟨q,hq,e⟩
    · have : 0 ≤ (m:ℚ)*q*(q+2) := by positivity
      linarith
    · have qpos : 0 < q := by
        cases q with
        | zero => simp at hq
        | succ q => omega
      have : 0 < (m:ℚ)*(q:ℚ)^2 := by positivity
      linarith

  have linear_coprime {n : ℕ} (hn : 0 < n) {F G : ℤ[X]} (eqn : F*G=integral n) :
      IsCoprime (F.coeff 0) (G.coeff 0) := by
    have h := congrArg (fun p : ℤ[X] => p.coeff 1) eqn
    rw [integral_linear n hn] at h
    refine ⟨G.coeff 1,F.coeff 1,?_⟩
    simpa [coeff_mul,Finset.Nat.antidiagonal_succ,Finset.Nat.antidiagonal_zero,add_comm,mul_comm] using h

  have const_norm_le (p : ℤ[X]) :
      (p.coeff 0).natAbs ≤ ((p.map (Int.castRingHom ℂ)).mahlerMeasure : ℝ) := by
    simpa using (p.map (Int.castRingHom ℂ)).norm_coeff_le_choose_mul_mahlerMeasure 0

  have no_unit_constant {n : ℕ} (hm :
      ( (integral n).map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2*n+1)
      {F G : ℤ[X]} (h : F*G=integral n) (hF : 0 < F.natDegree) :
      1 < (F.coeff 0).natAbs := by
    have fc := congrArg (fun p : ℤ[X] => p.coeff 0) h
    rw [mul_coeff_zero,integral_zero] at fc
    have fc' := congrArg Int.natAbs fc
    simp only [Int.natAbs_mul] at fc'
    have zz : (2*(n:ℤ)+1).natAbs = 2*n+1 := by exact_mod_cast Int.natAbs_natCast (2*n+1)
    rw [zz] at fc'
    by_contra! hbad
    have f1 : (F.coeff 0).natAbs=1 := by
      rcases Nat.eq_zero_or_pos (F.coeff 0).natAbs with x|x
      · simp [x] at fc'
      · omega
    rw [f1,one_mul] at fc'
    have g := const_norm_le G
    rw [fc'] at g
    have f := const_norm_le F
    rw [f1] at f
    rw [← h,Polynomial.map_mul,mahlerMeasure_mul] at hm
    have gd : 0 < (2:ℝ)*n+1 := by positivity
    push_cast at g f
    have fm : (F.map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      by_contra! hne
      have gt : 1 < (F.map (Int.castRingHom ℂ)).mahlerMeasure := lt_of_le_of_ne f (Ne.symm hne)
      nlinarith [mul_pos (sub_pos.mpr gt) gd, mul_nonneg (zero_le_one.trans f) (sub_nonneg.mpr g)]
    have noX : ¬ X ∣ F := by
      rw [X_dvd_iff]; intro hz; simp [hz] at f1
    obtain ⟨m,mp,md⟩ := cyclotomic_dvd_of_mahlerMeasure_eq_one fm noX
      ((natDegree_pos_iff_degree_pos.mp hF).ne')
    exact no_cyclotomic m n mp (md.trans ⟨G,h.symm⟩)

  have constant_pos {n : ℕ} {g : ℤ[X]} (hg : g.Monic) (hd : 0 < g.natDegree)
      (dv : g ∣ integral n) : 0 < g.coeff 0 := by
    by_contra! bad
    let G := g.map (Int.castRingHom ℝ)
    have hm : G.Monic := hg.map _
    have hgD : 0 < G.degree := natDegree_pos_iff_degree_pos.mp (by simpa [G,hg.natDegree_map] using hd)
    have ht := G.tendsto_atTop_of_leadingCoeff_nonneg hgD (by rw [hm.leadingCoeff]; norm_num)
    obtain ⟨b,hb,hF⟩ := ((Filter.eventually_ge_atTop (0:ℝ)).and (ht.eventually_ge_atTop 0)).exists
    have hb0 : G.eval 0 ≤ 0 := by simpa [G,← coeff_zero_eq_eval_zero] using (show ((g.coeff 0 : ℤ):ℝ) ≤ 0 by exact_mod_cast bad)
    obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc hb G.continuous.continuousOn ⟨hb0,hF⟩
    have hgQ := map_dvd (Int.castRingHom ℚ) dv
    rw [integral_map] at hgQ
    obtain ⟨w,hw⟩ := hgQ
    have val := Erdos405593.positive_of_neg_one_le (n:=n) (x:=x) (by linarith [hx.1])
    rw [hw,map_mul] at val
    have gz : (g.map (Int.castRingHom ℚ)).aeval x=0 := by
      have maps : (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)=Int.castRingHom ℝ := by ext; simp
      simpa [G,aeval_def,eval_map,eval₂_map,maps] using hzero
    simp [gz] at val

  intro bound masks n hn
  have iq := integral_map n
  have md : (integral n).Monic := Polynomial.monic_of_injective (Int.castRingHom ℚ).injective_int
    (iq ▸ Erdos405593.erdos_monic n)
  have degree : (integral n).natDegree=n*n := by
    have := md.natDegree_map (Int.castRingHom ℚ)
    rw [iq,Erdos405593.erdos_natDegree n hn] at this
    exact this.symm
  rw [← iq]
  change Irreducible ((integral n).map (algebraMap ℤ ℚ))
  apply md.isPrimitive.irreducible_iff_irreducible_map_fraction_map.mp
  apply md.irreducible_iff_natDegree'.mpr
  refine ⟨fun e => by rw [e,natDegree_one] at degree; nlinarith,?_⟩
  intro F G hf hg eqn hsmall
  obtain ⟨grow,small⟩ := Finset.mem_Ioc.mp hsmall
  have full : F.natDegree+G.natDegree=n*n := by rw [← hf.natDegree_mul hg,eqn,degree]
  rw [degree] at small
  have fpos : 0 < F.natDegree := by omega
  have bd := bound n hn
  rw [← iq,Polynomial.map_map] at bd
  have maps : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)=Int.castRingHom ℂ := by ext; simp
  rw [maps] at bd
  have cop := (linear_coprime hn eqn).symm
  have gf : G*F=integral n := by rwa [mul_comm]
  have ng := no_unit_constant bd gf grow
  have nf := no_unit_constant bd eqn fpos
  have ggt := constant_pos hg grow (show G ∣ integral n from ⟨F,gf.symm⟩)
  have fgt := constant_pos hf fpos (show F ∣ integral n from ⟨G,eqn.symm⟩)
  have gg : 1 < G.coeff 0 := by omega
  have ff : 1 < F.coeff 0 := by omega
  have prod := congrArg (fun R : ℤ[X] => R.coeff 0) gf
  rw [mul_coeff_zero,integral_zero] at prod
  have parity (he : Even n) : Even G.natDegree := by
    have d := map_dvd (Int.castRingHom ℚ) (show G ∣ integral n from ⟨F,gf.symm⟩)
    rw [iq] at d
    simpa [hg.natDegree_map] using Erdos405593.even_degree_of_factor he _ d
  obtain ⟨p,hp,exclude⟩ := masks n hn (G.coeff 0) (F.coeff 0) gg ff prod cop _ grow (by omega) parity
  have : Fact p.Prime := ⟨hp⟩
  let π := Int.castRingHom (ZMod p)
  apply exclude (G.map π) (hg.map _) (hg.natDegree_map _) (by simp [π])
  have dv := map_dvd π (show G ∣ integral n from ⟨F,gf.symm⟩)
  simpa [integral,Polynomial.map_sum,π] using dv
end OMA.R_mo_405593_R1
