import OMAStatements.S_mo_106267
/- References:
Paul Monsky, Does this variant of a theorem of Hasse have an elementary proof?, 2012. https://mathoverflow.net/questions/106267
Paul Monsky, Primes and x²+2y²+4z², four-square argument, 2012. https://mathoverflow.net/a/109275
Carl Gustav Jacob Jacobi, Fundamenta nova, 1829. Triple product and four-square formula. https://dlmf.nist.gov/17.8.i and https://dlmf.nist.gov/27.13
-/

-- Problem mo-106267
-- Upstream statement: statements/mo-106267.lean
-- Credit: @julianibarz

section

namespace TunnellQBin

open Polynomial Finset

variable {R : Type*} [CommRing R]

def choose (q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 1
  | n+1, k+1 => choose q n (k+1) + q^(n-k)*choose q n k

def fac (q : R) (n : ℕ) : R := ∏ i ∈ range n, (1-q^(i+1))

lemma choose_zero (q : R) (n : ℕ) : choose q n 0 = 1 := by cases n <;> rfl

lemma choose_above (q : R) {n k : ℕ} (h : n < k) : choose q n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> first | rfl | omega
  | succ n ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [choose, ih (by omega), ih (by omega), mul_zero, add_zero]

lemma choose_self (q : R) (n : ℕ) : choose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, choose_above _ (by omega), Nat.sub_self, pow_zero, one_mul, ih, zero_add]

lemma fac_succ (q : R) (n : ℕ) : fac q (n+1) = fac q n * (1-q^(n+1)) := prod_range_succ ..

theorem factorial_formula (q : R) (n k : ℕ) (hk : k ≤ n) :
    choose q n k * fac q k * fac q (n-k) = fac q n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k=0 := Nat.eq_zero_of_le_zero hk
    simp [choose,fac]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [choose_zero,fac]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
    by_cases h : l=n
    · subst l; simp [choose_self,fac]
    have hl : l+1 ≤ n := by omega
    have ha := ih (l+1) hl
    have hb := ih l (by omega)
    have step : n - l = n - (l+1) + 1 := by omega
    have ep : n-l + (l+1) = n+1 := by omega
    rw [choose, Nat.succ_sub_succ_eq_sub]
    calc
      _ = (choose q n (l+1)*fac q (l+1)*fac q (n-(l+1))) * (1-q^(n-l)) +
          q^(n-l) * (choose q n l*fac q l*fac q (n-l)) * (1-q^(l+1)) := by
          have hfac : fac q (n-l) = fac q (n-(l+1))*(1-q^(n-l)) := by
            simpa only [← step] using fac_succ q (n-(l+1))
          rw [hfac,fac_succ q l]
          ring
      _ = _ := by rw [ha,hb,fac_succ,← ep,pow_add]; ring

noncomputable def product (q : R) (n : ℕ) : R[X] :=
  ∏ i ∈ range n, (1 + C (q^i) * X)

lemma product_coeff (q : R) (n k : ℕ) :
    (product q n).coeff k = q^(k.choose 2)*choose q n k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [product,choose,Polynomial.coeff_one]
  | succ n ih =>
    have e : product q (n+1) = product q n + C (q^n)*(product q n*X) := by
      rw [product,prod_range_succ]
      change product q n*(1+C (q^n)*X) = _
      ring
    rw [e,coeff_add,coeff_C_mul]
    cases k with
    | zero => simp [choose_zero,ih]
    | succ k =>
      rw [Polynomial.coeff_mul_X,ih,ih,choose]
      by_cases h : k ≤ n
      · have htri : (k+1).choose 2 = k.choose 2 + k := by rw [Nat.choose_succ_succ]; simp [add_comm]
        have hexp : n + k.choose 2 = (k+1).choose 2 + (n-k) := by omega
        rw [mul_add]
        congr 1
        rw [← mul_assoc,← pow_add,hexp,pow_add,mul_assoc]
      · rw [choose_above _ (by omega : n < k)]
        simp

theorem expansion (q : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + C (q^j)*X)) =
      ∑ k ∈ range (n+1), C (q^(k.choose 2)*choose q n k) * X^k := by
  ext k
  change (product q n).coeff k = _
  rw [product_coeff, finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  by_cases hk : k < n+1
  · simp [hk]
  · simp [hk, choose_above q (show n < k by omega)]

lemma fac_unit (q : R) (hq : IsNilpotent q) (n : ℕ) : IsUnit (fac q n) := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [fac_succ]
    exact ih.mul ((hq.pow_of_pos (by omega : n+1 ≠ 0)).isUnit_one_sub)

lemma fac_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) {n : ℕ} (hn : d ≤ n) :
    fac q n = fac q d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,fac_succ,show d+k+1 = d+1+k by omega,pow_add,hq,zero_mul,
      sub_zero,mul_one,ih (by omega)]

theorem choose_stable (q : R) {d : ℕ} (hq : q^(d+1) = 0) (n k : ℕ)
    (hk : k ≤ n) (hd : d ≤ k) (ht : d ≤ n-k) : choose q n k * fac q d = 1 := by
  apply (fac_unit q ⟨_,hq⟩ d).mul_left_injective
  have h := factorial_formula q n k hk
  rw [fac_stable q hq hd,fac_stable q hq ht,fac_stable q hq (hd.trans hk)] at h
  simpa only [one_mul] using h

theorem map_choose {S : Type*} [CommRing S] (f : R →+* S) (q : R) (n k : ℕ) :
    f (choose q n k) = choose (f q) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose,ih]

theorem expansion_eval (q t : R) (n : ℕ) :
    (∏ j ∈ range n, (1 + q^j*t)) =
      ∑ k ∈ range (n+1), (q^(k.choose 2)*choose q n k)*t^k := by
  have h := congrArg (Polynomial.evalRingHom t) (expansion q n)
  simpa only [map_prod,map_sum,map_add,map_one,map_mul,map_pow,coe_evalRingHom,eval_C,eval_X] using h

end TunnellQBin
namespace TunnellTruncated

open TunnellQBin Polynomial Finset

variable {R : Type*} [CommRing R]

lemma triangle_ge (k : ℕ) : k ≤ (k+1).choose 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.choose_succ_succ,Nat.choose_one_right]; omega

theorem cubic_stabilized (q : R) (d N : ℕ) (hN : 2*d ≤ N) (hq : q^(d+1)=0)
    (h : fac q N ^ 2 = ∑ k ∈ range (N+1),
      ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) * choose q (2*N+1) (N+1+k)) :
    fac q d ^ 3 = ∑ k ∈ range (d+1), ((-1:R)^k * (2*(k:R)+1)) * q^((k+1).choose 2) := by
  let f (k : ℕ) := ((-1:R)^k*(2*(k:R)+1))*q^((k+1).choose 2)
  change _ = ∑ k ∈ range (d+1), f k
  change fac q N ^ 2 = ∑ k ∈ range (N+1), f k * choose q (2*N+1) (N+1+k) at h
  have htail (k : ℕ) (hk : d < k) : f k = 0 := by
    have hpow := pow_eq_zero_of_le (show d+1 ≤ (k+1).choose 2 by have := triangle_ge k; omega) hq
    simp [f,hpow]
  have hs : ∑ k ∈ range (N+1), (f k * choose q (2*N+1) (N+1+k))*fac q d =
      ∑ k ∈ range (d+1), (f k * choose q (2*N+1) (N+1+k))*fac q d := by
    symm
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    simp only [mem_range,not_lt] at hk
    rw [htail k (by omega),zero_mul,zero_mul]
  rw [fac_stable q hq (n:=N) (by omega)] at h
  calc
    _ = (fac q d)^2 * fac q d := by ring
    _ = _ := by
      rw [h,sum_mul,hs]
      apply sum_congr rfl
      intro k hk
      rw [mem_range] at hk
      rw [mul_assoc,choose_stable q hq _ _ (by omega) (by omega) (by omega),mul_one]

lemma fac_even_odd (t : R) (N : ℕ) :
    fac t (2*N) = fac (t^2) N * (∏ i ∈ range N, (1-t^(2*i+1))) := by
  induction N with
  | zero => simp [fac]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,fac_succ,fac_succ,ih,fac_succ,prod_range_succ,
      ← pow_mul,show 2*(n+1) = 2*n+1+1 by omega]
    ring

lemma centered_sum (N : ℕ) (f : ℤ → R) :
    ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) = ∑ j ∈ Icc (-(N:ℤ)) (N:ℤ), f j := by
  apply sum_bij (fun (k : ℕ) _ => (k:ℤ)-(N:ℤ))
  · intro k hk
    simp only [mem_range] at hk
    rw [mem_Icc]; omega
  · intro k _ l _ he; omega
  · intro j hj
    rw [mem_Icc] at hj
    refine ⟨(j+N).toNat,mem_range.mpr (by omega),by omega⟩
  · intro _ _; rfl

theorem theta_stabilized (t : R) (d N : ℕ) (hN : 2*d ≤ N) (ht : t^(d+1)=0)
    (h : (∏ i ∈ range N, (1-t^(2*i+1))^2) = ∑ k ∈ range (2*N+1),
      (((((k:ℤ)-(N:ℤ)).negOnePow : ℤ) : R) * t^(((k:ℤ)-(N:ℤ)).natAbs^2)) *
        choose (t^2) (2*N) k) :
    fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ),
      ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)) * fac (t^2) d := by
  let f (j : ℤ) := ((j.negOnePow : ℤ) : R) * t^(j.natAbs^2)
  change fac t d ^ 2 = (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) * fac (t^2) d
  have hq : (t^2)^(d+1)=0 := by rw [← pow_mul,mul_comm,pow_mul,ht,zero_pow (by decide : 2≠0)]
  have htail (j : ℤ) (hj : ¬ j ∈ Icc (-(d:ℤ)) (d:ℤ)) : f j = 0 := by
    have habs := Int.natAbs_eq j
    simp only [mem_Icc,not_and_or,not_le] at hj
    have hjd : d+1 ≤ j.natAbs := by omega
    have hd : d+1 ≤ j.natAbs^2 := by nlinarith [Nat.le_mul_self j.natAbs]
    simp [f,pow_eq_zero_of_le hd ht]
  have hside : fac t d ^ 2 = (∏ i ∈ range N, (1-t^(2*i+1))^2) * fac (t^2) d ^ 2 := by
    have hfac := fac_even_odd t N
    rw [fac_stable t ht (n:=2*N) (by omega),fac_stable (t^2) hq (n:=N) (by omega)] at hfac
    rw [hfac,prod_pow]; ring
  rw [hside,h,pow_two (fac (t^2) d),← mul_assoc]
  congr 1
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range (2*N+1), f ((k:ℤ)-(N:ℤ)) := by
      apply sum_congr rfl
      intro k hk
      change f ((k:ℤ)-N) * _ * _ = _
      by_cases hj : ((k:ℤ)-N) ∈ Icc (-(d:ℤ)) (d:ℤ)
      · rw [mem_Icc] at hj
        rw [mul_assoc,choose_stable (t^2) hq _ _ (by omega) (by omega) (by omega),mul_one]
      · rw [htail _ hj,zero_mul,zero_mul]
    _ = _ := by
      rw [centered_sum]
      symm
      apply sum_subset (fun j hj => ?_) (fun j _ hj => htail j hj)
      simp only [mem_Icc] at hj ⊢
      omega

end TunnellTruncated

namespace TunnellCubicFinite

open Finset Polynomial TunnellQBin
open LaurentPolynomial hiding C

abbrev L := LaurentPolynomial ℤ
noncomputable abbrev q : L := T 1

lemma fac_ne (n : ℕ) : fac q n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj he
  have e : (1 : ℤ[X]) = X^(j+1) := by
    apply Polynomial.toLaurent_injective
    simpa only [map_one,map_pow,toLaurent_X,q] using sub_eq_zero.mp he
  have c := congrArg (fun p : ℤ[X] => p.coeff 0) e
  simp at c

lemma choose_symm (m k : ℕ) (hk : k ≤ m) :
    choose q m k = choose q m (m-k) := by
  have a := factorial_formula q m k hk
  have b := factorial_formula q m (m-k) (by omega)
  rw [Nat.sub_sub_self hk, mul_right_comm] at b
  exact mul_right_cancel₀ (fac_ne k) (mul_right_cancel₀ (fac_ne (m-k)) (a.trans b.symm))

lemma derivative_monom {S : Type*} [CommRing S] (t a : S) (k : ℕ) :
    t * (derivative (C a * X^k)).eval t = (k:S)*a*t^k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [derivative_C_mul, derivative_X_pow_succ]
    simp only [eval_mul,eval_C,eval_pow,eval_X,pow_succ,Nat.cast_succ]
    ring

lemma weighted_expansion (n : ℕ) (t : L) :
    t * ((∏ j ∈ range n, (1 + C (q^j)*X)).derivative.eval t) =
      ∑ k ∈ range (n+1), (k:L)*(q^(k.choose 2)*choose q n k)*t^k := by
  rw [expansion, map_sum, eval_finsetSum, mul_sum]
  exact sum_congr rfl fun k _ => derivative_monom _ _ _

lemma reflected_fac (n : ℕ) :
    ∏ i ∈ range n, (1 - (T (-((i:ℤ)+1)) : L)) =
      (-1)^n * T (-((n+1).choose 2 : ℤ)) * fac q n := by
  induction n with
  | zero => simp [fac]
  | succ n ih =>
    rw [prod_range_succ, ih, fac_succ, pow_succ]
    have hp : (1 - (T (-((n:ℤ)+1)) : L)) =
      -T (-((n:ℤ)+1))*(1-q^(n+1)) := by
      simp only [q,T_pow,mul_one,Nat.cast_add,Nat.cast_one,mul_sub,neg_mul,← T_add,neg_add_cancel,T_zero]
      ring
    rw [hp]
    have he : ((n+1+1).choose 2 : ℤ) = ((n+1).choose 2 : ℤ) + (n+1:ℕ) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      ring
    have ht : (T (-((n+1+1).choose 2:ℤ)) : L) =
        T (-((n+1).choose 2:ℤ)) * T (-((n:ℤ)+1)) := by
      rw [← T_add,he,Nat.cast_add,Nat.cast_one]
      congr 1
      ring
    rw [ht]
    ring

lemma weighted_root (n : ℕ) :
    let t : L := -T (-(n:ℤ))
    t * ((∏ j ∈ range (2*n+1), (1 + C (q^j)*X)).derivative.eval t) =
      (-1)^(n+1) * T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2 := by
  dsimp only
  let t : L := -T (-(n:ℤ))
  let f (j : ℕ) : L[X] := 1+C (q^j)*X
  change t*((∏ j ∈ range (2*n+1), f j).derivative.eval t) = _
  have ev (j : ℕ) : (f j).eval t = 1-T ((j:ℤ)-n) := by
    simp only [f,t,q,eval_add,eval_one,eval_mul,eval_C,eval_X,T_pow,mul_one,mul_neg,← T_add,sub_eq_add_neg]
  have ht : t*q^n = -1 := by
    simp only [t,q,T_pow,mul_one,neg_mul,← T_add,neg_add_cancel,T_zero]
  have center : (f n).eval t = 0 := by simp [ev]
  have dc : (f n).derivative.eval t = q^n := by simp [f]
  have left : ∏ j ∈ range n, (f j).eval t =
      (-1)^n*T (-((n+1).choose 2 : ℤ))*fac q n := by
    have hr := prod_range_reflect (fun j => (f j).eval t) n
    rw [← hr]
    convert reflected_fac n using 1
    apply prod_congr rfl
    intro i hi
    rw [ev]
    congr 2
    have := mem_range.mp hi
    omega
  have right : ∏ j ∈ range n, (f (n+1+j)).eval t = fac q n := by
    apply prod_congr rfl
    intro j _
    rw [ev]
    simp [q,T_pow]
    congr 1
    omega
  rw [show 2*n+1=n+1+n by omega, prod_range_add,prod_range_succ,derivative_mul,derivative_mul]
  simp only [eval_add,eval_mul,eval_prod,center,mul_zero,zero_mul,zero_add,add_zero,dc,left,right]
  calc _ = (t*q^n)*((-1)^n*T (-((n+1).choose 2 : ℤ)) * fac q n ^ 2) := by ring
       _ = _ := by rw [ht,pow_succ]; ring

lemma double_choose (m : ℕ) : 2*(m.choose 2 : ℤ) = (m:ℤ)*(m-1:ℤ) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    nlinarith

noncomputable def weight (n r : ℕ) : L :=
  (-1)^(n+1)*T ((n+1).choose 2 : ℤ) *
    ((r:L)*(q^(r.choose 2)*choose q (2*n+1) r)*(-T (-(n:ℤ)))^r)

lemma weight_clean (n r : ℕ) : weight n r =
    (-1)^(n+1+r)*T (((n+1).choose 2 : ℤ) + (r.choose 2:ℤ) - (n:ℤ)*r) *
      (r:L) * choose q (2*n+1) r := by
  simp only [weight,q,neg_pow (T (-(n:ℤ)) : L),T_pow,mul_one,pow_add,sub_eq_add_neg,T_add,
    mul_neg, mul_comm (r:ℤ) (n:ℤ)]
  ring

lemma weight_pair (n k : ℕ) (hk : k ≤ n) :
    weight n (n-k) + weight n (n+1+k) =
      (-1)^k*(2*k+1:L)*q^((k+1).choose 2)*choose q (2*n+1) (n+1+k) := by
  have hc := choose_symm (2*n+1) (n-k) (by omega)
  rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
  have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
  have eL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n-k)
    have c := double_choose (k+1)
    rw [hsub] at b ⊢
    push_cast at a c
    nlinarith
  have eR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
    have a := double_choose (n+1)
    have b := double_choose (n+1+k)
    have c := double_choose (k+1)
    push_cast at a b c ⊢
    nlinarith
  have sign (a b : ℕ) : (-1:L)^(a+a+b) = (-1)^b := by
    rw [← two_mul, pow_add,pow_mul]
    norm_num
  rw [weight_clean,weight_clean,eL,eR, hc,
    show n+1+(n-k)=(n-k)+(n-k)+(k+1) by omega, sign,
    show n+1+(n+1+k)=(n+1)+(n+1)+k by omega,sign,pow_succ]
  rw [show (q^((k+1).choose 2):L)=T ((k+1).choose 2:ℤ) by simp only [q,T_pow,mul_one]]
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem cubic_laurent (n : ℕ) : fac q n ^ 2 =
    ∑ k ∈ range (n+1), (-1)^k * (2*k+1:L) * q^((k+1).choose 2) *
      choose q (2*n+1) (n+1+k) := by
  have h := (weighted_root n).symm.trans (weighted_expansion (2*n+1) (-T (-(n:ℤ))))
  have h' := congrArg (fun u:L => (-1)^(n+1)*T ((n+1).choose 2:ℤ) * u) h
  rw [mul_sum] at h'
  change _ = ∑ r ∈ range (2*n+1+1), weight n r at h'
  have hunit (a:ℕ) (b:ℤ) : ((-1)^a * T b:L) * ((-1)^a * T (-b)*fac q n^2) = fac q n^2 := by
    calc _ = (-1)^(a+a) * (T b*T (-b)) * fac q n^2 := by rw [pow_add]; ring
         _ = _ := by rw [← two_mul,pow_mul,← T_add,add_neg_cancel,T_zero]; norm_num
  rw [hunit,show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add] at h'
  rw [h',← sum_range_reflect (weight n) (n+1), ←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  simpa only [Nat.add_sub_cancel] using weight_pair n k (by omega)

end TunnellCubicFinite

/- Specialize the finite Jacobi identity from the universal Laurent polynomial. -/

namespace TunnellCubicFinite

open Polynomial Finset TunnellQBin

theorem cubic {R : Type*} [CommRing R] (q : R) (N : ℕ) :
    fac q N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:R) *
      q^((k+1).choose 2) * TunnellQBin.choose q (2*N+1) (N+1+k) := by
  have hp : fac (X : ℤ[X]) N ^ 2 = ∑ k ∈ range (N+1), (-1)^k * (2*k+1:ℤ[X]) *
      X^((k+1).choose 2) * TunnellQBin.choose (X : ℤ[X]) (2*N+1) (N+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
      map_neg, map_ofNat, map_natCast, map_choose, toLaurent_X] using cubic_laurent N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have hx : g X = q := by simp [g]
  simpa only [fac, map_pow, map_prod, map_sub, map_one, map_sum, map_mul, map_add,
    map_neg, map_ofNat, map_natCast, map_choose, hx] using congrArg g hp


end TunnellCubicFinite
namespace TunnellBalanced

open Finset
variable {K : Type*} [Field K]

private lemma normalizer (t : K) (N : ℕ) :
    ∏ i ∈ range N, (-t^(2*i+1)) = (-1 : K)^N * t^(N^2) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, show (n+1)^2 = n^2 + (2*n+1) by ring, pow_add, pow_succ (-1 : K)]
    ring

private lemma product_side (t : K) (ht : t ≠ 0) (N : ℕ) :
    ((-1 : K)^N * t^(N^2)) *
        (∏ j ∈ range (2*N), (1+(t^2)^j * (-t^(1-2*(N:ℤ))))) =
      ∏ i ∈ range N, (1-t^(2*i+1))^2 := by
  let F (j : ℕ) := 1 - t^(2*(j:ℤ)+1-2*(N:ℤ))
  have he (j : ℕ) : 1+(t^2)^j*(-t^(1-2*(N:ℤ))) = F j := by
    dsimp [F]
    rw [← pow_mul, ← zpow_natCast t (2*j), mul_neg, ← zpow_add₀ ht, ← sub_eq_add_neg]
    congr 2
    push_cast
    ring
  have hs : (∏ j ∈ range (2*N), F j) =
      (∏ j ∈ range N, F (N-1-j)) * ∏ j ∈ range N, F (N+j) := by
    rw [Finset.prod_range_reflect, ←prod_range_add, two_mul]
  simp only [he]
  rw [hs, ←normalizer, ←mul_assoc, ←prod_mul_distrib, ←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hneg : (2*((N-1-i:ℕ):ℤ)+1-2*(N:ℤ)) = -((2*i+1:ℕ):ℤ) := by omega
  have hpos : (2*((N+i:ℕ):ℤ)+1-2*(N:ℤ)) = ((2*i+1:ℕ):ℤ) := by omega
  dsimp only [F]
  rw [hneg, hpos, zpow_neg, zpow_natCast]
  field_simp
  ring

private lemma triangular (k : ℕ) : 2*k.choose 2 + k = k^2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private lemma power_side (t : K) (ht : t ≠ 0) (N k : ℕ) :
    t^(N^2) * (t^2)^k.choose 2 * (t^(1-2*(N:ℤ)))^k
      = t^(((k:ℤ)-(N:ℤ)).natAbs^2) := by
  rw [← pow_mul, ← zpow_natCast t (N^2), ← zpow_natCast t (2*k.choose 2),
      ← zpow_natCast (t^(1-2*(N:ℤ))) k, ← zpow_mul, ← zpow_add₀ ht, ← zpow_add₀ ht,
      ← zpow_natCast t (((k:ℤ)-(N:ℤ)).natAbs^2)]
  congr 1
  push_cast
  rw [sq_abs]
  have h : (2:ℤ)*(k.choose 2:ℕ) + (k:ℤ) = (k:ℤ)^2 := by exact_mod_cast triangular k
  linarith only [h]

private theorem balanced_field (t : K) (ht : t ≠ 0) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs ^ 2) * TunnellQBin.choose (t^2) (2*N) k := by
  rw [←product_side t ht N, TunnellQBin.expansion_eval, Finset.mul_sum]
  apply sum_congr rfl
  intro k hk
  have hs : ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : K) =
      (-1:K)^k * (-1:K)^N := by
    rw [Int.negOnePow_sub, Units.val_mul, Int.cast_mul, Int.cast_negOnePow_natCast,
      Int.cast_negOnePow_natCast]
  rw [hs, ← power_side t ht, neg_eq_neg_one_mul (t^(1-2*(N:ℤ))), mul_pow]
  ring

open Polynomial in
theorem balanced {R : Type*} [CommRing R] (t : R) (N : ℕ) :
    (∏ i ∈ range N, (1-t^(2*i+1))^2) =
    ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : R) *
        t ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (t^2) (2*N) k := by
  let x : ℤ[X] := X
  let f := algebraMap ℤ[X] (FractionRing ℤ[X])
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hx : f x ≠ 0 := by
    rw [← map_zero f]
    exact fun h ↦ Polynomial.X_ne_zero (hf h)
  have hpoly : (∏ i ∈ range N, (1-x^(2*i+1))^2) =
      ∑ k ∈ range (2*N+1), ((Int.negOnePow ((k:ℤ)-(N:ℤ)) : ℤ) : ℤ[X]) *
        x ^ (((k:ℤ)-(N:ℤ)).natAbs^2) * TunnellQBin.choose (x^2) (2*N) k := by
    apply hf
    simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
      TunnellQBin.map_choose] using balanced_field (f x) hx N
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hxt : g x = t := by simp [g,x]
  simpa only [map_prod, map_sum, map_pow, map_sub, map_one, map_mul, map_intCast,
    TunnellQBin.map_choose,hxt] using congrArg g hpoly

end TunnellBalanced
namespace TunnellTriangular

open Polynomial Finset TunnellQBin
open LaurentPolynomial hiding C
open TunnellCubicFinite

variable {R : Type*} [CommRing R]

def plusFac (u : R) (n : ℕ) := ∏ j ∈ range n, (1+u^(j+1))

lemma odd_product (n : ℕ) :
    T ((n+1).choose 2:ℤ) * ∏ j ∈ range (2*n+1), (1+q^j*T (-(n:ℤ))) =
    2*(plusFac q n)^2 := by
  have he (j : ℕ) : 1+q^j*T (-(n:ℤ)) = 1+T ((j:ℤ)-n) := by
    simp only [q,T_pow,mul_one,←T_add,sub_eq_add_neg]
  have hs : (∏ j ∈ range (2*n+1), (1+(T ((j:ℤ)-n):L))) =
       (∏ j ∈ range n, (1+T (-(j+1:ℕ):ℤ))) * 2 * plusFac q n := by
    let f (j : ℕ) : L := 1+T ((j:ℤ)-n)
    change (∏ j ∈ range (2*n+1), f j) = _
    rw [show 2*n+1 = n+1+n by omega,prod_range_add,prod_range_succ,←prod_range_reflect f n]
    have hleft : (∏ x ∈ range n, f (n-1-x)) = ∏ j ∈ range n, (1+T (-(j+1:ℕ):ℤ)) := by
      apply prod_congr rfl
      intro i hi
      have := mem_range.mp hi
      dsimp [f]
      congr 2
      omega
    have hright : (∏ j ∈ range n, f (n+1+j)) = plusFac q n := by
      apply prod_congr rfl
      intro i hi
      simp only [f,q,T_pow,mul_one]
      congr 2
      omega
    rw [hleft,hright,show f n = 2 by simp [f]; ring]
  have hmul (N : ℕ) : T ((N+1).choose 2 : ℤ) *
        (∏ j ∈ range N, (1+(T (-(j+1:ℕ):ℤ):L))) = plusFac q N := by
    induction N with
    | zero => simp [plusFac]
    | succ N ih =>
      have hc : ((N+1+1).choose 2:ℤ) = ((N+1).choose 2:ℤ)+(N+1:ℕ) := by
        rw [Nat.choose_succ_succ,Nat.choose_one_right]
        push_cast; ring
      rw [hc,T_add,prod_range_succ,mul_mul_mul_comm,ih,show plusFac q (N+1) = plusFac q N * (1+q^(N+1)) by exact prod_range_succ ..]
      congr 1
      simp only [mul_add,mul_one,←T_add,add_neg_cancel,T_zero,q,T_pow]
      ring
  simp_rw [he]
  rw [hs]
  linear_combination 2*plusFac q n*hmul n

lemma triangular_laurent (n : ℕ) : plusFac q n ^ 2 =
    ∑ k ∈ range (n+1), q^((k+1).choose 2)*TunnellQBin.choose q (2*n+1) (n+1+k) := by
  let f (r : ℕ) : L := T ((n+1).choose 2:ℤ) *
      ((q^(r.choose 2)*TunnellQBin.choose q (2*n+1) r)*(T (-(n:ℤ)))^r)
  have hclean (r : ℕ) : f r = T (((n+1).choose 2:ℤ)+(r.choose 2:ℤ)-(n:ℤ)*r) *
      TunnellQBin.choose q (2*n+1) r := by
    simp only [f,q,T_pow,mul_one,sub_eq_add_neg,T_add]
    ring_nf
  have hpair (k : ℕ) (hk : k≤n) : f (n-k)+f (n+1+k) =
      2*(q^((k+1).choose 2)*TunnellQBin.choose q (2*n+1) (n+1+k)) := by
    have hc := choose_symm (2*n+1) (n-k) (by omega)
    rw [show 2*n+1-(n-k)=n+1+k by omega] at hc
    have hsub : ((n-k:ℕ):ℤ) = (n:ℤ)-k := Nat.cast_sub hk
    have hL : ((n+1).choose 2:ℤ) + ((n-k).choose 2:ℤ) - n*(n-k:ℕ) = ((k+1).choose 2:ℤ) := by
      have a := double_choose (n+1)
      have b := double_choose (n-k)
      have c := double_choose (k+1)
      rw [hsub] at b ⊢
      push_cast at a c
      nlinarith
    have hR : ((n+1).choose 2:ℤ) + ((n+1+k).choose 2:ℤ) - n*(n+1+k:ℕ) = ((k+1).choose 2:ℤ) := by
      have a := double_choose (n+1)
      have b := double_choose (n+1+k)
      have c := double_choose (k+1)
      push_cast at a b c ⊢
      nlinarith
    rw [hclean,hclean,hL,hR,hc]
    simp only [q,T_pow,mul_one]
    ring
  have ht : (2:L) ≠ 0 := fun e => (show (2:ℤ[X]) ≠ 0 by norm_num) (Polynomial.toLaurent_injective (by simpa only [map_ofNat,map_zero] using e))
  apply mul_left_cancel₀ ht
  rw [←odd_product n,expansion_eval,mul_sum,mul_sum]
  change (∑ r ∈ range (2*n+1+1), f r) = _
  rw [show 2*n+1+1=(n+1)+(n+1) by omega,sum_range_add,←sum_range_reflect f (n+1),←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  simpa only [Nat.add_sub_cancel] using hpair k (by have := mem_range.mp hk; omega)

theorem triangular (u : R) (n : ℕ) : plusFac u n ^ 2 =
    ∑ k ∈ range (n+1), u^((k+1).choose 2)*TunnellQBin.choose u (2*n+1) (n+1+k) := by
  have hp : plusFac (X:ℤ[X]) n ^ 2 =
      ∑ k ∈ range (n+1), X^((k+1).choose 2)*TunnellQBin.choose (X:ℤ[X]) (2*n+1) (n+1+k) := by
    apply Polynomial.toLaurent_injective
    simpa only [plusFac,map_pow,map_prod,map_add,map_one,map_sum,map_mul,map_choose,toLaurent_X]
      using triangular_laurent n
  let g := Polynomial.eval₂RingHom (Int.castRingHom R) u
  have hx : g X = u := by simp [g]
  simpa only [plusFac,map_pow,map_prod,map_add,map_one,map_sum,map_mul,map_choose,hx] using congrArg g hp


end TunnellTriangular
namespace TunnellQuaternionTheta

open Finset TunnellQBin TunnellTruncated TunnellTriangular

variable {R : Type*} [CommRing R]

lemma nil_pow {u : R} {d : ℕ} (hu : u^(d+1) = 0) {k : ℕ} (hk : k ≠ 0) :
    (u^k)^(d+1)=0 := by rw [←pow_mul,mul_comm,pow_mul,hu,zero_pow hk]

lemma plus_times_fac (u : R) (d : ℕ) : plusFac u d * fac u d = fac (u^2) d := by
  rw [plusFac,fac,fac,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [←pow_mul, mul_comm, pow_mul]
  ring

lemma triangular_sum {u : R} {d : ℕ} (hu : u^(d+1)=0) :
    (∑ k ∈ range (d+1), u^((k+1).choose 2)) * fac u d = fac (u^2) d ^ 2 := by
  let N := 2*d
  have hN : d ≤ N := by dsimp [N]; omega
  have hp : plusFac u N = plusFac u d := by
    apply (fac_unit u ⟨_,hu⟩ d).mul_left_injective
    change plusFac u N * fac u d = plusFac u d * fac u d
    calc plusFac u N * fac u d = plusFac u N * fac u N := by rw [fac_stable u hu hN]
         _ = _ := by rw [plus_times_fac,plus_times_fac,fac_stable (u^2) (nil_pow hu (by decide)) hN]
  have h := triangular u N
  rw [hp] at h
  have hs := congrArg (· * fac u d) h
  rw [sum_mul] at hs
  have hr (k : ℕ) (hk : k ≤ d) :
      u^((k+1).choose 2)*choose u (2*N+1) (N+1+k)*fac u d = u^((k+1).choose 2) := by
    rw [mul_assoc,choose_stable u hu _ _ (by dsimp [N]; omega) (by dsimp [N]; omega)
      (by dsimp [N]; omega),mul_one]
  have htail (k : ℕ) (hk : k ∉ range (d+1)) : u^((k+1).choose 2) = 0 := by
    have := triangle_ge k
    rw [mem_range] at hk
    exact pow_eq_zero_of_le (by omega) hu
  have ht : (∑ k ∈ range (N+1), u^((k+1).choose 2)*choose u (2*N+1) (N+1+k)*fac u d)
      = ∑ k ∈ range (d+1), u^((k+1).choose 2) := by
    rw [sum_subset (s₁:=range (d+1)) (s₂:=range (N+1)) (range_mono (by omega))
      (fun k _ hk => htail k hk)]
    apply sum_congr rfl
    intro k hk
    by_cases hk' : k ≤ d
    · exact hr k hk'
    · rw [htail k (by simpa using hk')]; ring
  rw [←ht,←hs,←plus_times_fac]
  ring

lemma fac_neg_product {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    fac t d * fac (-t) d * fac (t^4) d = fac (t^2) d ^ 3 := by
  have he (s : R) (hs : s^(d+1)=0) : fac s d =
       fac (s^2) d * ∏ i ∈ range d, (1-s^(2*i+1)) := by
    simpa only [fac_stable s hs (show d ≤ 2*d by omega)] using fac_even_odd s d
  let u := t^2
  let A := ∏ i ∈ range d, (1-t^(2*i+1))
  let B := ∏ i ∈ range d, (1-(-t)^(2*i+1))
  have hAB : A*B = ∏ i ∈ range d, (1-u^(2*i+1)) := by
    rw [show A*B = ∏ i ∈ range d, (1-t^(2*i+1))*(1-(-t)^(2*i+1)) by exact prod_mul_distrib.symm]
    apply prod_congr rfl
    intro i _
    rw [Odd.neg_pow (show Odd (2*i+1) from ⟨i,rfl⟩)]
    rw [show u^(2*i+1) = (t^(2*i+1))^2 by dsimp [u]; rw [←pow_mul,mul_comm,pow_mul]]
    ring
  have hplus : fac t d = fac u d * A := he _ ht
  have hminus : fac (-t) d = fac u d * B := by
    simpa only [neg_sq] using he (-t) (by rw [neg_eq_neg_one_mul t,mul_pow,ht,mul_zero])
  have hdouble : fac u d = fac (t^4) d * (A*B) := by
    rw [hAB,←show u^2 = t^4 by dsimp [u]; rw [←pow_mul]]
    exact he _ (nil_pow ht (by decide))
  rw [hplus,hminus,hdouble]
  ring


lemma unsign (t : R) (j : ℤ) : ((j.negOnePow:ℤ):R)*(-t)^j.natAbs^2 = t^j.natAbs^2 := by
  rw [Int.coe_negOnePow,neg_eq_neg_one_mul t,mul_pow,←mul_assoc,←pow_add]
  have he (k : ℕ) : Even (k+k^2) := by
    obtain ⟨l,rfl|rfl⟩ := Nat.even_or_odd' k
    · exact ⟨l+2*l^2,by ring⟩
    · exact ⟨2*l^2+3*l+1,by ring⟩
  rw [(he _).neg_one_pow,one_mul]

end TunnellQuaternionTheta

end

namespace MO106267

open Finset TunnellQBin TunnellTruncated TunnellQuaternionTheta

section FiniteIdentity

variable {R : Type*} [CommRing R]

def psi (t : R) (d : ℕ) : R := ∑ k ∈ range (d+1), t^((k+1).choose 2)

def omegaWeight (t : R) (d : ℕ) : R :=
  ∑ k ∈ range (d+1), (-1)^k * (2*k+1:R) * t^((k+1).choose 2)

noncomputable def theta (t : R) (d : ℕ) : R :=
  ∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), ((j.negOnePow:ℤ):R)*t^(j.natAbs^2)

lemma nil_neg {t : R} {d : ℕ} (ht : t^(d+1)=0) : (-t)^(d+1)=0 := by
  rw [neg_eq_neg_one_mul, mul_pow, ht, mul_zero]

lemma theta_fac {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    theta t d * fac (t^2) d = fac t d ^ 2 :=
  (theta_stabilized t d (2*d) (by omega) ht (TunnellBalanced.balanced t (2*d))).symm

lemma psi_fac {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    psi t d * fac t d = fac (t^2) d ^ 2 := triangular_sum ht

lemma omega_fac {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    omegaWeight t d = fac t d ^ 3 :=
  (cubic_stabilized t d (2*d) (by omega) ht (TunnellCubicFinite.cubic t (2*d))).symm

lemma fac_unit_of_nil {t : R} {d : ℕ} (ht : t^(d+1)=0) : IsUnit (fac t d) :=
  fac_unit _ ⟨_,ht⟩ _

lemma psi_theta_sq {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    psi t d * theta t d ^ 2 = omegaWeight t d := by
  rw [omega_fac ht]
  have u := (fac_unit_of_nil ht).mul ((fac_unit_of_nil (nil_pow ht (k:=2) (by decide))).pow 2)
  apply u.mul_left_injective
  calc
    _ = (psi t d * fac t d) * (theta t d * fac (t^2) d)^2 := by ring
    _ = _ := by rw [psi_fac ht, theta_fac ht]; ring

lemma psi_duplication {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    psi t d ^ 2 = psi (t^2) d * theta (-t) d := by
  have ht2 := nil_pow ht (k:=2) (by decide)
  have hneg := theta_fac (nil_neg ht)
  rw [neg_sq] at hneg
  have htri := triangular_sum ht2
  change psi (t^2) d * fac (t^2) d = fac ((t^2)^2) d ^ 2 at htri
  rw [← pow_mul (a := t), show 2*2=4 by decide] at htri
  have u := ((fac_unit_of_nil ht).pow 2).mul ((fac_unit_of_nil ht2).pow 2)
  apply u.mul_left_injective
  calc
    _ = (psi t d * fac t d)^2 * fac (t^2) d ^ 2 := by ring
    _ = fac (t^2) d ^ 6 := by rw [psi_fac ht]; ring
    _ = (fac t d * fac (-t) d * fac (t^4) d)^2 := by rw [fac_neg_product ht]; ring
    _ = (psi (t^2) d * fac (t^2) d) * (theta (-t) d * fac (t^2) d) *
        fac t d ^ 2 := by rw [htri,hneg]; ring
    _ = _ := by ring

lemma theta_duplication {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    theta t d * theta (-t) d = theta (t^2) d ^ 2 := by
  have ht2 := nil_pow ht (k:=2) (by decide)
  have ht4 := nil_pow ht (k:=4) (by decide)
  have hneg := theta_fac (nil_neg ht)
  rw [neg_sq] at hneg
  have h2 := theta_fac ht2
  rw [← pow_mul (a := t), show 2*2=4 by decide] at h2
  have u := ((fac_unit_of_nil ht2).pow 2).mul ((fac_unit_of_nil ht4).pow 2)
  apply u.mul_left_injective
  calc
    _ = (theta t d * fac (t^2) d) * (theta (-t) d * fac (t^2) d) *
        fac (t^4) d ^ 2 := by ring
    _ = (fac t d * fac (-t) d * fac (t^4) d)^2 := by rw [theta_fac ht,hneg]; ring
    _ = fac (t^2) d ^ 6 := by rw [fac_neg_product ht]; ring
    _ = (theta (t^2) d * fac (t^4) d)^2 * fac (t^2) d ^ 2 := by rw [h2]; ring
    _ = _ := by ring

lemma psi_cubic_twist {t : R} {d : ℕ} (ht : t^(d+1)=0) :
    psi t d ^ 3 * theta (t^2) d = omegaWeight (-t) d * psi (t^2) d := by
  have ht2 := nil_pow ht (k:=2) (by decide)
  have ht4 := nil_pow ht (k:=4) (by decide)
  have htri := triangular_sum ht2
  change psi (t^2) d * fac (t^2) d = fac ((t^2)^2) d ^ 2 at htri
  rw [← pow_mul (a := t), show 2*2=4 by decide] at htri
  have h2 := theta_fac ht2
  rw [← pow_mul (a := t), show 2*2=4 by decide] at h2
  have u := ((fac_unit_of_nil ht).pow 3).mul
    ((fac_unit_of_nil ht4).mul (fac_unit_of_nil ht2))
  apply u.mul_left_injective
  calc
    _ = (psi t d * fac t d)^3 * (theta (t^2) d * fac (t^4) d) *
        fac (t^2) d := by ring
    _ = fac (t^2) d ^ 9 := by rw [psi_fac ht, h2]; ring
    _ = (fac t d * fac (-t) d * fac (t^4) d)^3 := by rw [fac_neg_product ht]; ring
    _ = _ := by
      rw [omega_fac (nil_neg ht)]
      linear_combination -(fac t d ^ 3 * fac (-t) d ^ 3 * fac (t^4) d) * htri

end FiniteIdentity

end MO106267


namespace MO106267

open Finset PowerSeries
open OMA.S_mo_106267

abbrev PS := PowerSeries ℤ

noncomputable def seq (e : ℕ → ℕ) (w : ℕ → ℤ) : PS :=
  PowerSeries.mk fun n => ∑ k ∈ range (n+1), if e k = n then w k else 0

lemma coeff_seq (e : ℕ → ℕ) (w : ℕ → ℤ) (n : ℕ) :
    coeff n (seq e w) = ∑ k ∈ range (n+1), if e k = n then w k else 0 := coeff_mk _ _

lemma coeff_seq_at {e : ℕ → ℕ} {w : ℕ → ℤ} (he : Function.Injective e) {k n : ℕ}
    (hk : k ≤ n) (h : e k = n) : coeff n (seq e w) = w k := by
  rw [coeff_seq, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · simp [h]
  · intro j _ hj
    exact if_neg (fun h' => hj (he (h'.trans h.symm)))

lemma coeff_seq_zero {e : ℕ → ℕ} {w : ℕ → ℤ} {n : ℕ} (h : ∀ k, e k ≠ n) :
    coeff n (seq e w) = 0 := by
  simp [coeff_seq, h]

lemma coeff_seq_mul_zero {e g : ℕ → ℕ} {w v : ℕ → ℤ} {n : ℕ}
    (hn : ∀ a b, e a + g b ≠ n) : coeff n (seq e w * seq g v) = 0 := by
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a,ha⟩ := hi
    rw [coeff_seq_zero (e := g) (n := j) (fun b hb => hn a b (by omega)), mul_zero]
  · rw [coeff_seq_zero (fun a ha => hi ⟨a,ha⟩), zero_mul]

lemma coeff_seq_mul_at {e g : ℕ → ℕ} {w v : ℕ → ℤ} {n a b : ℕ}
    (he : Function.Injective e) (hg : Function.Injective g)
    (hle : a ≤ e a) (hlg : b ≤ g b) (hn : e a + g b = n)
    (hu : ∀ c d, e c + g d = n → c = a ∧ d = b) :
    coeff n (seq e w * seq g v) = w a * v b := by
  rw [coeff_mul, sum_eq_single_of_mem (e a,g b) (Finset.HasAntidiagonal.mem_antidiagonal.mpr hn)]
  · rw [coeff_seq_at he hle rfl, coeff_seq_at hg hlg rfl]
  · rintro ⟨i,j⟩ hij hne
    have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ∃ c, e c = i
    · obtain ⟨c,hc⟩ := hi
      rw [coeff_seq_zero (e := g) (n := j) (fun d hd => hne (by
        obtain ⟨rfl,rfl⟩ := hu c d (by omega)
        simp [hc,hd])), mul_zero]
    · rw [coeff_seq_zero (fun c hc => hi ⟨c,hc⟩), zero_mul]

def oddExp (s k : ℕ) : ℕ := s * (2*k+1)^2

def sqExp (s k : ℕ) : ℕ := s * (k+1)^2

noncomputable def A (s : ℕ) : PS := seq (oddExp s) (fun _ => 1)

def signedOdd (k : ℕ) : ℤ := (-1)^k * (2*(k:ℤ)+1)

def signedOddEight (k : ℕ) : ℤ := (-1)^(k+(k+1).choose 2) * (2*(k:ℤ)+1)

noncomputable def B (s : ℕ) : PS := seq (oddExp s) signedOdd

noncomputable def B8 : PS := seq (oddExp 1) signedOddEight

noncomputable def T (s : ℕ) : PS := 1 + C 2 * seq (sqExp s) (fun _ => 1)

noncomputable def U (s : ℕ) : PS := 1 + C 2 * seq (sqExp s) (fun k => (-1)^(k+1))

lemma oddExp_le {s : ℕ} (hs : 0 < s) (k : ℕ) : k ≤ oddExp s k := by
  unfold oddExp
  exact (by nlinarith : k ≤ (2*k+1)^2).trans (Nat.le_mul_of_pos_left _ hs)

lemma sqExp_le {s : ℕ} (hs : 0 < s) (k : ℕ) : k ≤ sqExp s k := by
  unfold sqExp
  exact (by nlinarith : k ≤ (k+1)^2).trans (Nat.le_mul_of_pos_left _ hs)

lemma oddExp_inj {s : ℕ} (hs : 0 < s) : Function.Injective (oddExp s) := by
  intro a b h
  unfold oddExp at h
  have he : (2*a+1)^2 = (2*b+1)^2 := Nat.eq_of_mul_eq_mul_left hs h
  have := Nat.pow_left_injective (by decide : 2 ≠ 0) he
  omega

lemma sqExp_inj {s : ℕ} (hs : 0 < s) : Function.Injective (sqExp s) := by
  intro a b h
  unfold sqExp at h
  have he : (a+1)^2 = (b+1)^2 := Nat.eq_of_mul_eq_mul_left hs h
  have := Nat.pow_left_injective (by decide : 2 ≠ 0) he
  omega

lemma oddSquare_mod8 (k : ℕ) : (2*k+1)^2 % 8 = 1 := by
  have hm := Nat.mod_lt k (by decide : 0 < 8)
  have h : 2*k+1 ≡ 2*(k%8)+1 [MOD 8] :=
    ((Nat.mod_modEq k 8).symm.mul_left 2).add (Nat.ModEq.refl 1)
  refine (h.pow 2).trans (show (2*(k%8)+1)^2 ≡ 1 [MOD 8] from ?_)
  change (2*(k%8)+1)^2 % 8 = 1
  interval_cases (k%8) <;> decide

def coeffSupported {R : Type*} [Semiring R] (r : ℕ) (g : PowerSeries R) : Prop :=
  ∀ n, n % 8 ≠ r % 8 → coeff n g = 0

lemma support_mul {R : Type*} [Semiring R] {r s : ℕ} {g h : PowerSeries R}
    (hg : coeffSupported r g) (hh : coeffSupported s h) : coeffSupported (r+s) (g*h) := by
  intro n hn
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hij' : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hi : i % 8 = r % 8
  · have hj : j % 8 ≠ s % 8 := by
      intro hj
      apply hn
      rw [← hij']
      exact Nat.ModEq.add (show i ≡ r [MOD 8] from hi) (show j ≡ s [MOD 8] from hj)
    rw [hh j hj,mul_zero]
  · rw [hg i hi,zero_mul]

lemma support_one {R : Type*} [Semiring R] : coeffSupported 0 (1 : PowerSeries R) := by
  intro n hn
  rw [coeff_one, if_neg]
  rintro rfl
  exact hn rfl

lemma support_pow {R : Type*} [Semiring R] {r : ℕ} {g : PowerSeries R}
    (hg : coeffSupported r g) (k : ℕ) : coeffSupported (k*r) (g^k) := by
  induction k with
  | zero => simpa only [zero_mul,pow_zero] using (support_one (R := R))
  | succ k ih => simpa only [Nat.succ_mul,pow_succ] using support_mul ih hg

lemma support_A (s : ℕ) : coeffSupported s (A s) := by
  intro n hn
  apply coeff_seq_zero
  intro k hk
  exact hn (by
    rw [← hk, oddExp,Nat.mul_mod,oddSquare_mod8,mul_one,Nat.mod_mod])

lemma support_T (s : ℕ) (hs : 8 ∣ s) : coeffSupported 0 (T s) := by
  intro n hn
  have hz : coeff n (seq (sqExp s) fun _ => 1) = 0 := by
    apply coeff_seq_zero
    intro k hk
    exact hn (Nat.dvd_iff_mod_eq_zero.mp (hk ▸ dvd_mul_of_dvd_left hs _))
  simp only [T,map_add,coeff_C_mul,hz,mul_zero,add_zero]
  exact support_one n hn

lemma mod2_A (s : ℕ) (hs : 0 < s) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (A s) =
    expand s (Nat.ne_of_gt hs) f := by
  classical
  ext n
  rw [coeff_map, coeff_expand]
  by_cases h : ∃ k, oddExp s k = n
  · obtain ⟨k,hk⟩ := h
    have hle : k ≤ n := hk ▸ oddExp_le hs k
    have hd : s ∣ n := ⟨_,hk.symm⟩
    have hdiv : n / s = (2*k+1)^2 := by rw [← hk,oddExp,Nat.mul_div_cancel_left _ hs]
    rw [A, coeff_seq_at (oddExp_inj hs) hle hk, if_pos hd, f,coeff_mk,hdiv,if_pos ⟨k,rfl⟩]
    simp
  · have hzero : coeff n (A s) = 0 := coeff_seq_zero (fun k hk => h ⟨k,hk⟩)
    rw [hzero,map_zero]
    split_ifs with hd
    · rw [f,coeff_mk,if_neg]
      rintro ⟨k,hk⟩
      apply h
      refine ⟨k,?_⟩
      simpa only [oddExp, ← hk] using Nat.mul_div_cancel' hd
    · rfl

lemma square_expand (g : PowerSeries (ZMod 2)) : g^2 = expand 2 (by decide) g := by
  have h : PowerSeries.map (frobenius (ZMod 2) 2) (expand 2 (by decide) g) = g ^ 2 :=
    MvPowerSeries.map_frobenius_expand 2 (by decide) (f := g)
  rw [← h]
  apply PowerSeries.ext
  intro n
  rw [coeff_map]
  change (coeff n (expand 2 (by decide) g)) ^ 2 = coeff n (expand 2 (by decide) g)
  exact ZMod.pow_card _

lemma mod2_A_one : PowerSeries.map (Int.castRingHom (ZMod 2)) (A 1) = f := by
  rw [mod2_A 1 (by decide)]
  ext n
  simp

lemma expand_pow (k : ℕ) : expand (2^k) (by positivity) f = f^(2^k) := by
  induction k with
  | zero =>
    ext n
    norm_num [coeff_expand]
  | succ k ih =>
    have h := expand_mul 2 (by decide) (2^k) (by positivity) f
    rw [ih, ← square_expand, ← pow_mul, mul_comm (2^k) 2] at h
    simpa only [pow_succ'] using h

lemma mod2_A_pow (k : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod 2)) (A (2^k)) = f^(2^k) :=
  (mod2_A _ (by positivity)).trans (expand_pow k)

end MO106267

namespace MO106267

open Finset PowerSeries TunnellQuaternionTheta TunnellTruncated

noncomputable def res (d : ℕ) :=
  Ideal.Quotient.mk (Ideal.span ({(X : PS)^(d+1)} : Set PS))

lemma res_eq {d : ℕ} {a b : PS} :
    res d a = res d b ↔ ∀ n ≤ d, coeff n a = coeff n b := by
  rw [res, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, Nat.lt_succ_iff]

lemma res_ext {a b : PS} (h : ∀ d, res d a = res d b) : a = b := by
  ext n
  exact res_eq.mp (h n) n le_rfl

lemma res_x_nil (d : ℕ) : (res d X)^(d+1) = 0 := by
  rw [← map_pow, res, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma C_int (z : ℤ) : C z = (z : PS) := by
  simpa only [Int.cast_id] using map_intCast (C : ℤ →+* PS) z

lemma res_seq (d : ℕ) (e : ℕ → ℕ) (w : ℕ → ℤ) (he : ∀ k, k ≤ e k) :
    res d (seq e w) = ∑ k ∈ range (d+1), (w k : _)* (res d X)^(e k) := by
  simp only [← map_intCast (res d), ← C_int, ← map_pow, ← map_mul, ← map_sum]
  apply res_eq.mpr
  intro n hn
  simp only [coeff_seq, map_sum, coeff_C_mul_X_pow, eq_comm (a:=n)]
  apply sum_subset (range_mono (by omega))
  intro k _ hk
  exact if_neg (by have := he k; simp only [mem_range, not_lt] at hk; omega)

lemma exp_tri (k : ℕ) : (2*k+1)^2 = 1+8*(k+1).choose 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma res_A (d s : ℕ) (hs : 0 < s) :
    res d (A s) = (res d X)^s * psi ((res d X)^(8*s)) d := by
  rw [A,res_seq d _ _ (oddExp_le hs),psi,mul_sum]
  apply sum_congr rfl
  intro k _
  simp only [Int.cast_one, one_mul,oddExp,exp_tri, ← pow_mul, ← pow_add]
  congr 1
  ring

lemma res_B (d s : ℕ) (hs : 0 < s) :
    res d (B s) = (res d X)^s * omegaWeight ((res d X)^(8*s)) d := by
  rw [B,res_seq d _ _ (oddExp_le hs),omegaWeight,mul_sum]
  apply sum_congr rfl
  intro k _
  push_cast [signedOdd]
  rw [show oddExp s k = s + (8*s)*(k+1).choose 2 by rw [oddExp,exp_tri]; ring]
  simp only [pow_add,pow_mul]
  ring

lemma res_B8 (d : ℕ) :
    res d B8 = res d X * omegaWeight (-((res d X)^8)) d := by
  rw [B8,res_seq d _ _ (oddExp_le (by decide : 0 < 1)),omegaWeight,mul_sum]
  apply sum_congr rfl
  intro k _
  push_cast [signedOddEight]
  rw [show oddExp 1 k = 1 + 8*(k+1).choose 2 by simp [oddExp,exp_tri]]
  simp only [pow_add, pow_one, pow_mul]
  have h : -((res d X)^8) = -1 * (res d X)^8 := by ring
  rw [h,mul_pow]
  ring

lemma centered_pairs {R : Type*} [CommRing R] (d : ℕ) (f : ℤ → R) :
    (∑ j ∈ Icc (-(d:ℤ)) (d:ℤ), f j) =
      f 0 + ∑ k ∈ range d, (f ((k:ℤ)+1) + f (-((k:ℤ)+1))) := by
  rw [← centered_sum d f, show 2*d+1 = d+(d+1) by omega, sum_range_add, sum_range_succ',
    ← sum_range_reflect (fun k : ℕ => f ((k:ℤ)-(d:ℤ))) d, sum_add_distrib]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have he : (∑ k ∈ range d, f ((d-1-k:ℕ)-(d:ℤ))) =
      ∑ k ∈ range d, f (-((k:ℤ)+1)) := by
    apply sum_congr rfl
    intro k hk
    congr 1
    have := mem_range.mp hk
    omega
  rw [he]
  ac_rfl

lemma theta_as_positive {R : Type*} [CommRing R] (t : R) (d : ℕ) :
    theta t d = 1 + 2 * ∑ k ∈ range d, (-1:R)^(k+1) * t^((k+1)^2) := by
  rw [theta, centered_pairs]
  simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, Int.natAbs_zero, zero_pow
    (by decide : 2 ≠ 0), pow_zero, one_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← Nat.cast_succ, Int.cast_negOnePow_natCast, Int.negOnePow_neg,
    Int.cast_negOnePow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
  simp only [Nat.succ_eq_add_one]
  ring

lemma theta_unsigned {R : Type*} [CommRing R] (t : R) (d : ℕ) :
    theta (-t) d = 1 + 2 * ∑ k ∈ range d, t^((k+1)^2) := by
  unfold theta
  simp only [unsign]
  rw [centered_pairs]
  simp only [Int.natAbs_zero, zero_pow (by decide : 2 ≠ 0), pow_zero, mul_sum]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← Nat.cast_succ, Int.natAbs_neg, Int.natAbs_natCast]
  simp only [Nat.succ_eq_add_one]
  ring

lemma res_T (d s : ℕ) (hs : 0 < s) :
    res d (T s) = theta (-((res d X)^s)) d := by
  rw [T,map_add,map_one,map_mul,C_int,map_intCast,res_seq d _ _ (sqExp_le hs),
    theta_unsigned, sum_range_succ]
  simp only [Int.cast_one,one_mul, sqExp, pow_mul]
  have hz : ((res d X)^s)^((d+1)^2)=0 :=
    pow_eq_zero_of_le (by nlinarith [Nat.le_mul_self (d+1)]) (nil_pow (res_x_nil d) hs.ne')
  simp [hz]

lemma res_U (d s : ℕ) (hs : 0 < s) :
    res d (U s) = theta ((res d X)^s) d := by
  rw [U,map_add,map_one,map_mul,C_int,map_intCast,res_seq d _ _ (sqExp_le hs),
    theta_as_positive, sum_range_succ]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, sqExp, pow_mul]
  have hz : ((res d X)^s)^((d+1)^2)=0 :=
    pow_eq_zero_of_le (by nlinarith [Nat.le_mul_self (d+1)]) (nil_pow (res_x_nil d) hs.ne')
  simp [hz]

lemma B_identity (s : ℕ) (hs : 0 < s) : B s = A s * U (8*s)^2 := by
  apply res_ext
  intro d
  rw [map_mul,map_pow,res_B d s hs,res_A d s hs,res_U d (8*s) (by positivity)]
  have h := psi_theta_sq (nil_pow (res_x_nil d) (k:=8*s) (by positivity))
  rw [mul_assoc,h]

lemma A_duplication : A 2 ^ 2 = A 4 * T 16 := by
  apply res_ext
  intro d
  rw [map_mul,map_pow,res_A d 2 (by decide),res_A d 4 (by decide),res_T d 16 (by decide)]
  have h := psi_duplication (nil_pow (res_x_nil d) (k:=16) (by decide))
  rw [← pow_mul, show 16*2=32 by decide] at h
  norm_num
  rw [mul_pow,h]
  ring

lemma T_duplication (s : ℕ) (hs : 0 < s) : T s * U s = U (2*s)^2 := by
  apply res_ext
  intro d
  rw [map_mul,map_pow,res_T d s hs,res_U d s hs,res_U d (2*s) (by positivity)]
  rw [mul_comm,theta_duplication (nil_pow (res_x_nil d) (k:=s) hs.ne'),
    ← pow_mul, Nat.mul_comm s 2]

lemma B8_identity : A 1 ^ 3 * U 16 = B8 * A 2 := by
  apply res_ext
  intro d
  rw [map_mul,map_mul,map_pow,res_A d 1 (by decide),res_A d 2 (by decide),
    res_U d 16 (by decide),res_B8]
  have h := psi_cubic_twist (nil_pow (res_x_nil d) (k:=8) (by decide))
  rw [← pow_mul, show 8*2=16 by decide] at h
  norm_num
  rw [mul_pow, mul_assoc, h]
  ring

end MO106267


section

/- Integral quaternion norm shells, rotations, and the weight on a coordinate. -/

namespace TunnellQuaternion

open Finset Quaternion


abbrev QInt := Quaternion ℤ

lemma normSq_mk (a b c d : ℤ) : Quaternion.normSq (⟨a,b,c,d⟩:QInt) = a^2+b^2+c^2+d^2 := Quaternion.normSq_def' _

abbrev coordsEquiv := Quaternion.equivProd ℤ

noncomputable def quatShell (N : ℕ) : Finset QInt :=
  let I := Icc (-(N:ℤ)) (N:ℤ)
  ((I ×ˢ (I ×ˢ (I ×ˢ I))).map coordsEquiv.symm.toEmbedding).filter (fun q => Quaternion.normSq q=N)

@[simp] lemma mem_quatShell {q : QInt} {N : ℕ} : q ∈ quatShell N ↔ Quaternion.normSq q=N := by
  simp only [quatShell,mem_filter,mem_map_equiv]
  refine ⟨And.right,fun hn => ⟨?_,hn⟩⟩
  rw [Quaternion.normSq_def'] at hn
  obtain ⟨a,b,c,d⟩ := q
  change a^2+b^2+c^2+d^2 = (N:ℤ) at hn
  simp only [mem_product,mem_Icc]
  change (- (N:ℤ) ≤ a ∧ a ≤ N) ∧ (- (N:ℤ) ≤ b ∧ b ≤ N) ∧
    (- (N:ℤ) ≤ c ∧ c ≤ N) ∧ - (N:ℤ) ≤ d ∧ d ≤ N
  have hb (x : ℤ) (h : x^2 ≤ N) : -(N:ℤ) ≤ x ∧ x ≤ N := by
    constructor <;> by_contra! he
    · have := mul_nonneg_of_nonpos_of_nonpos (by omega : x ≤ 0) (by omega : x+1 ≤ 0)
      nlinarith
    · have := mul_nonneg (by omega : 0 ≤ x) (by omega : 0 ≤ x-1)
      nlinarith
  exact ⟨hb _ (by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d]),
    hb _ (by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])⟩

end TunnellQuaternion

end

section

/- Explicit splitting of the Hamilton quaternion algebra at odd primes. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {K : Type*} [Field K]

def matrixOf (a b : K) (x : Quaternion K) : Matrix (Fin 2) (Fin 2) K :=
  !![x.re + a*x.imJ + b*x.imK, x.imI+b*x.imJ-a*x.imK;
     -x.imI+b*x.imJ-a*x.imK, x.re-a*x.imJ-b*x.imK]

def splitHom (a b : K) (hab : a^2+b^2 = -1) : Quaternion K →+* Matrix (Fin 2) (Fin 2) K where
  toFun := matrixOf a b
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring
  map_mul' x y := by
    have hb : b^2= -1-a^2 := by linear_combination hab
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf <;> rw [hb] <;> ring

lemma split_det (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    (splitHom a b hab x).det = normSq x := by
  change (matrixOf a b x).det = _
  simp [Matrix.det_fin_two,matrixOf,normSq_def']
  linear_combination -(x.imJ^2+x.imK^2)*hab

lemma split_star (a b : K) (hab : a^2+b^2 = -1) (x : Quaternion K) :
    splitHom a b hab (star x) = (splitHom a b hab x).adjugate := by
  change matrixOf a b (star x) = (matrixOf a b x).adjugate
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring

def quaternionOf (a b : K) (m : Matrix (Fin 2) (Fin 2) K) : Quaternion K :=
  ⟨(m 0 0+m 1 1)/2,(m 0 1-m 1 0)/2,
    -(a*(m 0 0-m 1 1) + b*(m 0 1+m 1 0))/2,
    -(b*(m 0 0-m 1 1) - a*(m 0 1+m 1 0))/2⟩

lemma split_iso (a b : K) (hab : a^2+b^2 = -1) (htwo : (2:K) ≠ 0) :
    Function.Bijective (splitHom a b hab) := by
  have hb : b^2 = -1-a^2 := by linear_combination hab
  have left : Function.LeftInverse (quaternionOf a b) (splitHom a b hab) := by
    intro x
    change quaternionOf a b (matrixOf a b x) = x
    ext <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  have right : Function.RightInverse (quaternionOf a b) (splitHom a b hab) := by
    intro M
    change matrixOf a b (quaternionOf a b M) = M
    ext i j
    fin_cases i <;> fin_cases j <;> dsimp [matrixOf,quaternionOf] <;> field_simp <;> ring_nf <;> rw [hb] <;> ring
  exact ⟨left.injective,right.surjective⟩

lemma exists_splitting (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ a b : ZMod p, a^2+b^2 = -1 ∧ (2:ZMod p) ≠ 0 := by
  obtain ⟨a,b,ha,hb,h⟩ := Nat.sq_add_sq_zmodEq p (-1)
  refine ⟨a,b,?_,?_⟩
  · exact_mod_cast ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h)
  · intro he
    have hh := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using he)
    have := (Nat.dvd_prime Nat.prime_two).mp hh
    have := (Fact.out : p.Prime).ne_one
    tauto

end TunnellQuaternion

end

section

/- Projective lines and rank-one quaternion reductions modulo an odd prime. -/

namespace TunnellQuaternion

open Matrix

variable {K : Type*} [Field K]
abbrev M2 (K : Type*) := Matrix (Fin 2) (Fin 2) K
abbrev V2 (K : Type*) := Fin 2 → K

def inLine (l : Option K) (M : M2 K) : Prop :=
  match l with
  | none => ∀ j, M 0 j = 0
  | some r => ∀ j, M 1 j = r*M 0 j

def direction (l : Option K) : V2 K := match l with
  | none => ![0,1]
  | some r => ![1,r]

def rowOf (l : Option K) (M : M2 K) : V2 K := match l with
  | none => M 1
  | some _ => M 0

lemma line_factored {l : Option K} {M : M2 K} (h : inLine l M) :
    vecMulVec (direction l) (rowOf l M) = M := by
  ext i j
  cases l <;> fin_cases i <;> fin_cases j <;> simp_all [inLine,rowOf,direction,vecMulVec]

lemma line_mul {l : Option K} {M : M2 K} (h : inLine l M) (B : M2 K) :
    inLine l (M*B) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [Matrix.mul_apply,h]
  | some r =>
    intro j
    change ∀ j, M 1 j=r*M 0 j at h
    simp [Matrix.mul_apply,h,mul_assoc,mul_add]

lemma line_smul {l : Option K} {M : M2 K} (h : inLine l M) (t : K) :
    inLine l (t • M) := by
  cases l with
  | none => change ∀ j, M 0 j = 0 at h; intro j; simp [h]
  | some r => intro j; change ∀ j, M 1 j = r*M 0 j at h; simp [h,mul_left_comm]

lemma det_line {l : Option K} {M : M2 K} (h : inLine l M) : M.det=0 := by
  cases l <;> simp_all [inLine, Matrix.det_fin_two] <;> ring

lemma line_unique (M : M2 K) (h : M≠0) (hd : M.det=0) : ∃! l, inLine l M := by
  by_cases h0 : ∀ j, M 0 j=0
  · refine ⟨none,h0,?_⟩
    rintro (_|r) he
    · rfl
    · change ∀ j, M 1 j=r*M 0 j at he; exfalso; apply h; ext i j; fin_cases i <;> simp [h0,he]
  · obtain ⟨j,hj⟩ := not_forall.mp h0
    refine ⟨some (M 1 j/M 0 j),?_,?_⟩
    · intro k
      rw [div_mul_eq_mul_div,eq_div_iff hj]
      rw [Matrix.det_fin_two] at hd
      fin_cases j <;> fin_cases k
      · rfl
      · change M 1 1 * M 0 0 = M 1 0 * M 0 1; linear_combination hd
      · change M 1 0 * M 0 1 = M 1 1 * M 0 0; linear_combination -hd
      · rfl
    · rintro (_|r) he
      · exact False.elim (hj (he j))
      · congr 1
        exact (eq_div_iff hj).mpr (he j).symm

lemma adj_mul_zero_iff {l : Option K} {A : M2 K} (hA : A≠0)
    (hdl : inLine l A) (B : M2 K) : A.adjugate * B = 0 ↔ inLine l B := by
  by_cases hr : rowOf l A = 0
  · have := line_factored hdl
    rw [hr, Matrix.vecMulVec_zero] at this
    exact False.elim (hA this.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  rw [Matrix.adjugate_fin_two]
  cases l with
  | none =>
    change ∀ j, A 0 j=0 at hdl
    change A 1 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i <;> grind
    · intro h; change ∀ j, B 0 j=0 at h; ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h]
  | some r =>
    change ∀ j, A 1 j=r*A 0 j at hdl
    change A 0 i ≠ 0 at hi
    constructor
    · intro h j
      have h₀ := congrArg (fun M:M2 K => M 0 j) h
      have h₁ := congrArg (fun M:M2 K => M 1 j) h
      simp [Matrix.mul_apply,Fin.sum_univ_two,hdl] at h₀ h₁
      fin_cases i
      · apply mul_left_cancel₀ hi
        change A 0 0 * B 1 j = A 0 0 * (r*B 0 j)
        linear_combination h₁
      · apply mul_left_cancel₀ hi
        change A 0 1 * B 1 j = A 0 1 * (r*B 0 j)
        linear_combination -h₀
    · intro h; change ∀ j, B 1 j=r*B 0 j at h
      ext i j; fin_cases i <;> simp [Matrix.mul_apply,Fin.sum_univ_two,hdl,h] <;> ring

end TunnellQuaternion

end

section

/- Descent of integral Hamilton quaternions inside specified right ideals modulo an odd prime. -/

namespace TunnellQuaternion

open Quaternion


def redFun (p : ℕ) (q : Quaternion ℤ) : Quaternion (ZMod p) := ⟨q.re,q.imI,q.imJ,q.imK⟩

def red (p : ℕ) : Quaternion ℤ →+* Quaternion (ZMod p) where
  toFun := redFun p
  map_add' x y := by apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_add,Quaternion.imI_add,Quaternion.imJ_add,Quaternion.imK_add] <;> simp [redFun]
  map_mul' x y := by
    apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> simp [redFun]
  map_zero' := by ext <;> simp [redFun]
  map_one' := by ext <;> simp [redFun]

lemma red_apply (p : ℕ) (x : Quaternion ℤ) : red p x = redFun p x := rfl

lemma red_star (p : ℕ) (x : Quaternion ℤ) : red p (star x) = star (red p x) := by
  change redFun p (star x) = star (redFun p x)
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star] <;> simp [redFun]

lemma red_norm (p : ℕ) (x : Quaternion ℤ) : ((normSq x:ℤ) : ZMod p) = normSq (red p x) := by
  rw [normSq_def',normSq_def']
  simp [red_apply,redFun]

lemma red_smul (p : ℕ) (t : ℤ) (x : Quaternion ℤ) :
    red p (t • x) = (t:ZMod p) • red p x := by
  change redFun p (t • x) = (t:ZMod p) • redFun p x
  apply QuaternionAlgebra.ext <;> simp only [Quaternion.re_smul,Quaternion.imI_smul,Quaternion.imJ_smul,Quaternion.imK_smul] <;> simp [redFun,smul_eq_mul]

lemma norm_smul (t : ℤ) (x : Quaternion ℤ) : normSq (t • x) = t^2*normSq x := by
  rw [← coe_mul_eq_smul, map_mul, normSq_coe]

lemma div_iff (m : ℕ) (q : Quaternion ℤ) : red m q = 0 ↔ ∃ v : Quaternion ℤ, q = (m:ℤ) • v := by
  constructor
  · intro h
    have hd (a : ℤ) (ha : (a:ZMod m)=0) : a=(m:ℤ)*(a/m) :=
      (Int.mul_ediv_cancel' (ZMod.intCast_zmod_eq_zero_iff_dvd a m |>.mp ha)).symm
    refine ⟨⟨q.re/m,q.imI/m,q.imJ/m,q.imK/m⟩,?_⟩
    cases q with | mk a b c d =>
      exact QuaternionAlgebra.ext (hd a (congrArg (fun q : Quaternion (ZMod m) => q.re) h)) (hd b (congrArg (fun q : Quaternion (ZMod m) => q.imI) h))
        (hd c (congrArg (fun q : Quaternion (ZMod m) => q.imJ) h)) (hd d (congrArg (fun q : Quaternion (ZMod m) => q.imK) h))
  · rintro ⟨v,rfl⟩
    rw [red_smul]; simp

def lift (m : ℕ) (x : Quaternion (ZMod m)) : Quaternion ℤ :=
  ⟨x.re.valMinAbs,x.imI.valMinAbs,x.imJ.valMinAbs,x.imK.valMinAbs⟩

@[simp] lemma red_lift (m : ℕ) (x : Quaternion (ZMod m)) : red m (lift m x)=x := by
  change redFun m (lift m x)=x
  apply QuaternionAlgebra.ext <;> dsimp only [redFun,lift] <;> simp

lemma norm_lift_lt {m : ℕ} [NeZero m] (hm : Odd m) (x : Quaternion (ZMod m)) :
    normSq (lift m x) < (m:ℤ)^2 := by
  have hn : 0<(m:ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h (a : ZMod m) : 4*a.valMinAbs^2 < (m:ℤ)^2 := by
    obtain ⟨hl,hu⟩ := a.valMinAbs_mem_Ioc
    have hm' := hm
    rcases hm' with ⟨k,hk⟩
    have hu2 : a.valMinAbs*2 < (m:ℤ) := by omega
    nlinarith [mul_pos (sub_pos.mpr hu2) (by linarith [hl] : 0<(m:ℤ)+a.valMinAbs*2)]
  rw [normSq_def']
  dsimp only [lift]
  linarith [h x.re,h x.imI,h x.imJ,h x.imK]

lemma even_descent (x : Quaternion ℤ) (h : Even (normSq x)) :
    ∃ r : Quaternion ℤ, normSq r=2 ∧ red 2 (x*r)=0 := by
  let i : Quaternion ℤ := ⟨1,1,0,0⟩
  let j : Quaternion ℤ := ⟨1,0,1,0⟩
  let k : Quaternion ℤ := ⟨1,0,0,1⟩
  have ee : normSq (red 2 x)=0 := by rw [←red_norm]; exact h.intCast_zmod_two
  letI : DecidableEq (Quaternion (ZMod 2)) := (Quaternion.equivProd _).decidableEq
  have claim : ∀ w : Quaternion (ZMod 2), normSq w=0 →
      w*red 2 i=0 ∨ w*red 2 j=0 ∨ w*red 2 k=0 := by
    intro ⟨a,b,c,d⟩
    revert a b c d
    decide
  rcases claim _ ee with h|h|h
  · exact ⟨i,by decide, by simpa using h⟩
  · exact ⟨j,by decide, by simpa using h⟩
  · exact ⟨k,by decide, by simpa using h⟩

theorem find_generator {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (S : Set (Quaternion (ZMod p)))
    (hS : ∀ a ∈ S, ∀ b, a*b ∈ S)
    (hSc : ∀ (r : ZMod p) a, a ∈ S → r • a ∈ S)
    (hzero : ∀ a ∈ S, normSq a=0) (hne : ∃ a ∈ S, a≠0) :
    ∃ q : Quaternion ℤ, normSq q = p ∧ red p q ∈ S := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two ho
  have initial : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ x : Quaternion ℤ, normSq x = (m:ℤ)*p ∧ red p x ∈ S := by
    obtain ⟨a,ha,ha0⟩ := hne
    let x := lift p a
    have hr : red p x = a := red_lift p a
    have hd : (p:ℤ) ∣ normSq x := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by rw [red_norm,hr,hzero _ ha])
    obtain ⟨v,hv⟩ := hd
    have hx : 0 < normSq x := (normSq_nonneg (a:=x)).lt_of_ne' (normSq_ne_zero.mpr
      (fun he => ha0 (by rw [←hr,he,map_zero])))
    have hpos : 0 < v := pos_of_mul_pos_right (hv ▸ hx) (by positivity : (0:ℤ) ≤ p)
    have hlt := norm_lift_lt hodd a
    change normSq x < (p:ℤ)^2 at hlt
    refine ⟨v.toNat,by omega,?_,x,?_,hr ▸ ha⟩
    · rw [hv,sq] at hlt
      have := lt_of_mul_lt_mul_left hlt (by positivity : (0:ℤ) ≤ p)
      omega
    · rw [Int.toNat_of_nonneg hpos.le,hv,mul_comm]
  obtain ⟨m,⟨hm0,hmp,x,hx,hxs⟩,minimal⟩ := Nat.findX initial
  by_cases hm1 : m=1
  · subst m; exact ⟨x,by simpa using hx,hxs⟩
  have hm : 1 < m := by omega
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hm0' : (0:ℤ) < m := by exact_mod_cast hm0
  have preserve {d : ℕ} (hd : 0 < d) (hdp : d < p) {r y : Quaternion ℤ}
      (hy : x*r = (d:ℤ) • y) : red p y ∈ S := by
    have hd0 : (d:ZMod p)≠0 := fun hh =>
      have hh' := (ZMod.natCast_eq_zero_iff _ _).mp hh
      (Nat.not_dvd_of_pos_of_lt hd hdp) hh'
    have hs := hS _ hxs (red p r)
    rw [←map_mul,hy,red_smul] at hs
    have := hSc ((d:ZMod p)⁻¹) _ hs
    simpa [smul_smul,hd0] using this
  exfalso
  by_cases he : Even m
  · obtain ⟨u,hu⟩ := he
    have hx2 : Even (normSq x) := by rw [hx]; exact (by exact_mod_cast (show Even m from ⟨u,hu⟩) : Even (m:ℤ)).mul_right _
    obtain ⟨r,hr,hr0⟩ := even_descent x hx2
    obtain ⟨y,hy⟩ := (div_iff 2 _).mp hr0
    have hnorm := congrArg normSq hy
    rw [map_mul,hx,hr,norm_smul] at hnorm
    have hu' : (m:ℤ)=u+u := by exact_mod_cast hu
    refine minimal u (by omega) ⟨by omega,by omega,y,?_,preserve (d:=2) (by decide) (by omega) hy⟩
    norm_num at hnorm
    nlinarith [congrArg (fun k:ℤ => k*p) hu']
  · have hmOdd := Nat.not_even_iff_odd.mp he
    letI : NeZero m := ⟨hm0.ne'⟩
    let r := lift m (red m x)
    have hr : red m r = red m x := red_lift m _
    have hm_norm : ((normSq x:ℤ):ZMod m)=0 := by simp [hx]
    have hd : (m:ℤ) ∣ normSq r := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
      rw [red_norm,hr,←red_norm]; exact hm_norm)
    obtain ⟨u,hu⟩ := hd
    have hr0 : r≠0 := by
      intro hz
      have hz' : red m x=0 := by rw [←hr,hz,map_zero]
      obtain ⟨w,hw⟩ := (div_iff m x).mp hz'
      rw [hw,norm_smul] at hx
      have hdiv : (m:ℤ) ∣ p := ⟨normSq w,by
        apply mul_left_cancel₀ hm0'.ne' (b := (p:ℤ))
        nlinarith [hx]⟩
      have hdvd : m ∣ p := by exact_mod_cast hdiv
      rcases (Nat.dvd_prime hp).mp hdvd with ee|ee <;> omega
    have hupos : 0 < u := pos_of_mul_pos_right (hu ▸ (normSq_nonneg (a:=r)).lt_of_ne' (normSq_ne_zero.mpr hr0)) hm0'.le
    have hless := norm_lift_lt hmOdd (red m x)
    change normSq r < (m:ℤ)^2 at hless
    rw [hu,sq] at hless
    have huLt := lt_of_mul_lt_mul_left hless hm0'.le
    have hz : red m (x*star r)=0 := by
      rw [map_mul,red_star,hr,self_mul_star,←red_norm,hm_norm,coe_zero]
    obtain ⟨y,hy⟩ := (div_iff m _).mp hz
    have hnorm := congrArg normSq hy
    rw [map_mul,normSq_star,norm_smul,hx,hu] at hnorm
    refine minimal u.toNat (by omega) ⟨by omega,by omega,y,?_,preserve hm0 hmp hy⟩
    rw [Int.toNat_of_nonneg hupos.le]
    apply mul_left_cancel₀ (pow_ne_zero 2 hm0'.ne') (b := normSq y)
    linear_combination -hnorm


end TunnellQuaternion

end

section

/- Norm-prime right divisors parameterized by the projective line at an odd prime. -/

namespace TunnellQuaternion

open Matrix Quaternion

variable {p : ℕ} [Fact p.Prime]

structure Model (p : ℕ) where
  f : Quaternion (ZMod p) ≃+* M2 (ZMod p)
  det (x) : (f x).det=normSq x
  bar (x) : f (star x) = (f x).adjugate
  smul (t : ZMod p) (x) : f (t • x)=t • f x

noncomputable def localModel (hp : p≠2) : Model p := Classical.choice <| by
  classical
  obtain ⟨a,b,hab,h2⟩ := exists_splitting p hp
  refine ⟨?_⟩
  exact ⟨RingEquiv.ofBijective (splitHom a b hab) (split_iso a b hab h2),split_det a b hab,
    split_star a b hab,fun t x => by
      change matrixOf a b (t • x) = t • matrixOf a b x
      ext i j; fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> ring⟩

variable (M : Model p)

def residue : Quaternion ℤ →+* M2 (ZMod p) := M.f.toRingHom.comp (red p)

lemma residue_zero (x : Quaternion ℤ) : residue M x = 0 ↔ red p x = 0 :=
  M.f.map_eq_zero_iff

lemma residue_star (x : Quaternion ℤ) : residue M (star x) = (residue M x).adjugate := by
  change M.f (red p (star x)) = _
  rw [red_star,M.bar]
  rfl

lemma residue_det (x : Quaternion ℤ) : (residue M x).det = (normSq x : ℤ) :=
  (M.det _).trans (red_norm p x).symm

lemma norm_prime_nonzero {x : Quaternion ℤ} (hx : normSq x = p) : residue M x ≠ 0 := by
  intro h
  obtain ⟨v,hv⟩ := (div_iff p x).mp ((residue_zero M x).mp h)
  have pp := Fact.out (p:=p.Prime)
  have hh := congrArg normSq hv
  rw [hx,norm_smul,pow_two,mul_assoc] at hh
  have eq := mul_left_cancel₀ (by exact_mod_cast pp.ne_zero : (p:ℤ)≠0)
    (show (p:ℤ)*1=p*((p:ℤ)*normSq v) by simpa using hh)
  have hd : (p:ℤ) ∣ 1 := ⟨_,eq⟩
  have hdn : p ∣ 1 := by exact_mod_cast hd
  exact pp.not_dvd_one hdn

lemma exists_at_line (hp : p≠2) (l : Option (ZMod p)) :
    ∃ x : Quaternion ℤ, normSq x = p ∧ inLine l (residue M x) := by
  let S := {a : Quaternion (ZMod p) | inLine l (M.f a)}
  apply find_generator Fact.out hp S
  · intro a ha b; change inLine l (M.f (a*b)); rw [map_mul]; exact line_mul ha _
  · intro r a ha; change inLine l (M.f (r • a)); rw [M.smul]; exact line_smul ha _
  · intro a ha; rw [←M.det]; exact det_line ha
  · let B : M2 (ZMod p) := vecMulVec (direction l) ![1,0]
    refine ⟨M.f.symm B,?_,?_⟩
    · change inLine l (M.f (M.f.symm B))
      rw [M.f.apply_symm_apply]
      cases l <;> intro j <;> fin_cases j <;> simp [B,vecMulVec,direction]
    · intro h
      have := congrArg M.f h
      rw [M.f.apply_symm_apply,map_zero] at this
      cases l with
      | none => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 1 0) this
      | some r => simpa [B,vecMulVec,direction] using congrArg (fun m:M2 (ZMod p) => m 0 0) this

lemma scalar_cancel (d : ℤ) (hd : d≠0) {x y : Quaternion ℤ} (h : d • x = d • y) : x=y := by
  apply QuaternionAlgebra.ext
  all_goals
    first
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.re) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imI) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imJ) h)
    | exact mul_left_cancel₀ hd (congrArg (fun x:Quaternion ℤ => x.imK) h)

lemma divide_left {q w : Quaternion ℤ} (hq : normSq q=p) {l : Option (ZMod p)}
    (hl : inLine l (residue M q)) (hw : inLine l (residue M w)) :
    ∃ x, w=q*x := by
  have hz := (adj_mul_zero_iff (norm_prime_nonzero M hq) hl (residue M w)).mpr hw
  rw [←residue_star,←map_mul,residue_zero] at hz
  obtain ⟨x,hx⟩ := (div_iff p _).mp hz
  refine ⟨x,?_⟩
  apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have he := congrArg (q*·) hx
  simpa only [←mul_assoc,self_mul_star,hq,coe_mul_eq_smul,Algebra.mul_smul_comm] using he

lemma same_line_iff {q w : Quaternion ℤ} (hq : normSq q=p) (hw : normSq w=p)
    {l : Option (ZMod p)} (hl : inLine l (residue M q)) :
    inLine l (residue M w) ↔ ∃ u : Quaternion ℤ, normSq u=1 ∧ w=q*u := by
  constructor
  · intro hh
    obtain ⟨u,hu⟩ := divide_left M hq hl hh
    have h := hw
    rw [hu,map_mul,hq] at h
    refine ⟨u,?_,hu⟩
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out:p.Prime).ne_zero : (p:ℤ)≠0)
    simpa using h
  · rintro ⟨u,_,rfl⟩; rw [map_mul]; exact line_mul hl _

end TunnellQuaternion

end

section

/- Eight integral quaternions represent each projective line at an odd prime. -/

namespace TunnellQuaternion

open Finset Quaternion

variable {p : ℕ} [Fact p.Prime] (M : Model p)

lemma unique_class {q : QInt} (hq : normSq q=p) : ∃! l, inLine l (residue M q) := by
  apply line_unique _ (norm_prime_nonzero M hq)
  rw [residue_det,hq]
  simp

noncomputable def classOf (q : QInt) : Option (ZMod p) :=
  if h : normSq q = p then (unique_class M h).exists.choose else none

lemma class_eq_iff {q : QInt} (hq : normSq q=p) (l : Option (ZMod p)) :
    classOf M q=l ↔ inLine l (residue M q) := by
  rw [classOf,dif_pos hq]
  have h := (unique_class M hq).exists.choose_spec
  constructor
  · rintro rfl
    exact h
  · exact fun h' => (unique_class M hq).unique h h'

lemma quatShell_one_card : (quatShell 1).card = 8 := by decide

lemma fiber_class_card (hp : p≠2) (l : Option (ZMod p)) :
    ((quatShell p).filter (fun q => classOf M q = l)).card = 8 := by
  classical
  obtain ⟨q,hq,hl⟩ := exists_at_line M hp l
  rw [←quatShell_one_card]
  symm
  apply card_nbij (fun u => q*u)
  · intro u hu
    have hu' := mem_quatShell.mp hu
    have hqu : normSq (q*u)=p := by rw [map_mul,hq,hu']; simp
    refine mem_filter.mpr ⟨mem_quatShell.mpr hqu,(class_eq_iff M hqu l).mpr ?_⟩
    rw [map_mul]
    exact line_mul hl _
  · intro u hu v hv h
    apply scalar_cancel (p:ℤ) (by exact_mod_cast (Fact.out:p.Prime).ne_zero)
    have he := congrArg (star q * ·) h
    simpa only [←mul_assoc,star_mul_self,hq,coe_mul_eq_smul] using he
  · intro w hw
    obtain ⟨hn,he⟩ := mem_filter.mp hw
    have hn' := mem_quatShell.mp hn
    obtain ⟨u,hu,hw⟩ := (same_line_iff M hq hn' hl).mp ((class_eq_iff M hn' l).mp he)
    exact ⟨u,mem_quatShell.mpr hu,hw.symm⟩

lemma card_class_mem (hp : p≠2) (L : Finset (Option (ZMod p))) :
    ((quatShell p).filter (fun q => classOf M q ∈ L)).card = 8*L.card := by
  classical
  have h := Finset.sum_fiberwise_eq_sum_filter (quatShell p) L (classOf M) (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  simpa [fiber_class_card M hp,mul_comm] using h.symm

end TunnellQuaternion

end
namespace TunnellQuaternion
open Finset
lemma quatShell_prime_card {p : ℕ} [Fact p.Prime] (hp : p≠2) : (quatShell p).card=8*(p+1) := by
  simpa using card_class_mem (localModel hp) hp univ
end TunnellQuaternion

namespace MO106267

open Finset PowerSeries

lemma sqExp_even (s k : ℕ) : sqExp s (2*k+1) = sqExp (4*s) k := by
  unfold sqExp
  ring

lemma sqExp_odd (s k : ℕ) : sqExp s (2*k) = oddExp s k := by
  rfl

lemma split_sq_seq (s : ℕ) (hs : 0 < s) (w : ℕ → ℤ) :
    seq (sqExp s) w =
      seq (sqExp (4*s)) (fun k => w (2*k+1)) + seq (oddExp s) (fun k => w (2*k)) := by
  ext n
  rw [map_add]
  have h4 : 0 < 4*s := by positivity
  by_cases h : ∃ k, sqExp s k = n
  · obtain ⟨k,hk⟩ := h
    rw [coeff_seq_at (sqExp_inj hs) (hk ▸ sqExp_le hs k) hk]
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hr : oddExp s r = n := (sqExp_odd s r).symm.trans hk
      rw [coeff_seq_at (oddExp_inj hs) (hr ▸ oddExp_le hs r) hr]
      rw [coeff_seq_zero (fun j (hj : sqExp (4*s) j = n) => ?_), zero_add]
      have h := sqExp_inj hs ((sqExp_even s j).trans (hj.trans hk.symm))
      omega
    · have hr : sqExp (4*s) r = n := (sqExp_even s r).symm.trans hk
      rw [coeff_seq_at (sqExp_inj h4) (hr ▸ sqExp_le h4 r) hr]
      rw [coeff_seq_zero (fun j (hj : oddExp s j = n) => ?_), add_zero]
      have h := sqExp_inj hs ((sqExp_odd s j).trans (hj.trans hk.symm))
      omega
  · rw [coeff_seq_zero (fun k hk => h ⟨k,hk⟩)]
    rw [coeff_seq_zero (fun k hk => h ⟨2*k+1,(sqExp_even s k).trans hk⟩),
      coeff_seq_zero (fun k hk => h ⟨2*k,(sqExp_odd s k).trans hk⟩), add_zero]

lemma seq_neg (e : ℕ → ℕ) (w : ℕ → ℤ) :
    seq e (fun k => -w k) = -seq e w := by
  ext n
  simp only [coeff_seq, map_neg, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  split_ifs <;> simp

lemma T_split (s : ℕ) (hs : 0 < s) : T s = T (4*s) + C 2 * A s := by
  unfold T A
  rw [split_sq_seq s hs _]
  ring

lemma U_split (s : ℕ) (hs : 0 < s) : U s = T (4*s) - C 2 * A s := by
  unfold U T A
  rw [split_sq_seq s hs _]
  have he (k : ℕ) : (-1:ℤ)^(2*k+1+1)=1 :=
    (show Even (2*k+1+1) from ⟨k+1,by omega⟩).neg_one_pow
  have ho (k : ℕ) : (-1:ℤ)^(2*k+1)=-1 :=
    (show Odd (2*k+1) from ⟨k,rfl⟩).neg_one_pow
  simp only [he,ho]
  rw [show (fun _ : ℕ => (-1:ℤ)) = (fun _ : ℕ => -(1:ℤ)) by rfl, seq_neg]
  ring

lemma U_sub (s : ℕ) (hs : 0 < s) : U s = T s - C 4 * A s := by
  rw [T_split s hs, U_split s hs, C_int, C_int]
  ring

lemma four_square_coeff (p : ℕ) :
    coeff p (T 1 ^ 4) = ((TunnellQuaternion.quatShell p).card : ℤ) := by
  let I := Icc (-(p:ℤ)) (p:ℤ)
  let m (j : ℤ) := (X : PS)^(j.natAbs^2)
  have h : res p (T 1) = res p (∑ j ∈ I, m j) := by
    rw [res_T p 1 (by decide),pow_one,theta,map_sum]
    simp only [TunnellQuaternionTheta.unsign, m, map_pow, I]
  have hp := res_eq.mp (by rw [map_pow,map_pow,h] :
    res p (T 1 ^ 4) = res p ((∑ j ∈ I, m j)^4)) p le_rfl
  rw [hp]
  have he : (∑ j ∈ I, m j)^4 =
      ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I, m a * (m b * (m c * m d)) := by
    rw [pow_succ', pow_succ', pow_succ', pow_one]
    simp only [← sum_mul, ← mul_sum]
  rw [he]
  simp only [m,← pow_add,map_sum,coeff_X_pow]
  have hI : (∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I,
        if p = a.natAbs^2+(b.natAbs^2+(c.natAbs^2+d.natAbs^2))
        then (1:ℤ) else 0) =
      ∑ v ∈ I ×ˢ (I ×ˢ (I ×ˢ I)),
        if Quaternion.normSq (TunnellQuaternion.coordsEquiv.symm v) = (p:ℤ)
        then (1:ℤ) else 0 := by
    simp only [sum_product]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro d _
    have hh : p = a.natAbs^2 + (b.natAbs^2 + (c.natAbs^2 + d.natAbs^2)) ↔
        Quaternion.normSq (TunnellQuaternion.coordsEquiv.symm (a,b,c,d)) = (p:ℤ) := by
      change _ ↔ Quaternion.normSq (⟨a,b,c,d⟩ : TunnellQuaternion.QInt) = (p:ℤ)
      rw [TunnellQuaternion.normSq_mk]
      have hz : ((a.natAbs^2+(b.natAbs^2+(c.natAbs^2+d.natAbs^2)) : ℕ) : ℤ) =
          a^2+b^2+c^2+d^2 := by
        simp only [Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
        ring
      rw [← hz, Nat.cast_inj]
      exact eq_comm
    simp only [hh]
  rw [hI, TunnellQuaternion.quatShell, ← sum_filter]
  rw [filter_map, card_map]
  simp [I]

lemma four_square_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    coeff p (T 1 ^ 4) = 8*((p:ℤ)+1) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [four_square_coeff, TunnellQuaternion.quatShell_prime_card h2]
  push_cast
  ring

noncomputable def fourTerm (i j : ℕ) : PS := A 1^i * A 4^j * T 16^(4-i-j)

lemma coeff_fourTerm_zero (n i j : ℕ) (hn : n%8 ≠ (i+4*j)%8) :
    coeff n (fourTerm i j) = 0 := by
  have hs := support_mul
    (support_mul (support_pow (support_A 1) i) (support_pow (support_A 4) j))
    (support_pow (support_T 16 (by decide)) (4-i-j))
  apply hs n
  simpa [Nat.mul_comm j 4] using hn

lemma four_square_expand :
    T 1^4 = fourTerm 0 0 + C 8 * fourTerm 1 0 + C 8 * fourTerm 0 1
      + C 24 * fourTerm 2 0 + C 48 * fourTerm 1 1 + C 24 * fourTerm 0 2
      + C 32 * fourTerm 3 0 + C 96 * fourTerm 2 1 + C 96 * fourTerm 1 2
      + C 32 * fourTerm 0 3 + C 16 * fourTerm 4 0 + C 64 * fourTerm 3 1
      + C 96 * fourTerm 2 2 + C 64 * fourTerm 1 3 + C 16 * fourTerm 0 4 := by
  rw [T_split 1 (by decide)]
  norm_num only at *
  rw [T_split 4 (by decide)]
  simp only [fourTerm, C_int]
  norm_num
  ring

lemma four_square_r3 {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    (p:ℤ)+1 = 4*coeff p (A 1^3*T 16) := by
  have h := congrArg (coeff p) four_square_expand
  simp (disch := omega) only [map_add, coeff_C_mul, coeff_fourTerm_zero] at h
  rw [four_square_prime hp (by omega)] at h
  norm_num [fourTerm] at h
  linarith

lemma four_square_r5 {p : ℕ} (hp : p.Prime) (hr : p%8=5) :
    (p:ℤ)+1 = 6*coeff p (A 1*A 4*T 16^2) + 8*coeff p (A 1*A 4^3) := by
  have h := congrArg (coeff p) four_square_expand
  simp (disch := omega) only [map_add, coeff_C_mul, coeff_fourTerm_zero] at h
  rw [four_square_prime hp (by omega)] at h
  norm_num [fourTerm] at h
  linarith

lemma four_square_r7 {p : ℕ} (hp : p.Prime) (hr : p%8=7) :
    (p:ℤ)+1 = 8*coeff p (A 1^3*A 4) := by
  have h := congrArg (coeff p) four_square_expand
  simp (disch := omega) only [map_add, coeff_C_mul, coeff_fourTerm_zero] at h
  rw [four_square_prime hp (by omega)] at h
  norm_num [fourTerm] at h
  linarith

lemma product_coeff_r3 {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    16*coeff p (A 1^3*A 16) = (p:ℤ)+1 - 4*coeff p (B8*A 2) := by
  have he := B8_identity
  rw [U_sub 16 (by decide),C_int] at he
  have hh : A 1^3*T 16 - C 4*(A 1^3*A 16) = B8*A 2 := by
    rw [←he,C_int]
    ring
  have q := congrArg (coeff p) hh
  simp only [map_sub, coeff_C_mul] at q
  linarith [four_square_r3 hp hr]

lemma B_one_identity : B 1 = A 1*(T 16^2 - 4*A 4^2) := by
  rw [B_identity 1 (by decide)]
  change A 1 * U 8^2 = _
  rw [← T_duplication 4 (by decide)]
  rw [T_split 4 (by decide),U_split 4 (by decide), C_int]
  change A 1 * ((T 16+2*A 4)*(T 16-2*A 4)) = _
  ring

lemma B_four_identity : B 4 = A 4*T 16*U 16 := by
  rw [B_identity 4 (by decide)]
  change A 4 * U 32^2 = _
  rw [← T_duplication 16 (by decide),mul_assoc]

lemma product_coeff_r5_first {p : ℕ} (hp : p.Prime) (hr : p%8=5) :
    (p:ℤ)+1 + 2*coeff p (B 1*A 4) = 8*coeff p (A 1*A 4*T 16^2) := by
  have he : B 1*A 4 = A 1*A 4*T 16^2 - C 4*(A 1*A 4^3) := by
    rw [B_one_identity,C_int]
    ring
  have h := congrArg (coeff p) he
  simp only [map_sub,coeff_C_mul] at h
  linarith [four_square_r5 hp hr]

lemma product_coeff_r5 {p : ℕ} (hp : p.Prime) (hr : p%8=5) :
    32*coeff p (A 1*A 2^2*A 16) = (p:ℤ)+1 + 2*coeff p (B 1*A 4) -
      8*coeff p (A 1*B 4) := by
  have he : C 4*(A 1*A 2^2*A 16) =
      A 1*A 4*T 16^2 - A 1*B 4 := by
    rw [A_duplication,B_four_identity,U_sub 16 (by decide),C_int]
    ring
  have h := congrArg (coeff p) he
  simp only [map_sub,coeff_C_mul] at h
  linarith [product_coeff_r5_first hp hr]

end MO106267

namespace MO106267

open Finset PowerSeries

lemma norm_unique {p : ℕ} (hp : p.Prime) {d a b c e : ℤ} (hd : 1 ≤ d)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e)
    (h : a^2+d*b^2=p) (h' : c^2+d*e^2=p) :
    (a=c ∧ b=e) ∨ (d=1 ∧ a=e ∧ b=c) := by
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.pos
  have hdvd : (p:ℤ) ∣ (a*e-c*b)*(a*e+c*b) :=
    ⟨e^2-b^2, by linear_combination e^2*h-b^2*h'⟩
  have hpp : (p:ℤ)^2 = (a^2+d*b^2)*(c^2+d*e^2) := by rw [h,h']; ring
  have hcross : d*(a*e-c*b)^2+(a*c+d*b*e)^2=(p:ℤ)^2 := by rw [hpp]; ring
  have hsum : d*(a*e+c*b)^2+(a*c-d*b*e)^2=(p:ℤ)^2 := by rw [hpp]; ring
  have hbig (x : ℤ) (hx : (p:ℤ) ∣ x) (hn : x≠0) : (p:ℤ)^2 ≤ x^2 := by
    obtain ⟨k,rfl⟩ := hx
    have hk : k ≠ 0 := by
      rintro rfl
      simp at hn
    have hk2 : 1 ≤ k^2 := by
      have : 0 < k^2 := by positivity
      omega
    rw [mul_pow]
    exact le_mul_of_one_le_right (sq_nonneg _) hk2
  rcases hp'.dvd_or_dvd hdvd with hdiv | hdiv
  · have hz : a*e-c*b = 0 := by
      by_contra hn
      have hge := hbig _ hdiv hn
      have hpos : 0 < (a*c+d*b*e)^2 := by positivity
      have hge' := le_mul_of_one_le_left (sq_nonneg (a*e-c*b)) hd
      linarith
    rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hcross
    have hpos : 0 ≤ a*c+d*b*e := by positivity
    have hs := (pow_left_inj₀ hpos hp0.le (by decide : 2 ≠ 0)).mp hcross
    have hh : (a-c)^2+d*(b-e)^2=0 := by linear_combination h+h'-2*hs
    have hdbe : (b-e)^2 ≤ d*(b-e)^2 := le_mul_of_one_le_left (sq_nonneg _) hd
    left
    constructor <;> nlinarith [sq_nonneg (a-c),sq_nonneg (b-e)]
  · have hspos : 0 < a*e+c*b := by positivity
    have hge := hbig _ hdiv hspos.ne'
    have hge' := le_mul_of_one_le_left (sq_nonneg (a*e+c*b)) hd
    have hds : d=1 := by
      by_contra hne
      have hd2 : 2 ≤ d := by omega
      have hm := mul_le_mul_of_nonneg_right hd2 (sq_nonneg (a*e+c*b))
      nlinarith [sq_nonneg (a*c-d*b*e), sq_pos_of_pos hspos]
    subst d
    simp only [one_mul] at hsum
    have hzero : (a*c-b*e)^2=0 := by linarith only [hsum,hge,sq_nonneg (a*c-b*e)]
    rw [hzero,add_zero] at hsum
    have hs := (pow_left_inj₀ hspos.le hp0.le (by decide : 2 ≠ 0)).mp hsum
    have hh : (a-e)^2+(b-c)^2=0 := by linear_combination h+h'-2*hs
    have hz (x y : ℤ) (hxy : x^2+y^2=0) : x=0 := by
      have he : x^2=0 := by linarith only [hxy,sq_nonneg x,sq_nonneg y]
      exact (pow_eq_zero_iff (n:=2) (by decide)).mp he
    have ha' := hz (a-e) (b-c) hh
    have hb' := hz (b-c) (a-e) (by simpa only [add_comm] using hh)
    exact Or.inr ⟨rfl, by omega, by omega⟩

lemma odd_pair_unique {p : ℕ} (hp : p.Prime) {s a b c e : ℕ} (hs : s=2 ∨ s=4)
    (h : oddExp 1 a + oddExp s b=p) (h' : oddExp 1 c + oddExp s e=p) :
    a=c ∧ b=e := by
  have h₁ : (2*(a:ℤ)+1)^2+(s:ℤ)*(2*(b:ℤ)+1)^2=p := by
    exact_mod_cast (by simpa [oddExp] using h :
      (2*a+1)^2+s*(2*b+1)^2=p)
  have h₂ : (2*(c:ℤ)+1)^2+(s:ℤ)*(2*(e:ℤ)+1)^2=p := by
    exact_mod_cast (by simpa [oddExp] using h' :
      (2*c+1)^2+s*(2*e+1)^2=p)
  rcases hs with rfl | rfl
  · rcases norm_unique hp (by norm_num : (1:ℤ) ≤ 2) (by positivity) (by positivity)
        (by positivity) (by positivity) h₁ h₂ with ⟨h₃,h₄⟩ | h₃
    · omega
    · norm_num at h₃
  · have h₃ : (2*(a:ℤ)+1)^2+1*(2*(2*(b:ℤ)+1))^2=p := by push_cast at h₁; linarith
    have h₄ : (2*(c:ℤ)+1)^2+1*(2*(2*(e:ℤ)+1))^2=p := by push_cast at h₂; linarith
    rcases norm_unique hp (le_refl (1:ℤ)) (by positivity) (by positivity)
        (by positivity) (by positivity) h₃ h₄ with ⟨h₅,h₆⟩ | ⟨_,h₅,_⟩ <;> omega

lemma binary_coeff_at {p s a b : ℕ} (hp : p.Prime) (hs : s=2 ∨ s=4)
    (h : oddExp 1 a + oddExp s b=p) (w v : ℕ → ℤ) :
    coeff p (seq (oddExp 1) w * seq (oddExp s) v) = w a * v b := by
  have hs' : 0 < s := by omega
  exact coeff_seq_mul_at (oddExp_inj (by decide)) (oddExp_inj hs')
    (oddExp_le (by decide) a) (oddExp_le hs' b) h
    (fun c e he => odd_pair_unique hp hs he h)

lemma double_choose_succ (i : ℕ) : 2*((i+1).choose 2) = i*(i+1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma signed_eight_value (i : ℕ) :
    ((2*(i:ℤ)+1)^2 % 16 = 1 ∧ signedOddEight i % 8 = 1) ∨
      ((2*(i:ℤ)+1)^2 % 16 = 9 ∧ signedOddEight i % 8 = 3) := by
  have hi := Nat.mod_lt i (by decide : 0 < 8)
  have h₀ : i ≡ i%8 [MOD 4] := by
    change i%4 = (i%8)%4
    omega
  have h₁ := h₀.mul (h₀.add (Nat.ModEq.refl 1))
  change (i*(i+1))%4 = (i%8*(i%8+1))%4 at h₁
  rw [← double_choose_succ] at h₁
  have hx : 2*(i:ℤ)+1 ≡ 2*((i%8:ℕ):ℤ)+1 [ZMOD 16] := by
    change (2*(i:ℤ)+1)%16 = (2*((i%8:ℕ):ℤ)+1)%16
    omega
  have h₂ := hx.pow 2
  change (2*(i:ℤ)+1)^2%16 = (2*((i%8:ℕ):ℤ)+1)^2%16 at h₂
  rcases Nat.even_or_odd (i+(i+1).choose 2) with h | h
  · rw [signedOddEight,h.neg_one_pow,one_mul]
    have hm := Nat.even_iff.mp h
    interval_cases hcase : i%8 <;> norm_num at h₁ h₂ <;> omega
  · rw [signedOddEight,h.neg_one_pow,neg_one_mul]
    have hm := Nat.odd_iff.mp h
    interval_cases hcase : i%8 <;> norm_num at h₁ h₂ <;> omega

lemma signedOdd_residue (i : ℕ) : signedOdd i % 4 = 1 := by
  rcases Nat.even_or_odd i with h|h
  · rw [signedOdd,h.neg_one_pow,one_mul]
    have := Nat.even_iff.mp h
    omega
  · rw [signedOdd,h.neg_one_pow,neg_one_mul]
    have := Nat.odd_iff.mp h
    omega

lemma signedOdd_sq (i : ℕ) : signedOdd i ^ 2 = (2*(i:ℤ)+1)^2 := by
  rcases Nat.even_or_odd i with h|h
  · rw [signedOdd,h.neg_one_pow,one_mul]
  · rw [signedOdd,h.neg_one_pow,neg_one_mul,neg_sq]

lemma classNineteen {p a b : ℕ} {v : ℤ} (h : oddExp 1 a+oddExp 2 b=p)
    (hv : 16*v=(p:ℤ)+1-4*signedOddEight a) :
    v%2=1 ↔ p%32=19 ∨ p%32=27 := by
  have h₀ : (2*(a:ℤ)+1)^2+2*(2*(b:ℤ)+1)^2=p := by
    exact_mod_cast (by simpa [oddExp] using h :
      (2*a+1)^2+2*(2*b+1)^2=p)
  have h₁ : (2*(b:ℤ)+1)^2%8=1 := by exact_mod_cast oddSquare_mod8 b
  rcases signed_eight_value a with ⟨hs,hw⟩ | ⟨hs,hw⟩ <;> omega

lemma classTwentyOne {p a b : ℕ} {w : ℤ} (h : oddExp 1 a+oddExp 4 b=p)
    (hw : 32*w=(p:ℤ)+1+2*signedOdd a-8*signedOdd b) :
    w%2=1 ↔ p%32=21 ∨ p%32=29 := by
  have h₀ : (2*(a:ℤ)+1)^2+4*(2*(b:ℤ)+1)^2=p := by
    exact_mod_cast (by simpa [oddExp] using h :
      (2*a+1)^2+4*(2*b+1)^2=p)
  rw [← signedOdd_sq, ← signedOdd_sq] at h₀
  have ha := signedOdd_residue a
  have hb := signedOdd_residue b
  obtain ⟨u,hu⟩ : ∃ u : ℤ, signedOdd a=1+4*u := ⟨signedOdd a/4,by omega⟩
  obtain ⟨v,hv⟩ : ∃ v : ℤ, signedOdd b=1+4*v := ⟨signedOdd b/4,by omega⟩
  rw [hu,hv] at h₀ hw
  have wFormula : 2*w = u*(u+1)+4*v^2 := by
    have he : 16*(2*w-(u*(u+1)+4*v^2))=0 := by linear_combination hw-h₀
    omega
  have hu4 : u = u%4+4*(u/4) := by omega
  have hp : (p:ℤ) = (1+4*(u%4))^2+4 +
      32*((u/4)*(1+4*(u%4)) + 8*(u/4)^2 + (2*v^2+v)) := by
    rw [← h₀]
    nth_rw 1 [hu4]
    ring
  have hmul : u*(u+1)%4 = (u%4*(u%4+1))%4 := by
    have hmod : u ≡ u%4 [ZMOD 4] := by
      change u%4=(u%4)%4
      omega
    exact hmod.mul (hmod.add (Int.ModEq.refl 1))
  have hmod : (p:ℤ)%32 = ((1+4*(u%4))^2+4)%32 := by omega
  have hlo := Int.emod_nonneg u (by decide : (4:ℤ) ≠ 0)
  have hhi := Int.emod_lt_of_pos u (by decide : (0:ℤ) < 4)
  interval_cases hcase : u%4 <;> norm_num at hmul hmod <;> omega

end MO106267

namespace MO106267

open PowerSeries OMA.S_mo_106267

abbrev reduceTwo := PowerSeries.map (Int.castRingHom (ZMod 2))

lemma mod2_A_two : reduceTwo (A 2) = f^2 := mod2_A_pow 1
lemma mod2_A_four : reduceTwo (A 4) = f^4 := mod2_A_pow 2
lemma mod2_A_sixteen : reduceTwo (A 16) = f^16 := mod2_A_pow 4

lemma reduce_three : reduceTwo (A 1*A 2) = f^3 := by
  rw [map_mul,mod2_A_one,mod2_A_two]
  exact (pow_succ' f 2).symm

lemma reduce_five : reduceTwo (A 1*A 4) = f^5 := by
  rw [map_mul,mod2_A_one,mod2_A_four]
  exact (pow_succ' f 4).symm

lemma reduce_seven : reduceTwo (A 1^3*A 4) = f^7 := by
  rw [map_mul,map_pow,mod2_A_one,mod2_A_four,← pow_add]

lemma reduce_nineteen : reduceTwo (A 1^3*A 16) = f^19 := by
  rw [map_mul,map_pow,mod2_A_one,mod2_A_sixteen,← pow_add]

lemma reduce_twenty_one : reduceTwo (A 1*A 2^2*A 16) = f^21 := by
  rw [map_mul,map_mul,map_pow,mod2_A_one,mod2_A_two,mod2_A_sixteen,
    ← pow_mul, ← pow_succ', ← pow_add]

lemma member_iff_odd {p k : ℕ} (hp : p.Prime) {g : PS} (h : reduceTwo g = f^k) :
    p ∈ S (f^k) ↔ (coeff p g)%2=1 := by
  change (p.Prime ∧ coeff p (f^k) = 1) ↔ _
  rw [and_iff_right hp,← h,coeff_map]
  exact ZMod.intCast_eq_intCast_iff _ 1 2

lemma support_f : coeffSupported 1 f := by
  intro p h
  rw [← mod2_A_one,coeff_map,support_A 1 p h,map_zero]

lemma restrict_residue {p k : ℕ} (R : Prop) (hr : R → p%8=k%8)
    (h : p%8=k%8 → (p ∈ S (f^k) ↔ R)) : p ∈ S (f^k) ↔ R := by
  by_cases he : p%8=k%8
  · exact h he
  · have hzero := support_pow support_f k p (by simpa only [mul_one] using he)
    change (p.Prime ∧ coeff p (f^k) = 1) ↔ R
    simp [hzero, show ¬ R from fun hR => he (hr hR)]

lemma exists_bin_three {p : ℕ} (hp : p.Prime) (hr : p%8=3) :
    ∃ a b, oddExp 1 a+oddExp 2 b=p := by
  by_contra! hn
  have hz : coeff p (B8*A 2) = 0 := coeff_seq_mul_zero hn
  have h := product_coeff_r3 hp hr
  rw [hz] at h
  omega

lemma exists_bin_five {p : ℕ} (hp : p.Prime) (hr : p%8=5) :
    ∃ a b, oddExp 1 a+oddExp 4 b=p := by
  by_contra! hn
  have hz : coeff p (B 1*A 4) = 0 := coeff_seq_mul_zero hn
  have h := product_coeff_r5_first hp hr
  rw [hz] at h
  omega

lemma congruence_three (p : ℕ) (hp : p.Prime) : p ∈ S (f^3) ↔ p%8=3 := by
  apply restrict_residue _ (fun h => h)
  intro hr
  obtain ⟨a,b,h⟩ := exists_bin_three hp hr
  have hc : coeff p (A 1*A 2) = 1 := by
    simpa [A] using binary_coeff_at hp (Or.inl rfl) h (fun _ => (1:ℤ)) (fun _ => (1:ℤ))
  rw [member_iff_odd hp reduce_three,hc]
  norm_num [hr]

lemma congruence_five (p : ℕ) (hp : p.Prime) : p ∈ S (f^5) ↔ p%8=5 := by
  apply restrict_residue _ (fun h => h)
  intro hr
  obtain ⟨a,b,h⟩ := exists_bin_five hp hr
  have hc : coeff p (A 1*A 4) = 1 := by
    simpa [A] using binary_coeff_at hp (Or.inr rfl) h (fun _ => (1:ℤ)) (fun _ => (1:ℤ))
  rw [member_iff_odd hp reduce_five,hc]
  norm_num [hr]

lemma congruence_seven (p : ℕ) (hp : p.Prime) : p ∈ S (f^7) ↔ p%16=7 := by
  apply restrict_residue _ (by omega)
  intro hr
  rw [member_iff_odd hp reduce_seven]
  have h := four_square_r7 hp hr
  omega

lemma congruence_nineteen (p : ℕ) (hp : p.Prime) :
    p ∈ S (f^19) ↔ p%32=19 ∨ p%32=27 := by
  apply restrict_residue _ (by omega)
  intro hr
  obtain ⟨a,b,h⟩ := exists_bin_three hp hr
  have hc : coeff p (B8*A 2) = signedOddEight a := by
    simpa [B8,A] using binary_coeff_at hp (Or.inl rfl) h signedOddEight (fun _ => (1:ℤ))
  have he := product_coeff_r3 hp hr
  rw [hc] at he
  rw [member_iff_odd hp reduce_nineteen]
  exact classNineteen h he

lemma congruence_twenty_one (p : ℕ) (hp : p.Prime) :
    p ∈ S (f^21) ↔ p%32=21 ∨ p%32=29 := by
  apply restrict_residue _ (by omega)
  intro hr
  obtain ⟨a,b,h⟩ := exists_bin_five hp hr
  have hc : coeff p (B 1*A 4) = signedOdd a := by
    simpa [B,A] using binary_coeff_at hp (Or.inr rfl) h signedOdd (fun _ => (1:ℤ))
  have hd : coeff p (A 1*B 4) = signedOdd b := by
    simpa [B,A] using binary_coeff_at hp (Or.inr rfl) h (fun _ => (1:ℤ)) signedOdd
  have he := product_coeff_r5 hp hr
  rw [hc,hd] at he
  rw [member_iff_odd hp reduce_twenty_one]
  exact classTwentyOne h he

end MO106267

theorem OMA.solution : type_of% @OMA.S_mo_106267.main := by
  exact ⟨MO106267.congruence_three, MO106267.congruence_five,
    MO106267.congruence_seven, MO106267.congruence_nineteen, MO106267.congruence_twenty_one⟩
