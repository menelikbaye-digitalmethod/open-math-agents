import OMAStatements.S_oeis_a174114

namespace OMA.S_oeis_a174114
open Polynomial Finset Filter
open scoped BigOperators


variable {R : Type*} [CommRing R]

/-- Shanks's P_n, as a unit of a nilpotent quotient. -/
private def ratio (u : ℕ → Rˣ) : ℕ → Rˣ
  | 0 => 1
  | n+1 => ratio u n * u (2*n+1) * (u (2*n))⁻¹

private def h (u : ℕ → Rˣ) (s : ℕ) : R := ↑(ratio u s)⁻¹

private lemma h_step (x : R) (u : ℕ → Rˣ) (hu : ∀ i, ↑(u i) = 1-x^(i+1))
    (s : ℕ) : h u (s+1)*(1-x^(2*s+2)) = h u s*(1-x^(2*s+1)) := by
  rw [show 2*s+2=2*s+1+1 by omega, ← hu, ← hu]
  simp [h, ratio, mul_comm, mul_left_comm]

private def term (x : R) (u : ℕ → Rˣ) (n s : ℕ) : R :=
  h u s * x^(s*(2*n+1))

private def flux (x : R) (u : ℕ → Rˣ) (n s : ℕ) : R :=
  h u s * (1-x^(2*s)) * x^(s*(2*n+1))

private lemma shanks_step (x : R) (u : ℕ → Rˣ) (hu : ∀ i, ↑(u i) = 1-x^(i+1))
    (n s : ℕ) :
    (1-x^(2*n+2))*term x u (n+1) s =
    (1-x^(2*n+1))*term x u n s + flux x u n (s+1) - flux x u n s := by
  unfold term flux
  rw [show 2*(s+1)=2*s+2 by omega, h_step x u hu,
    show s*(2*(n+1)+1)=s*(2*n+1)+2*s by ring,
    show (s+1)*(2*n+1)=s*(2*n+1)+(2*n+1) by ring, pow_add x (s*(2*n+1)) (2*s), pow_add x (s*(2*n+1)) (2*n+1),
    show 2*n+2=(2*n+1)+1 by omega, pow_succ, pow_succ x (2*s)]
  ring

private def triangularSum (x : R) (n : ℕ) : R :=
  ∑ j ∈ range n, (x^(j*(2*j+1)) + x^((j+1)*(2*j+1)))

private lemma shanks (x : R) (u : ℕ → Rˣ) (hu : ∀ i, ↑(u i) = 1-x^(i+1))
    (n : ℕ) : (ratio u n : R) * (∑ s ∈ range n, term x u n s) = triangularSum x n := by
  induction n with
  | zero => simp [triangularSum]
  | succ n ih =>
    have hs : (1-x^(2*n+2))*(∑ s ∈ range (n+1), term x u (n+1) s) =
        (1-x^(2*n+1))*(∑ s ∈ range (n+1), term x u n s) + flux x u n (n+1) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [shanks_step x u hu]
      simp_rw [add_sub_assoc, Finset.sum_add_distrib]
      rw [Finset.sum_range_sub]
      simp [flux]
    have lift : (↑(ratio u (n+1)) : R) * ↑(u (2*n)) = ↑(ratio u n)*↑(u (2*n+1)) := by
      simp [ratio, mul_assoc]
    have hh : (↑(ratio u n) : R)*h u n=1 := by simp [h]
    have e : flux x u n (n+1) = h u n*(1-x^(2*n+1))*x^((n+1)*(2*n+1)) := by
      unfold flux
      rw [show 2*(n+1)=2*n+2 by omega, h_step x u hu]
    rw [e, Finset.sum_range_succ (f := term x u n)] at hs
    have h2 : 1-x^(2*n+2) = (↑(u (2*n+1)):R) := (hu _).symm
    have h1 := (hu (2*n)).symm
    rw [h2,h1] at hs
    apply (u (2*n)).isUnit.mul_left_cancel
    rw [show triangularSum x (n+1) = triangularSum x n +
      (x^(n*(2*n+1))+x^((n+1)*(2*n+1))) by simp [triangularSum,Finset.sum_range_succ], ← ih]
    calc
      _ = (↑(ratio u n):R)*(↑(u (2*n+1))*(∑ s ∈ range (n+1), term x u (n+1) s)) := by
        linear_combination (∑ s ∈ range (n+1), term x u (n+1) s)*lift
      _ = _ := by
        rw [hs]
        unfold term
        linear_combination (↑(u (2*n)):R)*(x^(n*(2*n+1))+x^((n+1)*(2*n+1)))*hh

private lemma big_pow {x : R} {b : ℕ} (hx : x^b=0) {i : ℕ} (hi : b ≤ i) : x^i=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  simp [pow_add,hx]

private lemma shanks_large (x : R) (u : ℕ → Rˣ) (hu : ∀ i, ↑(u i) = 1-x^(i+1))
    (b n : ℕ) (hx : x^b=0) (hn : b≤n) (hp : 0<n) :
    (ratio u n : R) = triangularSum x n := by
  have hzero : ∑ s ∈ range n, term x u n s = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [term,h,ratio]
    · intro s _ hs
      have hle : b ≤ s*(2*n+1) := by nlinarith [Nat.one_le_iff_ne_zero.mpr hs]
      simp [term,big_pow hx hle]
    · simp [hp]
  simpa [hzero] using shanks x u hu n

private lemma tail_step (q : R) {j M : ℕ} (hj : j < M) :
    tail q j M = (1-q^(j+1))*tail q (j+1) M := by
  have hf (i : ℕ) : (if j ≤ i then 1-q^(i+1) else 1) =
      (if j=i then 1-q^(j+1) else 1)*(if j+1 ≤ i then 1-q^(i+1) else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [show ¬ j ≤ i by omega,show ¬ j+1 ≤ i by omega,ne_of_gt h]
    · simp
    · simp [show j+1 ≤ i by omega, h.le,h.ne]
  unfold tail
  simp_rw [hf, Finset.prod_mul_distrib]
  simp [hj]

private def kernelSum (x : R) (a M : ℕ) : R :=
  ∑ j ∈ range M, x^(a*j)*tail (x^2) j M

private lemma euler_step (x : R) (a K : ℕ) (hx : x^(a*(K+1))=0) :
    kernelSum x (a+2) (K+1) = (1-x^a)*kernelSum x a (K+1) := by
  let M := K+1
  have H : (∑ j ∈ range M, x^(a*j)*(1-(x^2)^j)*tail (x^2) j M) =
      x^a*kernelSum x a M := by
    unfold kernelSum
    rw [Finset.mul_sum]
    change (∑ j ∈ range (K+1), _) = ∑ j ∈ range (K+1), _
    rw [Finset.sum_range_succ', Finset.sum_range_succ (f := fun j => x^a*(x^(a*j)*tail (x^2) j M))]
    simp only [pow_zero, sub_self, mul_zero, zero_mul, add_zero]
    have he : x^a*(x^(a*K)*tail (x^2) K M)=0 := by
      rw [← mul_assoc,← pow_add,show a+a*K=a*(K+1) by ring,hx,zero_mul]
    rw [he,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [tail_step (x^2) (j:=j) (M:=M) (by dsimp [M]; simp only [mem_range] at hj; omega),
      show a*(j+1)=a+a*j by ring, pow_add]
    ring
  have he : kernelSum x a M - kernelSum x (a+2) M =
      ∑ j ∈ range M, x^(a*j)*(1-(x^2)^j)*tail (x^2) j M := by
    unfold kernelSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (a+2)*j=a*j+2*j by ring,pow_add, pow_mul]
    ring
  change kernelSum x (a+2) M = _
  linear_combination -he - H

private def odds (u : ℕ → Rˣ) (n : ℕ) : Rˣ := ∏ i ∈ range n, u (2*i)

private lemma ratio_odds (x : R) (u : ℕ → Rˣ) (hu : ∀ i, ↑(u i) = 1-x^(i+1)) (n : ℕ) :
    (↑(ratio u n) : R)*↑(odds u n) = tail (x^2) 0 n := by
  induction n with
  | zero => simp [ratio,odds,tail]
  | succ n ih =>
    have hO : odds u (n+1) = odds u n * u (2*n) := by simp [odds,prod_range_succ]
    have hT : tail (x^2) 0 (n+1) = tail (x^2) 0 n*(1-x^(2*n+1+1)) := by
      simp [tail,prod_range_succ,←pow_mul, Nat.mul_add]
    rw [ratio,hO,hT,← ih,← hu]
    simp [mul_assoc,mul_comm,mul_left_comm]

private lemma euler_large (x : R) (u : ℕ → Rˣ) (hu : ∀ i, ↑(u i) = 1-x^(i+1))
    (b K : ℕ) (hx : x^b=0) (hK : b≤K+1) :
    kernelSum x 1 (K+1) = (ratio u (K+1) : R) := by
  let M := K+1
  have hG (l : ℕ) : kernelSum x (2*l+1) M = (odds u l : R)*kernelSum x 1 M := by
    induction l with
    | zero => simp [odds]
    | succ l ih =>
      have hE := euler_step x (2*l+1) K (big_pow hx (by nlinarith : b≤(2*l+1)*(K+1)))
      rw [show 2*(l+1)+1=(2*l+1)+2 by omega]
      change kernelSum x ((2*l+1)+2) (K+1) = _
      rw [hE,show kernelSum x (2*l+1) (K+1)=_ from ih,← hu]
      simp [odds,prod_range_succ,mul_comm,mul_left_comm]
  have hEnd : kernelSum x (2*M+1) M = tail (x^2) 0 M := by
    unfold kernelSum
    rw [Finset.sum_eq_single 0]
    · simp
    · intro s _ hs
      have hl : b ≤ (2*M+1)*s := by dsimp [M]; nlinarith [Nat.one_le_iff_ne_zero.mpr hs]
      simp [big_pow hx hl]
    · simp [M]
  apply (odds u M).isUnit.mul_left_cancel
  rw [← hG M, hEnd, ← ratio_odds x u hu M, mul_comm]


private lemma sum_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (f := fun i => f (2*i)+f (2*i+1)), add_assoc]

private lemma section_poly (n : ℕ) :
    (X:ℤ[X])^2*kernelSum X 1 (2*n) =
    expand ℤ 2 (partialSum 0 n) + X*expand ℤ 2 (partialSum 1 n) := by
  unfold kernelSum partialSum
  rw [sum_pairs, Finset.mul_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have ht (j : ℕ) : expand ℤ 2 (tail X j (2*n)) = tail ((X:ℤ[X])^2) j (2*n) := by
    simp [tail,apply_ite]
  simp only [one_mul,add_zero,map_mul,map_pow,expand_X,ht]
  rw [mul_add]
  simp only [← mul_assoc, ←pow_mul,← pow_add]
  ring_nf

private lemma master_coeff (d M : ℕ) (hM : d+1 ≤ M) :
    ((X:ℤ[X])^2*kernelSum X 1 M).coeff d = (X^2*triangularSum (X:ℤ[X]) M).coeff d := by
  let p := (X:ℤ[X])^(d+1)
  let φ := AdjoinRoot.mk p
  let x := φ X
  have hx : x^(d+1)=0 := by
    change (φ X)^(d+1)=0
    rw [←map_pow]
    exact AdjoinRoot.mk_self
  have hU (i : ℕ) : IsUnit (1-x^(i+1)) := by
    apply IsNilpotent.isUnit_one_sub
    refine ⟨d+1,?_⟩
    rw [←pow_mul]
    apply big_pow hx
    nlinarith
  let u (i : ℕ) := (hU i).unit
  have hu (i : ℕ) : ↑(u i)=1-x^(i+1) := (hU i).unit_spec
  have hm : kernelSum x 1 M = triangularSum x M := by
    cases M with
    | zero => omega
    | succ K => exact (euler_large x u hu _ K hx hM).trans (shanks_large x u hu _ _ hx hM (by omega))
  have he : φ (X^2*kernelSum X 1 M) = φ (X^2*triangularSum X M) := by
    simpa only [map_mul,map_pow,kernelSum, triangularSum, tail, map_sum, map_prod, apply_ite, map_one,
      map_sub,map_add,x] using congrArg (fun v => x^2*v) hm
  have hdiv := Polynomial.X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp he) d (by omega)
  simpa [coeff_sub,sub_eq_zero] using hdiv

private def expo (k : ℤ) : ℤ := 2*k^2+k+2

private lemma expo_inj : Function.Injective expo := by
  intro a b h
  have hprod : (a-b)*(2*(a+b)+1)=0 := by unfold expo at h; linarith only [h]
  rcases mul_eq_zero.mp hprod with h | h <;> omega

open Classical in
private lemma sparse (d M : ℕ) (hM : d < M) :
    ((X:ℤ[X])^2*triangularSum X M).coeff d =
    (if ∃ k : ℤ, (d:ℤ)=expo k then (1:ℤ) else 0) := by
  classical
  let F (k : ℤ) : ℤ := if (d:ℤ)=expo k then 1 else 0
  have hs : ((X:ℤ[X])^2*triangularSum X M).coeff d =
      ∑ j ∈ range M, (F j+F (-(j:ℤ)-1)) := by
    unfold triangularSum
    rw [Finset.mul_sum,finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_add,coeff_add,←pow_add,←pow_add,coeff_X_pow,coeff_X_pow]
    have hp : d=2+j*(2*j+1) ↔ (d:ℤ)=expo j := by unfold expo; constructor <;> intro h <;> zify at * <;> nlinarith only [h]
    have hn : d=2+(j+1)*(2*j+1) ↔ (d:ℤ)=expo (-(j:ℤ)-1) := by unfold expo; constructor <;> intro h <;> zify at * <;> nlinarith only [h]
    simp only [F,hp,hn]
  rw [hs]
  split_ifs with hk
  · obtain ⟨k,hk⟩ := hk
    have hF (j : ℤ) : F j = if j=k then 1 else 0 := by
      simp only [F,hk,expo_inj.eq_iff,eq_comm]
    simp_rw [hF]
    cases k with
    | ofNat k =>
      have hg : k<M := by unfold expo at hk; simp only [Int.ofNat_eq_natCast] at hk; zify at *; nlinarith [sq_nonneg (k:ℤ)]
      have hn (j : ℕ) : -(j:ℤ)-1 ≠ (k:ℤ) := by omega
      simp [hn,hg]
    | negSucc k =>
      have hg : k<M := by unfold expo at hk; rw [Int.negSucc_eq] at hk; zify at *; nlinarith [sq_nonneg (k:ℤ)]
      have hp (j : ℕ) : (j:ℤ) ≠ Int.negSucc k := by omega
      have hn (j : ℕ) : -(j:ℤ)-1=Int.negSucc k ↔ j=k := by omega
      simp [hp,hn,hg]
  · have hf (k : ℤ) : ¬ (d:ℤ)=expo k := fun h => hk ⟨k,h⟩
    exact Finset.sum_eq_zero (fun j _ => by simp [F,hf])

private lemma even_exp (d : ℕ) : (∃ k : ℤ, (2*(d:ℤ))=expo k) ↔
    ∃ z : ℤ, (d:ℤ)=4*z^2+1*z+1 := by
  constructor
  · rintro ⟨k,h⟩
    unfold expo at h
    have hk : k=2*(k/2) := by omega
    refine ⟨k/2,?_⟩
    nth_rw 1 [hk] at h
    nlinarith only [h,hk]
  · rintro ⟨z,h⟩
    exact ⟨2*z,by unfold expo; nlinarith only [h]⟩

private lemma odd_exp (d : ℕ) : (∃ k : ℤ, (2*(d:ℤ)+1)=expo k) ↔
    ∃ z : ℤ, (d:ℤ)=4*z^2+3*z+1 := by
  constructor
  · rintro ⟨k,h⟩
    unfold expo at h
    have hk : k= -2*((-k-1)/2)-1 := by omega
    refine ⟨(-k-1)/2,?_⟩
    nth_rw 1 [hk] at h
    nlinarith only [h,hk]
  · rintro ⟨z,h⟩
    exact ⟨-2*z-1,by unfold expo; nlinarith only [h]⟩

private lemma expand_odd (p : ℤ[X]) (d : ℕ) :
    (expand ℤ 2 p).coeff (2*d+1)=0 := by
  rw [coeff_expand (by decide : 0 < 2), if_neg (by omega)]

private lemma shift_even (p : ℤ[X]) (d : ℕ) :
    (X*expand ℤ 2 p).coeff (2*d)=0 := by
  cases d with
  | zero => simp
  | succ d => rw [show 2*(d+1)=(2*d+1)+1 by omega,coeff_X_mul,expand_odd]

theorem solved : Statement := by
  classical
  intro d
  filter_upwards [eventually_ge_atTop (2*d+3)] with N hN
  have hO := master_coeff (2*d+1) (2*N) (by omega)
  have hE := master_coeff (2*d) (2*N) (by omega)
  rw [section_poly, coeff_add, expand_odd, zero_add, coeff_X_mul,coeff_expand_mul' (by decide : 0 < 2),
    sparse _ _ (by omega)] at hO
  rw [section_poly, coeff_add, shift_even, add_zero, coeff_expand_mul' (by decide : 0 < 2),
    sparse _ _ (by omega)] at hE
  constructor
  · simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,odd_exp,indicator] using hO
  · simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,even_exp,indicator] using hE


end OMA.S_oeis_a174114

open OMA.S_oeis_a174114 in
theorem OMA.solution : type_of% @OMA.S_oeis_a174114.main := solved
