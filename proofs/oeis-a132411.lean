import OMAStatements.S_oeis_a132411
namespace OMA.S_oeis_a132411
open Polynomial Finset
variable {R : Type*} [CommRing R]

/- The nilpotent cutoff, tail recursion and even/odd regrouping are taken
from the checked A174114/A266883 proof in open-math-agents PR 47261. -/
private lemma big_pow {x : R} {b : ℕ} (hx : x^b=0) {i : ℕ} (hi : b ≤ i) : x^i=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  simp [pow_add,hx]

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

private lemma sum_pairs {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ j ∈ range (2*n), f j = ∑ i ∈ range n, (f (2*i)+f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (f := fun i => f (2*i)+f (2*i+1)), add_assoc]


private def ratio (U V : ℕ→Rˣ) : ℕ→Rˣ
  | 0 => 1
  | n+1 => ratio U V n * U n * (V n)⁻¹

private def h (x : R) (U : ℕ→Rˣ) : ℕ→R
  | 0 => 1
  | s+1 => -h x U s*(1+x^s)*(↑(U s)⁻¹:R)

private lemma hstep (x : R) (U : ℕ→Rˣ) (hu : ∀i, (U i:R)=1-x^(i+1)) (s : ℕ) :
    h x U (s+1)*(1-x^(s+1))= -h x U s*(1+x^s) := by
  rw [←hu]; simp [h,mul_assoc]

private lemma boundary (x : R) (U V : ℕ→Rˣ) (_hu : ∀i, (U i:R)=1-x^(i+1)) (hv : ∀i,(V i:R)=1+x^(i+1)) (n : ℕ) :
    (ratio U V n:R)*h x U n*(1+x^n)=2*(-1)^n := by
  induction n with
  | zero => simp [ratio,h]; ring
  | succ n ih =>
    rw [ratio,h,←hv n,pow_succ]
    simp only [Units.val_mul]
    calc _ = -((ratio U V n:R)*h x U n*(1+x^n)) := by
              calc
                _ = -((ratio U V n:R)*h x U n*(1+x^n)) *
                   ((U n:R)*(↑(U n)⁻¹:R)) * ((V n:R)*(↑(V n)⁻¹:R)) := by ring
                _ = _ := by simp
         _ = _ := by rw [ih]; ring

private def term (x : R) (U : ℕ→Rˣ) (n s : ℕ) := h x U s*x^(s*(n+1))
private def flux (x : R) (U : ℕ→Rˣ) (n s : ℕ) := h x U s*(1-x^s)*x^(s*(n+1))
private def theta (x : R) (n : ℕ) :=
  1+2*∑ j ∈ range n, (-1)^(j+1)*x^((j+1)^2)

private lemma step (x : R) (U : ℕ→Rˣ) (hu : ∀i, (U i:R)=1-x^(i+1)) (n s : ℕ) :
    (1-x^(n+1))*term x U (n+1) s=(1+x^(n+1))*term x U n s+flux x U n (s+1)-flux x U n s := by
  unfold term flux
  rw [hstep x U hu, show s*(n+1+1)=s*(n+1)+s by ring,
    show (s+1)*(n+1)=s*(n+1)+(n+1) by ring,pow_add,pow_add]
  ring

private lemma gauss (x : R) (U V : ℕ→Rˣ) (hu : ∀i, (U i:R)=1-x^(i+1)) (hv : ∀i,(V i:R)=1+x^(i+1)) (n : ℕ) :
    (ratio U V n:R)*(∑ s ∈ range (n+1), term x U n s)=theta x n := by
  induction n with
  | zero => simp [ratio,theta,term,h]
  | succ n ih =>
    have sumstep : (1-x^(n+1))*(∑ s ∈ range (n+1),term x U (n+1) s) =
        (1+x^(n+1))*(∑ s ∈ range (n+1),term x U n s)+flux x U n (n+1) := by
      rw [mul_sum,mul_sum]; simp_rw [step x U hu,add_sub_assoc,sum_add_distrib]
      rw [sum_range_sub]; simp [flux]
    have lift : (ratio U V (n+1):R)*(V n:R)=(ratio U V n:R)*(U n:R) := by simp [ratio,mul_assoc]
    have bound := boundary x U V hu hv n
    have hf : flux x U n (n+1)= -h x U n*(1+x^n)*x^((n+1)^2) := by
      rw [flux,hstep x U hu,pow_two]
    have had : (1-x^(n+1))*term x U (n+1) (n+1)=
        -h x U n*(1+x^n)*x^((n+1)^2)*x^(n+1) := by
      unfold term
      rw [show (n+1)*(n+1+1)=(n+1)^2+(n+1) by ring,pow_add]
      linear_combination x^((n+1)^2)*x^(n+1)*(hstep x U hu n)
    rw [hf] at sumstep
    have th : theta x (n+1)=theta x n+2*(-1)^(n+1)*x^((n+1)^2) := by
      simp [theta,sum_range_succ]; ring
    rw [th,←ih,sum_range_succ (f:=term x U (n+1))]
    apply (V n).isUnit.mul_left_cancel
    calc _ = (ratio U V n:R)*((1-x^(n+1))*(∑ s ∈ range (n+1),term x U (n+1) s)+
                 (1-x^(n+1))*term x U (n+1) (n+1)) := by
               rw [←hu n]; linear_combination ((∑ s ∈ range (n+1),term x U (n+1) s)+term x U (n+1) (n+1))*lift
         _ = _ := by
               rw [sumstep,had,hv n,pow_succ (-1:R) n]
               linear_combination -(1+x^(n+1))*x^((n+1)^2)*bound

private lemma gauss_large (x : R) (U V : ℕ→Rˣ) (hu : ∀i, (U i:R)=1-x^(i+1)) (hv : ∀i,(V i:R)=1+x^(i+1))
    {d N : ℕ} (hx : x^d=0) (hN : d≤N) : (ratio U V N:R)=theta x N := by
  have H : ∑ s ∈ range (N+1), term x U N s=1 := by
    rw [sum_eq_single 0]
    · simp [term,h]
    · intro s _ hs
      have : d ≤ s*(N+1) := by nlinarith [Nat.one_le_iff_ne_zero.mpr hs]
      simp [term,big_pow hx this]
    · simp
  simpa [H] using gauss x U V hu hv N

/- The target square series is the specialization of equation (4.5) of
William Y. C. Chen and Eric H. Liu, A Franklin Type Involution for Squares.
We verify it coefficientwise by odd-index extraction in a nilpotent quotient. -/
/-- The finite Euler kernel whose odd sections select Bala's product. -/
private def ek (x z : R) (M : ℕ) : R :=
  ∑ j ∈ range M, z^j * tail x j M

private lemma ek_step (x z : R) (K : ℕ) (hz : z^(K+1)=0) :
    ek x (z*x) (K+1) = (1-z)*ek x z (K+1) := by
  let M := K+1
  have H : (∑ j ∈ range M, z^j*(1-x^j)*tail x j M) = z*ek x z M := by
    unfold ek
    rw [mul_sum]
    change (∑ j ∈ range (K+1), _) = ∑ j ∈ range (K+1), _
    rw [sum_range_succ',sum_range_succ (f := fun j => z*(z^j*tail x j M))]
    simp only [pow_zero,sub_self,mul_zero,zero_mul,add_zero]
    have hend : z*(z^K*tail x K M)=0 := by
      rw [←mul_assoc,←pow_succ',hz,zero_mul]
    simp only [hend,add_zero]
    apply sum_congr rfl
    intro j hj
    rw [tail_step x (j:=j) (M:=M) (by dsimp [M]; simp only [mem_range] at hj; omega),pow_succ]
    ring
  have diff : ek x z M - ek x (z*x) M =
      ∑ j ∈ range M, z^j*(1-x^j)*tail x j M := by
    unfold ek
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  change ek x (z*x) M = (1-z)*ek x z M
  linear_combination -diff - H

private def unitProd (u : ℕ → Rˣ) (k : ℕ) : Rˣ := ∏ j ∈ range k, u j

private lemma ek_product (x e : R) (u : ℕ → Rˣ)
    (hu : ∀ i, (u i : R) = 1-e*x^(i+1)) {b K : ℕ} (hx : x^b=0) (hK : b ≤ K+1) :
    (unitProd u (K+1) : R) * ek x (e*x) (K+1) = tail x 0 (K+1) := by
  let M := K+1
  have iter (l : ℕ) :
      ek x (e*x^(l+1)) M = (unitProd u l : R)*ek x (e*x) M := by
    induction l with
    | zero => simp [unitProd]
    | succ l ih =>
      have hz : (e*x^(l+1))^M=0 := by
        rw [mul_pow,←pow_mul,big_pow hx (show b ≤ (l+1)*M by dsimp [M]; nlinarith),mul_zero]
      have hs := ek_step x (e*x^(l+1)) K hz
      rw [show e*x^(l+1+1)=(e*x^(l+1))*x by rw [pow_succ]; ring]
      change ek x (e*x^(l+1)*x) (K+1) = _
      rw [hs, show ek x (e*x^(l+1)) (K+1)=_ from ih, ←hu]
      simp [unitProd,prod_range_succ,mul_comm,mul_left_comm]
  rw [←iter M, big_pow hx (by dsimp [M]; omega : b ≤ M+1),mul_zero]
  unfold ek
  rw [sum_eq_single 0]
  · simp [M]
  · intro i _ hi
    simp [zero_pow hi]
  · simp [M]

private lemma ratio_prod (U V : ℕ → Rˣ) (M : ℕ) :
    ratio U V M * unitProd V M = unitProd U M := by
  induction M with
  | zero => simp [ratio,unitProd]
  | succ i ih =>
    simp only [ratio,unitProd,prod_range_succ] at *
    rw [←ih]
    calc
      _ = ((ratio U V i * ∏ j ∈ range i, V j) * U i) * ((V i)⁻¹ * V i) := by ac_rfl
      _ = _ := by simp

private lemma odd_terms (x : R) (N : ℕ) :
    ek x x (2*N) - ek x (-x) (2*N) = 2*x*partialAt (-x) N := by
  unfold ek partialAt
  rw [←sum_sub_distrib,sum_pairs,mul_sum]
  apply sum_congr rfl
  intro i _
  have he : (-x)^(2*i)=x^(2*i) := (even_two_mul i).neg_pow x
  simp only [neg_neg,pow_succ,he]
  ring

private lemma partial_theta (x : R) {b N : ℕ} (hx : x^b=0) (hN : b ≤ 2*N) (hpos : 0<N) :
    2*(-x)*partialAt (-x) N = theta x (2*N)-1 := by
  have hn (i : ℕ) : IsNilpotent (x^(i+1)) := ⟨b,by
    rw [←pow_mul]
    exact big_pow hx (by nlinarith)⟩
  let U (i : ℕ) := (hn i).isUnit_one_sub.unit
  let V (i : ℕ) := (hn i).isUnit_one_add.unit
  have hu (i : ℕ) : (U i:R)=1-x^(i+1) := (hn i).isUnit_one_sub.unit_spec
  have hv (i : ℕ) : (V i:R)=1+x^(i+1) := (hn i).isUnit_one_add.unit_spec
  have htail : tail x 0 (2*N) = (unitProd U (2*N) : R) := by simp [tail,unitProd,hu]
  have hM : ∃ K, 2*N=K+1 := ⟨2*N-1,by omega⟩
  obtain ⟨K,hK⟩ := hM
  have hposK := ek_product x 1 U (by simpa using hu) hx (hK ▸ hN)
  have hnegK := ek_product x (-1) V (by simpa using hv) hx (hK ▸ hN)
  rw [←hK,htail,one_mul] at hposK
  rw [←hK,htail,neg_one_mul] at hnegK
  have ep : ek x x (2*N)=1 := (unitProd U _).isUnit.mul_left_cancel (by simpa using hposK)
  have en : ek x (-x) (2*N)=(ratio U V (2*N):R) := by
    apply (unitProd V _).isUnit.mul_left_cancel
    rw [hnegK,←Units.val_mul,mul_comm (unitProd V _) (ratio _ _ _),ratio_prod]
  have htheta := gauss_large x U V hu hv hx hN
  have H := odd_terms x N
  rw [ep,en,htheta] at H
  linear_combination H

private lemma master (d N : ℕ) (hN : d+2 ≤ N) :
    (2*(X:ℤ[X])*partialAt X N).coeff (d+1) =
    (theta (-X : ℤ[X]) (2*N) - 1).coeff (d+1) := by
  let p := (X:ℤ[X])^(d+2)
  let φ := AdjoinRoot.mk p
  let x := φ X
  have hx : x^(d+2)=0 := by
    change (φ X)^(d+2)=0
    rw [←map_pow]
    exact AdjoinRoot.mk_self
  have hn : (-x)^(d+2)=0 := by rw [neg_pow,hx,mul_zero]
  have H := partial_theta (-x) (N:=N) hn (by omega) (by omega)
  simp only [neg_neg] at H
  have he : φ (2*X*partialAt X N)=φ (theta (-X) (2*N)-1) := by
    simpa only [partialAt,theta,tail,map_mul,map_pow,map_sum,map_prod,apply_ite,
      map_one,map_sub,map_add,map_neg,map_ofNat,x] using H
  have hdiv := Polynomial.X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp he) (d+1) (by omega)
  simpa [coeff_sub,sub_eq_zero] using hdiv

private lemma theta_neg (x : R) (M : ℕ) :
    theta (-x) M - 1 = 2 * ∑ j ∈ range M, x^((j+1)^2) := by
  unfold theta
  rw [add_sub_cancel_left]
  congr 1
  apply sum_congr rfl
  intro j _
  rcases Nat.even_or_odd (j+1) with h|h
  · rw [h.neg_one_pow, (h.pow_of_ne_zero (by decide : 2 ≠ 0)).neg_pow]
    simp
  · rw [h.neg_one_pow, (h.pow (n:=2)).neg_pow]
    simp

private lemma finish_coeff (d N : ℕ) (hN : d+2 ≤ N)
    (he : (2*(X:ℤ[X])*partialAt X N).coeff (d+1) =
      (theta (-X : ℤ[X]) (2*N)-1).coeff (d+1)) :
    (partialAt (X:ℤ[X]) N).coeff d = PowerSeries.coeff d squareSeries := by
  classical
  rw [theta_neg] at he
  have hh : (partialAt (X:ℤ[X]) N).coeff d =
        (∑ j ∈ range (2*N), (X:ℤ[X])^((j+1)^2)).coeff (d+1) := by
    rw [mul_assoc] at he
    simp only [two_mul,Polynomial.coeff_add,Polynomial.coeff_X_mul] at he
    rw [two_mul N]
    omega
  rw [hh,Polynomial.finsetSum_coeff,squareSeries,PowerSeries.coeff_mk]
  by_cases h : ∃ k : ℕ, (k+1)^2=d+1
  · obtain ⟨k,hk⟩ := h
    rw [if_pos ⟨k,hk⟩,Finset.sum_eq_single k]
    · simp [Polynomial.coeff_X_pow,hk]
    · intro j hj hjk
      have hn : (j+1)^2 ≠ d+1 := by
        intro he
        have eq : (j+1)^2=(k+1)^2 := he.trans hk.symm
        have hj := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp eq
        omega
      simp [Polynomial.coeff_X_pow,Ne.symm hn]
    · intro hnot
      have hk' : k+1 ≤ d+1 := by nlinarith [sq_nonneg (k:ℤ)]
      exact (hnot (mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply sum_eq_zero
    intro j _
    have hn : (j+1)^2 ≠ d+1 := fun he => h ⟨j,he⟩
    simp [Polynomial.coeff_X_pow,Ne.symm hn]


theorem result : Statement := by
  classical
  have coeffs (d N : ℕ) (hN : d+2 ≤ N) :
      (partialAt (X:ℤ[X]) N).coeff d = PowerSeries.coeff d squareSeries :=
    finish_coeff d N hN (master d N hN)
  have hs : series = squareSeries := by
    ext d
    simpa only [series,PowerSeries.coeff_mk] using coeffs d (d+2) le_rfl
  refine ⟨hs,coeffs,?_,?_⟩
  · rw [hs]
    simp only [squareSeries,PowerSeries.coeff_mk]
    exact if_pos ⟨0,rfl⟩
  · rw [hs]
    simp only [squareSeries,PowerSeries.coeff_mk]
    apply if_neg
    rintro ⟨k,h⟩
    cases k with
    | zero => norm_num at h
    | succ k =>
      have hle : 2^2 ≤ (k+1+1)^2 := Nat.pow_le_pow_left (by omega) 2
      omega

end OMA.S_oeis_a132411
theorem OMA.solution : type_of% @OMA.S_oeis_a132411.main := OMA.S_oeis_a132411.result
