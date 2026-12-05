import OMAStatements.S_oeis_a078489

/-!
Proof of Stephan's A078489/A003258 identity, using the non-strict threshold
in the source's program and table. Sources: https://oeis.org/A078489 and
https://oeis.org/A003258. Credit: @rgoldman73-dev (Codex).

The binomial comparison is equivalent to Q(n,m)≥0, m=j+n-1, where
Q(n,m)=m²-nm-n²+m-n. Put a=floor(nφ), f=nφ-a, and
z=φ-1+(3-φ)f. Then Q(n,a)=nφ(1-z)+f²-f. Since 0<f<1 and Q is integral,
its sign determines whether z<1 or z>1. The desired index is a or a+1.
This also establishes the least binomial threshold by monotonicity of Q.
-/

namespace A078489Proof
open OMA.S_oeis_a078489
open scoped goldenRatio

def Q (n m : ℤ) : ℤ := m^2-n*m-n^2+m-n

lemma choose_threshold (n j : ℕ) (hn : 0<n) (hj : 2≤j) (hjn : j≤n+1) :
    Nat.choose n j ≤ Nat.choose (n-1) (j-2) ↔ 0≤Q n (j+n-1:ℕ) := by
  have hQ : Q n (j+n-1:ℕ) = (j:ℤ)*(j-1)-(n:ℤ)*(n-j+1) := by
    dsimp [Q]
    rw [Nat.cast_sub (by omega : 1≤j+n)]
    push_cast
    ring
  rw [hQ]
  by_cases h : j=n+1
  · subst j
    simp only [Nat.choose_eq_zero_of_lt (by omega : n<n+1), zero_le,
      true_iff, Nat.cast_add, Nat.cast_one]
    nlinarith [sq_nonneg (n:ℤ)]
  · have hjn' : j≤n := by omega
    have h1 := Nat.add_one_mul_choose_eq (n-1) (j-1)
    rw [Nat.sub_add_cancel (by omega : 1≤n),Nat.sub_add_cancel (by omega : 1≤j)] at h1
    have h2 := Nat.choose_succ_right_eq (n-1) (j-2)
    rw [show j-2+1=j-1 by omega,show n-1-(j-2)=n-j+1 by omega] at h2
    zify at h1 h2
    push_cast [Nat.cast_sub (by omega : 1≤j), Nat.cast_sub hjn'] at h2
    have cross : (Nat.choose n j:ℤ)*((j:ℤ)*(j-1)) =
        (Nat.choose (n-1) (j-2):ℤ)*((n:ℤ)*(n-j+1)) := by
      linear_combination -((j:ℤ)-1)*h1+(n:ℤ)*h2
    have hpos : (0:ℤ)<Nat.choose n j := by exact_mod_cast Nat.choose_pos hjn'
    have hL : (0:ℤ)<(n:ℤ)*(n-j+1) := mul_pos (by omega) (by omega)
    rw [← Nat.cast_le (α := ℤ), ← mul_le_mul_iff_left₀ hL, ← cross,
      mul_le_mul_iff_right₀ hpos]
    omega

lemma Q_factor (n m : ℤ) :
    (Q n m:ℝ) = ((m:ℝ)-φ*n)*((m:ℝ)+(φ-1)*n)+m-n := by
  dsimp [Q]
  push_cast
  linear_combination (n:ℝ)^2 * Real.goldenRatio_sq

lemma beatty_quadratic (n : ℕ) (hn : 0<n) :
    ∃ m : ℕ, n + 1 ≤ m ∧ m ≤ 2*n ∧ 0 ≤ Q n m ∧ Q n (m-1:ℕ) < 0 ∧
      complementaryBeatty m = hofstadterG (upperBeatty n) := by
  let a : ℕ := ⌊(n:ℝ)*φ⌋₊
  let f : ℝ := (n:ℝ)*φ-a
  let L : ℕ := 2*a-n
  let z : ℝ := φ-1+(3-φ)*f
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hφ0 := Real.goldenRatio_pos
  have hφ1 := Real.one_lt_goldenRatio
  have hφ2 := Real.goldenRatio_lt_two
  have ha0 : (a:ℝ)≤(n:ℝ)*φ := Nat.floor_le (by positivity)
  have ha1 : (n:ℝ)*φ<(a:ℝ)+1 := Nat.lt_floor_add_one _
  have hane : (n:ℝ)*φ≠(a:ℝ) := by
    have h := Real.goldenRatio_irrational.natCast_mul (show n≠0 by omega)
    simpa using h.ne_rational (a:ℤ) 1
  have hf0 : 0<f := sub_pos.mpr (lt_of_le_of_ne ha0 hane.symm)
  have hf1 : f<1 := by dsimp [f]; linarith
  have han : n≤a := by
    apply Nat.le_floor
    nlinarith
  have ha2R : (a:ℝ)<2*n := by nlinarith
  have ha2 : a<2*n := by exact_mod_cast ha2R
  have hL : (L:ℝ)=2*(a:ℝ)-n := by
    dsimp [L]
    push_cast [Nat.cast_sub (by omega : n≤2*a)]
    rfl
  have hupper : upperBeatty n = 2*n+a := by
    unfold upperBeatty
    rw [show (5+Real.sqrt 5)/2 = φ+2 by dsimp [Real.goldenRatio]; ring]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    constructor <;> nlinarith
  have hprod : (a:ℝ)*(3-φ) = (L:ℝ)+(φ-1)*f := by
    rw [hL]
    dsimp [f]
    linear_combination -(n:ℝ)*Real.goldenRatio_sq
  have hcf0 : 0≤(φ-1)*f := mul_nonneg (by linarith) hf0.le
  have hcf1 : (φ-1)*f<φ-1 := by nlinarith
  have hcomp0 : complementaryBeatty a=L := by
    unfold complementaryBeatty
    rw [show (5-Real.sqrt 5)/2=3-φ by dsimp [Real.goldenRatio]; ring,hprod]
    apply (Nat.floor_eq_iff (by positivity)).mpr
    constructor <;> linarith
  have hcomp1 : complementaryBeatty (a+1)=L+1 := by
    unfold complementaryBeatty
    rw [show (5-Real.sqrt 5)/2=3-φ by dsimp [Real.goldenRatio]; ring]
    push_cast
    rw [add_mul,one_mul,hprod]
    apply (Nat.floor_eq_iff' (by omega)).mpr
    push_cast
    constructor <;> linarith
  have hg : ((upperBeatty n:ℝ)+1)/φ=(L:ℝ)+z := by
    apply (div_eq_iff (ne_of_gt hφ0)).2
    rw [hupper,hL]
    push_cast
    dsimp [z,f]
    linear_combination ((n:ℝ)*φ-2*n-a-1)*Real.goldenRatio_sq
  have hz0 : 0<z := by dsimp [z]; nlinarith
  have hz2 : z<2 := by dsimp [z]; nlinarith
  have hqexpr : (Q n a:ℝ) = (n:ℝ)*φ*(1-z)+f^2-f := by
    dsimp [Q,z,f]
    push_cast
    linear_combination ((n:ℝ)+(n:ℝ)*a-(n:ℝ)^2*(φ-1))*Real.goldenRatio_sq
  have hqa : Q n a < (n:ℤ) := by
    have hfac : ((a:ℝ)-φ*n)*((a:ℝ)+(φ-1)*n)≤0 :=
      mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have h : (Q n a:ℝ)<(n:ℝ) := by
      rw [Q_factor]
      push_cast
      linarith
    exact_mod_cast h
  have hqprev : Q n (a-1:ℕ)<0 := by
    have hanZ : (n:ℤ)≤a := by omega
    dsimp [Q] at hqa ⊢
    push_cast [Nat.cast_sub (by omega : 1≤a)]
    nlinarith
  have hqnext : 0≤Q n (a+1:ℕ) := by
    have hfac : 0≤((a:ℝ)+1-φ*n)*((a:ℝ)+1+(φ-1)*n) :=
      mul_nonneg (by nlinarith) (by positivity)
    have h : (0:ℝ)≤(Q n (a+1:ℕ):ℝ) := by
      rw [Q_factor]
      push_cast
      have hanR : (n:ℝ)≤a := by exact_mod_cast han
      linarith
    exact_mod_cast h
  by_cases hq : 0≤Q n a
  · have hz1 : z<1 := by
      by_contra hz
      have hmul : (n:ℝ)*φ*(1-z)≤0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      have hqR : (0:ℝ)≤(Q n a:ℝ) := by exact_mod_cast hq
      nlinarith
    have hG : hofstadterG (upperBeatty n)=L := by
      change ⌊((upperBeatty n:ℝ)+1)/φ⌋₊=L
      rw [hg]
      apply (Nat.floor_eq_iff (by positivity)).mpr
      constructor <;> linarith
    have hna : n+1≤a := by
      by_contra h
      have hae : a=n := by omega
      rw [hae] at hq
      dsimp [Q] at hq
      have hnZ : (0:ℤ)<n := by exact_mod_cast hn
      nlinarith
    exact ⟨a,hna,by omega,hq,hqprev,hcomp0.trans hG.symm⟩
  · have hz1 : 1<z := by
      by_contra hz
      have hmul : 0≤(n:ℝ)*φ*(1-z) := mul_nonneg (by positivity) (by linarith)
      have hqZ : Q n a≤-1 := by omega
      have hqR : (Q n a:ℝ)≤-1 := by exact_mod_cast hqZ
      nlinarith [sq_nonneg f]
    have hG : hofstadterG (upperBeatty n)=L+1 := by
      change ⌊((upperBeatty n:ℝ)+1)/φ⌋₊=L+1
      rw [hg]
      apply (Nat.floor_eq_iff (by positivity)).mpr
      push_cast
      constructor <;> linarith
    refine ⟨a+1,by omega,by omega,hqnext,?_,hcomp1.trans hG.symm⟩
    simpa using (lt_of_not_ge hq)

lemma Q_mono (n x y : ℤ) (hn : 0≤n) (hx : n≤x) (hxy : x≤y) :
    Q n x ≤ Q n y := by
  dsimp [Q]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0≤x+y-n+1 by omega)]

lemma least_threshold (n m : ℕ) (hn : 0<n) (hnm : n + 1 ≤ m) (hm : m ≤ 2*n)
    (hq : 0≤Q n m) (hprev : Q n (m-1:ℕ)<0) :
    IsLeast (thresholdIndices n) (m-n+1) := by
  have hj2 : 2 ≤ m-n+1 := by omega
  have hjn : m-n+1≤n+1 := by omega
  have he : m-n+1+n-1=m := by omega
  constructor
  · refine ⟨hj2,hjn,?_⟩
    apply (choose_threshold n (m-n+1) hn hj2 hjn).mpr
    simpa [he] using hq
  · rintro k ⟨hk2,hkn,hkc⟩
    by_contra h
    have hqk := (choose_threshold n k hn hk2 hkn).mp hkc
    have hmono := Q_mono (n:ℤ) (k+n-1:ℕ) (m-1:ℕ) (by positivity)
      (by omega) (by omega)
    linarith

end A078489Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a078489.main := by
  intro n hn
  obtain ⟨m,hnm,hm,hq,hprev,hb⟩ := A078489Proof.beatty_quadratic n hn
  refine ⟨m-n+1,A078489Proof.least_threshold n m hn hnm hm hq hprev,?_⟩
  simpa [show m-n+1+n-1=m by omega] using hb
