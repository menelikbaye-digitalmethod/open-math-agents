import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1

/-!
# Prime intervals for the finite corridor in Erdős 402

The numerical prefix uses two primes. Beyond it, apply a one-prime estimate
first at the upper endpoint `n`, then at `n + q - 1`. The two calls can use
different published estimates near a cutoff.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1

/-- The finite prefix, in a form suitable for a certificate of prime pairs. -/
def H1 : Prop :=
  ∀ n : ℕ, 7000 < n → n ≤ 6034457 → ∃ p q : ℕ,
    p.Prime ∧ q.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 ≤ n ∧
    max (p-n) (n/2+1) ≤ q ∧ q ≤ n

/-- Axler, New estimates for some functions defined over primes, Theorem 4
(Integers 18 (2018), A52; arXiv:1703.08032).
The forward estimate is written with its positive logarithmic factor cleared. -/
def H2 : Prop :=
  ∀ y : ℝ, 6034256 ≤ y → y ≤ 468991631 →
    ∃ r : ℕ, r.Prime ∧ y < r ∧ ((r:ℝ)-y)*(Real.log y)^3 ≤ (87/1000)*y

/-- Dusart, Explicit estimates of some functions over primes, Corollary 5.5
(DOI 10.1007/s11139-016-9839-4), restricted to the middle range. -/
def H3 : Prop :=
  ∀ y : ℝ, 468991632 ≤ y → y ≤ 10726905041 →
    ∃ r : ℕ, r.Prime ∧ y < r ∧ ((r:ℝ)-y)*(Real.log y)^2 ≤ (1/5000)*y

/-- Ramaré and Saouter, Short effective intervals containing primes,
Theorem 3 (DOI 10.1016/S0022-314X(02)00029-X), at integer endpoints. -/
def H4 : Prop :=
  ∀ x : ℕ, 10726905042 ≤ x → x ≤ 4439999999999 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 28314000*(x-r) ≤ x

/-- Move a forward interval to the left of an integer endpoint. -/
theorem backward {x D : ℕ} {y A B : ℝ} (hd : 0 < D) (hb : 0 < B)
    (hxy : (D:ℝ)*y = ((D:ℝ)-1)*x) (hy : y ≤ x) (scale : (D:ℝ)*B ≤ A)
    (h : ∃ r : ℕ, r.Prime ∧ y < r ∧ ((r:ℝ)-y)*A ≤ B*y) :
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ D*(x-r) ≤ x := by
  obtain ⟨r, hr, hl, hu⟩ := h
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have hu' := (mul_le_mul_of_nonneg_left scale (sub_nonneg.mpr hl.le)).trans hu
  have hle : ((r:ℝ)-y)*D ≤ y := by
    apply (mul_le_mul_iff_left₀ hb).mp
    nlinarith only [hu']
  have hrx : (r:ℝ) ≤ x := by
    apply (mul_le_mul_iff_right₀ hd').mp
    nlinarith only [hle, hxy, hy]
  have hnat : r ≤ x := by exact_mod_cast hrx
  have hgap : (D:ℝ)*((x:ℝ)-(r:ℝ)) ≤ x := by
    nlinarith only [hxy, mul_le_mul_of_nonneg_left hl.le hd'.le]
  rw [← Nat.cast_sub hnat] at hgap
  exact ⟨r, hr, hnat, by exact_mod_cast hgap⟩

private theorem log_lower (k : ℕ) {y : ℝ} (h : (11/4:ℝ)^k ≤ y) : (k:ℝ) ≤ Real.log y := by
  apply (Real.le_log_iff_exp_le (lt_of_lt_of_le (by positivity) h)).mpr
  calc
    Real.exp (k:ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (11/4:ℝ)^k := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ y := h

private theorem square_gap {r x D : ℕ} (hg : D*(x-r) ≤ x) (hs : 9*(x-r) ≤ D) :
    9*(x-r)^2 ≤ x := by
  calc
    9*(x-r)^2 = (9*(x-r))*(x-r) := by ring
    _ ≤ D*(x-r) := Nat.mul_le_mul_right _ hs
    _ ≤ x := hg

/-- Convert all three estimates to a common square-root bound. -/
private theorem one_prime (ax : H2) (du : H3) (rs : H4) {x : ℕ}
    (lo : 6034458 ≤ x) (hi : x ≤ 4439999999999) :
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 9*(x-r)^2 ≤ x := by
  have lx : (6034458:ℝ) ≤ x := by exact_mod_cast lo
  by_cases h₁ : x ≤ 100000000
  · have ux : (x:ℝ) ≤ 100000000 := by exact_mod_cast h₁
    let y := (29999/30000:ℝ)*x
    have yl : (6034256:ℝ) ≤ y := by dsimp [y]; linarith
    have lg := log_lower 14 (y := y) (by norm_num; linarith)
    have sc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 14) lg 3
    obtain ⟨r, hr, hx, hgap⟩ := backward (x := x) (D := 30000) (y := y)
      (A := (Real.log y)^3) (by decide)
      (by norm_num : (0:ℝ) < 87/1000) (by dsimp [y]; ring)
      (by dsimp [y]; linarith) (by norm_num at sc ⊢; linarith)
      (ax y yl (by dsimp [y]; linarith))
    exact ⟨r, hr, hx, square_gap hgap (by omega)⟩
  by_cases h₂ : x < 468993000
  · have lx' : (100000000:ℝ) ≤ x := by exact_mod_cast (by omega : 100000000 ≤ x)
    have ux : (x:ℝ) ≤ 468993000 := by exact_mod_cast h₂.le
    let y := (65999/66000:ℝ)*x
    have yl : (99000000:ℝ) ≤ y := by dsimp [y]; linarith
    have lg := log_lower 18 (y := y) (by norm_num; linarith)
    have sc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18) lg 3
    obtain ⟨r, hr, hx, hgap⟩ := backward (x := x) (D := 66000) (y := y)
      (A := (Real.log y)^3) (by decide)
      (by norm_num : (0:ℝ) < 87/1000) (by dsimp [y]; ring)
      (by dsimp [y]; linarith) (by norm_num at sc ⊢; linarith)
      (ax y (by linarith) (by dsimp [y]; linarith))
    exact ⟨r, hr, hx, square_gap hgap (by omega)⟩
  by_cases h₃ : x ≤ 10726905041
  · have lx' : (468993000:ℝ) ≤ x := by exact_mod_cast (by omega : 468993000 ≤ x)
    have ux : (x:ℝ) ≤ 10726905041 := by exact_mod_cast h₃
    let y := (399999/400000:ℝ)*x
    have yl : (468991632:ℝ) ≤ y := by dsimp [y]; linarith
    have lg := log_lower 10 (y := y) (by norm_num; linarith)
    have sc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10) lg 2
    obtain ⟨r, hr, hx, hgap⟩ := backward (x := x) (D := 400000) (y := y)
      (A := (Real.log y)^2) (by decide)
      (by norm_num : (0:ℝ) < 1/5000) (by dsimp [y]; ring)
      (by dsimp [y]; linarith) (by norm_num at sc ⊢; linarith)
      (du y yl (by dsimp [y]; linarith))
    exact ⟨r, hr, hx, square_gap hgap (by omega)⟩
  obtain ⟨r, hr, hx, hgap⟩ := rs x (by omega) hi
  exact ⟨r, hr, hx, square_gap hgap (by omega)⟩

private theorem sum_square (a b n : ℤ) (ha : 9*a^2 ≤ n) (hb : 9*b^2 ≤ 2*n)
    (hn : 30 ≤ n) : (a+b+1)^2 ≤ n := by
  nlinarith only [ha, hb, hn, sq_nonneg (a-b), sq_nonneg (a-2), sq_nonneg (b-2)]

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1.H2 := by
  intro small ax du rs n lo hi
  by_cases hn : n ≤ 6034457
  · obtain ⟨p,q,hp,hq,h₁,h₂,h₃,h₄,h₅⟩ := small n lo hn
    exact ⟨p,hp,h₁,h₂,h₃,q,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₄,h₅⟩,hq⟩⟩
  obtain ⟨q,hq,hqn,hqa⟩ := one_prime ax du rs (x := n) (by omega) (by omega)
  have hq₁ := hq.one_lt
  obtain ⟨p,hp,hpx,hpa⟩ := one_prime ax du rs (x := n+q-1) (by omega) (by omega)
  let a := n-q
  let b := (n+q-1)-p
  change 9*a^2 ≤ n at hqa
  change 9*b^2 ≤ n+q-1 at hpa
  have hb : 9*b^2 ≤ 2*n := by omega
  have he : 2*n-p = a+b+1 := by dsimp [a,b]; omega
  have hs : (a+b+1)^2 ≤ n := by
    exact_mod_cast sum_square (a:ℤ) (b:ℤ) (n:ℤ) (by exact_mod_cast hqa)
      (by exact_mod_cast hb) (by omega)
  have ha₁ : a ≤ a^2 := by simpa only [pow_two] using Nat.le_mul_self a
  have hb₁ : b ≤ b^2 := by simpa only [pow_two] using Nat.le_mul_self b
  refine ⟨p,hp,by omega,by omega,by simpa only [he] using hs,q,?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le (by omega) (by dsimp [a] at *; omega), hqn⟩,hq⟩

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1
