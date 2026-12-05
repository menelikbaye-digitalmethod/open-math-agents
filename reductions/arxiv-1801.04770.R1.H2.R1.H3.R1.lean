import OMAReductions.R_arxiv_1801_04770_R1_H2_R1
import Mathlib

-- Credit: @i-kacba

/-! # Necessary bounds for a square product of two shifted powers

Let P be a common prime power of the bases. Comparing the two roots of
x² ≡ 4 with the size of x gives P² < 2b even when a*b is nonsquare.
If the powered bases have an integer geometric mean, the prime-power
gap also forces b > 3a. The two residual hypotheses retain the quantitative
bounds and distinguish these two settings.

The common-prime obstruction at even exponents uses Theorem 23 of Şiar and
Keskin (arXiv:1801.04770), following @yuka30240's existing Pell and Chebyshev
formalization in `arxiv-1801.04770.R2`. The modular restrictions in the
parent step are due to @dogaozden. -/


/-! The common-prime obstruction at every positive even exponent is the Pell argument
of Şiar and Keskin, Theorem 23 (arXiv:1801.04770). The helper proofs come from
@yuka30240's merged formalization in `arxiv-1801.04770.R2`. -/

namespace PowerSquareCommonPrime
lemma common_twist {A B x : ℕ} (ha : 0 < A) (h : A * B = x ^ 2) :
    ∃ d u v : ℕ, Squarefree d ∧ d * u ^ 2 = A ∧ d * v ^ 2 = B := by
  obtain ⟨d, u, hd, hu, hA, hfree⟩ := Nat.sq_mul_squarefree_of_pos ha
  have hux : u ^ 2 ∣ x ^ 2 := ⟨d * B, by rw [← h, ← hA]; ring⟩
  obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hux
  rw [← hA, hw, mul_pow, mul_assoc] at h
  have hB := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) h
  obtain ⟨v, hv⟩ := (hfree.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show d ∣ w ^ 2 from ⟨B, hB.symm⟩)
  refine ⟨d, u, v, hfree, by simpa [mul_comm] using hA, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [hB, hv]
  ring

open Polynomial Chebyshev

lemma pell_trace {d : ℤ} (g : Pell.Solution₁ d) (n : ℕ) :
    (T ℤ (n : ℤ)).eval g.x = (g ^ n).x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    push_cast
    rw [T_add_two]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    push_cast at h₁
    rw [h₀, h₁]
    simp only [pow_succ, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
    linear_combination (g ^ n).x * g.prop

lemma rational_square {D u v : ℤ} (hu : u ≠ 0) (h : D * u ^ 2 = v ^ 2) : IsSquare D := by
  apply Rat.isSquare_intCast_iff.mp
  use (v : ℚ) / u
  have hu' : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have h' : (D : ℚ) * (u : ℚ) ^ 2 = (v : ℚ) ^ 2 := by exact_mod_cast h
  field_simp
  nlinarith only [h']

lemma trace_product (r m n : ℤ) :
    2 * (T ℤ m).eval r * (T ℤ n).eval r =
      (T ℤ (m+n)).eval r + (T ℤ (m-n)).eval r := by
  simpa using congrArg (Polynomial.eval r) (T_mul_T ℤ m n)

/-- Sum and difference forms of the Chebyshev half-angle identities at odd indices. -/
lemma odd_trace_identities (r j : ℤ) :
    (r+1) * ((T ℤ (2*j+1)).eval r + 1) = ((T ℤ (j+1)).eval r + (T ℤ j).eval r) ^ 2 ∧
    (r-1) * ((T ℤ (2*j+1)).eval r - 1) = ((T ℤ (j+1)).eval r - (T ℤ j).eval r) ^ 2 := by
  have h₀ := trace_product r j j
  have h₁ := trace_product r (j+1) (j+1)
  have h₂ := trace_product r (j+1) j
  have h₃ := trace_product r (2*j+1) 1
  simp only [sub_self, T_zero, eval_one, T_one, eval_X] at *
  ring_nf at h₀ h₁ h₂ h₃ ⊢
  simp only [T_one, eval_X] at h₂
  constructor <;> linarith only [h₀, h₁, h₂, h₃]

lemma odd_index_and_parameter {r z : ℤ} {n : ℕ} (hz : 0 < z)
    (h : (T ℤ (n : ℤ)).eval r + 1 = z ^ 2) :
    (∃ i : ℕ, n = 2 * i + 1) ∧ IsSquare (r + 1) := by
  rcases Nat.even_or_odd n with ⟨i, hi⟩ | ⟨i, hi⟩
  · subst n
    push_cast at h
    have h₂ := trace_product r i i
    simp only [sub_self, T_zero, eval_one] at h₂
    have he : 2 * ((T ℤ i).eval r) ^ 2 = z ^ 2 := by nlinarith only [h, h₂]
    have hn : (T ℤ i).eval r ≠ 0 := by rintro hh; rw [hh] at he; nlinarith
    have hns : ¬ IsSquare (2 : ℤ) := by
      rintro ⟨t, ht⟩
      have hl : -1 ≤ t := by nlinarith [sq_nonneg (t+2)]
      have hh : t ≤ 1 := by nlinarith [sq_nonneg (t-2)]
      interval_cases t <;> norm_num at ht
    exact (hns (rational_square hn he)).elim
  · refine ⟨⟨i, hi⟩, ?_⟩
    subst n
    push_cast at h
    have hs := (odd_trace_identities r (i : ℤ)).1
    rw [h] at hs
    exact rational_square hz.ne' hs

/-- Squaring a norm-two point and dividing by two gives coordinates (t² − 1, tu). -/
lemma norm_one_point {d t u : ℤ} (h : d * u ^ 2 + 2 = t ^ 2) :
    ∃ P : Pell.Solution₁ d, P.x = t ^ 2 - 1 ∧ P.y = t * u := by
  refine ⟨Pell.Solution₁.mk _ _ ?_, rfl, rfl⟩
  linear_combination -(t ^ 2) * h

lemma two_pell_indices {d t w u v : ℤ} (ht : 2 < t) (hw : 2 < w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hA : d * u ^ 2 + 2 = t ^ 2) (hB : d * v ^ 2 + 2 = w ^ 2) :
    ∃ s i j : ℕ, 2 ≤ s ∧
      (T ℤ (2 * (i : ℤ) + 1)).eval ((s : ℤ) ^ 2 - 1) + 1 = t ^ 2 ∧
      (T ℤ (2 * (j : ℤ) + 1)).eval ((s : ℤ) ^ 2 - 1) + 1 = w ^ 2 := by
  obtain ⟨A, hAx, hAy⟩ := norm_one_point hA
  obtain ⟨B, hBx, hBy⟩ := norm_one_point hB
  have hAt : 1 < A.x := by nlinarith
  have hBt : 1 < B.x := by nlinarith
  obtain ⟨g, hg⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (Pell.Solution₁.d_pos_of_one_lt_x hAt) (Pell.Solution₁.d_nonsquare_of_one_lt_x hAt)
  obtain ⟨m, hm⟩ := hg.eq_pow_of_nonneg (by omega : 0 < A.x) (by rw [hAy]; positivity)
  obtain ⟨n, hn⟩ := hg.eq_pow_of_nonneg (by omega : 0 < B.x) (by rw [hBy]; positivity)
  have h₁ : (T ℤ m).eval g.x + 1 = t ^ 2 := by rw [pell_trace, ← hm, hAx]; ring
  have h₂ : (T ℤ n).eval g.x + 1 = w ^ 2 := by rw [pell_trace, ← hn, hBx]; ring
  obtain ⟨⟨i, rfl⟩, z, hz⟩ := odd_index_and_parameter (by omega) h₁
  obtain ⟨⟨j, rfl⟩, -⟩ := odd_index_and_parameter (by omega) h₂
  have hs : (z.natAbs : ℤ) ^ 2 - 1 = g.x := by rw [Int.natAbs_sq]; nlinarith
  refine ⟨z.natAbs, i, j, ?_, ?_, ?_⟩
  · have hgx := hg.1
    by_contra! h
    have hlo : (z.natAbs : ℤ) ≤ 1 := by exact_mod_cast (show z.natAbs ≤ 1 by omega)
    nlinarith [mul_self_le_mul_self (Int.natCast_nonneg z.natAbs) hlo]
  · rw [hs]; exact_mod_cast h₁
  · rw [hs]; exact_mod_cast h₂

/-- On this Chebyshev sequence, every shifted odd term is divisible by the seed squared. -/
lemma seed_sq_dvd {s a i e : ℕ}
    (h : (T ℤ (2 * (i : ℤ) + 1)).eval ((s : ℤ) ^ 2 - 1) + 1 = (a : ℤ) ^ e) :
    s ^ 2 ∣ a ^ e := by
  have hneg : (T ℤ (2 * (i : ℤ) + 1)).eval (-1) = -1 := by
    rw [T_eval_neg_one, Int.negOnePow_odd _ (show Odd (2 * (i : ℤ) + 1) from ⟨i, rfl⟩)]
    rfl
  have hdiv := Polynomial.sub_dvd_eval_sub ((s : ℤ) ^ 2 - 1) (-1) (T ℤ (2 * (i : ℤ) + 1))
  rw [hneg, sub_neg_eq_add, sub_neg_eq_add, sub_add_cancel, h] at hdiv
  exact_mod_cast hdiv

/-- The Pell parameter supplies a prime divisor of both bases. -/
theorem exists_prime_of_even_square {a b n x : ℕ} (ha : 2 < a) (hb : 2 < b)
    (hn : 0 < n) (he : Even n)
    (eqn : ((a : ℤ)^n-2)*((b : ℤ)^n-2)=(x : ℤ)^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b := by
  obtain ⟨k, hk'⟩ := he
  have hk : 0 < k := by omega
  have heq : n = k * 2 := by omega
  have hAe := ha.trans_le (Nat.le_self_pow hn.ne' a)
  have hBe := hb.trans_le (Nat.le_self_pow hn.ne' b)
  have hprod : (a ^ n - 2) * (b ^ n - 2) = x ^ 2 := by
    zify [hAe.le, hBe.le]
    exact eqn
  obtain ⟨d,u,v,_,hu,hv⟩ := common_twist (by omega) hprod
  have hA : d*u^2+2 = a^n := by omega
  have hB : d*v^2+2 = b^n := by omega
  rw [heq, pow_mul] at hA hB
  have ha' := ha.trans_le (Nat.le_self_pow hk.ne' a)
  have hb' := hb.trans_le (Nat.le_self_pow hk.ne' b)
  obtain ⟨s, i, j, hs, hi, hj⟩ := two_pell_indices (d := (d : ℤ))
    (t := (a : ℤ) ^ k) (w := (b : ℤ) ^ k) (u := (u : ℤ)) (v := (v : ℤ))
    (by exact_mod_cast ha') (by exact_mod_cast hb') (by positivity) (by positivity)
    (by exact_mod_cast hA) (by exact_mod_cast hB)
  rw [← pow_mul] at hi hj
  have hsA := seed_sq_dvd hi
  have hsB := seed_sq_dvd hj
  obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
  have hpsq : p ∣ s ^ 2 := hps.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  exact ⟨p, hp, hp.dvd_of_dvd_pow (hpsq.trans hsA), hp.dvd_of_dvd_pow (hpsq.trans hsB)⟩

end PowerSquareCommonPrime

/-!
# A prime-power gap for squares of the form `(a^n - 2) * (b^n - 2)`

The square-distance argument uses a square root of `a^n * b^n`. This may
come from an even exponent or from a square product of the two bases.
-/

namespace PowerSquareGap

private theorem odd_prime_not_dvd_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p : ℤ) ∣ 4 := by
  intro h
  have h' : (p : ℤ) ∣ (2 : ℤ)^2 := by norm_num; exact h
  have h2 : p ∣ 2 := by exact_mod_cast Int.Prime.dvd_pow' hp h'
  exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)

/-- An odd prime power dividing `x² - 4` divides one of `x - 2`, `x + 2`. -/
theorem odd_prime_power_root {p e : ℕ} {x : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (p : ℤ)^e ∣ x^2 - 4) : (p : ℤ)^e ∣ x - 2 ∨ (p : ℤ)^e ∣ x + 2 := by
  have hm : (p : ℤ)^e ∣ (x - 2) * (x + 2) := by
    rw [show (x-2)*(x+2) = x^2-4 by ring]
    exact h
  have hp' := Nat.prime_iff_prime_int.mp hp
  by_cases hl : (p : ℤ) ∣ x - 2
  · have hr : ¬ (p : ℤ) ∣ x + 2 := by
      intro hr
      apply odd_prime_not_dvd_four hp hp2
      rw [show (4 : ℤ) = (x + 2) - (x - 2) by ring]
      exact dvd_sub hr hl
    exact Or.inl (hp'.pow_dvd_of_dvd_mul_right e hr hm)
  · exact Or.inr (hp'.pow_dvd_of_dvd_mul_left e hl hm)

/-- At the prime two one loses two powers when passing from `x² - 4`
to one of its linear factors. -/
theorem two_power_root {e : ℕ} {x : ℤ} (h : (2 : ℤ)^(e+4) ∣ x^2 - 4) :
    (2 : ℤ)^(e+2) ∣ x - 2 ∨ (2 : ℤ)^(e+2) ∣ x + 2 := by
  have h8 : (8 : ℤ) ∣ x^2 - 4 := by
    exact (show (8 : ℤ) = 2^3 by norm_num) ▸ pow_dvd_pow (2 : ℤ) (by omega : 3 ≤ e+4) |>.trans h
  have h2square : (2 : ℤ) ∣ x^2 := by
    simpa using dvd_add ((show (2 : ℤ) ∣ 8 by norm_num).trans h8) (show (2 : ℤ) ∣ 4 by norm_num)
  obtain ⟨y, hy⟩ := Int.Prime.dvd_pow' Nat.prime_two h2square
  have hyodd : ¬ (2 : ℤ) ∣ y := by
    have hhalf : (2 : ℤ) ∣ y^2 - 1 := by
      apply (mul_dvd_mul_iff_left (show (4 : ℤ) ≠ 0 by norm_num)).mp
      rw [show (4 : ℤ)*2 = 8 by norm_num, ← show x^2-4 = 4*(y^2-1) by rw [hy]; ring]
      exact h8
    intro hye
    have hu := dvd_sub (dvd_pow hye (by decide : 2 ≠ 0)) hhalf
    rw [show y^2-(y^2-1) = 1 by ring] at hu
    have ho : (2 : ℤ) ∣ 1 := hu
    norm_num at ho
  let z := y / 2
  have hz : x = 4*z + 2 := by
    have ho : y % 2 = 1 := by omega
    dsimp only [z]
    omega
  have hc : (2 : ℤ)^e ∣ z * (z+1) := by
    apply (mul_dvd_mul_iff_right (show (16 : ℤ) ≠ 0 by norm_num)).mp
    rw [← show (2 : ℤ)^(e+4) = 2^e * 16 by rw [pow_add]; norm_num]
    rw [← show x^2-4 = z*(z+1)*16 by rw [hz]; ring]
    exact h
  rw [pow_add, show (2 : ℤ)^2 = 4 by norm_num]
  by_cases hze : (2 : ℤ) ∣ z
  · have hzo : ¬ (2 : ℤ) ∣ z+1 := by omega
    have hzdiv := Int.prime_two.pow_dvd_of_dvd_mul_right e hzo hc
    left
    rw [show x-2 = z*4 by rw [hz]; ring]
    exact mul_dvd_mul_right hzdiv 4
  · have hzdiv := Int.prime_two.pow_dvd_of_dvd_mul_left e hze hc
    right
    rw [show x+2 = (z+1)*4 by rw [hz]; ring]
    exact mul_dvd_mul_right hzdiv 4

/-- A modular root forces a lower bound for `T/U` when `T² = U*V`. -/
theorem gap_of_modular_root {U V T x M : ℤ} (hM : 4 < M) (hMU : M ≤ U)
    (hUV : U < V) (hT : 0 ≤ T) (hx : 0 ≤ x) (hprod : T^2 = U*V)
    (hsq : (U-2)*(V-2) = x^2) (hdiv : M ∣ T)
    (hroot : M ∣ x-2 ∨ M ∣ x+2) : (M-3)*U < T := by
  have hU : 0 < U := by omega
  have hTU : U < T := by
    apply (sq_lt_sq₀ hU.le hT).mp
    rw [hprod, pow_two]
    exact mul_lt_mul_of_pos_left hUV hU
  have hsum : 0 < U + V - 2*T := by
    have he : U * (U + V - 2*T) = (T-U)^2 := by linear_combination -hprod
    rw [← mul_pos_iff_of_pos_left hU, he]
    exact pow_pos (sub_pos.mpr hTU) _
  have hsmall : x < T-2 := by
    apply (sq_lt_sq₀ hx (by omega)).mp
    nlinarith only [hsq, hprod, hsum]
  have hgap : x ≤ T-(M-2) := by
    rcases hroot with hg | hg
    · have hd : M ≤ T-(x-2) := Int.le_of_dvd (by omega) (dvd_sub hdiv hg)
      omega
    · have hd : M ≤ T-(x+2) := Int.le_of_dvd (by omega) (dvd_sub hdiv hg)
      omega
  by_contra! hclose
  have hcalc : U*(x^2-(T-(M-2))^2) =
      2*(T-U)*((M-3)*U-T)+(M-4)*(2*U-M)*U := by
    linear_combination (-U+2)*hprod - U*hsq
  have hpositive : 0 < U*(x^2-(T-(M-2))^2) := by
    rw [hcalc]
    have h₁ : 0 ≤ 2*(T-U)*((M-3)*U-T) := by positivity
    have h₂ : 0 < (M-4)*(2*U-M)*U := by
      exact mul_pos (mul_pos (by omega) (by omega)) hU
    exact add_pos_of_nonneg_of_pos h₁ h₂
  have hsle := (sq_le_sq₀ hx (hx.trans hgap)).mpr hgap
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hU.le (sub_nonpos.mpr hsle))) hpositive


/-- For a common prime power of both powered bases and their geometric mean,
the ratio `T/U` is strictly greater than the root modulus minus three. -/
theorem gap_of_prime_power {p e : ℕ} {U V T x : ℤ} (hp : p.Prime) (he : 4 ≤ e)
    (hU : 0 < U) (hUV : U < V) (hT : 0 ≤ T) (hx : 0 ≤ x) (hprod : T^2 = U*V)
    (hsq : (U-2)*(V-2) = x^2) (hdU : (p : ℤ)^e ∣ U)
    (hdV : (p : ℤ)^e ∣ V) (hdT : (p : ℤ)^e ∣ T) : ((if p = 2 then (2:ℤ)^(e-1) else (p:ℤ)^e) - 3)*U < T := by
  have hex : x^2-4 = U*V - (2*U+2*V) := by linear_combination -hsq
  have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  by_cases hp2 : p = 2
  · subst p
    have hpow : (2 : ℤ)^(e-1) ∣ 2^e := pow_dvd_pow _ (by omega)
    have hdV2 : (2 : ℤ) ∣ V := (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ e)).trans hdV
    have he2 : (2 : ℤ)^(e+1) ∣ x^2-4 := by
      rw [hex, pow_succ, mul_comm ((2 : ℤ)^e) 2]
      exact dvd_sub (by simpa [mul_comm] using mul_dvd_mul hdU hdV2)
        (dvd_add (mul_dvd_mul_left _ hdU) (mul_dvd_mul_left _ hdV))
    have hroot := two_power_root (e := e-3) (x := x) (by
      simpa only [show e-3+4 = e+1 by omega] using he2)
    have hroot' : (2 : ℤ)^(e-1) ∣ x-2 ∨ (2 : ℤ)^(e-1) ∣ x+2 := by
      simpa only [show e-3+2 = e-1 by omega] using hroot
    rw [if_pos rfl]
    apply gap_of_modular_root _ (Int.le_of_dvd hU (hpow.trans hdU)) hUV hT hx hprod hsq
      (hpow.trans hdT) hroot'
    have h8 : (2 : ℤ)^3 ≤ 2^(e-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at h8 ⊢
    omega
  · have hd : (p : ℤ)^e ∣ x^2-4 := by
      rw [hex]
      exact dvd_sub (dvd_mul_of_dvd_left hdU _) (dvd_add
        (dvd_mul_of_dvd_right hdU _) (dvd_mul_of_dvd_right hdV _))
    rw [if_neg hp2]
    apply gap_of_modular_root _ (Int.le_of_dvd hU hdU) hUV hT hx hprod hsq hdT
      (odd_prime_power_root hp hp2 hd)
    have h8 : (2 : ℤ)^3 ≤ (p : ℤ)^e :=
      (pow_le_pow_left₀ (by norm_num) hpz 3).trans (pow_le_pow_right₀ (by omega) (by omega))
    norm_num at h8 ⊢
    omega

private theorem gap_for_powers {a b n p s x : ℕ} {T : ℤ}
    (ha : 0 < a) (hab : a < b) (hp : p.Prime) (he : 4 ≤ s*n)
    (hdA : p^s ∣ a) (hdB : p^s ∣ b) (hT : 0 ≤ T)
    (hprod : T^2 = (a : ℤ)^n * (b : ℤ)^n)
    (hdT : (p : ℤ)^(s*n) ∣ T)
    (hsq : ((a : ℤ)^n-2)*((b : ℤ)^n-2) = (x : ℤ)^2) :
    ((if p = 2 then (2:ℤ)^((s*n)-1) else (p:ℤ)^(s*n))-3)*(a : ℤ)^n < T := by
  have ha' : (0 : ℤ) < a := by exact_mod_cast ha
  have hab' : (a : ℤ) < b := by exact_mod_cast hab
  have hn : n ≠ 0 := by rintro rfl; simp at he
  have powerDvd (z : ℕ) (hz : p^s ∣ z) : (p : ℤ)^(s*n) ∣ (z : ℤ)^n := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast hz) n
  exact gap_of_prime_power hp he (pow_pos ha' _) (pow_lt_pow_left₀ hab' ha'.le hn)
    hT (by positivity) hprod hsq (powerDvd a hdA) (powerDvd b hdB) hdT

/-- Quantitative separation for even exponents and a common prime power `p^s`. -/
theorem even_gap {a b k p s x : ℕ} (ha : 0 < a) (hab : a < b) (hp : p.Prime)
    (he : 4 ≤ s*(2*k)) (hdA : p^s ∣ a) (hdB : p^s ∣ b)
    (hsq : ((a : ℤ)^(2*k)-2)*((b : ℤ)^(2*k)-2) = (x : ℤ)^2) :
    ((if p = 2 then (2:ℤ)^((s*(2*k))-1) else (p:ℤ)^(s*(2*k)))-3)*(a : ℤ)^k < (b : ℤ)^k := by
  let A : ℤ := (a : ℤ)^k
  let B : ℤ := (b : ℤ)^k
  have hAp : 0 < A := pow_pos (by exact_mod_cast ha) _
  have hBp : 0 < B := pow_pos (by exact_mod_cast ha.trans hab) _
  have hprod : (A*B)^2 = (a : ℤ)^(2*k)*(b : ℤ)^(2*k) := by
    dsimp [A, B]
    simp only [← pow_mul, mul_pow, Nat.mul_comm 2 k]
  have hpow (z : ℕ) (hz : p^s ∣ z) : (p : ℤ)^(s*k) ∣ (z : ℤ)^k := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast hz) k
  have hd : (p : ℤ)^(s*(2*k)) ∣ A*B := by
    rw [show s*(2*k) = s*k+s*k by ring, pow_add]
    exact mul_dvd_mul (hpow a hdA) (hpow b hdB)
  have hg := gap_for_powers ha hab hp he hdA hdB (mul_nonneg hAp.le hBp.le) hprod hd hsq
  rw [show (a : ℤ)^(2*k) = A^2 by dsimp [A]; rw [← pow_mul, Nat.mul_comm]] at hg
  change ((if p = 2 then (2:ℤ)^((s*(2*k))-1) else (p:ℤ)^(s*(2*k)))-3)*A < B
  apply (mul_lt_mul_iff_left₀ hAp).mp
  simpa only [pow_two, ← mul_assoc, mul_comm A B] using hg

/-- The same gap applies at any exponent if `a*b` is already a square. -/
theorem square_base_gap {a b c n p s x : ℕ} (ha : 0 < a) (hab : a < b) (hp : p.Prime)
    (he : 4 ≤ s*n) (hdA : p^s ∣ a) (hdB : p^s ∣ b) (hc : a*b = c^2)
    (hsq : ((a : ℤ)^n-2)*((b : ℤ)^n-2) = (x : ℤ)^2) :
    ((if p = 2 then (2:ℤ)^((s*n)-1) else (p:ℤ)^(s*n))-3)*(a : ℤ)^n < (c : ℤ)^n := by
  have hcn : (p^s)^2 ∣ c^2 := by
    rw [← hc, pow_two]
    exact mul_dvd_mul hdA hdB
  have hcd := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hcn
  have hc' : (a : ℤ)*(b : ℤ) = (c : ℤ)^2 := by exact_mod_cast hc
  have hprod : ((c : ℤ)^n)^2 = (a : ℤ)^n*(b : ℤ)^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← hc', mul_pow]
  have hdT : (p : ℤ)^(s*n) ∣ (c : ℤ)^n := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (by exact_mod_cast hcd) n
  exact gap_for_powers ha hab hp he hdA hdB (by positivity) hprod hdT hsq

/-- At a fixed exponent the smallest guaranteed modulus occurs at the prime two. -/
theorem two_pow_le_modulus {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (2 : ℤ)^(e-1) ≤ (if p = 2 then (2:ℤ)^(e-1) else (p:ℤ)^e) := by
  by_cases h : p = 2
  · simp [h]
  · rw [if_neg h]
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Nat.sub_le e 1)).trans
      (pow_le_pow_left₀ (by norm_num) h2 e)

private theorem three_pow_le_even_two_pow (m : ℕ) :
    (3 : ℤ)^(m+4) ≤ (2 : ℤ)^(2*m+7)-3 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpos : 0 ≤ (2 : ℤ)^(2*m+7) := by positivity
    calc
      (3 : ℤ)^(m.succ+4) = (3 : ℤ)^(m+4)*3 := by
        rw [show m.succ+4 = (m+4)+1 by omega, pow_succ]
      _ ≤ (2 : ℤ)^(2*m+7)*4-3 := by linarith only [ih, hpos]
      _ = (2 : ℤ)^(2*m.succ+7)-3 := by
        rw [show 2*m.succ+7 = (2*m+7)+2 by omega, pow_add (2 : ℤ) (2*m+7) 2]
        norm_num

/-- A putative square with even exponent at least eight and a common prime
divisor of the bases forces `b > 3*a`. -/
theorem three_mul_lt_of_even_square_of_prime_dvd {a b n p x : ℕ}
    (ha : 0 < a) (hab : a < b) (hn : 6 < n) (he : Even n)
    (hp : p.Prime) (hpa : p ∣ a) (hpb : p ∣ b)
    (hsq : ((a : ℤ)^n-2)*((b : ℤ)^n-2) = (x : ℤ)^2) : 3*a < b := by
  obtain ⟨k, hk⟩ := he
  have hn' : n = 2*k := by omega
  clear hk
  subst n
  have h4 : 4 ≤ k := by omega
  have hcoef : (3 : ℤ)^k ≤ (if p = 2 then (2:ℤ)^((2*k)-1) else (p:ℤ)^(2*k))-3 := by
    refine le_trans ?_ (sub_le_sub_right (two_pow_le_modulus hp (2*k)) 3)
    simpa only [show k-4+4 = k by omega, show 2*(k-4)+7 = 2*k-1 by omega] using
      three_pow_le_even_two_pow (k-4)
  have hg : ((if p = 2 then (2:ℤ)^((2*k)-1) else (p:ℤ)^(2*k))-3)*(a : ℤ)^k < (b : ℤ)^k := by
    simpa using even_gap (s := 1) ha hab hp (by omega) (by simpa using hpa) (by simpa using hpb) hsq
  have hz := (mul_le_mul_of_nonneg_right hcoef (by positivity : 0 ≤ (a : ℤ)^k)).trans_lt hg
  rw [← mul_pow] at hz
  exact_mod_cast lt_of_pow_lt_pow_left₀ k (by positivity : (0 : ℤ) ≤ b) hz

end PowerSquareGap

/-! Square products of the bases can occur at odd exponents. Their common
squarefree factor, or the Pell obstruction when both bases are squares,
supplies a common prime in every putative solution. -/

namespace PowerSquareProduct

theorem exists_common_prime {a b n x : ℕ} (ha : 2 < a) (hab : a < b) (hn : 6 < n)
    (hs : IsSquare (a*b))
    (eqn : ((a : ℤ)^n-2)*((b : ℤ)^n-2)=(x : ℤ)^2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ∣ b := by
  obtain ⟨c,hc⟩ := hs
  obtain ⟨d,u,v,_,hua,hvb⟩ :=
    PowerSquareCommonPrime.common_twist (by omega : 0 < a) (show a*b=c^2 by simpa [pow_two] using hc)
  by_cases hd : d = 1
  · subst d
    simp only [one_mul] at hua hvb
    have hu : 2 ≤ u := by
      by_contra! h
      interval_cases u <;> norm_num at hua <;> omega
    have hv : 2 ≤ v := by
      by_contra! h
      interval_cases v <;> norm_num at hvb <;> omega
    have hu' : 2 < u^n := calc
      2 < 2^2 := by decide
      _ ≤ u^2 := Nat.pow_le_pow_left hu 2
      _ ≤ u^n := Nat.pow_le_pow_right (by omega) (by omega)
    have hv' : 2 < v^n := calc
      2 < 2^2 := by decide
      _ ≤ v^2 := Nat.pow_le_pow_left hv 2
      _ ≤ v^n := Nat.pow_le_pow_right (by omega) (by omega)
    have castA : (a : ℤ)^n = ((u^n : ℕ) : ℤ)^2 := by
      rw [← hua]; push_cast; rw [←pow_mul, ←pow_mul, Nat.mul_comm]
    have castB : (b : ℤ)^n = ((v^n : ℕ) : ℤ)^2 := by
      rw [← hvb]; push_cast; rw [←pow_mul, ←pow_mul, Nat.mul_comm]
    rw [castA,castB] at eqn
    obtain ⟨p,hp,hpu,hpv⟩ := PowerSquareCommonPrime.exists_prime_of_even_square
      hu' hv' (by decide : 0 < 2) (by decide : Even 2) eqn
    exact ⟨p,hp,hua ▸ dvd_pow (hp.dvd_of_dvd_pow hpu) (by decide : 2 ≠ 0),
      hvb ▸ dvd_pow (hp.dvd_of_dvd_pow hpv) (by decide : 2 ≠ 0)⟩
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
    exact ⟨p,hp,hua ▸ hpd.trans (dvd_mul_right _ _),hvb ▸ hpd.trans (dvd_mul_right _ _)⟩

private theorem three_pow_le {n : ℕ} (hn : 7 ≤ n) :
    (3:ℤ)^n ≤ (2^(n-1)-3)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h6 : 7+k-1 = 6+k := by omega
    have h7 : 7+(k+1)-1 = (6+k)+1 := by omega
    rw [h6] at ih
    rw [h7, show 7+(k+1) = (7+k)+1 by omega, pow_succ (3:ℤ) (7+k), pow_succ (2:ℤ) (6+k)]
    have ht : (2:ℤ)^6 ≤ 2^(6+k) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at ht
    nlinarith only [ih,ht,sq_nonneg ((2:ℤ)^(6+k))]

/-- When the product of the bases has square root c, the prime-power gap
implies a uniform factor of three between the original bases. -/
theorem triple_lt_of_root_gap {a b c n : ℕ} {M : ℤ} (ha : 0 < a) (hn : 7 ≤ n)
    (hc : a*b = c^2) (hm : (2:ℤ)^(n-1) ≤ M)
    (hgap : (M-3)*(a:ℤ)^n < (c:ℤ)^n) : 3*a < b := by
  have hm0 : (3:ℤ) ≤ 2^(n-1) := calc
    (3:ℤ) ≤ (2:ℤ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show (2:ℕ) ≤ n-1 by omega)
  have h3 : (3:ℤ)^n ≤ (M-3)^2 :=
    (three_pow_le hn).trans ((sq_le_sq₀ (by omega) (by omega)).mpr (by omega))
  have hA : (0:ℤ) < (a:ℤ)^n := by positivity
  have hM : 0 ≤ M-3 := by omega
  have hsq := (sq_lt_sq₀ (mul_nonneg hM hA.le) (by positivity)).mpr hgap
  have hc' : (c:ℤ)^2 = (a:ℤ)*b := by exact_mod_cast hc.symm
  have hcpow : ((c:ℤ)^n)^2 = (a:ℤ)^n * (b:ℤ)^n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, hc', mul_pow]
  rw [mul_pow, hcpow] at hsq
  by_contra! hbad
  have hb : (b:ℤ)^n ≤ ((3:ℤ)*a)^n := by exact_mod_cast Nat.pow_le_pow_left hbad n
  rw [mul_pow] at hb
  have hleft := mul_le_mul_of_nonneg_right h3 (sq_nonneg ((a:ℤ)^n))
  have hright := mul_le_mul_of_nonneg_left hb hA.le
  nlinarith only [hleft,hright,hsq]

end PowerSquareProduct

namespace PowerSquareProduct

theorem powered_product_square {a b n : ℕ} (h : Even n ∨ IsSquare (a*b)) :
    ∃ t : ℕ, a^n*b^n = t^2 := by
  rcases h with ⟨k,hk⟩ | ⟨c,hc⟩
  · refine ⟨(a*b)^k, ?_⟩
    rw [← mul_pow, ← pow_mul, hk, Nat.mul_two]
  · refine ⟨c^n, ?_⟩
    rw [← mul_pow, hc, ← pow_two, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- A square product of the powered bases allows us to compare squares
on both sides of the gap at their integer geometric mean. -/
theorem squared_prime_power_gap {a b n x p s : ℕ} (ha : 0 < a) (hab : a < b)
    (hn : 6 < n) (hp : p.Prime) (hs : 0 < s) (hpa : p^s ∣ a) (hpb : p^s ∣ b)
    (hroot : Even n ∨ IsSquare (a*b))
    (eqn : ((a : ℤ)^n-2)*((b : ℤ)^n-2)=(x : ℤ)^2) :
    (((if p = 2 then (2:ℤ)^((s*n)-1) else (p:ℤ)^(s*n))-3)^2)*(a:ℤ)^n < (b:ℤ)^n := by
  obtain ⟨t,ht⟩ := powered_product_square hroot
  have he : 4 ≤ s*n := calc
    4 ≤ n := by omega
    _ = 1*n := (one_mul n).symm
    _ ≤ s*n := Nat.mul_le_mul_right _ hs
  have hpnA : p^(s*n) ∣ a^n := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hpa n
  have hpnB : p^(s*n) ∣ b^n := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hpb n
  have hdT : p^(s*n) ∣ t := by
    apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    rw [← ht, pow_two]
    exact mul_dvd_mul hpnA hpnB
  have ht' : (t:ℤ)^2 = (a:ℤ)^n*(b:ℤ)^n := by exact_mod_cast ht.symm
  have hA : (0:ℤ) < (a:ℤ)^n := by positivity
  have hab' : (a:ℤ)^n < (b:ℤ)^n := by exact_mod_cast Nat.pow_lt_pow_left hab (by omega : n ≠ 0)
  have h := PowerSquareGap.gap_of_prime_power hp he hA hab' (by positivity) (by positivity)
    ht' eqn (by exact_mod_cast hpnA) (by exact_mod_cast hpnB) (by exact_mod_cast hdT)
  have hm := PowerSquareGap.two_pow_le_modulus hp (s*n)
  have h3 : (3:ℤ) ≤ 2^(s*n-1) := calc
    (3:ℤ) ≤ (2:ℤ)^2 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (show (2:ℕ) ≤ s*n-1 by omega)
  have h0 : 0 ≤ (if p = 2 then (2:ℤ)^((s*n)-1) else (p:ℤ)^(s*n))-3 := by omega
  have hsq := (sq_lt_sq₀ (mul_nonneg h0 hA.le) (by positivity)).mpr h
  rw [mul_pow, ht', pow_two ((a:ℤ)^n)] at hsq
  apply lt_of_mul_lt_mul_right _ hA.le
  nlinarith only [hsq]

end PowerSquareProduct

/-!
# A size bound for common prime powers of the two bases

Write `a = P*u`, `b = P*v`, and `S = P^n`. The modular root lemmas from
`PowerSquareGap` give a signed root `z = ±x` with `k*z = S*y + 2*k`, where
`k = 1` at odd primes and `k = 2` at two. Expanding the equation forces a
small positive multiple of `S`. The strict bound on the multiple follows
from the difference of the powered bases, so it applies at odd exponents
with nonsquare `a*b` as well.
-/

namespace PowerSquareScale

private theorem signed_root {M x : ℤ} (h : M ∣ x - 2 ∨ M ∣ x + 2) :
    ∃ z y : ℤ, z^2 = x^2 ∧ z - 2 = M*y := by
  rcases h with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact ⟨x, y, rfl, hy⟩
  · exact ⟨-x, -y, by ring, by linear_combination -hy⟩

private theorem scaled_root {S A B k z y : ℤ} (hS : 4 ≤ S)
    (hA : 0 < A) (hAB : A < B) (hk : 0 < k)
    (hz : z^2 = (S*A-2)*(S*B-2)) (hr : k*z = S*y+2*k) :
    S*(k^2*A*B-y^2) = 2*k*(k*(A+B)+2*y) ∧
      0 < k*(A+B)+2*y ∧ k*(A+B)+2*y < 2*k*(A+B) := by
  have hS' : 0 < S := by omega
  have hT : 0 ≤ S*(A+B)-4 := by
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ A+B by omega) hS'.le
    linarith only [hS, h]
  have hd : 0 < (S*(B-A))^2 := sq_pos_of_pos (mul_pos hS' (sub_pos.mpr hAB))
  have hsq : (2*z)^2 < (S*(A+B)-4)^2 := by
    nlinarith only [hz, hd]
  have hnear : |2*z| < S*(A+B)-4 :=
    (sq_lt_sq₀ (abs_nonneg _) hT).mp (by simpa only [sq_abs] using hsq)
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hnear
  have hL : S*(k*(A+B)+2*y) = k*(S*(A+B)+2*z-4) := by
    linear_combination -2*hr
  have hpos : 0 < k*(A+B)+2*y := by
    apply (mul_pos_iff_of_pos_left hS').mp
    rw [hL]
    exact mul_pos hk (by linarith only [hlo])
  have hlt : k*(A+B)+2*y < 2*k*(A+B) := by
    apply (mul_lt_mul_iff_right₀ hS').mp
    rw [hL, show S*(2*k*(A+B)) = k*(2*(S*(A+B))) by ring]
    exact mul_lt_mul_of_pos_left (by linarith only [hhi]) hk
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hS'.ne'), hpos, hlt⟩
  linear_combination -k^2*hz + (k*z+S*y+2*k)*hr

private theorem scale_bound {p e : ℕ} {A B x : ℤ} (hp : p.Prime) (he : 4 ≤ e)
    (hA : 0 < A) (hAB : A < B)
    (hsq : ((p : ℤ)^e*A-2)*((p : ℤ)^e*B-2) = x^2) :
    (p : ℤ)^e < (if p = 2 then 16 else 2)*(A+B) := by
  let S : ℤ := (p : ℤ)^e
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hS : 4 ≤ S := by
    calc
      (4 : ℤ) = 2^2 := by norm_num
      _ ≤ (p : ℤ)^2 := pow_le_pow_left₀ (by norm_num) hp' _
      _ ≤ S := pow_le_pow_right₀ (by omega) (by omega)
  have hex : x^2-4 = S*(S*A*B-2*(A+B)) := by
    change (S*A-2)*(S*B-2) = x^2 at hsq
    linear_combination -hsq
  have hdiv : S ∣ x^2-4 := ⟨_, hex⟩
  by_cases hp2 : p = 2
  · subst p
    let M : ℤ := 2^(e-1)
    have hSM : S = 2*M := by
      dsimp [S, M]
      rw [show e = (e-1)+1 by omega, pow_succ, mul_comm]
      congr 1
    have htwo : (2 : ℤ)^(e+1) ∣ x^2-4 := by
      rw [hex, pow_succ, ← show S = (2 : ℤ)^e by rfl]
      refine ⟨M*A*B-(A+B), ?_⟩
      rw [hSM]
      ring
    have hroot : M ∣ x-2 ∨ M ∣ x+2 := by
      simpa only [M, show e-3+4 = e+1 by omega, show e-3+2 = e-1 by omega] using
        (PowerSquareGap.two_power_root (e := e-3) (x := x)
          (by rwa [show e-3+4 = e+1 by omega]))
    obtain ⟨z, y, hz, hy⟩ := signed_root hroot
    have hr : 2*z = S*y+2*2 := by
      rw [hSM]
      linear_combination 2*hy
    obtain ⟨hc, hlo, hhi⟩ := scaled_root hS hA hAB (by norm_num) (hz.trans hsq.symm) hr
    have hd : S ∣ 8*(A+B+y) := ⟨4*A*B-y^2, by linear_combination -hc⟩
    have hlo' : 0 < 8*(A+B+y) := by linarith only [hlo]
    exact (Int.le_of_dvd hlo' hd).trans_lt (by
      change 8*(A+B+y) < 16*(A+B)
      linarith only [hhi])
  · obtain ⟨z, y, hz, hy⟩ := signed_root (PowerSquareGap.odd_prime_power_root hp hp2 hdiv)
    have hr : 1*z = S*y+2*1 := by linear_combination hy
    obtain ⟨hc, hlo, hhi⟩ := scaled_root hS hA hAB (by norm_num) (hz.trans hsq.symm) hr
    have hd : (p : ℤ)^e ∣ 2*(A+B+2*y) := ⟨A*B-y^2, by linear_combination -hc⟩
    have hp2' : ¬ (p : ℤ) ∣ 2 := by
      intro h
      have h' : p ∣ 2 := by exact_mod_cast h
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h' |>.resolve_left hp.ne_one)
    have hd' := (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left e hp2' hd
    have hlo' : 0 < A+B+2*y := by simpa using hlo
    simpa [hp2] using (Int.le_of_dvd hlo' hd').trans_lt (show A+B+2*y < 2*(A+B) by
      simpa using hhi)

/-- The `n`-th power of `P²` is bounded by `16*(a^n+b^n)` at two and
`2*(a^n+b^n)` at an odd prime, for any common prime power `P = p^s`. -/
theorem common_prime_power_pow_lt {a b n p s x : ℕ} (ha : 0 < a) (hab : a < b)
    (hp : p.Prime) (he : 4 ≤ s*n) (hdA : p^s ∣ a) (hdB : p^s ∣ b)
    (hsq : ((a : ℤ)^n-2)*((b : ℤ)^n-2) = (x : ℤ)^2) :
    ((p^s)^2)^n < (if p = 2 then 16 else 2)*(a^n+b^n) := by
  obtain ⟨u, rfl⟩ := hdA
  obtain ⟨v, rfl⟩ := hdB
  have hn : n ≠ 0 := by rintro rfl; simp at he
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hS : (0 : ℤ) < (p : ℤ)^(s*n) := pow_pos hp' _
  have hu : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at ha
  have huv : u < v := lt_of_mul_lt_mul_left hab (Nat.zero_le _)
  push_cast at hsq
  rw [mul_pow, mul_pow, ← pow_mul] at hsq
  have h := scale_bound hp he (pow_pos (by exact_mod_cast hu) n)
    (pow_lt_pow_left₀ (by exact_mod_cast huv) (by positivity) hn) hsq
  have h' := mul_lt_mul_of_pos_left h hS
  have hc : ((if p = 2 then 16 else 2 : ℕ) : ℤ) = (if p = 2 then 16 else 2) := by
    split <;> simp_all
  have hLhs : (((p : ℤ)^s)^2)^n = ((p : ℤ)^(s*n))*((p : ℤ)^(s*n)) := by
    calc
      _ = (((p : ℤ)^s)^n)^2 := by
        rw [← pow_mul ((p : ℤ)^s) 2 n, ← pow_mul ((p : ℤ)^s) n 2, Nat.mul_comm 2 n]
      _ = _ := by rw [← pow_mul (p : ℤ) s n, pow_two]
  apply Int.ofNat_lt.mp
  simp only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, hc]
  rw [hLhs, mul_pow, mul_pow, ← pow_mul]
  simpa only [mul_add, mul_left_comm] using h'

/-- With exponent at least five, any common prime power `P` satisfies `P² < 2*b`. -/
theorem common_prime_power_sq_lt_two_mul {a b n p s x : ℕ}
    (ha : 0 < a) (hab : a < b) (hp : p.Prime) (hs : 0 < s) (hn : 5 ≤ n)
    (hdA : p^s ∣ a) (hdB : p^s ∣ b)
    (hsq : ((a : ℤ)^n-2)*((b : ℤ)^n-2) = (x : ℤ)^2) : (p^s)^2 < 2*b := by
  have hn' : n ≠ 0 := by omega
  have he : 4 ≤ s*n := by
    calc
      4 ≤ n := by omega
      _ = 1*n := (one_mul n).symm
      _ ≤ s*n := Nat.mul_le_mul_right _ (by omega)
  have h := common_prime_power_pow_lt ha hab hp he hdA hdB hsq
  have hC : (if p = 2 then 16 else 2 : ℕ) ≤ 16 := by split <;> decide
  have h32 : (32 : ℕ) ≤ 2^n := by
    rw [show (32 : ℕ) = 2^5 by decide]
    exact pow_le_pow_right₀ (by decide) hn
  have hAB := pow_lt_pow_left₀ hab (Nat.zero_le _) hn'
  apply (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) hn').mp
  calc
    ((p^s)^2)^n < (if p = 2 then 16 else 2)*(a^n+b^n) := h
    _ ≤ 16*(a^n+b^n) := Nat.mul_le_mul_right _ hC
    _ < 32*b^n := by omega
    _ ≤ (2*b)^n := by rw [mul_pow]; exact Nat.mul_le_mul_right _ h32

end PowerSquareScale

namespace OMA.R_arxiv_1801_04770_R1_H2_R1_H3_R1

private theorem matching_residues {a b n : ℕ} (ha : 2 < a) (hab : a < b)
    (hsum : (a+b)%2=0)
    (hguard : ¬ (a%2=1 ∧ b%2=1 ∧ Odd n ∧ (a-2)*(b-2)%8 ≠ 1)) :
    Odd n → Odd a → a%8=b%8 := by
  intro hn hoa
  have hodd := Nat.odd_iff.mp hoa
  have hb : b%2=1 := by omega
  have h : (a-2)*(b-2)%8 = 1 := by
    by_contra hh
    exact hguard ⟨hodd,hb,hn,hh⟩
  have units (u v : ℕ) (hu : u < 8) (hv : v < 8) (h : u*v%8=1) : u=v := by
    interval_cases u <;> interval_cases v <;> norm_num at *
  rw [Nat.mul_mod] at h
  have heq := units _ _ (Nat.mod_lt _ (by decide : 0 < 8)) (Nat.mod_lt _ (by decide : 0 < 8)) h
  omega

/-- Square product of the powered bases: the bases have a common prime,
are separated by a factor greater than three, and obey both prime-power bounds. -/
def H1 : Prop :=
  ∀ a b n x : ℕ, 2 < a → 3*a < b → 6 < n →
    (Even n ∨ IsSquare (a*b)) → ¬ a.Coprime b →
    (Odd n ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd ((a^n-2).factorization q) ∧
      Odd ((b^n-2).factorization q)) →
    (a+b)%2=0 → (Odd n → Odd a → a%8=b%8) →
    (∀ p s : ℕ, p.Prime → 0 < s → p^s ∣ a → p^s ∣ b →
      ((p^s)^2)^n < (if p=2 then 16 else 2)*(a^n+b^n) ∧
      ((if p=2 then (2:ℤ)^(s*n-1) else (p:ℤ)^(s*n))-3)^2*(a:ℤ)^n < (b:ℤ)^n) →
    ((a:ℤ)^n-2)*((b:ℤ)^n-2) ≠ (x:ℤ)^2

/-- With odd exponent and nonsquare product of bases the common prime-power
size bound still holds, without assuming an integral geometric mean. -/
def H2 : Prop :=
  ∀ a b n x : ℕ, 2 < a → a < b → 6 < n → Odd n → ¬ IsSquare (a*b) →
    (a+b)%2=0 → (Odd a → a%8=b%8) →
    (∀ p s : ℕ, p.Prime → 0 < s → p^s ∣ a → p^s ∣ b →
      ((p^s)^2)^n < (if p=2 then 16 else 2)*(a^n+b^n)) →
    ((a:ℤ)^n-2)*((b:ℤ)^n-2) ≠ (x:ℤ)^2

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R1_H2_R1.H3 := by
  intro h1 h2 a b n x ha hab hn salt par guard eqn
  have ha0 : 0 < a := by omega
  have residues := matching_residues ha hab par guard
  have size (p s : ℕ) (hp : p.Prime) (hs : 0 < s) (hpa : p^s ∣ a) (hpb : p^s ∣ b) :
      ((p^s)^2)^n < (if p=2 then 16 else 2)*(a^n+b^n) := by
    have he : 4 ≤ s*n := calc
      4 ≤ n := by omega
      _ = 1*n := (one_mul n).symm
      _ ≤ s*n := Nat.mul_le_mul_right _ hs
    exact PowerSquareScale.common_prime_power_pow_lt ha0 hab hp he hpa hpb eqn
  by_cases hroot : Even n ∨ IsSquare (a*b)
  · have hprime : ∃ p : ℕ, p.Prime ∧ p∣a ∧ p∣b := by
      rcases hroot with he | hs
      · exact PowerSquareCommonPrime.exists_prime_of_even_square ha (ha.trans hab) (by omega) he eqn
      · exact PowerSquareProduct.exists_common_prime ha hab hn hs eqn
    have hsep : 3*a < b := by
      obtain ⟨p,hp,hpa,hpb⟩ := hprime
      rcases hroot with he | ⟨c,hc⟩
      · exact PowerSquareGap.three_mul_lt_of_even_square_of_prime_dvd ha0 hab hn he hp hpa hpb eqn
      · have hc' : a*b=c^2 := by simpa [pow_two] using hc
        have gap := PowerSquareGap.square_base_gap (s := 1) ha0 hab hp
          (by simpa using (show 4 ≤ n by omega)) (by simpa using hpa) (by simpa using hpb) hc' eqn
        simp only [one_mul] at gap
        exact PowerSquareProduct.triple_lt_of_root_gap ha0 hn hc' (PowerSquareGap.two_pow_le_modulus hp n) gap
    apply h1 a b n x ha hsep hn hroot (Nat.Prime.not_coprime_iff_dvd.mpr hprime) salt par residues _ eqn
    intro p s hp hs hpa hpb
    exact ⟨size p s hp hs hpa hpb, PowerSquareProduct.squared_prime_power_gap ha0 hab hn hp hs hpa hpb hroot eqn⟩
  · obtain he | ho := Nat.even_or_odd n
    · exact hroot (Or.inl he)
    exact h2 a b n x ha hab hn ho (fun hs => hroot (Or.inr hs)) par (residues ho) size eqn

end OMA.R_arxiv_1801_04770_R1_H2_R1_H3_R1
