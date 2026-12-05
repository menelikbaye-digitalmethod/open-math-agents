import OMAReductions.R_OeisA63880_unique_primitive_108_R1_H1_R1

-- Step OeisA63880.unique_primitive_108.R1.H1.R1.H2: hypothesis H2 of reduction
-- OeisA63880.unique_primitive_108.R1.H1.R1 (one even and one odd exponent).
/-!
No solution of s(2^a) s(q^b) s(r^c) = 2 (2^a+1)(q^b+1)(r^c+1) with distinct primes q, r >= 5,
a >= 2, b even >= 2 and c odd >= 3, where s is the sum of divisors.

Write M = s(2^a) = 2^(a+1) - 1, Q = q^b, r^c + 1 = (r+1) N and r N - 1 = (r-1) E, so that
s(r^c) = (r+1) E and (q-1) s(Q) = q Q - 1.
* Modulo 8: M s(Q) E = 2 (2^a+1)(Q+1) N. Here M = -1, s(Q) and N are odd, Q = 1 and
  E = (c+1)/2 modulo 8, so s(Q) (c+1)/2 = 4 modulo 8 and c >= 7. Hence
  N >= L := r^6 - r^5 + r^4 - r^3 + r^2 - r + 1.
* The equation becomes (*) M (q Q - 1)(r N - 1) = (M+3)(q-1)(r-1)(Q+1) N. With
  D = (M+3)(q+r-1) - 3qr, X = D N - q M and Y = D (Q+1) - (q+1) r M one has
  (Q+1) X = M (q+1)(r N - 1), N Y = M (q Q - 1) and X Y = M (M+3)(q^2-1)(r-1),
  so X, Y, D >= 1 and N <= X + q M.
* q < r: (*) gives M <= 3q, and N <= X Y + q M < L.
* r < q: (*) gives M <= 3r - 3; M is odd and M + 1 is a power of 2, so M <= 3r - 6, and
  D = M r - (3r-3-M)(q-1) >= 1 gives q <= r (r-2).
  If b = 2 then Y = (q-1) W with N W = M (q^2+q+1), so N <= M (q^2+q+1) < L.
  If b >= 4 then Y >= Q + 1 - (q+1) r M >= q^2 - 1, so X <= M (M+3)(r-1) and
  N <= M (M+3)(r-1) + q M < L.
-/

open OeisA63880
open scoped ArithmeticFunction.sigma

namespace OeisA63880EvenOdd

theorem oddpow8 {r v m : ℤ} (hv : r = 2*v+1) (hm : v*(v+1) = 2*m) (l : ℕ) :
    ∃ N n w : ℤ, r^(2*l+1) + 1 = (r+1)*N ∧ N = 2*n+1 ∧ r*N - 1 = (r-1)*(8*w + l + 1) := by
  have hr2 : r^2 = 8*m+1 := by rw [hv]; linear_combination 4*hm
  induction l with
  | zero => exact ⟨1, 0, 0, by ring, by ring, by simp⟩
  | succ l ih =>
    obtain ⟨N, n, w, h1, h2, h3⟩ := ih
    refine ⟨r^2*N - (r-1), (8*m+1)*n + 4*m - v, m*(8*w+l+1) + w, ?_, ?_, ?_⟩
    · linear_combination r^2 * h1
    · linear_combination r^2 * h2 + (2*n+1) * hr2 - hv
    · push_cast
      linear_combination r^2 * h3 + (r-1)*(8*w+l+1) * hr2

theorem evenpow8 {q u m : ℤ} (hu : q = 2*u+1) (hm : u*(u+1) = 2*m) (k : ℕ) :
    ∃ x y : ℤ, q*q^(2*k) - 1 = (q-1)*(2*x+1) ∧ q^(2*k) = 8*y + 1 := by
  have hq2 : q^2 = 8*m+1 := by rw [hu]; linear_combination 4*hm
  induction k with
  | zero => exact ⟨0, 0, by ring, by ring⟩
  | succ k ih =>
    obtain ⟨x, y, h1, h2⟩ := ih
    refine ⟨8*m*x + 4*m + x + u + 1, 8*m*y + m + y, ?_, ?_⟩
    · linear_combination q^2 * h1 + (q-1)*(2*x+1) * hq2 + (q-1) * hu
    · linear_combination q^2 * h2 + (8*y+1) * hq2

theorem nlow {q N P : ℤ} {n m : ℕ} (hq : 1 ≤ q) (h : q^n + 1 = (q+1)*N) (hm : m ≤ n)
    (hP : (q+1)*P = q^m + 1) : P ≤ N := by
  have hpow : q^m ≤ q^n := pow_le_pow_right₀ hq hm
  exact le_of_mul_le_mul_left (by linarith : (q+1)*P ≤ (q+1)*N) (by linarith)

theorem lge3 {l : ℕ} {s S E A A' Q N x w y n : ℤ} (hs : s = 8*A' - 1) (hA : A = 4*A')
    (hS : S = 2*x+1) (hE : E = 8*w + l + 1) (hQ : Q = 8*y+1) (hN : N = 2*n+1)
    (e : s*S*E = 2*((A+1)*(Q+1)*N)) : 3 ≤ l := by
  subst hs hA hS hE hQ hN
  obtain ⟨z, key⟩ : ∃ z : ℤ, (2*x+1)*((l:ℤ)+1) = 8*z + 4 :=
    ⟨A'*(2*x+1)*(8*w+l+1) - w*(2*x+1) - (n*(16*A'*y+4*A'+4*y+1) + 8*A'*y + 2*A' + 2*y) - 1,
      by linear_combination (-1 : ℤ) * e⟩
  by_contra h
  have h' : (l:ℤ) = 0 ∨ (l:ℤ) = 1 ∨ (l:ℤ) = 2 := by omega
  rcases h' with h' | h' | h' <;> rw [h'] at key <;> omega

theorem starE {r s S S' A Q R N E : ℤ} (hr : 5 ≤ r) (S2 : S'*r+1 = S' + r*R)
    (h1' : R + 1 = (r+1)*N) (h3 : r*N - 1 = (r-1)*E)
    (eqn : s*S*S' = 2*((A+1)*(Q+1)*(R+1))) : s*S*E = 2*((A+1)*(Q+1)*N) := by
  have hS' : (r-1)*S' = (r+1)*(r*N-1) := by linear_combination S2 + r*h1'
  have key : ((r-1)*(r+1)) * (s*S*E) = ((r-1)*(r+1)) * (2*((A+1)*(Q+1)*N)) := by
    linear_combination (r-1)*eqn - s*S*hS' - s*S*(r+1)*h3 + 2*(r-1)*(A+1)*(Q+1)*h1'
  exact mul_left_cancel₀ (mul_pos (by linarith) (by linarith)).ne' key

theorem star {q r s S S' A Q R N : ℤ} (hr : 5 ≤ r)
    (S0 : s*2+1 = s + 2*A) (S1 : S*q+1 = S + q*Q) (S2 : S'*r+1 = S' + r*R)
    (h1' : R + 1 = (r+1)*N) (eqn : s*S*S' = 2*((A+1)*(Q+1)*(R+1))) :
    s*(q*Q-1)*(r*N-1) = (s+3)*(q-1)*(r-1)*(Q+1)*N := by
  have hS : (q-1)*S = q*Q - 1 := by linear_combination S1
  have hS' : (r-1)*S' = (r+1)*(r*N-1) := by linear_combination S2 + r*h1'
  have eqn' : s*S*S' = (s+3)*(Q+1)*(R+1) := by linear_combination eqn - (Q+1)*(R+1)*S0
  have key : (r+1) * (s*(q*Q-1)*(r*N-1)) = (r+1) * ((s+3)*(q-1)*(r-1)*(Q+1)*N) := by
    linear_combination (q-1)*(r-1)*eqn' + (q-1)*(r-1)*(s+3)*(Q+1)*h1' - s*(q-1)*S*hS'
      - s*(r+1)*(r*N-1)*hS
  exact mul_left_cancel₀ (by linarith : (0:ℤ) < r + 1).ne' key

theorem polyL {r : ℤ} (hr : 5 ≤ r) : 3*r ≤ r^6 - r^5 + r^4 - r^3 + r^2 - r + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 5 := ⟨r - 5, by ring⟩
  have hx : 0 ≤ x := by linarith
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]

theorem polyA {r : ℤ} (hr : 6 ≤ r) :
    (3*r-3)*(3*r)*(r^2-2*r)*(r-1) + (r-1)*(3*r-3) < r^6 - r^5 + r^4 - r^3 + r^2 - r + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 6 := ⟨r - 6, by ring⟩
  have hx : 0 ≤ x := by linarith
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]

theorem polyB1 {r : ℤ} (hr : 5 ≤ r) :
    (3*r-6)*((r*(r-2))^2 + r*(r-2) + 1) < r^6 - r^5 + r^4 - r^3 + r^2 - r + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 5 := ⟨r - 5, by ring⟩
  have hx : 0 ≤ x := by linarith
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]

theorem polyB2 {r : ℤ} (hr : 5 ≤ r) :
    (3*r-6)*(3*r-3)*(r-1) + (r*(r-2))*(3*r-6) < r^6 - r^5 + r^4 - r^3 + r^2 - r + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, r = x + 5 := ⟨r - 5, by ring⟩
  have hx : 0 ≤ x := by linarith
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5, pow_nonneg hx 6]

theorem polyQ {q : ℤ} (hq : 5 ≤ q) : q^2 - 1 + (q+1)*(q*(3*q)) ≤ q^4 + 1 := by
  obtain ⟨x, rfl⟩ : ∃ x, q = x + 5 := ⟨q - 5, by ring⟩
  have hx : 0 ≤ x := by linarith
  nlinarith [pow_nonneg hx 2, pow_nonneg hx 3, pow_nonneg hx 4]

theorem core {q r s Q N : ℤ} (hq : 5 ≤ q) (hr : 5 ≤ r) (hqr : q ≠ r) (hs : 7 ≤ s)
    (hmod : s ≤ 3*r - 3 → s ≤ 3*r - 6) (hQ : q^2 ≤ Q) (hQ4 : Q = q^2 ∨ q^4 ≤ Q)
    (hN : r^6 - r^5 + r^4 - r^3 + r^2 - r + 1 ≤ N)
    (st : s*(q*Q-1)*(r*N-1) = (s+3)*(q-1)*(r-1)*(Q+1)*N) : False := by
  have hL := polyL hr
  have hN1 : 1 ≤ N := by linarith
  have hq2 : 5*q ≤ q^2 := by nlinarith
  have hQq : q ≤ Q := by linarith
  have hqQ : 0 < q*Q - 1 := by nlinarith
  have hrN : 0 < r*N - 1 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = (s+3)*(q+r-1) - 3*q*r := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = D*N - q*s := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = D*(Q+1) - (q+1)*r*s := ⟨_, rfl⟩
  have e1 : (Q+1)*X = s*(q+1)*(r*N-1) := by rw [hX, hD]; linear_combination st
  have e2 : N*Y = s*(q*Q-1) := by rw [hY, hD]; linear_combination st
  have e4 : X*Y = s*(s+3)*(q^2-1)*(r-1) := by
    rw [hX, hY, hD]; linear_combination ((s+3)*(q+r-1) - 3*q*r) * st
  have hXpos : 0 < X :=
    (pos_iff_pos_of_mul_pos (by
      rw [e1]; exact mul_pos (mul_pos (by linarith) (by linarith)) hrN)).1 (by linarith)
  have hYpos : 0 < Y :=
    (pos_iff_pos_of_mul_pos (by rw [e2]; exact mul_pos (by linarith) hqQ)).1 (by linarith)
  have hDN : D*N = X + q*s := by rw [hX]; ring
  have hDpos : 0 < D :=
    (pos_iff_pos_of_mul_pos (by
      rw [hDN]
      exact add_pos hXpos (mul_pos (by linarith) (by linarith)))).2 (by linarith)
  have hNle : N ≤ X + q*s := by
    linarith [mul_nonneg (by linarith : (0:ℤ) ≤ D - 1) (by linarith : (0:ℤ) ≤ N)]
  rcases lt_or_gt_of_ne hqr with hlt | hgt
  · have hq1 : q ≤ r - 1 := by omega
    have h3 : (s*(q*Q-1)) * ((r-1)*N) ≤ ((s+3)*(q-1)*(Q+1)) * ((r-1)*N) := by
      have : (s*(q*Q-1)) * ((r-1)*N) ≤ (s*(q*Q-1)) * (r*N-1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hqQ.le)
      linarith
    have h5 : s*(q*Q-1) ≤ (s+3)*(q-1)*(Q+1) :=
      le_of_mul_le_mul_right h3 (mul_pos (by linarith) (by linarith))
    have hsle : s ≤ 3*q := by
      by_contra hc
      have hc' : 3*q + 1 ≤ s := by omega
      linarith [mul_nonneg (sub_nonneg.2 hc') (sub_nonneg.2 hQq)]
    have hXle : X ≤ X*Y := by
      linarith [mul_nonneg hXpos.le (by linarith : (0:ℤ) ≤ Y - 1)]
    have b1 : s*(s+3) ≤ (3*r-3)*(3*r) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have b2 : q^2 - 1 ≤ r^2 - 2*r := by
      linarith [mul_nonneg (by linarith : (0:ℤ) ≤ r - 1 - q) (by linarith : (0:ℤ) ≤ r - 1 + q)]
    have b3 : s*(s+3)*(q^2-1) ≤ (3*r-3)*(3*r)*(r^2-2*r) :=
      mul_le_mul b1 b2 (by linarith) (mul_nonneg (by linarith) (by linarith))
    have b4 : s*(s+3)*(q^2-1)*(r-1) ≤ (3*r-3)*(3*r)*(r^2-2*r)*(r-1) :=
      mul_le_mul_of_nonneg_right b3 (by linarith)
    have b5 : q*s ≤ (r-1)*(3*r-3) :=
      mul_le_mul hq1 (by linarith) (by linarith) (by linarith)
    have hP := polyA (r := r) (by linarith)
    linarith
  · have hr1 : r + 1 ≤ q := by omega
    have h3 : (s*(r*N-1)) * ((q-1)*(Q+1)) ≤ ((s+3)*(r-1)*N) * ((q-1)*(Q+1)) := by
      have : (s*(r*N-1)) * ((q-1)*(Q+1)) ≤ (s*(r*N-1)) * (q*Q-1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) hrN.le)
      linarith
    have h5 : s*(r*N-1) ≤ (s+3)*(r-1)*N :=
      le_of_mul_le_mul_right h3 (mul_pos (by linarith) (by linarith))
    have hsle : s ≤ 3*r - 3 := by
      by_contra hc
      have hc' : 3*r - 2 ≤ s := by omega
      linarith [mul_nonneg (sub_nonneg.2 hc') (sub_nonneg.2 hN1)]
    have hs6 := hmod hsle
    have hDt : D = s*r - (3*r-3-s)*(q-1) := by rw [hD]; ring
    have hqle : q ≤ r*(r-2) := by
      linarith [mul_nonneg (by linarith : (0:ℤ) ≤ 3*r-6-s) (by linarith : (0:ℤ) ≤ q-1),
        mul_nonneg (by linarith : (0:ℤ) ≤ 3*r-6-s) (by linarith : (0:ℤ) ≤ r)]
    rcases hQ4 with hQe | hQ4'
    · subst hQe
      obtain ⟨W, hW⟩ : ∃ W, W = s*r*q - (3*r-3-s)*(q^2+1) := ⟨_, rfl⟩
      have hYW : Y = (q-1)*W := by rw [hY, hW, hD]; ring
      have e5 : N*W = s*(q^2+q+1) := by
        have : (q-1)*(N*W) = (q-1)*(s*(q^2+q+1)) := by linear_combination e2 - N*hYW
        exact mul_left_cancel₀ (by linarith : (0:ℤ) < q - 1).ne' this
      have hWpos : 0 < W :=
        (pos_iff_pos_of_mul_pos (by
          rw [e5]; exact mul_pos (by linarith) (by linarith))).1 (by linarith)
      have hNW : N ≤ N*W := by
        linarith [mul_nonneg (by linarith : (0:ℤ) ≤ N) (by linarith : (0:ℤ) ≤ W - 1)]
      have hT : 0 ≤ r*(r-2) := mul_nonneg (by linarith) (by linarith)
      have c1 : q^2 + q + 1 ≤ (r*(r-2))^2 + r*(r-2) + 1 := by
        linarith [mul_nonneg (sub_nonneg.2 hqle) (by linarith : (0:ℤ) ≤ r*(r-2) + q)]
      have c2 : s*(q^2+q+1) ≤ (3*r-6)*((r*(r-2))^2 + r*(r-2) + 1) :=
        mul_le_mul hs6 c1 (by linarith) (by linarith)
      have hP := polyB1 hr
      linarith
    · have hDQ : Q + 1 ≤ D*(Q+1) := by
        linarith [mul_nonneg (by linarith : (0:ℤ) ≤ D - 1) (by linarith : (0:ℤ) ≤ Q + 1)]
      have hrs : r*s ≤ q*(3*q) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have hrs' : (q+1)*(r*s) ≤ (q+1)*(q*(3*q)) :=
        mul_le_mul_of_nonneg_left hrs (by linarith)
      have hPq := polyQ hq
      have hYlow : q^2 - 1 ≤ Y := by rw [hY]; linarith
      have hXle : X*(q^2-1) ≤ (s*(s+3)*(r-1))*(q^2-1) := by
        have := mul_le_mul_of_nonneg_left hYlow hXpos.le
        linarith
      have hXle' : X ≤ s*(s+3)*(r-1) := le_of_mul_le_mul_right hXle (by linarith)
      have d1 : s*(s+3) ≤ (3*r-6)*(3*r-3) :=
        mul_le_mul hs6 (by linarith) (by linarith) (by linarith)
      have d2 : s*(s+3)*(r-1) ≤ (3*r-6)*(3*r-3)*(r-1) :=
        mul_le_mul_of_nonneg_right d1 (by linarith)
      have d3 : q*s ≤ (r*(r-2))*(3*r-6) :=
        mul_le_mul hqle hs6 (by linarith) (mul_nonneg (by linarith) (by linarith))
      have hP := polyB2 hr
      linarith

theorem main {a k l : ℕ} {q r s S S' : ℤ} (hq5 : 5 ≤ q) (hr5 : 5 ≤ r) (hqr : q ≠ r)
    (ha : 2 ≤ a) (hk : 1 ≤ k) (hqodd : ∃ u, q = 2*u+1) (hrodd : ∃ v, r = 2*v+1)
    (h34 : s ≠ 3*r - 4)
    (S0 : s*2+1 = s + 2*2^a) (S1 : S*q+1 = S + q*q^(2*k)) (S2 : S'*r+1 = S' + r*r^(2*l+1))
    (eqn : s*S*S' = 2*((2^a+1)*(q^(2*k)+1)*(r^(2*l+1)+1))) : False := by
  obtain ⟨u, hu⟩ := hqodd
  obtain ⟨v, hv⟩ := hrodd
  obtain ⟨m, hm⟩ : ∃ m, u*(u+1) = 2*m := by
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self u
    exact ⟨m, by linarith⟩
  obtain ⟨m', hm'⟩ : ∃ m, v*(v+1) = 2*m := by
    obtain ⟨m, hm⟩ := Int.even_mul_succ_self v
    exact ⟨m, by linarith⟩
  obtain ⟨x, y, hx, hy⟩ := evenpow8 hu hm k
  obtain ⟨N, n, w, h1', hNodd, h3⟩ := oddpow8 hv hm' l
  obtain ⟨A', hA'⟩ : ∃ A' : ℤ, (2:ℤ)^a = 4*A' := by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 2 := ⟨a - 2, by omega⟩
    exact ⟨2^j, by ring⟩
  have hs8 : s = 8*A' - 1 := by linarith
  have hA1 : 1 ≤ A' := by
    have := pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) ha
    norm_num at this
    linarith
  have hSx : S = 2*x+1 := by
    have : (q-1)*S = (q-1)*(2*x+1) := by linear_combination S1 + hx
    exact mul_left_cancel₀ (by linarith : (0:ℤ) < q - 1).ne' this
  have e := starE hr5 S2 h1' h3 eqn
  have hl3 : 3 ≤ l := lge3 hs8 hA' hSx rfl hy hNodd e
  have st := star hr5 S0 S1 S2 h1' eqn
  have hNl : r^6 - r^5 + r^4 - r^3 + r^2 - r + 1 ≤ N :=
    nlow (by linarith) h1' (show 7 ≤ 2*l+1 by omega) (by ring)
  have hQ2 : q^2 ≤ q^(2*k) := pow_le_pow_right₀ (by linarith) (by omega)
  have hQ4 : q^(2*k) = q^2 ∨ q^4 ≤ q^(2*k) := by
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      exact Or.inl rfl
    · exact Or.inr (pow_le_pow_right₀ (by linarith) (by omega))
  refine core hq5 hr5 hqr (by linarith) ?_ hQ2 hQ4 hNl st
  intro hle
  omega

end OeisA63880EvenOdd

theorem OMA.solution : OMA.R_OeisA63880_unique_primitive_108_R1_H1_R1.H2 := by
  intro a b c q r hq hr hq5 hr5 hqr ha hb hc hbe hco eqn
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.1 hbe
  obtain ⟨l, rfl⟩ := hco
  have S0 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := a) Nat.prime_two
  have S1 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := 2*k) hq
  have S2 := OMA.R_OeisA63880_unique_primitive_108_R1.sigma_geom (a := 2*l+1) hr
  have hqo : ∃ u : ℤ, (q:ℤ) = 2*u+1 := by
    obtain ⟨u, hu⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨u, by omega⟩
  have hro : ∃ v : ℤ, (r:ℤ) = 2*v+1 := by
    obtain ⟨v, hv⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨v, by omega⟩
  have h34 : σ 1 (2^a) + 4 ≠ 3*r := by
    intro h
    have hd : 3 ∣ 2^(a+1) := ⟨r - 1, by rw [pow_succ]; omega⟩
    exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (by norm_num)
  generalize σ 1 (2^a) = s at *
  generalize σ 1 (q^(2*k)) = S at *
  generalize σ 1 (r^(2*l+1)) = S' at *
  have h34' : (s:ℤ) ≠ 3*r - 4 := by omega
  have hqr' : (q:ℤ) ≠ r := by exact_mod_cast hqr
  zify at S0 S1 S2 eqn
  exact OeisA63880EvenOdd.main (by omega) (by omega) hqr' ha (by omega) hqo hro h34'
    S0 S1 S2 eqn
