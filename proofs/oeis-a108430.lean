import OMAStatements.S_oeis_a108430

/-!
Proof by creative telescoping. Put k = n + j, so n a(n) = s(n) = Sum_j (n+j) F(n,j) with
F(n,j) = C(n,j) C(2n+j,n-1), and let u(n) = Sum_j F(n,j).

1. With P0(n) = (n+1)(2n+1)(5n+8), P1(n) = 110(n+2)^3 - 264(n+2)^2 + 181(n+2) - 36 and
   P2(n) = -(n+1)(2n+5)(5n+3), for n >= 1 and every j <= n+2,
   P0 F(n,j) + P1 F(n+1,j) + P2 F(n+2,j) = G(n,j+1) - G(n,j), where
   G(n,j) = j Pol(n,j) C(n+2,j) C(2n+j,n-1) / (n (n+2) (j+n+2)) for an explicit polynomial Pol.
   Each binomial is written as a rational multiple of C(n+2,j) or C(2n+j,n-1), and the identity
   is checked by field_simp and ring. Summing over j gives P0 u(n) + P1 u(n+1) + P2 u(n+2) = 0.
2. In the same way, with H(n,j) = -j (5jn + 3j + 13n^2 + 13n + 3) C(n+1,j) C(2n+j,n-1) / n,
   2(5n+3) s(n+1) = (4n+3)^2 u(n+1) + (n+1)(2n+1) u(n) for n >= 1, and 6 s(1) = 9 u(1).
3. With u(0) read as 0, a multiple of the target recurrence by a nonzero polynomial is an
   explicit combination of step 1 at n-2, n-1, n and step 2 at n-3, ..., n.
-/
namespace A108430Aux
open Finset

theorem ldown (N k : ℕ) :
    (N.choose k : ℚ) * ((N : ℚ) + 1) = ((N + 1).choose k : ℚ) * ((N : ℚ) + 1 - k) := by
  by_cases hk : k ≤ N + 1
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp
  have h := Nat.choose_mul_succ_eq N k
  have h' : ((N.choose k * (N + 1) : ℕ) : ℚ) = (((N + 1).choose k * (N + 1 - k) : ℕ) : ℚ) := by
    rw [h]
  push_cast [Nat.cast_sub hk] at h'
  linarith

theorem lup (N k : ℕ) :
    ((N : ℚ) + 1) * (N.choose k : ℚ) = ((N + 1).choose (k + 1) : ℚ) * ((k : ℚ) + 1) := by
  have h := Nat.add_one_mul_choose_eq N k
  exact_mod_cast h

theorem lright (N k : ℕ) (hk : k ≤ N) :
    (N.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (N.choose k : ℚ) * ((N : ℚ) - k) := by
  have h := Nat.choose_succ_right_eq N k
  have h' : ((N.choose (k + 1) * (k + 1) : ℕ) : ℚ) = ((N.choose k * (N - k) : ℕ) : ℚ) := by rw [h]
  push_cast [Nat.cast_sub hk] at h'
  linarith

/-- F n j = C(n,j) C(2n+j, n-1). -/
def F (n j : ℕ) : ℚ := (n.choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ)

def Pol (n j : ℚ) : ℚ :=
  55*j^2*n^3 + 213*j^2*n^2 + 257*j^2*n + 90*j^2 + 205*j*n^4 + 933*j*n^3 + 1541*j*n^2 + 1083*j*n +
    270*j + 145*n^5 + 897*n^4 + 2077*n^3 + 2208*n^2 + 1054*n + 180

def G (n j : ℕ) : ℚ :=
  (j : ℚ) * Pol n j * ((n + 2).choose j : ℚ) * ((2 * n + j).choose (n - 1) : ℚ) /
    ((n : ℚ) * ((n : ℚ) + 2) * ((j : ℚ) + n + 2))

def P0 (n : ℚ) : ℚ := (n + 1) * (2 * n + 1) * (5 * n + 8)
def P1 (n : ℚ) : ℚ := 110 * (n + 2) ^ 3 - 264 * (n + 2) ^ 2 + 181 * (n + 2) - 36
def P2 (n : ℚ) : ℚ := -(n + 1) * (2 * n + 5) * (5 * n + 3)

theorem cert (m j : ℕ) (hj : j ≤ m + 3) :
    P0 (m + 1) * F (m + 1) j + P1 (m + 1) * F (m + 2) j + P2 (m + 1) * F (m + 3) j =
      G (m + 1) (j + 1) - G (m + 1) j := by
  set X : ℚ := ((m + 3).choose j : ℚ)
  set Z : ℚ := ((2 * m + j + 2).choose m : ℚ)
  have hjq : (j : ℚ) ≤ m + 3 := by exact_mod_cast hj
  -- first binomials
  have e2 := ldown (m + 2) j
  have e1 := ldown (m + 1) j
  have e3 := lright (m + 3) j hj
  push_cast at e1 e2 e3
  -- second binomials
  have z1 := lup (2 * m + j + 2) m
  have z2 := ldown (2 * m + j + 3) (m + 1)
  have z3 := lup (2 * m + j + 4) (m + 1)
  have z4 := ldown (2 * m + j + 5) (m + 2)
  have z5 := ldown (2 * m + j + 2) m
  push_cast at z1 z2 z3 z4 z5
  unfold F G
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 3 - 1 = m + 2 by omega, show 2 * (m + 1) + j = 2 * m + j + 2 by omega,
    show 2 * (m + 2) + j = 2 * m + j + 4 by omega, show 2 * (m + 3) + j = 2 * m + j + 6 by omega,
    show 2 * (m + 1) + (j + 1) = 2 * m + j + 3 by omega, show m + 1 + 2 = m + 3 by omega]
  rw [show 2 * m + j + 2 + 1 = 2 * m + j + 3 by omega] at z1 z5
  rw [show 2 * m + j + 3 + 1 = 2 * m + j + 4 by omega] at z2
  rw [show 2 * m + j + 4 + 1 = 2 * m + j + 5 by omega] at z3
  rw [show 2 * m + j + 5 + 1 = 2 * m + j + 6 by omega] at z4
  rw [show m + 2 + 1 = m + 3 by omega] at e2
  rw [show m + 1 + 1 = m + 2 by omega] at e1
  rw [show m + 1 + 1 = m + 2 by omega] at z3
  have q2 : ((m + 2).choose j : ℚ) = X * ((m : ℚ) + 3 - j) / ((m : ℚ) + 3) := by
    field_simp; linarith
  have q1 : ((m + 1).choose j : ℚ) = ((m + 2).choose j : ℚ) * ((m : ℚ) + 2 - j) / ((m : ℚ) + 2) := by
    field_simp; linarith
  have q3 : ((m + 3).choose (j + 1) : ℚ) = X * ((m : ℚ) + 3 - j) / ((j : ℚ) + 1) := by
    field_simp; linarith
  have w1 : ((2 * m + j + 3).choose (m + 1) : ℚ) = Z * (2 * (m : ℚ) + j + 3) / ((m : ℚ) + 1) := by
    field_simp; linarith
  have w2 : ((2 * m + j + 4).choose (m + 1) : ℚ) =
      ((2 * m + j + 3).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 4) / ((m : ℚ) + j + 3) := by
    field_simp; linarith
  have w3 : ((2 * m + j + 5).choose (m + 2) : ℚ) =
      ((2 * m + j + 4).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 5) / ((m : ℚ) + 2) := by
    field_simp; linarith
  have w4 : ((2 * m + j + 6).choose (m + 2) : ℚ) =
      ((2 * m + j + 5).choose (m + 2) : ℚ) * (2 * (m : ℚ) + j + 6) / ((m : ℚ) + j + 4) := by
    field_simp; linarith
  have w5 : ((2 * m + j + 3).choose m : ℚ) = Z * (2 * (m : ℚ) + j + 3) / ((m : ℚ) + j + 3) := by
    field_simp; linarith
  rw [q1, q2, q3, w4, w3, w2, w1, w5]
  unfold Pol P0 P1 P2
  push_cast
  field_simp
  ring


def H (n j : ℕ) : ℚ :=
  -((j : ℚ) * (5 * j * n + 3 * j + 13 * n ^ 2 + 13 * n + 3) * ((n + 1).choose j : ℚ) *
    ((2 * n + j).choose (n - 1) : ℚ)) / (n : ℚ)

theorem cert2 (m j : ℕ) :
    (2 * (5 * ((m : ℚ) + 1) + 3) * ((m : ℚ) + 1 + 1 + j) - (4 * ((m : ℚ) + 1) + 3) ^ 2) * F (m + 2) j
      - ((m : ℚ) + 1 + 1) * (2 * ((m : ℚ) + 1) + 1) * F (m + 1) j = H (m + 1) (j + 1) - H (m + 1) j := by
  set X : ℚ := ((m + 2).choose j : ℚ)
  set Z : ℚ := ((2 * m + j + 2).choose m : ℚ)
  have e1 := ldown (m + 1) j
  have z1 := lup (2 * m + j + 2) m
  have z2 := ldown (2 * m + j + 3) (m + 1)
  have z5 := ldown (2 * m + j + 2) m
  push_cast at e1 z1 z2 z5
  by_cases hj : j ≤ m + 2
  swap
  · have h0 : ∀ i, m + 2 < i → ((m + 2).choose i : ℚ) = 0 := fun i hi => by
      rw [Nat.choose_eq_zero_of_lt hi]; simp
    have h1 : ((m + 1).choose j : ℚ) = 0 := by rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    unfold F H
    simp only [show m + 1 + 1 = m + 2 by omega, h0 j (by omega), h0 (j + 1) (by omega), h1]
    simp
  have e3 := lright (m + 2) j hj
  push_cast at e3
  unfold F H
  simp only [show m + 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega,
    show 2 * (m + 1) + j = 2 * m + j + 2 by omega,
    show 2 * (m + 2) + j = 2 * m + j + 4 by omega,
    show 2 * (m + 1) + (j + 1) = 2 * m + j + 3 by omega, show m + 1 + 1 = m + 2 by omega]
  rw [show 2 * m + j + 2 + 1 = 2 * m + j + 3 by omega] at z1 z5
  rw [show 2 * m + j + 3 + 1 = 2 * m + j + 4 by omega] at z2
  rw [show m + 1 + 1 = m + 2 by omega] at e1
  have q1 : ((m + 1).choose j : ℚ) = X * ((m : ℚ) + 2 - j) / ((m : ℚ) + 2) := by
    field_simp; linarith
  have q3 : ((m + 2).choose (j + 1) : ℚ) = X * ((m : ℚ) + 2 - j) / ((j : ℚ) + 1) := by
    field_simp; linarith
  have w1 : ((2 * m + j + 3).choose (m + 1) : ℚ) = Z * (2 * (m : ℚ) + j + 3) / ((m : ℚ) + 1) := by
    field_simp; linarith
  have w2 : ((2 * m + j + 4).choose (m + 1) : ℚ) =
      ((2 * m + j + 3).choose (m + 1) : ℚ) * (2 * (m : ℚ) + j + 4) / ((m : ℚ) + j + 3) := by
    field_simp; linarith
  have w5 : ((2 * m + j + 3).choose m : ℚ) = Z * (2 * (m : ℚ) + j + 3) / ((m : ℚ) + j + 3) := by
    field_simp; linarith
  rw [q1, q3, w2, w1, w5]
  push_cast
  field_simp
  ring

def u (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), F n j

def s (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), ((n : ℚ) + j) * F n j

theorem F_zero (n j : ℕ) (h : n < j) : F n j = 0 := by
  unfold F; rw [Nat.choose_eq_zero_of_lt h]; simp

theorem u_ext (n e : ℕ) : ∑ j ∈ range (n + 1 + e), F n j = u n := by
  induction e with
  | zero => rfl
  | succ e ih => rw [← add_assoc, sum_range_succ, ih, F_zero n _ (by omega), add_zero]

theorem s_ext (n e : ℕ) : ∑ j ∈ range (n + 1 + e), ((n : ℚ) + j) * F n j = s n := by
  induction e with
  | zero => rfl
  | succ e ih => rw [← add_assoc, sum_range_succ, ih, F_zero n _ (by omega), mul_zero, add_zero]

theorem u_rec (m : ℕ) :
    P0 (m + 1) * u (m + 1) + P1 (m + 1) * u (m + 2) + P2 (m + 1) * u (m + 3) = 0 := by
  have h := sum_range_sub (fun j => G (m + 1) j) (m + 4)
  rw [← sum_congr rfl (fun j hj => cert m j (by simp at hj; omega))] at h
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [show m + 4 = m + 1 + 1 + 2 by omega, u_ext, show m + 1 + 1 + 2 = m + 2 + 1 + 1 by omega,
    u_ext, show m + 2 + 1 + 1 = m + 3 + 1 + 0 by omega, u_ext] at h
  rw [h]
  unfold G
  rw [Nat.choose_eq_zero_of_lt (show m + 1 + 2 < m + 3 + 1 + 0 by omega)]
  simp

theorem s_rel (m : ℕ) :
    2 * (5 * ((m : ℚ) + 1) + 3) * s (m + 2) =
      (4 * ((m : ℚ) + 1) + 3) ^ 2 * u (m + 2) + ((m : ℚ) + 1 + 1) * (2 * ((m : ℚ) + 1) + 1) * u (m + 1) := by
  have h := sum_range_sub (fun j => H (m + 1) j) (m + 3)
  rw [← sum_congr rfl (fun j _ => cert2 m j)] at h
  have hu1 := u_ext (m + 1) 1
  rw [show m + 1 + 1 + 1 = m + 3 by omega] at hu1
  have key : ∑ j ∈ range (m + 3),
      ((2 * (5 * ((m : ℚ) + 1) + 3) * ((m : ℚ) + 1 + 1 + j) - (4 * ((m : ℚ) + 1) + 3) ^ 2) * F (m + 2) j
        - ((m : ℚ) + 1 + 1) * (2 * ((m : ℚ) + 1) + 1) * F (m + 1) j) =
      2 * (5 * ((m : ℚ) + 1) + 3) * s (m + 2) - (4 * ((m : ℚ) + 1) + 3) ^ 2 * u (m + 2) -
        ((m : ℚ) + 1 + 1) * (2 * ((m : ℚ) + 1) + 1) * u (m + 1) := by
    rw [← hu1]
    unfold s u
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    push_cast; ring
  have h0 : H (m + 1) (m + 3) - H (m + 1) 0 = 0 := by
    unfold H; rw [Nat.choose_eq_zero_of_lt (show m + 1 + 1 < m + 3 by omega)]; simp
  rw [key, h0] at h
  linarith


theorem a_eq (n : ℕ) (hn : 1 ≤ n) : (n : ℚ) * OMA.S_oeis_a108430.a n = s n := by
  unfold OMA.S_oeis_a108430.a s
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← mul_assoc, mul_one_div_cancel hn', one_mul, sum_Ico_eq_sum_range,
    show 2 * n + 1 - n = n + 1 by omega]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := by simp at hj; omega
  unfold F
  rw [show 2 * n - (n + j) = n - j by omega, Nat.choose_symm hj', show n + (n + j) = 2 * n + j by omega]
  push_cast; ring

def v (n : ℕ) : ℚ := if n = 0 then 0 else u n

theorem u1 : u 1 = 2 := by
  simp [u, F, sum_range_succ]; norm_num [Nat.choose]

theorem u2 : u 2 = 20 := by
  simp [u, F, sum_range_succ]; norm_num [Nat.choose]

theorem s1 : s 1 = 3 := by
  simp [s, F, sum_range_succ]; norm_num [Nat.choose]

theorem E_lem (t : ℕ) :
    (-(((t : ℚ) + 2) - 1) * (2 * ((t : ℚ) + 2) + 1) * (5 * ((t : ℚ) + 2) - 7)) * v (t + 2) +
      (110 * ((t : ℚ) + 2) ^ 3 - 264 * ((t : ℚ) + 2) ^ 2 + 181 * ((t : ℚ) + 2) - 36) * v (t + 1) +
      ((((t : ℚ) + 2) - 1) * (2 * ((t : ℚ) + 2) - 3) * (5 * ((t : ℚ) + 2) - 2)) * v t = 0 := by
  rcases t with _ | t
  · simp [v, u1, u2]; norm_num
  · have h := u_rec t
    simp only [v, show t + 1 + 2 = t + 3 by omega, show t + 1 + 1 = t + 2 by omega, if_neg (by omega : t + 3 ≠ 0),
      if_neg (by omega : t + 2 ≠ 0), if_neg (by omega : t + 1 ≠ 0)]
    unfold P0 P1 P2 at h
    push_cast
    linear_combination h

theorem HS_lem (t : ℕ) :
    2 * ((t : ℚ) + 1) * (5 * ((t : ℚ) + 1) - 2) * OMA.S_oeis_a108430.a (t + 1) -
      (4 * ((t : ℚ) + 1) - 1) ^ 2 * v (t + 1) - ((t : ℚ) + 1) * (2 * ((t : ℚ) + 1) - 1) * v t = 0 := by
  have ha := a_eq (t + 1) (by omega)
  push_cast at ha
  rcases t with _ | t
  · have hv1 : v (0 + 1) = 2 := by simp [v, u1]
    have hv0 : v 0 = 0 := by simp [v]
    rw [hv1, hv0]
    rw [s1] at ha
    push_cast at ha ⊢
    linear_combination 6 * ha
  · have h := s_rel t
    simp only [v, show t + 1 + 1 = t + 2 by omega, if_neg (by omega : t + 2 ≠ 0),
      if_neg (by omega : t + 1 ≠ 0)]
    rw [show t + 1 + 1 = t + 2 by omega] at ha
    push_cast at ha h ⊢
    linear_combination 2 * (5 * ((t : ℚ) + 1) + 3) * ha + h

end A108430Aux

open A108430Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a108430.main := by
  intro n hn
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 4 := ⟨n - 4, by omega⟩
  simp only [show t + 4 - 1 = t + 3 by omega, show t + 4 - 2 = t + 2 by omega,
    show t + 4 - 3 = t + 1 by omega]
  have hs0 := HS_lem (t + 3)
  have hs1 := HS_lem (t + 2)
  have hs2 := HS_lem (t + 1)
  have hs3 := HS_lem t
  have e0 := E_lem (t + 2)
  have e1 := E_lem (t + 1)
  have e2 := E_lem t
  simp only [show t + 3 + 1 = t + 4 by omega, show t + 2 + 1 = t + 3 by omega,
    show t + 1 + 1 = t + 2 by omega, show t + 2 + 2 = t + 4 by omega,
    show t + 1 + 2 = t + 3 by omega] at hs0 hs1 hs2 hs3 e0 e1 e2
  push_cast at hs0 hs1 hs2 hs3 e0 e1 e2 ⊢
  set A0 := OMA.S_oeis_a108430.a (t + 4)
  set A1 := OMA.S_oeis_a108430.a (t + 3)
  set A2 := OMA.S_oeis_a108430.a (t + 2)
  set A3 := OMA.S_oeis_a108430.a (t + 1)
  have hD : (2*((t:ℚ) + 2)*((t:ℚ) + 3)*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 8)*(5*(t:ℚ) + 13)*(5*(t:ℚ) + 18)) ≠ 0 := by
    positivity
  apply mul_left_cancel₀ hD
  rw [mul_zero]
  linear_combination
    (((t:ℚ) + 2)*((t:ℚ) + 3)*(2*(t:ℚ) + 9)*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 8)*(5*(t:ℚ) + 13)*(23982*(t:ℚ) + 67247)) * hs0
    + (-((t:ℚ) + 2)*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 8)*(5*(t:ℚ) + 18)*(640736*(t:ℚ)^3 + 6520784*(t:ℚ)^2 + 22312164*(t:ℚ) + 25676181)) * hs1
    + (((t:ℚ) + 3)*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 13)*(5*(t:ℚ) + 18)*(1196488*(t:ℚ)^3 + 7909248*(t:ℚ)^2 + 16835147*(t:ℚ) + 11456487)) * hs2
    + (2*((t:ℚ) + 2)*((t:ℚ) + 3)*(2*(t:ℚ) + 3)*(5*(t:ℚ) + 8)*(5*(t:ℚ) + 13)*(5*(t:ℚ) + 18)*(28283*(t:ℚ) + 106139)) * hs3
    + (-((t:ℚ) + 2)*(4*(t:ℚ) + 15)^2*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 8)*(23982*(t:ℚ) + 67247)) * e0
    + (((t:ℚ) + 3)*(5*(t:ℚ) + 3)*(5*(t:ℚ) + 18)*(857092*(t:ℚ)^3 + 5164864*(t:ℚ)^2 + 9845203*(t:ℚ) + 5937259)) * e1
    + (2*((t:ℚ) + 2)*((t:ℚ) + 3)*(2*(t:ℚ) + 3)*(5*(t:ℚ) + 13)*(5*(t:ℚ) + 18)*(28283*(t:ℚ) + 106139)) * e2
