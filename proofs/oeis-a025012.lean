import OMAStatements.S_oeis_a025012

-- Problem: A025012 Mathar recurrence for central heptanomial coefficients via unimodality and an Euler-operator certificate
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a025012.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A025012

private def window (f : ℤ → ℕ) (z : ℤ) : ℕ :=
  f (z + 3) + f (z + 2) + f (z + 1) + f z + f (z - 1) + f (z - 2) + f (z - 3)

private def walks : ℕ → ℤ → ℕ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z => window (walks n) z

private theorem walks_symm (n : ℕ) (z : ℤ) : walks n (-z) = walks n z := by
  induction n generalizing z with
  | zero => simp [walks]
  | succ n ih =>
    have hp (i : ℤ) : walks n (-z + i) = walks n (z - i) := by
      rw [← ih (z - i)]
      congr 1 <;> ring
    have hm (i : ℤ) : walks n (-z - i) = walks n (z + i) := by
      rw [← ih (z + i)]
      congr 1 <;> ring
    simp only [walks, window, hp, hm, ih z]
    ac_rfl

private theorem walks_anti (n : ℕ) : Antitone (fun d : ℕ => walks n (d : ℤ)) := by
  induction n with
  | zero =>
    intro i j hij
    simp only [walks]
    split_ifs <;> omega
  | succ n ih =>
    apply antitone_nat_of_succ_le
    intro d
    have h : walks n ((d : ℤ) + 4) ≤ walks n ((d : ℤ) - 3) := by
      by_cases hd : 3 ≤ d
      · have h' := ih (a := d - 3) (b := d + 4) (by omega)
        have hx : ((d - 3 : ℕ) : ℤ) = (d : ℤ) - 3 := by omega
        simpa only [Nat.cast_add, Nat.cast_ofNat, hx] using h'
      · have h' := ih (a := 3 - d) (b := d + 4) (by omega)
        have hx : ((3 - d : ℕ) : ℤ) = -((d : ℤ) - 3) := by omega
        simpa only [Nat.cast_add, Nat.cast_ofNat, hx, walks_symm] using h'
    simp only [walks, window, Nat.cast_succ, sub_eq_add_neg, add_assoc] at *
    norm_num at h ⊢
    omega

private theorem walks_max (n : ℕ) (z : ℤ) : walks n z ≤ walks n 0 := by
  by_cases hz : 0 ≤ z
  · simpa only [Nat.cast_zero, Int.toNat_of_nonneg hz] using
      (walks_anti n (a := 0) (b := z.toNat) (Nat.zero_le _))
  · have hn : 0 ≤ -z := by omega
    simpa only [Nat.cast_zero, Int.toNat_of_nonneg hn, walks_symm] using
      (walks_anti n (a := 0) (b := (-z).toNat) (Nat.zero_le _))

private noncomputable def zCoeff (p : Polynomial ℕ) (z : ℤ) : ℕ :=
  if 0 ≤ z then p.coeff z.toNat else 0

private theorem zCoeff_add (p q : Polynomial ℕ) (z : ℤ) :
    zCoeff (p + q) z = zCoeff p z + zCoeff q z := by
  by_cases h : 0 ≤ z <;> simp [zCoeff, h]

private theorem zCoeff_shift (p : Polynomial ℕ) (z : ℤ) (i : ℕ) :
    zCoeff (p * Polynomial.X ^ i) z = zCoeff p (z - i) := by
  simp only [zCoeff, Polynomial.coeff_mul_X_pow']
  split_ifs <;> first | rfl | omega | congr 1 <;> omega

private noncomputable def stepPoly : Polynomial ℕ :=
  ∑ i ∈ Finset.range 7, Polynomial.X ^ i

private theorem zCoeff_walks (n : ℕ) (z : ℤ) :
    zCoeff (stepPoly ^ n) z = walks n (z - 3 * (n : ℤ)) := by
  induction n generalizing z with
  | zero =>
    simp only [pow_zero, zCoeff, Polynomial.coeff_one, walks, Nat.cast_zero, mul_zero, sub_zero]
    split_ifs <;> omega
  | succ n ih =>
    rw [pow_succ]
    have hP : stepPoly = ∑ i ∈ Finset.range 7, (Polynomial.X : Polynomial ℕ) ^ i := rfl
    conv_lhs => arg 1; rhs; rw [hP]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, mul_add, mul_zero,
      zero_add, zCoeff_add, zCoeff_shift, ih, walks, window, Nat.cast_succ]
    norm_num
    ring_nf

theorem a_eq (n : ℕ) : OMA.S_oeis_a025012.a n =
    ((∑ i ∈ Finset.range 7, (Polynomial.X : Polynomial ℕ) ^ i) ^ n).coeff (3 * n) := by
  have h (k : ℕ) : (stepPoly ^ n).coeff k = walks n ((k : ℤ) - 3 * n) := by
    simpa [zCoeff] using zCoeff_walks n (k : ℤ)
  change (Finset.range (6 * n + 1)).sup (stepPoly ^ n).coeff = (stepPoly ^ n).coeff (3 * n)
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    rw [h, h]
    simpa using walks_max n ((k : ℤ) - 3 * n)
  · exact Finset.le_sup (f := (stepPoly ^ n).coeff) (Finset.mem_range.mpr (by omega))

end A025012

namespace A025012

open Polynomial

private noncomputable def p : Polynomial ℤ := 1 + X + X^2 + X^3 + X^4 + X^5 + X^6

private noncomputable def q (n : ℤ) : Polynomial ℤ :=
    C (-9 * n^2 + 9 * n - 2) * X^0 +
    C (-57 * n^2 + 56 * n - 12) * X^1 +
    C (-211 * n^2 + 202 * n - 42) * X^2 +
    C (-610 * n^2 + 778 * n - 264) * X^3 +
    C (-1498 * n^2 + 2464 * n - 1050) * X^4 +
    C (-3268 * n^2 + 6376 * n - 3012) * X^5 +
    C (-5627 * n^2 + 9857 * n - 1666) * X^6 +
    C (-8195 * n^2 + 9484 * n + 8700) * X^7 +
    C (-10403 * n^2 + 817 * n + 35190) * X^8 +
    C (-9992 * n^2 - 39308 * n + 143696) * X^9 +
    C (-4966 * n^2 - 125367 * n + 362634) * X^10 +
    C (7798 * n^2 - 277270 * n + 726516) * X^11 +
    C (10321 * n^2 - 327981 * n + 862254) * X^12 +
    C (19267 * n^2 - 419850 * n + 1078056) * X^13 +
    C (34137 * n^2 - 547801 * n + 1367460) * X^14 +
    C (19586 * n^2 - 387918 * n + 1004840) * X^15 +
    C (23843 * n^2 - 370887 * n + 932736) * X^16 +
    C (12629 * n^2 - 197016 * n + 496872) * X^17 +
    C (0 * n^2 + 0 * n + 0) * X^18 +
    C (-12629 * n^2 + 197016 * n - 496872) * X^19 +
    C (-23843 * n^2 + 370887 * n - 932736) * X^20 +
    C (-19586 * n^2 + 387918 * n - 1004840) * X^21 +
    C (-34137 * n^2 + 547801 * n - 1367460) * X^22 +
    C (-19267 * n^2 + 419850 * n - 1078056) * X^23 +
    C (-10321 * n^2 + 327981 * n - 862254) * X^24 +
    C (-7798 * n^2 + 277270 * n - 726516) * X^25 +
    C (4966 * n^2 + 125367 * n - 362634) * X^26 +
    C (9992 * n^2 + 39308 * n - 143696) * X^27 +
    C (10403 * n^2 - 817 * n - 35190) * X^28 +
    C (8195 * n^2 - 9484 * n - 8700) * X^29 +
    C (5627 * n^2 - 9857 * n + 1666) * X^30 +
    C (3268 * n^2 - 6376 * n + 3012) * X^31 +
    C (1498 * n^2 - 2464 * n + 1050) * X^32 +
    C (610 * n^2 - 778 * n + 264) * X^33 +
    C (211 * n^2 - 202 * n + 42) * X^34 +
    C (57 * n^2 - 56 * n + 12) * X^35 +
    C (9 * n^2 - 9 * n + 2) * X^36

private noncomputable def term (j : ℕ) (b : ℤ) : Polynomial ℤ :=
  C b * X^(3*j) * p^(7-j)

private noncomputable def lhs (n : ℤ) : Polynomial ℤ :=
    term 0 (3*n*(3*n-1)*(3*n-2)) +
    term 1 (41*n^3-723*n^2+1132*n-456) +
    term 2 (7*(-383*n^3+2607*n^2-5992*n+4608)) +
    term 3 (49*(-83*n^3+1317*n^2-6706*n+10512)) +
    term 4 (343*(199*n^3-2487*n^2+10394*n-14496)) +
    term 5 (2401*(n-4)*(43*n^2-437*n+1116)) +
    term 6 (-(16807*(n-4)*(n-5)*(5*n-24))) +
    term 7 (-(117649*(n-5)*(n-6)*(n-4)))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem certificate (n : ℤ) :
    lhs n = p * X * (q n).derivative +
      (C (n-6) * X * p.derivative - C (3*n) * p) * q n := by
  unfold lhs term p q
  simp only [derivative_add, derivative_C_mul_X_pow, derivative_X_pow, derivative_X, derivative_one]
  simp only [map_mul, map_pow, map_sub, map_add, map_neg,
    map_ofNat, map_one, map_zero, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one]
  norm_num1
  ring

private theorem coeff_euler (f : Polynomial ℤ) (k : ℕ) :
    (X * f.derivative - C (k : ℤ)*f).coeff k = 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_sub, coeff_X_mul, coeff_derivative, coeff_C_mul]
    push_cast
    ring

private theorem coeff_lhs (m : ℕ) :
    (p^m * lhs (m+7)).coeff (3*(m+7)) = 0 := by
  let f := p^(m+1) * q (m+7)
  have h : p^m * lhs (m+7) = X * f.derivative - C (↑(3*(m+7)) : ℤ) * f := by
    rw [certificate]
    dsimp only [f]
    rw [derivative_mul, derivative_pow_succ, pow_succ]
    push_cast
    ring
  rw [h, coeff_euler]

private noncomputable def center (m : ℕ) := (p^m).coeff (3*m)

private theorem coeff_term (m j : ℕ) (b : ℤ) (hj : j ≤ 7) :
    (p^m * term j b).coeff (3*(m+7)) = b * center (m + (7-j)) := by
  unfold term center
  rw [show p^m * (C b * X^(3*j) * p^(7-j)) =
    C b * (p^(m+(7-j)) * X^(3*j)) by rw [pow_add]; ring, coeff_C_mul]
  rw [show 3*(m+7) = 3*(m+(7-j))+3*j by omega, coeff_mul_X_pow]

private theorem center_eq (n : ℕ) :
    center n = (OMA.S_oeis_a025012.a n : ℤ) := by
  rw [a_eq]
  let g : Polynomial ℕ := ∑ i ∈ Finset.range 7, X ^ i
  have hp : g.map (Nat.castRingHom ℤ) = p := by
    norm_num [g, Finset.sum_range_succ, p, Polynomial.map_add, Polynomial.map_pow,
      Polynomial.map_X]
  unfold center
  rw [← hp, ← Polynomial.map_pow, Polynomial.coeff_map]
  rfl

end A025012

theorem OMA.solution : type_of% @OMA.S_oeis_a025012.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 7 m]
  have h := A025012.coeff_lhs m
  unfold A025012.lhs at h
  simp only [mul_add (A025012.p ^ m), Polynomial.coeff_add, A025012.coeff_term m 0 _ (by decide),
    A025012.coeff_term m 1 _ (by decide),
    A025012.coeff_term m 2 _ (by decide),
    A025012.coeff_term m 3 _ (by decide),
    A025012.coeff_term m 4 _ (by decide),
    A025012.coeff_term m 5 _ (by decide),
    A025012.coeff_term m 6 _ (by decide),
    A025012.coeff_term m 7 _ (by decide),
    A025012.center_eq] at h
  rw [show m + 7 - 1 = m + (7-1) by omega]
  rw [show m + 7 - 2 = m + (7-2) by omega]
  rw [show m + 7 - 3 = m + (7-3) by omega]
  rw [show m + 7 - 4 = m + (7-4) by omega]
  rw [show m + 7 - 5 = m + (7-5) by omega]
  rw [show m + 7 - 6 = m + (7-6) by omega]
  rw [show m + 7 - 7 = m + (7-7) by omega]
  norm_num1 at h ⊢
  push_cast at h ⊢
  linear_combination h
