import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H2.R1.H3 (H3 of the reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R3.H2.R1). Pure algebra; the squarefree hypothesis is not used.

Write `x = 2^s` (so `x ≥ 256`) and `Φ(y; a, b) = (y^(ab)+1)(y+1) / ((y^a+1)(y^b+1))`, an integer for even `y`
and coprime odd `a, b` because `gcd (y^a+1) (y^b+1)` divides `y+1` (via `Nat.pow_sub_one_gcd_pow_sub_one`).
For `y ≥ 256` and `a, b ≥ 3` it lies in `(y^D, 1.01 y^D]` with `D = (a-1)(b-1)`.
Since `m` is odd and neither `1`, a prime power nor `pq`, it has primes `p ≠ q` and `k ≠ q` with `pqk ∣ m`
(`k = p` when `p^2 q ∣ m`). Take `U = x+1`, `V = Φ(x; p, q)`, `W = Φ(x^p; q, k)` and for `T` the integer
cofactor `(x^q+1)/(x+1) · (x^(pk)+1)/(x+1) · (x^m+1)/(x^(pqk)+1)`. Then `U V W T = x^m+1`, the first three lie
strictly above their powers of 2 within a factor `1.01`, and `1.01^3 < 32/31` puts `T` in its window.
-/

namespace Desk5H3

/-- For even `y` and coprime odd `a, b`, `gcd (y^a+1) (y^b+1)` divides `y+1`. -/
theorem gcd_dvd_succ {y a b : ℕ} (hy : Even y) (hy1 : 1 ≤ y) (ha : Odd a) (_hb : Odd b)
    (hab : Nat.Coprime a b) : Nat.gcd (y^a+1) (y^b+1) ∣ y+1 := by
  have g1 : Nat.gcd (y^a+1) (y^b+1) ∣ y^a+1 := Nat.gcd_dvd_left _ _
  have g2 : Nat.gcd (y^a+1) (y^b+1) ∣ y^b+1 := Nat.gcd_dvd_right _ _
  have sq : ∀ c : ℕ, y^(2*c) - 1 = (y^c+1)*(y^c-1) := by
    intro c
    have h1 : 1 ≤ y^c := Nat.one_le_pow _ _ hy1
    have h2 : 1 ≤ y^(2*c) := Nat.one_le_pow _ _ hy1
    zify [h1, h2]
    ring
  have d1 : Nat.gcd (y^a+1) (y^b+1) ∣ y^(2*a) - 1 := by
    rw [sq]; exact g1.mul_right _
  have d2 : Nat.gcd (y^a+1) (y^b+1) ∣ y^(2*b) - 1 := by
    rw [sq]; exact g2.mul_right _
  have d3 := Nat.dvd_gcd d1 d2
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_mul_left, hab, mul_one,
    show y^2 - 1 = (y+1)*(y-1) by
      have h2 : 1 ≤ y^2 := Nat.one_le_pow _ _ hy1
      zify [hy1, h2]; ring] at d3
  -- the gcd is coprime to y - 1
  have oddA : Odd (y^a+1) := (hy.pow_of_ne_zero (by rintro rfl; exact (Nat.not_odd_zero ha))).add_one
  have cop : Nat.Coprime (Nat.gcd (y^a+1) (y^b+1)) (y-1) := by
    set g := Nat.gcd (y^a+1) (y^b+1)
    set e := Nat.gcd g (y-1)
    have e1 : e ∣ y^a+1 := (Nat.gcd_dvd_left g (y-1)).trans g1
    have e2 : e ∣ y^a-1 := by
      refine (Nat.gcd_dvd_right g (y-1)).trans ?_
      simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow y 1 a
    have e3 : e ∣ 2 := by
      have h1 : 1 ≤ y^a := Nat.one_le_pow _ _ hy1
      have := Nat.dvd_sub e1 e2
      rwa [show y^a+1-(y^a-1) = 2 by omega] at this
    have eodd : Odd e := oddA.of_dvd_nat e1
    rcases (Nat.dvd_prime Nat.prime_two).mp e3 with h | h
    · exact h
    · rw [h] at eodd; exact absurd eodd (by decide)
  exact cop.dvd_of_dvd_mul_right d3

theorem phi_dvd {y a b : ℕ} (hy : Even y) (hy1 : 1 ≤ y) (ha : Odd a) (hb : Odd b)
    (hab : Nat.Coprime a b) : (y^a+1)*(y^b+1) ∣ (y^(a*b)+1)*(y+1) := by
  have da : y^a+1 ∣ y^(a*b)+1 := by
    have := hb.nat_add_dvd_pow_add_pow (y^a) 1
    rwa [one_pow, ← pow_mul] at this
  have db : y^b+1 ∣ y^(a*b)+1 := by
    have := ha.nat_add_dvd_pow_add_pow (y^b) 1
    rwa [one_pow, ← pow_mul, mul_comm b a] at this
  have hl : Nat.lcm (y^a+1) (y^b+1) ∣ y^(a*b)+1 := Nat.lcm_dvd da db
  have hg := gcd_dvd_succ hy hy1 ha hb hab
  rw [← Nat.gcd_mul_lcm (y^a+1) (y^b+1), mul_comm (y^(a*b)+1)]
  exact mul_dvd_mul hg hl

theorem phi_bounds {y a b F : ℕ} (hy : 256 ≤ y) (ha : 3 ≤ a) (hb : 3 ≤ b)
    (h : F * ((y^a+1)*(y^b+1)) = (y^(a*b)+1)*(y+1)) :
    y^((a-1)*(b-1)) < F ∧ 100*F ≤ 101*y^((a-1)*(b-1)) := by
  obtain ⟨D, hD⟩ : ∃ D, D = (a-1)*(b-1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = a*b := ⟨_, rfl⟩
  rw [← hD]
  rw [← hP] at h
  have e1 : D + a + b = P + 1 := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [hD, hP]
    simp only [Nat.add_sub_cancel]
    ring
  have P9 : 9 ≤ P := by rw [hP]; nlinarith
  obtain ⟨c, hc⟩ : ∃ c, P = c + 2 := ⟨P - 2, by omega⟩
  have y1 : 1 ≤ y := by omega
  have Z1 : 1 ≤ y^c := Nat.one_le_pow _ _ y1
  have l1 : y^(D+a) ≤ y^c := Nat.pow_le_pow_right y1 (by omega)
  have l2 : y^(D+b) ≤ y^c := Nat.pow_le_pow_right y1 (by omega)
  have l3 : y^D ≤ y^c := Nat.pow_le_pow_right y1 (by omega)
  have yP : y^P = y*y*y^c := by rw [hc]; ring
  have key : y^D * ((y^a+1)*(y^b+1)) = y^P*y + y^(D+a) + y^(D+b) + y^D := by
    have : y^P*y = y^(D+a+b) := by rw [e1]; ring
    rw [this]; ring
  have Q0 : 0 < (y^a+1)*(y^b+1) := by positivity
  constructor
  · by_contra hle
    push_neg at hle
    have m1 := Nat.mul_le_mul_right ((y^a+1)*(y^b+1)) hle
    rw [h, key] at m1
    have m2 : (y^P+1)*(y+1) = y^P*y + y^P + y + 1 := by ring
    rw [m2] at m1
    have m3 : 4 * y^c ≤ y*y*y^c := Nat.mul_le_mul_right _ (by nlinarith)
    omega
  · apply Nat.le_of_mul_le_mul_right _ Q0
    have m1 : 100*F*((y^a+1)*(y^b+1)) = 100*(y^P*y + y^P + y + 1) := by
      rw [mul_assoc, h]; ring
    have m2 : 101*y^D*((y^a+1)*(y^b+1)) = 101*(y^P*y + y^(D+a) + y^(D+b) + y^D) := by
      rw [mul_assoc, key]
    rw [m1, m2]
    have m3 : y*y ≤ y^P := by rw [yP]; nlinarith
    have m4 : 100*y + 100 ≤ y*y := by nlinarith
    have m5 : 256 * y^P ≤ y^P*y := by nlinarith
    omega

theorem three_primes {m : ℕ} (hm : Odd m)
    (hnot : ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ m = p^k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p*q))) :
    ∃ p q k : ℕ, p.Prime ∧ q.Prime ∧ k.Prime ∧ p ≠ q ∧ k ≠ q ∧ p * q * k ∣ m := by
  have m0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  have m1 : m ≠ 1 := fun h => hnot (Or.inl h)
  obtain ⟨p, pp, pd⟩ := Nat.exists_prime_and_dvd m1
  have po : Odd p := hm.of_dvd_nat pd
  obtain ⟨q, qp, qd, qne⟩ : ∃ q, q.Prime ∧ q ∣ m ∧ q ≠ p := by
    by_contra hq
    push_neg at hq
    exact hnot (Or.inr (Or.inl ⟨p, m.primeFactorsList.length, pp, po,
      Nat.eq_prime_pow_of_unique_prime_dvd m0 (fun hd hdm => hq _ hd hdm)⟩))
  have qo : Odd q := hm.of_dvd_nat qd
  have pqd : p * q ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes pp qp).mpr (Ne.symm qne)) pd qd
  obtain ⟨j, hj⟩ := pqd
  have j1 : j ≠ 1 := by
    rintro rfl
    exact hnot (Or.inr (Or.inr ⟨p, q, pp, qp, po, qo, Ne.symm qne, by simpa using hj⟩))
  obtain ⟨k, kp, kd⟩ := Nat.exists_prime_and_dvd j1
  by_cases hkq : k = q
  · subst hkq
    refine ⟨k, p, k, kp, pp, kp, qne, qne, ?_⟩
    rw [hj, show k * p * k = p * k * k by ring]
    exact Nat.mul_dvd_mul_left _ kd
  · refine ⟨p, q, k, pp, qp, kp, Ne.symm qne, hkq, ?_⟩
    rw [hj]
    exact Nat.mul_dvd_mul_left _ kd

theorem rest_bounds {P T E dT : ℕ} (hE : 8 ≤ E + dT) (hP1 : 2^E ≤ P)
    (hP2 : 100^3 * P ≤ 101^3 * 2^E) (hPT : P * T = 2^(E + dT) + 1) :
    31 * 2^dT ≤ 32*T ∧ 32*T ≤ 33*2^dT := by
  obtain ⟨A, hA⟩ : ∃ A, A = 2^E := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2^dT := ⟨_, rfl⟩
  rw [pow_add, ← hA, ← hB] at hPT
  rw [← hA] at hP1 hP2
  rw [← hB]
  have A1 : 1 ≤ A := by rw [hA]; exact Nat.one_le_two_pow
  have B1 : 1 ≤ B := by rw [hB]; exact Nat.one_le_two_pow
  have AB : 256 ≤ A * B := by
    rw [hA, hB, ← pow_add]
    calc 256 = 2^8 := by norm_num
      _ ≤ 2^(E+dT) := Nat.pow_le_pow_right (by norm_num) hE
  have P0 : 0 < P := by omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ P0
    have h1 : 31 * B * P * 100^3 ≤ 31 * B * (101^3 * A) := by
      have := Nat.mul_le_mul_left (31 * B) hP2
      calc 31 * B * P * 100^3 = 31 * B * (100^3 * P) := by ring
        _ ≤ 31 * B * (101^3 * A) := this
    have h2 : 32 * T * P * 100^3 = 32 * 100^3 * (A*B + 1) := by rw [← hPT]; ring
    have h3 : 31 * B * (101^3 * A) = 31 * 101^3 * (A*B) := by ring
    apply Nat.le_of_mul_le_mul_right _ (by norm_num : 0 < 100^3)
    rw [h2]
    rw [h3] at h1
    omega
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < A)
    have h1 : 32 * T * A ≤ 32 * T * P := Nat.mul_le_mul_left _ hP1
    have h2 : 32 * T * P = 32 * (A*B) + 32 := by rw [mul_assoc, mul_comm T P, hPT]; ring
    have h3 : 33 * B * A = 33 * (A * B) := by ring
    rw [h3]
    omega

theorem expo_le {p q k : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    1 + (p-1)*(q-1) + p*((q-1)*(k-1)) ≤ p*q*k := by
  obtain ⟨a, rfl⟩ : ∃ a, p = a+1 := ⟨p-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, q = b+1 := ⟨q-1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, k = c+1 := ⟨k-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (a*c), Nat.zero_le (a*b*c), Nat.zero_le (b*c), Nat.zero_le (a*b)]

theorem near_of {F X : ℕ} (h1 : X < F) (h2 : 100*F ≤ 101*X) : 31*X ≤ 32*F ∧ 32*F ≤ 33*X := by
  omega

theorem solution_core : ∀ s m : ℕ, 8 ≤ s → Odd m → Squarefree (2^(s*m)+1) →
    ¬ (m = 1 ∨ (∃ p k : ℕ, p.Prime ∧ Odd p ∧ m = p^k) ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ p ≠ q ∧ m = p*q)) →
    ∃ U V W T dU dV dW dT : ℕ, U * (V * (W * T)) = 2^(s*m)+1 ∧
      31 * 2^dU ≤ 32*U ∧ 32*U ≤ 33 * 2^dU ∧
      31 * 2^dV ≤ 32*V ∧ 32*V ≤ 33 * 2^dV ∧
      31 * 2^dW ≤ 32*W ∧ 32*W ≤ 33 * 2^dW ∧
      31 * 2^dT ≤ 32*T ∧ 32*T ≤ 33 * 2^dT ∧
      2^dU < U ∧ 2^dV < V ∧ 2^dW < W := by
  intro s m hs hm _ hshape
  obtain ⟨p, q, k, pp, qp, kp, hpq, hkq, hdvd⟩ := three_primes hm hshape
  have m0 : 0 < m := hm.pos
  have mle : p*q*k ≤ m := Nat.le_of_dvd m0 hdvd
  have pd : p ∣ m := (Dvd.intro (q*k) (by ring)).trans hdvd
  have qd : q ∣ m := (Dvd.intro (p*k) (by ring)).trans hdvd
  have kd : k ∣ m := (Dvd.intro (p*q) (by ring)).trans hdvd
  have po : Odd p := hm.of_dvd_nat pd
  have qo : Odd q := hm.of_dvd_nat qd
  have ko : Odd k := hm.of_dvd_nat kd
  have p3 : 3 ≤ p := by have := pp.two_le; rcases po with ⟨t, ht⟩; omega
  have q3 : 3 ≤ q := by have := qp.two_le; rcases qo with ⟨t, ht⟩; omega
  have k3 : 3 ≤ k := by have := kp.two_le; rcases ko with ⟨t, ht⟩; omega
  obtain ⟨x, hx⟩ : ∃ x, x = 2^s := ⟨_, rfl⟩
  have x256 : 256 ≤ x := by
    rw [hx]
    calc (256:ℕ) = 2^8 := by norm_num
      _ ≤ 2^s := Nat.pow_le_pow_right (by norm_num) hs
  have x1 : 1 ≤ x := by omega
  have xe : Even x := by rw [hx]; exact (Nat.even_pow' (by omega)).mpr even_two
  -- V = Phi(x; p, q)
  obtain ⟨V, hV⟩ := phi_dvd xe x1 po qo ((Nat.coprime_primes pp qp).mpr hpq)
  have hVb := phi_bounds (F := V) x256 p3 q3 (by rw [hV]; ring)
  -- W = Phi(x^p; q, k)
  have ye : Even (x^p) := xe.pow_of_ne_zero (by omega)
  have y1 : 1 ≤ x^p := Nat.one_le_pow _ _ x1
  have y256 : 256 ≤ x^p := le_trans x256 (Nat.le_self_pow (by omega) x)
  obtain ⟨W, hW⟩ := phi_dvd ye y1 qo ko ((Nat.coprime_primes qp kp).mpr (Ne.symm hkq))
  have hWb := phi_bounds (F := W) y256 q3 k3 (by rw [hW]; ring)
  have hW' : (x^(p*q*k)+1)*(x^p+1) = (x^(p*q)+1)*(x^(p*k)+1)*W := by
    simpa only [← pow_mul, mul_assoc] using hW
  -- the cofactor
  obtain ⟨c1, hc1⟩ : x+1 ∣ x^q+1 := by
    simpa only [one_pow] using qo.nat_add_dvd_pow_add_pow x 1
  obtain ⟨c2, hc2⟩ : x+1 ∣ x^(p*k)+1 := by
    simpa only [one_pow] using (po.mul ko).nat_add_dvd_pow_add_pow x 1
  obtain ⟨j, hj⟩ := hdvd
  have jo : Odd j := hm.of_dvd_nat (Dvd.intro_left _ hj.symm)
  obtain ⟨c3, hc3⟩ : x^(p*q*k)+1 ∣ x^m+1 := by
    have := jo.nat_add_dvd_pow_add_pow (x^(p*q*k)) 1
    rwa [one_pow, ← pow_mul, ← hj] at this
  have core : (x+1)*V*W*c1*c2 = x^(p*q*k)+1 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (x+1)^2*(x^p+1)*(x^(p*q)+1) by positivity)
    calc (x+1)*V*W*c1*c2*((x+1)^2*(x^p+1)*(x^(p*q)+1))
        = ((x^p+1)*((x+1)*c1)*V) * ((x^(p*q)+1)*((x+1)*c2)*W) * (x+1) := by ring
      _ = ((x^p+1)*(x^q+1)*V) * ((x^(p*q)+1)*(x^(p*k)+1)*W) * (x+1) := by rw [← hc1, ← hc2]
      _ = ((x^(p*q)+1)*(x+1)) * ((x^(p*q*k)+1)*(x^p+1)) * (x+1) := by rw [← hV, ← hW']
      _ = (x^(p*q*k)+1)*((x+1)^2*(x^p+1)*(x^(p*q)+1)) := by ring
  -- exponents
  obtain ⟨D1, hD1⟩ : ∃ D, D = (p-1)*(q-1) := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D, D = (q-1)*(k-1) := ⟨_, rfl⟩
  rw [← hD1] at hVb
  rw [← hD2] at hWb
  obtain ⟨E, hE⟩ : ∃ E, E = s + s*D1 + s*p*D2 := ⟨_, rfl⟩
  have hsum : E ≤ s*m := by
    rw [hE, hD1, hD2]
    calc s + s*((p-1)*(q-1)) + s*p*((q-1)*(k-1))
        = s*(1 + (p-1)*(q-1) + p*((q-1)*(k-1))) := by ring
      _ ≤ s*(p*q*k) := Nat.mul_le_mul_left _ (expo_le (by omega) (by omega) (by omega))
      _ ≤ s*m := Nat.mul_le_mul_left _ mle
  have eV : 2^(s*D1) = x^D1 := by rw [pow_mul, hx]
  have eW : 2^(s*p*D2) = (x^p)^D2 := by rw [pow_mul, pow_mul, hx]
  have eE : 2^E = x * x^D1 * (x^p)^D2 := by rw [hE, pow_add, pow_add, eV, eW, hx]
  have hP1 : 2^E ≤ (x+1)*V*W := by
    rw [eE]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) hVb.1.le) hWb.1.le
  have hP2 : 100^3 * ((x+1)*V*W) ≤ 101^3 * 2^E := by
    rw [eE]
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 100*(x+1) ≤ 101*x by omega) hVb.2) hWb.2
    calc 100^3 * ((x+1)*V*W) = 100*(x+1) * (100*V) * (100*W) := by ring
      _ ≤ 101*x * (101*x^D1) * (101*(x^p)^D2) := this
      _ = 101^3 * (x * x^D1 * (x^p)^D2) := by ring
  have hPT : (x+1)*V*W * (c1*c2*c3) = 2^(E + (s*m - E)) + 1 := by
    rw [Nat.add_sub_cancel' hsum, pow_mul, ← hx, hc3, ← core]
    ring
  have hE8 : 8 ≤ E + (s*m - E) := by
    rw [Nat.add_sub_cancel' hsum]
    exact hs.trans (Nat.le_mul_of_pos_right s m0)
  have hT := rest_bounds hE8 hP1 hP2 hPT
  have hU := near_of (show x < x+1 by omega) (show 100*(x+1) ≤ 101*x by omega)
  have hVn := near_of hVb.1 hVb.2
  have hWn := near_of hWb.1 hWb.2
  refine ⟨x+1, V, W, c1*c2*c3, s, s*D1, s*p*D2, s*m - E, ?_, ?_⟩
  · rw [pow_mul, ← hx, hc3, ← core]
    ring
  · rw [eV, eW, ← hx]
    exact ⟨hU.1, hU.2, hVn.1, hVn.2, hWn.1, hWn.2, hT.1, hT.2, by omega, hVb.1, hWb.1⟩

end Desk5H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R3_H2_R1.H3 := by
  exact Desk5H3.solution_core
