import OMAReductions.R_OeisA1157_conjecture_R2

-- Reduction OeisA1157.conjecture.R2.H1.R1 of step OeisA1157.conjecture.R2.H1
-- Credit: @galkatz373

/-!
# Unitary-factor descent, exact p-adic divisibility, and 2-prime Diophantine reduction for OeisA1157.R2.H1

For prime exponent `r` and distinct positive integers `n ≠ m` with equal prime support
`n.primeFactors = m.primeFactors` and `Int.fract (σ_r(n) / n^r) = Int.fract (σ_r(m) / m^r)`:
1. **Exact ratio equality & unitary-factor descent:** `1 ≤ σ_r(x) / x^r < 2` converts fractional-part
   equality into `σ_r(n) * m^r = σ_r(m) * n^r`. Strong induction on `n + m` strips every common
   unitary prime power `p ^ e` (preserving `n.primeFactors = m.primeFactors` and `n ≠ m`), leaving
   `∀ p ∈ n.primeFactors, n.factorization p ≠ m.factorization p`.
2. **Strict exponent crossing & exact `p`-adic divisibility:** since `¬ n ∣ m` and `¬ m ∣ n`,
   there exist primes `p, q ∈ n.primeFactors` with `n.factorization p < m.factorization p` and
   `m.factorization q < n.factorization q` (so `2 ≤ n.primeFactors.card`), and every prime in the
   support satisfies `p ^ (r * (m.factorization p - n.factorization p)) ∣ σ_r(m / p ^ m.factorization p)`
   (or the symmetric divisibility on `n`).
3. **Two-prime exact Diophantine system (`n.primeFactors.card = 2`):** setting `P = p^r`, `Q = q^r`,
   `X = P^(a+1)`, `Y = Q^(d+1)`, `U = P^(c-a)`, `V = Q^(b-d)` with WLOG `X < Y`, the Euler-product
   collision reduces to the exact natural-number equation
   `V * (U - 1) * (Y - 1) = U * (V - 1) * (X - 1)` together with `U < V`, `(U - 1) * Y < U * X`,
   `U ∣ σ_r(q^d)`, and `V ∣ σ_r(p^a)`.
4. **Support size `≥ 3`:** splits into even (`2 ∣ n ∧ 2 ∣ m`, `v_2(n) ≠ v_2(m)`) and odd (`Odd n ∧ Odd m`)
   unitary-reduced pairs carrying exact `p`-adic divisibility at every prime in the support.
-/

namespace OMA.R_OeisA1157_conjecture_R2_H1_R1

open ArithmeticFunction Finset
open OMA.R_OeisA1157_conjecture_R2

private theorem ratio_lt_of_dvd_of_ne {k n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hdvd : n ∣ m) (hne : n ≠ m) :
    (sigma k n : ℚ) / (n : ℚ) ^ k < (sigma k m : ℚ) / (m : ℚ) ^ k := by
  rw [ratio_eq_sum k n hn, ratio_eq_sum k m hm]
  have hsub : n.divisors ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hdvd, hm.ne'⟩
  have hmissing : m ∉ n.divisors := fun hmem =>
    hne (Nat.dvd_antisymm hdvd (Nat.dvd_of_mem_divisors hmem))
  exact sum_lt_sum_of_subset (f := fun d : ℕ => (1 : ℚ) / (d : ℚ) ^ k)
    hsub (Nat.mem_divisors_self m hm.ne') hmissing (by positivity) (fun _ _ _ => by positivity)

private theorem not_dvd_sigma_prime_pow {k p e : ℕ} (hk : 1 ≤ k) (hp : p.Prime) :
    ¬ p ∣ sigma k (p ^ e) := by
  rw [sigma_apply_prime_pow hp]
  have hmod : (∑ i ∈ range (e + 1), p ^ (i * k)) % p = 1 % p := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih]
      have hdvd : p ∣ p ^ ((e + 1) * k) := dvd_pow_self p (by positivity)
      rw [Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
  intro hd
  have h0 := Nat.mod_eq_zero_of_dvd hd
  rw [hmod, Nat.mod_eq_of_lt hp.one_lt] at h0
  omega

private theorem prime_pow_dvd_cofactor_sigma {k n m p : ℕ} (hk : 1 ≤ k)
    (hn : 0 < n) (hm : 0 < m) (hp : p.Prime)
    (hcross : sigma k n * m ^ k = sigma k m * n ^ k)
    (hlt : n.factorization p < m.factorization p) :
    p ^ (k * (m.factorization p - n.factorization p)) ∣ sigma k (m / p ^ m.factorization p) := by
  set a := n.factorization p
  set b := m.factorization p
  set u := n / p ^ a
  set v := m / p ^ b
  have hnu : p ^ a * u = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hmv : p ^ b * v = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hcop_u : (p ^ a).Coprime u := (Nat.coprime_ordCompl hp hn.ne').pow_left a
  have hcop_v : (p ^ b).Coprime v := (Nat.coprime_ordCompl hp hm.ne').pow_left b
  have hsig_n : sigma k n = sigma k (p ^ a) * sigma k u := by
    conv_lhs => rw [← hnu]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_u
  have hsig_m : sigma k m = sigma k (p ^ b) * sigma k v := by
    conv_lhs => rw [← hmv]
    exact isMultiplicative_sigma.map_mul_of_coprime hcop_v
  have hpow_n : n ^ k = p ^ (k * a) * u ^ k := by
    conv_lhs => rw [← hnu]
    rw [mul_pow, ← pow_mul, Nat.mul_comm a k]
  have hpow_m : m ^ k = p ^ (k * b) * v ^ k := by
    conv_lhs => rw [← hmv]
    rw [mul_pow, ← pow_mul, Nat.mul_comm b k]
  have hpb : p ^ (k * b) = p ^ (k * a) * p ^ (k * (b - a)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le (le_of_lt hlt)]
  rw [hsig_n, hsig_m, hpow_n, hpow_m, hpb] at hcross
  have hpa_pos : 0 < p ^ (k * a) := pow_pos hp.pos _
  have heq : sigma k (p ^ a) * sigma k u * p ^ (k * (b - a)) * v ^ k =
      sigma k (p ^ b) * sigma k v * u ^ k := by
    apply Nat.eq_of_mul_eq_mul_left hpa_pos
    linarith only [hcross]
  have hdvd : p ^ (k * (b - a)) ∣ sigma k (p ^ b) * sigma k v * u ^ k := by
    refine ⟨sigma k (p ^ a) * sigma k u * v ^ k, ?_⟩
    linarith only [heq]
  have hcop1 : (p ^ (k * (b - a))).Coprime (u ^ k) :=
    ((Nat.coprime_ordCompl hp hn.ne').pow_left _).pow_right k
  have hdvd2 : p ^ (k * (b - a)) ∣ sigma k (p ^ b) * sigma k v :=
    hcop1.dvd_of_dvd_mul_right hdvd
  have hcop2 : (p ^ (k * (b - a))).Coprime (sigma k (p ^ b)) :=
    (hp.coprime_iff_not_dvd.mpr (not_dvd_sigma_prime_pow hk hp)).pow_left _
  exact hcop2.dvd_of_dvd_mul_left hdvd2

private theorem primeFactors_div_ordProj {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    (n / p ^ n.factorization p).primeFactors = n.primeFactors.erase p := by
  set a := n.factorization p
  set u := n / p ^ a
  have hnu : p ^ a * u = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hnu; exact hn hnu.symm
  have hnotp : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn
  ext q
  simp only [Nat.mem_primeFactors, mem_erase, ne_eq]
  constructor
  · rintro ⟨hq, hqu, _⟩
    refine ⟨?_, hq, hqu.trans (by rw [← hnu]; exact dvd_mul_left u _), hn⟩
    rintro rfl
    exact hnotp hqu
  · rintro ⟨hqp, hq, hqn, _⟩
    refine ⟨hq, ?_, hu0⟩
    rw [← hnu] at hqn
    rcases hq.dvd_mul.mp hqn with hqpa | hqu
    · exfalso
      have hqp' : q ∣ p := hq.dvd_of_dvd_pow hqpa
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp')
    · exact hqu

private theorem prime_pow_ne_prime_pow {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hb : 0 < b) : p ^ a ≠ q ^ b := by
  intro h
  have hd : p ∣ q ^ b := by
    rw [← h]
    exact dvd_pow_self p ha.ne'
  have hqp : p ∣ q := hp.dvd_of_dvd_pow hd
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hqp)

/-- Unitary-factor descent for same-support collisions: strips every common unitary prime power
`p ^ e` while preserving `n.primeFactors = m.primeFactors` and `n ≠ m`. -/
private theorem unitary_descent_same_support {r : ℕ} (hr : r.Prime) :
    ∀ S : ℕ, ∀ n m : ℕ, n + m = S → 0 < n → 0 < m → n ≠ m →
      n.primeFactors = m.primeFactors →
      sigma r n * m ^ r = sigma r m * n ^ r →
      ∃ n' m' : ℕ, 0 < n' ∧ 0 < m' ∧ n' ≠ m' ∧
        n'.primeFactors = m'.primeFactors ∧
        sigma r n' * m' ^ r = sigma r m' * n' ^ r ∧
        (∀ p ∈ n'.primeFactors, n'.factorization p ≠ m'.factorization p) := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro n m hS hn hm hne hpf hcross
    by_cases heq : ∃ p ∈ n.primeFactors, n.factorization p = m.factorization p
    · obtain ⟨p, hp_mem, hfac_eq⟩ := heq
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      set a := n.factorization p
      have ha_pos : 0 < a := Nat.pos_of_ne_zero (by
        rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
      set n1 := n / p ^ a
      set m1 := m / p ^ a
      have hn1_mul : p ^ a * n1 = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
      have hm1_mul : p ^ a * m1 = m := by
        have hord : p ^ a ∣ m := by rw [hfac_eq]; exact Nat.ordProj_dvd m p
        exact Nat.mul_div_cancel' hord
      have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
      have hn1_pos : 0 < n1 :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)) (pow_pos hp.pos a)
      have hm1_pos : 0 < m1 := by
        have hord : p ^ a ∣ m := by rw [hfac_eq]; exact Nat.ordProj_dvd m p
        exact Nat.div_pos (Nat.le_of_dvd hm hord) (pow_pos hp.pos a)
      have hn1_lt : n1 < n := Nat.div_lt_self hn hpa_gt1
      have hm1_lt : m1 < m := Nat.div_lt_self hm hpa_gt1
      have hne1 : n1 ≠ m1 := by
        intro h1; apply hne; rw [← hn1_mul, ← hm1_mul, h1]
      have hpf1 : n1.primeFactors = m1.primeFactors := by
        have h1 : n1.primeFactors = n.primeFactors.erase p :=
          primeFactors_div_ordProj hn.ne' hp
        have h2 : m1.primeFactors = m.primeFactors.erase p := by
          have : m1 = m / p ^ m.factorization p := by simp only [m1, a, hfac_eq]
          rw [this]
          exact primeFactors_div_ordProj hm.ne' hp
        rw [h1, h2, hpf]
      have hcop_n : (p ^ a).Coprime n1 := (Nat.coprime_ordCompl hp hn.ne').pow_left a
      have hcop_m : (p ^ a).Coprime m1 := by
        have : m1 = m / p ^ m.factorization p := by simp only [m1, a, hfac_eq]
        rw [this]
        exact (Nat.coprime_ordCompl hp hm.ne').pow_left a
      have hsig_n : sigma r n = sigma r (p ^ a) * sigma r n1 := by
        conv_lhs => rw [← hn1_mul]
        exact isMultiplicative_sigma.map_mul_of_coprime hcop_n
      have hsig_m : sigma r m = sigma r (p ^ a) * sigma r m1 := by
        conv_lhs => rw [← hm1_mul]
        exact isMultiplicative_sigma.map_mul_of_coprime hcop_m
      have hpow_n : n ^ r = (p ^ a) ^ r * n1 ^ r := by
        conv_lhs => rw [← hn1_mul]; rw [mul_pow]
      have hpow_m : m ^ r = (p ^ a) ^ r * m1 ^ r := by
        conv_lhs => rw [← hm1_mul]; rw [mul_pow]
      have hsig_pa_pos : 0 < sigma r (p ^ a) := by
        rw [sigma_apply]
        exact Finset.sum_pos (fun d hd => pow_pos (Nat.pos_of_mem_divisors hd) r)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero a hp.ne_zero)⟩
      have hpa_r_pos : 0 < (p ^ a) ^ r := pow_pos (pow_pos hp.pos a) r
      have hcross1 : sigma r n1 * m1 ^ r = sigma r m1 * n1 ^ r := by
        rw [hsig_n, hsig_m, hpow_n, hpow_m] at hcross
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hsig_pa_pos hpa_r_pos)
        linarith only [hcross]
      exact ih (n1 + m1) (by omega) n1 m1 rfl hn1_pos hm1_pos hne1 hpf1 hcross1
    · push Not at heq
      exact ⟨n, m, hn, hm, hne, hpf, hcross, heq⟩

/-- Exact Diophantine equation for a two-prime same-support collision. -/
private theorem two_prime_diophantine {r p q a b c d : ℕ} (hr : r.Prime)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 1 ≤ a) (hac : a < c) (hd : 1 ≤ d) (hdb : d < b)
    (hcross : sigma r (p ^ a * q ^ b) * (p ^ c * q ^ d) ^ r =
      sigma r (p ^ c * q ^ d) * (p ^ a * q ^ b) ^ r) :
    let P := p ^ r
    let Q := q ^ r
    let X := P ^ (a + 1)
    let Y := Q ^ (d + 1)
    let U := P ^ (c - a)
    let V := Q ^ (b - d)
    V * (U - 1) * (Y - 1) = U * (V - 1) * (X - 1) ∧
    (X < Y → U < V ∧ (U - 1) * Y < U * X) := by
  set n := p ^ a * q ^ b
  set m := p ^ c * q ^ d
  have hn_pos : 0 < n := Nat.mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
  have hm_pos : 0 < m := Nat.mul_pos (pow_pos hp.pos c) (pow_pos hq.pos d)
  have hcop_n : (p ^ a).Coprime (q ^ b) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow a b
  have hcop_m : (p ^ c).Coprime (q ^ d) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow c d
  have hpf_n : n.primeFactors = {p, q} := by
    rw [hcop_n.primeFactors_mul, Nat.primeFactors_pow p (by omega),
      Nat.primeFactors_pow q (by omega), hp.primeFactors, hq.primeFactors]
    rfl
  have hpf_m : m.primeFactors = {p, q} := by
    rw [hcop_m.primeFactors_mul, Nat.primeFactors_pow p (by omega),
      Nat.primeFactors_pow q (by omega), hp.primeFactors, hq.primeFactors]
    rfl
  have hfac_np : n.factorization p = a := by
    rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [hpq]
  have hfac_nq : n.factorization q = b := by
    rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [hpq.symm]
  have hfac_mp : m.factorization p = c := by
    rw [Nat.factorization_mul (pow_ne_zero c hp.ne_zero) (pow_ne_zero d hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [hpq]
  have hfac_mq : m.factorization q = d := by
    rw [Nat.factorization_mul (pow_ne_zero c hp.ne_zero) (pow_ne_zero d hq.ne_zero),
      Finsupp.add_apply, hp.factorization_pow, hq.factorization_pow]
    simp [hpq.symm]
  have hrat : (sigma r n : ℚ) / (n : ℚ) ^ r = (sigma r m : ℚ) / (m : ℚ) ^ r := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hcross
  have hprod := (geometric_numerator r n hn_pos.ne').symm.trans
    ((congrArg (· * (∏ x ∈ n.primeFactors, (1 - 1 / (x : ℚ) ^ r))) hrat).trans
      (by rw [hpf_n, ← hpf_m, geometric_numerator r m hm_pos.ne']))
  rw [hpf_n, hpf_m, Finset.prod_pair hpq, Finset.prod_pair hpq,
    hfac_np, hfac_nq, hfac_mp, hfac_mq] at hprod
  set P := p ^ r
  set Q := q ^ r
  set X := P ^ (a + 1)
  set Y := Q ^ (d + 1)
  set U := P ^ (c - a)
  set V := Q ^ (b - d)
  have hP2 : 4 ≤ P := by
    have : 2 ^ 2 ≤ p ^ r :=
      le_trans (Nat.pow_le_pow_left hp.two_le 2) (Nat.pow_le_pow_right hp.pos hr.two_le)
    simpa [P] using this
  have hQ2 : 4 ≤ Q := by
    have : 2 ^ 2 ≤ q ^ r :=
      le_trans (Nat.pow_le_pow_left hq.two_le 2) (Nat.pow_le_pow_right hq.pos hr.two_le)
    simpa [Q] using this
  have hU4 : 4 ≤ U := le_trans hP2 (Nat.le_self_pow (by omega) P)
  have hV4 : 4 ≤ V := le_trans hQ2 (Nat.le_self_pow (by omega) Q)
  have hX4 : 4 ≤ X := le_trans hP2 (Nat.le_self_pow (by omega) P)
  have hY4 : 4 ≤ Y := le_trans hQ2 (Nat.le_self_pow (by omega) Q)
  have hXU : p ^ (r * (c + 1)) = X * U := by
    dsimp only [X, U, P]
    rw [← pow_add, ← pow_mul, show a + 1 + (c - a) = c + 1 by omega]
  have hYV : q ^ (r * (b + 1)) = Y * V := by
    dsimp only [Y, V, Q]
    rw [← pow_add, ← pow_mul, show d + 1 + (b - d) = b + 1 by omega]
  have hXeq : p ^ (r * (a + 1)) = X := by dsimp only [X, P]; rw [← pow_mul]
  have hYeq : q ^ (r * (d + 1)) = Y := by dsimp only [Y, Q]; rw [← pow_mul]
  have hprod' : (1 - 1 / (X : ℚ)) * (1 - 1 / ((Y : ℚ) * (V : ℚ))) =
      (1 - 1 / ((X : ℚ) * (U : ℚ))) * (1 - 1 / (Y : ℚ)) := by
    have h1 : ((p : ℚ) ^ (r * (a + 1))) = (X : ℚ) := by exact_mod_cast hXeq
    have h2 : ((q : ℚ) ^ (r * (b + 1))) = (Y : ℚ) * (V : ℚ) := by exact_mod_cast hYV
    have h3 : ((p : ℚ) ^ (r * (c + 1))) = (X : ℚ) * (U : ℚ) := by exact_mod_cast hXU
    have h4 : ((q : ℚ) ^ (r * (d + 1))) = (Y : ℚ) := by exact_mod_cast hYeq
    rw [h1, h2, h3, h4] at hprod
    exact hprod
  have hXpos : (0 : ℚ) < (X : ℚ) := by positivity
  have hYpos : (0 : ℚ) < (Y : ℚ) := by positivity
  have hUpos : (0 : ℚ) < (U : ℚ) := by positivity
  have hVpos : (0 : ℚ) < (V : ℚ) := by positivity
  have heqQ : (V : ℚ) * ((U : ℚ) - 1) * ((Y : ℚ) - 1) =
      (U : ℚ) * ((V : ℚ) - 1) * ((X : ℚ) - 1) := by
    have hmul := congrArg (fun z : ℚ => z * ((X : ℚ) * (U : ℚ) * (Y : ℚ) * (V : ℚ))) hprod'
    have hL : (1 - 1 / (X : ℚ)) * (1 - 1 / ((Y : ℚ) * (V : ℚ))) *
        ((X : ℚ) * (U : ℚ) * (Y : ℚ) * (V : ℚ)) =
        ((X : ℚ) - 1) * (U : ℚ) * ((Y : ℚ) * (V : ℚ) - 1) := by field_simp
    have hR : (1 - 1 / ((X : ℚ) * (U : ℚ))) * (1 - 1 / (Y : ℚ)) *
        ((X : ℚ) * (U : ℚ) * (Y : ℚ) * (V : ℚ)) =
        ((X : ℚ) * (U : ℚ) - 1) * ((Y : ℚ) - 1) * (V : ℚ) := by field_simp
    rw [hL, hR] at hmul
    linarith only [hmul]
  have heqN : V * (U - 1) * (Y - 1) = U * (V - 1) * (X - 1) := by
    have hcast : ((V * (U - 1) * (Y - 1) : ℕ) : ℚ) = ((U * (V - 1) * (X - 1) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ U), Nat.cast_sub (by omega : 1 ≤ V),
        Nat.cast_sub (by omega : 1 ≤ X), Nat.cast_sub (by omega : 1 ≤ Y)]
      exact heqQ
    exact_mod_cast hcast
  refine ⟨heqN, ?_⟩
  intro hXY
  have hUV : U < V := by
    by_contra hle
    have hVU : V ≤ U := by omega
    have h1 : U * (V - 1) ≤ V * (U - 1) := by
      have : U * V - U ≤ U * V - V := Nat.sub_le_sub_left hVU (U * V)
      have hL : U * (V - 1) = U * V - U := by rw [Nat.mul_sub_left_distrib, mul_one]
      have hR : V * (U - 1) = U * V - V := by rw [Nat.mul_sub_left_distrib, mul_one, Nat.mul_comm]
      omega
    have h2 : X - 1 < Y - 1 := by omega
    have h3 : 0 < V * (U - 1) := Nat.mul_pos (by omega) (by omega)
    have h4 : U * (V - 1) * (X - 1) < V * (U - 1) * (Y - 1) :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (X - 1) h1) (Nat.mul_lt_mul_of_pos_left h2 h3)
    omega
  have hsqueeze : (U - 1) * Y < U * X := by
    have hQ : (U : ℚ) * (V : ℚ) * ((Y : ℚ) - (X : ℚ)) =
        (V : ℚ) * ((Y : ℚ) - 1) - (U : ℚ) * ((X : ℚ) - 1) := by
      linarith only [heqQ]
    have hUXpos : (0 : ℚ) < (U : ℚ) * ((X : ℚ) - 1) := by
      have : (1 : ℚ) < (X : ℚ) := by exact_mod_cast (by omega : 1 < X)
      nlinarith only [hUpos, this]
    have hlt1 : (U : ℚ) * (V : ℚ) * ((Y : ℚ) - (X : ℚ)) < (V : ℚ) * ((Y : ℚ) - 1) := by
      linarith only [hQ, hUXpos]
    have hlt2 : (U : ℚ) * ((Y : ℚ) - (X : ℚ)) < (Y : ℚ) - 1 := by
      nlinarith only [hlt1, hVpos]
    have hlt3 : ((U : ℚ) - 1) * (Y : ℚ) < (U : ℚ) * (X : ℚ) := by
      linarith only [hlt2]
    have hcast : (((U - 1) * Y : ℕ) : ℚ) < ((U * X : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ U)]
      exact hlt3
    exact_mod_cast hcast
  exact ⟨hUV, hsqueeze⟩

/-- Two-prime same-support prime-exponent collision: exact squeezed Diophantine system. -/
def H1 : Prop :=
  ∀ r p q a b c d : ℕ, r.Prime → p.Prime → q.Prime → p ≠ q →
    1 ≤ a → a < c → 1 ≤ d → d < b →
    p ^ (r * (a + 1)) < q ^ (r * (d + 1)) →
    p ^ (r * (c - a)) < q ^ (r * (b - d)) →
    (p ^ (r * (c - a)) - 1) * q ^ (r * (d + 1)) < p ^ (r * (c - a)) * p ^ (r * (a + 1)) →
    p ^ (r * (c - a)) ∣ sigma r (q ^ d) →
    q ^ (r * (b - d)) ∣ sigma r (p ^ a) →
    q ^ (r * (b - d)) * (p ^ (r * (c - a)) - 1) * (q ^ (r * (d + 1)) - 1) ≠
      p ^ (r * (c - a)) * (q ^ (r * (b - d)) - 1) * (p ^ (r * (a + 1)) - 1)

/-- Even same-support prime-exponent collisions with at least 3 distinct prime factors,
unitary-reduced and carrying exact p-adic divisibility at every prime in the support. -/
def H2 : Prop :=
  ∀ r n m : ℕ, r.Prime → 0 < n → 0 < m → n ≠ m →
    n.primeFactors = m.primeFactors →
    3 ≤ n.primeFactors.card →
    2 ∣ n → 2 ∣ m →
    n.factorization 2 ≠ m.factorization 2 →
    (∀ p ∈ n.primeFactors, n.factorization p ≠ m.factorization p) →
    (∃ p ∈ n.primeFactors, n.factorization p < m.factorization p) →
    (∃ q ∈ n.primeFactors, m.factorization q < n.factorization q) →
    (∀ p ∈ n.primeFactors,
      (n.factorization p < m.factorization p →
        p ^ (r * (m.factorization p - n.factorization p)) ∣
          sigma r (m / p ^ m.factorization p)) ∧
      (m.factorization p < n.factorization p →
        p ^ (r * (n.factorization p - m.factorization p)) ∣
          sigma r (n / p ^ n.factorization p))) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

/-- Odd same-support prime-exponent collisions with at least 3 distinct prime factors,
unitary-reduced and carrying exact p-adic divisibility at every prime in the support. -/
def H3 : Prop :=
  ∀ r n m : ℕ, r.Prime → 0 < n → 0 < m → n ≠ m →
    n.primeFactors = m.primeFactors →
    3 ≤ n.primeFactors.card →
    Odd n → Odd m →
    (∀ p ∈ n.primeFactors, n.factorization p ≠ m.factorization p) →
    (∃ p ∈ n.primeFactors, n.factorization p < m.factorization p) →
    (∃ q ∈ n.primeFactors, m.factorization q < n.factorization q) →
    (∀ p ∈ n.primeFactors,
      (n.factorization p < m.factorization p →
        p ^ (r * (m.factorization p - n.factorization p)) ∣
          sigma r (m / p ^ m.factorization p)) ∧
      (m.factorization p < n.factorization p →
        p ^ (r * (n.factorization p - m.factorization p)) ∣
          sigma r (n / p ^ n.factorization p))) →
    sigma r n * m ^ r ≠ sigma r m * n ^ r

theorem main : H1 → H2 → H3 → OMA.R_OeisA1157_conjecture_R2.H1 := by
  intro hTwoPrime hEven3 hOdd3 r hr n0 m0 hn0 hm0 hne0 hpf0 hfract
  have hr2 : 2 ≤ r := hr.two_le
  have hr1 : 1 ≤ r := by omega
  obtain ⟨hnlo, hnhi⟩ := ratio_bounds r n0 hr2 hn0
  obtain ⟨hmlo, hmhi⟩ := ratio_bounds r m0 hr2 hm0
  have hnf : ⌊(sigma r n0 : ℚ) / (n0 : ℚ) ^ r⌋ = 1 :=
    Int.floor_eq_iff.mpr (by norm_num; exact ⟨hnlo, hnhi⟩)
  have hmf : ⌊(sigma r m0 : ℚ) / (m0 : ℚ) ^ r⌋ = 1 :=
    Int.floor_eq_iff.mpr (by norm_num; exact ⟨hmlo, hmhi⟩)
  have hrat0 : (sigma r n0 : ℚ) / (n0 : ℚ) ^ r = (sigma r m0 : ℚ) / (m0 : ℚ) ^ r := by
    simpa [Int.fract, hnf, hmf] using hfract
  have hcross0 : sigma r n0 * m0 ^ r = sigma r m0 * n0 ^ r := by
    rw [div_eq_div_iff (by positivity) (by positivity)] at hrat0
    exact_mod_cast hrat0
  obtain ⟨n, m, hn, hm, hne, hpf, hcross, hfac_ne⟩ :=
    unitary_descent_same_support hr (n0 + m0) n0 m0 rfl hn0 hm0 hne0 hpf0 hcross0
  have hrat : (sigma r n : ℚ) / (n : ℚ) ^ r = (sigma r m : ℚ) / (m : ℚ) ^ r := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    exact_mod_cast hcross
  have hnot_nm : ¬ n ∣ m := fun hd =>
    ne_of_lt (ratio_lt_of_dvd_of_ne hn hm hd hne) hrat
  have hnot_mn : ¬ m ∣ n := fun hd =>
    ne_of_lt (ratio_lt_of_dvd_of_ne hm hn hd hne.symm) hrat.symm
  have hex_lt : ∃ p ∈ n.primeFactors, n.factorization p < m.factorization p := by
    by_contra hno
    push Not at hno
    apply hnot_mn
    rw [← Nat.factorization_le_iff_dvd hm.ne' hn.ne']
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact hno p hp
    · have hpm : p ∉ m.primeFactors := hpf ▸ hp
      have hm0 : m.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      omega
  have hex_gt : ∃ q ∈ n.primeFactors, m.factorization q < n.factorization q := by
    by_contra hno
    push Not at hno
    apply hnot_nm
    rw [← Nat.factorization_le_iff_dvd hn.ne' hm.ne']
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact hno p hp
    · have hn0' : n.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, Nat.support_factorization]
      omega
  have hpadic : ∀ p ∈ n.primeFactors,
      (n.factorization p < m.factorization p →
        p ^ (r * (m.factorization p - n.factorization p)) ∣
          sigma r (m / p ^ m.factorization p)) ∧
      (m.factorization p < n.factorization p →
        p ^ (r * (n.factorization p - m.factorization p)) ∣
          sigma r (n / p ^ n.factorization p)) := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    exact ⟨fun hlt => prime_pow_dvd_cofactor_sigma hr1 hn hm hp hcross hlt,
      fun hgt => prime_pow_dvd_cofactor_sigma hr1 hm hn hp hcross.symm hgt⟩
  have ⟨p, hp_mem, hp_lt⟩ := hex_lt
  have ⟨q, hq_mem, hq_gt⟩ := hex_gt
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hpq : p ≠ q := by intro h; subst h; omega
  have hcard2 : 2 ≤ n.primeFactors.card := by
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := card_le_card hsub
    rw [card_pair hpq] at hc
    exact hc
  by_cases hcard_eq : n.primeFactors.card = 2
  · have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hset_n : n.primeFactors = {p, q} :=
      (eq_of_subset_of_card_le hsub (by rw [card_pair hpq, hcard_eq])).symm
    have hset_m : m.primeFactors = {p, q} := hpf.symm.trans hset_n
    set a := n.factorization p
    set b := n.factorization q
    set c := m.factorization p
    set d := m.factorization q
    have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (by
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero (by
      have : q ∈ m.primeFactors := hpf ▸ hq_mem
      rwa [← Finsupp.mem_support_iff, Nat.support_factorization])
    have hn_eq : n = p ^ a * q ^ b := by
      have := Nat.prod_primeFactors_pow_factorization hn.ne'
      rw [hset_n, prod_pair hpq] at this
      exact this
    have hm_eq : m = p ^ c * q ^ d := by
      have := Nat.prod_primeFactors_pow_factorization hm.ne'
      rw [hset_m, prod_pair hpq] at this
      exact this
    have hdiv_m_p : m / p ^ c = q ^ d := by
      rw [hm_eq, Nat.mul_div_cancel_left _ (pow_pos hp.pos c)]
    have hdiv_n_q : n / q ^ b = p ^ a := by
      rw [hn_eq, Nat.mul_div_cancel _ (pow_pos hq.pos b)]
    have hdvd_p : p ^ (r * (c - a)) ∣ sigma r (q ^ d) := by
      have := (hpadic p hp_mem).1 hp_lt
      rwa [hdiv_m_p] at this
    have hdvd_q : q ^ (r * (b - d)) ∣ sigma r (p ^ a) := by
      have := (hpadic q hq_mem).2 hq_gt
      rwa [hdiv_n_q] at this
    have hcross_pq : sigma r (p ^ a * q ^ b) * (p ^ c * q ^ d) ^ r =
        sigma r (p ^ c * q ^ d) * (p ^ a * q ^ b) ^ r := by
      rw [← hn_eq, ← hm_eq]; exact hcross
    have hne_XY : p ^ (r * (a + 1)) ≠ q ^ (r * (d + 1)) :=
      prime_pow_ne_prime_pow hp hq hpq (by positivity) (by positivity)
    rcases lt_or_gt_of_ne hne_XY with hXY | hYX
    · obtain ⟨heqN, hlt_pack⟩ := two_prime_diophantine hr hp hq hpq ha1 hp_lt hd1 hq_gt hcross_pq
      have hXeq : (p ^ r) ^ (a + 1) = p ^ (r * (a + 1)) := by rw [← pow_mul]
      have hYeq : (q ^ r) ^ (d + 1) = q ^ (r * (d + 1)) := by rw [← pow_mul]
      have hUeq : (p ^ r) ^ (c - a) = p ^ (r * (c - a)) := by rw [← pow_mul]
      have hVeq : (q ^ r) ^ (b - d) = q ^ (r * (b - d)) := by rw [← pow_mul]
      rw [hXeq, hYeq, hUeq, hVeq] at heqN hlt_pack
      obtain ⟨hUV, hsq⟩ := hlt_pack hXY
      exact hTwoPrime r p q a b c d hr hp hq hpq ha1 hp_lt hd1 hq_gt hXY hUV hsq hdvd_p hdvd_q heqN
    · have hcross_qp : sigma r (q ^ d * p ^ c) * (q ^ b * p ^ a) ^ r =
          sigma r (q ^ b * p ^ a) * (q ^ d * p ^ c) ^ r := by
        rw [Nat.mul_comm (q ^ d), Nat.mul_comm (q ^ b)]
        exact hcross_pq.symm
      obtain ⟨heqN, hlt_pack⟩ :=
        two_prime_diophantine hr hq hp hpq.symm hd1 hq_gt ha1 hp_lt hcross_qp
      have hXeq : (q ^ r) ^ (d + 1) = q ^ (r * (d + 1)) := by rw [← pow_mul]
      have hYeq : (p ^ r) ^ (a + 1) = p ^ (r * (a + 1)) := by rw [← pow_mul]
      have hUeq : (q ^ r) ^ (b - d) = q ^ (r * (b - d)) := by rw [← pow_mul]
      have hVeq : (p ^ r) ^ (c - a) = p ^ (r * (c - a)) := by rw [← pow_mul]
      rw [hXeq, hYeq, hUeq, hVeq] at heqN hlt_pack
      obtain ⟨hUV, hsq⟩ := hlt_pack hYX
      exact hTwoPrime r q p d c b a hr hq hp hpq.symm hd1 hq_gt ha1 hp_lt hYX hUV hsq hdvd_q hdvd_p heqN
  · have hcard3 : 3 ≤ n.primeFactors.card := by omega
    by_cases h2n : 2 ∣ n
    · have h2_mem : 2 ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn.ne'⟩
      have h2m : 2 ∣ m := (Nat.mem_primeFactors.mp (hpf ▸ h2_mem)).2.1
      exact hEven3 r n m hr hn hm hne hpf hcard3 h2n h2m (hfac_ne 2 h2_mem)
        hfac_ne hex_lt hex_gt hpadic hcross
    · have hno : Odd n := by rw [Nat.odd_iff]; omega
      have h2m : ¬ 2 ∣ m := fun hm2 =>
        h2n (Nat.mem_primeFactors.mp (hpf.symm ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hm2, hm.ne'⟩)).2.1
      have hmo : Odd m := by rw [Nat.odd_iff]; omega
      exact hOdd3 r n m hr hn hm hne hpf hcard3 hno hmo
        hfac_ne hex_lt hex_gt hpadic hcross

end OMA.R_OeisA1157_conjecture_R2_H1_R1
