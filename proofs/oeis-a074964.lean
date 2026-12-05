import OMAStatements.S_oeis_a074964

/-!
# OEIS A074964: k with max sigma(x y) over 1 <= x, y <= k equal to sigma(k^2)

Source: https://oeis.org/A074964
Credit: @PrimordialAA

We prove Reinhard Zumkeller's conjecture that every `k` in A074964 belongs to A066522
(the numbers whose divisors `<= sqrt(k)` form an initial segment `1, 2, ..., m`).

Using the general divisor-replacement inequality
`sigma(d) * sigma(k^2) <= sigma(d^2) * sigma(k^2 / d)` for every `d ∣ k`, we show that
for `p` the smallest prime not dividing `k`:
- if `p >= 17`, three distinct primes `q1 < q2 < q3 < p` (obtained via Bertrand's postulate
  for `p >= 150` and explicit triples for `17 <= p < 150`) give `d = q1 * q2 * q3 ∣ k` and
  `t = d - (d % p)` with `sigma(k * ((k / d) * t)) > sigma(k^2)`;
- if `p = 13`, splitting on `29 ∣ k` eliminates every `k`;
- if `p in {2, 3, 5, 7, 11}`, bounding prime factors and prime-power divisors leaves only
  46 explicit values `k <= 2520`, of which 11 lie in A066522 and the remaining 35 have
  explicit witnesses `y < k` with `sigma(k * y) > sigma(k^2)`.
-/

namespace OMA.P_oeis_a074964

open OMA.S_oeis_a074964

/-! ### Part 1: Elementary `sigma` inequalities and the Replacement Lemma -/

private abbrev σ (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : σ (a * b) = σ a * σ b :=
  (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sigma_pos {n : ℕ} (hn : 0 < n) : 0 < σ n := by
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  have hle : 1 ≤ ∑ d ∈ n.divisors, d :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) h1
  simp only [σ, ArithmeticFunction.sigma_apply, pow_one]
  omega

private lemma sigma_mul_ge (n s : ℕ) (hn : 0 < n) (hs : 0 < s) : s * σ n ≤ σ (n * s) := by
  simp only [σ, ArithmeticFunction.sigma_apply, pow_one]
  have hsub : n.divisors.image (· * s) ⊆ (n * s).divisors := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    rw [Nat.mem_divisors] at hd ⊢
    exact ⟨Nat.mul_dvd_mul_right hd.1 s, (Nat.mul_pos hn hs).ne'⟩
  calc
    s * ∑ d ∈ n.divisors, d = ∑ d ∈ n.divisors, d * s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => mul_comm s d
    _ = ∑ x ∈ n.divisors.image (· * s), x := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hs hab
    _ ≤ ∑ x ∈ (n * s).divisors, x :=
      Finset.sum_le_sum_of_subset hsub

private lemma sigma_prime_pow_mul_sub_one (p e : ℕ) (hp : p.Prime) :
    (p - 1) * σ (p ^ e) = p ^ (e + 1) - 1 := by
  simp only [σ, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero =>
    simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpe : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    have hmul : (p - 1) * p ^ (e + 1) = p ^ (e + 2) - p ^ (e + 1) := by
      rw [Nat.sub_mul, one_mul, ← pow_succ']
    rw [hmul, show e + 1 + 1 = e + 2 from rfl]
    have hle : p ^ (e + 1) ≤ p ^ (e + 2) := Nat.pow_le_pow_right hp.pos (Nat.le_succ _)
    omega

private lemma sigma_prime_pow_eq (p e : ℕ) (hp : p.Prime) :
    σ (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_div_of_mul_eq_right hsub.ne' (sigma_prime_pow_mul_sub_one p e hp)

private lemma sigma_prime_eq (p : ℕ) (hp : p.Prime) : σ p = p + 1 := by
  rw [show p = p ^ 1 from (pow_one p).symm, σ, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

private lemma sigma_prime_sq_eq (p : ℕ) (hp : p.Prime) : σ (p ^ 2) = p ^ 2 + p + 1 := by
  rw [σ, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

private lemma sigma_prime_pow_ge (p e : ℕ) (hp : p.Prime) (he : 1 ≤ e) :
    (p + 1) * p ^ e ≤ p * σ (p ^ e) := by
  have hsub : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have h1 : (p - 1) * ((p + 1) * p ^ e) ≤ (p - 1) * (p * σ (p ^ e)) := by
    have hL : (p - 1) * (p * σ (p ^ e)) = p * ((p - 1) * σ (p ^ e)) := by ring
    rw [hL, sigma_prime_pow_mul_sub_one p e hp]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpe : p ≤ p ^ e := le_trans (by simp) (Nat.pow_le_pow_right hp.pos he)
    have hpe1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    zify [hp1, hpe1]
    have hpow : (p : ℤ) ^ (e + 1) = (p : ℤ) * (p : ℤ) ^ e := by ring
    have hpez : (p : ℤ) ≤ (p : ℤ) ^ e := by exact_mod_cast hpe
    nlinarith
  exact Nat.le_of_mul_le_mul_left h1 hsub

private lemma sigma_prime_pow_drop (q a b : ℕ) (hq : q.Prime) (hba : b ≤ a) :
    σ (q ^ b) * σ (q ^ (2 * a)) ≤ σ (q ^ (2 * b)) * σ (q ^ (2 * a - b)) := by
  have hsub : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hsq : 0 < (q - 1) * (q - 1) := Nat.mul_pos hsub hsub
  apply Nat.le_of_mul_le_mul_left _ hsq
  have hL : (q - 1) * (q - 1) * (σ (q ^ b) * σ (q ^ (2 * a))) =
      ((q - 1) * σ (q ^ b)) * ((q - 1) * σ (q ^ (2 * a))) := by ring
  have hR : (q - 1) * (q - 1) * (σ (q ^ (2 * b)) * σ (q ^ (2 * a - b))) =
      ((q - 1) * σ (q ^ (2 * b))) * ((q - 1) * σ (q ^ (2 * a - b))) := by ring
  rw [hL, hR, sigma_prime_pow_mul_sub_one q b hq, sigma_prime_pow_mul_sub_one q (2 * a) hq,
      sigma_prime_pow_mul_sub_one q (2 * b) hq, sigma_prime_pow_mul_sub_one q (2 * a - b) hq]
  have h1 : 1 ≤ q ^ (b + 1) := Nat.one_le_pow _ _ hq.pos
  have h2 : 1 ≤ q ^ (2 * a + 1) := Nat.one_le_pow _ _ hq.pos
  have h3 : 1 ≤ q ^ (2 * b + 1) := Nat.one_le_pow _ _ hq.pos
  have h4 : 1 ≤ q ^ (2 * a - b + 1) := Nat.one_le_pow _ _ hq.pos
  have hpow1 : q ^ (2 * a + 1) = q ^ (2 * a - b + 1) * q ^ b := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : q ^ (2 * b + 1) = q ^ (b + 1) * q ^ b := by
    rw [← pow_add]
    congr 1
    omega
  have hmono : q ^ (b + 1) ≤ q ^ (2 * a - b + 1) :=
    Nat.pow_le_pow_right hq.pos (by omega)
  have hqb : 1 ≤ q ^ b := Nat.one_le_pow _ _ hq.pos
  zify [h1, h2, h3, h4]
  have hp1z : ((q ^ (2 * a + 1) : ℕ) : ℤ) = (q : ℤ) ^ (2 * a - b + 1) * (q : ℤ) ^ b := by
    exact_mod_cast hpow1
  have hp2z : ((q ^ (2 * b + 1) : ℕ) : ℤ) = (q : ℤ) ^ (b + 1) * (q : ℤ) ^ b := by
    exact_mod_cast hpow2
  have hmz : ((q : ℤ) ^ (b + 1)) ≤ (q : ℤ) ^ (2 * a - b + 1) := by exact_mod_cast hmono
  have hqbz : (1 : ℤ) ≤ (q : ℤ) ^ b := by exact_mod_cast hqb
  push_cast at hp1z hp2z
  nlinarith

private lemma sigma_dvd_sq_le (k : ℕ) :
    ∀ d : ℕ, 0 < k → d ∣ k → σ d * σ (k ^ 2) ≤ σ (d ^ 2) * σ (k ^ 2 / d) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro d hk hd
    by_cases hk1 : k = 1
    · subst hk1
      have hd1 : d = 1 := Nat.dvd_one.mp hd
      subst hd1
      simp
    · set q := k.minFac
      have hq : q.Prime := Nat.minFac_prime hk1
      have hqk : q ∣ k := Nat.minFac_dvd k
      set a := k.factorization q
      have ha : 1 ≤ a := Nat.Prime.factorization_pos_of_dvd hq hk.ne' hqk
      set m := k / q ^ a
      have hqa_dvd : q ^ a ∣ k := Nat.ordProj_dvd k q
      have hk_eq : k = q ^ a * m := (Nat.mul_div_cancel' hqa_dvd).symm
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
        · simp [hm0] at hk_eq; omega
        · exact hm_pos
      have hqm : ¬ q ∣ m := by
        intro h
        have h1 : q ^ (a + 1) ∣ k := by
          rw [hk_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (q ^ a) h
        have h2 : a + 1 ≤ a := (hq.pow_dvd_iff_le_factorization hk.ne').mp h1
        omega
      have hcop_qm : Nat.Coprime q m := (hq.coprime_iff_not_dvd).mpr hqm
      have hm_lt : m < k := by
        have hqa_gt : 1 < q ^ a := one_lt_pow₀ hq.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < q ^ a * m := Nat.mul_lt_mul_of_pos_right hqa_gt hm_pos
          _ = k := hk_eq.symm
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hk
      set b := d.factorization q
      have hba : b ≤ a := (Nat.factorization_le_iff_dvd hd_pos.ne' hk.ne').mpr hd q
      set d' := d / q ^ b
      have hqb_dvd : q ^ b ∣ d := Nat.ordProj_dvd d q
      have hd_eq : d = q ^ b * d' := (Nat.mul_div_cancel' hqb_dvd).symm
      have hqd' : ¬ q ∣ d' := by
        intro h
        have h1 : q ^ (b + 1) ∣ d := by
          rw [hd_eq, pow_succ]
          exact Nat.mul_dvd_mul_left (q ^ b) h
        have h2 : b + 1 ≤ b := (hq.pow_dvd_iff_le_factorization hd_pos.ne').mp h1
        omega
      have hcop_qd' : Nat.Coprime q d' := (hq.coprime_iff_not_dvd).mpr hqd'
      have hd'_dvd : d' ∣ m := by
        have h1 : d' ∣ q ^ a * m := by
          rw [← hk_eq]
          exact dvd_trans (dvd_mul_left d' (q ^ b)) (hd_eq ▸ hd)
        exact (hcop_qd'.symm.pow_right a).dvd_of_dvd_mul_left h1
      have hksq_eq : k ^ 2 = q ^ (2 * a) * m ^ 2 := by
        rw [hk_eq, mul_pow, ← pow_mul, mul_comm a 2]
      have hdsq_eq : d ^ 2 = q ^ (2 * b) * d' ^ 2 := by
        rw [hd_eq, mul_pow, ← pow_mul, mul_comm b 2]
      have hdiv_eq : k ^ 2 / d = q ^ (2 * a - b) * (m ^ 2 / d') := by
        have hd'_msq : d' ∣ m ^ 2 := dvd_trans hd'_dvd (dvd_pow_self m two_ne_zero)
        apply Nat.div_eq_of_eq_mul_left hd_pos
        calc
          k ^ 2 = q ^ (2 * a) * m ^ 2 := hksq_eq
          _ = (q ^ (2 * a - b) * q ^ b) * (m ^ 2 / d' * d') := by
            rw [← pow_add, Nat.sub_add_cancel (by omega), Nat.div_mul_cancel hd'_msq]
          _ = q ^ (2 * a - b) * (m ^ 2 / d') * (q ^ b * d') := by ring
          _ = q ^ (2 * a - b) * (m ^ 2 / d') * d := by rw [← hd_eq]
      have hcop_m2div : Nat.Coprime (q ^ (2 * a - b)) (m ^ 2 / d') := by
        apply Nat.Coprime.pow_left
        have hdiv_dvd : m ^ 2 / d' ∣ m ^ 2 :=
          Nat.div_dvd_of_dvd (dvd_trans hd'_dvd (dvd_pow_self m two_ne_zero))
        exact (hcop_qm.pow_right 2).coprime_dvd_right hdiv_dvd
      have hσd : σ d = σ (q ^ b) * σ d' := by
        rw [hd_eq]; exact sigma_mul_of_coprime (hcop_qd'.pow_left b)
      have hσk2 : σ (k ^ 2) = σ (q ^ (2 * a)) * σ (m ^ 2) := by
        rw [hksq_eq]; exact sigma_mul_of_coprime ((hcop_qm.pow_left (2 * a)).pow_right 2)
      have hσd2 : σ (d ^ 2) = σ (q ^ (2 * b)) * σ (d' ^ 2) := by
        rw [hdsq_eq]; exact sigma_mul_of_coprime ((hcop_qd'.pow_left (2 * b)).pow_right 2)
      have hσdiv : σ (k ^ 2 / d) = σ (q ^ (2 * a - b)) * σ (m ^ 2 / d') := by
        rw [hdiv_eq]; exact sigma_mul_of_coprime hcop_m2div
      rw [hσd, hσk2, hσd2, hσdiv]
      have h1 := sigma_prime_pow_drop q a b hq hba
      have h2 := ih m hm_lt d' hm_pos hd'_dvd
      calc
        (σ (q ^ b) * σ d') * (σ (q ^ (2 * a)) * σ (m ^ 2))
            = (σ (q ^ b) * σ (q ^ (2 * a))) * (σ d' * σ (m ^ 2)) := by ring
        _ ≤ (σ (q ^ (2 * b)) * σ (q ^ (2 * a - b))) * (σ (d' ^ 2) * σ (m ^ 2 / d')) :=
          Nat.mul_le_mul h1 h2
        _ = (σ (q ^ (2 * b)) * σ (d' ^ 2)) * (σ (q ^ (2 * a - b)) * σ (m ^ 2 / d')) := by ring

private lemma not_inA074964_of_dvd_replace {k d t p : ℕ}
    (hk : 0 < k) (hp : p.Prime) (hpk : ¬ p ∣ k) (hd : d ∣ k)
    (ht1 : 1 ≤ t) (htd : t < d) (hpt : p ∣ t)
    (hineq : p * σ (d ^ 2) < (p + 1) * t * σ d) :
    ¬ InA074964 k := by
  intro hA
  set y := (k / d) * t
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hk
  have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd) hd_pos
  have hy1 : 1 ≤ y := Nat.mul_pos hkd_pos ht1
  have hyk : y ≤ k := by
    calc y = (k / d) * t := rfl
      _ ≤ (k / d) * d := Nat.mul_le_mul_left _ htd.le
      _ = k := Nat.div_mul_cancel hd
  have hle : σ (k * y) ≤ σ (k ^ 2) :=
    hA.2 k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) y (Finset.mem_Icc.mpr ⟨hy1, hyk⟩)
  have hky : k * y = (k ^ 2 / d) * t := by
    have h2 : k * (k / d) = k ^ 2 / d := by
      rw [sq, Nat.mul_div_assoc k hd]
    calc k * y = k * ((k / d) * t) := rfl
      _ = (k * (k / d)) * t := by ring
      _ = (k ^ 2 / d) * t := by rw [h2]
  set e := t.factorization p
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpt
  set s := t / p ^ e
  have hpe_dvd : p ^ e ∣ t := Nat.ordProj_dvd t p
  have ht_eq : t = p ^ e * s := (Nat.mul_div_cancel' hpe_dvd).symm
  have hs_pos : 0 < s := by
    rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
    · simp [hs0] at ht_eq; omega
    · exact hs_pos
  have hps : ¬ p ∣ s := by
    intro h
    have h1 : p ^ (e + 1) ∣ t := by
      rw [ht_eq, pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ e) h
    have h2 : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
  have hd_k2 : d ∣ k ^ 2 := dvd_trans hd (dvd_pow_self k two_ne_zero)
  have hk2d_pos : 0 < k ^ 2 / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pow_pos hk) hd_k2) hd_pos
  have hpk2d : ¬ p ∣ k ^ 2 / d := by
    intro h
    have h1 : p ∣ k ^ 2 := dvd_trans h (Nat.div_dvd_of_dvd hd_k2)
    exact hpk (hp.dvd_of_dvd_pow h1)
  have hcop : Nat.Coprime (p ^ e) ((k ^ 2 / d) * s) := by
    apply Nat.Coprime.pow_left
    exact (hp.coprime_iff_not_dvd.mpr hpk2d).mul_right (hp.coprime_iff_not_dvd.mpr hps)
  have hσky_ge : (p + 1) * t * σ (k ^ 2 / d) ≤ p * σ (k * y) := by
    have hre : k * y = p ^ e * ((k ^ 2 / d) * s) := by
      rw [hky, ht_eq]; ring
    rw [hre, sigma_mul_of_coprime hcop]
    have h1 := sigma_prime_pow_ge p e hp he
    have h2 := sigma_mul_ge (k ^ 2 / d) s hk2d_pos hs_pos
    calc
      (p + 1) * t * σ (k ^ 2 / d) = ((p + 1) * p ^ e) * (s * σ (k ^ 2 / d)) := by
        rw [ht_eq]; ring
      _ ≤ (p * σ (p ^ e)) * σ ((k ^ 2 / d) * s) := Nat.mul_le_mul h1 h2
      _ = p * (σ (p ^ e) * σ ((k ^ 2 / d) * s)) := by ring
  have hdrop := sigma_dvd_sq_le k d hk hd
  have hσk2d_pos : 0 < σ (k ^ 2 / d) := sigma_pos hk2d_pos
  have hlt : p * σ d * σ (k ^ 2) < p * σ d * σ (k * y) := by
    calc
      p * σ d * σ (k ^ 2) = p * (σ d * σ (k ^ 2)) := by ring
      _ ≤ p * (σ (d ^ 2) * σ (k ^ 2 / d)) := Nat.mul_le_mul_left p hdrop
      _ = (p * σ (d ^ 2)) * σ (k ^ 2 / d) := by ring
      _ < ((p + 1) * t * σ d) * σ (k ^ 2 / d) := Nat.mul_lt_mul_of_pos_right hineq hσk2d_pos
      _ = σ d * ((p + 1) * t * σ (k ^ 2 / d)) := by ring
      _ ≤ σ d * (p * σ (k * y)) := Nat.mul_le_mul_left (σ d) hσky_ge
      _ = p * σ d * σ (k * y) := by ring
  have hgt : σ (k ^ 2) < σ (k * y) := Nat.lt_of_mul_lt_mul_left hlt
  omega

private lemma not_inA074964_of_dvd_replace_coprime {k d t : ℕ}
    (hk : 0 < k) (hd : d ∣ k) (ht1 : 1 ≤ t) (htd : t < d)
    (hcop : Nat.Coprime k t) (hineq : σ (d ^ 2) < σ t * σ d) :
    ¬ InA074964 k := by
  intro hA
  set y := (k / d) * t
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hk
  have hkd_pos : 0 < k / d := Nat.div_pos (Nat.le_of_dvd hk hd) hd_pos
  have hy1 : 1 ≤ y := Nat.mul_pos hkd_pos ht1
  have hyk : y ≤ k := by
    calc y = (k / d) * t := rfl
      _ ≤ (k / d) * d := Nat.mul_le_mul_left _ htd.le
      _ = k := Nat.div_mul_cancel hd
  have hle : σ (k * y) ≤ σ (k ^ 2) :=
    hA.2 k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) y (Finset.mem_Icc.mpr ⟨hy1, hyk⟩)
  have hky : k * y = (k ^ 2 / d) * t := by
    rw [show y = (k / d) * t from rfl, ← mul_assoc, sq, Nat.mul_div_assoc k hd]
  have hd_k2 : d ∣ k ^ 2 := dvd_trans hd (dvd_pow_self k two_ne_zero)
  have hcop' : Nat.Coprime (k ^ 2 / d) t :=
    (hcop.pow_left 2).coprime_dvd_left (Nat.div_dvd_of_dvd hd_k2)
  have hσky : σ (k * y) = σ (k ^ 2 / d) * σ t := by
    rw [hky]; exact sigma_mul_of_coprime hcop'
  have hdrop := sigma_dvd_sq_le k d hk hd
  have hk2d_pos : 0 < k ^ 2 / d :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pow_pos hk) hd_k2) hd_pos
  have hlt : σ d * σ (k ^ 2) < σ d * σ (k * y) := by
    calc
      σ d * σ (k ^ 2) ≤ σ (d ^ 2) * σ (k ^ 2 / d) := hdrop
      _ < (σ t * σ d) * σ (k ^ 2 / d) := Nat.mul_lt_mul_of_pos_right hineq (sigma_pos hk2d_pos)
      _ = σ d * (σ (k ^ 2 / d) * σ t) := by ring
      _ = σ d * σ (k * y) := by rw [hσky]
  have hgt : σ (k ^ 2) < σ (k * y) := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-! ### Part 2: Fast `sigma` computation via sorted prime-power lists -/

private def prodPow (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun pe acc => pe.1 ^ pe.2 * acc) 1

private def sigmaPow (L : List (ℕ × ℕ)) : ℕ :=
  L.foldr (fun pe acc => ((pe.1 ^ (pe.2 + 1) - 1) / (pe.1 - 1)) * acc) 1

private def isValidFact : List (ℕ × ℕ) → Bool
  | [] => true
  | (p, _) :: rest =>
    p.Prime && rest.all (fun pe => p < pe.1) && isValidFact rest

private lemma coprime_prodPow_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ L : List (ℕ × ℕ), L.all (fun pe => p < pe.1) = true →
      isValidFact L = true → Nat.Coprime p (prodPow L)
  | [], _, _ => Nat.coprime_one_right p
  | (q, e) :: rest, hall, hval => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
    simp only [isValidFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hq : q.Prime := hval.1.1
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr fun h => by
      have := hq.eq_one_or_self_of_dvd p h
      have := hp.one_lt
      omega
    have hcop_rest : Nat.Coprime p (prodPow rest) :=
      coprime_prodPow_of_lt hp rest hall.2 hval.2
    simp only [prodPow, List.foldr_cons]
    exact (hcop_pq.pow_right e).mul_right hcop_rest

private lemma sigma_prodPow :
    ∀ L : List (ℕ × ℕ), isValidFact L = true → σ (prodPow L) = sigmaPow L
  | [], _ => by simp [prodPow, sigmaPow, σ]
  | (p, e) :: rest, hval => by
    simp only [isValidFact, Bool.and_eq_true, decide_eq_true_eq] at hval
    have hp : p.Prime := hval.1.1
    have hcop : Nat.Coprime (p ^ e) (prodPow rest) :=
      (coprime_prodPow_of_lt hp rest hval.1.2 hval.2).pow_left e
    change σ (p ^ e * prodPow rest) = ((p ^ (e + 1) - 1) / (p - 1)) * sigmaPow rest
    rw [sigma_mul_of_coprime hcop, sigma_prime_pow_eq p e hp, sigma_prodPow rest hval.2]

private lemma not_inA074964_of_witness (k y : ℕ) (L1 L2 : List (ℕ × ℕ))
    (hk : 0 < k) (hy1 : 1 ≤ y) (hyk : y ≤ k)
    (hv1 : isValidFact L1 = true) (hv2 : isValidFact L2 = true)
    (heq1 : prodPow L1 = k ^ 2) (heq2 : prodPow L2 = k * y)
    (hlt : sigmaPow L1 < sigmaPow L2) :
    ¬ InA074964 k := by
  intro hA
  have hle : σ (k * y) ≤ σ (k ^ 2) :=
    hA.2 k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩) y (Finset.mem_Icc.mpr ⟨hy1, hyk⟩)
  rw [← heq1, sigma_prodPow L1 hv1] at hle
  rw [← heq2, sigma_prodPow L2 hv2] at hle
  omega

private lemma not_inA074964_of_dvd_list {k d t p : ℕ} (L1 L2 : List (ℕ × ℕ))
    (hk : 0 < k) (hp : p.Prime) (hpk : ¬ p ∣ k) (hd : d ∣ k)
    (ht1 : 1 ≤ t) (htd : t < d) (hpt : p ∣ t)
    (hv1 : isValidFact L1 = true) (hv2 : isValidFact L2 = true)
    (heq1 : prodPow L1 = d ^ 2) (heq2 : prodPow L2 = d)
    (hlt : p * sigmaPow L1 < (p + 1) * t * sigmaPow L2) :
    ¬ InA074964 k := by
  apply not_inA074964_of_dvd_replace hk hp hpk hd ht1 htd hpt
  rw [← heq1, sigma_prodPow L1 hv1, ← heq2, sigma_prodPow L2 hv2]
  exact hlt

/-! ### Part 3: Case `p >= 17` via three primes `< p` and Bertrand's postulate -/

private def smallTriples : List (ℕ × ℕ × ℕ × ℕ) :=
  [(17, 7, 11, 13), (19, 11, 13, 17), (23, 13, 17, 19), (29, 17, 19, 23),
   (31, 19, 23, 29), (37, 23, 29, 31), (41, 29, 31, 37), (43, 31, 37, 41),
   (47, 37, 41, 43), (53, 41, 43, 47), (59, 43, 47, 53), (61, 47, 53, 59),
   (67, 53, 59, 61), (71, 59, 61, 67), (73, 61, 67, 71), (79, 67, 71, 73),
   (83, 71, 73, 79), (89, 73, 79, 83), (97, 79, 83, 89), (101, 83, 89, 97),
   (103, 89, 97, 101), (107, 97, 101, 103), (109, 101, 103, 107), (113, 103, 107, 109),
   (127, 107, 109, 113), (131, 109, 113, 127), (137, 113, 127, 131), (139, 127, 131, 137),
   (149, 131, 137, 139)]

private def isPrimeLt200 (n : ℕ) : Bool :=
  2 ≤ n && n < 200 &&
  (List.range 15).all fun d => d < 2 || n < d * d || n % d != 0

private lemma prime_of_isPrimeLt200 {n : ℕ} (h : isPrimeLt200 n = true) : n.Prime := by
  simp only [isPrimeLt200, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne] at h
  obtain ⟨⟨hn2, hn200⟩, hall⟩ := h
  by_contra hnot
  set r := n.minFac
  have hr_sq : r * r ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_ge2 : 2 ≤ r := hr_prime.two_le
  have hr_lt15 : r < 15 := by nlinarith
  have hr_mod0 : n % r = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases hall r (List.mem_range.mpr hr_lt15) with (h1 | h2) | h3
  · omega
  · omega
  · exact h3 hr_mod0

private def tripleOk (x : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, q1, q2, q3) := x
  isPrimeLt200 q1 && isPrimeLt200 q2 && isPrimeLt200 q3 &&
  q1 < q2 && q2 < q3 && q3 < p &&
  p < q1 * q2 * q3 &&
  p * (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) <
    (p + 1) * (q1 * q2 * q3 - (p - 1)) * (q1 + 1) * (q2 + 1) * (q3 + 1)

private lemma smallTriples_ok : smallTriples.all tripleOk = true := by decide

private def coveredOrComposite (p : ℕ) : Bool :=
  p < 17 ||
  (smallTriples.any fun x => x.1 == p) ||
  p % 2 == 0 || p % 3 == 0 || p % 5 == 0 || p % 7 == 0 || p % 11 == 0

private lemma range150_covered : (List.range 150).all coveredOrComposite = true := by decide

private lemma large_p_ineq (p : ℕ) (h150 : 150 ≤ p) :
    p * ((p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4)) < (p + 1) * (p ^ 2 - 64) * p ^ 4 := by
  have hp_pos : 0 < p := by omega
  have hp2 : 22500 ≤ p ^ 2 := by nlinarith
  have htail : 1344 * p ^ 2 + 4096 ≤ p ^ 4 := by
    have : p ^ 4 = p ^ 2 * p ^ 2 := by ring
    nlinarith
  have hpoly1 : (p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4) ≤ (p ^ 2 + 85) * p ^ 4 := by
    have hL : (p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4) =
        p ^ 6 + 84 * p ^ 4 + 1344 * p ^ 2 + 4096 := by ring
    have hR : (p ^ 2 + 85) * p ^ 4 = p ^ 6 + 85 * p ^ 4 := by ring
    omega
  have hpoly2 : p * (p ^ 2 + 85) < (p + 1) * (p ^ 2 - 64) := by
    have h64p : 64 ≤ p ^ 2 := by nlinarith
    zify [h64p]
    have hp150z : (150 : ℤ) ≤ (p : ℤ) := by exact_mod_cast h150
    nlinarith
  calc
    p * ((p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4))
        ≤ p * ((p ^ 2 + 85) * p ^ 4) := Nat.mul_le_mul_left p hpoly1
    _ = (p * (p ^ 2 + 85)) * p ^ 4 := by ring
    _ < ((p + 1) * (p ^ 2 - 64)) * p ^ 4 :=
      Nat.mul_lt_mul_of_pos_right hpoly2 (Nat.pow_pos hp_pos)

private lemma exists_three_primes_lt_large (p : ℕ) (hp : p.Prime) (h150 : 150 ≤ p) :
    ∃ q1 q2 q3 : ℕ, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧
      q1 < q2 ∧ q2 < q3 ∧ q3 < p ∧ p < q1 * q2 * q3 ∧
      p * (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) <
        (p + 1) * (q1 * q2 * q3 - (p - 1)) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
  have hn3 : (p - 1) / 2 ≠ 0 := by omega
  obtain ⟨q3, hq3p, hq3_gt, hq3_le⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) hn3
  have hq3_lt : q3 < p := by omega
  have h2q3 : p ≤ 2 * q3 := by omega
  have hn2 : (q3 - 1) / 2 ≠ 0 := by omega
  obtain ⟨q2, hq2p, hq2_gt, hq2_le⟩ := Nat.exists_prime_lt_and_le_two_mul ((q3 - 1) / 2) hn2
  have hq2_lt : q2 < q3 := by omega
  have h4q2 : p ≤ 4 * q2 := by omega
  have hn1 : (q2 - 1) / 2 ≠ 0 := by omega
  obtain ⟨q1, hq1p, hq1_gt, hq1_le⟩ := Nat.exists_prime_lt_and_le_two_mul ((q2 - 1) / 2) hn1
  have hq1_lt : q1 < q2 := by omega
  have h8q1 : p ≤ 8 * q1 := by omega
  have h64d : p ^ 3 ≤ 64 * (q1 * q2 * q3) := by
    calc p ^ 3 = p * p * p := by ring
      _ ≤ (8 * q1) * (4 * q2) * (2 * q3) :=
        Nat.mul_le_mul (Nat.mul_le_mul h8q1 h4q2) h2q3
      _ = 64 * (q1 * q2 * q3) := by ring
  have hd_gt_p : p < q1 * q2 * q3 := by
    have hp2 : 64 < p ^ 2 := by nlinarith
    have h64p : 64 * p < p ^ 3 := by
      calc 64 * p < p ^ 2 * p := Nat.mul_lt_mul_of_pos_right hp2 hp.pos
        _ = p ^ 3 := by ring
    omega
  refine ⟨q1, q2, q3, hq1p, hq2p, hq3p, hq1_lt, hq2_lt, hq3_lt, hd_gt_p, ?_⟩
  set d := q1 * q2 * q3
  have hd_pos : 0 < d := Nat.mul_pos (Nat.mul_pos hq1p.pos hq2p.pos) hq3p.pos
  have h1 : (q1 ^ 2 + q1 + 1) * p ^ 2 ≤ q1 * (q1 + 1) * (p ^ 2 + 64) := by
    have : p ^ 2 ≤ 64 * (q1 * (q1 + 1)) := by nlinarith
    nlinarith
  have h2 : (q2 ^ 2 + q2 + 1) * p ^ 2 ≤ q2 * (q2 + 1) * (p ^ 2 + 16) := by
    have : p ^ 2 ≤ 16 * (q2 * (q2 + 1)) := by nlinarith
    nlinarith
  have h3 : (q3 ^ 2 + q3 + 1) * p ^ 2 ≤ q3 * (q3 + 1) * (p ^ 2 + 4) := by
    have : p ^ 2 ≤ 4 * (q3 * (q3 + 1)) := by nlinarith
    nlinarith
  have hprod_le : (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) * p ^ 6 ≤
      d * (q1 + 1) * (q2 + 1) * (q3 + 1) * ((p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4)) := by
    have h12 := Nat.mul_le_mul h1 h2
    have h123 := Nat.mul_le_mul h12 h3
    calc
      (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) * p ^ 6
          = ((q1 ^ 2 + q1 + 1) * p ^ 2) * ((q2 ^ 2 + q2 + 1) * p ^ 2) *
            ((q3 ^ 2 + q3 + 1) * p ^ 2) := by ring
      _ ≤ (q1 * (q1 + 1) * (p ^ 2 + 64)) * (q2 * (q2 + 1) * (p ^ 2 + 16)) *
          (q3 * (q3 + 1) * (p ^ 2 + 4)) := h123
      _ = d * (q1 + 1) * (q2 + 1) * (q3 + 1) *
          ((p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4)) := by
        simp only [d]; ring
  have hd_sub : d * (p ^ 2 - 64) ≤ (d - (p - 1)) * p ^ 2 := by
    have h64p : 64 ≤ p ^ 2 := by nlinarith
    have hsub1 : p - 1 ≤ d := by omega
    have hp1 : 1 ≤ p := hp.one_lt.le
    zify [h64p, hsub1, hp1]
    have h64dz : (p : ℤ) ^ 3 ≤ 64 * (d : ℤ) := by exact_mod_cast h64d
    nlinarith
  have hkey := large_p_ineq p h150
  have hfac_pos : 0 < d * (q1 + 1) * (q2 + 1) * (q3 + 1) := by positivity
  have hfinal : p * (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) * p ^ 6 <
      (p + 1) * (d - (p - 1)) * (q1 + 1) * (q2 + 1) * (q3 + 1) * p ^ 6 := by
    calc
      p * (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) * p ^ 6
          = p * ((q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) * p ^ 6) := by ring
      _ ≤ p * (d * (q1 + 1) * (q2 + 1) * (q3 + 1) *
          ((p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4))) := Nat.mul_le_mul_left p hprod_le
      _ = (d * (q1 + 1) * (q2 + 1) * (q3 + 1)) *
          (p * ((p ^ 2 + 64) * (p ^ 2 + 16) * (p ^ 2 + 4))) := by ring
      _ < (d * (q1 + 1) * (q2 + 1) * (q3 + 1)) *
          ((p + 1) * (p ^ 2 - 64) * p ^ 4) := Nat.mul_lt_mul_of_pos_left hkey hfac_pos
      _ = (p + 1) * (d * (p ^ 2 - 64)) * (q1 + 1) * (q2 + 1) * (q3 + 1) * p ^ 4 := by ring
      _ ≤ (p + 1) * ((d - (p - 1)) * p ^ 2) * (q1 + 1) * (q2 + 1) * (q3 + 1) * p ^ 4 := by
        gcongr
      _ = (p + 1) * (d - (p - 1)) * (q1 + 1) * (q2 + 1) * (q3 + 1) * p ^ 6 := by ring
  exact Nat.lt_of_mul_lt_mul_right hfinal

private lemma exists_three_primes_lt (p : ℕ) (hp : p.Prime) (hp17 : 17 ≤ p) :
    ∃ q1 q2 q3 : ℕ, q1.Prime ∧ q2.Prime ∧ q3.Prime ∧
      q1 < q2 ∧ q2 < q3 ∧ q3 < p ∧ p < q1 * q2 * q3 ∧
      p * (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) <
        (p + 1) * (q1 * q2 * q3 - (p - 1)) * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
  by_cases h150 : p < 150
  · have hcov := List.all_eq_true.mp range150_covered p (List.mem_range.mpr h150)
    have hnot_div : ∀ d : ℕ, d.Prime → d < p → p % d ≠ 0 := fun d hd hlt h0 => by
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
      · exact hd.ne_one h1
      · omega
    have hm2 : p % 2 ≠ 0 := hnot_div 2 (by decide) (by omega)
    have hm3 : p % 3 ≠ 0 := hnot_div 3 (by decide) (by omega)
    have hm5 : p % 5 ≠ 0 := hnot_div 5 (by decide) (by omega)
    have hm7 : p % 7 ≠ 0 := hnot_div 7 (by decide) (by omega)
    have hm11 : p % 11 ≠ 0 := hnot_div 11 (by decide) (by omega)
    simp only [coveredOrComposite, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
      List.any_eq_true] at hcov
    have hex : ∃ x ∈ smallTriples, x.1 = p := by
      rcases hcov with ((((((h | h) | h) | h) | h) | h) | h)
      · omega
      · exact h
      · exact absurd h hm2
      · exact absurd h hm3
      · exact absurd h hm5
      · exact absurd h hm7
      · exact absurd h hm11
    rcases hex with ⟨⟨p', q1, q2, q3⟩, hmem, rfl⟩
    have hok := List.all_eq_true.mp smallTriples_ok (p', q1, q2, q3) hmem
    simp only [tripleOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨q1, q2, q3, prime_of_isPrimeLt200 hok.1.1.1.1.1.1.1,
      prime_of_isPrimeLt200 hok.1.1.1.1.1.1.2, prime_of_isPrimeLt200 hok.1.1.1.1.1.2,
      hok.1.1.1.1.2, hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩
  · push Not at h150
    exact exists_three_primes_lt_large p hp h150

private lemma not_inA074964_of_ge_17 {k p : ℕ} (hk : 0 < k) (hp : p.Prime)
    (hpk : ¬ p ∣ k) (hmin : ∀ q : ℕ, q.Prime → q < p → q ∣ k) (hp17 : 17 ≤ p) :
    ¬ InA074964 k := by
  obtain ⟨q1, q2, q3, hq1, hq2, hq3, h12, h23, h3p, hd_gt_p, hineq⟩ :=
    exists_three_primes_lt p hp hp17
  have hd1 : q1 ∣ k := hmin q1 hq1 (by omega)
  have hd2 : q2 ∣ k := hmin q2 hq2 (by omega)
  have hd3 : q3 ∣ k := hmin q3 hq3 h3p
  have hcop12 : Nat.Coprime q1 q2 := (hq1.coprime_iff_not_dvd).mpr fun h => by
    have := hq2.eq_one_or_self_of_dvd q1 h; have := hq1.one_lt; omega
  have hcop13 : Nat.Coprime q1 q3 := (hq1.coprime_iff_not_dvd).mpr fun h => by
    have := hq3.eq_one_or_self_of_dvd q1 h; have := hq1.one_lt; omega
  have hcop23 : Nat.Coprime q2 q3 := (hq2.coprime_iff_not_dvd).mpr fun h => by
    have := hq3.eq_one_or_self_of_dvd q2 h; have := hq2.one_lt; omega
  set d := q1 * q2 * q3
  have hd_dvd : d ∣ k := (hcop13.mul_left hcop23).mul_dvd_of_dvd_of_dvd
    (hcop12.mul_dvd_of_dvd_of_dvd hd1 hd2) hd3
  set t := d - d % p
  have hmod_pos : 0 < d % p := by
    have hpd : ¬ p ∣ d := fun h => hpk (dvd_trans h hd_dvd)
    exact Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hpd)
  have hmod_le : d % p ≤ p - 1 := by
    have := Nat.mod_lt d hp.pos; omega
  have ht1 : 1 ≤ t := by omega
  have htd : t < d := by omega
  have hpt : p ∣ t := by
    rw [show t = p * (d / p) by have := Nat.div_add_mod d p; omega]
    exact dvd_mul_right p _
  have ht_ge : d - (p - 1) ≤ t := by omega
  have hσd : σ d = (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    simp only [d]
    rw [sigma_mul_of_coprime (hcop13.mul_left hcop23),
        sigma_mul_of_coprime hcop12,
        sigma_prime_eq q1 hq1, sigma_prime_eq q2 hq2, sigma_prime_eq q3 hq3]
  have hσd2 : σ (d ^ 2) = (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) := by
    have hd2_eq : d ^ 2 = (q1 ^ 2 * q2 ^ 2) * q3 ^ 2 := by simp only [d]; ring
    rw [hd2_eq,
        sigma_mul_of_coprime (((hcop13.pow_left 2).mul_left (hcop23.pow_left 2)).pow_right 2),
        sigma_mul_of_coprime ((hcop12.pow_left 2).pow_right 2),
        sigma_prime_sq_eq q1 hq1, sigma_prime_sq_eq q2 hq2, sigma_prime_sq_eq q3 hq3]
  apply not_inA074964_of_dvd_replace hk hp hpk hd_dvd ht1 htd hpt
  rw [hσd, hσd2]
  calc
    p * ((q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1))
        = p * (q1 ^ 2 + q1 + 1) * (q2 ^ 2 + q2 + 1) * (q3 ^ 2 + q3 + 1) := by ring
    _ < (p + 1) * (d - (p - 1)) * (q1 + 1) * (q2 + 1) * (q3 + 1) := hineq
    _ ≤ (p + 1) * t * (q1 + 1) * (q2 + 1) * (q3 + 1) := by gcongr
    _ = (p + 1) * t * ((q1 + 1) * (q2 + 1) * (q3 + 1)) := by ring

/-! ### Part 4: Small primes `p in {2, 3, 5, 7, 11, 13}` and finite survivors -/

private lemma exists_smallest_non_dvd_prime (k : ℕ) (hk : 0 < k) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ k ∧ ∀ q : ℕ, q.Prime → q < p → q ∣ k := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ k := by
    have hfac1 : k.factorial + 1 ≠ 1 := by
      have := Nat.factorial_pos k; omega
    refine ⟨(k.factorial + 1).minFac, Nat.minFac_prime hfac1, ?_⟩
    intro h
    have hle : (k.factorial + 1).minFac ≤ k := Nat.le_of_dvd hk h
    have hfac : (k.factorial + 1).minFac ∣ k.factorial :=
      Nat.dvd_factorial (Nat.minFac_pos _) hle
    have h1 : (k.factorial + 1).minFac ∣ 1 :=
      (Nat.dvd_add_right hfac).mp (Nat.minFac_dvd _)
    exact (Nat.minFac_prime hfac1).not_dvd_one h1
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro q hq hqlt
  by_contra hqk
  exact Nat.find_min hex hqlt ⟨hq, hqk⟩

private lemma not_inA074964_of_prime_dvd_simple {k p q : ℕ}
    (hk : 0 < k) (hp : p.Prime) (hpk : ¬ p ∣ k) (hq : q.Prime) (hqk : q ∣ k)
    (hqp : p < q) (hineq : p * (q ^ 2 + q + 1) < (p + 1) * (q - q % p) * (q + 1)) :
    ¬ InA074964 k := by
  have hmod_pos : 0 < q % p := by
    have hpq : ¬ p ∣ q := fun h => hpk (dvd_trans h hqk)
    exact Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hpq)
  have hmod_lt : q % p < p := Nat.mod_lt q hp.pos
  have ht1 : 1 ≤ q - q % p := by omega
  have htd : q - q % p < q := by omega
  have hpt : p ∣ q - q % p := by
    rw [show q - q % p = p * (q / p) by have := Nat.div_add_mod q p; omega]
    exact dvd_mul_right p _
  apply not_inA074964_of_dvd_replace hk hp hpk hqk ht1 htd hpt
  rw [sigma_prime_eq q hq, sigma_prime_sq_eq q hq]
  exact hineq

private lemma eq_of_primeFactors_subset_four {k a b c d : ℕ} (hk : 0 < k)
    (hsub : k.primeFactors ⊆ {2, 3, 5, 7})
    (ha : k.factorization 2 = a) (hb : k.factorization 3 = b)
    (hc : k.factorization 5 = c) (hd : k.factorization 7 = d) :
    k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  have hprod := Nat.prod_factorization_pow_eq_self hk.ne'
  rw [Finsupp.prod] at hprod
  have hsupp : k.factorization.support ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    simpa [Nat.support_factorization] using hsub
  have heq : ∏ p ∈ k.factorization.support, p ^ k.factorization p =
      ∏ p ∈ ({2, 3, 5, 7} : Finset ℕ), p ^ k.factorization p := by
    apply Finset.prod_subset hsupp
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  rw [heq] at hprod
  simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 7} : Finset ℕ)),
             Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
             Finset.prod_insert (by decide : (5 : ℕ) ∉ ({7} : Finset ℕ)),
             Finset.prod_singleton, ha, hb, hc, hd] at hprod
  linarith [hprod]

private lemma eq_of_primeFactors_subset_four_11 {k a b c e : ℕ} (hk : 0 < k)
    (hsub : k.primeFactors ⊆ {2, 3, 5, 11})
    (ha : k.factorization 2 = a) (hb : k.factorization 3 = b)
    (hc : k.factorization 5 = c) (he : k.factorization 11 = e) :
    k = 2 ^ a * 3 ^ b * 5 ^ c * 11 ^ e := by
  have hprod := Nat.prod_factorization_pow_eq_self hk.ne'
  rw [Finsupp.prod] at hprod
  have hsupp : k.factorization.support ⊆ ({2, 3, 5, 11} : Finset ℕ) := by
    simpa [Nat.support_factorization] using hsub
  have heq : ∏ p ∈ k.factorization.support, p ^ k.factorization p =
      ∏ p ∈ ({2, 3, 5, 11} : Finset ℕ), p ^ k.factorization p := by
    apply Finset.prod_subset hsupp
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  rw [heq] at hprod
  simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 5, 11} : Finset ℕ)),
             Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 11} : Finset ℕ)),
             Finset.prod_insert (by decide : (5 : ℕ) ∉ ({11} : Finset ℕ)),
             Finset.prod_singleton, ha, hb, hc, he] at hprod
  linarith [hprod]

private lemma eq_of_primeFactors_subset_five {k a b c d e : ℕ} (hk : 0 < k)
    (hsub : k.primeFactors ⊆ {2, 3, 7, 13, 19})
    (ha : k.factorization 2 = a) (hb : k.factorization 3 = b)
    (hc : k.factorization 7 = c) (hd : k.factorization 13 = d)
    (he : k.factorization 19 = e) :
    k = 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * 19 ^ e := by
  have hprod := Nat.prod_factorization_pow_eq_self hk.ne'
  rw [Finsupp.prod] at hprod
  have hsupp : k.factorization.support ⊆ ({2, 3, 7, 13, 19} : Finset ℕ) := by
    simpa [Nat.support_factorization] using hsub
  have heq : ∏ p ∈ k.factorization.support, p ^ k.factorization p =
      ∏ p ∈ ({2, 3, 7, 13, 19} : Finset ℕ), p ^ k.factorization p := by
    apply Finset.prod_subset hsupp
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  rw [heq] at hprod
  simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 7, 13, 19} : Finset ℕ)),
             Finset.prod_insert (by decide : (3 : ℕ) ∉ ({7, 13, 19} : Finset ℕ)),
             Finset.prod_insert (by decide : (7 : ℕ) ∉ ({13, 19} : Finset ℕ)),
             Finset.prod_insert (by decide : (13 : ℕ) ∉ ({19} : Finset ℕ)),
             Finset.prod_singleton, ha, hb, hc, hd, he] at hprod
  linarith [hprod]

private lemma eq_of_primeFactors_subset_two {k a b : ℕ} (hk : 0 < k)
    (hsub : k.primeFactors ⊆ {2, 5})
    (ha : k.factorization 2 = a) (hb : k.factorization 5 = b) :
    k = 2 ^ a * 5 ^ b := by
  have hprod := Nat.prod_factorization_pow_eq_self hk.ne'
  rw [Finsupp.prod] at hprod
  have hsupp : k.factorization.support ⊆ ({2, 5} : Finset ℕ) := by
    simpa [Nat.support_factorization] using hsub
  have heq : ∏ p ∈ k.factorization.support, p ^ k.factorization p =
      ∏ p ∈ ({2, 5} : Finset ℕ), p ^ k.factorization p := by
    apply Finset.prod_subset hsupp
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  rw [heq] at hprod
  simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({5} : Finset ℕ)),
             Finset.prod_singleton, ha, hb] at hprod
  linarith [hprod]

private lemma eq_of_primeFactors_subset_one {k a : ℕ} (hk : 0 < k)
    (hsub : k.primeFactors ⊆ {3}) (ha : k.factorization 3 = a) :
    k = 3 ^ a := by
  have hprod := Nat.prod_factorization_pow_eq_self hk.ne'
  rw [Finsupp.prod] at hprod
  have hsupp : k.factorization.support ⊆ ({3} : Finset ℕ) := by
    simpa [Nat.support_factorization] using hsub
  have heq : ∏ p ∈ k.factorization.support, p ^ k.factorization p =
      ∏ p ∈ ({3} : Finset ℕ), p ^ k.factorization p := by
    apply Finset.prod_subset hsupp
    intro x _ hx
    rw [Finsupp.notMem_support_iff.mp hx, pow_zero]
  rw [heq] at hprod
  simp only [Finset.prod_singleton, ha] at hprod
  exact hprod.symm

private lemma case_p13 {k : ℕ} (hk : 0 < k) (h13 : ¬ 13 ∣ k)
    (hmin : ∀ q : ℕ, q.Prime → q < 13 → q ∣ k) : ¬ InA074964 k := by
  have h5 : 5 ∣ k := hmin 5 (by decide) (by decide)
  have h7 : 7 ∣ k := hmin 7 (by decide) (by decide)
  have h11 : 11 ∣ k := hmin 11 (by decide) (by decide)
  by_cases h29 : 29 ∣ k
  · have hd : 2233 ∣ k := by
      have h77 : 77 ∣ k := (by decide : Nat.Coprime 7 11).mul_dvd_of_dvd_of_dvd h7 h11
      exact (by decide : Nat.Coprime 77 29).mul_dvd_of_dvd_of_dvd h77 h29
    exact not_inA074964_of_dvd_list (t := 2223) [(7, 2), (11, 2), (29, 2)] [(7, 1), (11, 1), (29, 1)]
      hk (by decide) h13 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · have hd : 385 ∣ k := by
      have h35 : 35 ∣ k := (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h7
      exact (by decide : Nat.Coprime 35 11).mul_dvd_of_dvd_of_dvd h35 h11
    have hcop : Nat.Coprime k 377 := by
      have hc13 : Nat.Coprime k 13 := ((by decide : Nat.Prime 13).coprime_iff_not_dvd.mpr h13).symm
      have hc29 : Nat.Coprime k 29 := ((by decide : Nat.Prime 29).coprime_iff_not_dvd.mpr h29).symm
      simpa using hc13.mul_right hc29
    apply not_inA074964_of_dvd_replace_coprime hk hd (by decide : 1 ≤ 377) (by decide : 377 < 385) hcop
    have h1 : σ (385 ^ 2) = sigmaPow [(5, 2), (7, 2), (11, 2)] := by
      rw [← sigma_prodPow [(5, 2), (7, 2), (11, 2)] (by decide)]; rfl
    have h2 : σ 377 = sigmaPow [(13, 1), (29, 1)] := by
      rw [← sigma_prodPow [(13, 1), (29, 1)] (by decide)]; rfl
    have h3 : σ 385 = sigmaPow [(5, 1), (7, 1), (11, 1)] := by
      rw [← sigma_prodPow [(5, 1), (7, 1), (11, 1)] (by decide)]; rfl
    rw [h1, h2, h3]
    decide

private lemma case_p11 {k : ℕ} (hA : InA074964 k) (h11 : ¬ 11 ∣ k)
    (hmin : ∀ q : ℕ, q.Prime → q < 11 → q ∣ k) : False := by
  have hk := hA.1
  have h2 : 2 ∣ k := hmin 2 (by decide) (by decide)
  have h3 : 3 ∣ k := hmin 3 (by decide) (by decide)
  have h5 : 5 ∣ k := hmin 5 (by decide) (by decide)
  have h7 : 7 ∣ k := hmin 7 (by decide) (by decide)
  have hno_ge13 : ∀ q : ℕ, q.Prime → 13 ≤ q → ¬ q ∣ k := by
    intro q hq hq13 hqk
    have h35 : 35 ∣ k := (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5 h7
    have hcop35q : Nat.Coprime 35 q := by
      have h5q : Nat.Coprime 5 q := ((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr fun h => by
        have := hq.eq_one_or_self_of_dvd 5 h; omega
      have h7q : Nat.Coprime 7 q := ((by decide : Nat.Prime 7).coprime_iff_not_dvd).mpr fun h => by
        have := hq.eq_one_or_self_of_dvd 7 h; omega
      exact h5q.mul_left h7q
    set d := 35 * q
    have hd : d ∣ k := hcop35q.mul_dvd_of_dvd_of_dvd h35 hqk
    set t := d - d % 11
    have hmod_pos : 0 < d % 11 := by
      have h11d : ¬ 11 ∣ d := fun h => h11 (dvd_trans h hd)
      exact Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp h11d)
    have hmod_le : d % 11 ≤ 10 := by have := Nat.mod_lt d (by decide : 0 < 11); omega
    have ht1 : 1 ≤ t := by omega
    have htd : t < d := by omega
    have h11t : 11 ∣ t := by
      rw [show t = 11 * (d / 11) by have := Nat.div_add_mod d 11; omega]
      exact dvd_mul_right 11 _
    have hσd : σ d = 48 * (q + 1) := by
      rw [show d = 35 * q from rfl, sigma_mul_of_coprime hcop35q, sigma_prime_eq q hq]
      have h35s : σ 35 = 48 := by
        rw [show (35 : ℕ) = prodPow [(5, 1), (7, 1)] from rfl,
            sigma_prodPow [(5, 1), (7, 1)] (by decide)]; rfl
      rw [h35s]
    have hσd2 : σ (d ^ 2) = 1767 * (q ^ 2 + q + 1) := by
      rw [show d ^ 2 = 35 ^ 2 * q ^ 2 by simp only [d]; ring,
          sigma_mul_of_coprime ((hcop35q.pow_left 2).pow_right 2), sigma_prime_sq_eq q hq]
      have h35s : σ (35 ^ 2) = 1767 := by
        rw [show (35 ^ 2 : ℕ) = prodPow [(5, 2), (7, 2)] from rfl,
            sigma_prodPow [(5, 2), (7, 2)] (by decide)]; rfl
      rw [h35s]
    apply not_inA074964_of_dvd_replace hk (by decide) h11 hd ht1 htd h11t _ hA
    rw [hσd, hσd2]
    have ht_ge : 35 * q ≤ t + 10 := by omega
    nlinarith
  have hsub : k.primeFactors ⊆ {2, 3, 5, 7} := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hq13 : 13 ≤ q := by
      have := hqp.two_le
      by_contra hlt
      push Not at hlt
      have hne11 : q ≠ 11 := fun he => h11 (he ▸ hqk)
      interval_cases q <;> first | omega | exact absurd hqp (by decide)
    exact hno_ge13 q hqp hq13 hqk
  have hnot112 : ¬ 112 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 110) [(2, 8), (7, 2)] [(2, 4), (7, 1)]
      hk (by decide) h11 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot135 : ¬ 135 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 132) [(3, 6), (5, 2)] [(3, 3), (5, 1)]
      hk (by decide) h11 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot175 : ¬ 175 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 165) [(5, 4), (7, 2)] [(5, 2), (7, 1)]
      hk (by decide) h11 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot245 : ¬ 245 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 242) [(5, 2), (7, 4)] [(5, 1), (7, 2)]
      hk (by decide) h11 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have ha1 : 1 ≤ k.factorization 2 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h2
  have hb1 : 1 ≤ k.factorization 3 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h3
  have hc1 : 1 ≤ k.factorization 5 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h5
  have hd1 : 1 ≤ k.factorization 7 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h7
  have ha3 : k.factorization 2 ≤ 3 := by
    by_contra h; push Not at h
    have h16 : 2 ^ 4 ∣ k := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hk.ne').mpr h
    exact hnot112 ((by decide : Nat.Coprime 16 7).mul_dvd_of_dvd_of_dvd h16 h7)
  have hb2 : k.factorization 3 ≤ 2 := by
    by_contra h; push Not at h
    have h27 : 3 ^ 3 ∣ k := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hk.ne').mpr h
    exact hnot135 ((by decide : Nat.Coprime 27 5).mul_dvd_of_dvd_of_dvd h27 h5)
  have hc1' : k.factorization 5 ≤ 1 := by
    by_contra h; push Not at h
    have h25 : 5 ^ 2 ∣ k := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hk.ne').mpr h
    exact hnot175 ((by decide : Nat.Coprime 25 7).mul_dvd_of_dvd_of_dvd h25 h7)
  have hd1' : k.factorization 7 ≤ 1 := by
    by_contra h; push Not at h
    have h49 : 7 ^ 2 ∣ k := ((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hk.ne').mpr h
    exact hnot245 ((by decide : Nat.Coprime 5 49).mul_dvd_of_dvd_of_dvd h5 h49)
  set a := k.factorization 2
  set b := k.factorization 3
  set c := k.factorization 5
  set d := k.factorization 7
  have hk_eq : k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d :=
    eq_of_primeFactors_subset_four hk hsub rfl rfl rfl rfl
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d
  · have hk' : k = 210 := by omega
    subst hk'
    exact not_inA074964_of_witness 210 208 [(2, 2), (3, 2), (5, 2), (7, 2)]
      [(2, 5), (3, 1), (5, 1), (7, 1), (13, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  · have hk' : k = 630 := by omega
    subst hk'
    exact not_inA074964_of_witness 630 624 [(2, 2), (3, 4), (5, 2), (7, 2)]
      [(2, 5), (3, 3), (5, 1), (7, 1), (13, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  · have hk' : k = 420 := by omega
    subst hk'
    exact not_inA074964_of_witness 420 396 [(2, 4), (3, 2), (5, 2), (7, 2)]
      [(2, 4), (3, 3), (5, 1), (7, 1), (11, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  · have hk' : k = 1260 := by omega
    subst hk'
    exact not_inA074964_of_witness 1260 1254 [(2, 4), (3, 4), (5, 2), (7, 2)]
      [(2, 3), (3, 3), (5, 1), (7, 1), (11, 1), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  · have hk' : k = 840 := by omega
    subst hk'
    exact not_inA074964_of_witness 840 825 [(2, 6), (3, 2), (5, 2), (7, 2)]
      [(2, 3), (3, 2), (5, 3), (7, 1), (11, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA
  · have hk' : k = 2520 := by omega
    subst hk'
    exact not_inA074964_of_witness 2520 2508 [(2, 6), (3, 4), (5, 2), (7, 2)]
      [(2, 5), (3, 3), (5, 1), (7, 1), (11, 1), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hA

private lemma case_p7 {k : ℕ} (hA : InA074964 k) (h7 : ¬ 7 ∣ k)
    (hmin : ∀ q : ℕ, q.Prime → q < 7 → q ∣ k) : InA066522 k := by
  have hk := hA.1
  have h2 : 2 ∣ k := hmin 2 (by decide) (by decide)
  have h3 : 3 ∣ k := hmin 3 (by decide) (by decide)
  have h5 : 5 ∣ k := hmin 5 (by decide) (by decide)
  have hno_13 : ¬ 13 ∣ k := fun h13 =>
    not_inA074964_of_dvd_list (t := 63) [(5, 2), (13, 2)] [(5, 1), (13, 1)]
      hk (by decide) h7 ((by decide : Nat.Coprime 5 13).mul_dvd_of_dvd_of_dvd h5 h13)
      (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hno_ge17 : ∀ q : ℕ, q.Prime → 17 ≤ q → ¬ q ∣ k := by
    intro q hq hq17 hqk
    have hcop5q : Nat.Coprime 5 q := ((by decide : Nat.Prime 5).coprime_iff_not_dvd).mpr fun h => by
      have := hq.eq_one_or_self_of_dvd 5 h; omega
    set d := 5 * q
    have hd : d ∣ k := hcop5q.mul_dvd_of_dvd_of_dvd h5 hqk
    set t := d - d % 7
    have hmod_pos : 0 < d % 7 := by
      have h7d : ¬ 7 ∣ d := fun h => h7 (dvd_trans h hd)
      exact Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp h7d)
    have hmod_le : d % 7 ≤ 6 := by have := Nat.mod_lt d (by decide : 0 < 7); omega
    have ht1 : 1 ≤ t := by omega
    have htd : t < d := by omega
    have h7t : 7 ∣ t := by
      rw [show t = 7 * (d / 7) by have := Nat.div_add_mod d 7; omega]
      exact dvd_mul_right 7 _
    have hσd : σ d = 6 * (q + 1) := by
      rw [show d = 5 * q from rfl, sigma_mul_of_coprime hcop5q,
          sigma_prime_eq 5 (by decide), sigma_prime_eq q hq]
    have hσd2 : σ (d ^ 2) = 31 * (q ^ 2 + q + 1) := by
      rw [show d ^ 2 = 5 ^ 2 * q ^ 2 by simp only [d]; ring,
          sigma_mul_of_coprime ((hcop5q.pow_left 2).pow_right 2),
          sigma_prime_sq_eq 5 (by decide), sigma_prime_sq_eq q hq]
      ring
    apply not_inA074964_of_dvd_replace hk (by decide) h7 hd ht1 htd h7t _ hA
    rw [hσd, hσd2]
    have ht_ge : 5 * q ≤ t + 6 := by omega
    nlinarith
  have hsub : k.primeFactors ⊆ {2, 3, 5, 11} := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hq17 : 17 ≤ q := by
      have := hqp.two_le
      by_contra hlt
      push Not at hlt
      have hne7 : q ≠ 7 := fun he => h7 (he ▸ hqk)
      have hne13 : q ≠ 13 := fun he => hno_13 (he ▸ hqk)
      interval_cases q <;> first | omega | exact absurd hqp (by decide)
    exact hno_ge17 q hqp hq17 hqk
  have hnot80 : ¬ 80 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 77) [(2, 8), (5, 2)] [(2, 4), (5, 1)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot135 : ¬ 135 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 133) [(3, 6), (5, 2)] [(3, 3), (5, 1)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot125 : ¬ 125 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 119) [(5, 6)] [(5, 3)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot121 : ¬ 121 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 119) [(11, 4)] [(11, 2)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot72 : ¬ 72 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 70) [(2, 6), (3, 4)] [(2, 3), (3, 2)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot88 : ¬ 88 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 84) [(2, 6), (11, 2)] [(2, 3), (11, 1)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot99 : ¬ 99 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 98) [(3, 4), (11, 2)] [(3, 2), (11, 1)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot100 : ¬ 100 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 98) [(2, 4), (5, 4)] [(2, 2), (5, 2)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot225 : ¬ 225 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 224) [(3, 4), (5, 4)] [(3, 2), (5, 2)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot275 : ¬ 275 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 273) [(5, 4), (11, 2)] [(5, 2), (11, 1)]
      hk (by decide) h7 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have ha1 : 1 ≤ k.factorization 2 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h2
  have hb1 : 1 ≤ k.factorization 3 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h3
  have hc1 : 1 ≤ k.factorization 5 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h5
  have ha3 : k.factorization 2 ≤ 3 := by
    by_contra h; push Not at h
    have h16 : 2 ^ 4 ∣ k := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hk.ne').mpr h
    exact hnot80 ((by decide : Nat.Coprime 16 5).mul_dvd_of_dvd_of_dvd h16 h5)
  have hb2 : k.factorization 3 ≤ 2 := by
    by_contra h; push Not at h
    have h27 : 3 ^ 3 ∣ k := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hk.ne').mpr h
    exact hnot135 ((by decide : Nat.Coprime 27 5).mul_dvd_of_dvd_of_dvd h27 h5)
  have hc2 : k.factorization 5 ≤ 2 := by
    by_contra h; push Not at h
    exact hnot125 (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hk.ne').mpr h)
  have he1 : k.factorization 11 ≤ 1 := by
    by_contra h; push Not at h
    exact hnot121 (((by decide : Nat.Prime 11).pow_dvd_iff_le_factorization hk.ne').mpr h)
  set a := k.factorization 2
  set b := k.factorization 3
  set c := k.factorization 5
  set e := k.factorization 11
  have hk_eq : k = 2 ^ a * 3 ^ b * 5 ^ c * 11 ^ e :=
    eq_of_primeFactors_subset_four_11 hk hsub rfl rfl rfl rfl
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases e
  · have hk' : k = 30 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 30 28 [(2, 2), (3, 2), (5, 2)]
      [(2, 3), (3, 1), (5, 1), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 330 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 330 324 [(2, 2), (3, 2), (5, 2), (11, 2)]
      [(2, 3), (3, 5), (5, 1), (11, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 150 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 150 144 [(2, 2), (3, 2), (5, 4)]
      [(2, 5), (3, 3), (5, 2)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exfalso; exact hnot275 (by rw [hk_eq]; decide)
  · have hk' : k = 90 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 90 88 [(2, 2), (3, 4), (5, 2)]
      [(2, 4), (3, 2), (5, 1), (11, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exfalso; exact hnot99 (by rw [hk_eq]; decide)
  · exfalso; exact hnot225 (by rw [hk_eq]; decide)
  · exfalso; exact hnot225 (by rw [hk_eq]; decide)
  · have hk' : k = 60 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 660 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 660 651 [(2, 4), (3, 2), (5, 2), (11, 2)]
      [(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (31, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exfalso; exact hnot100 (by rw [hk_eq]; decide)
  · exfalso; exact hnot100 (by rw [hk_eq]; decide)
  · have hk' : k = 180 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 180 176 [(2, 4), (3, 4), (5, 2)]
      [(2, 6), (3, 2), (5, 1), (11, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exfalso; exact hnot99 (by rw [hk_eq]; decide)
  · exfalso; exact hnot100 (by rw [hk_eq]; decide)
  · exfalso; exact hnot100 (by rw [hk_eq]; decide)
  · have hk' : k = 120 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 120 119 [(2, 6), (3, 2), (5, 2)]
      [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · exfalso; exact hnot88 (by rw [hk_eq]; decide)
  · exfalso; exact hnot100 (by rw [hk_eq]; decide)
  · exfalso; exact hnot100 (by rw [hk_eq]; decide)
  · exfalso; exact hnot72 (by rw [hk_eq]; decide)
  · exfalso; exact hnot72 (by rw [hk_eq]; decide)
  · exfalso; exact hnot72 (by rw [hk_eq]; decide)
  · exfalso; exact hnot72 (by rw [hk_eq]; decide)

private lemma case_p5 {k : ℕ} (hA : InA074964 k) (h5 : ¬ 5 ∣ k)
    (hmin : ∀ q : ℕ, q.Prime → q < 5 → q ∣ k) : InA066522 k := by
  have hk := hA.1
  have h2 : 2 ∣ k := hmin 2 (by decide) (by decide)
  have h3 : 3 ∣ k := hmin 3 (by decide) (by decide)
  have hno_11 : ¬ 11 ∣ k := fun hq =>
    not_inA074964_of_prime_dvd_simple hk (by decide) h5 (by decide) hq (by decide) (by decide) hA
  have hno_17 : ¬ 17 ∣ k := fun hq =>
    not_inA074964_of_prime_dvd_simple hk (by decide) h5 (by decide) hq (by decide) (by decide) hA
  have hno_23 : ¬ 23 ∣ k := fun hq =>
    not_inA074964_of_prime_dvd_simple hk (by decide) h5 (by decide) hq (by decide) (by decide) hA
  have hno_ge29 : ∀ q : ℕ, q.Prime → 29 ≤ q → ¬ q ∣ k := by
    intro q hq hq29 hqk
    apply not_inA074964_of_prime_dvd_simple hk (by decide) h5 hq hqk (by omega) _ hA
    have hmod : q % 5 ≤ 4 := by have := Nat.mod_lt q (by decide : 0 < 5); omega
    have hqsub : q ≤ (q - q % 5) + 4 := by omega
    nlinarith
  have hsub : k.primeFactors ⊆ {2, 3, 7, 13, 19} := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hq29 : 29 ≤ q := by
      have := hqp.two_le
      by_contra hlt
      push Not at hlt
      have hne5 : q ≠ 5 := fun he => h5 (he ▸ hqk)
      have hne11 : q ≠ 11 := fun he => hno_11 (he ▸ hqk)
      have hne17 : q ≠ 17 := fun he => hno_17 (he ▸ hqk)
      have hne23 : q ≠ 23 := fun he => hno_23 (he ▸ hqk)
      interval_cases q <;> first | omega | exact absurd hqp (by decide)
    exact hno_ge29 q hqp hq29 hqk
  have hnot16 : ¬ 16 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 15) [(2, 8)] [(2, 4)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot27 : ¬ 27 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 25) [(3, 6)] [(3, 3)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot49 : ¬ 49 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 45) [(7, 4)] [(7, 2)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot169 : ¬ 169 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 165) [(13, 4)] [(13, 2)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot361 : ¬ 361 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 360) [(19, 4)] [(19, 2)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot91 : ¬ 91 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 90) [(7, 2), (13, 2)] [(7, 1), (13, 1)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot133 : ¬ 133 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 130) [(7, 2), (19, 2)] [(7, 1), (19, 1)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot247 : ¬ 247 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 245) [(13, 2), (19, 2)] [(13, 1), (19, 1)]
      hk (by decide) h5 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have ha1 : 1 ≤ k.factorization 2 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h2
  have hb1 : 1 ≤ k.factorization 3 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h3
  have ha3 : k.factorization 2 ≤ 3 := by
    by_contra h; push Not at h
    exact hnot16 (((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hk.ne').mpr h)
  have hb2 : k.factorization 3 ≤ 2 := by
    by_contra h; push Not at h
    exact hnot27 (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hk.ne').mpr h)
  have hc1 : k.factorization 7 ≤ 1 := by
    by_contra h; push Not at h
    exact hnot49 (((by decide : Nat.Prime 7).pow_dvd_iff_le_factorization hk.ne').mpr h)
  have hd1 : k.factorization 13 ≤ 1 := by
    by_contra h; push Not at h
    exact hnot169 (((by decide : Nat.Prime 13).pow_dvd_iff_le_factorization hk.ne').mpr h)
  have he1 : k.factorization 19 ≤ 1 := by
    by_contra h; push Not at h
    exact hnot361 (((by decide : Nat.Prime 19).pow_dvd_iff_le_factorization hk.ne').mpr h)
  set a := k.factorization 2
  set b := k.factorization 3
  set c := k.factorization 7
  set d := k.factorization 13
  set e := k.factorization 19
  have hk_eq : k = 2 ^ a * 3 ^ b * 7 ^ c * 13 ^ d * 19 ^ e :=
    eq_of_primeFactors_subset_five hk hsub rfl rfl rfl rfl rfl
  have hcde : c + d + e ≤ 1 := by
    by_contra h
    have hcases : (c = 1 ∧ d = 1) ∨ (c = 1 ∧ e = 1) ∨ (d = 1 ∧ e = 1) := by omega
    rcases hcases with ⟨hc', hd'⟩ | ⟨hc', he'⟩ | ⟨hd', he'⟩
    · exact hnot91 (by rw [hk_eq, hc', hd']; exact ⟨2 ^ a * 3 ^ b * 19 ^ e, by ring⟩)
    · exact hnot133 (by rw [hk_eq, hc', he']; exact ⟨2 ^ a * 3 ^ b * 13 ^ d, by ring⟩)
    · exact hnot247 (by rw [hk_eq, hd', he']; exact ⟨2 ^ a * 3 ^ b * 7 ^ c, by ring⟩)
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> interval_cases e
  all_goals try omega
  · have hk' : k = 6 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 114 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 114 112 [(2, 2), (3, 2), (19, 2)]
      [(2, 5), (3, 1), (7, 1), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 78 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 78 76 [(2, 2), (3, 2), (13, 2)]
      [(2, 3), (3, 1), (13, 1), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 42 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 42 40 [(2, 2), (3, 2), (7, 2)]
      [(2, 4), (3, 1), (5, 1), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 18 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 342 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 342 340 [(2, 2), (3, 4), (19, 2)]
      [(2, 3), (3, 2), (5, 1), (17, 1), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 234 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 234 232 [(2, 2), (3, 4), (13, 2)]
      [(2, 4), (3, 2), (13, 1), (29, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 126 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 126 125 [(2, 2), (3, 4), (7, 2)]
      [(2, 1), (3, 2), (5, 3), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 12 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 228 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 228 225 [(2, 4), (3, 2), (19, 2)]
      [(2, 2), (3, 3), (5, 2), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 156 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 156 155 [(2, 4), (3, 2), (13, 2)]
      [(2, 2), (3, 1), (5, 1), (13, 1), (31, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 84 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 84 80 [(2, 4), (3, 2), (7, 2)]
      [(2, 6), (3, 1), (5, 1), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 36 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 36 35 [(2, 4), (3, 4)]
      [(2, 2), (3, 2), (5, 1), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 684 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 684 682 [(2, 4), (3, 4), (19, 2)]
      [(2, 3), (3, 2), (11, 1), (19, 1), (31, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 468 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 468 465 [(2, 4), (3, 4), (13, 2)]
      [(2, 2), (3, 3), (5, 1), (13, 1), (31, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 252 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 252 250 [(2, 4), (3, 4), (7, 2)]
      [(2, 3), (3, 2), (5, 3), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 24 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 456 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 456 455 [(2, 6), (3, 2), (19, 2)]
      [(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 312 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 312 310 [(2, 6), (3, 2), (13, 2)]
      [(2, 4), (3, 1), (5, 1), (13, 1), (31, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 168 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 168 165 [(2, 6), (3, 2), (7, 2)]
      [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 72 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 72 70 [(2, 6), (3, 4)]
      [(2, 4), (3, 2), (5, 1), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 1368 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 1368 1365 [(2, 6), (3, 4), (19, 2)]
      [(2, 3), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 936 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 936 935 [(2, 6), (3, 4), (13, 2)]
      [(2, 3), (3, 2), (5, 1), (11, 1), (13, 1), (17, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 504 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 504 500 [(2, 6), (3, 4), (7, 2)]
      [(2, 5), (3, 2), (5, 3), (7, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma case_p3 {k : ℕ} (hA : InA074964 k) (h3 : ¬ 3 ∣ k) (h2 : 2 ∣ k) : InA066522 k := by
  have hk := hA.1
  have hno_7 : ¬ 7 ∣ k := fun hq =>
    not_inA074964_of_prime_dvd_simple hk (by decide) h3 (by decide) hq (by decide) (by decide) hA
  have hno_ge11 : ∀ q : ℕ, q.Prime → 11 ≤ q → ¬ q ∣ k := by
    intro q hq hq11 hqk
    apply not_inA074964_of_prime_dvd_simple hk (by decide) h3 hq hqk (by omega) _ hA
    have hmod : q % 3 ≤ 2 := by have := Nat.mod_lt q (by decide : 0 < 3); omega
    have hqsub : q ≤ (q - q % 3) + 2 := by omega
    nlinarith
  have hsub : k.primeFactors ⊆ {2, 5} := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    by_contra hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    have hq11 : 11 ≤ q := by
      have := hqp.two_le
      by_contra hlt
      push Not at hlt
      have hne3 : q ≠ 3 := fun he => h3 (he ▸ hqk)
      have hne7 : q ≠ 7 := fun he => hno_7 (he ▸ hqk)
      interval_cases q <;> first | omega | exact absurd hqp (by decide)
    exact hno_ge11 q hqp hq11 hqk
  have hnot16 : ¬ 16 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 15) [(2, 8)] [(2, 4)]
      hk (by decide) h3 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have hnot25 : ¬ 25 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 24) [(5, 4)] [(5, 2)]
      hk (by decide) h3 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have ha1 : 1 ≤ k.factorization 2 := Nat.Prime.factorization_pos_of_dvd (by decide) hk.ne' h2
  have ha3 : k.factorization 2 ≤ 3 := by
    by_contra h; push Not at h
    exact hnot16 (((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hk.ne').mpr h)
  have hb1 : k.factorization 5 ≤ 1 := by
    by_contra h; push Not at h
    exact hnot25 (((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hk.ne').mpr h)
  set a := k.factorization 2
  set b := k.factorization 5
  have hk_eq : k = 2 ^ a * 5 ^ b := eq_of_primeFactors_subset_two hk hsub rfl rfl
  interval_cases a <;> interval_cases b
  · have hk' : k = 2 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 10 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 4 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 20 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 20 18 [(2, 4), (5, 2)]
      [(2, 3), (3, 2), (5, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  · have hk' : k = 8 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 40 := by omega
    subst hk'
    exact absurd hA (not_inA074964_of_witness 40 39 [(2, 6), (5, 2)]
      [(2, 3), (3, 1), (5, 1), (13, 1)]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma case_p2 {k : ℕ} (hA : InA074964 k) (h2 : ¬ 2 ∣ k) : InA066522 k := by
  have hk := hA.1
  have hno_ge5 : ∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ k := by
    intro q hq hq5 hqk
    apply not_inA074964_of_prime_dvd_simple hk (by decide) h2 hq hqk (by omega) _ hA
    have hmod : q % 2 ≤ 1 := by have := Nat.mod_lt q (by decide : 0 < 2); omega
    have hqsub : q ≤ (q - q % 2) + 1 := by omega
    nlinarith
  have hsub : k.primeFactors ⊆ {3} := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    by_contra hnot
    simp only [Finset.mem_singleton] at hnot
    have hq5 : 5 ≤ q := by
      have := hqp.two_le
      by_contra hlt
      push Not at hlt
      have hne2 : q ≠ 2 := fun he => h2 (he ▸ hqk)
      interval_cases q <;> omega
    exact hno_ge5 q hqp hq5 hqk
  have hnot9 : ¬ 9 ∣ k := fun hd =>
    not_inA074964_of_dvd_list (t := 8) [(3, 4)] [(3, 2)]
      hk (by decide) h2 hd (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hA
  have ha1 : k.factorization 3 ≤ 1 := by
    by_contra h; push Not at h
    exact hnot9 (((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hk.ne').mpr h)
  set a := k.factorization 3
  have hk_eq : k = 3 ^ a := eq_of_primeFactors_subset_one hk hsub rfl
  interval_cases a
  · have hk' : k = 1 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩
  · have hk' : k = 3 := by omega
    subst hk'
    exact ⟨by decide, by decide⟩

private theorem main_proof : ∀ k : ℕ, InA074964 k → InA066522 k := by
  intro k hA
  have hk := hA.1
  obtain ⟨p, hp, hpk, hmin⟩ := exists_smallest_non_dvd_prime k hk
  by_cases hp17 : 17 ≤ p
  · exact absurd hA (not_inA074964_of_ge_17 hk hp hpk hmin hp17)
  · push Not at hp17
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exact case_p2 hA hpk
    · exact case_p3 hA hpk (hmin 2 (by decide) (by decide))
    · exact absurd hp (by decide)
    · exact case_p5 hA hpk hmin
    · exact absurd hp (by decide)
    · exact case_p7 hA hpk hmin
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact False.elim (case_p11 hA hpk hmin)
    · exact absurd hp (by decide)
    · exact absurd hA (case_p13 hk hpk hmin)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)

end OMA.P_oeis_a074964

theorem OMA.solution : type_of% @OMA.S_oeis_a074964.main :=
  OMA.P_oeis_a074964.main_proof
