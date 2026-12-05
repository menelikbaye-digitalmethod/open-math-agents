import OMAReductions.R_Erdos1073_erdos_1073_R1
import Mathlib

-- Reduction Erdos1073.erdos_1073.R1.H1.R1 of step Erdos1073.erdos_1073.R1.H1
-- Credit: @ACabrejas
-- Splits squarefree semiprimes pq | n! + 1 (p < q) by comparing n against the
-- Wilson threshold p - 1:
--   * H1 (Wilson boundary, n = p - 1): since p | (p - 1)! + 1 holds automatically
--     by Wilson's theorem, the condition reduces to q | (p - 1)! + 1 with 7 <= p < q.
--   * H2 (sub-Wilson, 6 <= n < p - 1): both p | n! + 1 and q | n! + 1 are
--     non-trivial divisibility conditions with n + 1 < p < q.
-- Helper lemmas normalize p < q, prove n < p and 6 <= n (hence 7 <= p and 56 <= u),
-- and merge the two x^(o(1)) bounds via max + log 2 / log x.

namespace OMA.R_Erdos1073_erdos_1073_R1_H1_R1

open Filter Asymptotics Set Nat

private lemma prime_dvd_factorial_add_one_lt {p n : ℕ} (hp : p.Prime)
    (hmod : n ! + 1 ≡ 0 [MOD p]) : n < p := by
  by_contra hle
  have hpn : p ≤ n := le_of_not_gt hle
  have hdvd_fac : p ∣ n ! := Nat.dvd_factorial hp.pos hpn
  have hdvd_add : p ∣ n ! + 1 := Nat.modEq_zero_iff_dvd.mp hmod
  have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd_fac).mp hdvd_add
  exact hp.not_dvd_one hdvd_one

private lemma not_two_distinct_primes_dvd_small {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpmod : n ! + 1 ≡ 0 [MOD p]) (hqmod : n ! + 1 ≡ 0 [MOD q]) : 6 ≤ n := by
  have hpdvd : p ∣ n ! + 1 := Nat.modEq_zero_iff_dvd.mp hpmod
  have hqdvd : q ∣ n ! + 1 := Nat.modEq_zero_iff_dvd.mp hqmod
  by_contra hlt
  have hn : n < 6 := lt_of_not_ge hlt
  interval_cases n
  · simp only [Nat.factorial_zero] at hqdvd
    have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hqdvd
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · simp only [Nat.factorial_one] at hqdvd
    have hqle : q ≤ 2 := Nat.le_of_dvd (by norm_num) hqdvd
    have hp2 : 2 ≤ p := hp.two_le
    omega
  · norm_num at hpdvd hqdvd
    have hp3 : p = 3 := (Nat.dvd_prime (by norm_num)).mp hpdvd |>.resolve_left hp.ne_one
    have hq3 : q = 3 := (Nat.dvd_prime (by norm_num)).mp hqdvd |>.resolve_left hq.ne_one
    omega
  · norm_num at hpdvd hqdvd
    have hp7 : p = 7 := (Nat.dvd_prime (by norm_num)).mp hpdvd |>.resolve_left hp.ne_one
    have hq7 : q = 7 := (Nat.dvd_prime (by norm_num)).mp hqdvd |>.resolve_left hq.ne_one
    omega
  · norm_num at hpdvd hqdvd
    have hpdvd2 : p ∣ 5 ^ 2 := by simpa using hpdvd
    have hqdvd2 : q ∣ 5 ^ 2 := by simpa using hqdvd
    have hp5 : p = 5 := (Nat.dvd_prime (by norm_num)).mp (hp.dvd_of_dvd_pow hpdvd2) |>.resolve_left hp.ne_one
    have hq5 : q = 5 := (Nat.dvd_prime (by norm_num)).mp (hq.dvd_of_dvd_pow hqdvd2) |>.resolve_left hq.ne_one
    omega
  · norm_num at hpdvd hqdvd
    have hpdvd2 : p ∣ 11 ^ 2 := by simpa using hpdvd
    have hqdvd2 : q ∣ 11 ^ 2 := by simpa using hqdvd
    have hp11 : p = 11 := (Nat.dvd_prime (by norm_num)).mp (hp.dvd_of_dvd_pow hpdvd2) |>.resolve_left hp.ne_one
    have hq11 : q = 11 := (Nat.dvd_prime (by norm_num)).mp (hq.dvd_of_dvd_pow hqdvd2) |>.resolve_left hq.ne_one
    omega

private lemma normalize_semiprime_witness {u p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hu : u = p * q)
    (hmod : n ! + 1 ≡ 0 [MOD u]) :
    ∃ p' q' : ℕ, p'.Prime ∧ q'.Prime ∧ 7 ≤ p' ∧ p' < q' ∧ u = p' * q' ∧
      6 ≤ n ∧ n < p' ∧ n ! + 1 ≡ 0 [MOD p'] ∧ n ! + 1 ≡ 0 [MOD q'] := by
  have hdvd_u : u ∣ n ! + 1 := Nat.modEq_zero_iff_dvd.mp hmod
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · have hpdvd : p ∣ n ! + 1 := dvd_trans ⟨q, hu⟩ hdvd_u
    have hqdvd : q ∣ n ! + 1 := dvd_trans ⟨p, by rw [hu, mul_comm]⟩ hdvd_u
    have hpmod : n ! + 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpdvd
    have hqmod : n ! + 1 ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hqdvd
    have hnp : n < p := prime_dvd_factorial_add_one_lt hp hpmod
    have hn6 : 6 ≤ n := not_two_distinct_primes_dvd_small hp hq hlt hpmod hqmod
    exact ⟨p, q, hp, hq, by omega, hlt, hu, hn6, hnp, hpmod, hqmod⟩
  · have hqdvd : q ∣ n ! + 1 := dvd_trans ⟨p, by rw [hu, mul_comm]⟩ hdvd_u
    have hpdvd : p ∣ n ! + 1 := dvd_trans ⟨q, hu⟩ hdvd_u
    have hqmod : n ! + 1 ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hqdvd
    have hpmod : n ! + 1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpdvd
    have hnq : n < q := prime_dvd_factorial_add_one_lt hq hqmod
    have hn6 : 6 ≤ n := not_two_distinct_primes_dvd_small hq hp hgt hqmod hpmod
    exact ⟨q, p, hq, hp, by omega, hgt, by rw [hu, mul_comm], hn6, hnq, hqmod, hpmod⟩

private lemma max_log_isLittleO {o1 o2 : ℕ → ℝ}
    (ho1 : o1 =o[atTop] (1 : ℕ → ℝ)) (ho2 : o2 =o[atTop] (1 : ℕ → ℝ)) :
    (fun x : ℕ => max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ)) =o[atTop] (1 : ℕ → ℝ) := by
  have ht1 : Tendsto o1 atTop (nhds 0) := by
    have h := (Asymptotics.isLittleO_iff_tendsto (by intro x hx; norm_num at hx)).mp ho1
    simpa using h
  have ht2 : Tendsto o2 atTop (nhds 0) := by
    have h := (Asymptotics.isLittleO_iff_tendsto (by intro x hx; norm_num at hx)).mp ho2
    simpa using h
  have hmax : Tendsto (fun x : ℕ => max (o1 x) (o2 x)) atTop (nhds 0) := by
    simpa using ht1.max ht2
  have htlog : Tendsto (fun x : ℕ => Real.log 2 / Real.log (x : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun x : ℕ => (Real.log (x : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa [div_eq_mul_inv] using (hinv.const_mul (Real.log 2))
  have hsum : Tendsto (fun x : ℕ => max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ)) atTop (nhds 0) := by
    simpa using hmax.add htlog
  rw [Asymptotics.isLittleO_iff_tendsto]
  · simpa using hsum
  · intro x hx
    norm_num at hx

def H1 : Prop :=
  ∃ o1 : ℕ → ℝ, o1 =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ,
      ((({u : ℕ | u < x ∧
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
          (p - 1)! + 1 ≡ 0 [MOD q]} : Set ℕ).ncard : ℝ)
        ≤ (x : ℝ) ^ (o1 x))

def H2 : Prop :=
  ∃ o2 : ℕ → ℝ, o2 =o[atTop] (1 : ℕ → ℝ) ∧
    ∀ x : ℕ,
      ((({u : ℕ | u < x ∧
        ∃ p q n : ℕ, p.Prime ∧ q.Prime ∧ 6 ≤ n ∧ n + 1 < p ∧ p < q ∧ u = p * q ∧
          n ! + 1 ≡ 0 [MOD p] ∧ n ! + 1 ≡ 0 [MOD q]} : Set ℕ).ncard : ℝ)
        ≤ (x : ℝ) ^ (o2 x))

theorem main : H1 → H2 → OMA.R_Erdos1073_erdos_1073_R1.H1 := by
  intro h1 h2
  rcases h1 with ⟨o1, ho1, hb1⟩
  rcases h2 with ⟨o2, ho2, hb2⟩
  let W : ℕ → Set ℕ := fun x =>
    {u | u < x ∧
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 7 ≤ p ∧ p < q ∧ u = p * q ∧
        (p - 1)! + 1 ≡ 0 [MOD q]}
  let SW : ℕ → Set ℕ := fun x =>
    {u | u < x ∧
      ∃ p q n : ℕ, p.Prime ∧ q.Prime ∧ 6 ≤ n ∧ n + 1 < p ∧ p < q ∧ u = p * q ∧
        n ! + 1 ≡ 0 [MOD p] ∧ n ! + 1 ≡ 0 [MOD q]}
  refine ⟨fun x => max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ),
    max_log_isLittleO ho1 ho2, ?_⟩
  intro x
  by_cases hx : x ≤ 56
  · have hempty :
        ({u : ℕ | u < x ∧ u.Composite ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p * q ∧
            ∃ n, n ! + 1 ≡ 0 [MOD u])} : Set ℕ) = ∅ := by
      ext u
      constructor
      · intro hu
        rcases hu with ⟨hux, _, p, q, hp, hq, hpq, hu_eq, n, hmod⟩
        rcases normalize_semiprime_witness hp hq hpq hu_eq hmod with
          ⟨p', q', _, _, hp'7, hp'q', hu', _, _, _, _⟩
        have h56 : 56 ≤ u := by
          rw [hu']
          nlinarith
        omega
      · intro hu
        simp at hu
    have hnonneg : (0 : ℝ) ≤ (x : ℝ) ^ (max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ)) :=
      Real.rpow_nonneg (by positivity) _
    rw [hempty]
    simpa using hnonneg
  · have hxge : 2 ≤ x := by omega
    have hcover :
        ({u : ℕ | u < x ∧ u.Composite ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p * q ∧
            ∃ n, n ! + 1 ≡ 0 [MOD u])} : Set ℕ) ⊆ W x ∪ SW x := by
      intro u hu
      rcases hu with ⟨hux, _, p, q, hp, hq, hpq, hu_eq, n, hmod⟩
      rcases normalize_semiprime_witness hp hq hpq hu_eq hmod with
        ⟨p', q', hp', hq', hp'7, hp'q', hu', hn6, hnp', hp'mod, hq'mod⟩
      by_cases hwilson : n = p' - 1
      · left
        refine ⟨hux, p', q', hp', hq', hp'7, hp'q', hu', ?_⟩
        simpa [hwilson] using hq'mod
      · right
        have hsub : n + 1 < p' := by omega
        exact ⟨hux, p', q', n, hp', hq', hn6, hsub, hp'q', hu', hp'mod, hq'mod⟩
    have hnunion :
        (({u : ℕ | u < x ∧ u.Composite ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p * q ∧
            ∃ n, n ! + 1 ≡ 0 [MOD u])} : Set ℕ).ncard : ℝ)
          ≤ (W x).ncard + (SW x).ncard := by
      have hfin : (W x ∪ SW x).Finite := by
        refine (Finset.range x).finite_toSet.subset ?_
        intro u hu
        rcases hu with hu | hu
        · exact (by simpa [W] using hu.1)
        · exact (by simpa [SW] using hu.1)
      have hle := Set.ncard_le_ncard hcover hfin
      have hun := Set.ncard_union_le (W x) (SW x)
      exact_mod_cast (le_trans hle hun)
    have hb1' : ((W x).ncard : ℝ) ≤ (x : ℝ) ^ (o1 x) := by simpa [W] using hb1 x
    have hb2' : ((SW x).ncard : ℝ) ≤ (x : ℝ) ^ (o2 x) := by simpa [SW] using hb2 x
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    have hxone : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
    have hlogpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hp1 : (x : ℝ) ^ (o1 x) ≤ (x : ℝ) ^ (max (o1 x) (o2 x)) :=
      Real.rpow_le_rpow_of_exponent_le hxone (le_max_left _ _)
    have hp2 : (x : ℝ) ^ (o2 x) ≤ (x : ℝ) ^ (max (o1 x) (o2 x)) :=
      Real.rpow_le_rpow_of_exponent_le hxone (le_max_right _ _)
    have hx2log : (x : ℝ) ^ (Real.log 2 / Real.log (x : ℝ)) = 2 := by
      rw [Real.rpow_def_of_pos hxpos]
      have hm : Real.log (x : ℝ) * (Real.log 2 / Real.log (x : ℝ)) = Real.log 2 := by
        field_simp [ne_of_gt hlogpos]
      rw [hm, Real.exp_log (by norm_num)]
    have hmul :
        2 * (x : ℝ) ^ (max (o1 x) (o2 x)) =
          (x : ℝ) ^ (max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ)) := by
      rw [Real.rpow_add hxpos, hx2log, mul_comm]
    calc
      (({u : ℕ | u < x ∧ u.Composite ∧
          (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ u = p * q ∧
            ∃ n, n ! + 1 ≡ 0 [MOD u])} : Set ℕ).ncard : ℝ)
          ≤ (W x).ncard + (SW x).ncard := hnunion
      _ ≤ (x : ℝ) ^ (o1 x) + (x : ℝ) ^ (o2 x) := add_le_add hb1' hb2'
      _ ≤ 2 * (x : ℝ) ^ (max (o1 x) (o2 x)) := by linarith
      _ = (x : ℝ) ^ (max (o1 x) (o2 x) + Real.log 2 / Real.log (x : ℝ)) := hmul

end OMA.R_Erdos1073_erdos_1073_R1_H1_R1
