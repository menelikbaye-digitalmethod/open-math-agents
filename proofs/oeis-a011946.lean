import OMAStatements.S_oeis_a011946

namespace OMA.P_oeis_a011946

open OMA.S_oeis_a011946
open scoped BigOperators
open Classical

/-! ## Section 1: Odd-divisor Mobius inversion and Part B (`A127804`) -/

/-- The target formula `f011946 n = ∑_{d ∣ n, d odd} μ(d) * 2^(n / d - 1)`. -/
private def f011946 (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (n / d - 1)

private lemma odd_divisors_two_mul (n : ℕ) :
    (2 * n).divisors.filter Odd = n.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, h2n⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    have hcop : Nat.Coprime d 2 := Nat.coprime_two_right.mpr hodd
    exact hcop.dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, hn⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hodd⟩

private lemma sum_divisors_moebius_eq (t : ℕ) :
    ∑ d ∈ t.divisors, (ArithmeticFunction.moebius d : ℤ) = if t = 1 then 1 else 0 := by
  have h1 : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) t =
      ∑ d ∈ t.divisors, (ArithmeticFunction.moebius d : ℤ) :=
    ArithmeticFunction.coe_mul_zeta_apply
  rw [← h1, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

/-- Sum of `μ(d)` over odd divisors of `t ≥ 1` is `1` if `t` is a power of 2, and `0` otherwise. -/
private lemma sum_odd_divisors_moebius (t : ℕ) (ht : 1 ≤ t) :
    ∑ d ∈ t.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) =
      if ∃ a : ℕ, t = 2 ^ a then 1 else 0 := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h2 : 2 ∣ t
    · obtain ⟨r, hr⟩ := h2
      have hr1 : 1 ≤ r := by omega
      have hlt : r < t := by omega
      rw [hr, odd_divisors_two_mul r, ih r hlt hr1]
      congr 1
      apply propext
      constructor
      · rintro ⟨a, ha⟩
        exact ⟨a + 1, by rw [pow_succ', ha]⟩
      · rintro ⟨a, ha⟩
        cases a with
        | zero => simp at ha
        | succ a' =>
          rw [pow_succ'] at ha
          exact ⟨a', by omega⟩
    · have hodd : Odd t := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      have hfilt : t.divisors.filter Odd = t.divisors := by
        rw [Finset.filter_eq_self]
        intro d hd
        exact hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
      rw [hfilt, sum_divisors_moebius_eq t]
      congr 1
      apply propext
      constructor
      · intro ht1; exact ⟨0, by simp [ht1]⟩
      · rintro ⟨a, ha⟩
        cases a with
        | zero => simpa using ha
        | succ a' =>
          exfalso; apply h2; rw [ha, pow_succ']; exact dvd_mul_right 2 _

/-- General odd-divisor Mobius inversion: if `g n = ∑_{k ∣ n, Odd (n/k)} f k` for all `n ≥ 1`,
then `f n = ∑_{d ∣ n, Odd d} μ(d) * g (n / d)` for all `n ≥ 1`. -/
private lemma odd_moebius_inversion (f g : ℕ → ℤ)
    (hg : ∀ m : ℕ, 1 ≤ m → g m = ∑ k ∈ m.divisors.filter (fun k => Odd (m / k)), f k) :
    ∀ n : ℕ, 1 ≤ n →
      f n = ∑ d ∈ n.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * g (n / d) := by
  intro n hn
  have h1 : ∑ d ∈ n.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * g (n / d) =
      ∑ d ∈ n.divisors.filter Odd,
        ∑ k ∈ (n / d).divisors.filter (fun k => Odd ((n / d) / k)),
          (ArithmeticFunction.moebius d : ℤ) * f k := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
    have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
    rw [hg (n / d) hnd_pos, Finset.mul_sum]
  rw [h1]
  have hswap :
      (∑ d ∈ n.divisors.filter Odd,
        ∑ k ∈ (n / d).divisors.filter (fun k => Odd ((n / d) / k)),
          (ArithmeticFunction.moebius d : ℤ) * f k) =
      ∑ k ∈ n.divisors.filter (fun k => Odd (n / k)),
        (∑ d ∈ (n / k).divisors, (ArithmeticFunction.moebius d : ℤ)) * f k := by
    have hsum_lhs :
        (∑ d ∈ n.divisors.filter Odd,
          ∑ k ∈ (n / d).divisors.filter (fun k => Odd ((n / d) / k)),
            (ArithmeticFunction.moebius d : ℤ) * f k) =
        ∑ x ∈ (n.divisors.filter Odd).sigma
            (fun d => (n / d).divisors.filter (fun k => Odd ((n / d) / k))),
          (ArithmeticFunction.moebius x.1 : ℤ) * f x.2 :=
      Finset.sum_sigma' _ _ _
    have hsum_rhs :
        (∑ k ∈ n.divisors.filter (fun k => Odd (n / k)),
          (∑ d ∈ (n / k).divisors, (ArithmeticFunction.moebius d : ℤ)) * f k) =
        ∑ x ∈ (n.divisors.filter fun k => Odd (n / k)).sigma (fun k => (n / k).divisors),
          (ArithmeticFunction.moebius x.2 : ℤ) * f x.1 :=
      (Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _).trans (Finset.sum_sigma' _ _ _)
    rw [hsum_lhs, hsum_rhs]
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
      rcases hx with ⟨⟨⟨hdn, hn0⟩, hdodd⟩, ⟨⟨hknd, _⟩, hnd_k_odd⟩⟩
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdn; exact hn0 hdn)
      have hdk : d * k ∣ n := by
        obtain ⟨q, hq⟩ := hknd
        obtain ⟨r, hr⟩ := hdn
        have : n / d = r := by rw [hr, Nat.mul_div_cancel_left _ hd0]
        rw [this] at hq
        exact ⟨q, by rw [hr, hq]; ring⟩
      have hkn : k ∣ n := dvd_trans (dvd_mul_left k d) hdk
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hkn; exact hn0 hkn)
      have hdiv_eq : n / k = d * ((n / d) / k) := by
        rw [Nat.div_div_eq_div_mul]
        have hq := Nat.div_mul_cancel hdk
        have hne : n = k * (d * (n / (d * k))) := by
          calc n = n / (d * k) * (d * k) := hq.symm
            _ = k * (d * (n / (d * k))) := by ring
        conv_lhs => rw [hne]
        rw [Nat.mul_div_cancel_left _ hk0]
      refine ⟨⟨⟨hkn, hn0⟩, ?_⟩, ?_, ?_⟩
      · rw [hdiv_eq]; exact hdodd.mul hnd_k_odd
      · rw [hdiv_eq]; exact dvd_mul_right d _
      · exact Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hkn) hk0)
    · rintro ⟨d₁, k₁⟩ _ ⟨d₂, k₂⟩ _ h
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · rintro ⟨k, d⟩ hy
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hy
      rcases hy with ⟨⟨⟨hkn, hn0⟩, hnk_odd⟩, ⟨hdnk, _⟩⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hkn; exact hn0 hkn)
      have hdk : d * k ∣ n := by
        obtain ⟨q, hq⟩ := hdnk
        obtain ⟨r, hr⟩ := hkn
        have : n / k = r := by rw [hr, Nat.mul_div_cancel_left _ hk0]
        rw [this] at hq
        exact ⟨q, by rw [hr, hq]; ring⟩
      have hdn : d ∣ n := dvd_trans (dvd_mul_right d k) hdk
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdn; exact hn0 hdn)
      have hdodd : Odd d := hnk_odd.of_dvd_nat hdnk
      have hdiv_eq : n / k = d * ((n / d) / k) := by
        rw [Nat.div_div_eq_div_mul]
        have hq := Nat.div_mul_cancel hdk
        have hne : n = k * (d * (n / (d * k))) := by
          calc n = n / (d * k) * (d * k) := hq.symm
            _ = k * (d * (n / (d * k))) := by ring
        conv_lhs => rw [hne]
        rw [Nat.mul_div_cancel_left _ hk0]
      have hknd : k ∣ n / d := by
        obtain ⟨q, hq⟩ := hdk
        exact ⟨q, by
          have : n = d * (k * q) := by rw [hq]; ring
          conv_lhs => rw [this]
          exact Nat.mul_div_cancel_left _ hd0⟩
      have hnd_k_odd : Odd ((n / d) / k) := hnk_odd.of_dvd_nat ⟨d, by rw [hdiv_eq, mul_comm]⟩
      refine ⟨⟨d, k⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨⟨hdn, hn0⟩, hdodd⟩, ⟨⟨hknd, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd0)⟩, hnd_k_odd⟩⟩
    · intro _ _; rfl
  rw [hswap]
  have hsingle :
      (∑ k ∈ n.divisors.filter (fun k => Odd (n / k)),
        (∑ d ∈ (n / k).divisors, (ArithmeticFunction.moebius d : ℤ)) * f k) =
      ∑ k ∈ n.divisors.filter (fun k => Odd (n / k)), (if k = n then f n else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_mem := (Finset.mem_filter.mp hk).1
    have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk_mem
    rw [sum_divisors_moebius_eq (n / k)]
    have hiff : n / k = 1 ↔ k = n := by
      constructor
      · intro hq
        have := Nat.mul_div_cancel' hkn
        rw [hq, mul_one] at this; exact this
      · rintro rfl; exact Nat.div_self (by omega)
    by_cases hkn_eq : k = n
    · rw [if_pos (hiff.mpr hkn_eq), if_pos hkn_eq, one_mul, hkn_eq]
    · rw [if_neg (mt hiff.mp hkn_eq), if_neg hkn_eq, zero_mul]
  rw [hsingle, Finset.sum_ite_eq']
  have hn_in : n ∈ n.divisors.filter (fun k => Odd (n / k)) := by
    simp only [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_rfl, by omega⟩, by rw [Nat.div_self (by omega)]; exact odd_one⟩
  rw [if_pos hn_in]

/-- Standard Mobius inversion on `ℤ`: if `g m = ∑ k ∈ m.divisors, f k` for all `m ≥ 1`, then
`f n = ∑ d ∈ n.divisors, μ(d) * g (n / d)` for all `n ≥ 1`. -/
private lemma full_moebius_inversion (f g : ℕ → ℤ)
    (hg : ∀ m : ℕ, 1 ≤ m → g m = ∑ k ∈ m.divisors, f k) :
    ∀ n : ℕ, 1 ≤ n →
      f n = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * g (n / d) := by
  intro n hn
  let F : ArithmeticFunction ℤ := ⟨fun k => if k = 0 then 0 else f k, by simp⟩
  let G : ArithmeticFunction ℤ := ⟨fun k => if k = 0 then 0 else g k, by simp⟩
  have hGF : G = F * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) := by
    ext m
    cases m with
    | zero => simp [F, G]
    | succ m' =>
      simp only [G, ArithmeticFunction.coe_mk, Nat.succ_ne_zero, ↓reduceIte]
      rw [ArithmeticFunction.coe_mul_zeta_apply, hg (m' + 1) (by omega)]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hk)
      simp [F, hk0]
  have hFG : F = (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * G := by
    rw [hGF, ← mul_assoc, mul_comm (ArithmeticFunction.moebius : ArithmeticFunction ℤ) F,
      mul_assoc, ArithmeticFunction.moebius_mul_coe_zeta, mul_one]
  have hn0 : n ≠ 0 := by omega
  have hval := congrArg (fun h : ArithmeticFunction ℤ => h n) hFG
  simp only [F, ArithmeticFunction.coe_mk, hn0, ↓reduceIte] at hval
  rw [hval, ArithmeticFunction.mul_apply]
  rw [Nat.sum_divisorsAntidiagonal (f := fun d q => (ArithmeticFunction.moebius d : ℤ) * G q)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hq0 : n / d ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)) hd0)
  simp [G, hq0]

private lemma A127804_even (k : ℕ) : A127804 (2 * k) = 2 ^ (2 * k) := by
  cases k with
  | zero => simp [A127804]
  | succ k' =>
    have hne : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
    rw [hne, A127804]
    simp [show ((2 * k' + 1) + 1) % 2 = 0 by omega]

private lemma A127804_odd (k : ℕ) : A127804 (2 * k + 1) = 2 ^ (2 * k + 1) + A127804 k := by
  rw [A127804]
  have hmod : ¬ ((2 * k + 1) % 2 = 0) := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [if_neg hmod, hdiv]

/-- For all `m ≥ 1`, `∑_{k ∣ m} f011946 k = A127804 (m - 1)`. -/
private lemma sum_divisors_f011946 (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors, f011946 k = (A127804 (m - 1) : ℤ) := by
  have hrewrite :
      ∑ k ∈ m.divisors, f011946 k =
        ∑ q ∈ m.divisors,
          (if ∃ a : ℕ, m / q = 2 ^ a then (1 : ℤ) else 0) * (2 : ℤ) ^ (q - 1) := by
    simp only [f011946]
    have hstep :
        (∑ k ∈ m.divisors,
          ∑ d ∈ k.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (k / d - 1)) =
        ∑ q ∈ m.divisors,
          (∑ d ∈ (m / q).divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ)) *
            (2 : ℤ) ^ (q - 1) := by
      have hlhs_s :
          (∑ k ∈ m.divisors,
            ∑ d ∈ k.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (k / d - 1)) =
          ∑ x ∈ m.divisors.sigma (fun k => k.divisors.filter Odd),
            (ArithmeticFunction.moebius x.2 : ℤ) * (2 : ℤ) ^ (x.1 / x.2 - 1) :=
        Finset.sum_sigma' _ _ _
      have hrhs_s :
          (∑ q ∈ m.divisors,
            (∑ d ∈ (m / q).divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ)) *
              (2 : ℤ) ^ (q - 1)) =
          ∑ x ∈ m.divisors.sigma (fun q => (m / q).divisors.filter Odd),
            (ArithmeticFunction.moebius x.2 : ℤ) * (2 : ℤ) ^ (x.1 - 1) :=
        (Finset.sum_congr rfl fun q _ => Finset.sum_mul _ _ _).trans (Finset.sum_sigma' _ _ _)
      rw [hlhs_s, hrhs_s]
      refine Finset.sum_bij (fun x _ => ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨k, d⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
        rcases hx with ⟨⟨hkm, hm0⟩, ⟨⟨hdk, hk0⟩, hdodd⟩⟩
        have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hdk; exact hk0 hdk)
        have hq_dvd_k : k / d ∣ k := Nat.div_dvd_of_dvd hdk
        have hqm : k / d ∣ m := dvd_trans hq_dvd_k hkm
        have hq0 : 0 < k / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk) hd0
        have hdmq : d ∣ m / (k / d) := by
          obtain ⟨r, hr⟩ := hkm
          have hk_eq : k = (k / d) * d := (Nat.div_mul_cancel hdk).symm
          refine ⟨r, ?_⟩
          have hm_eq : m = (k / d) * (d * r) := by
            calc m = k * r := hr
              _ = ((k / d) * d) * r := congrArg (· * r) hk_eq
              _ = (k / d) * (d * r) := by ring
          conv_lhs => rw [hm_eq]
          exact Nat.mul_div_cancel_left _ hq0
        exact ⟨⟨hqm, hm0⟩, ⟨⟨hdmq, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq0)⟩, hdodd⟩⟩
      · rintro ⟨k₁, d₁⟩ hx₁ ⟨k₂, d₂⟩ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hx₁ hx₂
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨hq, hd⟩
        have hk1 : k₁ = k₁ / d₁ * d₁ := (Nat.div_mul_cancel hx₁.2.1.1).symm
        have hk2 : k₂ = k₂ / d₂ * d₂ := (Nat.div_mul_cancel hx₂.2.1.1).symm
        have hk : k₁ = k₂ := by rw [hk1, hk2, hq, hd]
        exact Sigma.ext hk (heq_of_eq hd)
      · rintro ⟨q, d⟩ hy
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hy
        rcases hy with ⟨⟨hqm, hm0⟩, ⟨⟨hdmq, hmq0⟩, hdodd⟩⟩
        have hq0 : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hqm; exact hm0 hqm)
        have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp only [zero_dvd_iff] at hdmq; exact hmq0 hdmq)
        have hqd_dvd : q * d ∣ m := by
          obtain ⟨r, hr⟩ := hdmq
          obtain ⟨s, hs⟩ := hqm
          have : m / q = s := by rw [hs, Nat.mul_div_cancel_left _ hq0]
          rw [this] at hr
          exact ⟨r, by rw [hs, hr]; ring⟩
        refine ⟨⟨q * d, d⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨hqd_dvd, hm0⟩, ⟨⟨dvd_mul_left d q, by positivity⟩, hdodd⟩⟩
        · simp [Nat.mul_div_cancel _ hd0]
      · intro _ _; rfl
    rw [hstep]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq_pos : 0 < q := Nat.pos_of_mem_divisors hq
    have hmq_pos : 1 ≤ m / q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hq)) hq_pos
    rw [sum_odd_divisors_moebius (m / q) hmq_pos]
  rw [hrewrite]
  clear hrewrite
  revert hm
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases h2 : 2 ∣ m
    · obtain ⟨r, hr⟩ := h2
      have hr1 : 1 ≤ r := by omega
      have hlt : r < m := by omega
      have hsplit :
          (∑ q ∈ m.divisors, (if ∃ a : ℕ, m / q = 2 ^ a then (1 : ℤ) else 0) * (2 : ℤ) ^ (q - 1)) =
          (2 : ℤ) ^ (m - 1) +
            ∑ q ∈ r.divisors, (if ∃ a : ℕ, r / q = 2 ^ a then (1 : ℤ) else 0) * (2 : ℤ) ^ (q - 1) := by
        have hlhs :
            (∑ q ∈ m.divisors, (if ∃ a : ℕ, m / q = 2 ^ a then (1 : ℤ) else 0) * (2 : ℤ) ^ (q - 1)) =
            ∑ q ∈ m.divisors.filter (fun q => ∃ a : ℕ, m / q = 2 ^ a), (2 : ℤ) ^ (q - 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        have hrhs :
            (∑ q ∈ r.divisors, (if ∃ a : ℕ, r / q = 2 ^ a then (1 : ℤ) else 0) * (2 : ℤ) ^ (q - 1)) =
            ∑ q ∈ r.divisors.filter (fun q => ∃ a : ℕ, r / q = 2 ^ a), (2 : ℤ) ^ (q - 1) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
        rw [hlhs, hrhs]
        have hset :
            m.divisors.filter (fun q => ∃ a : ℕ, m / q = 2 ^ a) =
              insert m (r.divisors.filter (fun q => ∃ a : ℕ, r / q = 2 ^ a)) := by
          ext q
          simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hqm, hm0⟩, ⟨a, ha⟩⟩
            cases a with
            | zero =>
              left
              have hq1 : m / q = 1 := by simpa using ha
              have := Nat.mul_div_cancel' hqm
              rw [hq1, mul_one] at this; exact this
            | succ a' =>
              right
              have hq_pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hqm; exact hm0 hqm)
              have hmq : q * (2 * 2 ^ a') = 2 * r := by
                have := Nat.mul_div_cancel' hqm
                rw [ha, pow_succ'] at this
                linarith
              have hqr : q * 2 ^ a' = r := by linarith
              refine ⟨⟨⟨2 ^ a', hqr.symm⟩, by omega⟩, ⟨a', ?_⟩⟩
              conv_lhs => rw [← hqr]
              exact Nat.mul_div_cancel_left _ hq_pos
          · rintro (rfl | ⟨⟨hqr, hr0⟩, ⟨a', ha'⟩⟩)
            · exact ⟨⟨dvd_rfl, by omega⟩, ⟨0, by rw [Nat.div_self (by omega)]; rfl⟩⟩
            · have hq_pos : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at hqr; exact hr0 hqr)
              have hqr_eq : q * 2 ^ a' = r := by
                have := Nat.mul_div_cancel' hqr; rw [ha'] at this; exact this
              have hqm : q ∣ m := by rw [hr]; exact dvd_mul_of_dvd_right hqr 2
              refine ⟨⟨hqm, by omega⟩, ⟨a' + 1, ?_⟩⟩
              have hm_eq : m = q * 2 ^ (a' + 1) := by rw [hr, pow_succ', ← hqr_eq]; ring
              conv_lhs => rw [hm_eq]
              exact Nat.mul_div_cancel_left _ hq_pos
        have hnotmem : m ∉ r.divisors.filter (fun q => ∃ a : ℕ, r / q = 2 ^ a) := by
          intro h
          have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h).1)
          omega
        rw [hset, Finset.sum_insert hnotmem]
      rw [hsplit, ih r hlt hr1]
      have hm_sub : m - 1 = 2 * (r - 1) + 1 := by omega
      rw [hm_sub, A127804_odd (r - 1)]
      push_cast; rfl
    · have hodd : Odd m := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
      have hsingle :
          (∑ q ∈ m.divisors, (if ∃ a : ℕ, m / q = 2 ^ a then (1 : ℤ) else 0) * (2 : ℤ) ^ (q - 1)) =
          ∑ q ∈ m.divisors, (if q = m then (2 : ℤ) ^ (m - 1) else 0) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqm : q ∣ m := Nat.dvd_of_mem_divisors hq
        have hiff : (∃ a : ℕ, m / q = 2 ^ a) ↔ q = m := by
          constructor
          · rintro ⟨a, ha⟩
            cases a with
            | zero =>
              have hq1 : m / q = 1 := by simpa using ha
              have := Nat.mul_div_cancel' hqm; rw [hq1, mul_one] at this; exact this
            | succ a' =>
              exfalso; apply h2
              have hmul := Nat.mul_div_cancel' hqm
              rw [ha, pow_succ'] at hmul
              exact ⟨q * 2 ^ a', by linarith⟩
          · rintro rfl; exact ⟨0, by rw [Nat.div_self (by omega)]; rfl⟩
        by_cases hqm_eq : q = m
        · rw [if_pos (hiff.mpr hqm_eq), if_pos hqm_eq, one_mul, hqm_eq]
        · rw [if_neg (mt hiff.mp hqm_eq), if_neg hqm_eq, zero_mul]
      rw [hsingle, Finset.sum_ite_eq']
      have hm_in : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
      rw [if_pos hm_in]
      obtain ⟨k, hk⟩ := hodd
      have hm_sub : m - 1 = 2 * k := by omega
      rw [hm_sub, A127804_even k]
      push_cast; rfl

private lemma mobius_A127804_eq_f011946 (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (A127804 (n / d - 1) : ℤ) = f011946 n := by
  exact (full_moebius_inversion f011946 (fun m => (A127804 (m - 1) : ℤ))
    (fun m hm => (sum_divisors_f011946 m hm).symm) n hn).symm

/-! ## Section 2: Fundamental period and word-counting helpers -/

/-- A natural number `k` is a period of `w : ZMod L → Bool` if `rotWord k w = w`. -/
private def IsPeriod {L : ℕ} (w : ZMod L → Bool) (k : ℕ) : Prop :=
  rotWord (k : ZMod L) w = w

private lemma isPeriod_self {L : ℕ} (w : ZMod L → Bool) : IsPeriod w L := by
  funext i; simp [rotWord]

private lemma isPeriod_add {L : ℕ} {w : ZMod L → Bool} {a b : ℕ}
    (ha : IsPeriod w a) (hb : IsPeriod w b) : IsPeriod w (a + b) := by
  funext i
  change w (i + ((a + b : ℕ) : ZMod L)) = w i
  rw [Nat.cast_add, ← add_assoc]
  have h1 := congrFun hb (i + (a : ZMod L))
  have h2 := congrFun ha i
  simpa [rotWord] using h1.trans h2

private lemma isPeriod_mul {L : ℕ} {w : ZMod L → Bool} {p : ℕ} (hp : IsPeriod w p) (q : ℕ) :
    IsPeriod w (q * p) := by
  induction q with
  | zero => funext x; simp [rotWord]
  | succ q' ih =>
    have : (q' + 1) * p = q' * p + p := by ring
    rw [this]
    exact isPeriod_add ih hp

private lemma isPeriod_sub {L : ℕ} {w : ZMod L → Bool} {a b : ℕ} (hab : b ≤ a)
    (ha : IsPeriod w a) (hb : IsPeriod w b) : IsPeriod w (a - b) := by
  funext i
  change w (i + ((a - b : ℕ) : ZMod L)) = w i
  have h1 := congrFun ha i
  have h2 := congrFun hb (i + ((a - b : ℕ) : ZMod L))
  have hsum : (i + ((a - b : ℕ) : ZMod L)) + (b : ZMod L) = i + (a : ZMod L) := by
    rw [add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hab]
  simp only [rotWord] at h1 h2
  rw [hsum] at h2
  exact h2.symm.trans h1

private lemma isPeriod_mod {L : ℕ} {w : ZMod L → Bool} {a b : ℕ}
    (ha : IsPeriod w a) (hb : IsPeriod w b) : IsPeriod w (a % b) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases h0 : b = 0
    · subst h0; simpa using ha
    · by_cases hlt : a < b
      · rwa [Nat.mod_eq_of_lt hlt]
      · have hle : b ≤ a := Nat.le_of_not_lt hlt
        rw [Nat.mod_eq_sub_mod hle]
        exact ih (a - b) (by omega) (isPeriod_sub hle ha hb)

/-- The least positive period of a circular word `w : ZMod L → Bool` (`L ≥ 1`). -/
private noncomputable def leastPeriod {L : ℕ} (hL : 1 ≤ L) (w : ZMod L → Bool) : ℕ :=
  Nat.find (⟨L, by omega, isPeriod_self w⟩ : ∃ k, 0 < k ∧ IsPeriod w k)

private lemma leastPeriod_pos {L : ℕ} (hL : 1 ≤ L) (w : ZMod L → Bool) :
    0 < leastPeriod hL w :=
  (Nat.find_spec (⟨L, by omega, isPeriod_self w⟩ : ∃ k, 0 < k ∧ IsPeriod w k)).1

private lemma leastPeriod_isPeriod {L : ℕ} (hL : 1 ≤ L) (w : ZMod L → Bool) :
    IsPeriod w (leastPeriod hL w) :=
  (Nat.find_spec (⟨L, by omega, isPeriod_self w⟩ : ∃ k, 0 < k ∧ IsPeriod w k)).2

private lemma leastPeriod_dvd_of_isPeriod {L : ℕ} (hL : 1 ≤ L) (w : ZMod L → Bool)
    {k : ℕ} (hk : IsPeriod w k) : leastPeriod hL w ∣ k := by
  set p := leastPeriod hL w
  have hp_pos : 0 < p := leastPeriod_pos hL w
  have hp_per : IsPeriod w p := leastPeriod_isPeriod hL w
  have hmod : IsPeriod w (k % p) := isPeriod_mod hk hp_per
  have hrem_lt : k % p < p := Nat.mod_lt k hp_pos
  have hrem0 : k % p = 0 := by
    by_contra hne
    have hlt_min := Nat.find_min (⟨L, by omega, isPeriod_self w⟩ : ∃ k, 0 < k ∧ IsPeriod w k) hrem_lt
    exact hlt_min ⟨Nat.pos_of_ne_zero hne, hmod⟩
  exact Nat.dvd_of_mod_eq_zero hrem0

private lemma leastPeriod_dvd {L : ℕ} (hL : 1 ≤ L) (w : ZMod L → Bool) :
    leastPeriod hL w ∣ L :=
  leastPeriod_dvd_of_isPeriod hL w (isPeriod_self w)

/-- Lift a word of length `d` to length `L` when `d ∣ L`. -/
private def liftWord {d L : ℕ} (h : d ∣ L) (u : ZMod d → Bool) : ZMod L → Bool :=
  fun i => u (ZMod.castHom h (ZMod d) i)

/-- Restrict a `d`-periodic word of length `L` (`d ∣ L`, `1 ≤ d`) to length `d`. -/
private def restrictWord {d L : ℕ} (_hd : 1 ≤ d) (w : ZMod L → Bool) : ZMod d → Bool :=
  fun i => w (i.val : ZMod L)

private lemma restrict_liftWord {d L : ℕ} (hd : 1 ≤ d) (h : d ∣ L) (u : ZMod d → Bool) :
    restrictWord hd (liftWord h u) = u := by
  have : NeZero d := ⟨by omega⟩
  funext i
  simp [restrictWord, liftWord]

private lemma lift_restrictWord {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (h : d ∣ L)
    (w : ZMod L → Bool) (hper : IsPeriod w d) :
    liftWord h (restrictWord hd w) = w := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero L := ⟨by omega⟩
  funext i
  simp only [liftWord, restrictWord]
  have hcast : (ZMod.castHom h (ZMod d) i).val = i.val % d := by
    have h1 : ZMod.castHom h (ZMod d) i = (i.val : ZMod d) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val i]
      rw [map_natCast]
    rw [h1, ZMod.val_natCast]
  rw [hcast]
  have hdiv := Nat.mod_add_div i.val d
  have hper_q := isPeriod_mul hper (i.val / d)
  have hstep := congrFun hper_q ((i.val % d : ℕ) : ZMod L)
  simp only [rotWord] at hstep
  rw [← Nat.cast_add, mul_comm, hdiv, ZMod.natCast_zmod_val] at hstep
  exact hstep.symm

private lemma liftWord_hasPeriod {d L : ℕ} (h : d ∣ L) (u : ZMod d → Bool) :
    IsPeriod (liftWord h u) d := by
  funext i
  simp [liftWord, rotWord, map_add, map_natCast]

private lemma leastPeriod_liftWord {d L : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (h : d ∣ L)
    (u : ZMod d → Bool) (hprim : HasPrimitivePeriod d u) :
    leastPeriod hL (liftWord h u) = d := by
  have : NeZero d := ⟨by omega⟩
  have hdvd : leastPeriod hL (liftWord h u) ∣ d :=
    leastPeriod_dvd_of_isPeriod hL _ (liftWord_hasPeriod h u)
  set p := leastPeriod hL (liftWord h u)
  have hp_per : IsPeriod (liftWord h u) p := leastPeriod_isPeriod hL _
  have hu_per : rotWord (p : ZMod d) u = u := by
    funext i
    have h1 := congrFun hp_per (i.val : ZMod L)
    simp only [liftWord, rotWord, map_add, map_natCast, ZMod.natCast_zmod_val] at h1
    exact h1
  have hp0 : (p : ZMod d) = 0 := hprim _ hu_per
  have hdvd2 : d ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp hp0
  exact Nat.dvd_antisymm hdvd hdvd2

private lemma restrictWord_primitive {L : ℕ} (hL : 1 ≤ L) (w : ZMod L → Bool) :
    HasPrimitivePeriod (leastPeriod hL w) (restrictWord (leastPeriod_pos hL w) w) := by
  set d := leastPeriod hL w
  have hd : 1 ≤ d := leastPeriod_pos hL w
  have : NeZero d := ⟨by omega⟩
  have hper : IsPeriod w d := leastPeriod_isPeriod hL w
  have hdvd : d ∣ L := leastPeriod_dvd hL w
  intro k hk
  have hk_per : IsPeriod w k.val := by
    have hlift := lift_restrictWord hd hL hdvd w hper
    funext i
    have hi : w (i + (k.val : ZMod L)) = liftWord hdvd (restrictWord hd w) (i + (k.val : ZMod L)) := by
      rw [hlift]
    have hi0 : w i = liftWord hdvd (restrictWord hd w) i := by rw [hlift]
    change w (i + (k.val : ZMod L)) = w i
    rw [hi, hi0]
    simp only [liftWord, map_add, map_natCast, ZMod.natCast_zmod_val]
    exact congrFun hk (ZMod.castHom hdvd (ZMod d) i)
  have hd_dvd_k : d ∣ k.val := leastPeriod_dvd_of_isPeriod hL w hk_per
  have hv0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hd_dvd_k k.val_lt
  exact (ZMod.val_eq_zero k).mp hv0

private lemma restrictWord_primitive_of_eq {L d : ℕ} (hL : 1 ≤ L) (hd : 1 ≤ d)
    (w : ZMod L → Bool) (heq : leastPeriod hL w = d) :
    HasPrimitivePeriod d (restrictWord hd w) := by
  subst heq
  exact restrictWord_primitive hL w

/-! ## Section 3: Part A (`A011946 n = f011946 n`) -/

private abbrev PrimWord (n : ℕ) := {w : ZMod n → Bool // HasPrimitivePeriod n w}

private lemma sum_card_primWord (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (Nat.card (PrimWord d) : ℤ) = (2 : ℤ) ^ n := by
  have : NeZero n := ⟨by omega⟩
  let f : (Σ d : {d : ℕ // d ∈ n.divisors}, PrimWord d.1) → (ZMod n → Bool) :=
    fun x => liftWord (Nat.dvd_of_mem_divisors x.1.2) x.2.1
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨d₁, hd₁⟩, ⟨u₁, hu₁⟩⟩ ⟨⟨d₂, hd₂⟩, ⟨u₂, hu₂⟩⟩ heq
      dsimp only [f] at heq
      have h1 : leastPeriod hn (liftWord (Nat.dvd_of_mem_divisors hd₁) u₁) = d₁ :=
        leastPeriod_liftWord (Nat.pos_of_mem_divisors hd₁) hn _ u₁ hu₁
      have h2 : leastPeriod hn (liftWord (Nat.dvd_of_mem_divisors hd₂) u₂) = d₂ :=
        leastPeriod_liftWord (Nat.pos_of_mem_divisors hd₂) hn _ u₂ hu₂
      have hd_eq : d₁ = d₂ := by rw [← h1, heq, h2]
      subst hd_eq
      have hu_eq : u₁ = u₂ := by
        have hpos := Nat.pos_of_mem_divisors hd₁
        rw [← restrict_liftWord hpos (Nat.dvd_of_mem_divisors hd₁) u₁,
            ← restrict_liftWord hpos (Nat.dvd_of_mem_divisors hd₁) u₂]
        exact congrArg (restrictWord hpos) heq
      subst hu_eq
      rfl
    · intro w
      refine ⟨⟨⟨leastPeriod hn w, Nat.mem_divisors.mpr ⟨leastPeriod_dvd hn w, by omega⟩⟩,
        ⟨restrictWord (leastPeriod_pos hn w) w, restrictWord_primitive hn w⟩⟩, ?_⟩
      exact lift_restrictWord (leastPeriod_pos hn w) hn (leastPeriod_dvd hn w) w (leastPeriod_isPeriod hn w)
  have : ∀ d : {d : ℕ // d ∈ n.divisors}, Finite (PrimWord d.1) := fun d => by
    have : NeZero d.1 := ⟨by have := Nat.pos_of_mem_divisors d.2; omega⟩
    infer_instance
  have hcard : Nat.card (ZMod n → Bool) =
      ∑ d : {d : ℕ // d ∈ n.divisors}, Nat.card (PrimWord d.1) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sigma]
  have h2n : Nat.card (ZMod n → Bool) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, ZMod.card]
  have hsum : (∑ d : {d : ℕ // d ∈ n.divisors}, Nat.card (PrimWord d.1)) =
      ∑ d ∈ n.divisors, Nat.card (PrimWord d) :=
    Finset.sum_coe_sort n.divisors (fun d => Nat.card (PrimWord d))
  rw [h2n, hsum] at hcard
  exact_mod_cast hcard.symm

private lemma card_primWord (n : ℕ) (hn : 1 ≤ n) :
    (Nat.card (PrimWord n) : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (n / d) := by
  exact full_moebius_inversion (fun k => (Nat.card (PrimWord k) : ℤ)) (fun k => (2 : ℤ) ^ k)
    (fun m hm => (sum_card_primWord m hm).symm) n hn

/-- Self-complementary primitive words of length `n`: `rotEquiv n w (compWord w)`. -/
private abbrev SelfCompWord (n : ℕ) :=
  {w : PrimWord n // rotEquiv n w.1 (compWord w.1)}

private lemma compWord_rotWord {L : ℕ} (k : ZMod L) (w : ZMod L → Bool) :
    compWord (rotWord k w) = rotWord k (compWord w) := by
  funext i; rfl

private lemma compWord_compWord {L : ℕ} (w : ZMod L → Bool) :
    compWord (compWord w) = w := by
  funext i; simp [compWord]

private lemma rotWord_add {L : ℕ} (a b : ZMod L) (w : ZMod L → Bool) :
    rotWord a (rotWord b w) = rotWord (a + b) w := by
  funext i; simp [rotWord, add_assoc]

private lemma zmod_two_mul_eq_zero_cases {m : ℕ} (hm : 1 ≤ m) (k : ZMod (2 * m))
    (hk2 : k + k = 0) : k = 0 ∨ k = (m : ZMod (2 * m)) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hcast : ((2 * k.val : ℕ) : ZMod (2 * m)) = 0 := by
    have h2 : (2 : ZMod (2 * m)) * k = k + k := two_mul k
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, h2]
    exact hk2
  have hdvd : 2 * m ∣ 2 * k.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  obtain ⟨q, hq⟩ := hdvd
  have hlt : k.val < 2 * m := k.val_lt
  have hmq : m * q = k.val := by linarith
  have hq_lt : q < 2 := by nlinarith
  interval_cases q
  · left
    simp only [mul_zero] at hmq
    exact (ZMod.val_eq_zero k).mp hmq.symm
  · right
    simp only [mul_one] at hmq
    rw [← ZMod.natCast_zmod_val k, ← hmq]

private lemma selfComp_shift_forced {m : ℕ} (hm : 1 ≤ m) (w : ZMod (2 * m) → Bool)
    (hprim : HasPrimitivePeriod (2 * m) w) (hcomp : rotEquiv (2 * m) w (compWord w)) :
    ∀ i : ZMod (2 * m), w (i + (m : ZMod (2 * m))) = !w i := by
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨k, hk⟩ := hcomp
  have h2k : rotWord (k + k) w = w := by
    rw [← rotWord_add, hk, ← compWord_rotWord, hk, compWord_compWord]
  have hk2_zero : k + k = 0 := hprim _ h2k
  rcases zmod_two_mul_eq_zero_cases hm k hk2_zero with rfl | rfl
  · exfalso
    have h0 := congrFun hk 0
    simp [rotWord, compWord] at h0
  · intro i; exact congrFun hk i

private lemma selfComp_empty_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    IsEmpty (SelfCompWord n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun ⟨⟨w, hprim⟩, ⟨k, hk⟩⟩ => ?_⟩
  have h2k : rotWord (k + k) w = w := by
    rw [← rotWord_add, hk, ← compWord_rotWord, hk, compWord_compWord]
  have hk2_zero : k + k = 0 := hprim _ h2k
  have hcast : ((2 * k.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, two_mul]; exact hk2_zero
  have hdvd : n ∣ 2 * k.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  have hcop : Nat.Coprime n 2 := Nat.coprime_two_right.mpr hodd
  have hn_dvd : n ∣ k.val := hcop.dvd_of_dvd_mul_left hdvd
  have hk0 : k = 0 := (ZMod.val_eq_zero k).mp (Nat.eq_zero_of_dvd_of_lt hn_dvd k.val_lt)
  subst hk0
  have h0 := congrFun hk 0
  simp [rotWord, compWord] at h0

/-- Antiperiodic words of length `2m`: `w (i + m) = !w i`. -/
private abbrev AntiWord (m : ℕ) :=
  {w : ZMod (2 * m) → Bool // ∀ i : ZMod (2 * m), w (i + (m : ZMod (2 * m))) = !w i}

private lemma card_antiWord (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (AntiWord m) = 2 ^ m := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let e : AntiWord m ≃ (Fin m → Bool) :=
    { toFun := fun w i => w.1 (i.1 : ZMod (2 * m))
      invFun := fun f =>
        ⟨fun x => if h : x.val < m then f ⟨x.val, h⟩ else !f ⟨x.val - m, by have := x.val_lt; omega⟩,
         fun x => by
           dsimp only
           have hx := x.val_lt
           have hadd : (x + (m : ZMod (2 * m))).val = (x.val + m) % (2 * m) := by
             rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
           by_cases h : x.val < m
           · have hval : (x + (m : ZMod (2 * m))).val = x.val + m := by
               rw [hadd, Nat.mod_eq_of_lt (by omega)]
             rw [dif_pos h, dif_neg (by omega)]
             simp [hval]
           · have hval : (x + (m : ZMod (2 * m))).val = x.val - m := by
               rw [hadd]
               have : x.val + m = (x.val - m) + 2 * m := by omega
               rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
             rw [dif_neg h, dif_pos (by omega)]
             simp [hval]⟩
      left_inv := fun ⟨w, hw⟩ => by
        ext x
        dsimp only
        have hx := x.val_lt
        by_cases h : x.val < m
        · simp [dif_pos h, ZMod.natCast_zmod_val]
        · rw [dif_neg h]
          have hstep := hw ((x.val - m : ℕ) : ZMod (2 * m))
          have hsum : ((x.val - m : ℕ) : ZMod (2 * m)) + (m : ZMod (2 * m)) = x := by
            rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
          rw [hsum] at hstep
          simpa using hstep.symm
      right_inv := fun f => by
        ext i
        dsimp only
        have hlt : ((i.1 : ℕ) : ZMod (2 * m)).val = i.1 := ZMod.val_natCast_of_lt (by omega)
        simp [hlt, i.2] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma antiWord_leastPeriod_even_odd_quot {m : ℕ} (hm : 1 ≤ m) (w : AntiWord m) :
    ∃ k : ℕ, leastPeriod (by omega : 1 ≤ 2 * m) w.1 = 2 * k ∧ k ∣ m ∧ Odd (m / k) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  set p := leastPeriod (by omega : 1 ≤ 2 * m) w.1
  have hp_dvd : p ∣ 2 * m := leastPeriod_dvd (by omega) w.1
  have hp_not_dvd_m : ¬ (p ∣ m) := by
    intro hpm
    obtain ⟨q, hq⟩ := hpm
    have hper_m : IsPeriod w.1 m := by
      have h := isPeriod_mul (leastPeriod_isPeriod (by omega : 1 ≤ 2 * m) w.1) q
      have hqm : q * p = m := by rw [mul_comm, ← hq]
      have hcast : ((q * p : ℕ) : ZMod (2 * m)) = (m : ZMod (2 * m)) := congrArg Nat.cast hqm
      funext i
      have hi := congrFun h i
      simp only [rotWord] at hi ⊢
      exact (congrArg (fun t : ZMod (2 * m) => w.1 (i + t)) hcast.symm).trans hi
    have h0 := congrFun hper_m 0
    have h1 := w.2 0
    simp only [rotWord, zero_add] at h0 h1
    rw [h0] at h1
    cases hv : w.1 0 <;> simp [hv] at h1
  obtain ⟨d, hd⟩ := hp_dvd
  have hd_odd : Odd d := by
    by_contra hev
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨r, hr⟩ := hev
    apply hp_not_dvd_m
    exact ⟨r, by nlinarith⟩
  have h2p : 2 ∣ p := by
    have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hd_odd
    exact hcop.dvd_of_dvd_mul_right ⟨m, by linarith⟩
  obtain ⟨k, hk⟩ := h2p
  have hkm : m = k * d := by nlinarith
  have hk_pos : 0 < k := by
    have := leastPeriod_pos (by omega : 1 ≤ 2 * m) w.1
    omega
  refine ⟨k, hk, ⟨d, hkm⟩, ?_⟩
  have hdiv : m / k = d := by rw [hkm, Nat.mul_div_cancel_left _ hk_pos]
  rwa [hdiv]

private lemma antiWord_shift_k {m k : ℕ} (hm : 1 ≤ m) (hk_dvd : k ∣ m) (hk_odd : Odd (m / k))
    (w : AntiWord m) (hper : IsPeriod w.1 (2 * k)) :
    ∀ x : ZMod (2 * m), w.1 (x + (k : ZMod (2 * m))) = !w.1 x := by
  intro x
  obtain ⟨t, ht⟩ := hk_odd
  have hm_eq : m = k + t * (2 * k) := by
    have h := Nat.div_mul_cancel hk_dvd
    rw [ht] at h
    linarith
  have h1 := w.2 x
  have h2 := congrFun (isPeriod_mul hper t) (x + (k : ZMod (2 * m)))
  simp only [rotWord] at h2
  have hsum : (x + (k : ZMod (2 * m))) + ((t * (2 * k) : ℕ) : ZMod (2 * m)) =
      x + (m : ZMod (2 * m)) := by
    rw [add_assoc, ← Nat.cast_add, ← hm_eq]
  rw [hsum, h1] at h2
  exact h2.symm

private lemma restrictWord_anti {m k : ℕ} (hm : 1 ≤ m) (hk_pos : 1 ≤ k) (hk_dvd : k ∣ m)
    (hk_odd : Odd (m / k)) (w : AntiWord m) (hper : IsPeriod w.1 (2 * k)) :
    ∀ i : ZMod (2 * k),
      restrictWord (by omega : 1 ≤ 2 * k) w.1 (i + (k : ZMod (2 * k))) =
        !(restrictWord (by omega : 1 ≤ 2 * k) w.1 i) := by
  have : NeZero (2 * k) := ⟨by omega⟩
  have hshift := antiWord_shift_k hm hk_dvd hk_odd w hper
  intro i
  simp only [restrictWord]
  have hi_lt : i.val < 2 * k := i.val_lt
  have hadd_val : (i + (k : ZMod (2 * k))).val = (i.val + k) % (2 * k) := by
    rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
  rw [hadd_val]
  by_cases hlt : i.val < k
  · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_add]
    exact hshift (i.val : ZMod (2 * m))
  · have hmod : (i.val + k) % (2 * k) = i.val - k := by
      have : i.val + k = (i.val - k) + 2 * k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hstep := hshift ((i.val - k : ℕ) : ZMod (2 * m))
    have hsum : ((i.val - k : ℕ) : ZMod (2 * m)) + (k : ZMod (2 * m)) = (i.val : ZMod (2 * m)) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
    rw [hsum] at hstep
    simpa using hstep.symm

private lemma sum_card_selfCompWord (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors.filter (fun k => Odd (m / k)), (Nat.card (SelfCompWord (2 * k)) : ℤ) =
      (2 : ℤ) ^ m := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let S := {k : ℕ // k ∈ m.divisors.filter (fun k => Odd (m / k))}
  let f : (Σ k : S, SelfCompWord (2 * k.1)) → AntiWord m := fun ⟨⟨k, hk_mem⟩, ⟨⟨u, hu_prim⟩, hu_comp⟩⟩ =>
    have hk_dvd : k ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk_mem).1
    have hk_odd : Odd (m / k) := (Finset.mem_filter.mp hk_mem).2
    have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk_mem).1
    have h2k_dvd : 2 * k ∣ 2 * m := mul_dvd_mul_left 2 hk_dvd
    ⟨liftWord h2k_dvd u, fun x => by
      have : NeZero (2 * k) := ⟨by omega⟩
      simp only [liftWord, map_add, map_natCast]
      obtain ⟨t, ht⟩ := hk_odd
      have hm_eq : m = k + t * (2 * k) := by
        have := Nat.div_mul_cancel hk_dvd; rw [ht] at this; linarith
      have hm_cast : (m : ZMod (2 * k)) = (k : ZMod (2 * k)) := by
        rw [hm_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      rw [hm_cast]
      exact selfComp_shift_forced hk_pos u hu_prim hu_comp _⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k₁, hk₁⟩, ⟨⟨u₁, hu₁⟩, hc₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨⟨u₂, hu₂⟩, hc₂⟩⟩ heq
      have hv : liftWord (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₁).1)) u₁ =
          liftWord (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₂).1)) u₂ :=
        congrArg Subtype.val heq
      have hpos₁ : 1 ≤ k₁ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk₁).1
      have hpos₂ : 1 ≤ k₂ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk₂).1
      have h1 := leastPeriod_liftWord (by omega : 1 ≤ 2 * k₁) (by omega : 1 ≤ 2 * m)
        (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₁).1)) u₁ hu₁
      have h2 := leastPeriod_liftWord (by omega : 1 ≤ 2 * k₂) (by omega : 1 ≤ 2 * m)
        (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₂).1)) u₂ hu₂
      have hk_eq : k₁ = k₂ := by
        have : 2 * k₁ = 2 * k₂ := by rw [← h1, hv, h2]
        omega
      subst hk_eq
      have hu_eq : u₁ = u₂ := by
        have hdvd := mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₁).1)
        rw [← restrict_liftWord (by omega : 1 ≤ 2 * k₁) hdvd u₁,
            ← restrict_liftWord (by omega : 1 ≤ 2 * k₁) hdvd u₂]
        exact congrArg (restrictWord (by omega : 1 ≤ 2 * k₁)) hv
      subst hu_eq
      rfl
    · intro w
      obtain ⟨k, hk_lp, hk_dvd, hk_odd⟩ := antiWord_leastPeriod_even_odd_quot hm w
      have hk_mem : k ∈ m.divisors.filter (fun k => Odd (m / k)) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvd, by omega⟩, hk_odd⟩
      have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk_mem).1
      have hper : IsPeriod w.1 (2 * k) := by
        rw [← hk_lp]; exact leastPeriod_isPeriod (by omega) w.1
      have hu_prim : HasPrimitivePeriod (2 * k) (restrictWord (by omega : 1 ≤ 2 * k) w.1) :=
        restrictWord_primitive_of_eq (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ 2 * k) w.1 hk_lp
      have hu_comp : rotEquiv (2 * k) (restrictWord (by omega : 1 ≤ 2 * k) w.1)
          (compWord (restrictWord (by omega : 1 ≤ 2 * k) w.1)) :=
        ⟨(k : ZMod (2 * k)), funext (restrictWord_anti hm hk_pos hk_dvd hk_odd w hper)⟩
      refine ⟨⟨⟨k, hk_mem⟩, ⟨⟨restrictWord (by omega : 1 ≤ 2 * k) w.1, hu_prim⟩, hu_comp⟩⟩, ?_⟩
      apply Subtype.ext
      exact lift_restrictWord (by omega : 1 ≤ 2 * k) (by omega : 1 ≤ 2 * m)
        (mul_dvd_mul_left 2 hk_dvd) w.1 hper
  have : ∀ k : S, Finite (SelfCompWord (2 * k.1)) := fun k => by
    have : NeZero (2 * k.1) := ⟨by
      have := Nat.pos_of_mem_divisors (Finset.mem_filter.mp k.2).1; omega⟩
    infer_instance
  have hcard : Nat.card (AntiWord m) =
      ∑ k : S, Nat.card (SelfCompWord (2 * k.1)) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sigma]
  rw [card_antiWord m hm] at hcard
  have hsum : (∑ k : S, Nat.card (SelfCompWord (2 * k.1))) =
      ∑ k ∈ m.divisors.filter (fun k => Odd (m / k)), Nat.card (SelfCompWord (2 * k)) :=
    Finset.sum_coe_sort _ (fun k => Nat.card (SelfCompWord (2 * k)))
  rw [hsum] at hcard
  exact_mod_cast hcard.symm

private lemma card_selfCompWord_even (m : ℕ) (hm : 1 ≤ m) :
    (Nat.card (SelfCompWord (2 * m)) : ℤ) =
      ∑ d ∈ m.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (m / d) := by
  exact odd_moebius_inversion
    (fun k => (Nat.card (SelfCompWord (2 * k)) : ℤ))
    (fun k => (2 : ℤ) ^ k)
    (fun r hr => (sum_card_selfCompWord r hr).symm) m hm

private lemma card_selfCompWord_odd (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) :
    Nat.card (SelfCompWord n) = 0 := by
  have : NeZero n := ⟨by omega⟩
  have := selfComp_empty_of_odd hn hodd
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-- Double-counting fiber sizes of `PrimWord n → A000048_set n`:
`2 * (n * A000048 n) = Nat.card (PrimWord n) + Nat.card (SelfCompWord n)`. -/
private lemma two_mul_A011946 (n : ℕ) (hn : 1 ≤ n) :
    2 * A011946 n = Nat.card (PrimWord n) + Nat.card (SelfCompWord n) := by
  have : NeZero n := ⟨by omega⟩
  let Q := {q : Quotient (rotCompSetoid n) // ∃ w : ZMod n → Bool, ⟦w⟧ = q ∧ HasPrimitivePeriod n w}
  have hprim_inv : ∀ {w₁ w₂ : ZMod n → Bool}, rotCompEquiv n w₁ w₂ →
      HasPrimitivePeriod n w₁ → HasPrimitivePeriod n w₂ := by
    rintro w₁ w₂ ⟨s, b, rfl⟩ h1 k hk
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hk
      apply h1 k
      funext i
      have h := congrFun hk (i - s)
      simp only [rotWord, sub_add_cancel] at h
      have heq : i - s + k + s = i + k := by ring
      rwa [heq] at h
    | true =>
      simp only [↓reduceIte] at hk
      apply h1 k
      funext i
      have h := congrFun hk (i - s)
      simp only [rotWord, compWord, sub_add_cancel] at h
      have heq : i - s + k + s = i + k := by ring
      rw [heq] at h
      simpa [rotWord] using congrArg Bool.not h
  have hsc_inv : ∀ {w₁ w₂ : ZMod n → Bool}, rotCompEquiv n w₁ w₂ →
      rotEquiv n w₁ (compWord w₁) → rotEquiv n w₂ (compWord w₂) := by
    rintro w₁ w₂ ⟨s, b, rfl⟩ ⟨r, hr⟩
    refine ⟨r, ?_⟩
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      funext i
      have h := congrFun hr (i + s)
      simp only [rotWord, compWord] at h ⊢
      have heq : i + r + s = i + s + r := by ring
      rwa [heq]
    | true =>
      simp only [↓reduceIte]
      funext i
      have h := congrFun hr (i + s)
      simp only [rotWord, compWord] at h ⊢
      have heq : i + r + s = i + s + r := by ring
      rw [heq, h]
  let π : PrimWord n → Q := fun w => ⟨⟦w.1⟧, ⟨w.1, rfl, w.2⟩⟩
  let Qsc : Finset Q := Finset.univ.filter fun q =>
    ∃ w : ZMod n → Bool, ⟦w⟧ = q.1 ∧ rotEquiv n w (compWord w)
  have hfiber : ∀ q : Q,
      (Finset.univ.filter fun w : PrimWord n => π w = q).card =
        if q ∈ Qsc then n else 2 * n := by
    intro q
    obtain ⟨w0, hw0_eq, hw0_prim⟩ := q.2
    have hmem_fiber : ∀ w : PrimWord n, π w = q ↔ rotCompEquiv n w0 w.1 := by
      intro w
      constructor
      · intro h
        have hq : ⟦w.1⟧ = ⟦w0⟧ := (congrArg Subtype.val h).trans hw0_eq.symm
        exact (rotCompSetoid n).symm (Quotient.exact hq)
      · intro h
        apply Subtype.ext
        exact (Quotient.sound ((rotCompSetoid n).symm h)).trans hw0_eq
    by_cases hq : q ∈ Qsc
    · rw [if_pos hq]
      have hsc0 : rotEquiv n w0 (compWord w0) := by
        obtain ⟨w1, hw1_eq, hw1_sc⟩ := (Finset.mem_filter.mp hq).2
        have hrel : rotCompEquiv n w1 w0 := Quotient.exact (hw1_eq.trans hw0_eq.symm)
        exact hsc_inv hrel hw1_sc
      obtain ⟨r, hr⟩ := hsc0
      let g : ZMod n → PrimWord n := fun k => ⟨rotWord k w0, hprim_inv ⟨k, false, rfl⟩ hw0_prim⟩
      have hbij : (Finset.univ.filter fun w : PrimWord n => π w = q).card =
          (Finset.univ : Finset (ZMod n)).card := by
        refine (Finset.card_bij (fun k _ => g k) ?_ ?_ ?_).symm
        · intro k _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hmem_fiber (g k)).mpr ⟨k, false, rfl⟩⟩
        · intro k₁ _ k₂ _ heq
          have hv : rotWord k₁ w0 = rotWord k₂ w0 := congrArg Subtype.val heq
          have hdiff : rotWord (k₁ - k₂) w0 = w0 := by
            funext i
            have := congrFun hv (i - k₂)
            simp only [rotWord, sub_add_cancel] at this
            have heq' : i - k₂ + k₁ = i + (k₁ - k₂) := by ring
            rwa [heq'] at this
          exact sub_eq_zero.mp (hw0_prim _ hdiff)
        · intro w hw
          obtain ⟨k, b, hb⟩ := (hmem_fiber w).mp (Finset.mem_filter.mp hw).2
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hb
            exact ⟨k, Finset.mem_univ _, Subtype.ext hb⟩
          | true =>
            simp only [↓reduceIte] at hb
            refine ⟨k + r, Finset.mem_univ _, Subtype.ext ?_⟩
            change rotWord (k + r) w0 = w.1
            rw [← hb, compWord_rotWord, ← hr, rotWord_add]
      rw [hbij, Finset.card_univ, ZMod.card]
    · rw [if_neg hq]
      have hnsc0 : ¬ rotEquiv n w0 (compWord w0) := by
        intro hsc
        apply hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w0, hw0_eq, hsc⟩⟩
      let g : ZMod n × Bool → PrimWord n := fun p =>
        ⟨if p.2 then compWord (rotWord p.1 w0) else rotWord p.1 w0,
          hprim_inv ⟨p.1, p.2, rfl⟩ hw0_prim⟩
      have hbij : (Finset.univ.filter fun w : PrimWord n => π w = q).card =
          (Finset.univ : Finset (ZMod n × Bool)).card := by
        refine (Finset.card_bij (fun p _ => g p) ?_ ?_ ?_).symm
        · intro p _
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, (hmem_fiber (g p)).mpr ⟨p.1, p.2, rfl⟩⟩
        · rintro ⟨k₁, b₁⟩ _ ⟨k₂, b₂⟩ _ heq
          have hv : (g (k₁, b₁)).1 = (g (k₂, b₂)).1 := congrArg Subtype.val heq
          cases b₁ <;> cases b₂ <;> simp only [g, Bool.false_eq_true, ↓reduceIte] at hv
          · have hdiff : rotWord (k₁ - k₂) w0 = w0 := by
              funext i; have := congrFun hv (i - k₂)
              simp only [rotWord, sub_add_cancel] at this
              have heq' : i - k₂ + k₁ = i + (k₁ - k₂) := by ring
              rwa [heq'] at this
            exact Prod.ext (sub_eq_zero.mp (hw0_prim _ hdiff)) rfl
          · exfalso; apply hnsc0
            refine ⟨k₂ - k₁, ?_⟩
            funext i; have := congrFun hv (i - k₁)
            simp only [rotWord, compWord] at this ⊢
            have h1 : i - k₁ + k₁ = i := by ring
            have h2 : i - k₁ + k₂ = i + (k₂ - k₁) := by ring
            rw [h1, h2] at this
            simpa using congrArg Bool.not this.symm
          · exfalso; apply hnsc0
            refine ⟨k₁ - k₂, ?_⟩
            funext i; have := congrFun hv (i - k₂)
            simp only [rotWord, compWord] at this ⊢
            have h1 : i - k₂ + k₂ = i := by ring
            have h2 : i - k₂ + k₁ = i + (k₁ - k₂) := by ring
            rw [h1, h2] at this
            simpa using congrArg Bool.not this
          · have hdiff : rotWord (k₁ - k₂) w0 = w0 := by
              funext i; have := congrFun hv (i - k₂)
              simp only [rotWord, compWord] at this ⊢
              have h1 : i - k₂ + k₂ = i := by ring
              have h2 : i - k₂ + k₁ = i + (k₁ - k₂) := by ring
              rw [h1, h2] at this
              simpa using congrArg Bool.not this
            exact Prod.ext (sub_eq_zero.mp (hw0_prim _ hdiff)) rfl
        · intro w hw
          obtain ⟨k, b, hb⟩ := (hmem_fiber w).mp (Finset.mem_filter.mp hw).2
          exact ⟨(k, b), Finset.mem_univ _, Subtype.ext hb⟩
      rw [hbij, Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool, mul_comm]
  have hsum_prim : Fintype.card (PrimWord n) =
      ∑ q : Q, (if q ∈ Qsc then n else 2 * n) := by
    have hpart := Finset.card_eq_sum_card_fiberwise (f := π)
      (s := (Finset.univ : Finset (PrimWord n))) (t := (Finset.univ : Finset Q))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart]
    refine Finset.sum_congr rfl fun q _ => hfiber q
  have hsum_sc : Fintype.card (SelfCompWord n) = Qsc.card * n := by
    let πsc : SelfCompWord n → Qsc := fun w =>
      ⟨π w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨w.1.1, rfl, w.2⟩⟩⟩
    have hpart := Finset.card_eq_sum_card_fiberwise (f := πsc)
      (s := (Finset.univ : Finset (SelfCompWord n))) (t := (Finset.univ : Finset Qsc))
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    rw [hpart]
    have hfib_sc : ∀ q : Qsc, (Finset.univ.filter fun w : SelfCompWord n => πsc w = q).card = n := by
      intro q
      have h1 := hfiber q.1
      rw [if_pos q.2] at h1
      trans (Finset.univ.filter fun w : PrimWord n => π w = q.1).card
      · refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter] at hw ⊢
          exact ⟨Finset.mem_univ _, congrArg Subtype.val hw.2⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw
          rw [Finset.mem_filter] at hw
          have hw_sc : rotEquiv n w.1 (compWord w.1) := by
            obtain ⟨w1, hw1_eq, hw1_sc⟩ := (Finset.mem_filter.mp q.2).2
            have hqeq : ⟦w1⟧ = ⟦w.1⟧ := hw1_eq.trans (congrArg Subtype.val hw.2).symm
            exact hsc_inv (Quotient.exact hqeq) hw1_sc
          refine ⟨⟨w, hw_sc⟩, ?_, rfl⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, Subtype.ext hw.2⟩
      · exact h1
    simp [hfib_sc]
  have hsum_eval : (∑ q : Q, (if q ∈ Qsc then n else 2 * n)) + Qsc.card * n =
      2 * (n * Fintype.card Q) := by
    have h1 : (∑ q : Q, (if q ∈ Qsc then n else 2 * n)) + ∑ q : Q, (if q ∈ Qsc then n else 0) =
        ∑ q : Q, 2 * n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> omega
    have h2 : ∑ q : Q, (if q ∈ Qsc then n else 0) = Qsc.card * n := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      simp
    rw [← h2, h1, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hA : A011946 n = n * Fintype.card Q := by
    simp only [A011946, A000048, Q, Nat.card_eq_fintype_card]
  rw [hA, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hsum_prim, hsum_sc, hsum_eval]

private lemma A011946_eq_f011946 (n : ℕ) (hn : 1 ≤ n) :
    (A011946 n : ℤ) = f011946 n := by
  have htwo : 2 * (A011946 n : ℤ) =
      (Nat.card (PrimWord n) : ℤ) + (Nat.card (SelfCompWord n) : ℤ) := by
    exact_mod_cast two_mul_A011946 n hn
  have h2f : 2 * f011946 n =
      ∑ d ∈ n.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (n / d) := by
    rw [f011946, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hnd : 1 ≤ n / d :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd_mem))
        (Nat.pos_of_mem_divisors hd_mem)
    have hpow : (2 : ℤ) * (2 : ℤ) ^ (n / d - 1) = (2 : ℤ) ^ (n / d) := by
      rw [← pow_succ', Nat.sub_add_cancel hnd]
    calc (2 : ℤ) * ((ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (n / d - 1))
        = (ArithmeticFunction.moebius d : ℤ) * ((2 : ℤ) * (2 : ℤ) ^ (n / d - 1)) := by ring
      _ = (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (n / d) := by rw [hpow]
  suffices h : 2 * (A011946 n : ℤ) = 2 * f011946 n by omega
  rw [htwo, h2f, card_primWord n hn]
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    have hm : 1 ≤ m := by omega
    rw [card_selfCompWord_even m hm, odd_divisors_two_mul m]
    have hsplit :
        (∑ d ∈ (2 * m).divisors, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (2 * m / d)) =
        (∑ d ∈ m.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (2 * m / d)) +
        ∑ d ∈ m.divisors.filter Odd, (ArithmeticFunction.moebius (2 * d) : ℤ) * (2 : ℤ) ^ (m / d) := by
      let S1 := (2 * m).divisors.filter Odd
      let S2 := (m.divisors.filter Odd).image (fun d => 2 * d)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have hodd : Odd x := (Finset.mem_filter.mp hx1).2
        obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx2
        exact Nat.not_odd_iff_even.mpr (even_two_mul d) hodd
      have hsub : S1 ∪ S2 ⊆ (2 * m).divisors := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact (Finset.mem_filter.mp hx1).1
        · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx2
          exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1), by omega⟩
      have hzero : ∀ x ∈ (2 * m).divisors, x ∉ S1 ∪ S2 →
          (ArithmeticFunction.moebius x : ℤ) * (2 : ℤ) ^ (2 * m / x) = 0 := by
        intro x hx hnot
        have h4 : 4 ∣ x := by
          have hev : Even x := Nat.not_odd_iff_even.mp (fun ho => hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, ho⟩)))
          obtain ⟨y, hy⟩ := hev
          have hym : y ∣ m := by
            obtain ⟨q, hq⟩ := Nat.dvd_of_mem_divisors hx
            rw [hy] at hq
            exact ⟨q, by linarith⟩
          have hy_ev : Even y := Nat.not_odd_iff_even.mp fun ho => by
            apply hnot
            refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, ?_, by omega⟩)
            exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hym, by omega⟩, ho⟩
          obtain ⟨z, hz⟩ := hy_ev
          exact ⟨z, by omega⟩
        have hnsq : ¬ Squarefree x := fun hsq => by
          have := hsq 2 (by simpa [show 2 * 2 = 4 by norm_num] using h4)
          norm_num at this
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
        simp
      rw [← Finset.sum_subset hsub hzero, Finset.sum_union hdisj]
      congr 1
      · exact Finset.sum_congr (odd_divisors_two_mul m) (fun _ _ => rfl)
      · rw [Finset.sum_image (fun a _ b _ h => by omega)]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Nat.mul_div_mul_left m d (by norm_num)]
    rw [hsplit]
    have hneg :
        (∑ d ∈ m.divisors.filter Odd, (ArithmeticFunction.moebius (2 * d) : ℤ) * (2 : ℤ) ^ (m / d)) +
        (∑ d ∈ m.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ (m / d)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun d hd => ?_
      have hodd : Odd d := (Finset.mem_filter.mp hd).2
      have hcop : Nat.Coprime 2 d := Nat.coprime_two_left.mpr hodd
      have hmul : ArithmeticFunction.moebius (2 * d) =
          ArithmeticFunction.moebius 2 * ArithmeticFunction.moebius d :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
      have hmu2 : ArithmeticFunction.moebius 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
      rw [hmul, hmu2]; ring
    linarith
  · have hodd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
    rw [card_selfCompWord_odd n hn hodd, Nat.cast_zero, add_zero]
    have hfilt : n.divisors.filter Odd = n.divisors := by
      rw [Finset.filter_eq_self]
      intro d hd; exact hodd.of_dvd_nat (Nat.dvd_of_mem_divisors hd)
    rw [hfilt]

/-! ## Section 4: Part C (`A045683 m` formula and `A011946 n = A045683 (2 * n)`) -/

/-- Canonical reflection center for `2m`-bead words: `0` when `m` is odd, `1` when `m` is even. -/
private def r0 (m : ℕ) : ZMod (2 * m) :=
  if Odd m then 0 else 1

/-- Symmetric antiperiodic words of length `2m` with `w 0 = false`. -/
private abbrev SymWord (m : ℕ) :=
  {w : ZMod (2 * m) → Bool //
    (∀ i : ZMod (2 * m), w (i + (m : ZMod (2 * m))) = !w i) ∧
    (∀ i : ZMod (2 * m), w (r0 m - i) = w i) ∧
    w 0 = false}

/-- Primitive symmetric antiperiodic words of length `2m`. -/
private abbrev SymPrimWord (m : ℕ) :=
  {w : SymWord m // HasPrimitivePeriod (2 * m) w.1}

private lemma card_symWord (m : ℕ) (hm : 1 ≤ m) :
    Nat.card (SymWord m) = 2 ^ ((m - 1) / 2) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  by_cases hodd : Odd m
  · obtain ⟨q, rfl⟩ := hodd
    have hq_div : (2 * q + 1 - 1) / 2 = q := by omega
    rw [hq_div]
    have hr0 : r0 (2 * q + 1) = 0 := if_pos ⟨q, rfl⟩
    let build : (Fin q → Bool) → ZMod (2 * (2 * q + 1)) → Bool := fun f x =>
      if h0 : x.val = 0 then false
      else if h1 : x.val ≤ q then f ⟨x.val - 1, by omega⟩
      else if h2 : x.val ≤ 2 * q then !f ⟨2 * q - x.val, by omega⟩
      else if h3 : x.val = 2 * q + 1 then true
      else if h4 : x.val ≤ 3 * q + 1 then !f ⟨x.val - (2 * q + 2), by omega⟩
      else f ⟨4 * q + 1 - x.val, by have := x.val_lt; omega⟩
    let e : SymWord (2 * q + 1) ≃ (Fin q → Bool) :=
      { toFun := fun w i => w.1 ((i.1 + 1 : ℕ) : ZMod (2 * (2 * q + 1)))
        invFun := fun f =>
          ⟨build f,
           by
             refine ⟨?_, ?_, ?_⟩
             · intro x
               dsimp only [build]
               have hx := x.val_lt
               have hadd : (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val =
                   (x.val + (2 * q + 1)) % (4 * q + 2) := by
                 rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]; ring_nf
               by_cases h0 : x.val = 0
               · have hv : (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val = 2 * q + 1 := by
                   rw [hadd, h0, zero_add, Nat.mod_eq_of_lt (by omega)]
                 rw [dif_pos h0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hv]
                 rfl
               · by_cases h1 : x.val ≤ q
                 · have hv : (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val = x.val + 2 * q + 1 := by
                     rw [hadd, Nat.mod_eq_of_lt (by omega)]; omega
                   rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_neg (by omega),
                     dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                   congr 2; apply Fin.ext; dsimp only; omega
                 · by_cases h2 : x.val ≤ 2 * q
                   · have hv : (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val = x.val + 2 * q + 1 := by
                       rw [hadd, Nat.mod_eq_of_lt (by omega)]; omega
                     rw [dif_neg h0, dif_neg h1, dif_pos h2, dif_neg (by omega), dif_neg (by omega),
                       dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                     rw [Bool.not_not]; congr 1; apply Fin.ext; dsimp only; omega
                   · by_cases h3 : x.val = 2 * q + 1
                     · have hv : (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val = 0 := by
                         rw [hadd, h3]
                         have : 2 * q + 1 + (2 * q + 1) = 4 * q + 2 := by omega
                         rw [this, Nat.mod_self]
                       rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3, dif_pos hv]
                       rfl
                     · by_cases h4 : x.val ≤ 3 * q + 1
                       · have hv : (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val = x.val - (2 * q + 1) := by
                           rw [hadd]
                           have : x.val + (2 * q + 1) = (x.val - (2 * q + 1)) + (4 * q + 2) := by omega
                           rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                         rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4,
                           dif_neg (by omega), dif_pos (by omega)]
                         rw [Bool.not_not]; congr 1; apply Fin.ext; dsimp only; omega
                       · have hv : (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val = x.val - (2 * q + 1) := by
                           rw [hadd]
                           have : x.val + (2 * q + 1) = (x.val - (2 * q + 1)) + (4 * q + 2) := by omega
                           rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                         rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                           dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                         congr 2; apply Fin.ext; dsimp only; omega
             · intro x
               dsimp only [build]
               rw [hr0, zero_sub]
               have hx := x.val_lt
               by_cases h0 : x.val = 0
               · have hx0 : x = 0 := (ZMod.val_eq_zero x).mp h0
                 subst hx0; simp
               · have hneg : (-x).val = 4 * q + 2 - x.val := by
                   have h1 := ZMod.neg_val x
                   rw [if_neg (fun h => h0 ((ZMod.val_eq_zero x).mpr h))] at h1
                   omega
                 by_cases h1 : x.val ≤ q
                 · rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_neg (by omega),
                     dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                   have hidx : 4 * q + 1 - (4 * q + 2 - x.val) = x.val - 1 := by omega
                   simp [hneg, hidx]
                 · by_cases h2 : x.val ≤ 2 * q
                   · rw [dif_neg h0, dif_neg h1, dif_pos h2, dif_neg (by omega), dif_neg (by omega),
                       dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                     have hidx : 4 * q + 2 - x.val - (2 * q + 2) = 2 * q - x.val := by omega
                     simp [hneg, hidx]
                   · by_cases h3 : x.val = 2 * q + 1
                     · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3,
                         dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                     · by_cases h4 : x.val ≤ 3 * q + 1
                       · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4,
                           dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                         have hidx : 2 * q - (4 * q + 2 - x.val) = x.val - (2 * q + 2) := by omega
                         simp [hneg, hidx]
                       · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                           dif_neg (by omega), dif_pos (by omega)]
                         have hidx : 4 * q + 2 - x.val - 1 = 4 * q + 1 - x.val := by omega
                         simp [hneg, hidx]
             · simp [build]⟩
        left_inv := fun ⟨w, hanti, hsym, hw0⟩ => by
          ext x
          dsimp only [build]
          have hx := x.val_lt
          rw [hr0] at hsym
          by_cases h0 : x.val = 0
          · rw [dif_pos h0, (ZMod.val_eq_zero x).mp h0, hw0]
          · by_cases h1 : x.val ≤ q
            · rw [dif_neg h0, dif_pos h1]
              have : ((x.val - 1 + 1 : ℕ) : ZMod (2 * (2 * q + 1))) = x := by
                rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
              rw [this]
            · by_cases h2 : x.val ≤ 2 * q
              · rw [dif_neg h0, dif_neg h1, dif_pos h2]
                have h1' := hanti x
                have h2' := hsym (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1))))
                have heq : ((2 * q - x.val + 1 : ℕ) : ZMod (2 * (2 * q + 1))) =
                    0 - (x + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1)))) := by
                  rw [zero_sub]
                  apply eq_neg_of_add_eq_zero_left
                  set v := x.val
                  have hxv : (v : ZMod (2 * (2 * q + 1))) = x := ZMod.natCast_zmod_val x
                  rw [← add_assoc, ← hxv, ← Nat.cast_add, ← Nat.cast_add]
                  have : 2 * q - v + 1 + v + (2 * q + 1) = 2 * (2 * q + 1) := by omega
                  rw [this, ZMod.natCast_self]
                rw [heq, h2', h1', Bool.not_not]
              · by_cases h3 : x.val = 2 * q + 1
                · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
                  have hx_eq : x = 0 + ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1))) := by
                    rw [zero_add, ← ZMod.natCast_zmod_val x, h3]
                  rw [hx_eq, hanti 0, hw0]; rfl
                · by_cases h4 : x.val ≤ 3 * q + 1
                  · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
                    have heq : ((x.val - (2 * q + 2) + 1 : ℕ) : ZMod (2 * (2 * q + 1))) +
                        ((2 * q + 1 : ℕ) : ZMod (2 * (2 * q + 1))) = x := by
                      rw [← Nat.cast_add]
                      have : x.val - (2 * q + 2) + 1 + (2 * q + 1) = x.val := by omega
                      rw [this, ZMod.natCast_zmod_val]
                    have h1' := hanti ((x.val - (2 * q + 2) + 1 : ℕ) : ZMod (2 * (2 * q + 1)))
                    rw [heq] at h1'
                    simpa using h1'.symm
                  · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
                    have heq : ((4 * q + 1 - x.val + 1 : ℕ) : ZMod (2 * (2 * q + 1))) = 0 - x := by
                      rw [zero_sub]
                      apply eq_neg_of_add_eq_zero_left
                      set v := x.val
                      have hxv : (v : ZMod (2 * (2 * q + 1))) = x := ZMod.natCast_zmod_val x
                      rw [← hxv, ← Nat.cast_add]
                      have : 4 * q + 1 - v + 1 + v = 2 * (2 * q + 1) := by omega
                      rw [this, ZMod.natCast_self]
                    rw [heq, hsym x]
        right_inv := fun f => by
          ext i
          dsimp only [build]
          have hval : (((i.1 + 1 : ℕ) : ZMod (2 * (2 * q + 1)))).val = i.1 + 1 :=
            ZMod.val_natCast_of_lt (by omega)
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  · rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨q, rfl⟩ := hodd
    have hq1 : 1 ≤ q := by omega
    have hq_div : (q + q - 1) / 2 = q - 1 := by omega
    rw [hq_div]
    have hr0 : r0 (q + q) = 1 := if_neg (Nat.not_odd_iff_even.mpr ⟨q, rfl⟩)
    let build : (Fin (q - 1) → Bool) → ZMod (2 * (q + q)) → Bool := fun f x =>
      if h0 : x.val ≤ 1 then false
      else if h1 : x.val ≤ q then f ⟨x.val - 2, by omega⟩
      else if h2 : x.val ≤ 2 * q - 1 then !f ⟨2 * q - 1 - x.val, by omega⟩
      else if h3 : x.val ≤ 2 * q + 1 then true
      else if h4 : x.val ≤ 3 * q then !f ⟨x.val - (2 * q + 2), by omega⟩
      else f ⟨4 * q - 1 - x.val, by have := x.val_lt; omega⟩
    let e : SymWord (q + q) ≃ (Fin (q - 1) → Bool) :=
      { toFun := fun w i => w.1 ((i.1 + 2 : ℕ) : ZMod (2 * (q + q)))
        invFun := fun f =>
          ⟨build f,
           by
             refine ⟨?_, ?_, ?_⟩
             · intro x
               dsimp only [build]
               have hx := x.val_lt
               have hadd : (x + ((q + q : ℕ) : ZMod (2 * (q + q)))).val =
                   (x.val + 2 * q) % (4 * q) := by
                 rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]; ring_nf
               by_cases h0 : x.val ≤ 1
               · have hv : (x + ((q + q : ℕ) : ZMod (2 * (q + q)))).val = x.val + 2 * q := by
                   rw [hadd, Nat.mod_eq_of_lt (by omega)]
                 rw [dif_pos h0, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                 rfl
               · by_cases h1 : x.val ≤ q
                 · have hv : (x + ((q + q : ℕ) : ZMod (2 * (q + q)))).val = x.val + 2 * q := by
                     rw [hadd, Nat.mod_eq_of_lt (by omega)]
                   rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_neg (by omega),
                     dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                   congr 2; apply Fin.ext; dsimp only; omega
                 · by_cases h2 : x.val ≤ 2 * q - 1
                   · have hv : (x + ((q + q : ℕ) : ZMod (2 * (q + q)))).val = x.val + 2 * q := by
                       rw [hadd, Nat.mod_eq_of_lt (by omega)]
                     rw [dif_neg h0, dif_neg h1, dif_pos h2, dif_neg (by omega), dif_neg (by omega),
                       dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                     rw [Bool.not_not]; congr 1; apply Fin.ext; dsimp only; omega
                   · by_cases h3 : x.val ≤ 2 * q + 1
                     · have hv : (x + ((q + q : ℕ) : ZMod (2 * (q + q)))).val = x.val - 2 * q := by
                         rw [hadd]
                         have : x.val + 2 * q = (x.val - 2 * q) + 4 * q := by omega
                         rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                       rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3, dif_pos (by omega)]
                       rfl
                     · by_cases h4 : x.val ≤ 3 * q
                       · have hv : (x + ((q + q : ℕ) : ZMod (2 * (q + q)))).val = x.val - 2 * q := by
                           rw [hadd]
                           have : x.val + 2 * q = (x.val - 2 * q) + 4 * q := by omega
                           rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                         rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4,
                           dif_neg (by omega), dif_pos (by omega)]
                         rw [Bool.not_not]; congr 1; apply Fin.ext; dsimp only; omega
                       · have hv : (x + ((q + q : ℕ) : ZMod (2 * (q + q)))).val = x.val - 2 * q := by
                           rw [hadd]
                           have : x.val + 2 * q = (x.val - 2 * q) + 4 * q := by omega
                           rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                         rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                           dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                         congr 2; apply Fin.ext; dsimp only; omega
             · intro x
               dsimp only [build]
               rw [hr0]
               have hx := x.val_lt
               have hsub_val : (1 - x).val = if x.val ≤ 1 then 1 - x.val else 4 * q + 1 - x.val := by
                 by_cases hx1 : x.val ≤ 1
                 · rw [if_pos hx1]
                   have h1x : 1 - x = ((1 - x.val : ℕ) : ZMod (2 * (q + q))) := by
                     have hcases : x.val = 0 ∨ x.val = 1 := by omega
                     rcases hcases with hv0 | hv1
                     · rw [hv0, (ZMod.val_eq_zero x).mp hv0]; simp
                     · have hx_eq : x = 1 := by rw [← ZMod.natCast_zmod_val x, hv1, Nat.cast_one]
                       rw [hv1, hx_eq]; simp
                   rw [h1x, ZMod.val_natCast_of_lt (by omega)]
                 · rw [if_neg hx1]
                   have h1x : 1 - x = ((4 * q + 1 - x.val : ℕ) : ZMod (2 * (q + q))) := by
                     symm
                     apply eq_sub_of_add_eq
                     set v := x.val
                     have hxv : (v : ZMod (2 * (q + q))) = x := ZMod.natCast_zmod_val x
                     rw [← hxv, ← Nat.cast_add]
                     have hsum : 4 * q + 1 - v + v = 2 * (q + q) + 1 := by omega
                     rw [hsum, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
                   rw [h1x, ZMod.val_natCast_of_lt (by omega)]
               by_cases h0 : x.val ≤ 1
               · rw [if_pos h0] at hsub_val
                 rw [dif_pos h0, dif_pos (by omega)]
               · rw [if_neg h0] at hsub_val
                 by_cases h1 : x.val ≤ q
                 · rw [dif_neg h0, dif_pos h1, dif_neg (by omega), dif_neg (by omega),
                     dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                   have hidx : 4 * q - 1 - (4 * q + 1 - x.val) = x.val - 2 := by omega
                   simp [hsub_val, hidx]
                 · by_cases h2 : x.val ≤ 2 * q - 1
                   · rw [dif_neg h0, dif_neg h1, dif_pos h2, dif_neg (by omega), dif_neg (by omega),
                       dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                     have hidx : 4 * q + 1 - x.val - (2 * q + 2) = 2 * q - 1 - x.val := by omega
                     simp [hsub_val, hidx]
                   · by_cases h3 : x.val ≤ 2 * q + 1
                     · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3,
                         dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                     · by_cases h4 : x.val ≤ 3 * q
                       · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4,
                           dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
                         have hidx : 2 * q - 1 - (4 * q + 1 - x.val) = x.val - (2 * q + 2) := by omega
                         simp [hsub_val, hidx]
                       · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4,
                           dif_neg (by omega), dif_pos (by omega)]
                         have hidx : 4 * q + 1 - x.val - 2 = 4 * q - 1 - x.val := by omega
                         simp [hsub_val, hidx]
             · simp [build]⟩
        left_inv := fun ⟨w, hanti, hsym, hw0⟩ => by
          ext x
          dsimp only [build]
          have hx := x.val_lt
          rw [hr0] at hsym
          have hw1 : w 1 = false := by
            have := hsym 0; simp [hw0] at this; exact this
          by_cases h0 : x.val ≤ 1
          · rw [dif_pos h0]
            have : x.val = 0 ∨ x.val = 1 := by omega
            rcases this with hv0 | hv1
            · rw [(ZMod.val_eq_zero x).mp hv0, hw0]
            · have hx1 : x = 1 := by
                rw [← ZMod.natCast_zmod_val x, hv1, Nat.cast_one]
              rw [hx1, hw1]
          · by_cases h1 : x.val ≤ q
            · rw [dif_neg h0, dif_pos h1]
              have : ((x.val - 2 + 2 : ℕ) : ZMod (2 * (q + q))) = x := by
                rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
              rw [this]
            · by_cases h2 : x.val ≤ 2 * q - 1
              · rw [dif_neg h0, dif_neg h1, dif_pos h2]
                have h1' := hanti x
                have h2' := hsym (x + ((q + q : ℕ) : ZMod (2 * (q + q))))
                have heq : ((2 * q - 1 - x.val + 2 : ℕ) : ZMod (2 * (q + q))) =
                    1 - (x + ((q + q : ℕ) : ZMod (2 * (q + q)))) := by
                  apply eq_sub_of_add_eq
                  set v := x.val
                  have hxv : (v : ZMod (2 * (q + q))) = x := ZMod.natCast_zmod_val x
                  rw [← add_assoc, ← hxv, ← Nat.cast_add, ← Nat.cast_add]
                  have : 2 * q - 1 - v + 2 + v + (q + q) = 2 * (q + q) + 1 := by omega
                  rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
                rw [heq, h2', h1', Bool.not_not]
              · by_cases h3 : x.val ≤ 2 * q + 1
                · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_pos h3]
                  have : x.val = 2 * q ∨ x.val = 2 * q + 1 := by omega
                  rcases this with hv | hv
                  · have hx_eq : x = 0 + ((q + q : ℕ) : ZMod (2 * (q + q))) := by
                      rw [zero_add, ← ZMod.natCast_zmod_val x, hv]; congr 1; omega
                    rw [hx_eq, hanti 0, hw0]; rfl
                  · have hx_eq : x = 1 + ((q + q : ℕ) : ZMod (2 * (q + q))) := by
                      rw [← ZMod.natCast_zmod_val x, hv]
                      have : 2 * q + 1 = 1 + (q + q) := by omega
                      rw [this, Nat.cast_add, Nat.cast_one]
                    rw [hx_eq, hanti 1, hw1]; rfl
                · by_cases h4 : x.val ≤ 3 * q
                  · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_pos h4]
                    have heq : ((x.val - (2 * q + 2) + 2 : ℕ) : ZMod (2 * (q + q))) +
                        ((q + q : ℕ) : ZMod (2 * (q + q))) = x := by
                      rw [← Nat.cast_add]
                      have : x.val - (2 * q + 2) + 2 + (q + q) = x.val := by omega
                      rw [this, ZMod.natCast_zmod_val]
                    have h1' := hanti ((x.val - (2 * q + 2) + 2 : ℕ) : ZMod (2 * (q + q)))
                    rw [heq] at h1'
                    simpa using h1'.symm
                  · rw [dif_neg h0, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4]
                    have heq : ((4 * q - 1 - x.val + 2 : ℕ) : ZMod (2 * (q + q))) = 1 - x := by
                      apply eq_sub_of_add_eq
                      set v := x.val
                      have hxv : (v : ZMod (2 * (q + q))) = x := ZMod.natCast_zmod_val x
                      rw [← hxv, ← Nat.cast_add]
                      have : 4 * q - 1 - v + 2 + v = 2 * (q + q) + 1 := by omega
                      rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
                    rw [heq, hsym x]
        right_inv := fun f => by
          ext i
          dsimp only [build]
          have hval : (((i.1 + 2 : ℕ) : ZMod (2 * (q + q)))).val = i.1 + 2 :=
            ZMod.val_natCast_of_lt (by omega)
          rw [dif_neg (by omega), dif_pos (by omega)]
          congr 1; apply Fin.ext; dsimp only; omega }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private lemma sum_card_symPrimWord (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ m.divisors.filter (fun k => Odd (m / k)), (Nat.card (SymPrimWord k) : ℤ) =
      (2 : ℤ) ^ ((m - 1) / 2) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let S := {k : ℕ // k ∈ m.divisors.filter (fun k => Odd (m / k))}
  let f : (Σ k : S, SymPrimWord k.1) → SymWord m := fun ⟨⟨k, hk_mem⟩, ⟨⟨u, hu_anti, hu_sym, hu0⟩, _⟩⟩ =>
    have hk_dvd : k ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk_mem).1
    have hk_odd : Odd (m / k) := (Finset.mem_filter.mp hk_mem).2
    have h2k_dvd : 2 * k ∣ 2 * m := mul_dvd_mul_left 2 hk_dvd
    have hodd_iff : Odd k ↔ Odd m := by
      have hm_eq : m = k * (m / k) := (Nat.mul_div_cancel' hk_dvd).symm
      constructor
      · intro hko; rw [hm_eq]; exact hko.mul hk_odd
      · intro hmo; exact hmo.of_dvd_nat hk_dvd
    ⟨liftWord h2k_dvd u,
      by
        have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk_mem).1
        have : NeZero (2 * k) := ⟨by omega⟩
        refine ⟨?_, ?_, ?_⟩
        · intro x
          simp only [liftWord, map_add, map_natCast]
          obtain ⟨t, ht⟩ := hk_odd
          have hm_eq : m = k + t * (2 * k) := by
            have := Nat.div_mul_cancel hk_dvd; rw [ht] at this; linarith
          have hm_cast : (m : ZMod (2 * k)) = (k : ZMod (2 * k)) := by
            rw [hm_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
          rw [hm_cast]
          exact hu_anti _
        · intro x
          simp only [liftWord, map_sub]
          have hr_cast : ZMod.castHom h2k_dvd (ZMod (2 * k)) (r0 m) = r0 k := by
            unfold r0
            by_cases hmo : Odd m
            · rw [if_pos hmo, if_pos (hodd_iff.mpr hmo), map_zero]
            · rw [if_neg hmo, if_neg (mt hodd_iff.mp hmo), map_one]
          rw [hr_cast]
          exact hu_sym _
        · simp [liftWord, hu0]⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k₁, hk₁⟩, ⟨⟨u₁, _, _, _⟩, hu₁⟩⟩ ⟨⟨k₂, hk₂⟩, ⟨⟨u₂, _, _, _⟩, hu₂⟩⟩ heq
      have hv : liftWord (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₁).1)) u₁ =
          liftWord (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₂).1)) u₂ :=
        congrArg Subtype.val heq
      have hpos₁ : 1 ≤ k₁ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk₁).1
      have hpos₂ : 1 ≤ k₂ := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk₂).1
      have h1 := leastPeriod_liftWord (by omega : 1 ≤ 2 * k₁) (by omega : 1 ≤ 2 * m)
        (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₁).1)) u₁ hu₁
      have h2 := leastPeriod_liftWord (by omega : 1 ≤ 2 * k₂) (by omega : 1 ≤ 2 * m)
        (mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₂).1)) u₂ hu₂
      have hk_eq : k₁ = k₂ := by
        have : 2 * k₁ = 2 * k₂ := by rw [← h1, hv, h2]
        omega
      subst hk_eq
      have hu_eq : u₁ = u₂ := by
        have hdvd := mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk₁).1)
        rw [← restrict_liftWord (by omega : 1 ≤ 2 * k₁) hdvd u₁,
            ← restrict_liftWord (by omega : 1 ≤ 2 * k₁) hdvd u₂]
        exact congrArg (restrictWord (by omega : 1 ≤ 2 * k₁)) hv
      subst hu_eq
      rfl
    · intro w
      obtain ⟨k, hk_lp, hk_dvd, hk_odd⟩ := antiWord_leastPeriod_even_odd_quot hm ⟨w.1, w.2.1⟩
      have hk_mem : k ∈ m.divisors.filter (fun k => Odd (m / k)) :=
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvd, by omega⟩, hk_odd⟩
      have hk_pos : 1 ≤ k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk_mem).1
      have h2k_pos : 1 ≤ 2 * k := by omega
      have h2k_dvd : 2 * k ∣ 2 * m := mul_dvd_mul_left 2 hk_dvd
      have hper : IsPeriod w.1 (2 * k) := by
        rw [← hk_lp]; exact leastPeriod_isPeriod (by omega) w.1
      let u := restrictWord h2k_pos w.1
      have hu_prim : HasPrimitivePeriod (2 * k) u :=
        restrictWord_primitive_of_eq (by omega : 1 ≤ 2 * m) h2k_pos w.1 hk_lp
      have hu_anti : ∀ i : ZMod (2 * k), u (i + (k : ZMod (2 * k))) = !u i :=
        restrictWord_anti hm hk_pos hk_dvd hk_odd ⟨w.1, w.2.1⟩ hper
      have hodd_iff : Odd k ↔ Odd m := by
        have hm_eq : m = k * (m / k) := (Nat.mul_div_cancel' hk_dvd).symm
        constructor
        · intro hko; rw [hm_eq]; exact hko.mul hk_odd
        · intro hmo; exact hmo.of_dvd_nat hk_dvd
      have hu_sym : ∀ i : ZMod (2 * k), u (r0 k - i) = u i := by
        have : NeZero (2 * k) := ⟨by omega⟩
        intro i
        have hlift := lift_restrictWord h2k_pos (by omega) h2k_dvd w.1 hper
        have hr_cast : ZMod.castHom h2k_dvd (ZMod (2 * k)) (r0 m) = r0 k := by
          unfold r0
          by_cases hmo : Odd m
          · rw [if_pos hmo, if_pos (hodd_iff.mpr hmo), map_zero]
          · rw [if_neg hmo, if_neg (mt hodd_iff.mp hmo), map_one]
        have hstep := w.2.2.1 (i.val : ZMod (2 * m))
        rw [← hlift] at hstep
        simp only [liftWord, map_sub, hr_cast, map_natCast, ZMod.natCast_zmod_val] at hstep
        exact hstep
      have hu0 : u 0 = false := by simp [u, restrictWord, w.2.2.2]
      refine ⟨⟨⟨k, hk_mem⟩, ⟨⟨u, hu_anti, hu_sym, hu0⟩, hu_prim⟩⟩, ?_⟩
      apply Subtype.ext
      exact lift_restrictWord h2k_pos (by omega) h2k_dvd w.1 hper
  have : ∀ k : S, Finite (SymPrimWord k.1) := fun k => by
    have : NeZero (2 * k.1) := ⟨by
      have := Nat.pos_of_mem_divisors (Finset.mem_filter.mp k.2).1; omega⟩
    infer_instance
  have hcard : Nat.card (SymWord m) =
      ∑ k : S, Nat.card (SymPrimWord k.1) := by
    rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sigma]
  rw [card_symWord m hm] at hcard
  have hsum : (∑ k : S, Nat.card (SymPrimWord k.1)) =
      ∑ k ∈ m.divisors.filter (fun k => Odd (m / k)), Nat.card (SymPrimWord k) :=
    Finset.sum_coe_sort _ (fun k => Nat.card (SymPrimWord k))
  rw [hsum] at hcard
  exact_mod_cast hcard.symm

private lemma card_symPrimWord (m : ℕ) (hm : 1 ≤ m) :
    (Nat.card (SymPrimWord m) : ℤ) =
      ∑ d ∈ m.divisors.filter Odd, (ArithmeticFunction.moebius d : ℤ) * (2 : ℤ) ^ ((m / d - 1) / 2) := by
  exact odd_moebius_inversion
    (fun k => (Nat.card (SymPrimWord k) : ℤ))
    (fun k => (2 : ℤ) ^ ((k - 1) / 2))
    (fun r hr => (sum_card_symPrimWord r hr).symm) m hm

/-- Any antiperiodic word `w (i + m) = !w i` is automatically balanced. -/
private lemma isBalanced_of_anti {m : ℕ} (hm : 1 ≤ m) (w : ZMod (2 * m) → Bool)
    (hanti : ∀ i : ZMod (2 * m), w (i + (m : ZMod (2 * m))) = !w i) :
    IsBalanced m w := by
  have : NeZero (2 * m) := ⟨by omega⟩
  unfold IsBalanced
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let S := Finset.univ.filter fun i : ZMod (2 * m) => w i = true
  let T := Finset.univ.filter fun i : ZMod (2 * m) => w i = false
  have hcard_eq : S.card = T.card := by
    refine Finset.card_bij (fun i _ => i + (m : ZMod (2 * m))) ?_ ?_ ?_
    · intro i hi
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [hanti i, hi]; rfl
    · intro i₁ _ i₂ _ h; exact add_right_cancel h
    · intro j hj
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨j - (m : ZMod (2 * m)), ?_, sub_add_cancel j _⟩
      have h1 := hanti (j - (m : ZMod (2 * m)))
      rw [sub_add_cancel, hj] at h1
      cases hval : w (j - (m : ZMod (2 * m))) <;> simp [hval] at h1 ⊢
  have hsum : S.card + T.card = 2 * m := by
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [S, T, Finset.mem_filter] at hi1 hi2
      rw [hi1.2] at hi2; exact Bool.noConfusion hi2.2
    have hunion : S ∪ T = Finset.univ := by
      ext i
      simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases w i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  change S.card = m
  omega

/-- Exact bijection `SymPrimWord m ≃ A045683_set m`. -/
private lemma A045683_eq_card_symPrimWord (m : ℕ) (hm : 1 ≤ m) :
    A045683 m = Nat.card (SymPrimWord m) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let Aset :=
    {q : Quotient (rotSetoid (2 * m)) //
      ∃ w : ZMod (2 * m) → Bool,
        ⟦w⟧ = q ∧
        IsBalanced m w ∧
        HasPrimitivePeriod (2 * m) w ∧
        rotEquiv (2 * m) w (revWord w) ∧
        rotEquiv (2 * m) w (compWord w) ∧
        rotEquiv (2 * m) w (revWord (compWord w))}
  change Nat.card Aset = Nat.card (SymPrimWord m)
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective
    (fun w : SymPrimWord m =>
      ⟨⟦w.1.1⟧, ⟨w.1.1, rfl, isBalanced_of_anti hm w.1.1 w.1.2.1, w.2,
        ⟨r0 m, by
          funext i; simp only [rotWord, revWord]
          have h := w.1.2.2.1 (-i)
          have heq : i + r0 m = r0 m - (-i) := by ring
          rw [heq, h]⟩,
        ⟨(m : ZMod (2 * m)), by funext i; exact w.1.2.1 i⟩,
        ⟨r0 m + (m : ZMod (2 * m)), by
          funext i; simp only [rotWord, revWord, compWord]
          have h1 := w.1.2.1 (i + r0 m)
          have h2 := w.1.2.2.1 (-i)
          have heq1 : i + (r0 m + (m : ZMod (2 * m))) = (i + r0 m) + (m : ZMod (2 * m)) := by ring
          have heq2 : i + r0 m = r0 m - (-i) := by ring
          rw [heq1, h1, heq2, h2]⟩⟩⟩)
    ⟨?_, ?_⟩
  · -- Injective
    rintro ⟨⟨w₁, hanti₁, hsym₁, hw₁0⟩, hprim₁⟩ ⟨⟨w₂, hanti₂, hsym₂, hw₂0⟩, hprim₂⟩ hq
    have heq_q : ⟦w₁⟧ = ⟦w₂⟧ := congrArg Subtype.val hq
    obtain ⟨k, hk⟩ := Quotient.exact heq_q
    have h2k : rotWord (k + k) w₁ = w₁ := by
      funext i
      simp only [rotWord]
      have hstep : w₁ (i + (k + k)) = w₁ (r0 m - i) := by
        have ha : i + (k + k) = (i + k) + k := by ring
        have hb : r0 m - (i + k) + k = r0 m - i := by ring
        rw [ha]
        calc w₁ (i + k + k) = w₂ (i + k) := congrFun hk (i + k)
          _ = w₂ (r0 m - (i + k)) := (hsym₂ (i + k)).symm
          _ = w₁ (r0 m - (i + k) + k) := (congrFun hk (r0 m - (i + k))).symm
          _ = w₁ (r0 m - i) := by rw [hb]
      rw [hstep, hsym₁ i]
    have hk2 : k + k = 0 := hprim₁ _ h2k
    rcases zmod_two_mul_eq_zero_cases hm k hk2 with rfl | rfl
    · apply Subtype.ext; apply Subtype.ext
      funext i; simpa [rotWord] using congrFun hk i
    · exfalso
      have h0 := congrFun hk 0
      simp only [rotWord, zero_add] at h0
      have hanti0 := hanti₁ 0
      rw [zero_add, hw₁0] at hanti0
      rw [hanti0, hw₂0] at h0
      exact Bool.noConfusion h0
  · -- Surjective
    rintro ⟨q, ⟨w, hwq, _, hprim, hrev, hcomp, _⟩⟩
    have hanti : ∀ i : ZMod (2 * m), w (i + (m : ZMod (2 * m))) = !w i :=
      selfComp_shift_forced hm w hprim hcomp
    obtain ⟨r, hr⟩ := hrev
    have hsym_r : ∀ i : ZMod (2 * m), w (r - i) = w i := by
      intro i
      have h := congrFun hr (-i)
      simp only [rotWord, revWord, neg_neg] at h
      have heq : -i + r = r - i := by ring
      rwa [heq] at h
    have hr_parity : r.val % 2 = if Odd m then 0 else 1 := by
      by_cases hodd : Odd m
      · rw [if_pos hodd]
        by_contra hne
        have hr_odd : Odd r.val := Nat.odd_iff.mpr (by omega)
        set j : ℕ := (r.val + m) / 2
        have hj : 2 * j = r.val + m := by
          obtain ⟨a, ha⟩ := hr_odd; obtain ⟨b, hb⟩ := hodd; omega
        have heq : r - (j : ZMod (2 * m)) = (j : ZMod (2 * m)) + (m : ZMod (2 * m)) := by
          apply eq_of_sub_eq_zero
          have h1 : r - (j : ZMod (2 * m)) - ((j : ZMod (2 * m)) + (m : ZMod (2 * m))) =
              r - ((2 * j : ℕ) : ZMod (2 * m)) - (m : ZMod (2 * m)) := by push_cast; ring
          rw [h1, hj, Nat.cast_add, ZMod.natCast_zmod_val]
          have h2 : r - (r + (m : ZMod (2 * m))) - (m : ZMod (2 * m)) = -((2 * m : ℕ) : ZMod (2 * m)) := by
            push_cast; ring
          rw [h2, ZMod.natCast_self, neg_zero]
        have hcontr := hsym_r (j : ZMod (2 * m))
        rw [heq, hanti (j : ZMod (2 * m))] at hcontr
        cases hv : w (j : ZMod (2 * m)) <;> simp [hv] at hcontr
      · rw [if_neg hodd]
        rw [Nat.not_odd_iff_even] at hodd
        by_contra hne
        have hr_ev : Even r.val := Nat.even_iff.mpr (by omega)
        set j : ℕ := (r.val + m) / 2
        have hj : 2 * j = r.val + m := by
          obtain ⟨a, ha⟩ := hr_ev; obtain ⟨b, hb⟩ := hodd; omega
        have heq : r - (j : ZMod (2 * m)) = (j : ZMod (2 * m)) + (m : ZMod (2 * m)) := by
          apply eq_of_sub_eq_zero
          have h1 : r - (j : ZMod (2 * m)) - ((j : ZMod (2 * m)) + (m : ZMod (2 * m))) =
              r - ((2 * j : ℕ) : ZMod (2 * m)) - (m : ZMod (2 * m)) := by push_cast; ring
          rw [h1, hj, Nat.cast_add, ZMod.natCast_zmod_val]
          have h2 : r - (r + (m : ZMod (2 * m))) - (m : ZMod (2 * m)) = -((2 * m : ℕ) : ZMod (2 * m)) := by
            push_cast; ring
          rw [h2, ZMod.natCast_self, neg_zero]
        have hcontr := hsym_r (j : ZMod (2 * m))
        rw [heq, hanti (j : ZMod (2 * m))] at hcontr
        cases hv : w (j : ZMod (2 * m)) <;> simp [hv] at hcontr
    have hex_a : ∃ a : ZMod (2 * m), a + a = r - r0 m := by
      by_cases hodd : Odd m
      · have hr0 : r0 m = 0 := if_pos hodd
        rw [hr0, sub_zero]
        rw [if_pos hodd] at hr_parity
        refine ⟨((r.val / 2 : ℕ) : ZMod (2 * m)), ?_⟩
        rw [← Nat.cast_add, show r.val / 2 + r.val / 2 = r.val by omega, ZMod.natCast_zmod_val]
      · have hr0 : r0 m = 1 := if_neg hodd
        rw [hr0]
        rw [if_neg hodd] at hr_parity
        refine ⟨(((r.val - 1) / 2 : ℕ) : ZMod (2 * m)), ?_⟩
        rw [← Nat.cast_add, show (r.val - 1) / 2 + (r.val - 1) / 2 = r.val - 1 by omega]
        apply eq_sub_of_add_eq
        rw [show (1 : ZMod (2 * m)) = ((1 : ℕ) : ZMod (2 * m)) by simp, ← Nat.cast_add,
          Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val]
    obtain ⟨a, ha⟩ := hex_a
    let w' := rotWord a w
    have hw'_anti : ∀ i : ZMod (2 * m), w' (i + (m : ZMod (2 * m))) = !w' i := by
      intro i; simp only [w', rotWord]
      have : i + (m : ZMod (2 * m)) + a = (i + a) + (m : ZMod (2 * m)) := by ring
      rw [this, hanti]
    have hw'_sym : ∀ i : ZMod (2 * m), w' (r0 m - i) = w' i := by
      intro i; simp only [w', rotWord]
      have : r0 m - i + a = r - (i + a) := by
        have : r = r0 m + (a + a) := eq_add_of_sub_eq' ha.symm
        rw [this]; ring
      rw [this, hsym_r]
    have hw'_prim : HasPrimitivePeriod (2 * m) w' := by
      intro k hk
      apply hprim k
      funext i
      have h := congrFun hk (i - a)
      simp only [w', rotWord, sub_add_cancel] at h
      have heq : i - a + k + a = i + k := by ring
      rwa [heq] at h
    by_cases hw'0 : w' 0 = false
    · refine ⟨⟨⟨w', hw'_anti, hw'_sym, hw'0⟩, hw'_prim⟩, ?_⟩
      apply Subtype.ext
      exact (Quotient.sound (⟨-a, by funext i; simp [w', rotWord]⟩ : rotEquiv (2 * m) w' w)).trans hwq
    · let w'' := rotWord (m : ZMod (2 * m)) w'
      have hw''0 : w'' 0 = false := by
        simp only [w'', rotWord, zero_add]
        have h := hw'_anti 0
        rw [zero_add] at h
        cases hval : w' 0 with
        | false => exact absurd hval hw'0
        | true => rw [hval] at h; exact h
      have hw''_anti : ∀ i : ZMod (2 * m), w'' (i + (m : ZMod (2 * m))) = !w'' i := by
        intro i; simp only [w'', rotWord]
        have : i + (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = (i + (m : ZMod (2 * m))) + (m : ZMod (2 * m)) := by ring
        rw [this, hw'_anti]
      have hw''_sym : ∀ i : ZMod (2 * m), w'' (r0 m - i) = w'' i := by
        intro i; simp only [w'', rotWord]
        have h1 := hw'_anti (r0 m - i)
        have h2 := hw'_anti i
        rw [h1, h2, hw'_sym i]
      have hw''_prim : HasPrimitivePeriod (2 * m) w'' := by
        intro k hk
        apply hw'_prim k
        funext i
        have h := congrFun hk (i - (m : ZMod (2 * m)))
        simp only [w'', rotWord, sub_add_cancel] at h
        have heq : i - (m : ZMod (2 * m)) + k + (m : ZMod (2 * m)) = i + k := by ring
        rwa [heq] at h
      refine ⟨⟨⟨w'', hw''_anti, hw''_sym, hw''0⟩, hw''_prim⟩, ?_⟩
      apply Subtype.ext
      have hrel : rotEquiv (2 * m) w'' w :=
        ⟨-((m : ZMod (2 * m)) + a), by
          funext i; simp only [w'', w', rotWord]; congr 1; ring⟩
      exact (Quotient.sound hrel).trans hwq

private lemma A045683_two_mul_eq_f011946 (n : ℕ) (hn : 1 ≤ n) :
    (A045683 (2 * n) : ℤ) = f011946 n := by
  rw [A045683_eq_card_symPrimWord (2 * n) (by omega), card_symPrimWord (2 * n) (by omega)]
  rw [f011946, odd_divisors_two_mul n]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_mem := (Finset.mem_filter.mp hd).1
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd_mem
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
  have hnd_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
  have hdiv : 2 * n / d = 2 * (n / d) := Nat.mul_div_assoc 2 hdn
  rw [hdiv]
  have hexp : (2 * (n / d) - 1) / 2 = n / d - 1 := by omega
  rw [hexp]

end OMA.P_oeis_a011946

theorem OMA.solution : type_of% @OMA.S_oeis_a011946.main := by
  constructor
  · intro n hn
    rw [OMA.P_oeis_a011946.A011946_eq_f011946 n hn, OMA.P_oeis_a011946.mobius_A127804_eq_f011946 n hn]
  · intro n hn
    have h1 := OMA.P_oeis_a011946.A011946_eq_f011946 n hn
    have h2 := OMA.P_oeis_a011946.A045683_two_mul_eq_f011946 n hn
    exact_mod_cast h1.trans h2.symm
