import OMAStatements.S_oeis_a349093
import Mathlib

-- Reduction oeis-a349093.R1 of A349093: a(n) is the smallest nonprime number m (m = A018252(t)) such that n divides the product P(t) of all nonprime numbers up to and inc
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.


namespace OMA.R_oeis_a349093_R1

open OMA.S_oeis_a349093
open scoped BigOperators


private theorem nonprime_product_mul_primorial (m : ℕ) : P m * primorial m = m.factorial := by
  have hfilter : (Finset.range (m + 1)).filter Nat.Prime = (Finset.Icc 1 m).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hpm, hp⟩
      exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
    · rintro ⟨⟨_, hpm⟩, hp⟩
      exact ⟨by omega, hp⟩
  calc
    P m * primorial m = ∏ k ∈ Finset.Icc 1 m, k := by
      rw [P, primorial, hfilter]
      exact Finset.prod_filter_not_mul_prod_filter _ Nat.Prime id
    _ = m.factorial := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_id_eq_factorial]

private theorem nonprime_product_pos (m : ℕ) : 0 < P m := by
  unfold P
  exact Finset.prod_pos fun _ h ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private theorem nonprime_product_factorization (m p : ℕ) (hp : p.Prime) :
    (P m).factorization p = m.factorial.factorization p - if p ≤ m then 1 else 0 := by
  have hpval : (primorial m).factorization p = if p ≤ m then 1 else 0 := by
    split_ifs with hpm
    · exact Nat.factorization_eq_one_of_squarefree (squarefree_primorial m) hp
        (hp.dvd_primorial_iff.mpr hpm)
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h ↦ hpm (hp.dvd_primorial_iff.mp h))
  have hv : (P m).factorization p + (primorial m).factorization p = m.factorial.factorization p := by
    rw [← nonprime_product_mul_primorial m,
      Nat.factorization_mul (nonprime_product_pos m).ne' (primorial_ne_zero m), Finsupp.add_apply]
  rw [hpval] at hv
  omega

private theorem nonprime_product_dvd {a b : ℕ} (h : a ≤ b) : P a ∣ P b := by
  unfold P
  apply Finset.prod_dvd_prod_of_subset
  intro k hk
  obtain ⟨hmem, hn⟩ := Finset.mem_filter.mp hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans h⟩, hn⟩

private theorem nonprime_product_step (m : ℕ) :
    P (m + 1) = if (m + 1).Prime then P m else (m + 1) * P m := by
  unfold P
  have h := Finset.insert_Icc_right_eq_Icc_succ (show 1 ≤ Order.succ m by simp)
  change insert (m + 1) (Finset.Icc 1 m) = Finset.Icc 1 (m + 1) at h
  rw [← h, Finset.filter_insert]
  by_cases hp : (m + 1).Prime
  · simp [hp]
  · simp [hp, Finset.mem_filter, Finset.mem_Icc]

private theorem nonprime_product_previous (m : ℕ) (hp : ¬ m.Prime) (hm : 1 ≤ m) :
    P m = m * P (m - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  simpa [hp] using nonprime_product_step t

private theorem earlier_nonprime (m : ℕ) (hm : 1 ≤ m) :
    ∃ a ≤ m, 1 ≤ a ∧ ¬ a.Prime ∧ P m = P a := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : (m + 1).Prime
    · obtain ⟨a, ha, hp, hnp, hP⟩ := ih (by have := h.two_le; omega)
      exact ⟨a, by omega, hp, hnp, by simpa [h, hP] using nonprime_product_step m⟩
    · exact ⟨m + 1, le_rfl, hm, h, rfl⟩

private theorem strictly_first {n m : ℕ} (hm : 1 < m) (hp : ¬ m.Prime) :
    IsLeast (S n) m ↔ n ∣ P m ∧ ¬ n ∣ P (m - 1) := by
  constructor
  · intro h
    refine ⟨h.1.2.2, ?_⟩
    intro hdiv
    obtain ⟨a, ham, ha1, hpa, hP⟩ := earlier_nonprime (m - 1) (by omega)
    have hm_a := h.2 (show a ∈ S n from ⟨ha1, hpa, by rwa [← hP]⟩)
    omega
  · rintro ⟨hdiv, hnone⟩
    refine ⟨⟨by omega, hp, hdiv⟩, ?_⟩
    intro a ha
    by_contra! hlt
    exact hnone (ha.2.2.trans (nonprime_product_dvd (by omega)))

private theorem prime_lt_of_dvd_nonprime {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hnp : ¬ m.Prime) (hd : p ∣ m) : p ≤ m - 1 := by
  have le := Nat.le_of_dvd (by omega : 0 < m) hd
  have ne : p ≠ m := fun he ↦ hnp (he ▸ hp)
  omega

private theorem critical_exponent {m p : ℕ} (hm : 1 < m) (hp : p.Prime)
    (hnp : ¬ m.Prime) (hd : p ∣ m) :
    (P (m - 1)).factorization p + 1 = (m - 1).factorial.factorization p := by
  have hle := prime_lt_of_dvd_nonprime hm hp hnp hd
  have h1 := (hp.dvd_iff_one_le_factorization (Nat.factorial_ne_zero (m - 1))).mp
    (hp.dvd_factorial.mpr hle)
  rw [nonprime_product_factorization _ _ hp, if_pos hle]
  omega

private theorem find_critical_prime {n m : ℕ} (hn : 0 < n) (hm : 1 < m) (hp : ¬ m.Prime)
    (hdiv : n ∣ P m) (hprev : ¬ n ∣ P (m - 1)) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p ∣ n ∧ p ^ ((m - 1).factorial.factorization p) ∣ n := by
  have hnot : ¬ n.factorization ≤ (P (m - 1)).factorization :=
    fun h ↦ hprev ((Nat.factorization_le_iff_dvd hn.ne' (nonprime_product_pos _).ne').mp h)
  obtain ⟨p, hpgt⟩ : ∃ p, (P (m - 1)).factorization p < n.factorization p := by
    by_contra! h
    exact hnot (fun p ↦ h p)
  have hprime : p.Prime := by
    by_contra h
    have hzero := Nat.factorization_eq_zero_of_not_prime n h
    omega
  have hle := (Nat.factorization_le_iff_dvd hn.ne' (nonprime_product_pos _).ne').mpr hdiv p
  rw [nonprime_product_previous m hp (by omega),
    Nat.factorization_mul (by omega : m ≠ 0) (nonprime_product_pos _).ne', Finsupp.add_apply] at hle
  have hmdiv : p ∣ m := by
    by_contra h
    have hzero := Nat.factorization_eq_zero_of_not_dvd h
    omega
  have hp1 := (hprime.dvd_iff_one_le_factorization hn.ne').mpr (by omega)
  refine ⟨p, hprime, hmdiv, hp1, (hprime.pow_dvd_iff_le_factorization hn.ne').mpr ?_⟩
  rw [← critical_exponent hm hprime hp hmdiv]
  omega

private theorem collision_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 < m) (hp : ¬ m.Prime) :
    (IsLeast (S n) m ∧ IsLeast (S (n + 1)) m) ↔
      (n * (n + 1) ∣ P m ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m ∧
        p ^ ((m - 1).factorial.factorization p) ∣ n ∧
        q ^ ((m - 1).factorial.factorization q) ∣ n + 1) := by
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨hda, hna⟩ := (strictly_first hm hp).mp ha
    obtain ⟨hdb, hnb⟩ := (strictly_first hm hp).mp hb
    obtain ⟨p, hpp, hpm, hpn, hpPow⟩ := find_critical_prime (by omega) hm hp hda hna
    obtain ⟨q, hqq, hqm, hqn, hqPow⟩ := find_critical_prime (by omega) hm hp hdb hnb
    have hneq : p ≠ q := by
      rintro rfl
      have he := Nat.dvd_sub hqn hpn
      rw [show n + 1 - n = 1 by omega] at he
      exact hpp.ne_one (Nat.dvd_one.mp he)
    have hcop : n.Coprime (n + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact ⟨hcop.mul_dvd_of_dvd_of_dvd hda hdb, p, q, hpp, hqq, hneq, hpm, hqm, hpPow, hqPow⟩
  · rintro ⟨hdiv, p, q, hpp, hqq, _, hpm, hqm, hpa, hqa⟩
    constructor
    · apply (strictly_first hm hp).mpr
      refine ⟨(dvd_mul_right n (n + 1)).trans hdiv, ?_⟩
      intro hprev
      have hle := (hpp.pow_dvd_iff_le_factorization (nonprime_product_pos _).ne').mp (hpa.trans hprev)
      rw [← critical_exponent hm hpp hp hpm] at hle
      omega
    · apply (strictly_first hm hp).mpr
      refine ⟨(dvd_mul_left (n + 1) n).trans hdiv, ?_⟩
      intro hprev
      have hle := (hqq.pow_dvd_iff_le_factorization (nonprime_product_pos _).ne').mp (hqa.trans hprev)
      rw [← critical_exponent hm hqq hp hqm] at hle
      omega

private theorem prime_dvd_product_bound {m p : ℕ} (hp : p.Prime) (hd : p ∣ P m) : 2 * p ≤ m := by
  obtain ⟨k, hk, hkd⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp hd
  obtain ⟨⟨hk1, hkm⟩, hkn⟩ := Finset.mem_filter.mp hk |>.imp_left Finset.mem_Icc.mp
  obtain ⟨s, hs⟩ := hkd
  change k = p * s at hs
  have hs2 : 2 ≤ s := by
    by_contra! h
    interval_cases s
    · simp_all
    · apply hkn
      rw [hs, mul_one]
      exact hp
  calc
    2 * p = p * 2 := Nat.mul_comm _ _
    _ ≤ p * s := Nat.mul_le_mul_left p hs2
    _ = k := hs.symm
    _ ≤ m := hkm

private theorem div_le_factorization_factorial {n p : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  have h := Nat.factorization_le_factorization_of_dvd_right (a := p)
    (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  rw [Nat.factorization_factorial_mul hp] at h
  omega

private theorem threshold_bounds {m p q bound : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hpq : p * q ∣ m) (hpow : p ^ (m - 1).factorial.factorization p ≤ bound) :
    q ≤ Nat.log 2 bound + 1 ∧ m ≤ p * (Nat.log p bound + 1) := by
  have hlog := (div_le_factorization_factorial (n := m - 1) hp).trans
    (Nat.le_log_of_pow_le hp.one_lt hpow)
  have hdiv : (m - 1) / p < Nat.log p bound + 1 := Nat.lt_succ_of_le hlog
  have hlt := (Nat.div_lt_iff_lt_mul hp.pos).mp hdiv
  have hmul : m ≤ p * (Nat.log p bound + 1) := by
    rw [Nat.mul_comm] at hlt
    omega
  have hq : q ≤ Nat.log p bound + 1 :=
    Nat.le_of_mul_le_mul_left ((Nat.le_of_dvd hm hpq).trans hmul) hp.pos
  exact ⟨hq.trans (Nat.add_le_add_right (Nat.log_anti_left Nat.one_lt_two hp.two_le) 1), hmul⟩

private theorem threshold_bounds_10pow24 {m p q : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hlt : p < q) (hpq : p * q ∣ m)
    (hpow : p ^ (m - 1).factorial.factorization p ≤ 10 ^ 24) : m ≤ 1040 := by
  obtain ⟨hq, hmul⟩ := threshold_bounds hm hp hpq hpow
  have hlog : Nat.log 2 (10 ^ 24) = 79 := by decide
  have hsmall : p < 81 := by
    rw [hlog] at hq
    omega
  have hcalc : ∀ k : Fin 81, k.val * (Nat.log k.val (10 ^ 24) + 1) ≤ 1040 := by decide
  exact hmul.trans (hcalc ⟨p, hsmall⟩)

/-- Exhaustively test the necessary critical-prime divisibilities through the
given bound on the consecutive indices. -/
def H1 : Prop := ∀ n m p q : ℕ, 1 ≤ n → n + 1 ≤ 10 ^ 24 → 1 < m → m ≤ 1040 →
  p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
  p ^ ((m - 1).factorial.factorization p) ∣ n →
  q ^ ((m - 1).factorial.factorization q) ∣ n + 1 →
  ¬ n * (n + 1) ∣ P m

/-- A loose bound from the published classification of pairs of consecutive
100-smooth integers (Luca and Najman, Corollary 5). -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  (∀ p : ℕ, p.Prime → p ∣ n * (n + 1) → p ≤ 100) → n + 1 ≤ 10 ^ 24

/-- An intersection of consecutive divisors and two prescribed prime-power
multiples can remain only beyond both cutoffs. -/
def H3 : Prop := ∀ m p q : ℕ, 201 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m →
  let A := p ^ ((m - 1).factorial.factorization p)
  let B := q ^ ((m - 1).factorial.factorization q)
  ∀ x y : ℕ, 1 ≤ A * x → 10 ^ 24 < B * y → A * x + 1 = B * y →
    ¬ (A * x) * (B * y) ∣ P m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a349093.main := by
  intro h1 h2 h3 n m hn ha hb
  have hmp : ¬ m.Prime := ha.1.2.1
  have hm : 1 < m := by
    by_contra! h
    have hm1 : m = 1 := by have := ha.1.1; omega
    have hd := hb.1.2.2
    rw [hm1, show P 1 = 1 by decide] at hd
    have := Nat.dvd_one.mp hd
    omega
  obtain ⟨hdiv, p, q, hpp, hqq, hpq, hpm, hqm, hpa, hqa⟩ :=
    (collision_iff hn hm hmp).mp ⟨ha, hb⟩
  by_cases hsmall : n + 1 ≤ 10 ^ 24
  · have hprod : p * q ∣ m := (hpp.coprime_iff_not_dvd.mpr fun h ↦
        hpq ((Nat.dvd_prime hqq).mp h |>.resolve_left hpp.ne_one)).mul_dvd_of_dvd_of_dvd hpm hqm
    have hmb : m ≤ 1040 := by
      rcases lt_or_gt_of_ne hpq with hpq' | hqp
      · exact threshold_bounds_10pow24 (by omega) hpp hpq' hprod
          ((Nat.le_of_dvd (by omega) hpa).trans (by omega))
      · exact threshold_bounds_10pow24 (by omega) hqq hqp (by rwa [Nat.mul_comm])
          ((Nat.le_of_dvd (by omega) hqa).trans hsmall)
    exact h1 n m p q hn hsmall hm hmb hpp hqq hpq hpm hqm hpa hqa hdiv
  have hmlarge : 201 < m := by
    by_contra! hs
    apply hsmall
    exact h2 n hn (fun r hr hd ↦ by
      have hbound := prime_dvd_product_bound hr (hd.trans hdiv)
      omega)
  obtain ⟨x, hx⟩ := hpa
  obtain ⟨y, hy⟩ := hqa
  have hne := h3 m p q hmlarge hpp hqq hpq hpm hqm x y
    (by simpa only [← hx] using hn)
    (by simpa only [← hy] using (lt_of_not_ge hsmall))
    (by rw [← hx, ← hy])
  exact hne (by simpa only [← hx, ← hy] using hdiv)

end OMA.R_oeis_a349093_R1
