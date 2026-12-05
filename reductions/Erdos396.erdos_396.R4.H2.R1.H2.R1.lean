import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1

/-!
For a fixed prime p, each cofactor q gives a forbidden integer by multiplying
q by p to the power one more than the valuation of its central binomial
coefficient. A sufficiently long gap between forbidden integers contains a
whole window ending at a multiple of the required modulus minus one.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1

/-- Multiplication by the base appends a zero digit to each summand in Kummer's formula. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime →
    (p * q).centralBinom.factorization p = q.centralBinom.factorization p

/-- Above some fixed prime cutoff, the numbers
    q times p to the power 1 + v_p(C(2q,q)) leave arbitrarily long gaps. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ L : ℕ, ∃ a : ℕ, ∀ p q : ℕ, p.Prime → B < p →
    p ^ (q.centralBinom.factorization p + 1) * q ∉ Set.Ioc a (a + L)

theorem scale (h : H1) {p : ℕ} (hp : p.Prime) (q e : ℕ) :
    (p ^ e * q).centralBinom.factorization p = q.centralBinom.factorization p := by
  induction e with
  | zero => simp
  | succ e ih => simpa only [pow_succ', Nat.mul_assoc] using (h p (p ^ e * q) hp).trans ih

/-- The forbidden values for p are exactly the positive integers at which the
    exponent of p is too large for the integer's own central binomial coefficient. -/
theorem obstruction_iff (h : H1) {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    m.centralBinom.factorization p < m.factorization p ↔
      ∃ q : ℕ, p ^ (q.centralBinom.factorization p + 1) * q = m := by
  constructor
  · intro ht
    obtain ⟨q, hq⟩ := (hp.pow_dvd_iff_le_factorization hm).mpr (Nat.succ_le_of_lt ht)
    have he := scale h hp q (m.centralBinom.factorization p + 1)
    rw [← hq] at he
    exact ⟨q, by rw [← he]; exact hq.symm⟩
  · rintro ⟨q, hq⟩
    have he := scale h hp q (q.centralBinom.factorization p + 1)
    rw [hq] at he
    rw [he]
    exact (hp.pow_dvd_iff_le_factorization hm).mp ⟨q, hq.symm⟩

/-- A carry of m + m survives a shift by i < p when p divides m.
    The first position never carries for m, and at every subsequent position
    the next multiple of the modulus is at least p away. -/
theorem carry_transport {p m i : ℕ} (hp : p.Prime) (hd : p ∣ m) (hi : i < p) :
    m.centralBinom.factorization p ≤
      ((Finset.Icc 2 (Nat.log p (2 * (m + i)))).filter
        (fun j => p ^ j ≤ 2 * ((m + i) % p ^ j))).card := by
  rw [Nat.centralBinom, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (m + m)))]
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hj, hc⟩ := Finset.mem_filter.mp hj
  obtain ⟨hj1, hjlog⟩ := Finset.mem_Ico.mp hj
  have hj2 : 2 ≤ j := by
    by_contra! hj'
    obtain rfl : j = 1 := by omega
    simp [Nat.mod_eq_zero_of_dvd hd, hp.ne_zero] at hc
  have hdj : p ∣ p ^ j := dvd_pow_self p (by omega)
  have hlt := Nat.mod_lt m (pow_pos hp.pos j)
  have hgap := Nat.le_of_dvd (by omega : 0 < p ^ j - m % p ^ j)
    (Nat.dvd_sub hdj ((Nat.dvd_mod_iff hdj).mpr hd))
  have hshift : m % p ^ j + i < p ^ j := by omega
  have himod : i % p ^ j = i := Nat.mod_eq_of_lt (by omega)
  have hmod : (m + i) % p ^ j = m % p ^ j + i := by
    rw [Nat.add_mod, himod, Nat.mod_eq_of_lt hshift]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨hj2, ?_⟩, by rw [hmod]; omega⟩
  exact (Nat.le_of_lt_succ hjlog).trans (Nat.log_mono_right (by omega))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1.H2 := by
  intro hscale ⟨B, gaps⟩ k hk
  let C := max B (2 * k)
  let D := C.factorial ^ (k + 1)
  have hD : 0 < D := pow_pos (Nat.factorial_pos _) _
  obtain ⟨a, hgap⟩ := gaps (k + D)
  let x := a + k + D + 1
  let n := x - x % D - 1
  have hrem := Nat.mod_lt x hD
  have hlo : a + k < n := by dsimp [n, x] at *; omega
  have hhi : n ≤ a + (k + D) := by dsimp [n, x]; omega
  have hDn : D ∣ n + 1 := by
    use x / D
    have hx := Nat.mod_add_div x D
    dsimp [n]
    omega
  have hsmall (p : ℕ) (hp : p.Prime) (hpc : p ≤ C) : p ^ (k + 1) ∣ n + 1 :=
    (pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr hpc) (k + 1)).trans hDn
  have hbase (p : ℕ) (hp : p.Prime) (hpc : p ≤ C) : p ∣ n + 1 :=
    (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (hsmall p hp hpc)
  have hcut : 2 * k ≤ C := le_max_right _ _
  refine ⟨n, by omega, fun p hp hpk => hsmall p hp (by omega),
    fun p hp _ hpk => hbase p hp (by omega), ?_⟩
  intro p hp hpk i hi
  by_cases hpc : p ≤ C
  · rw [OMA.R_Erdos396_erdos_396_R4_H2_R1.middle_prime_factorization_zero
        (by omega : k < n) hp (by omega) (hbase p hp hpc) hi]
    exact Nat.zero_le _
  by_cases hd : p ∣ n - i
  · have hself : (n - i).factorization p ≤ (n - i).centralBinom.factorization p := by
      by_contra! ht
      obtain ⟨q, hq⟩ := (obstruction_iff hscale (by omega : n - i ≠ 0) hp).mp ht
      have hB : B ≤ C := le_max_left _ _
      apply hgap p q hp (by omega)
      rw [hq]
      exact ⟨by omega, by omega⟩
    have ht := carry_transport (i := i) hp hd (by omega)
    rw [Nat.sub_add_cancel (by omega : i ≤ n)] at ht
    exact hself.trans ht
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1
