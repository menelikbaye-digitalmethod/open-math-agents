import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3

/-!
# Erdős 1052: Lucas's 1878 Fermat-Divisor Obstruction in Frei's `4 ∣ v_2(n)` Family

In Frei's family with `4 ∣ a` (`a := n.factorization 2 ≥ 52`), writing `k := a.factorization 2 ≥ 2`
yields `a = 2 ^ k * m` with `Odd m`, so the `k`-th Fermat number `F_k = 2 ^ (2 ^ k) + 1` divides
`1 + 2 ^ a`, which in turn divides `n` by the unitary divisor product identity.

Isolating Lucas's 1878 Fermat-divisor theorem (`H1`: for every `k ≥ 2`, there exists a prime
`q ∣ 2 ^ (2 ^ k) + 1` with `2 ^ (k + 2) ∣ q - 1` and `q % 48 = 17`), the Frei-family constraint
that every `q ≡ 2 (mod 3)` dividing `n` has even valuation unconditionally forces a repeated
Fermat prime `q ^ 2 ∣ n` with `2 ^ (k + 2) ∣ q - 1`, `q % 48 = 17`, and `Even (n.factorization q)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R6_H3_R3 (one_add_two_pow_dvd)

/-- Lucas's 1878 theorem with mod-3 pigeonhole: every Fermat number `F_k = 2 ^ (2 ^ k) + 1`
with `2 ≤ k` has a prime divisor `q` satisfying `2 ^ (k + 2) ∣ q - 1` and `q % 48 = 17`. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ (2 ^ k) + 1 ∧
    2 ^ (k + 2) ∣ q - 1 ∧ q % 48 = 17

/-- Frei's `4 ∣ v_2(n)` family enriched with a forced repeated prime divisor `q ∣ F_{v_2(v_2(n))}`
satisfying `2 ^ (v_2(v_2(n)) + 2) ∣ q - 1`, `q % 48 = 17`, `Even (n.factorization q)`, and
`q ^ 2 ∣ n`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    52 ≤ n.factorization 2 → 4 ∣ n.factorization 2 →
    ¬ 3 ∣ n → ¬ 5 ∣ 1 + 2 ^ n.factorization 2 →
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 6 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p % 3 = 2 →
      Even (n.factorization p) ∧ (1 + p ^ n.factorization p) % 8 = 2) →
    (∃ q ∈ n.primeFactors, q ∣ 2 ^ (2 ^ (n.factorization 2).factorization 2) + 1 ∧
      2 ^ ((n.factorization 2).factorization 2 + 2) ∣ q - 1 ∧
      q % 48 = 17 ∧ Even (n.factorization q) ∧ q ^ 2 ∣ n) →
    n.factorization 2 ≤ A₂

lemma pow_add_one_dvd_mul_odd (x d m : ℕ) :
    x ^ d + 1 ∣ x ^ (d * (2 * m + 1)) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : d * (2 * (m + 1) + 1) = d * (2 * m + 1) + 2 * d := by ring
    rw [hmul, ← Int.natCast_dvd_natCast]
    have hih : ((x ^ d + 1 : ℕ) : ℤ) ∣ ((x ^ (d * (2 * m + 1)) + 1 : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr ih
    have hid : ((x ^ (d * (2 * m + 1) + 2 * d) + 1 : ℕ) : ℤ) =
        ((x ^ d + 1 : ℕ) : ℤ) * ((x : ℤ) ^ (d * (2 * m + 1) + d) - (x : ℤ) ^ (d * (2 * m + 1))) +
        ((x ^ (d * (2 * m + 1)) + 1 : ℕ) : ℤ) := by
      push_cast
      have h1 : (x : ℤ) ^ (d * (2 * m + 1) + 2 * d) =
          (x : ℤ) ^ d * (x : ℤ) ^ (d * (2 * m + 1) + d) := by
        rw [← pow_add]; congr 1; ring
      have h2 : (x : ℤ) ^ (d * (2 * m + 1) + d) =
          (x : ℤ) ^ d * (x : ℤ) ^ (d * (2 * m + 1)) := by
        rw [← pow_add]; congr 1; ring
      linarith
    rw [hid]
    exact dvd_add (dvd_mul_right _ _) hih

lemma fermat_dvd_two_pow_add_one {a : ℕ} (ha : a ≠ 0) :
    2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := by
  set k := a.factorization 2
  have hmul : 2 ^ k * (a / 2 ^ k) = a := Nat.mul_div_cancel' (Nat.ordProj_dvd a 2)
  have hodd : Odd (a / 2 ^ k) := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2dvd : 2 ∣ a / 2 ^ k := Nat.dvd_of_mod_eq_zero (by omega)
    have hpow_dvd : 2 ^ (k + 1) ∣ a := by
      rcases h2dvd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      calc
        a = 2 ^ k * (a / 2 ^ k) := hmul.symm
        _ = 2 ^ k * (2 * r) := by rw [hr]
        _ = 2 ^ (k + 1) * r := by rw [pow_succ]; ring
    have hle : k + 1 ≤ a.factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp hpow_dvd
    omega
  rcases hodd with ⟨m, hm⟩
  have ha_eq : a = 2 ^ k * (2 * m + 1) := by rw [← hmul, hm]
  rw [ha_eq]
  exact pow_add_one_dvd_mul_odd 2 (2 ^ k) m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R3.H2 := by
  intro hLucas ⟨A₂, hCore⟩
  refine ⟨A₂, fun n hn h52 h4 hno3 hno5 hcard hmod3 hsimple hmod2 => ?_⟩
  set a := n.factorization 2
  have ha_ne : a ≠ 0 := by omega
  have hk2 : 2 ≤ a.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization ha_ne).mp (by simpa using h4)
  obtain ⟨q, hq_pr, hq_fermat, hq_ord, hq_mod48⟩ := hLucas (a.factorization 2) hk2
  have hferm_dvd : 2 ^ (2 ^ a.factorization 2) + 1 ∣ 1 + 2 ^ a := by
    simpa [add_comm] using fermat_dvd_two_pow_add_one ha_ne
  have hq_dvd_n : q ∣ n := dvd_trans hq_fermat (dvd_trans hferm_dvd (one_add_two_pow_dvd hn))
  have hq_mem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd_n, hn.2.ne'⟩
  have hq_ne2 : q ≠ 2 := by omega
  have hq_mod3 : q % 3 = 2 := by omega
  have hq_even : Even (n.factorization q) := (hmod2 q hq_mem hq_ne2 hq_mod3).1
  have hq_pos : 1 ≤ n.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hq_pr hn.2.ne' hq_dvd_n
  have hq_ge2 : 2 ≤ n.factorization q := by
    rcases hq_even with ⟨t, ht⟩
    omega
  have hq_sq_dvd : q ^ 2 ∣ n :=
    dvd_trans (pow_dvd_pow q hq_ge2) (Nat.ordProj_dvd n q)
  exact hCore n hn h52 h4 hno3 hno5 hcard hmod3 hsimple hmod2
    ⟨q, hq_mem, hq_fermat, hq_ord, hq_mod48, hq_even, hq_sq_dvd⟩

end OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R2
