import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R1

/-!
# Splitting the joint-escape step by the parity of the `z`-exponent

For a witness `n` with `z ∈ S` and `e = n.factorization z`, the balance equation
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` gives `z ^ e + 1 ∣ 2 * n`,
and `z ^ 2 ∣ n` gives `2 ≤ e`. We split on the parity of `e`:

* `H1` (even `e`): additionally `z ^ e + 1 ≡ 2 (mod 4)`, so `(z ^ e + 1) / 2` is an odd
  divisor of `n`;
* `H2` (odd `e ≥ 3`): additionally `z + 1 ∣ 2 * n`, since `z + 1 ∣ z ^ e + 1` for odd `e`.

Each of `H1`, `H2` is the parent statement restricted to one parity class of `e`, with the
derived divisibility facts recorded for the witness (so each assumes strictly more about the
witness). `main` proves those facts and combines the two bounds by `max`.
-/

-- Credit: @usjpin

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R1_H2_R1

/-- Even `z`-exponent fiber: bound `min a e` when `e` is even. -/
def H1 : Prop := ∀ K z : ℕ, ∃ M : ℕ, ∀ a e : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ 0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e ∧
    Even e ∧ 2 ≤ e ∧ z ^ e + 1 ∣ 2 * n ∧ (z ^ e + 1) % 4 = 2) → min a e ≤ M

/-- Odd `z`-exponent fiber: bound `min a e` when `e` is odd (hence `e ≥ 3`). -/
def H2 : Prop := ∀ K z : ℕ, ∃ M : ℕ, ∀ a e : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ 0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e ∧
    Odd e ∧ 3 ≤ e ∧ z ^ e + 1 ∣ 2 * n ∧ z + 1 ∣ 2 * n) → min a e ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R1.H2 := by
  intro h1 h2 K z
  obtain ⟨M1, hM1⟩ := h1 K z
  obtain ⟨M2, hM2⟩ := h2 K z
  refine ⟨max M1 M2, fun a e hw hex => ?_⟩
  obtain ⟨n, hn, hv, hdv, hsq, S, hS, hbad, hK, hz, ha, he⟩ := hex
  obtain ⟨hzp, hz2, hzz⟩ := (hS z).mp hz
  have hn0 : n ≠ 0 := hn.2.ne'
  have hzmem : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hzp, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hzz, hn0⟩
  have hdiv : z ^ e + 1 ∣ 2 * n := by
    have := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hzmem
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at this
    simpa [he, Nat.add_comm] using this
  have he2 : 2 ≤ e := he ▸ (hzp.pow_dvd_iff_le_factorization hn0).mp hzz
  have hzodd : Odd z := hzp.odd_of_ne_two hz2
  rcases Nat.even_or_odd e with hev | hod
  · have hmod : (z ^ e + 1) % 4 = 2 := by
      obtain ⟨k, rfl⟩ := hev
      have hz4 : z ^ 2 % 4 = 1 := by
        obtain ⟨t, rfl⟩ := hzodd
        have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
        omega
      have : z ^ (k + k) % 4 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod, hz4, one_pow] <;> norm_num
      omega
    exact (hM1 a e hw ⟨n, hn, hv, hdv, hsq, S, hS, hbad, hK, hz, ha, he, hev, he2, hdiv, hmod⟩).trans
      (le_max_left _ _)
  · have h3 : 3 ≤ e := by obtain ⟨k, rfl⟩ := hod; omega
    have hz1 : z + 1 ∣ 2 * n := by
      have := Odd.nat_add_dvd_pow_add_pow z 1 hod
      simp only [one_pow] at this
      exact this.trans hdiv
    exact (hM2 a e hw ⟨n, hn, hv, hdv, hsq, S, hS, hbad, hK, hz, ha, he, hod, h3, hdiv, hz1⟩).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R1_H2_R1
