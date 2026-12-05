import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1

/-!
# Splitting the fixed-fiber step by the parity of the `2`-exponent

For a witness `n` with `a = n.factorization 2 = padicValNat 2 n` and `2 ^ a + 1 ∣ n / 2 ^ a`
(recorded by the parent), and `e = n.factorization z` for the repeated odd prime `z ∈ S`:
the balance equation `∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n` gives
`z ^ e + 1 ∣ 2 * n`, and `z ^ 2 ∣ n` gives `2 ≤ e`. We split on the parity of `a`:

* `H1` (odd `a`): `3 ∣ 2 ^ a + 1`, hence `3 ∣ n`, i.e. the prime `3` divides the witness;
* `H2` (even `a ≥ 2`): `2 ^ a + 1 ≡ 2 (mod 3)` and `≡ 1 (mod 4)`.

Each is the parent statement restricted to one parity class of `a`, with these derived
facts recorded for the witness. `main` proves them and combines the bounds by `max`.
-/

-- Credit: @usjpin

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1_H2_R1

/-- Odd `2`-exponent fiber: here `3` divides the witness. -/
def H1 : Prop := ∀ K z e : ℕ, ∃ A : ℕ, ∀ a : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ 0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e ∧
    Odd a ∧ 2 ≤ e ∧ z ^ e + 1 ∣ 2 * n ∧ 3 ∣ n) → a ≤ A

/-- Even `2`-exponent fiber (`a ≥ 2`): `2 ^ a + 1 ≡ 2 (mod 3)` and `≡ 1 (mod 4)`. -/
def H2 : Prop := ∀ K z e : ℕ, ∃ A : ℕ, ∀ a : ℕ, (let w : ℕ := (2^a + 1) * (z^e + 1);
      (insert z (w.primeFactors.filter fun q => q ≠ 2 ∧ q^2 ∣ w)).card ≤ K) →
  (∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧ 0 < padicValNat 2 n ∧ 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧
    ∃ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
    S.card ≤ K ∧ z ∈ S ∧ n.factorization 2 = a ∧ n.factorization z = e ∧
    Even a ∧ 2 ≤ a ∧ 2 ≤ e ∧ z ^ e + 1 ∣ 2 * n ∧ (2 ^ a + 1) % 3 = 2 ∧ (2 ^ a + 1) % 4 = 1) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1.H2 := by
  intro h1 h2 K z e
  obtain ⟨A1, hA1⟩ := h1 K z e
  obtain ⟨A2, hA2⟩ := h2 K z e
  refine ⟨max A1 A2, fun a hw hex => ?_⟩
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
  have hpa : padicValNat 2 n = a := by
    rw [← ha, Nat.factorization_def n Nat.prime_two]
  have hdv' : 2 ^ a + 1 ∣ n / 2 ^ a := by rw [← hpa]; exact hdv
  have h2a : 2 ^ a ∣ n := hpa ▸ (pow_padicValNat_dvd (p := 2) (n := n))
  have hfac : 2 ^ a + 1 ∣ n := hdv'.trans (Nat.div_dvd_of_dvd h2a)
  rcases Nat.even_or_odd a with hev | hod
  · have ha2 : 2 ≤ a := by obtain ⟨k, rfl⟩ := hev; omega
    obtain ⟨k, rfl⟩ := hev
    have h4 : 2 ^ (k + k) % 4 = 0 := by
      have hk : 1 ≤ k := by omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [show j + 1 + (j + 1) = 2 + 2 * j by ring, pow_add]
      simp [Nat.mul_mod_right]
    have h3 : 2 ^ (k + k) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod] <;> norm_num
    exact (hA2 (k + k) hw ⟨n, hn, hv, hdv, hsq, S, hS, hbad, hK, hz, ha, he, ⟨k, rfl⟩, ha2, he2,
      hdiv, by omega, by omega⟩).trans (le_max_right _ _)
  · have h3 : 3 ∣ 2 ^ a + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow 2 1 hod
      simpa using this
    exact (hA1 a hw ⟨n, hn, hv, hdv, hsq, S, hS, hbad, hK, hz, ha, he, hod, he2, hdiv,
      h3.trans hfac⟩).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R1_H2_R1
