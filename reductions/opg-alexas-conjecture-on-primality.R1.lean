import OMAStatements.S_opg_alexas_conjecture_on_primality

/-!
# Reduction R1 for opg-alexas-conjecture-on-primality

Prime direction (proved here): with `K = ⌊p ^ (1/3) / 2⌋₊` we have `(2K) ^ 3 ≤ p`, so every
`2i + 1` with `1 ≤ i ≤ K` lies in `[3, p)`. It is coprime to the prime `p`, so by Fermat each
term `(2i + 1) ^ (p - 1) % p` is `1` and the sum is `K`.
The converse (no composite `p ≥ 8` passes the test) is split by the parity of `p`.
-/

namespace OMA.R_opg_alexas_conjecture_on_primality_R1

/-- Even composites fail the test. -/
def H1 : Prop :=
  ∀ p : ℕ, 8 ≤ p → Even p →
    ∑ i ∈ Finset.Icc 1 ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊, (2 * i + 1) ^ (p - 1) % p ≠
      ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊

/-- Odd composites fail the test. -/
def H2 : Prop :=
  ∀ p : ℕ, 8 ≤ p → Odd p → ¬ p.Prime →
    ∑ i ∈ Finset.Icc 1 ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊, (2 * i + 1) ^ (p - 1) % p ≠
      ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊

theorem cube_le (p : ℕ) : (2 * ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊) ^ 3 ≤ p := by
  set K := ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hr0 : (0 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hp0 _
  have hK : (K : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) / 2 := Nat.floor_le (by positivity)
  have h2K : ((2 * K : ℕ) : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 3) := by push_cast; linarith
  have hcube : (((2 * K : ℕ) : ℝ)) ^ 3 ≤ ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h2K 3
  have hid : ((p : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = p := by
    have := Real.rpow_inv_natCast_pow hp0 (n := 3) (by norm_num)
    simpa [one_div] using this
  rw [hid] at hcube
  exact_mod_cast hcube

theorem prime_dir (p : ℕ) (hp : p.Prime) :
    ∑ i ∈ Finset.Icc 1 ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊, (2 * i + 1) ^ (p - 1) % p =
      ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊ := by
  have hc := cube_le p
  set K := ⌊(p : ℝ) ^ ((1 : ℝ) / 3) / 2⌋₊
  have hterm : ∀ i ∈ Finset.Icc 1 K, (2 * i + 1) ^ (p - 1) % p = 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hK1 : 1 ≤ K := le_trans hi.1 hi.2
    have hlt : 2 * i + 1 < p := by
      have h8 : 8 * K ≤ (2 * K) ^ 3 := by
        have : 1 ≤ K ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      omega
    have hcop : Nat.Coprime (2 * i + 1) p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hp] at this
    rw [this]
    exact Nat.mod_eq_of_lt hp.one_lt
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_opg_alexas_conjecture_on_primality.main := by
  intro h1 h2 p hp8
  constructor
  · exact prime_dir p
  · intro hs
    by_contra hnp
    rcases Nat.even_or_odd p with he | ho
    · exact h1 p hp8 he hs
    · exact h2 p hp8 ho hnp hs

end OMA.R_opg_alexas_conjecture_on_primality_R1
