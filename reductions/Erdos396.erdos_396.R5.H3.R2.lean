import OMAReductions.R_Erdos396_erdos_396_R5

/-! A fixed finite prime band costs an arbitrarily small fraction of a long
progression. Outside the band, count runs using the digits of the cofactors. -/

-- Credit: @bennybuoy
-- The remainder form of Kummer's criterion below follows the proof of
-- Erdos396.erdos_396.R5.H1 by @Hankyone, credited there to @DPS0340.

namespace OMA.R_Erdos396_erdos_396_R5_H3_R2

open Finset

/-- For a fixed finite prime set, a single digit depth suffices to make the
total loss arbitrarily small relative to T. For each p the leading coefficient
decays geometrically in r, and at fixed r the rounding errors are bounded. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (M D : ℕ), (∀ p ∈ P, Nat.Prime p) →
    ∃ r N : ℕ, ∀ T ≥ N,
      D * (Nat.sqrt (M * T) + 1 + ∑ p ∈ P,
        (T / p ^ (r + 1) + 1) * ((p + 1) / 2) ^ r) ≤ T

/-- Count runs of shifted factors by inspecting each factor m in isolation.
For each large prime divisor p, doubling the cofactor m / p must produce a
carry. The required surplus over the square-sieve density is fixed before T
varies. This is the remaining distribution question. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B Y D : ℕ, 2 ≤ B ∧ k < B ∧ B ≤ Y ∧ 0 < D ∧
    ∀ N : ℕ, ∃ T ≥ N,
      (k + 1) * (T / B) + T / D <
        ((range T).filter fun t =>
          let n := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1
          ∀ i ∈ range (k + 1), ∀ p ∈ (n - i).primeFactors, Y < p →
            let q := (n - i) / p
            ∃ j ∈ Icc 1 (Nat.log p (2 * q)), p ^ j ≤ 2 * (q % p ^ j)).card

private lemma dvd_of_carry {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hc : p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  have hlog := Nat.le_log_of_pow_le hp.one_lt
    (show p ^ j ≤ n + n by have := Nat.mod_le n (p ^ j); omega)
  have hpos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
  by_contra h
  exact hpos.ne' (Nat.factorization_eq_zero_of_not_dvd h)

/-- Appending i as the units digit preserves every carry above that digit. -/
private lemma lift_cofactor_carry {p q i j : ℕ} (hp : p.Prime) (hi : i < p)
    (hc : p ^ j ≤ 2 * (q % p ^ j)) : p ∣ (p * q + i).centralBinom := by
  have hr := Nat.mod_lt q (pow_pos hp.pos j)
  have hlt : p * (q % p ^ j) + i < p ^ (j + 1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hr)
    nlinarith
  have hsplit : p * q + i =
      (p * (q % p ^ j) + i) + p ^ (j + 1) * (q / p ^ j) := by
    have he := congrArg (fun x : ℕ => p * x + i) (Nat.mod_add_div q (p ^ j))
    rw [pow_succ]
    nlinarith
  apply dvd_of_carry (j := j + 1) hp (by omega)
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, pow_succ]
  have := Nat.mul_le_mul_left p hc
  nlinarith

private lemma counted_subset {T A : ℕ} {f : ℕ → Prop} [DecidablePred f]
    (h : A < ((range T).filter f).card) :
    ∃ G : Finset ℕ, G ⊆ range T ∧ A < G.card ∧ ∀ t ∈ G, f t :=
  ⟨_, filter_subset f _, h, fun _ ht => (mem_filter.mp ht).2⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5.H3 := by
  intro hcost hruns k
  obtain ⟨B, Y, D, hB, hk, hY, hD, runs⟩ := hruns k
  let M := B.factorial ^ ((k + 1) ^ 2)
  let P := (Ioc B Y).filter Nat.Prime
  obtain ⟨r, N, cost⟩ := hcost P M (D * (k + 1)) (fun _ h => (mem_filter.mp h).2)
  obtain ⟨T, hT, hcount⟩ := runs N
  obtain ⟨G, hGT, hcard, good⟩ := counted_subset hcount
  refine ⟨B, hB, hk, T, Y, fun _ => r, G, hGT, ?_, ?_⟩
  · have h := cost T hT
    rw [Nat.mul_assoc, Nat.mul_comm D, ← Nat.le_div_iff_mul_le hD] at h
    apply lt_of_le_of_lt _ hcard
    dsimp [M, P] at h
    simp only [Nat.mul_add] at h ⊢
    omega
  · intro t ht p hp hlarge
    let n := M * (t + 1) - 1
    change p ∣ n.descFactorial (k + 1) → p ∣ n.centralBinom
    intro hd
    obtain ⟨i, hi, hpi⟩ := OMA.R_Erdos396_erdos_396_R5.exists_shift_dvd hp hd
    have hM : k + 1 < M := (OMA.R_Erdos396_erdos_396_R5.small_primes k B hB).1
    have hn : k < n := by
      have := Nat.le_mul_of_pos_right M (by omega : 0 < t + 1)
      dsimp [n]
      omega
    have hfac : p ∈ (n - i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpi, by omega⟩
    obtain ⟨j, _, hc⟩ := good t ht i (mem_range.mpr (by omega)) p hfac hlarge
    have hnq : p * ((n - i) / p) + i = n := by
      rw [Nat.mul_div_cancel' hpi]
      omega
    rw [← hnq]
    exact lift_cofactor_carry hp (by omega) hc

end OMA.R_Erdos396_erdos_396_R5_H3_R2
