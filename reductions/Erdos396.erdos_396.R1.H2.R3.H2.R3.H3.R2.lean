import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3

/-!
# A factorial progression and a square-divisor sieve for Erdős 396

For `k = 5`, the explicit witness `147949199` satisfies the two valuation bounds.
For `k ≥ 6`, write `M = (y!)²` and take endpoints `n = M(t+1)-1`. For every prime `p ≤ y`
and offset `i+1 ≤ y`, the next power above the valuation of `i+1` divides
`n+1`. This bounds the valuation of `n-i` by that of `i+1`. Summing gives
the required factorial valuation at small primes. For `k < p ≤ y` the bound
is at most one.

H1 asks for sufficiently many indices with at least one carry at each prime
above `k` dividing the block. H2 bounds the number of indices having a repeated
prime above `y`. For H2, each offset excludes at most `X/p² + 1` indices per
prime, since `M` is invertible modulo `p²`. Sum over `y < p ≤ √(MX)`, using
the telescoping majorant `1/(p(p-1))` for `1/p²`. The resulting bound is
`(k+1)(X/y + √(MX))`, which suffices once `X ≥ M y²`.
-/
-- Reduction Erdos396.erdos_396.R1.H2.R3.H2.R3.H3.R2 of step Erdos396.erdos_396.R1.H2.R3.H2.R3.H3
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2
open Finset

/-- Arbitrarily long prefixes of a factorial progression with many one-carry candidates. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∃ y : ℕ, k + 1 ≤ y ∧ ∀ B : ℕ, ∃ X ≥ B, ∃ s : Finset ℕ,
    s ⊆ range X ∧ 2 * (k + 1) * X < y * s.card ∧
    ∀ t ∈ s, let n := y.factorial ^ 2 * (t + 1) - 1
             ∀ p : ℕ, p.Prime → k < p → ∀ i ≤ k, p ∣ n - i →
               ∃ j ∈ Icc 1 (Nat.log p (2 * n)), 2 * (n / p ^ j) < (2 * n) / p ^ j

/-- A tail estimate for squares of primes beyond the fixed progression modulus. -/
def H2 : Prop :=
  ∀ k y : ℕ, 6 ≤ k → k + 1 ≤ y → ∃ B : ℕ, ∀ X ≥ B, ∃ b : Finset ℕ,
    y * b.card ≤ 2 * (k + 1) * X ∧
    ∀ t < X, let n := y.factorial ^ 2 * (t + 1) - 1
             ∀ p : ℕ, p.Prime → y < p → ∀ i ≤ k, p ^ 2 ∣ n - i → t ∈ b

lemma val_factorial_sum (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

lemma block_val_le {p y n i : ℕ} (hp : p.Prime) (hpy : p ≤ y) (hi : i + 1 ≤ y)
    (hin : i ≤ n) (hm : y.factorial ^ 2 ∣ n + 1) :
    padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  let : Fact p.Prime := ⟨hp⟩
  have ha : p ^ padicValNat p (i + 1) ∣ i + 1 :=
    (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).2 le_rfl
  have hb : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 := by
    apply dvd_trans _ hm
    rw [pow_succ, pow_two]
    exact Nat.mul_dvd_mul (ha.trans (Nat.dvd_factorial (by omega) hi))
      (Nat.dvd_factorial hp.pos hpy)
  by_contra! h
  have hz : n - i ≠ 0 := by
    intro he
    simp [he] at h
  have hd := (padicValNat_dvd_iff_le (p := p) hz).2 (show padicValNat p (i + 1) + 1 ≤ _ by omega)
  have hd' := Nat.dvd_sub hb hd
  rw [show n + 1 - (n - i) = i + 1 by omega] at hd'
  exact pow_succ_padicValNat_not_dvd (Nat.succ_ne_zero i) hd'


lemma five_block :
    ∃ n : ℕ, 5 < n ∧
      (∃ L : ℕ → ℕ, ∀ p : ℕ, p.Prime → p ≤ 5 →
        p ^ L p ∣ n + 1 ∧ ∑ i ∈ range (5 + 1), padicValNat p (n - i) ≤ L p) ∧
      (∀ p : ℕ, p.Prime → 5 < p → ∀ i : ℕ, i ≤ 5 → p ∣ n - i →
        padicValNat p (n - i) ≤
          ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j))) := by
  refine ⟨147949199, by decide, ⟨fun p => padicValNat p 720, ?_⟩, ?_⟩
  · intro p hp hle
    interval_cases p <;> first | (exfalso; norm_num at hp; done) | decide +kernel
  · intro p hp hgt i hi hd
    have hf := Nat.mem_primeFactors.mpr ⟨hp, hd, (by omega : 147949199 - i ≠ 0)⟩
    interval_cases i
    · rw [show (147949199 - 0 : ℕ).primeFactors = {37, 67, 1613} by decide +kernel] at hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> first | omega | decide +kernel
    · rw [show (147949199 - 1 : ℕ).primeFactors = {2, 17, 271, 16057} by decide +kernel] at hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> first | omega | decide +kernel
    · rw [show (147949199 - 2 : ℕ).primeFactors = {3, 11, 41, 43, 2543} by decide +kernel] at hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> first | omega | decide +kernel
    · rw [show (147949199 - 3 : ℕ).primeFactors = {2, 151, 397, 617} by decide +kernel] at hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> first | omega | decide +kernel
    · rw [show (147949199 - 4 : ℕ).primeFactors = {5, 4643, 6373} by decide +kernel] at hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> first | omega | decide +kernel
    · rw [show (147949199 - 5 : ℕ).primeFactors = {2, 3, 2731, 9029} by decide +kernel] at hf
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> first | omega | decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3.H3 := by
  intro h1 h2 k hk
  rcases eq_or_lt_of_le hk with rfl | hmore
  · exact five_block
  obtain ⟨y, hy, hs⟩ := h1 k hmore
  obtain ⟨B, hb⟩ := h2 k y hmore hy
  obtain ⟨X, hX, s, hsX, hsc, hcarry⟩ := hs B
  obtain ⟨b, hbc, hbad⟩ := hb X hX
  have hns : ¬ s ⊆ b := by
    intro h
    have hc := Nat.mul_le_mul_left y (Finset.card_le_card h)
    omega
  obtain ⟨t, hts, htb⟩ := Finset.not_subset.mp hns
  let n := y.factorial ^ 2 * (t + 1) - 1
  have hyf : y ≤ y.factorial := Nat.self_le_factorial y
  have hf := Nat.factorial_pos y
  have hsq : y.factorial ≤ y.factorial ^ 2 := by nlinarith
  have hprod : y.factorial ^ 2 ≤ y.factorial ^ 2 * (t + 1) := by
    rw [Nat.mul_succ]; omega
  have hbig : k < n := by
    dsimp [n]
    have : y.factorial < y.factorial ^ 2 := by nlinarith
    omega
  have hm : y.factorial ^ 2 ∣ n + 1 := by
    have he : n + 1 = y.factorial ^ 2 * (t + 1) := by dsimp [n]; omega
    rw [he]
    exact dvd_mul_right _ _
  refine ⟨n, hbig, ⟨fun p => padicValNat p (k + 1).factorial, ?_⟩, ?_⟩
  · intro p hp hpk
    let : Fact p.Prime := ⟨hp⟩
    have hv : p ^ padicValNat p (k + 1).factorial ∣ (k + 1).factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).2 le_rfl
    refine ⟨hv.trans ((Nat.factorial_dvd_factorial hy).trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hm)), ?_⟩
    change _ ≤ padicValNat p (k + 1).factorial
    rw [← val_factorial_sum p]
    exact sum_le_sum fun i hi => block_val_le hp (by omega)
      (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega) hm
  · intro p hp hkp i hik hdiv
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨j, hj, hjpos⟩ := hcarry t hts p hp hkp i hik hdiv
    have hval : padicValNat p (n - i) ≤ 1 := by
      by_cases hpy : p ≤ y
      · have hv := block_val_le hp hpy (by omega : i + 1 ≤ y) (by omega : i ≤ n) hm
        have hpow : ¬ p ^ 2 ∣ i + 1 := by
          intro hd
          have := Nat.le_of_dvd (Nat.succ_pos i) hd
          have := hp.two_le
          nlinarith [show i + 1 ≤ p by omega]
        have := mt (padicValNat_dvd_iff_le (by omega : i + 1 ≠ 0)).2 hpow
        omega
      · have he : n - i ≠ 0 := by omega
        have hfree : ¬ p ^ 2 ∣ n - i := fun hd =>
          htb (hbad t (mem_range.mp (hsX hts)) p hp (by omega) i hik hd)
        have := mt (padicValNat_dvd_iff_le he).2 hfree
        omega
    have hone : 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by change 2 * (n / p ^ j) < (2 * n) / p ^ j at hjpos; omega
    exact hval.trans (hone.trans (single_le_sum (f := fun j => (2 * n) / p ^ j - 2 * (n / p ^ j))
      (fun _ _ => Nat.zero_le _) hj))

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R2
