import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2

/-!
A factorial progression makes all small-prime carry demands automatic.
Only the large-prime carry conditions at the individual window terms remain.
-/

namespace OMA.Erdos396FactorialProgression

open Finset

private theorem same_factorization_of_high_sum {p m z L : ℕ} (hp : p.Prime)
    (hm : m ≠ 0) (hz : z ≠ 0) (hLarge : z.factorization p < L)
    (hSum : p ^ L ∣ m + z) : m.factorization p = z.factorization p := by
  let e := z.factorization p
  have hpow {d : ℕ} (hd : d ≤ L) : p ^ d ∣ m + z :=
    (Nat.pow_dvd_pow p hd).trans hSum
  have hzDvd : p ^ e ∣ z := (hp.pow_dvd_iff_le_factorization hz).mpr le_rfl
  have hmDvd : p ^ e ∣ m := by
    simpa only [Nat.add_sub_cancel] using Nat.dvd_sub (hpow hLarge.le) hzDvd
  have lower : e ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm).mp hmDvd
  have upper : m.factorization p ≤ e := by
    by_contra! h
    have hmSucc : p ^ (e + 1) ∣ m := (hp.pow_dvd_iff_le_factorization hm).mpr (by omega)
    have hzSucc : p ^ (e + 1) ∣ z := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub (hpow (by omega)) hmSucc
    have := (hp.pow_dvd_iff_le_factorization hz).mp hzSucc
    omega
  exact le_antisymm upper lower

/-- The progression `n + 1 ≡ 0 mod ((k+1)!)²` fixes every small-prime demand
to that of `(k+1)!`. The initial carries supplied by `n + 1` cover it. -/
theorem small_prime_budget_in_progression {n k p : ℕ} (hn : k < n)
    (hProgression : ((k + 1).factorial)^2 ∣ n + 1)
    (hp : p.Prime) (hpk : p ≤ k)
    (hPrefix : ∀ L, p ^ L ∣ n + 1 →
      L ≤ ((Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) :
    ∑ i ∈ range (k + 1), padicValNat p (n - i) ≤
      ((Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  let F := (k + 1).factorial
  let e := F.factorization p
  have hF0 : F ≠ 0 := Nat.factorial_ne_zero _
  have hpF : p ∣ F := Nat.dvd_factorial hp.pos (by omega)
  have he : 0 < e := hp.factorization_pos_of_dvd hF0 hpF
  have hpowF : p ^ e ∣ F := (hp.pow_dvd_iff_le_factorization hF0).mpr le_rfl
  have hSum : p ^ (e + e) ∣ n + 1 := by
    rw [pow_add]
    exact (mul_dvd_mul hpowF hpowF).trans (by simpa only [pow_two] using hProgression)
  have hSame (i : ℕ) (hi : i ∈ range (k + 1)) :
      padicValNat p (n - i) = (i + 1).factorization p := by
    have hik := mem_range.mp hi
    have hiDvd : i + 1 ∣ F := Nat.dvd_factorial (Nat.succ_pos _) hik
    have hiBound : (i + 1).factorization p ≤ e :=
      (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero _) hF0).mpr hiDvd p
    have hEq : (n - i) + (i + 1) = n + 1 := by omega
    rw [← Nat.factorization_def _ hp]
    exact same_factorization_of_high_sum (L := e + e) hp (by omega) (Nat.succ_ne_zero _) (by omega)
      (by simpa only [hEq] using hSum)
  have hDemand : ∑ i ∈ range (k + 1), padicValNat p (n - i) = e := by
    rw [sum_congr rfl hSame]
    change (∑ i ∈ range (k + 1), (i + 1).factorization p) = ((k + 1).factorial).factorization p
    rw [Nat.factorial_eq_prod_range_add_one,
      Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)]
  have hSubset :
      (Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) ⊆
      (Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hjRange, hjCarry⟩ := mem_filter.mp hj
    obtain ⟨hjOne, hjLog⟩ := mem_Icc.mp hjRange
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hjOne,
      Nat.lt_succ_of_le (hjLog.trans (Nat.log_le_self p (2 * n)))⟩, hjCarry⟩
  rw [hDemand]
  exact (by omega : e ≤ e + e).trans ((hPrefix (e + e) hSum).trans (card_le_card hSubset))

end OMA.Erdos396FactorialProgression

namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R2

open Finset

/-- A large divisor of an individual term preserves all its carries at the endpoint. -/
def H1 : Prop :=
  ∀ p k n i : ℕ, k < p → i ≤ k → k < n → p ∣ n - i →
    ((Ico 1 (2 * (n - i) + 1)).filter (fun j => p ^ j ≤ 2 * ((n - i) % p ^ j))).card ≤
    ((Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card

/-- A window in the factorial progression with enough carries at its own terms
for the primes larger than the window parameter. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → ∃ n : ℕ, k < n ∧ ((k + 1).factorial)^2 ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k < p → ∀ i : ℕ, i ≤ k → p ∣ n - i →
      padicValNat p (n - i) ≤ ((Ico 1 (2 * (n - i) + 1)).filter
        (fun j => p ^ j ≤ 2 * ((n - i) % p ^ j))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2.H4 := by
  intro transfer witness _ _ _ prefixCarries _ k hk
  obtain ⟨n, hn, hProgression, hLarge⟩ := witness k hk
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hpk
    exact OMA.Erdos396FactorialProgression.small_prime_budget_in_progression hn hProgression hp hpk
      (fun L hL => prefixCarries p n L hp (by omega) hL)
  · intro p hp hkp i hik hd
    exact (hLarge p hp hkp i hik hd).trans
      (transfer p k n i hkp hik hn hd)

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R2_H4_R2
