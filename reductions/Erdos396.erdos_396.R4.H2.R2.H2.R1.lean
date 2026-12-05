import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2

/-!
On the progression with modulus M = (B!)^(k+1), the primes up to B are
already controlled. For B < p ≤ Y, a square divisor costs at most one
residue class modulo p² per offset. Compare this sieve loss with the number
of indices where all window factors are Y-smooth and each prime divisor
above B sees a high base-p digit of n. A surviving index needs only one
carry per such prime, regardless of the location of that digit.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1

open Finset
open scoped Classical BigOperators

/-- Upper bound for the number of indices struck by a medium prime square. -/
def H1 : Prop :=
  ∀ k B Y T : ℕ, k + 2 ≤ B →
    let M := B.factorial ^ (k + 1)
    ((range T).filter fun t =>
      ∃ p ∈ (Ioc B Y).filter Nat.Prime, ∃ i ≤ k,
        p ^ 2 ∣ (M * (t + 1) - 1) - i).card ≤
      (k + 1) * ∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1)

/-- Lower bound for smooth windows with an upper-half digit above the units
place for each prime divisor exceeding B. This count allows square divisors. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B Y T : ℕ, k + 2 ≤ B ∧ B ≤ Y ∧
    let M := B.factorial ^ (k + 1)
    (k + 1) * (∑ p ∈ (Ioc B Y).filter Nat.Prime, (T / p ^ 2 + 1)) <
      ((range T).filter fun t =>
        let n := M * (t + 1) - 1
        ∀ i ≤ k, ∀ p ∈ (n - i).primeFactors, B < p →
          p ≤ Y ∧ ∃ r : ℕ, 0 < r ∧ p ≤ 2 * ((n / p ^ r) % p)).card

theorem carry_of_digit {n p r : ℕ} (hp : p.Prime)
    (hd : p ≤ 2 * ((n / p ^ r) % p)) :
    0 < ((Icc 1 (Nat.log p (2 * n))).filter fun j =>
      p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hquot := Nat.div_mul_le_self (n % p ^ (r + 1)) (p ^ r)
  rw [pow_succ, Nat.mod_mul_right_div_self] at hquot
  have hcarry : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [pow_succ]
    calc
      p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left _ hd
      _ = 2 * (((n / p ^ r) % p) * p ^ r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hquot
  apply card_pos.mpr
  refine ⟨r + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hcarry⟩⟩
  exact Nat.le_log_of_pow_le hp.one_lt
    (hcarry.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2.H2 := by
  intro hsieve hcount k
  obtain ⟨B, Y, T, hB, _, hmany⟩ := hcount k
  obtain ⟨t, hgood, hclean⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (hsieve k B Y T hB) hmany)
  obtain ⟨ht, hwindow⟩ := mem_filter.mp hgood
  let M := B.factorial ^ (k + 1)
  let n := M * (t + 1) - 1
  have hbase : B ≤ M := (Nat.self_le_factorial B).trans
    (Nat.le_self_pow (by omega : k + 1 ≠ 0) _)
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hkn : k < n := by dsimp [n]; omega
  have hn : n + 1 = M * (t + 1) := by dsimp [n]; omega
  have halign (p : ℕ) (hp : p.Prime) (h : p ≤ B) : p ^ (k + 1) ∣ n + 1 := by
    rw [hn]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos h) _) _
  refine ⟨n, hkn, fun p hp h => halign p hp (by omega), ?_⟩
  intro p hp hpk i hi
  by_cases hd : p ∣ n - i
  · have hpB : B < p := by
      by_contra! h
      have hp1 : p ∣ n + 1 := (dvd_pow_self p (by omega : k + 1 ≠ 0)).trans (halign p hp h)
      have hoff : p ∣ i + 1 := by
        have := Nat.dvd_sub hp1 hd
        rwa [show n + 1 - (n - i) = i + 1 by omega] at this
      have := Nat.le_of_dvd (by omega : 0 < i + 1) hoff
      omega
    have hne : n - i ≠ 0 := by omega
    obtain ⟨hpY, r, _, hhigh⟩ := hwindow i hi p (hp.mem_primeFactors hd hne) hpB
    have hsq : ¬ p ^ 2 ∣ n - i := by
      intro h
      exact hclean (mem_filter.mpr ⟨ht, p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpB, hpY⟩, hp⟩,
        i, hi, h⟩)
    have hv : (n - i).factorization p < 2 :=
      lt_of_not_ge fun h => hsq ((hp.pow_dvd_iff_le_factorization hne).mpr h)
    have hc := carry_of_digit (n := n) (r := r) hp hhigh
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1
