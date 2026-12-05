import OMAStatements.S_oeis_a379951

open Finset

namespace A379951Counterexample

private def p : ℕ := 22973

private theorem p_prime : Nat.Prime p := by
  norm_num [p]

private theorem prime_square_sum {q : ℕ} (hq : Nat.Prime q) :
    (∑ d ∈ (q ^ 2).divisors, d) = 1 + q + q ^ 2 := by
  simpa [Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (f := id) (k := 2) hq)

private theorem base_sum : (∑ d ∈ (11025 : ℕ).divisors, d) = 22971 := by
  have hbase : (11025 : ℕ) = (3 ^ 2 * 5 ^ 2) * 7 ^ 2 := by decide
  rw [hbase]
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2 * 5 ^ 2) (7 ^ 2) by decide),
    Nat.Coprime.sum_divisors_mul (show Nat.Coprime (3 ^ 2) (5 ^ 2) by decide),
    prime_square_sum (show Nat.Prime 3 by decide), prime_square_sum (show Nat.Prime 5 by decide),
    prime_square_sum (show Nat.Prime 7 by decide)]
  decide

private theorem lower_sum : (∑ d ∈ (11025 * p : ℕ).divisors, d) = 527735754 := by
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime 11025 p by decide), base_sum]
  have hp := Nat.sum_divisors_prime_pow (f := id) (k := 1) p_prime
  simp only [pow_one, id_eq] at hp
  rw [hp]
  decide

private theorem full_sum :
    (∑ d ∈ (11025 * p ^ 2 : ℕ).divisors, d) = 12123673499613 := by
  rw [Nat.Coprime.sum_divisors_mul (show Nat.Coprime 11025 (p ^ 2) by decide), base_sum,
    prime_square_sum p_prime]
  decide

private theorem lower_dvd {d : ℕ} (hd : d ∣ 11025 * p ^ 2) (h : ¬ p ^ 2 ∣ d) :
    d ∣ 11025 * p := by
  obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow p_prime).mp hb
  have hk' : k ≤ 1 := by
    by_contra hn
    have he : k = 2 := by omega
    subst k
    exact h (dvd_mul_left _ _)
  exact Nat.mul_dvd_mul ha (by simpa using pow_dvd_pow p hk')

private theorem no_part (s : Finset ℕ) (hs : s ⊆ (11025 * p ^ 2 : ℕ).divisors)
    (b : ℕ) (hb : b < 2) :
    2 * ((∑ d ∈ s, d) + b) ≠ 12123673499613 + 1 := by
  let low := s.filter (fun d => ¬ p ^ 2 ∣ d)
  let high := s.filter (fun d => p ^ 2 ∣ d)
  have split : (∑ d ∈ low, d) + (∑ d ∈ high, d) = ∑ d ∈ s, d := by
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not s (fun d => p ^ 2 ∣ d) id
  have hlow : (∑ d ∈ low, d) ≤ 527735754 := by
    rw [← lower_sum]
    apply Finset.sum_le_sum_of_subset
    intro d hd
    obtain ⟨hds, hnd⟩ := Finset.mem_filter.mp hd
    exact Nat.mem_divisors.mpr
      ⟨lower_dvd (Nat.mem_divisors.mp (hs hds)).1 hnd, by decide⟩
  have hhigh : p ^ 2 ∣ ∑ d ∈ high, d :=
    Finset.dvd_sum fun d hd => (Finset.mem_filter.mp hd).2
  intro he
  have htarget : (∑ d ∈ low, d) + b + (∑ d ∈ high, d) = 6061836749807 := by omega
  have hmod := congrArg (fun n : ℕ => n % (p ^ 2)) htarget
  change ((∑ d ∈ low, d) + b + (∑ d ∈ high, d)) % p ^ 2 =
    6061836749807 % p ^ 2 at hmod
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hhigh, Nat.add_zero, Nat.mod_mod,
    Nat.mod_eq_of_lt (show (∑ d ∈ low, d) + b < p ^ 2 by
      change (∑ d ∈ low, d) + b < 527758729
      omega)] at hmod
  change (∑ d ∈ low, d) + b = 527747242 at hmod
  omega

private theorem split_count_zero (n total : ℕ)
    (hsum : (∑ d ∈ n.divisors, d) = total)
    (hno : ∀ (s : Finset ℕ), s ⊆ n.divisors → ∀ b : ℕ, b < 2 →
      2 * ((∑ d ∈ s, d) + b) ≠ total + 1) :
    OMA.S_oeis_a379951.A379504 n = 0 := by
  have hempty : (n.divisors.powerset ×ˢ Finset.range 2).filter
      (fun part => 2 * ((∑ d ∈ part.1, d) + part.2) = (∑ d ∈ n.divisors, d) + 1) = ∅ := by
    apply Finset.filter_false_of_mem
    rintro ⟨s, b⟩ hmem he
    obtain ⟨hs, hb⟩ := Finset.mem_product.mp hmem
    exact hno s (Finset.mem_powerset.mp hs) b (Finset.mem_range.mp hb)
      (he.trans (congrArg (· + 1) hsum))
  simp only [OMA.S_oeis_a379951.A379504, hempty, Finset.card_empty, Nat.zero_div]

theorem refute_main : ¬ (type_of% @OMA.S_oeis_a379951.main) := by
  intro h
  have hodd : Odd (11025 * p ^ 2) := ⟨2909269993612, rfl⟩
  have habundant : 2 * (11025 * p ^ 2) < ∑ d ∈ (11025 * p ^ 2 : ℕ).divisors, d := by
    rw [full_sum]
    decide
  have hoddabundance :
      Odd ((∑ d ∈ (11025 * p ^ 2 : ℕ).divisors, d) - 2 * (11025 * p ^ 2)) := by
    rw [full_sum]
    exact ⟨243296762581, rfl⟩
  have hpos := h (11025 * p ^ 2) hodd habundant hoddabundance
  exact (Nat.ne_of_gt hpos) (split_count_zero (11025 * p ^ 2) 12123673499613 full_sum no_part)

end A379951Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a379951.main) :=
  A379951Counterexample.refute_main
