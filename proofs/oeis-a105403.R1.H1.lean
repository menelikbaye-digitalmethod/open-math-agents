import OMAReductions.R_oeis_a105403_R1

open OMA.S_oeis_a105403

-- Test divisors only up to the square root when counting earlier primes.
def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

lemma trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.lt_succ_iff, Nat.prime_def_le_sqrt, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun d hd hs => (h d hs).resolve_left (by omega)⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun d hs => by by_cases hd : d < 2; exact Or.inl (by omega); exact Or.inr (h d (by omega) hs)⟩

def countBelow := @Nat.count Nat.Prime (fun n => decidable_of_iff _ (trialPrime_iff n))

lemma nth_of_count {p k : ℕ} (hp : p.Prime) (h : countBelow p = k) : Nat.nth Nat.Prime k = p := by
  rw [← h]
  exact @Nat.nth_count Nat.Prime (fun n => decidable_of_iff _ (trialPrime_iff n)) p hp

lemma adjacent (n a b : ℕ) (hn : 1 ≤ n := by decide)
    (ha : a.Prime := by norm_num) (hb : b.Prime := by norm_num)
    (hc : countBelow a = n-1 ∧ countBelow b = n := by decide +kernel)
    (h : gpf (a-1) = gpf (b-1) := by simp [gpf, Nat.primeFactors]) :
    1 ≤ n ∧ gpf (prime n - 1) = gpf (prime (n+1) - 1) := by
  exact ⟨hn, by simpa only [prime, Nat.add_sub_cancel, nth_of_count ha hc.1, nth_of_count hb hc.2] using h⟩

set_option maxRecDepth 8000 in
theorem OMA.solution : OMA.R_oeis_a105403_R1.H1 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact adjacent 2 3 5
  · exact adjacent 30 113 127
  · exact adjacent 53 241 251
  · exact adjacent 217 1327 1361
