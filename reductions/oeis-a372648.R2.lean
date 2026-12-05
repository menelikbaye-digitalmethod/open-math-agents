import OMAStatements.S_oeis_a372648

/-!
# A372648 and admissible prime tuples

For index `n`, use the offsets zero and the first `n-1` positive primorials. Choosing
a prime `q` greater than the next primorial `P(n)` makes the final sum composite on
the progression `p = q*t + (q-P(n))`. The first hypothesis is a local counting
statement. The second is Dickson's conjecture restricted to these particular tuples.
The conclusion is the registered unconditional existence claim.

Source: https://oeis.org/A372648
Credit: @YouXiangyu
-/

namespace OMA.R_oeis_a372648_R2

open OMA.S_oeis_a372648

/-- Local solvability of the prime conditions with the last sum forced composite. -/
def H1 : Prop :=
  let primeProduct (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i
  let offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j
  let start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)
  let admissible (n q : ℕ) : Prop :=
    ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ j < n, ¬ r ∣ start n q t + offset j
  ∀ n : ℕ, 0 < n → ∃ q : ℕ, q.Prime ∧ primeProduct n < q ∧ admissible n q

/-- The prime-tuples assertion needed for these specific admissible progressions. -/
def H2 : Prop :=
  let primeProduct (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i
  let offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j
  let start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)
  let admissible (n q : ℕ) : Prop :=
    ∀ r : ℕ, r.Prime → ∃ t : ℕ, ∀ j < n, ¬ r ∣ start n q t + offset j
  ∀ n q : ℕ, 0 < n → q.Prime → primeProduct n < q → admissible n q →
    ∀ B : ℕ, ∃ t ≥ B, ∀ j < n, (start n q t + offset j).Prime

section

private theorem skip_larger_prime {i k : ℕ} (hi : Nat.nth Nat.Prime i < prime k) :
    Nat.nth (fun p => p.Prime ∧ p ≠ prime k) i = Nat.nth Nat.Prime i := by
  let u := Nat.nth Nat.Prime i
  have hu : u.Prime := Nat.prime_nth_prime i
  have hcount : Nat.count (fun p => p.Prime ∧ p ≠ prime k) u = i := by
    have heq : (Finset.range u).filter (fun p => p.Prime ∧ p ≠ prime k) =
        (Finset.range u).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hp, h, _⟩
        exact ⟨hp, h⟩
      · rintro ⟨hp, h⟩
        exact ⟨hp, h, (hp.trans hi).ne⟩
    rw [Nat.count_eq_card_filter_range, heq, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  simpa only [hcount] using
    (Nat.nth_count (p := fun v : ℕ => v.Prime ∧ v ≠ prime k) (n := u) ⟨hu, hi.ne⟩)

private theorem product_agrees {n k j : ℕ} (large : Nat.nth Nat.Prime n < prime k)
    (hj : j ≤ n) : Q k j = ∏ i ∈ Finset.range j, Nat.nth Nat.Prime i := by
  unfold Q
  apply Finset.prod_congr rfl
  intro i hi
  apply skip_larger_prime
  exact ((Nat.nth_monotone Nat.infinite_setOfPred_prime)
    ((Finset.mem_range.mp hi).le.trans hj)).trans_lt large

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a372648.main := by
  let primeProduct (m : ℕ) : ℕ := ∏ i ∈ Finset.range m, Nat.nth Nat.Prime i
  let offset (j : ℕ) : ℕ := if j = 0 then 0 else primeProduct j
  let start (n q t : ℕ) : ℕ := q * t + (q - primeProduct n)
  intro hlocal hprimes n hn
  obtain ⟨q, hq, hqn, had⟩ := hlocal n hn
  change primeProduct n < q at hqn
  obtain ⟨t, ht, htprime⟩ := hprimes n q hn hq hqn had (Nat.nth Nat.Prime n + q + 1)
  let p := start n q t
  have hP : p.Prime := by simpa [p, offset] using htprime 0 hn
  have hbound : t ≤ p := by
    dsimp [p, start]
    have := Nat.le_mul_of_pos_left t hq.pos
    omega
  let k := Nat.count Nat.Prime p + 1
  have hk : prime k = p := by simp [prime, k, Nat.nth_count hP]
  have hlarge : Nat.nth Nat.Prime n < prime k := by rw [hk]; omega
  refine ⟨k, by dsimp [k]; omega, ?_⟩
  unfold A237196
  have hlast : ¬(Q k n + prime k).Prime := by
    rw [product_agrees hlarge le_rfl, hk]
    have heq : primeProduct n + p = q * (t + 1) := by
      dsimp [p, start]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [heq]
    apply Nat.not_prime_of_dvd_of_lt (dvd_mul_right q (t+1)) hq.two_le
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < t+1 by omega) hq.pos
  have hmember : n ∈ {j : ℕ | 1 ≤ j ∧ ¬ (Q k j + prime k).Prime} := ⟨hn, hlast⟩
  apply le_antisymm (Nat.sInf_le hmember)
  apply le_csInf ⟨n, hmember⟩
  rintro j ⟨hjpos, hbad⟩
  by_contra! hj
  apply hbad
  rw [product_agrees hlarge hj.le, hk, Nat.add_comm]
  simpa [p, offset, show j ≠ 0 by omega] using htprime j hj

end

end OMA.R_oeis_a372648_R2
