import OMAStatements.S_oeis_a073117

namespace OMA.R_oeis_a073117_R1

open OMA.S_oeis_a073117

def H1 : Prop := ∀ seed : ℤ, 0 < seed → ∃ c : ℤ, ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → b 0 seed (n + 1) = b 0 seed n + c

def H2 : Prop := ∀ offset seed : ℤ, 0 < offset → 0 < seed → Odd seed →
  (Even offset ∨ seed < offset) → ∃ c : ℤ, ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → b offset seed (n + 1) = b offset seed n + c

theorem positivePredecessor (m z : ℤ) (hm : 0 < m) (hz : 0 < z) :
    (∃ x : ℤ, 0 < x ∧ x + x % m = z) ↔ ¬ (Odd z ∧ (Even m ∨ z < m)) := by
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨⟨u, hu⟩, em | small⟩
    · obtain ⟨v, hv⟩ := em
      have split := Int.emod_add_ediv_mul x m
      have evenProduct : x / m * m = 2 * (x / m * v) := by rw [show m = 2 * v by omega]; ring
      omega
    · have pos := Int.emod_nonneg x (by omega : m ≠ 0)
      rw [Int.emod_eq_of_lt hx.le (by omega : x < m)] at hu
      omega
  · intro admissible
    let quotient := z / m
    let remn := z % m
    have form : remn + quotient * m = z := Int.emod_add_ediv_mul z m
    have hr0 : 0 ≤ remn := Int.emod_nonneg _ (by omega)
    have hr1 : remn < m := Int.emod_lt_of_pos _ hm
    have hquo : 0 ≤ quotient := Int.ediv_nonneg hz.le hm.le
    rcases Int.even_or_odd remn with ⟨t, ht⟩ | oddR
    · have scale := mul_nonneg hquo hm.le
      refine ⟨quotient * m + t, by omega, ?_⟩
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega : 0 ≤ t) (by omega : t < m)]
      omega
    · have oddM : Odd m := by
        rcases Int.even_or_odd m with even | odd
        · exfalso
          apply admissible
          refine ⟨?_, Or.inl even⟩
          obtain ⟨v, hv⟩ := even
          obtain ⟨t, ht⟩ := oddR
          exact ⟨t + quotient * v, by rw [← form, hv, ht]; ring⟩
        · exact odd
      have qpos : 1 ≤ quotient := by
        by_contra! hle
        have zero : quotient = 0 := by omega
        have eqr : remn = z := by simpa [zero] using form
        exact admissible ⟨eqr ▸ oddR, Or.inr (by omega)⟩
      obtain ⟨t, ht⟩ := oddM.add_odd oddR
      have base := mul_nonneg (by omega : 0 ≤ quotient - 1) hm.le
      have expand : (quotient - 1) * m = quotient * m - m := by ring
      refine ⟨(quotient - 1) * m + t, by omega, ?_⟩
      rw [Int.mul_add_emod_self_right, Int.emod_eq_of_lt (by omega : 0 ≤ t) (by omega : t < m)]
      omega

private theorem stepEq (a seed : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    b a seed (n + 1) = b a seed n + b a seed n % ((n : ℤ) + a) := by
  cases n with
  | zero => omega
  | succ k => rfl

theorem restart (a seed : ℤ) (k n : ℕ) (hn : 1 ≤ n) :
    b (a + k) (b a seed (k + 1)) n = b a seed (k + n) := by
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, n = t + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show k + (t + 1 + 1) = (k + (t + 1)) + 1 by omega,
      stepEq _ _ (t + 1) (by omega), stepEq _ _ (k + (t + 1)) (by omega), ih]
    push_cast
    ring_nf

theorem restartCriterion (a seed : ℤ) (k : ℕ) :
    (∃ c : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b a seed (n + 1) = b a seed n + c) ↔
    (∃ c : ℤ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      b (a + k) (b a seed (k + 1)) (n + 1) = b (a + k) (b a seed (k + 1)) n + c) := by
  constructor
  · rintro ⟨c, N, hN⟩
    refine ⟨c, N + 1, fun n hn => ?_⟩
    rw [restart _ _ _ _ (by omega), restart _ _ _ _ (by omega)]
    exact hN (k + n) (by omega)
  · rintro ⟨c, N, hN⟩
    refine ⟨c, k + N + 1, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = k + j := ⟨n - k, by omega⟩
    have eqn := hN j (by omega)
    rwa [restart _ _ _ _ (by omega), restart _ _ _ _ (by omega)] at eqn

private theorem seedLe (a seed : ℤ) (ha : 0 ≤ a) (k : ℕ) : seed ≤ b a seed (k + 1) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [stepEq _ _ (k + 1) (by omega)]
    have hn : 0 < ((k + 1 : ℕ) : ℤ) + a := by push_cast; omega
    have pos := Int.emod_nonneg (b a seed (k + 1)) hn.ne'
    omega

theorem nonnegativeEntry (a seed : ℤ) (ha : 0 ≤ a) (k : ℕ) (large : -2 * seed < k) :
    0 ≤ b a seed (k + 2) := by
  rw [stepEq _ _ (k + 1) (by omega)]
  let current := b a seed (k + 1)
  let m : ℤ := (k + 1 : ℕ) + a
  change 0 ≤ current + current % m
  have hbase : seed ≤ current := seedLe a seed ha k
  have mpos : 0 < m := by dsimp [m]; omega
  have bound : -2 * seed < m := by dsimp [m]; omega
  by_cases hc : 0 ≤ current
  · exact add_nonneg hc (Int.emod_nonneg _ mpos.ne')
  · have hm : current % m = current + m := by
      calc
        current % m = (current + 1 * m) % m := (Int.add_mul_emod_self_right current 1 m).symm
        _ = current + m := by rw [one_mul, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073117.main := by
  intro ordinary primitive
  have positive : ∀ (k : ℕ) (s : ℤ), 0 < s → ∃ c : ℤ, ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → b k s (n + 1) = b k s n + c := by
    intro k
    induction k with
    | zero => exact ordinary
    | succ k ih =>
      intro s hs
      let m : ℤ := (k : ℤ) + 1
      have hm : 0 < m := by dsimp [m]; omega
      by_cases terminal : Odd s ∧ (Even m ∨ s < m)
      · exact primitive m s hm hs terminal.1 terminal.2
      obtain ⟨x, hx, hstep⟩ := (positivePredecessor m s hm hs).mpr terminal
      have shift := (restartCriterion (k : ℤ) x 1).mp (ih x hx)
      have first : b (k : ℤ) x 2 = s := by
        change x + x % (1 + (k : ℤ)) = s
        simpa [m, add_comm] using hstep
      simpa only [Nat.cast_one, first, Nat.cast_succ, Nat.cast_zero, zero_add] using shift
  intro a seed ha
  obtain ⟨k, large⟩ := exists_nat_gt (-2 * seed)
  have hentry := nonnegativeEntry a seed ha k large
  apply (restartCriterion a seed (k + 1)).mpr
  have hshift : 0 ≤ a + ((k + 1 : ℕ) : ℤ) := by omega
  by_cases eqn : b a seed (k + 2) = 0
  · have allzero : ∀ n : ℕ, b (a + (k + 1 : ℕ)) 0 n = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        cases n with
        | zero => rfl
        | succ n => rw [stepEq _ _ _ (by omega), ih]; simp
    rw [eqn]
    exact ⟨0, 0, fun n _ => by rw [allzero, allzero]; simp⟩
  · have sol := positive (a + ((k + 1 : ℕ) : ℤ)).toNat (b a seed (k + 2)) (by omega)
    simpa only [Int.toNat_of_nonneg hshift] using sol

end OMA.R_oeis_a073117_R1
