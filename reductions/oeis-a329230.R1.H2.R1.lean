import OMAReductions.R_oeis_a329230_R1

/-!
A collision-free walk must turn counterclockwise inside every interval
whose sum of step lengths is a multiple of the circle size. An odd-sum
factor pair of twice the size supplies many such short intervals.
-/

namespace OMA.R_oeis_a329230_R1_H2_R1

open OMA.S_oeis_a329230

private def triangular (i : ℕ) : ℕ := i * (i + 1) / 2

private theorem twice_triangular (i : ℕ) : 2 * triangular i = i * (i + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self i).two_dvd

private theorem triangular_step (j : ℕ) : triangular (j + 1) = triangular j + (j + 1) := by
  have e := twice_triangular (j + 1)
  have h := twice_triangular j
  have calcStep : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
  omega

private def clockwise (n j : ℕ) : Prop :=
  (state n j).1 = ((state n (j - 1)).1 + j) % n

private theorem state_lt {n : ℕ} (hn : 0 < n) (j : ℕ) : (state n j).1 < n := by
  cases j with
  | zero => exact hn
  | succ k =>
    change (if (state n k).2 (((state n k).1 + n - (k + 1) % n) % n) <
      (state n k).2 (((state n k).1 + (k + 1)) % n)
      then ((state n k).1 + n - (k + 1) % n) % n
      else ((state n k).1 + (k + 1)) % n) < n
    split_ifs <;> exact Nat.mod_lt _ hn

private theorem clockwise_displacement {n i j : ℕ} (hij : i ≤ j)
    (all : ∀ k, i < k → k ≤ j → clockwise n k) :
    (state n j).1 + triangular i ≡ (state n i).1 + triangular j [MOD n] := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have eq := all (j + 1) (by omega) (by omega)
    change (state n (j + 1)).1 = ((state n j).1 + (j + 1)) % n at eq
    have before := ih (fun k hki hkj => all k hki (by omega))
    calc
      (state n (j + 1)).1 + triangular i ≡
          ((state n j).1 + (j + 1)) + triangular i [MOD n] := by
        rw [eq]
        exact (Nat.mod_modEq _ _).add_right _
      _ = ((state n j).1 + triangular i) + (j + 1) := by ac_rfl
      _ ≡ ((state n i).1 + triangular j) + (j + 1) [MOD n] := before.add_right _
      _ = (state n i).1 + triangular (j + 1) := by rw [triangular_step, Nat.add_assoc]

private theorem triangular_factor_difference {i j a : ℕ} (ij : j = i + a) :
    2 * triangular j = 2 * triangular i + a * (j + i + 1) := by
  rw [twice_triangular, twice_triangular, ij]
  ring

private theorem turn_in_interval {n i j a t : ℕ} (hn : 0 < n)
    (i_lt_j : i < j) (j_lt_n : j < n) (length : j = i + a)
    (cycle : a * (j + i + 1) = 2 * n * t)
    (distinct : (visited n n).card = n) :
    ∃ k, i < k ∧ k ≤ j ∧ ¬ clockwise n k := by
  by_contra! all
  have e := triangular_factor_difference length
  rw [cycle] at e
  have te : triangular j = triangular i + n * t := by
    have factor : 2 * n * t = 2 * (n * t) := by ring
    omega
  have d := clockwise_displacement i_lt_j.le all
  rw [te, ← Nat.add_assoc] at d
  have same : (state n j).1 + triangular i ≡ (state n i).1 + triangular i [MOD n] :=
    d.trans (by
      change ((state n i).1 + triangular i + n * t) % n = ((state n i).1 + triangular i) % n
      simp [Nat.add_mul_mod_self_left])
  have equal : (state n j).1 = (state n i).1 := by
    have hMod := Nat.ModEq.add_right_cancel' (triangular i) same
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (state_lt hn j), Nat.mod_eq_of_lt (state_lt hn i)] using hMod
  have injective : Set.InjOn (fun k => (state n k).1) (Finset.range n : Set ℕ) :=
    Finset.card_image_iff.mp (by simpa [visited] using distinct)
  have sameIndex := injective (Finset.mem_range.mpr j_lt_n)
    (Finset.mem_range.mpr (i_lt_j.trans j_lt_n)) equal
  omega

private def rightEndpoint (a b t : ℕ) : ℕ := (a + b * t - 1) / 2

private theorem window_from_factor {n a b t : ℕ} (hn : 0 < n)
    (ha : 0 < a) (ab : a * b = 2 * n) (ge : a ≤ b * t)
    (odd : Odd (a + b * t)) (limit : a + b * t ≤ 2 * n)
    (distinct : (visited n n).card = n) :
    let j := rightEndpoint a b t
    ∃ k, j - a < k ∧ k ≤ j ∧ ¬ clockwise n k := by
  let j := rightEndpoint a b t
  let i := j - a
  have parity := Nat.odd_iff.mp odd
  have j_eq : 2 * j + 1 = a + b * t := by dsimp [j, rightEndpoint]; omega
  have j_ge : a ≤ j := by omega
  have j_lt : j < n := by omega
  have length : j = i + a := by dsimp [i]; omega
  have old_lt : i < j := by omega
  have factor : j + i + 1 = b * t := by omega
  have cycle : a * (j + i + 1) = 2 * n * t := by
    rw [factor, ← Nat.mul_assoc, ab]
  exact turn_in_interval hn old_lt j_lt length cycle distinct

/-- A bitset is sufficient for detecting the first repeated landing. -/
private def fastTrace (n : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some (0, 1)
  | j + 1 =>
    match fastTrace n j with
    | none => none
    | some (p, seen) =>
      let r := (p + (j + 1)) % n
      let l := (p + n - (j + 1) % n) % n
      if seen.testBit r = false then some (r, seen ||| 2 ^ r)
      else if seen.testBit l = false then some (l, seen ||| 2 ^ l)
      else none

private theorem visited_succ (n j : ℕ) :
    visited n (j + 2) = insert (state n (j + 1)).1 (visited n (j + 1)) := by
  unfold visited
  rw [show j + 2 = (j + 1) + 1 by omega, Finset.range_add_one, Finset.image_insert]

private theorem positive_count (n j p : ℕ) :
    0 < (state n j).2 p ↔ p ∈ visited n (j + 1) := by
  induction j with
  | zero => by_cases h : p = 0 <;> simp [state, visited, h]
  | succ j ih =>
    have update : (state n (j + 1)).2 =
        Function.update (state n j).2 (state n (j + 1)).1
          ((state n j).2 (state n (j + 1)).1 + 1) := rfl
    rw [update, visited_succ]
    by_cases e : p = (state n (j + 1)).1
    · simp [e]
    · simp [e, ih]

private theorem bit_insert (seen p t : ℕ) :
    (seen ||| 2 ^ p).testBit t = true ↔ t = p ∨ seen.testBit t = true := by
  rw [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, or_comm, eq_comm (a := p)]

private theorem trace_matches {n j : ℕ} (hj : j < n)
    (injective : Set.InjOn (fun k => (state n k).1) (Finset.range n : Set ℕ)) :
    ∃ seen, fastTrace n j = some ((state n j).1, seen) ∧
      ∀ p, seen.testBit p = true ↔ p ∈ visited n (j + 1) := by
  induction j with
  | zero =>
    refine ⟨1, rfl, fun p => ?_⟩
    have bits : (1 : ℕ).testBit p = true ↔ p = 0 := by
      change (2 ^ 0 : ℕ).testBit p = true ↔ _
      rw [Nat.testBit_two_pow, decide_eq_true_eq]
      exact eq_comm
    exact bits.trans (by simp [visited, state])
  | succ j ih =>
    obtain ⟨seen, previous, observed⟩ := ih (by omega)
    let r := ((state n j).1 + (j + 1)) % n
    let l := ((state n j).1 + n - (j + 1) % n) % n
    let current := (state n (j + 1)).1
    have next : current = if (state n j).2 l < (state n j).2 r then l else r := rfl
    have fresh : current ∉ visited n (j + 1) := by
      intro seenBefore
      obtain ⟨k, hk, eq⟩ := Finset.mem_image.mp seenBefore
      have kl := Finset.mem_range.mp hk
      have e := injective (Finset.mem_range.mpr (by omega : k < n)) (Finset.mem_range.mpr hj) eq
      omega
    have bit (p : ℕ) : seen.testBit p = false ↔ (state n j).2 p = 0 := by
      have positive := (positive_count n j p).trans (observed p).symm
      constructor
      · intro h
        apply Nat.eq_zero_of_not_pos
        intro hp
        have hb := positive.mp hp
        rw [h] at hb
        contradiction
      · intro h
        cases eq : seen.testBit p with
        | false => rfl
        | true => have hp := positive.mpr eq; omega
    have advanced : fastTrace n (j + 1) = some (current, seen ||| 2 ^ current) := by
      rw [fastTrace, previous]
      change (if seen.testBit r = false then some (r, seen ||| 2 ^ r)
        else if seen.testBit l = false then some (l, seen ||| 2 ^ l)
        else none) = _
      by_cases rnew : seen.testBit r = false
      · rw [if_pos rnew, next, (bit r).mp rnew]
        simp
      · have rPos : 0 < (state n j).2 r := Nat.pos_of_ne_zero (fun hz => rnew ((bit r).mpr hz))
        rw [if_neg rnew]
        by_cases lnew : seen.testBit l = false
        · rw [if_pos lnew, next, (bit l).mp lnew, if_pos rPos]
        · exfalso
          have lPos : 0 < (state n j).2 l := Nat.pos_of_ne_zero (fun hz => lnew ((bit l).mpr hz))
          apply fresh
          rw [next]
          split_ifs
          · exact (positive_count n j l).mp lPos
          · exact (positive_count n j r).mp rPos
    refine ⟨seen ||| 2 ^ current, advanced, fun p => ?_⟩
    rw [bit_insert, observed, visited_succ, Finset.mem_insert]

private theorem no_perfect_with_failed_trace {n : ℕ} (hn : 0 < n)
    (failed : fastTrace n (n - 1) = none) :
    (visited n n).card ≠ n := by
  intro h
  have inj : Set.InjOn (fun k => (state n k).1) (Finset.range n : Set ℕ) :=
    Finset.card_image_iff.mp (by simpa [visited] using h)
  obtain ⟨seen, found, _⟩ := trace_matches (show n - 1 < n by omega) inj
  rw [failed] at found
  contradiction

private theorem no_power_of_two {n a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (odd : Odd (a + b)) (mul : a * b = 2 * n) (short : (a + b - 1) / 2 < n) :
    ¬ n.isPowerOfTwo := by
  intro power
  obtain ⟨e, exp⟩ := power
  have product : a * b = 2 ^ (e + 1) := by rw [mul, exp, pow_succ']
  obtain ⟨g, _, aPow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show a ∣ 2 ^ (e + 1) from ⟨b, product.symm⟩)
  obtain ⟨h, _, bPow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show b ∣ 2 ^ (e + 1) from ⟨a, by rw [mul_comm b a, product]⟩)
  have a1 : a ≠ 1 := by
    intro eq
    rw [eq, one_mul] at mul
    omega
  have b1 : b ≠ 1 := by omega
  have aeven : Even a := by
    cases g with
    | zero => exact (a1 (by simpa using aPow)).elim
    | succ g => exact ⟨2 ^ g, by rw [aPow, pow_succ]; omega⟩
  have beven : Even b := by
    cases h with
    | zero => exact (b1 (by simpa using bPow)).elim
    | succ h => exact ⟨2 ^ h, by rw [bPow, pow_succ]; omega⟩
  exact (Nat.not_even_iff_odd.mpr odd) (aeven.add beven)

private theorem finite_composite (block : Fin 32) : ∀ offset : Fin 16,
    let n := 16 * block.val + offset.val
    1 < n → ¬ n.Prime → ¬ n.isPowerOfTwo → fastTrace n (n - 1) = none := by
  fin_cases block <;> decide +kernel

private theorem no_small_composite {n : ℕ} (bound : n < 512) (hn : 1 < n)
    (np : ¬ n.Prime) (notTwo : ¬ n.isPowerOfTwo) : (visited n n).card ≠ n := by
  have division : 16 * (n / 16) + n % 16 = n := by omega
  have checked := finite_composite ⟨n / 16, by omega⟩ ⟨n % 16, by omega⟩
  change 1 < (16 * (n / 16) + n % 16) → _ at checked
  simp only [division] at checked
  exact no_perfect_with_failed_trace (by omega) (checked hn np notTwo)

/-- With an even smaller factor, each admissible odd multiplier forces a turn. -/
def H1 : Prop := ∀ n a b : ℕ, 512 ≤ n → ¬ n.Prime → 0 < a → a ≤ b → Odd (a+b) → a*b = 2*n →
    Even a → (∀ s t : ℕ, 0 < s → 0 < t → Odd (s+t) → s*t = 2*n → a+b ≤ s+t) →
    let J := (a+b-1)/2
    let left := (((J-1)*J/2 % n)+n-J%n)%n
    J < n → (∀ i < J, i*(i+1)/2%n ≠ left) →
    (∀ t : ℕ, Odd t → a ≤ b*t → a+b*t ≤ 2*n →
      ∃ k, rightEndpoint a b t - a < k ∧ k ≤ rightEndpoint a b t ∧ ¬ clockwise n k) →
    (visited n n).card ≠ n

/-- With an odd smaller factor, the turn condition also applies at even multipliers. -/
def H2 : Prop := ∀ n a b : ℕ, 512 ≤ n → ¬ n.Prime → 0 < a → a ≤ b → Odd (a+b) → a*b = 2*n →
    Odd a → (∀ s t : ℕ, 0 < s → 0 < t → Odd (s+t) → s*t = 2*n → a+b ≤ s+t) →
    let J := (a+b-1)/2
    let left := (((J-1)*J/2 % n)+n-J%n)%n
    J < n → (∀ i < J, i*(i+1)/2%n ≠ left) →
    (∀ t : ℕ, a ≤ b*t → a+b*t ≤ 2*n →
      ∃ k, rightEndpoint a b t - a < k ∧ k ≤ rightEndpoint a b t ∧ ¬ clockwise n k) →
    (visited n n).card ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a329230_R1.H2 := by
  intro h1 h2 n a b hn np ha hab odd mul minimal J left short fresh
  by_cases small : n < 512
  · exact no_small_composite small hn np (no_power_of_two ha hab odd mul short)
  intro distinct
  have large : 512 ≤ n := by omega
  by_cases ae : Even a
  · apply h1 n a b large np ha hab odd mul ae minimal short fresh _ distinct
    intro t ht lower upper
    apply window_from_factor (by omega) ha mul lower _ upper distinct
    obtain ⟨u, hu⟩ := ht
    obtain ⟨r, hr⟩ := odd
    refine ⟨r + b * u, ?_⟩
    rw [hu]
    calc
      a + b * (2 * u + 1) = a + b + 2 * (b * u) := by ring
      _ = 2 * (r + b * u) + 1 := by rw [hr]; ring
  · have ao : Odd a := Nat.not_even_iff_odd.mp ae
    have be : Even b := (Nat.odd_add.mp odd).mp ao
    apply h2 n a b large np ha hab odd mul ao minimal short fresh _ distinct
    intro t lower upper
    apply window_from_factor (by omega) ha mul lower _ upper distinct
    obtain ⟨u, hu⟩ := be
    obtain ⟨r, hr⟩ := ao
    refine ⟨r + u * t, ?_⟩
    rw [hu, hr]
    ring

end OMA.R_oeis_a329230_R1_H2_R1
