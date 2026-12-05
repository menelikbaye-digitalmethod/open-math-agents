import OMAStatements.S_oeis_a174161

/-!
# Reducing Shevelev's two conjectures to the range of the multipliers

Source: https://oeis.org/A174161
Credit: @Brean0

If the prime p is missing at a given step, then twice the current prime is
invertible modulo p. Its inverse represents an eligible multiplier below p.
Hence unbounded multipliers already imply that every prime appears.
-/

namespace OMA.R_oeis_a174161_R1
open OMA.S_oeis_a174161

/-- The multipliers attained at positive recurrence steps are unbounded. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, 2 ≤ n ∧ B ≤ k n

/-- The positive integers attained as multipliers have no gaps below them. -/
def H2 : Prop :=
  ∀ n j : ℕ, 2 ≤ n → 1 ≤ j → j ≤ k n → ∃ m : ℕ, 2 ≤ m ∧ k m = j

lemma candidate {p x : ℕ} (hp : p.Prime) (hx : x.Prime) (h₂ : p ≠ 2) (hne : p ≠ x) :
    ∃ t : ℕ, 1 ≤ t ∧ t < p ∧ p ∣ 2 * t * x - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m := 2 * x
  have hc : m.Coprime p :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr h₂.symm).mul_left
      ((Nat.coprime_primes hx hp).mpr hne.symm)
  let t := ((m : ZMod p)⁻¹).val
  have eq : (m : ZMod p) * (t : ZMod p) = 1 := ZMod.mul_val_inv hc
  have ht : 0 < t := by
    by_contra! hz
    have z : t = 0 := by omega
    rw [z, Nat.cast_zero, mul_zero] at eq
    exact zero_ne_one eq
  have hm : 0 < m := Nat.mul_pos (by decide) hx.pos
  have dvd : p ∣ m * t - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.mul_pos hm ht), Nat.cast_mul, eq, Nat.cast_one, sub_self]
  exact ⟨t, ht, ZMod.val_lt _, by simpa [m, Nat.mul_right_comm] using dvd⟩

/-- The first minimum is attained, and the prime witnessing it is new. -/
lemma multiplier_spec (l : List ℕ) (hx : (l.headD 0).Prime) :
    1 ≤ kmin l ∧ ∃ p : ℕ, p.Prime ∧ p ∣ 2 * kmin l * l.headD 0 - 1 ∧ p ∉ l := by
  obtain ⟨p, large, hp⟩ := Nat.exists_infinite_primes (l.sum + l.headD 0 + 3)
  obtain ⟨t, ht, _, dvd⟩ := candidate hp hx (by omega) (by omega)
  have fresh : p ∉ l := by
    intro h
    have := List.le_sum_of_mem h
    omega
  exact Nat.sInf_mem (s := {u : ℕ | 1 ≤ u ∧ ∃ q : ℕ, q.Prime ∧
    q ∣ 2 * u * l.headD 0 - 1 ∧ q ∉ l}) ⟨t, ht, p, hp, dvd, fresh⟩

/-- The second minimum is attained, so the next term is prime and new. -/
lemma next_spec (l : List ℕ) (hx : (l.headD 0).Prime) :
    (S_oeis_a174161.next l).Prime ∧
      S_oeis_a174161.next l ∣ 2 * kmin l * l.headD 0 - 1 ∧
      S_oeis_a174161.next l ∉ l := by
  exact Nat.sInf_mem (multiplier_spec l hx).2

lemma heads_prime (m : ℕ) : ((terms m).headD 0).Prime := by
  induction m with
  | zero => exact Nat.prime_two
  | succ m ih => exact (next_spec _ ih).1

lemma head_mem (m : ℕ) : (terms m).headD 0 ∈ terms m := by
  cases m <;> simp [terms]

lemma two_mem (m : ℕ) : 2 ∈ terms m := by
  induction m with
  | zero => simp [terms]
  | succ m ih => exact List.mem_cons_of_mem _ ih

lemma mem_history_iff (q m : ℕ) :
    q ∈ terms m ↔ ∃ i ≤ m, (terms i).headD 0 = q := by
  induction m with
  | zero => simp [terms, eq_comm]
  | succ m ih =>
    rw [terms, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨i, hi, eq⟩)
      · exact ⟨m + 1, le_rfl, rfl⟩
      · exact ⟨i, by omega, eq⟩
    · rintro ⟨i, hi, eq⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inl eq.symm
      · exact Or.inr ⟨i, by omega, eq⟩

/-- Each missing prime supplies a strict upper bound on the next multiplier. -/
theorem missing_prime_bound (m p : ℕ) (hp : p.Prime) (missing : p ∉ terms m) :
    kmin (terms m) < p := by
  have two : p ≠ 2 := fun e => missing (e ▸ two_mem m)
  have head : p ≠ (terms m).headD 0 := fun e => missing (e ▸ head_mem m)
  obtain ⟨t, ht, lt, dvd⟩ := candidate hp (heads_prime m) two head
  exact (Nat.sInf_le (s := {u : ℕ | 1 ≤ u ∧ ∃ q : ℕ, q.Prime ∧
    q ∣ 2 * u * (terms m).headD 0 - 1 ∧ q ∉ terms m}) ⟨ht, p, hp, dvd, missing⟩).trans_lt lt

lemma heads_injective : Function.Injective (fun m => (terms m).headD 0) := by
  have diff {i j : ℕ} (lt : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hin := (mem_history_iff ((terms i).headD 0) j).mpr ⟨i, by omega, rfl⟩
    intro eq
    rw [eq] at hin
    exact (next_spec _ (heads_prime j)).2.2 hin
  intro i j eq
  exact le_antisymm (le_of_not_gt (fun h => (diff h) eq.symm)) (le_of_not_gt (fun h => (diff h) eq))

theorem primes_of_unbounded (unbounded : H1) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} := by
  refine ⟨fun n _ => heads_prime (n - 1), ?_, ?_⟩
  · intro i hi j hj eq
    have same : i - 1 = j - 1 := heads_injective eq
    change 1 ≤ i at hi
    change 1 ≤ j at hj
    omega
  · intro p hp
    obtain ⟨n, hn, bound⟩ := unbounded p
    have seen : p ∈ terms (n - 2) := by
      by_contra missing
      exact (missing_prime_bound _ p hp missing).not_ge bound
    obtain ⟨i, _, eq⟩ := (mem_history_iff _ _).mp seen
    exact ⟨i + 1, by simp, by simpa [a] using eq⟩

/-- The two range conditions are equivalent to the original multiplier conjecture. -/
lemma multiplier_range_iff :
    (∀ j : ℕ, 1 ≤ j → ∃ n : ℕ, 2 ≤ n ∧ k n = j) ↔ H1 ∧ H2 := by
  constructor
  · intro all
    constructor
    · intro B
      obtain ⟨n, hn, eq⟩ := all (B + 1) (by omega)
      exact ⟨n, hn, by omega⟩
    · exact fun _ j _ hj _ => all j hj
  · rintro ⟨unbounded, closed⟩ j hj
    obtain ⟨n, hn, large⟩ := unbounded j
    exact closed n j hn hj large

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a174161.main := by
  intro unbounded closed
  exact ⟨primes_of_unbounded unbounded, multiplier_range_iff.mpr ⟨unbounded, closed⟩⟩

end OMA.R_oeis_a174161_R1
