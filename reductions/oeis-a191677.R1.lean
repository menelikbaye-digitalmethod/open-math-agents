import OMAStatements.S_oeis_a191677

-- Reduction oeis-a191677.R1 of A191677: Numbers n such that 1^(n-1)+2^(n-1)+...+n^(n-1) == 0 (mod n).
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The target is Giuga's conjecture: S(n) = 1^(n-1) + ... + (n-1)^(n-1) is -1 mod n iff n is prime.
-- Proved here:
-- * Power sums mod p: for a prime p and e > 0, the sum of x^e over x mod p is -1 if (p-1) | e and
--   0 otherwise (from FiniteField.sum_pow_units), and S over 1..pm-1 reduces mod p to m times it.
-- * The prime direction: every prime p has S(p) = -1 mod p (Fermat).
-- * Giuga's lemma: if S(n) = -1 mod n, then every prime p | n has (p-1) | (n-1) and p | (n/p - 1)
--   (so n is squarefree and a Carmichael-type number as well as a Giuga number).
-- * No even composite n satisfies these conditions (2 | n/2 - 1 forces an odd prime q | n, and
--   then the even q - 1 cannot divide the odd n - 1).
-- Left open: odd composite n with both Giuga conditions, split by whether 3 divides n.

namespace OMA.R_oeis_a191677_R1

/-- No odd composite multiple of 3 has (p-1) | (n-1) and p | (n/p - 1) for all primes p | n. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n → 3 ∣ n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

/-- No odd composite n prime to 3 has (p-1) | (n-1) and p | (n/p - 1) for all primes p | n. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Odd n → ¬ 3 ∣ n →
    ¬ ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)

lemma sum_zmod_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (he : e ≠ 0) :
    ∑ a : ZMod p, a ^ e = if p - 1 ∣ e then -1 else 0 := by
  classical
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x ↦ x, Units.val_injective⟩
  have hφ : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ] using! isUnit_iff_ne_zero
  calc ∑ a : ZMod p, a ^ e = ∑ a ∈ Finset.univ \ {(0 : ZMod p)}, a ^ e := by
        rw [← Finset.sum_sdiff ({0} : Finset (ZMod p)).subset_univ, Finset.sum_singleton,
          zero_pow he, add_zero]
    _ = ∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ e) := by simp [φ, ← hφ, Finset.univ.sum_map φ]
    _ = if p - 1 ∣ e then -1 else 0 := by
        rw [FiniteField.sum_pow_units (ZMod p) e, ZMod.card p]

lemma sum_range_eq (p : ℕ) [Fact p.Prime] (e : ℕ) :
    ∑ x ∈ Finset.range p, ((x : ZMod p)) ^ e = ∑ a : ZMod p, a ^ e := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine Finset.sum_nbij' (fun x => (x : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_univ _
  · intro a _
    exact Finset.mem_range.2 (ZMod.val_lt a)
  · intro a ha
    exact ZMod.val_cast_of_lt (Finset.mem_range.1 ha)
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro a _
    rfl

lemma sum_range_mul (p e k : ℕ) :
    ∑ i ∈ Finset.range (p * k), ((i : ZMod p)) ^ e =
      (k : ZMod p) * ∑ x ∈ Finset.range p, ((x : ZMod p)) ^ e := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have h : ∀ x : ℕ, (((p * k + x : ℕ)) : ZMod p) = (x : ZMod p) := by
      intro x
      push_cast
      rw [ZMod.natCast_self]
      ring
    simp only [h]
    push_cast
    ring

lemma cast_sum (p m e : ℕ) [Fact p.Prime] (he : e ≠ 0) (hm : 0 < m) :
    (((∑ i ∈ Finset.Ico 1 (p * m), i ^ e : ℕ)) : ZMod p) =
      (m : ZMod p) * (if p - 1 ∣ e then -1 else 0) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpm : 0 < p * m := Nat.mul_pos hp hm
  have h1 : ∑ i ∈ Finset.range (p * m), ((i : ZMod p)) ^ e =
      ∑ i ∈ Finset.Ico 1 (p * m), ((i : ZMod p)) ^ e := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpm]
    simp [zero_pow he]
  push_cast
  rw [← h1, sum_range_mul, sum_range_eq, sum_zmod_pow p e he]

/-- Giuga's lemma: S(n) = -1 mod n forces both Giuga conditions at every prime divisor. -/
lemma key (n p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hn : 2 ≤ n)
    (hS : (∑ i ∈ Finset.Ico 1 n, i ^ (n - 1)) % n = n - 1) :
    (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1) := by
  have := Fact.mk hp
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      omega
    · exact h
  have he : p * m - 1 ≠ 0 := by omega
  have hpm : 1 ≤ p * m := by omega
  have h0 := Nat.div_add_mod (∑ i ∈ Finset.Ico 1 (p * m), i ^ (p * m - 1)) (p * m)
  rw [hS] at h0
  have hc := congrArg (fun t : ℕ => (t : ZMod p)) h0
  rw [cast_sum p m _ he hm] at hc
  by_cases hd : p - 1 ∣ p * m - 1
  · rw [if_pos hd] at hc
    push_cast [Nat.cast_sub hpm, ZMod.natCast_self] at hc
    have hm1 : (m : ZMod p) = 1 := by linear_combination hc
    refine ⟨hd, ?_⟩
    rw [Nat.mul_div_cancel_left m hp.pos, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (by omega : 1 ≤ m), hm1, Nat.cast_one, sub_self]
  · rw [if_neg hd] at hc
    push_cast [Nat.cast_sub hpm, ZMod.natCast_self] at hc
    have h10 : (1 : ZMod p) = 0 := by linear_combination -hc
    exact absurd h10 one_ne_zero

/-- No even composite number satisfies both Giuga conditions. -/
lemma even_case (n : ℕ) (hn : 2 ≤ n) (hnp : ¬ n.Prime) (he : Even n)
    (hG : ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1)) : False := by
  obtain ⟨t, rfl⟩ := he
  have h2 := (hG 2 Nat.prime_two ⟨t, by ring⟩).2
  have ht : (t + t) / 2 = t := by omega
  rw [ht] at h2
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hnp Nat.prime_two
  obtain ⟨q, hq, hqt⟩ := Nat.exists_prime_and_dvd ht1
  have hq2 : q ≠ 2 := by
    rintro rfl
    omega
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hqn : q ∣ t + t := dvd_add hqt hqt
  have h3 := (hG q hq hqn).1
  obtain ⟨k, hk⟩ := hqodd
  have h22 : 2 ∣ q - 1 := ⟨k, by omega⟩
  have h4 := dvd_trans h22 h3
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a191677.main := by
  intro h1 h2 n hn
  constructor
  · intro hS
    by_contra hnp
    have hG : ∀ p : ℕ, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) ∧ p ∣ (n / p - 1) :=
      fun p hp hpn => key n p hp hpn hn hS
    rcases Nat.even_or_odd n with he | ho
    · exact even_case n hn hnp he hG
    · by_cases h3 : 3 ∣ n
      · exact h1 n (by omega) hnp ho h3 hG
      · exact h2 n (by omega) hnp ho h3 hG
  · intro hp
    have := Fact.mk hp
    have hc := cast_sum n 1 (n - 1) (by omega) one_pos
    rw [mul_one, if_pos (dvd_refl (n - 1)), Nat.cast_one, one_mul] at hc
    have h' : (((n - 1 : ℕ)) : ZMod n) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
    rw [← h', ZMod.natCast_eq_natCast_iff'] at hc
    rw [hc]
    exact Nat.mod_eq_of_lt (by omega)

end OMA.R_oeis_a191677_R1
