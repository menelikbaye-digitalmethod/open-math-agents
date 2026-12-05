import OMAStatements.S_oeis_a183214

-- Reduction oeis-a183214.R1 of A183214: Least number of squared primes that add up to n; -1 if impossible.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A183214: eight prime squares are needed infinitely often; the bound `a(n) ≤ 8` is split

`main` proves the second conjunct, `a(n) = 8` infinitely often, outright.
* Modulo `840`, squares of primes take only the ten values `1, 4, 9, 25, 49, 121, 169, 289, 361,
  529`: `4, 9, 25, 49` come from `p = 2, 3, 5, 7`, and the rest from units (`sq_mod`).
* The residue `795` is not a sum of fewer than eight of them. A bitmask of the reachable residues
  is computed in the kernel, and `reach_gen` proves it sound for every list of primes.
* For a prime `q ≡ 1 (mod 840)` (`Nat.exists_prime_gt_modEq_one`), the number
  `n = 2^2 + 3^2 + 3^2 + 5^2 + 5^2 + 19^2 + 19^2 + q^2 = 794 + q^2` is `≡ 795 (mod 840)`. So it is
  a sum of eight prime squares and of no fewer, and these `n` are unbounded.

The first conjunct, `a(n) ≤ 8` for every representable `n`, is split at `10000`:
* `H1` (finite, provable by computation): the representable `n ≤ 10000`;
* `H2` (open core): the representable `n > 10000`. This needs an effective Hua-type theorem
  (five prime squares for `n ≡ 5 (mod 24)`, plus adjustments by `4` and `9`). A dynamic program
  gives `a(n) ≤ 8` for all `n ≤ 10^6`.
-/

namespace OMA.R_oeis_a183214_R1

open OMA.S_oeis_a183214

/-- Finite part: every representable `n ≤ 10000` is a sum of at most eight squared primes. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 10000 → (∃ k, Rep n k) → ∃ k, k ≤ 8 ∧ Rep n k

/-- Open core: every representable `n > 10000` is a sum of at most eight squared primes. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → (∃ k, Rep n k) → ∃ k, k ≤ 8 ∧ Rep n k

/-- Squares of primes modulo `840` take only ten values. -/
lemma sq_mod (p : ℕ) (hp : p.Prime) :
    p ^ 2 % 840 ∈ ([1, 4, 9, 25, 49, 121, 169, 289, 361, 529] : List ℕ) := by
  have hr : ∀ r < 840, r ^ 2 % 840 ∈ ([1, 4, 9, 25, 49, 121, 169, 289, 361, 529] : List ℕ) ∨
      2 ∣ r ∨ 3 ∣ r ∨ 5 ∣ r ∨ 7 ∣ r := by decide +kernel
  have hmod : p ^ 2 % 840 = (p % 840) ^ 2 % 840 := Nat.pow_mod p 2 840
  have hdec : p = 840 * (p / 840) + p % 840 := (Nat.div_add_mod p 840).symm
  have key : ∀ q, q.Prime → q ∣ 840 → q ∣ p % 840 → p = q := by
    intro q hq h840 hqr
    have hqp : q ∣ p := by
      rw [hdec]
      exact dvd_add (dvd_mul_of_dvd_left h840 _) hqr
    exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm
  rcases hr (p % 840) (Nat.mod_lt _ (by norm_num)) with h | h | h | h | h
  · rw [hmod]
    exact h
  · rw [key 2 Nat.prime_two (by norm_num) h]
    decide
  · rw [key 3 Nat.prime_three (by norm_num) h]
    decide
  · rw [key 5 (by norm_num) (by norm_num) h]
    decide
  · rw [key 7 (by norm_num) (by norm_num) h]
    decide

/-- Cyclic rotation by `r` of an `840`-bit mask moves bit `t` to bit `(t + r) % 840`. -/
lemma rot_bit (m t r : ℕ) (ht : t < 840) (hr : r < 840) (h : m.testBit t = true) :
    (((m <<< r) ||| (m >>> (840 - r))) &&& (2 ^ 840 - 1)).testBit ((t + r) % 840) = true := by
  rw [Nat.testBit_land, Nat.testBit_two_pow_sub_one, Nat.testBit_lor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  rcases Nat.lt_or_ge (t + r) 840 with h1 | h1
  · rw [Nat.mod_eq_of_lt h1, Nat.add_sub_cancel, h]
    simp only [Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    omega
  · have e : (t + r) % 840 = t + r - 840 := by omega
    have e2 : 840 - r + (t + r - 840) = t := by omega
    rw [e, e2, h]
    simp only [Bool.or_true, Bool.true_and, decide_eq_true_eq]
    omega

/-- A bit set in one of the masks of a disjunction is set in the disjunction. -/
lemma foldr_bit (g : ℕ → ℕ) (R : List ℕ) (r : ℕ) (hr : r ∈ R) (i : ℕ)
    (h : (g r).testBit i = true) : (R.foldr (fun r acc => acc ||| g r) 0).testBit i = true := by
  induction R with
  | nil => simp at hr
  | cons s R ih =>
    rw [List.foldr_cons, Nat.testBit_lor]
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp [h]
    · simp [ih hr']

/-- Soundness of a mask iteration that adds every prime-square residue. -/
lemma reach_gen (F : ℕ → ℕ)
    (hF : ∀ m t r, t < 840 → r ∈ ([1, 4, 9, 25, 49, 121, 169, 289, 361, 529] : List ℕ) →
      m.testBit t = true → (F m).testBit ((t + r) % 840) = true) :
    ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
      (F^[l.length] 1).testBit ((l.map (fun p => p ^ 2)).sum % 840) = true := by
  intro l
  induction l with
  | nil =>
    intro _
    simp only [List.length_nil, Function.iterate_zero, id_eq, List.map_nil, List.sum_nil,
      Nat.zero_mod]
    decide
  | cons p l ih =>
    intro hl
    have hp : p.Prime := hl p (by simp)
    have ih' := ih (fun q hq => hl q (by simp [hq]))
    rw [List.length_cons, Function.iterate_succ_apply', List.map_cons, List.sum_cons]
    have e : (p ^ 2 + (l.map (fun p => p ^ 2)).sum) % 840 =
        ((l.map (fun p => p ^ 2)).sum % 840 + p ^ 2 % 840) % 840 := by omega
    rw [e]
    exact hF _ _ _ (Nat.mod_lt _ (by norm_num)) (sq_mod p hp) ih'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a183214.main := by
  intro h1 h2
  refine ⟨fun n hn => ?_, ?_⟩
  · rcases le_or_gt n 10000 with h | h
    · exact h1 n h hn
    · exact h2 n h hn
  -- the reachable-residue masks; `795` needs eight squares
  have hdec : ∀ k < 8, ((fun m => ([1, 4, 9, 25, 49, 121, 169, 289, 361, 529] : List ℕ).foldr
      (fun r acc => acc ||| (((m <<< r) ||| (m >>> (840 - r))) &&& (2 ^ 840 - 1))) 0)^[k] 1).testBit
      795 = false := by decide +kernel
  have hF : ∀ m t r, t < 840 → r ∈ ([1, 4, 9, 25, 49, 121, 169, 289, 361, 529] : List ℕ) →
      m.testBit t = true →
      ((fun m => ([1, 4, 9, 25, 49, 121, 169, 289, 361, 529] : List ℕ).foldr
        (fun r acc => acc ||| (((m <<< r) ||| (m >>> (840 - r))) &&& (2 ^ 840 - 1))) 0) m).testBit
        ((t + r) % 840) = true := by
    intro m t r ht hr h
    have hr840 : r < 840 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      omega
    exact foldr_bit (fun r => ((m <<< r) ||| (m >>> (840 - r))) &&& (2 ^ 840 - 1)) _ r hr _
      (rot_bit m t r ht hr840 h)
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨q, hq, hqB, hq1⟩ := Nat.exists_prime_gt_modEq_one B (by norm_num : 840 ≠ 0)
  have hq2 : q ^ 2 % 840 = 1 := by
    unfold Nat.ModEq at hq1
    rw [Nat.pow_mod, hq1]
  have h795 : (794 + q ^ 2) % 840 = 795 := by omega
  have hmem : 794 + q ^ 2 ∈ {n : ℕ | Rep n 8 ∧ ∀ k, k < 8 → ¬ Rep n k} := by
    refine ⟨⟨[2, 3, 3, 5, 5, 19, 19, q], rfl, ?_, ?_⟩, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hq | norm_num
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    · rintro k hk ⟨l, hlen, hprime, hsum⟩
      have hreach := reach_gen _ hF l hprime
      rw [hlen, hsum, h795, hdec k hk] at hreach
      exact Bool.false_ne_true hreach
  have hle := hB hmem
  have hqq : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  omega

end OMA.R_oeis_a183214_R1
