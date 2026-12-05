import OMAStatements.S_oeis_a359945

/-!
# Reduce A359945 to the two open cases of Suranyi's factorial-product problem

`a n` is the supremum of `{k < n | n! = k! * m! for some m}`. The entry states that `a 10 = 7` (the
identity `10! = 7! * 6!`) and that otherwise `a n = n - 1` when `n` is a factorial and `a n = 1` for
every other `n`.

Proved here, with no hypothesis:

* `a 10 = 7`. The set is `{k < 10 | 10! = k! * m!}`, so this needs `10! = 7! * 6!` together with the
  fact that neither `k = 8` nor `k = 9` occurs: `10!/9! = 10` and `10!/8! = 90` are not factorials,
  because `m <= 4` gives `m!` in `{1, 1, 2, 6, 24}` and `m >= 5` gives `m! >= 120`.
* At a factorial index the value is `n - 1`: if `n = j!` then `n! = (n-1)! * n = (n-1)! * j!`, so
  `n - 1` is a member, and it is the largest index below `n`.
* For a non-factorial `n`, `a n = 1` follows from "no `k` with `1 < k < n` lies in the set". `1` is
  always a member (`n! = 1! * n!`), and an index `k >= 2` forces its partner `m` to satisfy
  `2 <= m < n`: if `m <= 1` then `n! = k!`, so `n = k` against `k < n`; and `k! >= 2` makes
  `m! < n!`, hence `m < n`.
* The case `k = m` of `n! = k! * m!`, i.e. that `n!` is never a square for `n >= 4`
  (`fact_not_square`). Bertrand's postulate, which is formalized in Mathlib as
  `Nat.exists_prime_lt_and_le_two_mul`, applied to `n / 2` gives a prime `p` with `n / 2 < p <= n`,
  hence `p <= n < p ^ 2`; then `Nat.log p n = 1` and Legendre's sum (`Nat.factorization_factorial`)
  collapses to the single term `n / p = 1`, so `p` occurs exactly once in `n!`, while it occurs an
  even number of times in a square. This is the argument with which Erdos disposes of the equal-factor
  case of the problem.
* `n = 3` carries no index: there `k = 2` and `3! / 2! = 3` is not a factorial.

The remaining content is therefore exactly the exclusion of the solutions of `n! = k! * m!` with
`2 <= k`, `2 <= m < n`, `n` not a factorial, `n <> 10` and `k <> m`. It is split here by the distance
between the two factors, which is how the problem is attacked in the literature (Suranyi, Erdos,
Habsieger, cf. A003135):

* `H1` - the two factors differ by at least two;
* `H2` - the two factors are consecutive. This case contains the exceptional identity `10! = 6! * 7!`,
  which is why `n <> 10` appears in both.

`n` not being a factorial is needed as well: whenever `n = j!` the trivial family `n! = (n-1)! * j!`
supplies solutions, and that family is the second clause of the statement.

Note: an unrelated pull request (#152038) reduces this problem by other means and adds
`reductions/oeis-a359945.R1.lean`; this file is numbered `R2` so that it does not collide with it, and
its hypotheses are independent of that approach.
-/

namespace OMA.R_oeis_a359945_R2

open OMA.S_oeis_a359945

private def S (n : ℕ) : Set ℕ :=
  {k | k < n ∧ ∃ m : ℕ, Nat.factorial n = Nat.factorial k * Nat.factorial m}

private def C1 : Prop :=
  ∀ n k m : ℕ, 2 ≤ k → k + 1 < m → m < n → n ≠ 10 → (¬ ∃ j : ℕ, n = Nat.factorial j) →
    Nat.factorial n ≠ Nat.factorial k * Nat.factorial m

private def C2 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 1 < n → n ≠ 10 → (¬ ∃ j : ℕ, n = Nat.factorial j) →
    Nat.factorial n ≠ Nat.factorial k * Nat.factorial (k + 1)

private theorem a_eq (n : ℕ) : a n = sSup (S n) := rfl

private theorem S_bdd (n : ℕ) : BddAbove (S n) :=
  ⟨n, fun _ hb => Nat.le_of_lt hb.1⟩

private theorem sup_eq {n v : ℕ} (hv : v ∈ S n) (hup : ∀ k ∈ S n, k ≤ v) : sSup (S n) = v :=
  le_antisymm (csSup_le ⟨v, hv⟩ hup) (le_csSup (S_bdd n) hv)

private theorem fact_succ_pred {n : ℕ} (hn : 1 ≤ n) :
    Nat.factorial n = Nat.factorial (n - 1) * n := by
  obtain ⟨k, rfl⟩ : ∃ k, k + 1 = n := ⟨n - 1, by omega⟩
  rw [Nat.factorial_succ, Nat.mul_comm, Nat.add_sub_cancel]

private theorem value_at_factorial {n : ℕ} (hn : 1 ≤ n) (hf : ∃ j : ℕ, n = Nat.factorial j) :
    a n = n - 1 := by
  have key : Nat.factorial n = Nat.factorial (n - 1) * n := fact_succ_pred hn
  obtain ⟨j, hj⟩ := hf
  have hm : n - 1 ∈ S n :=
    ⟨by omega, j, key.trans (congrArg (fun x => Nat.factorial (n - 1) * x) hj)⟩
  exact (a_eq n).trans (sup_eq hm fun k hk => Nat.le_sub_one_of_lt hk.1)

private theorem no_fact_90 : ∀ m : ℕ, Nat.factorial m ≠ 90 := by
  intro m h
  rcases lt_or_ge m 5 with hm | hm
  · interval_cases m <;> norm_num at h
  · have h1 : Nat.factorial 5 ≤ Nat.factorial m := Nat.factorial_le hm
    rw [h] at h1
    have h2 : Nat.factorial 5 = 120 := by decide
    omega

private theorem no_fact_10 : ∀ m : ℕ, Nat.factorial m ≠ 10 := by
  intro m h
  rcases lt_or_ge m 4 with hm | hm
  · interval_cases m <;> norm_num at h
  · have h1 : Nat.factorial 4 ≤ Nat.factorial m := Nat.factorial_le hm
    rw [h] at h1
    have h2 : Nat.factorial 4 = 24 := by decide
    omega

private theorem no_fact_3 : ∀ m : ℕ, Nat.factorial m ≠ 3 := by
  intro m h
  rcases lt_or_ge m 3 with hm | hm
  · interval_cases m <;> norm_num at h
  · have h1 : Nat.factorial 3 ≤ Nat.factorial m := Nat.factorial_le hm
    rw [h] at h1
    have h2 : Nat.factorial 3 = 6 := by decide
    omega

private theorem not_index_eight (m : ℕ) :
    Nat.factorial 10 ≠ Nat.factorial 8 * Nat.factorial m := by
  intro h
  have h10 : Nat.factorial 10 = 3628800 := by decide
  have h8 : Nat.factorial 8 = 40320 := by decide
  rw [h10, h8] at h
  have hf : Nat.factorial m = 90 := by omega
  exact no_fact_90 m hf

private theorem not_index_nine (m : ℕ) :
    Nat.factorial 10 ≠ Nat.factorial 9 * Nat.factorial m := by
  intro h
  have h10 : Nat.factorial 10 = 3628800 := by decide
  have h9 : Nat.factorial 9 = 362880 := by decide
  rw [h10, h9] at h
  have hf : Nat.factorial m = 10 := by omega
  exact no_fact_10 m hf

private theorem le_seven (k : ℕ) (hk : k ∈ S 10) : k ≤ 7 := by
  obtain ⟨hkn, m, hm⟩ := hk
  by_contra hc
  have : k = 8 ∨ k = 9 := by omega
  rcases this with rfl | rfl
  · exact not_index_eight m hm
  · exact not_index_nine m hm

private theorem seven_in : (7 : ℕ) ∈ S 10 :=
  ⟨by omega, 6, by decide⟩

private theorem a10 : a 10 = 7 :=
  (a_eq 10).trans (sup_eq seven_in le_seven)

/-- Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) applied to `n / 2`: for `4 <= n` there is a
prime `p` with `n / 2 < p <= n`, and therefore `p <= n < p ^ 2` and `3 <= p`. -/
private theorem exists_prime_half {n : ℕ} (hn : 4 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < 2 * p ∧ 3 ≤ p ∧ n < p * p := by
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have hd1 : 2 * (n / 2) ≤ n := by omega
  have hd2 : n < 2 * (n / 2) + 2 := by omega
  have hp2 : 2 ≤ n / 2 := by omega
  have hpn : p ≤ n := by omega
  have h2p : n < 2 * p := by omega
  have hp3 : 3 ≤ p := by omega
  have hpp : 3 * p ≤ p * p := by nlinarith
  exact ⟨p, hp, hpn, h2p, hp3, by omega⟩

/-- **The case of two equal factors.** For `4 <= n`, `n!` is not a square. The prime `p` of
`exists_prime_half` occurs exactly once in `n!`: since `p <= n < p ^ 2` its Legendre sum
(`Nat.factorization_factorial`) has the single term `n / p = 1`, while a square contains `p` an even
number of times. This is the argument with which Erdos settles the case `n! = (k!)^2` of Suranyi's problem
on paper; formalizing it here keeps that case out of the hypotheses. -/
private theorem fact_not_square {n : ℕ} (hn : 4 ≤ n) : ∀ m : ℕ, Nat.factorial n ≠ m * m := by
  obtain ⟨p, hp, hpn, h2p, hp3, hpp⟩ := exists_prime_half hn
  have hn0 : 0 < n := by omega
  intro m hm
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz, Nat.zero_mul] at hm
    exact Nat.factorial_ne_zero n hm
  have hlog : Nat.log p n = 1 :=
    (Nat.log_eq_iff (Or.inr ⟨hp.one_lt, Nat.ne_of_gt hn0⟩)).mpr
      ⟨by rw [Nat.pow_one]; exact hpn, by
        have h1 : (1 : ℕ) + 1 = 2 := by omega
        rw [h1, pow_two]; omega⟩
  have hval : (Nat.factorial n).factorization p = 1 := by
    have hlt : Nat.log p n < 2 := by omega
    have hsum : (∑ i ∈ Finset.Ico 1 2, n / p ^ i) = n / p := by
      rw [show Finset.Ico 1 2 = ({1} : Finset ℕ) from by decide, Finset.sum_singleton, Nat.pow_one]
    have h1p : 1 * p ≤ n := by omega
    have h2p' : n < (1 + 1) * p := by omega
    have hd : n / p = 1 := Nat.div_eq_of_lt_le h1p h2p'
    rw [Nat.factorization_factorial hp hlt, hsum, hd]
  have h1 : 2 * m.factorization p = 1 := by
    have h0 : (m * m).factorization p = 1 := by rw [← hm, hval]
    rw [Nat.factorization_mul hm0 hm0] at h0
    simp only [Finsupp.add_apply, ← two_mul] at h0
    exact h0
  omega

/-- `n = 3` never carries an index: then `k = 2` and `3! / 2! = 3` is not a factorial. -/
private theorem not_three {k m : ℕ} (hk : k < 3) (hkm : 2 ≤ k)
    (hm : Nat.factorial 3 = Nat.factorial k * Nat.factorial m) : False := by
  have hk2 : k = 2 := by omega
  rw [hk2] at hm
  have h3 : Nat.factorial 3 = 6 := by decide
  have h2 : Nat.factorial 2 = 2 := by decide
  rw [h3, h2] at hm
  exact no_fact_3 m (by omega)

private theorem only_small_indices {n k : ℕ} (hn : 2 ≤ n) (h10 : n ≠ 10)
    (hf : ¬ ∃ j : ℕ, n = Nat.factorial j)
    (h1 : C1) (h2 : C2) (hk : k ∈ S n) : k ≤ 1 := by
  obtain ⟨hkn, m, hm⟩ := hk
  by_contra hc
  have hk2 : 2 ≤ k := by omega
  -- the partner `m` is at least two: otherwise `n! = k!` forces `n = k`
  have hm2 : 2 ≤ m := by
    by_contra hc'
    have hmf : Nat.factorial m = 1 := Nat.factorial_eq_one.mpr (by omega)
    rw [hmf, Nat.mul_one] at hm
    have heq : n = k := (Nat.factorial_inj' (Or.inl (by omega : 1 < n))).mp hm
    omega
  -- and strictly below `n`, because `k! >= 2` makes `m!` strictly smaller than `n!`
  have hmn : m < n := by
    have hkp : 2 ≤ Nat.factorial k := by
      have h2f : Nat.factorial 2 = 2 := by decide
      have hle : Nat.factorial 2 ≤ Nat.factorial k := Nat.factorial_le hk2
      omega
    have hpos : 0 < m := by omega
    have hlt : Nat.factorial m < Nat.factorial n := by
      rw [hm]
      have h1 : 1 < Nat.factorial k := by omega
      have hposm : 0 < Nat.factorial m := Nat.factorial_pos m
      have hmul := Nat.mul_lt_mul_of_pos_right h1 hposm
      rw [Nat.one_mul] at hmul
      exact hmul
    exact (Nat.factorial_lt hpos).mp hlt
  -- the two remaining distances are the hypotheses; the equal one is `fact_not_square`
  have hn4 : 4 ≤ n := by
    by_contra hc'
    have hn3 : n = 3 := by omega
    exact not_three (by omega) hk2 (hn3 ▸ hm)
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · rcases Nat.lt_or_eq_of_le (show k + 1 ≤ m by omega) with h | h
    · exact h1 n k m hk2 h hmn h10 hf hm
    · exact h2 n k hk2 (by omega : k + 1 < n) h10 hf
        (hm.trans (congrArg (fun x => Nat.factorial k * x) (congrArg Nat.factorial h.symm)))
  · exact (fact_not_square hn4 (Nat.factorial k)) hm
  · rcases Nat.lt_or_eq_of_le (show m + 1 ≤ k by omega) with h | h
    · exact h1 n m k hm2 h hkn h10 hf (hm.trans (Nat.mul_comm _ _))
    · exact h2 n m hm2 (by omega : m + 1 < n) h10 hf
        (hm.trans ((congrArg (fun x => x * Nat.factorial m) (congrArg Nat.factorial h.symm)).trans
          (Nat.mul_comm _ _)))

private theorem value_one {n : ℕ} (hn : 1 ≤ n) (h10 : n ≠ 10)
    (hf : ¬ ∃ m : ℕ, n = Nat.factorial m) (h1 : C1) (h2 : C2) : a n = 1 := by
  have hn2 : 2 ≤ n := by
    by_contra hc
    have h1n : n = 1 := by omega
    exact hf ⟨1, h1n.trans (by decide : (1 : ℕ) = Nat.factorial 1)⟩
  have h1in : (1 : ℕ) ∈ S n :=
    ⟨by omega, n, by rw [show Nat.factorial 1 = 1 from by decide, Nat.one_mul]⟩
  exact (a_eq n).trans
    (sup_eq h1in (fun k hk => only_small_indices hn2 h10 hf h1 h2 hk))

/-- The factors differ by at least two: the case no one has been able to close by elementary means. -/
def H1 : Prop :=
  ∀ n k m : ℕ, 2 ≤ k → k + 1 < m → m < n → n ≠ 10 → (¬ ∃ j : ℕ, n = Nat.factorial j) →
    Nat.factorial n ≠ Nat.factorial k * Nat.factorial m

/-- The factors are consecutive; `10! = 6! * 7!` is the exception kept out by `n <> 10`. -/
def H2 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → k + 1 < n → n ≠ 10 → (¬ ∃ j : ℕ, n = Nat.factorial j) →
    Nat.factorial n ≠ Nat.factorial k * Nat.factorial (k + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359945.main := by
  intro h1 h2
  refine ⟨a10, fun n hn hn10 =>
    ⟨fun hf => value_at_factorial hn hf, fun hf => value_one hn hn10 hf h1 h2⟩⟩

end OMA.R_oeis_a359945_R2
