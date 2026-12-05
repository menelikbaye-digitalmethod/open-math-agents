import OMAStatements.S_oeis_a007504

-- Reduction oeis-a007504.R1 of A007504: Sum of the first n primes.
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a007504_R1

open OMA.S_oeis_a007504 (a IsPractical)
open scoped Pointwise

-- In the block starting at a m, first try using a m as an unweighted summand.
-- At the remaining offsets, intersect the earlier two-sum set with reflected doubled sums.
def H1 : Prop :=
  ∀ m : ℕ, 0 < m →
    let A := a '' Set.Icc 1 m
    let B := a '' Set.Ico 1 m
    let C := (fun k => 2 * a k) '' Set.Icc 1 m
    ∀ r : ℕ, r < Nat.nth Nat.Prime m → 5340 ≤ a m + r → r ∉ A + C →
      ((B + B) ∩ ((fun c => a m + r - c) '' (C ∩ Set.Iic (a m + r)))).Nonempty

-- Exclude the block start, prime offsets, and differences equal to the prime 2.
-- Odd prime differences come from indices k of the same parity as a m + r.
def H2 : Prop :=
  ∀ m r : ℕ, 0 < m → 0 < r → r < Nat.nth Nat.Prime m → 16866 < a m + r →
    ¬ r.Prime → a m + r - 2 ∉ a '' Set.Ico 1 m →
    ∃ k ∈ Set.Ico 1 m, (a m + r + k) % 2 = 0 ∧ (a m + r - a k).Prime

-- If the offset fails the divisor-sum test, look for a passing difference at an earlier index.
def H3 : Prop :=
  ∀ m r : ℕ, 0 < m → r < Nat.nth Nat.Prime m → 13392 < a m + r →
    let Good := {q : ℕ | 0 < q ∧
      ∀ d ∈ q.divisors, d ≤ 1 + ∑ e ∈ q.divisors.filter (fun e => e < d), e}
    r ∉ Good → ∃ k ∈ Set.Ico 1 m, a m + r - a k ∈ Good

-- Sufficiency of the finite subset-sum criterion of J. L. Brown Jr.,
-- Note on complete sequences of integers, American Mathematical Monthly 68 (1961), 557–560.
def H4 : Prop :=
  ∀ q : ℕ, 0 < q →
    (∀ d ∈ q.divisors, d ≤ 1 + ∑ e ∈ q.divisors.filter (fun e => e < d), e) →
    IsPractical q

section

private theorem sum_succ (m : ℕ) : a (m + 1) = a m + Nat.nth Nat.Prime m := by
  have h : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
    ext i
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hn : m + 1 ∉ Finset.Icc 1 m := by simp
  unfold a
  rw [← Finset.Ico_insert_right (show 1 ≤ m + 1 by omega), h, Finset.sum_insert hn]
  simp [add_comm]

private theorem sum_zero : a 0 = 0 := by
  simp [a]

private theorem sum_one : a 1 = 2 := by
  rw [sum_succ 0, sum_zero, Nat.nth_prime_zero_eq_two]

private theorem sum_mono : StrictMono a :=
  strictMono_nat_of_lt_succ fun m => by
    rw [sum_succ]
    exact Nat.lt_add_of_pos_right (Nat.prime_nth_prime m).pos

private theorem sum_ge_index (m : ℕ) : m ≤ a m := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih => exact Nat.succ_le_of_lt (ih.trans_lt (sum_mono (Nat.lt_succ_self m)))

private theorem exists_block {n : ℕ} (hn : 2 ≤ n) :
    ∃ m r : ℕ, 0 < m ∧ r < Nat.nth Nat.Prime m ∧ n = a m + r := by
  have hex : ∃ s : ℕ, n < a s :=
    ⟨n + 1, (Nat.lt_succ_self n).trans_le (sum_ge_index _)⟩
  have hnext := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero => rw [he, sum_zero] at hnext; omega
  | succ m =>
    rw [he, sum_succ] at hnext
    have hprev : a m ≤ n := by
      apply le_of_not_gt
      exact Nat.find_min hex (he ▸ Nat.lt_succ_self m)
    have hm : 0 < m := by
      by_contra h
      have hz : m = 0 := by omega
      rw [hz, ← sum_succ, sum_one] at hnext
      omega
    exact ⟨m, n - a m, hm, by omega, by omega⟩

private theorem triple_in_block (h : H1) {m r : ℕ} (hm : 0 < m)
    (hr : r < Nat.nth Nat.Prime m) (hn : 5340 ≤ a m + r) :
    ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ a m + r = a i + a j + 2 * a k := by
  by_cases hrSum : r ∈ (a '' Set.Icc 1 m) + ((fun k => 2 * a k) '' Set.Icc 1 m)
  · rcases Set.mem_add.mp hrSum with ⟨_, ⟨j, hj, rfl⟩, _, ⟨k, hk, rfl⟩, hsum⟩
    exact ⟨m, j, k, hm, hj.1, hk.1, by rw [← hsum, add_assoc]⟩
  · rcases h m hm r hr hn hrSum with ⟨b, hb, c, ⟨hc, hcle⟩, hcb⟩
    rcases hc with ⟨k, hk, rfl⟩
    rcases Set.mem_add.mp hb with ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, hsum⟩
    exact ⟨i, j, k, hi.1, hj.1, hk.1, by
      change 2 * a k ≤ a m + r at hcle
      change a m + r - 2 * a k = b at hcb
      omega⟩

private theorem prime_in_block (h : H2) {m r : ℕ} (hm : 0 < m)
    (hr : r < Nat.nth Nat.Prime m) (hn : 16866 < a m + r) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ a m + r = p + a k := by
  by_cases hz : r = 0
  · subst r
    have hm' : 1 < m := by
      by_contra hm'
      have ho : m = 1 := by omega
      rw [ho, sum_one] at hn
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    exact ⟨Nat.nth Nat.Prime k, k, Nat.prime_nth_prime k, by omega, by
      simp [sum_succ, add_comm]⟩
  by_cases hp : r.Prime
  · exact ⟨r, m, hp, hm, add_comm _ _⟩
  by_cases htwo : a m + r - 2 ∈ a '' Set.Ico 1 m
  · rcases htwo with ⟨k, hk, he⟩
    exact ⟨2, k, Nat.prime_two, hk.1, by omega⟩
  · obtain ⟨k, hk, -, hprime⟩ := h m r hm (Nat.pos_of_ne_zero hz) hr hn hp htwo
    have hle := (sum_mono.monotone hk.2.le).trans (Nat.le_add_right (a m) r)
    exact ⟨a m + r - a k, k, hprime, hk.1, by omega⟩

private theorem practical_in_block (h : H3) (hc : H4) {m r : ℕ} (hm : 0 < m)
    (hr : r < Nat.nth Nat.Prime m) (hn : 13392 < a m + r) :
    ∃ q k : ℕ, IsPractical q ∧ 0 < k ∧ a m + r = q + a k := by
  let Good := {q : ℕ | 0 < q ∧
    ∀ d ∈ q.divisors, d ≤ 1 + ∑ e ∈ q.divisors.filter (fun e => e < d), e}
  by_cases hg : r ∈ Good
  · exact ⟨r, m, hc r hg.1 hg.2, hm, add_comm _ _⟩
  · obtain ⟨k, hk, hGood⟩ := h m r hm hr hn hg
    have hle := (sum_mono.monotone hk.2.le).trans (Nat.le_add_right (a m) r)
    exact ⟨a m + r - a k, k, hc _ hGood.1 hGood.2, hk.1, by omega⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a007504.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, r, hm, hr, rfl⟩ := exists_block (n := n) (by omega)
    exact triple_in_block h1 hm hr hn
  · intro n hn
    obtain ⟨m, r, hm, hr, rfl⟩ := exists_block (n := n) (by omega)
    exact prime_in_block h2 hm hr hn
  · intro n hn
    obtain ⟨m, r, hm, hr, rfl⟩ := exists_block (n := n) (by omega)
    exact practical_in_block h3 h4 hm hr hn

end

end OMA.R_oeis_a007504_R1
