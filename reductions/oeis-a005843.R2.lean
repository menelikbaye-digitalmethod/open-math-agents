import OMAStatements.S_oeis_a005843

-- Reduction oeis-a005843.R2 of A005843: The nonnegative even numbers, a(n) = 2n.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a005843, R2: everything except a finite Goldbach check is proved here

`main` is a conjunction of three conjectures from the entry.

* Conjectures 1 and 2 (Desbiaux, corrected by Fried) are proved outright below from the closed
  form of the alternating sums (`desbiaux_one`, `desbiaux_two`).
* Conjecture 3 (Selcoe) is proved from Goldbach's conjecture alone: the greatest Goldbach prime
  and the least odd Goldbach prime of `2n` are complementary, so their sum is `a n = 2n`
  (`selcoe_of_goldbach`). Nothing else is needed.

The only remaining input is binary Goldbach, split at `2 * 51 = 102`:

* `H1`: Goldbach for `3 ≤ n ≤ 51` (that is, for `6 ≤ 2n ≤ 102`). Finite and decidable, and
  provable by `decide +kernel`; it is kept as a hypothesis so it can be its own step.
* `H2`: Goldbach for `n > 51` (that is, for `2n > 102`). This is the open tail.

Together `H1` and `H2` give Goldbach for every `n > 2`, and `main` derives the target from them.
-/

namespace OMA.R_oeis_a005843_R2

open OMA.S_oeis_a005843

/-- Goldbach for `3 ≤ n ≤ 51`: `2n` is a sum of two primes, both below `2n + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 51 →
    ∃ p ∈ Finset.range (2 * n + 1), ∃ q ∈ Finset.range (2 * n + 1),
      p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Goldbach for `n > 51`. -/
def H2 : Prop :=
  ∀ n : ℕ, 51 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n

/-- Goldbach for `n > 2` assembled from the finite range and the tail. -/
theorem goldbach_of_H1_H2 (h1 : H1) (h2 : H2) :
    ∀ n : ℕ, 2 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
  intro n hn
  by_cases hle : n ≤ 51
  · obtain ⟨p, -, q, -, hp, hq, hpq⟩ := h1 n (by omega) hle
    exact ⟨p, q, hp, hq, hpq⟩
  · exact h2 n (by omega)

/-! ### The alternating sums and Fried's two identities -/

theorem altSum_succ (n : ℕ) :
    altSum (n + 1) = altSum n + (-1 : ℤ) ^ n * (2 * ((n : ℤ) + 1)) := by
  unfold altSum
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp [a]

theorem altSum_closed (m : ℕ) :
    altSum (2 * m) = -(2 * (m : ℤ)) ∧ altSum (2 * m + 1) = 2 * (m : ℤ) + 2 := by
  induction m with
  | zero => simp [altSum, a]
  | succ m ih =>
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; simp
    have heven : (-1 : ℤ) ^ (2 * (m + 1)) = 1 := by rw [pow_mul]; simp
    have h1 : altSum (2 * (m + 1)) = -(2 * ((m + 1 : ℕ) : ℤ)) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, altSum_succ, ih.2, hodd]
      push_cast; ring
    refine ⟨h1, ?_⟩
    rw [altSum_succ, h1, heven]
    push_cast; ring

theorem desbiaux_one (n : ℕ) :
    altSum n = (-1 : ℤ) ^ (n + 1) * (A052928 (n + 1) : ℤ) := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [(altSum_closed m).1, A052928, show (2 * m + 1) / 2 = m by omega,
      pow_succ, pow_mul]
    push_cast; simp
  · rw [(altSum_closed m).2, A052928, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
      show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]
    push_cast; simp; ring

theorem desbiaux_two (n : ℕ) :
    (A002378 n : ℤ) - 2 * (2 * (A008794 (n + 1) : ℤ)) = -altSum n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [(altSum_closed m).1, A002378, A008794, show (2 * m + 1) / 2 = m by omega]
    push_cast; ring
  · rw [(altSum_closed m).2, A002378, A008794, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    push_cast; ring

/-! ### Selcoe's conjecture from Goldbach -/

theorem odd_of_prime_add {n p q : ℕ} (hn : 2 < n) (hp : p.Prime) (hq : q.Prime)
    (h : p + q = 2 * n) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | hpo
  · rcases hq.eq_two_or_odd' with rfl | ⟨k, hk⟩ <;> omega
  · exact hpo

theorem selcoe_of_goldbach
    (G : ∀ n : ℕ, 2 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n)
    (n : ℕ) (hn : 2 < n) :
    ∃ g s : ℕ, IsGreatest (goldbachPrimes n) g ∧ IsLeast (oddGoldbachPrimes n) s ∧
      a n = g + s := by
  obtain ⟨p, q, hp, hq, hpq⟩ := G n hn
  have hne1 : (goldbachPrimes n).Nonempty := ⟨p, hp, q, hq, hpq⟩
  have hne2 : (oddGoldbachPrimes n).Nonempty :=
    ⟨p, hp, odd_of_prime_add hn hp hq hpq, q, hq,
      odd_of_prime_add hn hq hp (by omega), hpq⟩
  have hbdd : BddAbove (goldbachPrimes n) := ⟨2 * n, fun x ⟨_, y, _, hy⟩ => by omega⟩
  have hG : IsGreatest (goldbachPrimes n) (sSup (goldbachPrimes n)) :=
    ⟨Nat.sSup_mem hne1 hbdd, fun x hx => le_csSup hbdd hx⟩
  have hL : IsLeast (oddGoldbachPrimes n) (sInf (oddGoldbachPrimes n)) :=
    ⟨Nat.sInf_mem hne2, fun x hx => Nat.sInf_le hx⟩
  refine ⟨_, _, hG, hL, ?_⟩
  obtain ⟨hgp, qg, hqg, hgq⟩ := hG.1
  obtain ⟨hsp, _, qs, hqs, _, hsq⟩ := hL.1
  have h1 : qs ≤ sSup (goldbachPrimes n) := hG.2 ⟨hqs, _, hsp, by omega⟩
  have h2 : sInf (oddGoldbachPrimes n) ≤ qg :=
    hL.2 ⟨hqg, odd_of_prime_add hn hqg hgp (by omega), _, hgp,
      odd_of_prime_add hn hgp hqg hgq, by omega⟩
  simp only [a]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005843.main := by
  intro h1 h2
  have G := goldbach_of_H1_H2 h1 h2
  exact ⟨fun n _ => desbiaux_one n, fun n _ => desbiaux_two n,
    fun n hn => selcoe_of_goldbach G n hn⟩

end OMA.R_oeis_a005843_R2
