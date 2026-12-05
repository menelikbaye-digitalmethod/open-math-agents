import FormalConjectures.OEIS.«167918»

-- Reduction OeisA167918.conjecture1.R2 of Smallest index $k > n$ such that $(p_k + p_{k + 1})/(p_n + p_{n + 1})$ is an integer $\ge 2$ — conjecture1
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The sums of the two prime pairs (6t + 5, 6t + 7) and (12t + 7, 12t + 17)
have ratio two. The first pair is consecutive. In the second pair only
12t + 11 and 12t + 13 can be intervening primes, since the other integers
are divisible by two or three.

The four forms are admissible: modulo two and three any t works, modulo
five t = 1 works, and a prime at least seven has at most four forbidden
residues. The first hypothesis is a four-form lower bound of the size
predicted by Hardy–Littlewood. The second is an upper-bound sieve estimate
for two fixed five-form patterns, with one higher power of the logarithm
(Green–Tao, Restriction theory of the Selberg sieve, equation (1.8)).
Comparing them on dyadic intervals gives arbitrarily large isolated pairs.
-/

namespace OMA.R_OeisA167918_conjecture1_R2

open OeisA167918

/-- A lower bound for the four prime forms in arbitrarily late dyadic intervals. -/
def H1 : Prop := ∃ c : ℕ, ∀ B : ℕ, ∃ m ≥ B,
  let good := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter fun t : ℕ ↦
    (6 * t + 5).Prime ∧ (6 * t + 7).Prime ∧ (12 * t + 7).Prime ∧ (12 * t + 17).Prime
  2 ^ m ≤ c * m ^ 4 * good.card

/-- An upper bound after requiring one extra prime between the second pair. -/
def H2 : Prop := ∃ C B : ℕ, ∀ m ≥ B,
  let bad := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter fun t : ℕ ↦
    (6 * t + 5).Prime ∧ (6 * t + 7).Prime ∧ (12 * t + 7).Prime ∧ (12 * t + 17).Prime ∧
      ((12 * t + 11).Prime ∨ (12 * t + 13).Prime)
  m ^ 5 * bad.card ≤ C * 2 ^ m

lemma prime_nth_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma prime_index_mono : Monotone P :=
  fun _ _ hij ↦ prime_nth_strict.monotone (Nat.sub_le_sub_right hij 1)

lemma prime_index_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : P i < P j :=
  prime_nth_strict (show i - 1 < j - 1 by omega)

lemma adjacent_indices {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hgap : ∀ d, p < d → d < q → ¬d.Prime) :
    ∃ i, 0 < i ∧ P i = p ∧ P (i + 1) = q := by
  let s := Nat.count Nat.Prime p
  let t := Nat.count Nat.Prime q
  have hs : Nat.nth Nat.Prime s = p := Nat.nth_count hp
  have ht : Nat.nth Nat.Prime t = q := Nat.nth_count hq
  have hst : s < t := prime_nth_strict.lt_iff_lt.mp (by rwa [hs, ht])
  have hleft : p < Nat.nth Nat.Prime (s + 1) := by
    rw [← hs]
    exact prime_nth_strict (Nat.lt_succ_self s)
  have hright : Nat.nth Nat.Prime (s + 1) ≤ q := by
    rw [← ht]
    exact prime_nth_strict.monotone hst
  have heq := hright.eq_or_lt.resolve_right (fun h ↦ hgap _ hleft h
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s + 1)))
  exact ⟨s + 1, by omega, by simpa [P] using hs, by simpa [P] using heq⟩

lemma not_prime_of_proper_dvd {d n : ℕ} (h₁ : 1 < d) (h₂ : d < n) (hd : d ∣ n) :
    ¬n.Prime := fun hn ↦ ((Nat.dvd_prime hn).mp hd).elim (by omega) (by omega)

lemma first_gap (t d : ℕ) (hl : 6 * t + 5 < d) (hr : d < 6 * t + 7) : ¬d.Prime := by
  have hd : d = 6 * t + 6 := by omega
  subst d
  exact not_prime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega)

lemma second_gap (t d : ℕ) (h₁ : ¬(12 * t + 11).Prime) (h₂ : ¬(12 * t + 13).Prime)
    (hl : 12 * t + 7 < d) (hr : d < 12 * t + 17) : ¬d.Prime := by
  let j := d - 12 * t
  have hj₁ : 8 ≤ j := by dsimp [j]; omega
  have hj₂ : j ≤ 16 := by dsimp [j]; omega
  have hd : d = 12 * t + j := by dsimp [j]; omega
  rw [hd]
  clear hd hl hr
  interval_cases j <;>
    first
    | exact h₁
    | exact h₂
    | exact not_prime_of_proper_dvd (d := 2) (by decide) (by omega) (by omega)
    | exact not_prime_of_proper_dvd (d := 3) (by decide) (by omega) (by omega)

lemma sum_strict {i j : ℕ} (hi : 0 < i) (hij : i < j) : S i < S j :=
  add_lt_add (prime_index_strict hi hij) (prime_index_strict (by omega) (by omega))

lemma double_at_minimum {n k : ℕ} (hn : 0 < n) (hnk : n < k) (hk : S k = 2 * S n) :
    S (a n) = 2 * S n := by
  let indices := {i : ℕ | n < i ∧ S n ∣ S i}
  have hkmem : k ∈ indices := ⟨hnk, ⟨2, by simpa [mul_comm] using hk⟩⟩
  have ha : a n = sInf indices := by simp [a, hn.ne', indices]
  have hale : a n ≤ k := ha ▸ Nat.sInf_le hkmem
  have hamem : a n ∈ indices := ha ▸ Nat.sInf_mem ⟨k, hkmem⟩
  have hlt : S n < S (a n) := sum_strict hn hamem.1
  have hupper : S (a n) ≤ 2 * S n := by
    rw [← hk]
    exact (add_le_add (prime_index_mono hale) (prime_index_mono (by omega)))
  obtain ⟨r, hr⟩ := hamem.2
  have htwo : 2 ≤ r := by
    by_contra! h
    interval_cases r <;> simp_all
  exact le_antisymm hupper (by
    rw [hr, mul_comm 2]
    exact Nat.mul_le_mul_left _ htwo)

theorem main : H1 → H2 → type_of% @OeisA167918.conjecture1 := by
  intro hlower hupper M
  obtain ⟨c, hc⟩ := hlower
  obtain ⟨C, B, hC⟩ := hupper
  obtain ⟨m, hm, hlarge⟩ := hc (B + c * C + P (M + 1) + 1)
  let good := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter fun t : ℕ ↦
    (6 * t + 5).Prime ∧ (6 * t + 7).Prime ∧ (12 * t + 7).Prime ∧ (12 * t + 17).Prime
  let bad := (Finset.Ico (2 ^ m) (2 ^ (m + 1))).filter fun t : ℕ ↦
    (6 * t + 5).Prime ∧ (6 * t + 7).Prime ∧ (12 * t + 7).Prime ∧ (12 * t + 17).Prime ∧
      ((12 * t + 11).Prime ∨ (12 * t + 13).Prime)
  have hsmall : m ^ 5 * bad.card ≤ C * 2 ^ m := hC m (by omega)
  have hsub : ¬good ⊆ bad := by
    intro h
    have hmul : m * 2 ^ m ≤ (c * C) * 2 ^ m := calc
      m * 2 ^ m ≤ m * (c * m ^ 4 * good.card) := Nat.mul_le_mul_left m hlarge
      _ = c * (m ^ 5 * good.card) := by ring
      _ ≤ c * (m ^ 5 * bad.card) := Nat.mul_le_mul_left c
        (Nat.mul_le_mul_left _ (Finset.card_le_card h))
      _ ≤ c * (C * 2 ^ m) := Nat.mul_le_mul_left c hsmall
      _ = (c * C) * 2 ^ m := by ring
    have := Nat.le_of_mul_le_mul_right hmul (by positivity)
    omega
  obtain ⟨t, ht, htb⟩ := Finset.not_subset.mp hsub
  obtain ⟨hw, p₁, p₂, q₁, q₂⟩ := Finset.mem_filter.mp ht
  have hno : ¬((12 * t + 11).Prime ∨ (12 * t + 13).Prime) :=
    fun h ↦ htb (Finset.mem_filter.mpr ⟨hw, p₁, p₂, q₁, q₂, h⟩)
  obtain ⟨n, hn, hn₁, hn₂⟩ := adjacent_indices p₁ p₂ (by omega) (first_gap t)
  obtain ⟨k, _, hk₁, hk₂⟩ := adjacent_indices q₁ q₂ (by omega)
    (second_gap t · (fun h ↦ hno (Or.inl h)) (fun h ↦ hno (Or.inr h)))
  have hindex : P (M + 1) ≤ P n := by
    rw [hn₁]
    have htmin := (Finset.mem_Ico.mp hw).1
    have hpow := m.lt_two_pow_self
    omega
  have hmindex : M ≤ n := by
    by_contra! h
    exact (not_lt_of_ge hindex) (prime_index_strict hn (by omega))
  have hnk : n < k := by
    by_contra! h
    have hmono := prime_index_mono h
    rw [hn₁, hk₁] at hmono
    omega
  have hdouble : S k = 2 * S n := by
    unfold S
    rw [hn₁, hn₂, hk₁, hk₂]
    omega
  exact ⟨n, hmindex, hn, double_at_minimum hn hnk hdouble⟩

end OMA.R_OeisA167918_conjecture1_R2
