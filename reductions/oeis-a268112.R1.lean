import OMAStatements.S_oeis_a268112
import Mathlib

-- Reduction oeis-a268112.R1 of oeis-a268112
-- Credit: @7fff-zip
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Harmonic numbers with `v_p(H_k) ≥ 4`: the primes `2, 3, 5`, and the base-`p` prefix chain

The target says that `p ^ 4` never divides the numerator of `H_k = 1 + 1/2 + ... + 1/k`
(`k ≥ 1`, `p` prime).

`H1` is the classical digit recursion for the `p`-adic valuation of harmonic numbers
(Eswarathasan and Levine, 1991; Boyd, 1994), stated on its own: if `p` divides the numerator of
`H_k`, then `p` divides the numerator of `H_⌊k/p⌋`. The reason: the multiples of `p` up to `k`
contribute `H_⌊k/p⌋ / p`, and the other terms add up to a fraction whose denominator is prime
to `p`; so `v_p(H_k) ≥ 0` forces `v_p(H_⌊k/p⌋) ≥ 1` (for `k < p` the claim is trivial, since
`H_0 = 0`). A kernel-checked proof of it is held, to be filed as its step.

Proved here from `H1`:
* `p = 2`: no numerator of `H_k`, `k ≥ 1`, is even. If `2 ∣ num(H_k)` then `2 ∣ num(H_⌊k/2⌋)`,
  and the descent ends at `H_1 = 1`.
* `p = 3`: the set `J_3 = {k ≥ 1 : 3 ∣ num(H_k)}` is exactly `{2, 7, 22}` (as found by
  Eswarathasan and Levine). By `H1`, every member `k` has `⌊k/3⌋ = 0` or `⌊k/3⌋ ∈ J_3`; so the
  set is found by walking the base-3 tree from the root, checking the children `1, 2`, then
  `6, 7, 8`, `21, 22, 23`, `66, 67, 68` (kernel evaluation). Then
  `v_3(H_2) = v_3(H_7) = v_3(H_22) = 1 < 4`.
* `p = 5`: in the same way `J_5 = {4, 20, 24}` (children `1..4`, `20..24`, `100..104`,
  `120..124`), and `5 ^ 4` divides none of the numerators of `H_4 = 25/12`, `H_20`, `H_24`.
* every prime `p` and `k` with `p ^ 4 ∣ num(H_k)`: by induction on `j`, `p` divides the numerator
  of `H_⌊k/p^j⌋` for every `j`, that is, every base-`p` prefix of `k` lies in `J_p ∪ {0}`.

`H2` is what remains, with no reference to `H1`: for primes `p ≥ 7`, no `k ≥ 1` whose proper
base-`p` prefixes `⌊k/p^j⌋ ≥ 1` (`j ≥ 1`) all have numerators divisible by `p` satisfies
`p ^ 4 ∣ num(H_k)`. This is the open conjecture of the entry restricted to the `k` that pass the
prefix chain; it is not vacuous, since every `k < p` passes (for instance `k = p - 1`, where
Wolstenholme's theorem gives `v_p(H_{p-1}) ≥ 2`). It is believed for the reasons recorded in
the entry and its references (Boyd, Experimental Math. 3 (1994); Eswarathasan and Levine,
Discrete Math. 91 (1991)): each further power of `p` needs a new divisibility coincidence along
the prefix chain; Eswarathasan and Levine conjectured that every `J_p` is finite, Boyd computed
`J_p` for many small primes (`|J_7| = 13`, `|J_11| = 638`), and `J_p` has density zero (Sanna;
Wu and Chen). Valuation `3` does occur (`p = 11`, `k = 848`, found by Boyd), valuation `4` is not
known; already for `k = p - 1` it would need `p ^ 4 ∣ num(H_{p-1})`, while only two primes with
`p ^ 3 ∣ num(H_{p-1})` are known (the Wolstenholme primes `16843` and `2124679`). For `p = 7`,
`J_7 = {6, 42, 48, 295, 299, 337, 341, 2096, 2390, 14675, 16731, 16735, 102728}` (rechecked
outside Lean by a `7`-adic walk of the same tree); its children reach `k ≈ 7.2 · 10^5`, too far
for kernel evaluation of `H_k` here.
-/

namespace OMA.R_oeis_a268112_R1

open OMA.S_oeis_a268112

/-- Digit recursion: if `p` divides the numerator of `H_k`, then `p` divides the numerator of
`H_⌊k/p⌋`. -/
def H1 : Prop :=
  ∀ p k : ℕ, p.Prime → (p : ℤ) ∣ (H k).num → (p : ℤ) ∣ (H (k / p)).num

/-- The open part: for primes `p ≥ 7`, if every proper base-`p` prefix `⌊k/p^j⌋ ≥ 1` of `k`
has a harmonic numerator divisible by `p`, then `p ^ 4` does not divide the numerator of
`H_k`. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 7 ≤ p → 1 ≤ k →
    (∀ j : ℕ, 1 ≤ j → 1 ≤ k / p ^ j → (p : ℤ) ∣ (H (k / p ^ j)).num) →
    ¬ ((p : ℤ) ^ 4 ∣ (H k).num)

-- The tree walk over the base-`p` digits, the three small primes, then `main`.

/-- Walking the base-`p` tree: if a finite set `J` contains every `k ≥ 1` with
`p ∣ num(H_k)` whose parent `⌊k/p⌋` is `0` or in `J`, then it contains all such `k`. -/
theorem tree (h1 : H1) (p : ℕ) (hp : p.Prime) (J : Finset ℕ)
    (hJ : ∀ k : ℕ, 1 ≤ k → (k / p = 0 ∨ k / p ∈ J) → (p : ℤ) ∣ (H k).num → k ∈ J) :
    ∀ k : ℕ, 1 ≤ k → (p : ℤ) ∣ (H k).num → k ∈ J := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hd
    apply hJ k hk _ hd
    by_cases hm : k / p = 0
    · exact Or.inl hm
    · right
      have hp2 : 2 ≤ p := hp.two_le
      have hlt : k / p < k := Nat.div_lt_self (by omega) (by omega)
      have hm1 : 1 ≤ k / p := Nat.pos_of_ne_zero hm
      exact ih (k / p) hlt hm1 (h1 p k hp hd)

/-- `p = 2`: no harmonic numerator `num(H_k)`, `k ≥ 1`, is even. -/
theorem two_not_dvd (h1 : H1) : ∀ k : ℕ, 1 ≤ k → ¬ ((2 : ℤ) ∣ (H k).num) := by
  intro k hk hd
  have hmem := tree h1 2 Nat.prime_two ∅ (by
    intro k hk h hd
    have hk2 : k < 2 := by
      rcases h with h | h
      · omega
      · simp at h
    interval_cases k
    revert hd
    decide +kernel) k hk hd
  simp at hmem

set_option maxRecDepth 100000 in
/-- `p = 3`: `J_3 = {2, 7, 22}`. -/
theorem three_tree (h1 : H1) :
    ∀ k : ℕ, 1 ≤ k → (3 : ℤ) ∣ (H k).num → k ∈ ({2, 7, 22} : Finset ℕ) := by
  apply tree h1 3 Nat.prime_three
  intro k hk h hd
  have hk69 : k < 69 := by
    rcases h with h | h
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
  interval_cases k <;> revert h hd <;> decide +kernel

set_option maxRecDepth 100000 in
/-- `p = 5`: `J_5 = {4, 20, 24}`. -/
theorem five_tree (h1 : H1) :
    ∀ k : ℕ, 1 ≤ k → (5 : ℤ) ∣ (H k).num → k ∈ ({4, 20, 24} : Finset ℕ) := by
  apply tree h1 5 (by norm_num)
  intro k hk h hd
  have hk125 : k < 125 := by
    rcases h with h | h
    · omega
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
  interval_cases k <;> revert h hd <;> decide +kernel

/-- If `p` divides `num(H_k)`, it divides the numerator of `H` at every base-`p` prefix. -/
theorem prefix_chain (h1 : H1) (p k : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ (H k).num) :
    ∀ j : ℕ, (p : ℤ) ∣ (H (k / p ^ j)).num := by
  intro j
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    have he : k / p ^ (j + 1) = k / p ^ j / p := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [he]
    exact h1 p (k / p ^ j) hp ih

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268112.main := by
  intro h1 h2 k p hk hp hd
  have hd1 : (p : ℤ) ∣ (H k).num := dvd_trans (dvd_pow_self (p : ℤ) (by norm_num)) hd
  have hp2 : 2 ≤ p := hp.two_le
  have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ 7 ≤ p := by
    rcases Nat.lt_or_ge p 7 with h7 | h7
    · interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hp (by norm_num)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact absurd hp (by norm_num)
    · exact Or.inr (Or.inr (Or.inr h7))
  rcases hcases with rfl | rfl | rfl | h7
  · exact two_not_dvd h1 k hk (by exact_mod_cast hd1)
  · have hmem := three_tree h1 k hk (by exact_mod_cast hd1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> revert hd <;> decide +kernel
  · have hmem := five_tree h1 k hk (by exact_mod_cast hd1)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> revert hd <;> decide +kernel
  · exact h2 p k hp h7 hk (fun j _ _ => prefix_chain h1 p k hp hd1 j) hd

end OMA.R_oeis_a268112_R1
