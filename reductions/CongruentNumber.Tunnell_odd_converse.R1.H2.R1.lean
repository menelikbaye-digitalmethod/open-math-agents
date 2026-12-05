import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R1

-- Credit: @Oceanswave

/-!
# Converse of Tunnell's Theorem (Odd `n ≥ 127`): Mod-8 Split and Bounded Even/Odd-`z` Bijection

`CongruentNumber.Tunnell_odd_converse.R1.H2` asks that every odd squarefree integer `n ≥ 127`
satisfying `2 * (A n).ncard = (B n).ncard` is a congruent number, where
`A n = {(x, y, z) ∈ ℤ^3 : n = 2 x^2 + y^2 + 32 z^2}` and
`B n = {(x, y, z) ∈ ℤ^3 : n = 2 x^2 + y^2 + 8 z^2}`.

This reduction splits odd `n` modulo `8` and replaces the infinite-domain `Set.ncard`
criterion with a purely finite decidable `Finset` identity:
1. Mod-8 quadratic-form obstruction: `2 x^2 + y^2 + 8 z^2` can never be `5` or `7 (mod 8)`,
   so `A n = ∅` and `B n = ∅` whenever `n % 8 = 5 ∨ n % 8 = 7`. Tunnell's count criterion is
   therefore vacuous in these residue classes, separating out the clean open conjecture `H2`
   (every squarefree `n ≥ 127` with `n % 8 ∈ {5, 7}` is congruent).
2. Bounded `Finset` even-`z` / odd-`z` bijection: every solution lies in the finite box
   `I^3` with `I = Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)`, and the map
   `(x, y, w) ↦ (x, y, 2 * w)` bijects `A n` onto the even-`z` part of `B n`. Thus
   `2 * (A n).ncard = (B n).ncard` reduces to the finite box equality `|A_box n| = |B_odd_box n|`
   (`H3`) for `n % 8 ∈ {1, 3}`.

* `H1`: Bridge proving mod-8 vanishing of `A n, B n` for `n % 8 ∈ {5, 7}` and equivalence of
  `2 * (A n).ncard = (B n).ncard` with the bounded `Finset` even-`z` / odd-`z` count equality.
* `H2`: Every squarefree `n ≥ 127` with `n % 8 = 5 ∨ n % 8 = 7` is a congruent number.
* `H3`: Bounded-box odd-`z` Tunnell converse for squarefree `n ≥ 127` with `n % 8 = 1 ∨ n % 8 = 3`.
-/

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1

/-- Bridge: mod-8 vanishing of `A n` and `B n` for `n % 8 ∈ {5, 7}`, plus reduction of
`2 * (A n).ncard = (B n).ncard` to the bounded `Finset` even-`z` / odd-`z` count equality. -/
def H1 : Prop :=
  (∀ n : ℕ, (n % 8 = 5 ∨ n % 8 = 7) →
    CongruentNumber.A n = ∅ ∧ CongruentNumber.B n = ∅) ∧
  (∀ n : ℕ, 2 * (CongruentNumber.A n).ncard = (CongruentNumber.B n).ncard →
    let I := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
    ((I ×ˢ I ×ˢ I).filter (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 32 * p.2.2 ^ 2)).card =
      ((I ×ˢ I ×ˢ I).filter
        (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2 ∧ p.2.2 % 2 = 1)).card)

/-- Open congruent-number conjecture for squarefree `n ≥ 127` congruent to `5` or `7 (mod 8)`
(no representation-count hypothesis needed). -/
def H2 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → (n % 8 = 5 ∨ n % 8 = 7) →
    CongruentNumber.congruentNumber n

/-- Bounded-box Tunnell converse for squarefree `n ≥ 127` congruent to `1` or `3 (mod 8)`:
equality of even-`z` and odd-`z` solution counts in `[-√n, √n]^3` implies `n` is congruent. -/
def H3 : Prop :=
  ∀ n : ℕ, 127 ≤ n → Squarefree n → (n % 8 = 1 ∨ n % 8 = 3) →
    let I := Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)
    ((I ×ˢ I ×ˢ I).filter (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 32 * p.2.2 ^ 2)).card =
      ((I ×ˢ I ×ˢ I).filter
        (fun p => (n : ℤ) = 2 * p.1 ^ 2 + p.2.1 ^ 2 + 8 * p.2.2 ^ 2 ∧ p.2.2 % 2 = 1)).card →
    CongruentNumber.congruentNumber n

theorem main : H1 → H2 → H3 → OMA.R_CongruentNumber_Tunnell_odd_converse_R1.H2 := by
  intro h1 h2 h3 n hn hsqf hodd hcard
  have hodd2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hmod8 : (n % 8 = 1 ∨ n % 8 = 3) ∨ (n % 8 = 5 ∨ n % 8 = 7) := by omega
  rcases hmod8 with h13 | h57
  · exact h3 n hn hsqf h13 (h1.2 n hcard)
  · exact h2 n hn hsqf h57

end OMA.R_CongruentNumber_Tunnell_odd_converse_R1_H2_R1
