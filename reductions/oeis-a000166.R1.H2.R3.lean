import OMAReductions.R_oeis_a000166_R1
import Mathlib

/-!
# Step `R1.H2` of problem `oeis-a000166`, refined by the rivet battery

`R1.H2` asks that no even `n > 10000` whose `n - 3, n - 5, n - 7` pass the three
modular tests is a square derangement.  The structural step `R1.H2.R1.H1` supplies
`n - 1 = u v^2`, `a = u v w` and `D (n-1) + D (n-2) = u w^2` together with the tests
at `n - 5` and `n - 7`, the `103`-adic condition and the two `11`-adic classes.
Its `n - 3` clause (`d | n - 3 -> d % 8 = 1 or 3`) is the first rung of a general
*battery*: for every odd `r` and every `d` dividing `n - r`, the number `-D r` must be a
quadratic-residue-compatible modulus, so the Jacobi symbol `(-D r | d)` is never `-1`.
`H2` isolates that battery (it is proved in `proofs/oeis-a000166.R1.H2.R3.H2.lean`, using
only the signed period of the derangement numbers), and `H3`, `H4` receive it as an extra
hypothesis.  The `n - 3` clause is recovered from the `r = 3` rung (`D 3 = 2`, `chi_8'`).
-/

namespace OMA.R_oeis_a000166_R1_H2_R3

/-- The structural step of `R1.H2.R1`, with the `n - 3` residue clause removed. -/
def H1 : Prop := ∀ n a : ℕ, 10000 < n → Even n → numDerangements n = a ^ 2 →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) ∧
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) ∧
  (n%103=7 → n%8=4 ∧ n%10609=4642) ∧
  (11 ∣ a → n%121 ∈ ({31,38}:Finset ℕ)) ∧
  (¬11 ∣ a → n%11 ∈ ({3,6,8,10}:Finset ℕ)) ∧
  ∃ u v w : ℕ, Squarefree u ∧ n-1=u*v^2 ∧ a=u*v*w ∧
    numDerangements (n-2)+numDerangements (n-1)=u*w^2 ∧
    (11 ∣ a ↔ 11 ∣ w) ∧ (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)])

/-- The rivet battery at every odd `r` with `2 r < n`: since `D n = a^2` is
`-D r` modulo `n - r`, the Jacobi symbol `(-D r | d)` is a square symbol for every
`d` dividing `n - r`, hence never `-1`. -/
def H2 : Prop := ∀ n a : ℕ, 10000 < n → Even n → numDerangements n = a ^ 2 →
  ∀ r : ℕ, Odd r → 2 * r < n → ∀ d : ℕ, d ∣ n - r →
    jacobiSym (-(numDerangements r : ℤ)) d ≠ -1

/-- The cofactor cannot have its prescribed squarefree part on the unramified
classes, with the rivet battery added to its hypotheses. -/
def H3 : Prop := ∀ n u v w : ℕ,
  10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) →
  (∀ p : ℕ, p ≤ 71 → p.Prime →
    p ∣ numDerangements (n % p) → p^2 ∣ numDerangements (n % p^2)) →
  (∀ p : ℕ, (p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29) →
    p ∣ n-1 → p^2 ∣ n-1) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) →
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) →
  (n%103=7 → n%8=4 ∧ n%10609=4642) →
  Squarefree u → n-1=u*v^2 → (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) →
  (∀ r : ℕ, Odd r → 2 * r < n → ∀ d : ℕ, d ∣ n - r →
      jacobiSym (-(numDerangements r : ℤ)) d ≠ -1) →
  n%11 ∈ ({3,6,8,10}:Finset ℕ) → ¬11 ∣ w → 1<u*v*w →
  numDerangements (n-2)+numDerangements (n-1) ≠ u*w^2

/-- On the two lifted classes the complementary factor must contain `121`. -/
def H4 : Prop := ∀ n u v w : ℕ,
  10000 < n → Even n → (n % 8 = 4 ∨ n % 8 = 6) →
  (∀ p : ℕ, p ≤ 71 → p.Prime →
    p ∣ numDerangements (n % p) → p^2 ∣ numDerangements (n % p^2)) →
  (∀ p : ℕ, (p=2 ∨ p=5 ∨ p=7 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29) →
    p ∣ n-1 → p^2 ∣ n-1) →
  (∀ d : ℕ, d ∣ n-3 → d%8=1 ∨ d%8=3) →
  (∀ d : ℕ, d ∣ n-5 → d%11 ∈ ({0,1,3,4,5,9}:Finset ℕ)) →
  (∀ d : ℕ, d ∣ n-7 → (if d%8=1 ∨ d%8=7 then (1:ℤ) else -1) * jacobiSym (d:ℤ) 103 ≠ -1) →
  (n%103=7 → n%8=4 ∧ n%10609=4642) →
  Squarefree u → n-1=u*v^2 → (∀ p : ℕ, p.Prime → p ∣ u →
      ((-1:ℤ)^(p-1) * numDerangements (p-1)) ≡ 1 [ZMOD (p:ℤ)]) →
  (∀ r : ℕ, Odd r → 2 * r < n → ∀ d : ℕ, d ∣ n - r →
      jacobiSym (-(numDerangements r : ℤ)) d ≠ -1) →
  n%121 ∈ ({31,38}:Finset ℕ) → 1<u*v*(11*w) →
  numDerangements (n-2)+numDerangements (n-1) ≠ 121*u*w^2

/-- The `r = 3` rivet in residue form: an odd modulus whose Jacobi symbol against
`-2` is not `-1` is `1` or `3` modulo eight. -/
theorem three_of_rivet {d : ℕ} (hd : Odd d)
    (hj : jacobiSym (-(numDerangements 3 : ℤ)) d ≠ -1) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  have hD3 : numDerangements 3 = 2 := by decide
  rw [hD3] at hj
  norm_num at hj
  rw [jacobiSym.at_neg_two hd, ZMod.χ₈'_nat_eq_if_mod_eight] at hj
  have hd2 : ¬ d % 2 = 0 := by
    have := Nat.odd_iff.mp hd
    omega
  rw [if_neg hd2] at hj
  by_cases h1 : d % 8 = 1
  · exact Or.inl h1
  by_cases h3 : d % 8 = 3
  · exact Or.inr h3
  · exact absurd (if_neg (by rintro (h | h); exact h1 h; exact h3 h)) hj

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000166_R1.H2 := by
  intro structural rivets unramified ramified n a hn he h8 ha bits small henine
  obtain ⟨five, seven, at103, at121, at11, u, v, w, sf, shape, root, co, branch, linear⟩ :=
    structural n a hn he henine
  have three : ∀ d : ℕ, d ∣ n - 3 → d%8 = 1 ∨ d%8 = 3 := by
    intro d hd
    have h3odd : Odd (n - 3) := by
      obtain ⟨j, hj⟩ := he
      exact ⟨j - 2, by omega⟩
    exact three_of_rivet (h3odd.of_dvd_nat hd)
      (rivets n a hn he henine 3 (by decide) (by omega) d hd)
  have hbattery : ∀ r : ℕ, Odd r → 2 * r < n → ∀ d : ℕ, d ∣ n - r →
      jacobiSym (-(numDerangements r : ℤ)) d ≠ -1 :=
    fun r hr hrn => rivets n a hn he henine r hr hrn
  by_cases div : 11 ∣ a
  · obtain ⟨t, ht⟩ := branch.mp div
    exact ramified n u v t hn he h8 bits small three five seven at103 sf shape linear hbattery
      (at121 div) (by rw [← ht, ← root]; exact ha) (by rw [co, ht]; ring)
  · exact unramified n u v w hn he h8 bits small three five seven at103 sf shape linear hbattery
      (at11 div) (fun h => div (branch.mpr h)) (by rw [← root]; exact ha) co

end OMA.R_oeis_a000166_R1_H2_R3
