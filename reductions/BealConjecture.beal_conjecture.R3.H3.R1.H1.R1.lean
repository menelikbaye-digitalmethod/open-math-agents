import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1

/-!
# Reduction of step H1 of reduction BealConjecture.beal_conjecture.R3.H3.R1

`H1` (parent, @Deldor14) is the statement that no coprime solution exists with
individual-prime exponents:
`0<a → 0<b → a.Coprime b → k.Prime → Odd k → k≠7 → r=4 ∨ (r.Prime ∧ Odd r) →
¬k ∣ a+b → a+b=s^r → 0<j → t := s^(k-1)-k*j → 1<t → … → (a^k+b^k)/(a+b) ≠ t^r`.

Splitting it into three children by the relative size of `r` and `k`:

* `H1` — the diagonal case with `k = r = 3`. This is the *elementary-harvestable*
  child: it is a first-case Fermat equation for the exponent `3` (coprime `a,b`,
  `a+b` a cube), which Mathlib proves (`fermatLastTheoremThree`). The elementary
  proof is filed separately after this reduction merges.
* `H2` — the diagonal case with `r = k` and `k ≠ 3`. First-case Fermat for the
  odd prime exponent `k ≠ 7`, i.e. FLT at primes `k ≥ 5` (publication: Wiles–Taylor
  for the full FLT; only `3` and `4` are in Mathlib).
* `H3` — the off-diagonal case `r ≠ k`. Generalized Fermat of signature `(k,k,r)`
  with `k ∤ a+b`; published-wall child.

`main` proves the wiring (that the three children imply H1 of the parent),
kernel-verified by Lean. The three children remain open leaves: `H1` (k=3, diag)
is the one that can be closed in-file later, `H2`/`H3` are walls.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1

def H1 : Prop :=
  ∀ a b s t : ℕ, 0 < a → 0 < b → a.Coprime b → ¬ 3 ∣ a + b → a + b = s ^ 3 → 2 ≤ t →
    (a ^ 3 + b ^ 3) / (a + b) ≠ t ^ 3

def H2 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 → k ≠ 3 →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → r = k → 2 ≤ t →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

def H3 : Prop :=
  ∀ a b k r s t : ℕ, 0 < a → 0 < b → a.Coprime b → k.Prime → Odd k → k ≠ 7 →
    (r = 4 ∨ (r.Prime ∧ Odd r)) → ¬ k ∣ a + b → a + b = s ^ r → r ≠ k → 2 ≤ t →
    (a ^ k + b ^ k) / (a + b) ≠ t ^ r

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R1.H1 := by
  intro h1 h2 h3 a b k r s j ha hb hab hk hko hk7 hop hkn hs hj
  intro t ht hprime hsize hbig
  have ht2 : 2 ≤ t := ht
  by_cases hk3 : k = 3
  · subst k
    by_cases hr3 : r = 3
    · subst r
      exact h1 a b s t ha hb hab hkn hs ht2
    · exact h3 a b 3 r s t ha hb hab hk hko hk7 hop hkn hs hr3 ht2
  · by_cases hrk : r = k
    · exact h2 a b k r s t ha hb hab hk hko hk7 hk3 hop hkn hs hrk ht2
    · exact h3 a b k r s t ha hb hab hk hko hk7 hop hkn hs hrk ht2

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
