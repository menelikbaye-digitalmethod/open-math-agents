import FormalConjectures.OEIS.«182126»

-- Credit: @perturbedmuffin

/-!
For successive gaps g and h ending at r, the residue equals h(g+h)
when this product is less than r. Separate a pointwise bound for h²
from a bound for the joint size gh of the adjacent gaps.
-/

namespace OMA.R_OeisA182126_conjecture2_R2

/-- The finite inequality through the same upper prime as the first reduction. -/
def H1 : Prop :=
  ∀ k : ℕ, 60 < k → Nat.nth Nat.Prime (k + 2) ≤ 10000 →
    (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime k) *
      (Nat.nth Nat.Prime (k + 2) - Nat.nth Nat.Prime (k + 1)) < Nat.nth Nat.Prime (k + 2)

/-- The squared last gap consumes at most three quarters of the upper prime. -/
def H2 : Prop := ∀ k : ℕ, 10000 < Nat.nth Nat.Prime (k + 2) →
  let q := Nat.nth Nat.Prime (k + 1)
  let r := Nat.nth Nat.Prime (k + 2)
  4 * (r - q) ^ 2 ≤ 3 * r

/-- An adjacent-gap estimate for the remaining quarter. -/
def H3 : Prop := ∀ k : ℕ, 10000 < Nat.nth Nat.Prime (k + 2) →
  let p := Nat.nth Nat.Prime k
  let q := Nat.nth Nat.Prime (k + 1)
  let r := Nat.nth Nat.Prime (k + 2)
  4 * (q - p) * (r - q) < r

/-- The modular identity used in the first reduction of this conjecture. -/
lemma mod_eq_gap_product {p q r : ℕ} (hp : p ≤ r) (hq : q ≤ r)
    (hlt : (r - p) * (r - q) < r) :
    (p * q) % r = (r - p) * (r - q) := by
  have hid : p * q + r * ((r - p) + (r - q)) = (r - p) * (r - q) + r * r := by
    zify [hp, hq]
    ring
  have m₁ : (p * q + r * ((r - p) + (r - q))) % r = (p * q) % r :=
    Nat.add_mul_mod_self_left _ _ _
  have m₂ : ((r - p) * (r - q) + r * r) % r = ((r - p) * (r - q)) % r :=
    Nat.add_mul_mod_self_left _ _ _
  rw [← m₁, hid, m₂, Nat.mod_eq_of_lt hlt]

theorem main : H1 → H2 → H3 → type_of% @OeisA182126.conjecture2 := by
  intro initial lastGap adjacent n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let p := Nat.nth Nat.Prime k
  let q := Nat.nth Nat.Prime (k + 1)
  let r := Nat.nth Nat.Prime (k + 2)
  have mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : p ≤ q := (mono (by omega : k < k + 1)).le
  have hqr : q ≤ r := (mono (by omega : k + 1 < k + 2)).le
  have hlt : (r - p) * (r - q) < r := by
    by_cases hsmall : r ≤ 10000
    · exact initial k (by omega) hsmall
    have hlarge : 10000 < r := by omega
    have hsquare : 4 * (r - q) ^ 2 ≤ 3 * r := lastGap k hlarge
    have hcross : 4 * (q - p) * (r - q) < r := adjacent k hlarge
    have hgap : r - p = (q - p) + (r - q) := by omega
    have hsum : 4 * ((r - p) * (r - q)) < 4 * r := calc
      _ = 4 * (r - q) ^ 2 + 4 * (q - p) * (r - q) := by rw [hgap]; ring
      _ < 3 * r + r := Nat.add_lt_add_of_le_of_lt hsquare hcross
      _ = 4 * r := by omega
    omega
  change OeisA182126.a (k + 1) = (r - p) * (r - q)
  have ha : OeisA182126.a (k + 1) = (p * q) % r := by
    unfold OeisA182126.a OeisA182126.prime
    simp [p, q, r]
  rw [ha]
  exact mod_eq_gap_product (hpq.trans hqr) hqr hlt

end OMA.R_OeisA182126_conjecture2_R2
