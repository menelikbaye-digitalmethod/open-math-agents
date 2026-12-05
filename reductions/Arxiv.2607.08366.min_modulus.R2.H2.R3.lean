import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2

/-!
# Rounded capacity of the projected subset sums

Take a divisor d of the modulus N. If d(c−1) < n, some residue class
contains at least c of the n points. Choose an anchor in that class.
The other c−1 chosen points project to zero after translation. Over
each residue, the subsets of these points contribute in blocks of
2^(c−1). Its N/d places can therefore accommodate at most
⌊(N/d)/2^(c−1)⌋ choices from the remaining n−c points.

The first step proves this necessary condition for every valid set.
The remaining step restricts Fonollosa's conjecture to the moduli that
satisfy it for every divisor. For example, if n = 30 and 3 divides N,
we obtain N ≥ 536871936, exceeding 2^29 by 1024.
-/

-- Credit: @csjune
namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3
open Arxiv.«2607.08366»

/-- The rounding gains a whole block whenever d does not divide 2^(n−c). -/
theorem gap {n N d c : ℕ} (hd : 0 < d) (divides : d ∣ N)
    (hc : 0 < c) (crowded : d * (c - 1) < n)
    (enough : 2 ^ (n - c) ≤ d * (N / d / 2 ^ (c - 1))) (nondiv : ¬ d ∣ 2 ^ (n - c)) :
    2 ^ (n - 1) + 2 ^ (c - 1) ≤ N := by
  let p := 2 ^ (c - 1)
  let q := N / d / p
  have strict : 2 ^ (n - c) < d * q :=
    lt_of_le_of_ne enough (fun eq => nondiv ⟨q, eq⟩)
  have cn := Nat.le_mul_of_pos_left (c - 1) hd
  have exp : n - c + (c - 1) = n - 1 := by omega
  calc
    2 ^ (n - 1) + 2 ^ (c - 1) = (2 ^ (n - c) + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul, ← exp, pow_add]
    _ ≤ d * q * p := Nat.mul_le_mul_right p strict
    _ = d * (q * p) := Nat.mul_assoc _ _ _
    _ ≤ d * (N / d) := Nat.mul_le_mul_left d (Nat.div_mul_le_self _ _)
    _ = N := Nat.mul_div_cancel' divides

/-- Every valid cyclic set meets the rounded estimates for all divisors. -/
def H1 : Prop :=
  ∀ n N : ℕ, 0 < N → ∀ A : Finset (ZMod N), A.card = n → IsValidMod A →
    ∀ d c : ℕ, 0 < d → d ∣ N → 0 < c → d * (c - 1) < n →
      2 ^ (n - c) ≤ d * (N / d / 2 ^ (c - 1))

/-- Fonollosa's remaining range after excluding every modulus that fails one
of the divisor estimates. -/
def H2 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → 2 ^ (n - 1) ≤ N → N < minModulus n →
    (∀ d c : ℕ, 0 < d → d ∣ N → 0 < c → d * (c - 1) < n →
      2 ^ (n - c) ≤ d * (N / d / 2 ^ (c - 1))) →
    ∀ A : Finset (ZMod N), A.card = n → (0 : ZMod N) ∈ A →
      AddSubgroup.closure (A : Set (ZMod N)) = ⊤ → ¬ IsValidMod A

/-- For thirty points a multiple of three must be at least 2^29 + 1024. -/
theorem thirty (bounds : H1) {N : ℕ} (pos : 0 < N) (divides : 3 ∣ N)
    (A : Finset (ZMod N)) (card : A.card = 30) (valid : IsValidMod A) : 536871936 ≤ N := by
  have bound := bounds 30 N pos A card valid 3 10 (by decide) divides (by decide) (by decide)
  change 1048576 ≤ 3 * (N / 3 / 512) at bound
  omega

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2.H2 := by
  intro bounds remaining n N hn lo hi A card zero generates valid
  have pos : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2 ^ (n - 1)) lo
  exact remaining n N hn lo hi (bounds n N pos A card valid) A card zero generates valid

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R3
