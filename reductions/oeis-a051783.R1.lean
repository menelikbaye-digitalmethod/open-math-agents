import OMAStatements.S_oeis_a051783

/-!
# Reduction R1 for oeis-a051783

Prime direction (proved here): `n k = 3 ^ k + 2` is `3` or `5` modulo `8`, so `2` is a
quadratic non-residue modulo a prime `n k` (second supplement), and Euler's criterion gives
`2 ^ ((n k - 1) / 2) ≡ -1 ≡ n k - 1 [MOD n k]`.
The converse (no Euler pseudoprimes to base `2` of the form `3 ^ k + 2`) is split by the
parity of `k`, that is by `n k ≡ 3` or `n k ≡ 5 [MOD 8]`.
-/

namespace OMA.R_oeis_a051783_R1

open OMA.S_oeis_a051783

/-- Converse for even `k` (`n k ≡ 3 [MOD 8]`). -/
def H1 : Prop :=
  ∀ k : ℕ, Even k → 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

/-- Converse for odd `k` (`n k ≡ 5 [MOD 8]`). -/
def H2 : Prop :=
  ∀ k : ℕ, Odd k → 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] → Nat.Prime (n k)

theorem n_mod (k : ℕ) : n k % 8 = 3 ∨ n k % 8 = 5 := by
  unfold n
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h : 9 ^ j % 8 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [← two_mul, pow_mul]
    norm_num
    omega
  · have h : 9 ^ j % 8 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [pow_succ, pow_mul]
    norm_num
    omega

theorem euler_two (k : ℕ) (hp : (n k).Prime) : 2 ^ ((n k - 1) / 2) ≡ n k - 1 [MOD n k] := by
  have hmod := n_mod k
  set N := n k with hN
  have : Fact N.Prime := ⟨hp⟩
  have hN3 : 3 ≤ N := by have := hp.two_le; omega
  have h2 : N ≠ 2 := by omega
  have hns : ¬ IsSquare (2 : ZMod N) := by
    rw [ZMod.exists_sq_eq_two_iff h2]
    omega
  have h20 : (2 : ZMod N) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod N) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have hm1 : (2 : ZMod N) ^ (N / 2) = -1 :=
    (ZMod.pow_div_two_eq_neg_one_or_one N h20).resolve_left
      (fun h => hns ((ZMod.euler_criterion N h20).mpr h))
  rw [← ZMod.natCast_eq_natCast_iff]
  have he : (N - 1) / 2 = N / 2 := by omega
  rw [he, Nat.cast_sub (by omega), ZMod.natCast_self]
  push_cast
  rw [hm1]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a051783.main := by
  intro h1 h2 k
  constructor
  · exact euler_two k
  · intro hc
    rcases Nat.even_or_odd k with he | ho
    · exact h1 k he hc
    · exact h2 k ho hc

end OMA.R_oeis_a051783_R1
