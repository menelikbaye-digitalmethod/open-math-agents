import FormalConjectures.Arxiv.«1104.1579».CunninghamChain
import Mathlib.FieldTheory.Finite.Basic

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R2
-- Credit: @perturbedmuffin

/-!
# Exact chains from prime tuples at Fermat moduli

For L = 2^r and M = 2^L+1, start the first-kind recurrence at M(t+1)-2.
Its term at index L is a proper multiple of M as soon as t>0. Prime
prefixes for arbitrarily large r therefore give arbitrarily large suffix
starts of every fixed exact length. The local tests for primes not
dividing M follow from Fermat's little theorem. The second hypothesis
isolates the order-of-two calculation at the prime factors of M.
-/

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2

open CunninghamChain

/-- The locally admissible Fermat-modulus tuples have a positive prime-producing parameter. -/
def H1 : Prop :=
  ∀ R : ℕ, ∃ r ≥ R,
    (∀ q : ℕ, q.Prime → ∃ t : ℕ, ∀ i < 2^r,
      ¬ q ∣ firstKindTerm ((2^(2^r) + 1) * (t+1) - 2) i) →
    ∃ t : ℕ, 0 < t ∧ ∀ i < 2^r,
      (firstKindTerm ((2^(2^r) + 1) * (t+1) - 2) i).Prime

/-- A prime factor of a Fermat modulus avoids every earlier power plus one. -/
def H2 : Prop :=
  ∀ r q : ℕ, q.Prime → q ∣ 2^(2^r) + 1 →
    ∀ i < 2^r, ¬ q ∣ (2^i + 1)

theorem firstKindTerm_add_one (p n : ℕ) : firstKindTerm p n + 1 = 2 ^ n * (p + 1) := by
  induction n with
  | zero => simp [firstKindTerm]
  | succ n ih =>
    rw [firstKindTerm, pow_succ]
    calc
      2 * firstKindTerm p n + 1 + 1 = 2 * (firstKindTerm p n + 1) := by ring
      _ = _ := by rw [ih]; ring

theorem firstKindTerm_shift (p a b : ℕ) :
    firstKindTerm (firstKindTerm p a) b = firstKindTerm p (a + b) := by
  apply Nat.add_right_cancel (m := 1)
  rw [firstKindTerm_add_one, firstKindTerm_add_one, firstKindTerm_add_one, pow_add]
  ring

theorem firstKindTerm_add_one_progression (M t i : ℕ) (hM : 2 ≤ M) :
    firstKindTerm (M * (t + 1) - 2) i + 1 = 2 ^ i * (M * (t + 1) - 1) := by
  have hbound : 2 ≤ M * (t + 1) := hM.trans (Nat.le_mul_of_pos_right M (by omega))
  rw [firstKindTerm_add_one, show M * (t + 1) - 2 + 1 = M * (t + 1) - 1 by omega]

theorem firstKindTerm_fermat_endpoint (k t : ℕ) :
    firstKindTerm ((2 ^ k + 1) * (t + 1) - 2) k =
      (2 ^ k + 1) * (2 ^ k * (t + 1) - 1) := by
  have hkpos : 0 < (2 : ℕ) ^ k := by positivity
  have hbound : 2 ^ k + 1 ≤ (2 ^ k + 1) * (2 ^ k * (t + 1)) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos hkpos (by omega))
  have hswap : 2 ^ k * ((2 ^ k + 1) * (t + 1)) = (2 ^ k + 1) * (2 ^ k * (t + 1)) := by
    ring
  have h := firstKindTerm_add_one_progression (2 ^ k + 1) t k (by omega)
  rw [Nat.mul_sub_left_distrib, Nat.mul_one, hswap] at h
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

theorem firstKindTerm_fermat_endpoint_not_prime (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    ¬ (firstKindTerm ((2 ^ k + 1) * (t + 1) - 2) k).Prime := by
  have hkpow : 2 ≤ (2 : ℕ) ^ k := Nat.le_self_pow (by omega) 2
  have hprod : 2 * (t + 1) ≤ 2 ^ k * (t + 1) := Nat.mul_le_mul_right _ hkpow
  rw [firstKindTerm_fermat_endpoint]
  exact Nat.not_prime_mul (by omega) (by omega)


theorem fermat_tuple_admissible (h2 : H2) (r q : ℕ) (hq : q.Prime) :
    ∃ t : ℕ, ∀ i < 2^r, ¬ q ∣ firstKindTerm ((2^(2^r) + 1) * (t+1) - 2) i := by
  let L : ℕ := 2^r
  let M := 2^L + 1
  have hM : 2 ≤ M := by
    have : 0 < (2 : ℕ)^L := by positivity
    dsimp [M]
    omega
  change ∃ t : ℕ, ∀ i < L, ¬ q ∣ firstKindTerm (M*(t+1)-2) i
  by_cases hqM : q ∣ M
  · refine ⟨0, ?_⟩
    intro i hi hf
    let F := firstKindTerm (M*(0+1)-2) i
    have hplus : F + 1 = 2^i * (M-1) := by
      simpa only [F, Nat.zero_add, Nat.mul_one] using firstKindTerm_add_one_progression M 0 i hM
    have heq : F + (2^i+1) = 2^i*M := by
      calc
        F + (2^i+1) = (F+1) + 2^i := by omega
        _ = 2^i*(M-1) + 2^i := by rw [hplus]
        _ = 2^i*M := by rw [← Nat.mul_succ, show (M-1).succ = M by omega]
    have hd : q ∣ F + (2^i+1) := by
      rw [heq]
      exact dvd_mul_of_dvd_right hqM _
    exact h2 r q hq hqM i hi ((Nat.dvd_add_iff_right hf).mpr hd)
  · let t := M^(q-2)-1
    have hpow : 0 < M^(q-2) := by positivity
    have ht : t+1 = M^(q-2) := by dsimp [t]; omega
    have hMq : M.Coprime q := (hq.coprime_iff_not_dvd.mpr hqM).symm
    have hmult : M*(t+1) ≡ 1 [MOD q] := by
      rw [ht, ← pow_succ', show q-2+1 = q-1 by have := hq.two_le; omega]
      exact Nat.ModEq.pow_card_sub_one_eq_one hq hMq
    have hl : 1 ≤ M*(t+1) := (show 1 ≤ M by omega).trans (Nat.le_mul_of_pos_right M (by omega))
    have hzero : M*(t+1)-1 ≡ 0 [MOD q] := by
      apply Nat.ModEq.add_right_cancel' 1
      simpa only [Nat.sub_add_cancel hl, zero_add] using hmult
    refine ⟨t, ?_⟩
    intro i _ hf
    have hplus : firstKindTerm (M*(t+1)-2) i + 1 ≡ 0 [MOD q] := by
      rw [firstKindTerm_add_one_progression M t i hM]
      simpa only [mul_zero] using hzero.mul_left (2^i)
    have hd := Nat.modEq_zero_iff_dvd.mp hplus
    exact hq.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hf).mpr hd))

theorem firstKindTerm_index_le (p i : ℕ) : i ≤ firstKindTerm p i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i hi =>
    change i+1 ≤ 2*firstKindTerm p i+1
    omega

theorem main : H1 → H2 → type_of% @CunninghamChain.infinitely_many_firstKind_chains := by
  intro h1 h2 k hk
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨r, hr, hpattern⟩ := h1 (B+k+1)
  let L : ℕ := 2^r
  have hL : B+k < L := by
    have ht : r < 2^r := Nat.lt_two_pow_self
    dsimp [L]
    omega
  obtain ⟨t, ht, hprime⟩ := hpattern (fermat_tuple_admissible h2 r)
  let p := (2^L + 1) * (t+1) - 2
  let q := firstKindTerm p (L-k)
  have hcomp : ¬ (firstKindTerm p L).Prime :=
    firstKindTerm_fermat_endpoint_not_prime L t (by omega) ht
  refine ⟨q, ⟨hk, ?_, ?_⟩, ?_⟩
  · intro i hi
    rw [show q = firstKindTerm p (L-k) by rfl, firstKindTerm_shift]
    exact hprime _ (by omega : L-k+i < L)
  · rw [show q = firstKindTerm p (L-k) by rfl, firstKindTerm_shift]
    simpa only [Nat.sub_add_cancel (by omega : k ≤ L)] using hcomp
  · have hq : L-k ≤ q := firstKindTerm_index_le p (L-k)
    omega

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R2
