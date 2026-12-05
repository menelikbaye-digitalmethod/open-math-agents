import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2
import Mathlib

/-!
# Prime factors of the five-component with another odd prime in their successor

Write `e = 64k` for the exponent of five and `M = (1 + 5^e)/2`. If a prime
`p ∣ M` has no prime other than two or five dividing `p+1`, then
`p+1 = 2·5^w`. Indeed `5^k` has order 128 modulo `p`, so `p = 1 mod 128`.
This gives `5^w = 1 mod 64`, whence `16 ∣ w`. Raising `2·5^w = 1 mod p`
to the power `8k` now gives `p ∣ 2^(8k)-1`.

The unitary product identity makes `M` squarefree. Therefore all the primes
just described have product at most `2^(8k)-1`. The remaining primes have
product greater than `4^e`. Partition these by whether five divides `p+1`.
At least one of the two products exceeds `2^e`.

Credit goes to @adammcarter for the unitary balance, the square-divisor
obstruction, and the two-prime factorization lemma. The parent reduction
is due to @MBMMurad in PR #65203. The use of prime divisors of successors
follows S. W. Graham, *Unitary perfect numbers with squarefree odd part*.
-/

-- Credit: @UlteriorAI

namespace FiveShiftProduct

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup kill_sq)

theorem seed_residue {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + 5 ^ (64 * k)) : p % 128 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le hp2.symm⟩
  let x : ZMod p := 5 ^ k
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hd
  push_cast at hz
  have hx : x ^ 64 = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm k 64]
    linear_combination hz
  have hx0 : x ≠ 0 := by
    intro h
    simp [h] at hx
  have horder : orderOf x = 128 := by
    apply orderOf_eq_prime_pow (p := 2) (n := 6)
    · change x ^ 64 ≠ 1
      rw [hx]
      exact ZMod.neg_one_ne_one
    · change x ^ 128 = 1
      rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, hx]
      norm_num
  have hd128 := ZMod.orderOf_dvd_card_sub_one hx0
  rw [horder] at hd128
  have := hp.two_le
  omega

theorem smooth_dvd {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + 5 ^ (64 * k))
    (leaf : ¬ (((p + 1).primeFactors.erase 2).erase 5).Nonempty) :
    p ∣ 2 ^ (8 * k) - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h128 := seed_residue hp hp2 hd
  obtain ⟨v, w, hshape⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : p+1 ≠ 0)
    (z := 5) (fun q hq hq2 hqd => by
      by_contra hq5
      exact leaf ⟨q, Finset.mem_erase.mpr ⟨hq5, Finset.mem_erase.mpr
        ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, by omega⟩⟩⟩⟩)
  have hv : v = 1 := by
    rcases Nat.eq_zero_or_pos v with h | h
    · have odd := Nat.odd_iff.mp ((by decide : Odd (5 : ℕ)).pow (n := w))
      simp [h] at hshape
      omega
    · by_contra bad
      have four : 4 ∣ p + 1 := hshape ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 2 ≤ v)) _
      omega
  rw [hv, pow_one] at hshape
  have mod64 : 5 ^ w % 64 = 1 := by omega
  have ord : orderOf (5 : ZMod 64) = 16 :=
    orderOf_eq_prime_pow (p := 2) (n := 3) (by decide) (by decide)
  have cast64 : ((5 ^ w : ℕ) : ZMod 64) = ((1 : ℕ) : ZMod 64) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).2 mod64
  have dw : 16 ∣ w := by
    rw [← ord, orderOf_dvd_iff_pow_eq_one]
    simpa using cast64
  obtain ⟨j, rfl⟩ := dw
  have zseed := (ZMod.natCast_eq_zero_iff _ p).2 hd
  push_cast at zseed
  have mseed : (5 : ZMod p) ^ (64 * k) = -1 := by linear_combination zseed
  have one : (2 : ZMod p) * 5 ^ (16 * j) = 1 := by
    have z := congrArg (fun t : ℕ => (t : ZMod p)) hshape
    push_cast at z
    simpa [ZMod.natCast_self] using z.symm
  have big : ((5 : ZMod p) ^ (16 * j)) ^ (8 * k) = 1 := by
    rw [← pow_mul, show 16*j*(8*k) = (64*k)*(2*j) by ring, pow_mul, mseed,
      pow_mul]
    norm_num
  have ztwo := congrArg (fun t : ZMod p => t ^ (8 * k)) one
  simp only [mul_pow, big, mul_one, one_pow] at ztwo
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  rw [Nat.cast_sub (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^(8*k)))]
  push_cast
  rw [ztwo, sub_self]


theorem odd_seed_squarefree {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) (he : n.factorization 5 ≠ 0) :
    Squarefree ((1 + 5 ^ n.factorization 5) / 2) := by
  let e := n.factorization 5
  have mod4 : 5 ^ e % 4 = 1 := by
    simpa [Nat.ModEq] using (show 5 ≡ 1 [MOD 4] by decide).pow e
  have half : (1 + 5 ^ e) / 2 ∣ 1 + 5 ^ e := ⟨2, by omega⟩
  obtain ⟨primes, _, balance⟩ := setup hn hs
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp twice
  change p * p ∣ (1 + 5 ^ e) / 2 at twice
  have both := twice.trans half
  have once : p ∣ 1 + 5 ^ e := (dvd_mul_right p p).trans both
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hp5 : p ≠ 5 := by
    rintro rfl
    have := dvd_pow_self 5 he
    change 5 ∣ 5^e at this
    omega
  exact kill_sq (R := 1) (F := ∅) primes balance (one_dvd _) (Finset.empty_subset _)
    hp hp2 hp5 (by simpa [e] using both)

private theorem size_estimate {k : ℕ} (hk : 0 < k) :
    2 * (2 ^ (8*k) * (2^(64*k) * 2^(64*k))) ≤ 5^(64*k) := by
  calc
    2 * (2 ^ (8*k) * (2^(64*k) * 2^(64*k))) = 2^(136*k+1) := by
      rw [← pow_add, ← pow_add, pow_succ]
      ring_nf
    _ ≤ 2^(137*k) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^137)^k := pow_mul _ _ _
    _ ≤ (5^64)^k := Nat.pow_le_pow_left (by decide) _
    _ = 5^(64*k) := (pow_mul _ _ _).symm

/-- The primes whose successor has an odd prime divisor other than five
account for more than four to the power e in the odd part of the five-component. -/
theorem internal_mass {e : ℕ} (he : 0 < e) (h64 : 64 ∣ e)
    (hsq : Squarefree ((1 + 5 ^ e) / 2)) :
    2^e * 2^e < ∏ p ∈ ((1 + 5 ^ e) / 2).primeFactors with
      (((p+1).primeFactors.erase 2).erase 5).Nonempty, p := by
  classical
  obtain ⟨k, rfl⟩ := h64
  have hk : 0 < k := by omega
  let M := (1 + 5^(64*k)) / 2
  let S := M.primeFactors
  let internal := fun p : ℕ => (((p+1).primeFactors.erase 2).erase 5).Nonempty
  let B := 2^(8*k) - 1
  have two_lt : 1 < (2 : ℕ)^(8*k) := one_lt_pow₀ (by decide) (by omega)
  have posB : 0 < B := by dsimp [B]; omega
  have mod4 : 5 ^ (64*k) % 4 = 1 := by
    simpa [Nat.ModEq] using (show 5 ≡ 1 [MOD 4] by decide).pow (64*k)
  have twice : 2 * M = 1 + 5^(64*k) := by dsimp [M]; omega
  have oddM : M % 2 = 1 := by dsimp [M]; omega
  have sub : (S.filter fun p => ¬ internal p) ⊆ B.primeFactors := by
    intro p hp
    obtain ⟨hmem, leaf⟩ := Finset.mem_filter.mp hp
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hmem
    have odd : p ≠ 2 := by rintro rfl; omega
    have hseed : p ∣ 1 + 5^(64*k) := twice ▸ divides.mul_left 2
    exact Nat.mem_primeFactors.mpr ⟨prime, smooth_dvd prime odd hseed leaf, posB.ne'⟩
  have smooth_bound : (∏ p ∈ S with ¬ internal p, p) ≤ 2^(8*k) := by
    have d := (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd B)
    have le := Nat.le_of_dvd posB d
    change (∏ p ∈ S with ¬ internal p, p) ≤ B at le
    dsimp [B] at le
    omega
  have partition : (∏ p ∈ S with internal p, p) * (∏ p ∈ S with ¬ internal p, p) = M :=
    (Finset.prod_filter_mul_prod_filter_not S internal id).trans (Nat.prod_primeFactors_of_squarefree hsq)
  change 2^(64*k) * 2^(64*k) < ∏ p ∈ S with internal p, p
  by_contra! small
  have le := Nat.mul_le_mul small smooth_bound
  rw [partition, Nat.mul_comm (2^(64*k) * 2^(64*k))] at le
  have bound := size_estimate hk
  omega

end FiveShiftProduct

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2_H2_R1

/-- The primes whose successors contain both five and another odd prime have product greater than two to the power e. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    (∀ d ∈ ({68, 116, 128, 148, 172, 188, 236, 320, 428, 436, 448, 512, 548, 596, 692, 704, 716, 724, 772} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    64 ∣ n.factorization 5 →
    let e := n.factorization 5
    let S := ((1 + 5^e) / 2).primeFactors.filter fun p =>
      (((p+1).primeFactors.erase 2).erase 5).Nonempty
    2^e < (∏ p ∈ S with 5 ∣ p+1, p) →
    padicValNat 2 n ≤ A

/-- The first product is at most two to the power e, and the primes with five-free successors exceed that threshold. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    (∀ d ∈ ({68, 116, 128, 148, 172, 188, 236, 320, 428, 436, 448, 512, 548, 596, 692, 704, 716, 724, 772} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    64 ∣ n.factorization 5 →
    let e := n.factorization 5
    let S := ((1 + 5^e) / 2).primeFactors.filter fun p =>
      (((p+1).primeFactors.erase 2).erase 5).Nonempty
    (∏ p ∈ S with 5 ∣ p+1, p) ≤ 2^e →
    2^e < (∏ p ∈ S with ¬5 ∣ p+1, p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs h41 excluded heights evenTwo evenFive h3 h7 alternatives unique h4 residues extra h64
  let e := n.factorization 5
  let S := ((1 + 5^e) / 2).primeFactors.filter fun p =>
    (((p+1).primeFactors.erase 2).erase 5).Nonempty
  have ep : 0 < e := by dsimp [e]; omega
  have large := FiveShiftProduct.internal_mass ep h64
    (FiveShiftProduct.odd_seed_squarefree hn hs ep.ne')
  change 2^e * 2^e < ∏ p ∈ S, p at large
  let C := ∏ p ∈ S with 5 ∣ p+1, p
  let D := ∏ p ∈ S with ¬5 ∣ p+1, p
  have partition : C * D = ∏ p ∈ S, p :=
    Finset.prod_filter_mul_prod_filter_not S (fun p => 5 ∣ p+1) id
  by_cases high : 2^e < C
  · exact (hA n hn hs h41 excluded heights evenTwo evenFive h3 h7 alternatives unique
      h4 residues extra h64 high).trans (le_max_left A B)
  · have low := Nat.le_of_not_gt high
    have highD : 2^e < D := by
      by_contra! small
      have bound := Nat.mul_le_mul low small
      rw [partition] at bound
      exact large.not_ge bound
    exact (hB n hn hs h41 excluded heights evenTwo evenFive h3 h7 alternatives unique
      h4 residues extra h64 low highD).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2_H2_R1
