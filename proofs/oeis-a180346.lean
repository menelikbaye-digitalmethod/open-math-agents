import OMAStatements.S_oeis_a180346

namespace OMA.S_oeis_a180346

/-- Multiplying by the suffix's new place value gives the rotation modulo 10^d - 1. -/
private theorem rotation_identity (s d i : ℕ) (hi : i ≤ d) :
    rotation s d i + (s / 10 ^ i) * (10 ^ d - 1) = s * 10 ^ (d - i) := by
  have hpow : (10 : ℕ) ^ i * 10 ^ (d - i) = 10 ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  have hpos : 1 ≤ (10 : ℕ) ^ d := Nat.one_le_pow d 10 (by decide)
  have hsplit : (10 : ℕ) ^ d - 1 + 1 = 10 ^ d := Nat.sub_add_cancel hpos
  unfold rotation
  calc
    _ = (s % 10 ^ i) * 10 ^ (d - i) + (s / 10 ^ i) * (10 ^ d - 1 + 1) := by ring
    _ = (s % 10 ^ i + 10 ^ i * (s / 10 ^ i)) * 10 ^ (d - i) := by
      rw [hsplit, ← hpow]
      ring
    _ = s * 10 ^ (d - i) := by rw [Nat.mod_add_div]

/-- The cut after the leading 1 recovers divisibility by 10^d - 1. -/
private theorem all_rotations_iff_dvd_gcd (p s d : ℕ) (hd : 0 < d)
    (hlead : s / 10 ^ (d - 1) = 1) :
    (∀ i < d, p ∣ rotation s d i) ↔ p ∣ Nat.gcd s (10 ^ d - 1) := by
  constructor
  · intro hall
    have hs : p ∣ s := by simpa [rotation, Nat.mod_one] using hall 0 hd
    have hrot := hall (d - 1) (by omega)
    have hsum : p ∣ rotation s d (d - 1) + (s / 10 ^ (d - 1)) * (10 ^ d - 1) := by
      rw [rotation_identity s d (d - 1) (by omega)]
      exact dvd_mul_of_dvd_left hs _
    exact Nat.dvd_gcd hs (by simpa [hlead] using (Nat.dvd_add_iff_right hrot).mpr hsum)
  · intro hg i hi
    have hs := hg.trans (Nat.gcd_dvd_left s (10 ^ d - 1))
    have hm := hg.trans (Nat.gcd_dvd_right s (10 ^ d - 1))
    apply (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hm (s / 10 ^ i))).mpr
    rw [rotation_identity s d i hi.le]
    exact dvd_mul_of_dvd_left hs _

private def rotationGcd (k : ℕ) : ℕ :=
  let s := concatenation k
  Nat.gcd s (10 ^ decimalWidth s - 1)

private def factorMultiple : ℕ := 3 ^ 4 * listedTerms.prod id

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bounded_check :
    ∀ i : Fin 900,
      let s := concatenation (100 + i.val)
      s / 10 ^ (decimalWidth s - 1) = 1 ∧ rotationGcd (100 + i.val) ∣ factorMultiple := by
  decide

private theorem checked_at (k : ℕ) (hlo : 99 < k) (hhi : k < 1000) :
    let s := concatenation k
    s / 10 ^ (decimalWidth s - 1) = 1 ∧ rotationGcd k ∣ factorMultiple := by
  have h := bounded_check ⟨k - 100, by omega⟩
  have hk : 100 + (k - 100) = k := by omega
  simpa only [hk] using h

private theorem qualifying_iff (p k : ℕ) (hlo : 99 < k) (hhi : k < 1000) :
    (∀ i < decimalWidth (concatenation k),
      p ∣ rotation (concatenation k) (decimalWidth (concatenation k)) i) ↔
    p ∣ rotationGcd k :=
  all_rotations_iff_dvd_gcd p (concatenation k) (decimalWidth (concatenation k))
    (by simp [decimalWidth]) (checked_at k hlo hhi).1

private theorem listed_facts : ∀ q ∈ listedTerms, Nat.Prime q ∧ q ≤ 18973 := by
  simp only [listedTerms, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  norm_num

private theorem term_mem_list (p : ℕ) (hp : IsTerm p) : p ∈ listedTerms := by
  obtain ⟨hprime, k, hlo, hhi, hrot⟩ := hp
  have hd := ((qualifying_iff p k hlo hhi).mp hrot).trans (checked_at k hlo hhi).2
  rcases hprime.dvd_mul.mp hd with hthree | hprod
  · have heq : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hprime (by decide)).mp (hprime.dvd_of_dvd_pow hthree)
    subst p
    decide
  · obtain ⟨q, hq, hdq⟩ := (hprime.prime.dvd_finsetProd_iff id).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hprime (listed_facts q hq).1).mp hdq]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem last_mem : IsTerm 18973 := by
  have hlo : 99 < 903 := by decide
  have hhi : 903 < 1000 := by decide
  refine ⟨by norm_num, 903, hlo, hhi, (qualifying_iff 18973 903 hlo hhi).mpr ?_⟩
  decide

private theorem listed_card : listedTerms.card = 27 := by decide

end OMA.S_oeis_a180346

open OMA.S_oeis_a180346 in
theorem OMA.solution : type_of% @OMA.S_oeis_a180346.main := by
  refine ⟨?_, ⟨last_mem, ?_⟩, term_mem_list⟩
  · intro p hp
    have hsub : {q | IsTerm q ∧ q ≤ p} ⊆ (listedTerms : Set ℕ) :=
      fun q hq => term_mem_list q hq.1
    have h := Set.encard_le_encard hsub
    rw [hp.2, Set.encard_coe_eq_coe_finsetCard, listed_card] at h
    exact ((by decide : ¬ ((28 : ℕ) : ℕ∞) ≤ 27) h).elim
  · intro p hp
    exact (listed_facts p (term_mem_list p hp)).2
