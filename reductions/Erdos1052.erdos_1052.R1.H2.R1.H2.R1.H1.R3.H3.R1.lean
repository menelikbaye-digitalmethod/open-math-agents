import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3

/-!
A run of least possible odd prime suppliers has terms 1 + 2^j (p-1).
For primes above 13, twelve consecutive terms can occur only in the
class 1 modulo 715. The powers of 2 run through all nonzero residues
modulo 5, 11, and 13. For a starting point outside the class, encode it
by its last counted supplier and its distance to that supplier.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1

open scoped Classical

/-- Uniform bound on the counted primes in the persistent residue class. -/
def H1 : Prop := 
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    let C := P.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')
    (C.filter (fun p => 715 ∣ p-1)).card ≤ K

/-- Uniform bound on counted primes above 13 whose least possible supplier
is absent from the counted set. This includes transitions to a root. -/
def H2 : Prop := 
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    let C := P.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')
    (C.filter (fun p => 13 < p ∧ 2*(p-1)+1 ∉ C)).card ≤ K

lemma orbit_hit (p q : ℕ) (hq : q.Prime) (hlt : q < p) (hbad : ¬ q ∣ p-1)
    (orbit : ∀ r : Fin q, r.val ≠ 0 → ∃ j : Fin 12, (2^j.val * r.val + 1) % q = 0) :
    ∃ j : Fin 12, ¬ (2^j.val * (p-1) + 1).Prime := by
  let r : Fin q := ⟨(p-1) % q, Nat.mod_lt _ hq.pos⟩
  obtain ⟨j, hj⟩ := orbit r (fun he => hbad (Nat.dvd_of_mod_eq_zero he))
  have hm : (p-1) ≡ r.val [MOD q] := (Nat.mod_modEq _ _).symm
  have hres := ((Nat.ModEq.refl (2^j.val)).mul hm).add (Nat.ModEq.refl 1)
  have hdvd : q ∣ 2^j.val * (p-1) + 1 := Nat.dvd_of_mod_eq_zero (Eq.trans hres hj)
  have hgrow := Nat.le_mul_of_pos_left (p-1) (pow_pos (by decide : 0 < 2) j.val)
  refine ⟨j, fun hprime => ?_⟩
  have he := ((Nat.dvd_prime hprime).mp hdvd).resolve_left hq.ne_one
  omega

lemma orbit_obstruction (p : ℕ) (hp : 13 < p) (hbad : ¬ 715 ∣ p-1) :
    ∃ j : Fin 12, ¬ (2^j.val * (p-1) + 1).Prime := by
  by_cases h5 : 5 ∣ p-1
  · by_cases h11 : 11 ∣ p-1
    · have h13 : ¬ 13 ∣ p-1 := fun h => hbad
        ((by decide : Nat.Coprime 55 13).mul_dvd_of_dvd_of_dvd
          ((by decide : Nat.Coprime 5 11).mul_dvd_of_dvd_of_dvd h5 h11) h)
      exact orbit_hit p 13 (by decide) hp h13 (by decide)
    · exact orbit_hit p 11 (by decide) (by omega) h11 (by decide)
  · exact orbit_hit p 5 (by decide) (by omega) h5 (by decide)

lemma terminal_index (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p)
    (p : ℕ) (hp : p ∈ C) (hbig : 13 < p) (hbad : ¬ 715 ∣ p-1) :
    ∃ j : Fin 12, 2^j.val * (p-1) + 1 ∈ C ∧
      2 * ((2^j.val * (p-1) + 1)-1) + 1 ∉ C := by
  obtain ⟨u, hu⟩ := orbit_obstruction p hbig hbad
  have missing : ∃ k : ℕ, 2^k * (p-1) + 1 ∉ C := ⟨u.val, fun h => hu (hC _ h)⟩
  let k := Nat.find missing
  have hk : 2^k * (p-1) + 1 ∉ C := Nat.find_spec missing
  have hkbound : k ≤ u.val := Nat.find_min' missing (fun h => hu (hC _ h))
  have hkpos : k ≠ 0 := by
    intro he
    rw [he] at hk
    simp only [pow_zero, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)] at hk
    exact hk hp
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
  refine ⟨⟨j, by have := u.isLt; omega⟩, ?_, ?_⟩
  · by_contra he
    have hle : k ≤ j := Nat.find_min' missing he
    omega
  · rw [hj, pow_succ] at hk
    simpa only [Nat.add_sub_cancel, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hk

lemma chain_compression (C : Finset ℕ) (hC : ∀ p ∈ C, Nat.Prime p) :
    C.card ≤ 14 + (C.filter (fun p => 715 ∣ p-1)).card +
      12 * (C.filter (fun p => 13 < p ∧ 2*(p-1)+1 ∉ C)).card := by
  classical
  let T := C.filter (fun p => 13 < p ∧ ¬ 715 ∣ p-1)
  let B := C.filter (fun p => 13 < p ∧ 2*(p-1)+1 ∉ C)
  have pick (p : T) := terminal_index C hC p.val (Finset.mem_filter.mp p.property).1
    (Finset.mem_filter.mp p.property).2.1 (Finset.mem_filter.mp p.property).2.2
  let j (p : T) : Fin 12 := (pick p).choose
  let last (p : T) : ℕ := 2^(j p).val * (p.val-1)+1
  have hlast (p : T) : last p ∈ B := by
    have hp := (pick p).choose_spec
    have hgt : 13 < p.val := (Finset.mem_filter.mp p.property).2.1
    have hmul := Nat.le_mul_of_pos_left (p.val-1) (pow_pos (by decide : 0 < 2) (j p).val)
    exact Finset.mem_filter.mpr ⟨hp.1, by dsimp [last]; omega, hp.2⟩
  let f (p : T) : Fin 12 × B := (j p, ⟨last p, hlast p⟩)
  have hinj : Function.Injective f := by
    intro p q he
    have hj : j p = j q := congrArg Prod.fst he
    have hv : last p = last q := congrArg (fun v : Fin 12 × B => v.2.val) he
    simp only [last, hj, Nat.add_left_inj] at hv
    have hd := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (j q).val) hv
    have hp := (Finset.mem_filter.mp p.property).2.1
    have hq := (Finset.mem_filter.mp q.property).2.1
    apply Subtype.ext
    omega
  have ht : T.card ≤ 12 * B.card := by simpa using Fintype.card_le_of_injective f hinj
  let stable := C.filter fun p => 715 ∣ p-1
  have hsub : C ⊆ (Finset.range 14 ∪ stable) ∪ T := by
    intro p hp
    by_cases hbig : 13 < p
    · by_cases hd : 715 ∣ p-1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hd⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hbig, hd⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  calc
    C.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
      have hh := Finset.card_union_le (Finset.range 14) stable
      rw [Finset.card_range] at hh
      exact Nat.add_le_add hh ht

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨14 + A + 12*B, ?_⟩
  intro n hn hsf S hS hmin hprod hval hdvd h3 h5 h7 h19 h13 hmod
  let P := (n.primeFactors.erase 2) \ S
  let C := P.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')
  have hprime (p) (hp : p ∈ C) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1).2
  have a := hA n hn hsf S hS hmin hprod hval hdvd h3 h5 h7 h19 h13 hmod
  have b := hB n hn hsf S hS hmin hprod hval hdvd h3 h5 h7 h19 h13 hmod
  exact (chain_compression C hprime).trans (Nat.add_le_add (Nat.add_le_add_left a 14)
    (Nat.mul_le_mul_left 12 b))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R1
