import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1

/-!
For the case `t = 2`, reduce the exponent bound to two prime-product equations.
The equations distinguish whether 3 divides the unitary perfect number.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R1.H1
-- Credit: @proxical

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2 * n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp

private theorem prime_mem_of_component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  refine Nat.mem_primeFactors.mpr ⟨hq, ?_, hn.2.ne'⟩
  exact (hq.dvd_mul.mp (hd.trans (component_dvd hn hp))).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))

private theorem square_dvd_of_double {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ^ 2 ∣ 2 * n) : p ^ 2 ∣ n := by
  have hcop : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  exact (hcop.pow_left 2).dvd_of_dvd_mul_left hd

private theorem square_dvd_of_components {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hpq : p ≠ q)
    (hrp : r ∣ 1 + p ^ n.factorization p) (hrq : r ∣ 1 + q ^ n.factorization q) :
    r ^ 2 ∣ 2 * n := by
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact hp
    · exact hq
  rw [pow_two, ← prod_eq_two_mul hn]
  exact (mul_dvd_mul hrp hrq).trans (by
    simpa only [Finset.prod_pair hpq] using
      Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors (fun j => 1 + j ^ n.factorization j) hsub)

private theorem factorization_eq_one {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors)
    (hsq : ¬ q ^ 2 ∣ n) : n.factorization q = 1 := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hlow : 1 ≤ n.factorization q :=
    (hp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hq)
  have hhigh : ¬ 2 ≤ n.factorization q := fun h =>
    hsq ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

private theorem add_pow_dvd_of_mod {a e d : ℕ} (hd : e % (2 * d) = d) :
    1 + a ^ d ∣ 1 + a ^ e := by
  let k := e / (2 * d)
  have he : e = d * (2 * k + 1) := calc
    e = e % (2 * d) + 2 * d * k := (Nat.mod_add_div e (2 * d)).symm
    _ = d + 2 * d * k := by rw [hd]
    _ = d * (2 * k + 1) := by ring
  rw [he, pow_mul]
  have hk : Odd (2 * k + 1) := ⟨k, rfl⟩
  simpa [add_comm] using hk.nat_add_dvd_pow_add_pow (a ^ d) 1

private theorem three_not_dvd_even_component {p e : ℕ} (hp : p % 3 = 2) (he : Even e) :
    ¬ 3 ∣ 1 + p ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hbase : p ^ 2 ≡ 1 [MOD 3] := by
    change p ^ 2 % 3 = 1 % 3
    rw [pow_two, Nat.mul_mod, hp]
  have hmod := (Nat.ModEq.refl 1).add (hbase.pow k)
  change (1 + (p ^ 2) ^ k) % 3 = (1 + 1 ^ k) % 3 at hmod
  rw [← pow_mul, two_mul, one_pow] at hmod
  omega

private theorem three_not_dvd_u {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (hu : Odd u) (ha : n.factorization 2 = 4 * u)
    (h11 : ¬ 11 ^ 2 ∣ n) (h241 : ¬ 241 ^ 2 ∣ n) : ¬ 3 ∣ u := by
  intro h3u
  have hu2 := Nat.odd_iff.mp hu
  have hmod : n.factorization 2 % (2 * 12) = 12 := by rw [ha]; omega
  have h241d : 241 ∣ 1 + 2 ^ n.factorization 2 :=
    (by norm_num : 241 ∣ 1 + 2 ^ 12).trans (add_pow_dvd_of_mod hmod)
  have hmem := prime_mem_of_component hn h2 (by norm_num : Nat.Prime 241) (by decide) h241d
  have hd : 11 ^ 2 ∣ 1 + 241 ^ n.factorization 241 := by
    rw [factorization_eq_one hn.2.ne' hmem h241]
    norm_num
  exact h11 (square_dvd_of_double (by norm_num) (by decide) (hd.trans (component_dvd hn hmem)))

-- The first three possible 2-adic valuations of the exponent at 17 force forbidden factors.
private theorem exponent_dvd_128 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h17 : 17 ∈ n.primeFactors) (he16 : 16 ∣ n.factorization 17) (h5 : ¬ 5 ∣ n)
    (hsq : ∀ q, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q ^ 2 ∣ n) :
    128 ∣ n.factorization 17 := by
  have forces {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hmod : n.factorization 17 % (2 * d) = d)
      (hd : q ∣ 1 + 17 ^ d) : q ∈ n.primeFactors :=
    prime_mem_of_component hn h17 hq hq2 (hd.trans (add_pow_dvd_of_mod hmod))
  have descends {p q : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp17 : p ≠ 17)
      (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1 + p) : q ∈ n.primeFactors := by
    apply prime_mem_of_component hn hp hq hq2
    simpa [factorization_eq_one hn.2.ne' hp (hsq p (Nat.prime_of_mem_primeFactors hp) hp2 hp17)]
      using hd
  by_cases he4 : n.factorization 17 % 32 = 16
  · have h257 := forces (d := 16) (by norm_num : Nat.Prime 257) (by decide) he4 (by norm_num)
    have h43 := descends h257 (by decide) (by decide) (by norm_num : Nat.Prime 43) (by decide)
      (by norm_num)
    have h11 := descends h43 (by decide) (by decide) (by norm_num : Nat.Prime 11) (by decide)
      (by norm_num)
    have h3p : 3 ∣ 1 + 257 ^ n.factorization 257 := by
      rw [factorization_eq_one hn.2.ne' h257 (hsq 257 (by norm_num) (by decide) (by decide))]
      norm_num
    have h3q : 3 ∣ 1 + 11 ^ n.factorization 11 := by
      rw [factorization_eq_one hn.2.ne' h11 (hsq 11 (by norm_num) (by decide) (by decide))]
      norm_num
    exact (hsq 3 Nat.prime_three (by decide) (by decide) (square_dvd_of_double Nat.prime_three
      (by decide) (square_dvd_of_components hn h257 h11 (by decide) h3p h3q))).elim
  by_cases he5 : n.factorization 17 % 64 = 32
  · have h1409 := forces (d := 32) (by norm_num : Nat.Prime 1409) (by decide) he5 (by norm_num)
    exact (h5 (Nat.dvd_of_mem_primeFactors
      (descends h1409 (by decide) (by decide) Nat.prime_five (by decide) (by norm_num)))).elim
  by_cases he6 : n.factorization 17 % 128 = 64
  · have h769 := forces (d := 64) (by norm_num : Nat.Prime 769) (by decide) he6 (by norm_num)
    exact (h5 (Nat.dvd_of_mem_primeFactors
      (descends h769 (by decide) (by decide) Nat.prime_five (by decide) (by norm_num)))).elim
  omega

/-- Without 3, every remaining prime is 1 modulo 3. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (u e : ℕ) (S : Finset ℕ), Odd u → (¬ 3 ∣ u) → 0 < e → 128 ∣ e →
    (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17) →
    (∀ q ∈ S, q % 3 = 1) →
    (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) →
    4 * u ≤ A

/-- When 3 occurs, it is supplied by exactly one of the squarefree components. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (u e : ℕ) (S : Finset ℕ), Odd u → (¬ 3 ∣ u) → 0 < e → 128 ∣ e →
    (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17) → 3 ∈ S →
    (∃! q, q ∈ S ∧ 3 ∣ 1 + q) → (∀ q ∈ S, ¬ 9 ∣ 1 + q) →
    (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) →
    4 * u ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  rintro n hn z - - - hsq - - - - - - - - - - - - h5 t u p k hseed ht hcase
  obtain ⟨hz, _, he16⟩ := hcase ht
  subst z
  have hu := hseed.2.1
  have ha : padicValNat 2 n = 4 * u := by simpa [ht] using hseed.2.2.1
  have hfac2 : n.factorization 2 = 4 * u := (Nat.factorization_def _ Nat.prime_two).trans ha
  have h2 : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    have hpos : 1 ≤ n.factorization 2 := by
      obtain ⟨m, hm⟩ := hu
      omega
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr hpos
  have h17sq := (hsq 17).mpr rfl
  have h17 : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h17sq.1, (by norm_num : 17 ∣ 17 ^ 2).trans h17sq.2.2, hn.2.ne'⟩
  have hnoSq {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17) : ¬ q ^ 2 ∣ n :=
    fun h => hq17 ((hsq q).mp ⟨hq, hq2, h⟩)
  have h3u := three_not_dvd_u hn h2 hu hfac2
    (hnoSq (by norm_num) (by decide) (by decide)) (hnoSq (by norm_num) (by decide) (by decide))
  let e := n.factorization 17
  have hepos : 0 < e := by
    have := (h17sq.1.pow_dvd_iff_le_factorization hn.2.ne').mp h17sq.2.2
    exact lt_of_lt_of_le (by decide : 0 < 2) this
  have he128 : 128 ∣ e := exponent_dvd_128 hn h17 he16 h5 (fun _ => hnoSq)
  let S := (n.primeFactors.erase 2).erase 17
  have memS {q : ℕ} : q ∈ S ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 17 := by
    simp only [S, Finset.mem_erase]
    exact ⟨fun ⟨h17, h2, hq⟩ => ⟨hq, h2, h17⟩, fun ⟨hq, h2, h17⟩ => ⟨h17, h2, hq⟩⟩
  have hS {q : ℕ} (hq : q ∈ S) : q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 := by
    obtain ⟨hq, hq2, hq17⟩ := memS.mp hq
    refine ⟨Nat.prime_of_mem_primeFactors hq, hq2, ?_, hq17⟩
    rintro rfl
    exact h5 (Nat.dvd_of_mem_primeFactors hq)
  have hfac {q : ℕ} (hq : q ∈ S) : n.factorization q = 1 :=
    factorization_eq_one hn.2.ne' (memS.mp hq).1 (hnoSq (hS hq).1 (hS hq).2.1 (hS hq).2.2.2)
  have splitProd (f : ℕ → ℕ) :
      (∏ q ∈ n.primeFactors, f q) = f 2 * f 17 * ∏ q ∈ S, f q := by
    have h17' : 17 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide, h17⟩
    rw [← Finset.mul_prod_erase _ _ h2, ← Finset.mul_prod_erase _ _ h17', mul_assoc]
  have hn_eq : n = 2 ^ (4 * u) * 17 ^ e * ∏ q ∈ S, q := by
    have hf := Nat.prod_factorization_pow_eq_self hn.2.ne'
    change (∏ q ∈ n.primeFactors, q ^ n.factorization q) = n at hf
    rw [splitProd, hfac2] at hf
    rw [← hf]
    congr 1
    exact Finset.prod_congr rfl (fun q hq => by rw [hfac hq, pow_one])
  have hprod : (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) = 2 * n := by
    have hf := prod_eq_two_mul hn
    rw [splitProd, hfac2] at hf
    rw [← hf]
    congr 1
    exact Finset.prod_congr rfl (fun q hq => by rw [hfac hq, pow_one])
  have hbalance : (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * (∏ q ∈ S, (1 + q)) =
      2 ^ (4 * u + 1) * 17 ^ e * (∏ q ∈ S, q) := by
    rw [hprod, hn_eq, pow_succ]
    ring
  rw [ha]
  by_cases h3 : 3 ∈ S
  · have h3n := Nat.dvd_of_mem_primeFactors (memS.mp h3).1
    have h3prod : 3 ∣ (1 + 2 ^ (4 * u)) * (1 + 17 ^ e) * ∏ q ∈ S, (1 + q) := by
      rw [hprod]
      exact h3n.trans (dvd_mul_left n 2)
    have h3not2 := three_not_dvd_even_component (p := 2) (by decide) (e := 4 * u)
      ⟨2 * u, by omega⟩
    have h3not17 := three_not_dvd_even_component (p := 17) (by decide) (e := e)
      ⟨e / 2, by omega⟩
    have h3sum := (Nat.prime_three.dvd_mul.mp h3prod).resolve_left (fun h =>
      (Nat.prime_three.dvd_mul.mp h).elim h3not2 h3not17)
    obtain ⟨q, hq, hqd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun q : ℕ => 1 + q)).mp h3sum
    have hno3Sq := hnoSq Nat.prime_three (by decide) (by decide)
    have huniq : ∃! q, q ∈ S ∧ 3 ∣ 1 + q := by
      refine ⟨q, ⟨hq, hqd⟩, ?_⟩
      intro r ⟨hr, hrd⟩
      by_contra hne
      have hdiv := square_dvd_of_components hn (memS.mp hr).1 (memS.mp hq).1 hne
        (by simpa [hfac hr] using hrd) (by simpa [hfac hq] using hqd)
      exact hno3Sq (square_dvd_of_double Nat.prime_three (by decide) hdiv)
    have hnoNine : ∀ q ∈ S, ¬ 9 ∣ 1 + q := by
      intro q hq hd
      have hs : 3 ^ 2 ∣ 1 + q ^ n.factorization q := by simpa [hfac hq] using hd
      exact hno3Sq (square_dvd_of_double Nat.prime_three (by decide)
        (hs.trans (component_dvd hn (memS.mp hq).1)))
    exact (hB u e S hu h3u hepos he128 (fun _ => hS) h3 huniq hnoNine hbalance).trans (le_max_right A B)
  · have hnot3 : ¬ 3 ∣ n := fun hd => h3 (memS.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.2.ne'⟩, by decide, by decide⟩)
    have hres : ∀ q ∈ S, q % 3 = 1 := by
      intro q hq
      have hnot0 : q % 3 ≠ 0 := by
        intro hm
        exact hnot3 ((Nat.dvd_of_mod_eq_zero hm).trans (Nat.dvd_of_mem_primeFactors (memS.mp hq).1))
      have hnot2 : q % 3 ≠ 2 := by
        intro hm
        have hd : 3 ∣ 1 + q ^ n.factorization q := by rw [hfac hq, pow_one]; omega
        exact hnot3 (Nat.dvd_of_mem_primeFactors
          (prime_mem_of_component hn (memS.mp hq).1 Nat.prime_three (by decide) hd))
      omega
    exact (hA u e S hu h3u hepos he128 (fun _ => hS) hres hbalance).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R1_H1_R1
