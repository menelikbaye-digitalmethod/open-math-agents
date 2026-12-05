import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

-- Credit: @PiggeryStudio
/-!
The original index a/2 is odd. For each prime-power divisor w of it, 4^w+1
divides the squarefree number 2^a+1. Bounded prime factors of this layer
therefore bound its size and w. Bounds for the index primes and for the
layers at each fixed prime then bound a/2 by a finite product.
The mod-eight obstruction uses the Aurifeuillean factorization already used
in the NovemberFiveIndex reduction. Fifteen explicit additional indices are
excluded by prime factors congruent to two modulo three.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

namespace EventAurif

private theorem prime_two_mod_three (n : ℕ) :
    n % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, h, dvd_rfl⟩
  | mul a b ha hb =>
    intro h
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! hf
      have hex : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hey : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases hex with hx | hx <;> rcases hey with hy | hy <;> simp [hx, hy] at h
    rcases hor with h | h
    · obtain ⟨p, hp, hm, hd⟩ := ha h
      exact ⟨p, hp, hm, dvd_mul_of_dvd_left hd b⟩
    · obtain ⟨p, hp, hm, hd⟩ := hb h
      exact ⟨p, hp, hm, dvd_mul_of_dvd_right hd a⟩

private theorem from_factor {m n : ℕ} (h3 : m % 3 = 2) (h5 : m % 5 ≠ 0)
    (h : m ∣ n) : ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p % 3 = 2 ∧ p ∣ n := by
  obtain ⟨p, hp, hm, hd⟩ := prime_two_mod_three m h3
  refine ⟨p, hp, ?_, hm, hd.trans h⟩
  rintro rfl
  exact h5 (Nat.mod_eq_zero_of_dvd hd)

theorem aurif_prime (d : ℕ) (hr : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p % 3 = 2 ∧ p ∣ 2 ^ (2 * d) + 1 := by
  let k := d / 8
  let j := 16 ^ k / 15
  have hmod : 16 ^ k ≡ 1 [MOD 15] := by
    simpa using (show 16 ≡ 1 [MOD 15] by decide).pow k
  have hrep : 16 ^ k = 15 * j + 1 := by
    change 16 ^ k % 15 = 1 % 15 at hmod
    dsimp [j]
    omega
  rcases hr with h | h
  · let m := 7200 * j^2 + 1080 * j + 41
    apply from_factor (m := m)
    · dsimp [m]; omega
    · dsimp [m]; omega
    · refine ⟨7200 * j^2 + 840 * j + 25, ?_⟩
      have hex : 2 * d = (4 * k) * 4 + 10 := by dsimp [k]; omega
      rw [hex, pow_add, pow_mul, pow_mul]
      change (16 ^ k) ^ 4 * 1024 + 1 = m * _
      rw [hrep]
      dsimp [m]
      ring
  · let m := 28800 * j^2 + 3600 * j + 113
    apply from_factor (m := m)
    · dsimp [m]; omega
    · dsimp [m]; omega
    · refine ⟨28800 * j^2 + 4080 * j + 145, ?_⟩
      have hex : 2 * d = (4 * k) * 4 + 14 := by dsimp [k]; omega
      rw [hex, pow_add, pow_mul, pow_mul]
      change (16 ^ k) ^ 4 * 16384 + 1 = m * _
      rw [hrep]
      dsimp [m]
      ring

end EventAurif

namespace EventIndex

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem badIndex (d : ℕ)
    (hd : d ∈ ({131,139,163,179,193,211,227,233,241,251,257,281,307,347,401} : Finset ℕ)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 5 ∧ q % 3 = 2 ∧ q ∣ 2 ^ (2 * d) + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨269665073, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨557, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨653, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨31815461, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨773, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨95110361, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨83132849, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨3108221, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨15594629, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨5021, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨360197837, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨91568909, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨1229, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨2777, by norm_num, by decide, by decide, by decide +kernel⟩
  · exact ⟨3209, by norm_num, by decide, by decide, by decide +kernel⟩

end EventIndex

private theorem noElevenOfEven {a : ℕ} (ha : a % 4 = 2) : ¬ 11 ∣ 2 ^ a + 1 := by
  intro h
  have ha2 : a = a/2 + a/2 := by omega
  have d := Nat.mod_eq_zero_of_dvd h
  conv at d => lhs; lhs; lhs; rw [ha2, pow_add]
  rw [Nat.add_mod, Nat.mul_mod] at d
  have check : ∀ u : Fin 11, (u.val * u.val % 11 + 1 % 11) % 11 ≠ 0 := by decide
  exact check ⟨2 ^ (a/2) % 11, Nat.mod_lt _ (by decide)⟩ d

private theorem noOtherThreeResidue {a e r : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P)
    (bal : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*11^e*(∏ p ∈ P, p))
    (hr : r.Prime) (hres : r % 3 = 2) (hr5 : r ≠ 5) : ¬ r ∣ 2^a+1 := by
  intro hd
  have h2 : r ≠ 2 := by
    rintro rfl
    have po : 2 ∣ 2 ^ a := dvd_pow_self _ (by omega)
    have := (Nat.dvd_add_right po).mp hd
    omega
  have h11 : r ≠ 11 := by rintro rfl; exact noElevenOfEven ha hd
  have hright : r ∣ 2^(a+1)*11^e*(∏ p ∈ P, p) := by
    rw [← bal]
    exact hd.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _))
  have hmem : r ∈ P := by
    rcases hr.dvd_mul.mp hright with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact (h2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))).elim
      · exact (h11 ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow h))).elim
    · obtain ⟨q,hq,hdiv⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
      exact (Nat.prime_dvd_prime_iff_eq hr (hP q hq).1).mp hdiv ▸ hq
  have sub : ({r,5} : Finset ℕ) ⊆ P := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hmem
    · exact h5
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => t+1) sub
  have sixr : (r+1)*6 ∣ ∏ p ∈ P, (p+1) := by simpa [hr5] using both
  have nine : 9 ∣ ∏ p ∈ P, (p+1) :=
    (Nat.mul_dvd_mul (show 3 ∣ r+1 by omega) (by decide : 3 ∣ 6)).trans sixr
  have nineR : 9 ∣ 2^(a+1)*11^e*(∏ p ∈ P, p) := by
    rw [← bal]; exact nine.trans (dvd_mul_left _ _)
  have split : (∏ p ∈ P, p) = (∏ p ∈ P.erase 3, p) * 3 :=
    (Finset.prod_erase_mul _ _ h3).symm
  rw [split, ← Nat.mul_assoc] at nineR
  have three : 3 ∣ 2^(a+1)*11^e*(∏ p ∈ P.erase 3, p) :=
    (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 3) nineR)
  rcases Nat.prime_three.dvd_mul.mp three with h | h
  · rcases Nat.prime_three.dvd_mul.mp h with h | h
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact (by decide : ¬ 3 ∣ 11) (Nat.prime_three.dvd_of_dvd_pow h)
  · obtain ⟨q,hq,hdiv⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h
    exact (Finset.mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three
      (hP q (Finset.mem_erase.mp hq).2).1).mp hdiv).symm

private theorem squareComponent {a e : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (bal : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*11^e*(∏ p ∈ P, p)) :
    Squarefree (2^a+1) := by
  have h2 : Nat.Coprime (2^a+1) 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    have po : 2 ∣ 2 ^ a := dvd_pow_self _ (by omega)
    have := (Nat.dvd_add_right po).mp hd
    omega
  have h11 : Nat.Coprime (2^a+1) 11 :=
    (((by decide : Nat.Prime 11).coprime_iff_not_dvd).mpr (noElevenOfEven ha)).symm
  have co : Nat.Coprime (2^a+1) (2^(a+1)*11^e) :=
    Nat.coprime_mul_iff_right.mpr ⟨h2.pow_right _, h11.pow_right _⟩
  have hd : (2^a+1) ∣ (∏ p ∈ P, p) := by
    apply co.dvd_of_dvd_mul_left
    rw [← bal]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  apply Squarefree.squarefree_of_dvd hd
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_)
    fun _ hp ↦ (hP _ hp).1.squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP _ hp).1 (hP _ hq).1).mpr hpq)

open Finset
private theorem layer_dvd {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a/2) :
    2^(2*d)+1 ∣ 2^a+1 := by
  obtain ⟨k, hk⟩ := hd
  have hodd : Odd (d*k) := by rw [← hk]; exact ⟨a/4, by omega⟩
  have hko := (Nat.odd_mul.mp hodd).2
  have he : a = (2*d)*k := by rw [Nat.mul_assoc, ← hk]; omega
  simpa only [he, pow_mul, one_pow] using hko.nat_add_dvd_pow_add_pow (2^(2*d)) 1

private theorem layer_bound {u C : ℕ} (hs : Squarefree (2^(2*u)+1))
    (hc : ∀ q : ℕ, q.Prime → q ∣ 2^(2*u)+1 → q ≤ C) :
    u ≤ (C+1)^(C+1) := by
  let N := 2^(2*u)+1
  have hsub : N.primeFactors ⊆ Finset.range (C+1) := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hc p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
  have hu : u ≤ N := by
    have h := Nat.lt_two_pow_self (n := 2*u)
    dsimp [N]
    omega
  apply hu.trans
  have hsN : Squarefree N := hs
  rw [← Nat.prod_primeFactors_of_squarefree hsN]
  calc
    ∏ p ∈ N.primeFactors, p ≤ ∏ p ∈ N.primeFactors, (C+1) := by
      exact Finset.prod_le_prod' (fun p hp => Nat.le_of_lt (Finset.mem_range.mp (hsub hp)))
    _ = (C+1)^N.primeFactors.card := by simp
    _ ≤ (C+1)^(C+1) := by
      apply Nat.pow_le_pow_right (by omega)
      simpa using Finset.card_le_card hsub

namespace EventBounded

theorem bounded_by_prime_powers (D : ℕ) (C : ℕ → ℕ) (m : ℕ)
    (hm : 0 < m)
    (hsupport : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ D)
    (hpower : ∀ p : ℕ, p.Prime → p ∣ m → p ^ m.factorization p ≤ C p) :
    m ≤ ∏ p ∈ Finset.range (D + 1), (C p + 1) := by
  have hsub : m.primeFactors ⊆ Finset.range (D + 1) := by
    intro p hp
    obtain ⟨hprime, hd, -⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupport p hprime hd))
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      (Nat.prod_factorization_pow_eq_self hm.ne').symm
    _ ≤ ∏ p ∈ m.primeFactors, (C p + 1) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      obtain ⟨hprime, hd, -⟩ := Nat.mem_primeFactors.mp hp
      exact (hpower p hprime hd).trans (Nat.le_succ _)
    _ ≤ ∏ p ∈ Finset.range (D + 1), (C p + 1) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
        (fun _ _ _ => Nat.succ_le_succ (Nat.zero_le _))

end EventBounded


/-- Uniform control of the prime divisors of the odd index. -/
def H1 : Prop := ∀ e : ℕ, 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) → ∃ D : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    ∀ p : ℕ, p.Prime → p ∣ a/2 → (p % 8 = 1 ∨ p % 8 = 3) → p ∉ ({131,139,163,179,193,211,227,233,241,251,257,281,307,347,401} : Finset ℕ) → p ≤ D

/-- For a single index prime, only factors from its prime-power layers need to be bounded. -/
def H2 : Prop := ∀ e : ℕ, 194 ≤ e → (e%4=2 ∨ 8192 ∣ e) → ∀ p : ℕ, ∃ C : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    64 ≤ a → a%4=2 → (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 11 ∉ P →
    ({3,5,7,31,43,61,127,241} : Finset ℕ) ⊆ P → 13 ∉ P →
    (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p →
    p.Prime → (p % 8 = 1 ∨ p % 8 = 3) → p ∉ ({131,139,163,179,193,211,227,233,241,251,257,281,307,347,401} : Finset ℕ) → ∀ j : ℕ, p^j ∣ a/2 →
    ∀ q : ℕ, q.Prime → q ∣ 2^(2*p^j)+1 → q ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro hsupport hlayers e he heform
  obtain ⟨D, hD⟩ := hsupport e he heform
  choose C hC using hlayers e he heform
  let M := ∏ p ∈ Finset.range (D+1), ((C p+1)^(C p+1)+1)
  refine ⟨2^(2*M)+1, ?_⟩
  intro a P ha hres hP h11 hset h13 hbal q hq hdq
  have h3 : 3 ∈ P := hset (by decide)
  have h5 : 5 ∈ P := hset (by decide)
  have possible (p : ℕ) (hp : p ∣ a/2) :
      (p%8=1 ∨ p%8=3) ∧ p ∉ ({131,139,163,179,193,211,227,233,241,251,257,281,307,347,401} : Finset ℕ) := by
    have reject : ¬ ∃ r : ℕ, r.Prime ∧ r ≠ 5 ∧ r%3=2 ∧ r ∣ 2^(2*p)+1 := by
      rintro ⟨r, hr, hr5, hr3, hrp⟩
      exact noOtherThreeResidue hres hP h3 h5 hbal hr hr3 hr5 (hrp.trans (layer_dvd hres hp))
    have hodd : Odd p := by
      obtain ⟨k, hk⟩ := hp
      have hv : Odd (p*k) := ⟨a/4, by omega⟩
      exact (Nat.odd_mul.mp hv).1
    constructor
    · by_contra! h
      obtain ⟨k,hk⟩ := hodd
      exact reject (EventAurif.aurif_prime p (by omega))
    · exact fun h => reject (EventIndex.badIndex p h)
  have hs := squareComponent hres hP hbal
  have hm : a/2 ≤ M := by
    apply EventBounded.bounded_by_prime_powers D (fun p => (C p+1)^(C p+1)) (a/2) (by omega)
    · intro p hp hd
      exact hD a P ha hres hP h11 hset h13 hbal p hp hd (possible p hd).1 (possible p hd).2
    · intro p hp hd
      have hw := Nat.ordProj_dvd (a/2) p
      exact layer_bound (hs.squarefree_of_dvd (layer_dvd hres hw))
        (hC p a P ha hres hP h11 hset h13 hbal hp (possible p hd).1 (possible p hd).2 _ hw)
  exact (Nat.le_of_dvd (by positivity) hdq).trans (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ 2*M)) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
