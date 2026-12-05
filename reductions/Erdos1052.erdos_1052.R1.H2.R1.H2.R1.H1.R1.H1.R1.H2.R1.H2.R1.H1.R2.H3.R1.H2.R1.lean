import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1
/-! Reduce the large-repeated-prime case using a product bound for binary-seed factors
and a multiplicity constraint on the Fermat prime 65537. Credit: @ryansolves. -/

/- Three large binary-seed factors exceed the repeated-prime allowance together. -/
namespace TailBudgetArithmetic
open Finset

theorem transfer {p d a : ℕ} (hd : p∣2^d+1) (phase : a%(2*d)=d) : p∣2^a+1 := by
  have eq : a=d*(2*(a/(2*d))+1) := by
    have h:=Nat.div_add_mod a (2*d)
    rw [phase] at h
    linarith
  have fac := (show Odd (2*(a/(2*d))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow ((2:ℕ)^d) 1
  rw [one_pow,←pow_mul,←eq] at fac
  exact hd.trans fac

set_option maxRecDepth 8192 in
theorem witnesses {a : ℕ} (phase : a%2158880=1079440) :
    ∀p∈({65537,65921,67073}:Finset ℕ), p.Prime ∧ p%3=2 ∧ 5<p ∧ p∣2^a+1 := by
  intro p m
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨by norm_num,by decide,by decide,transfer (d:=16) (by decide) (by omega)⟩
  · exact ⟨by norm_num,by decide,by decide,transfer (d:=8240) (by decide +kernel) (by omega)⟩
  · exact ⟨by norm_num,by decide,by decide,transfer (d:=2096) (by decide +kernel) (by omega)⟩

theorem excess :
    (5001:ℚ)/5000 < ∏p∈({65537,65921,67073}:Finset ℕ), (1+5/(p:ℚ)) := by
  norm_num [Finset.prod_insert,Finset.prod_singleton]

theorem subtotal {S T : Finset ℕ} (sub : T⊆S) :
    (∏p∈T,(1+5/(p:ℚ))) ≤ ∏p∈S,(1+5/(p:ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _; have h : 0≤5/(p:ℚ) := by positivity
    linarith

end TailBudgetArithmetic

/- The five-digit Fermat prime is forced to high multiplicity in one entire binary-exponent class. -/
namespace TailFermatMultiplicity
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.Fermat

theorem phases {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (n2 : 2∣n)
    (a : padicValNat 2 n %32=16)
    (absent : ∀p∈({11,8681,17,257,1409,641}:Finset ℕ), ¬p∣n) :
    65537^16∣n ∧ 16∣n.factorization 65537 ∧
    n.factorization 65537%64≠32 ∧ n.factorization 65537%128≠64 := by
  have pprime : Nat.Prime 65537 := by norm_num
  have div : 65537∣n := component_divisor hn Nat.prime_two n2 (by decide)
    ((by decide : 65537∣2^16+1).trans (odd_multiple_factor (by simpa [Nat.factorization_def n Nat.prime_two] using a)))
  have avoid {p d : ℕ} (m : p∈({11,8681,17,257,1409,641}:Finset ℕ))
      (odd : p.Coprime 2) (w : p∣65537^d+1) : n.factorization 65537 % (2*d)≠d := by
    intro phase
    exact absent p m (component_divisor hn pprime div odd (w.trans (odd_multiple_factor phase)))
  have e1:=avoid (p:=11) (d:=1) (by decide) (by decide) (by decide)
  have e2:=avoid (p:=8681) (d:=2) (by decide) (by decide) (by decide)
  have e4:=avoid (p:=17) (d:=4) (by decide) (by decide) (by decide)
  have e8:=avoid (p:=257) (d:=8) (by decide) (by decide) (by decide)
  have e32:=avoid (p:=1409) (d:=32) (by decide) (by decide) (by decide)
  have e64:=avoid (p:=641) (d:=64) (by decide) (by decide) (by decide)
  have pos:=pprime.factorization_pos_of_dvd hn.2.ne' div
  exact ⟨(pprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega),by omega,e32,e64⟩

end TailFermatMultiplicity

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1
open Finset

/-- Any finite set of eligible prime divisors of the binary seed must respect the product bound. -/
def H1 : Prop :=
  ∀n : ℕ, ∀S : Finset ℕ, Erdos1052.IsUnitaryPerfect n → 2∣n → 5∣n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → (∀p∈S,25000≤p) →
    ((∏p∈S,(1+5/(p:ℚ)))≤5001/5000) → ∀ T : Finset ℕ, (∀p∈T,p.Prime ∧ p%3=2 ∧ 5<p ∧ p∣2^(padicValNat 2 n)+1) →
      (∏p∈T,(1+5/(p:ℚ)))≤5001/5000

/-- Bound the binary exponent when the product and Fermat multiplicity tests hold. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    3 ≤ S.card →
    (padicValNat 2 n % 8192 = 4096 → 7 ≤ S.card) →
    (∀ T : Finset ℕ, (∀p∈T,p.Prime ∧ p%3=2 ∧ 5<p ∧ p∣2^(padicValNat 2 n)+1) →
      (∏p∈T,(1+5/(p:ℚ)))≤5001/5000) →
    (padicValNat 2 n%2158880≠1079440) →
    (padicValNat 2 n%32=16 → 65537^16∣n ∧ 16∣n.factorization 65537 ∧
      n.factorization 65537%64≠32 ∧ n.factorization 65537%128≠64) →
    padicValNat 2 n ≤ A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1.H2 := by
  rintro test ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 cap large h8191 h7933 h19423 gap hD qr card seven
  have n2 : 2∣n := Nat.dvd_of_factorization_pos (by rw [Nat.factorization_def n Nat.prime_two]; exact (lt_of_lt_of_le (by decide : 0<48) h48).ne')
  have sieve := test n S hn n2 h5 hS large cap
  apply bound n hn hns S hS hadm rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607 h3967 h48 cap large h8191 h7933 h19423 gap hD qr card seven sieve
  · intro eq
    exact (not_lt_of_ge (sieve _ (TailBudgetArithmetic.witnesses eq))) TailBudgetArithmetic.excess
  · intro a
    apply TailFermatMultiplicity.phases hn n2 a
    intro p mem div
    have impossible (pr : p.Prime) (odd : p≠2) (lt : p<25000) : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=7933 ∨ p=19423 :=
      gap p pr div (fun sq => (Nat.not_le_of_gt lt) (large p ((hS p).mpr ⟨pr,odd,sq⟩))) (lt.trans (by decide))
    simp only [mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> have bad:=impossible (by norm_num) (by decide) (by decide) <;> norm_num at bad
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1
