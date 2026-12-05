import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1
import Mathlib

/-!
All the odd prime divisors of the binary and repeated prime-power shifts
together occupy at most as many places as the repeated odd primes and the
leaves of the simple-prime forest. Primitive divisors bound every odd
prime valuation of each component exponent. Hence many hits on a chain
require large prime factors or large powers of two in BOTH the binary
exponent and the exponent of the prime making the hits. The two remaining
bounds ask about the two possibilities for the latter exponent.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1
open Finset

def H1 : Prop :=
  ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    let w := (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card
    ∀ r ∈ insert 2 S, ∀ l : ℕ, l.Prime → l ≠ 2 →
      (n.factorization r).factorization l ≤ S.card+w+(if r=2 then 1 else 0)

def H2 : Prop :=
  ∀ q B W : ℕ, ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, f i ∣ f (i+1)+1) →
    ∀ r ∈ S, B+W < n.factorization r →
      (A < (n.factorization 2).factorization 2 ∨ ∃ l ∈ (n.factorization 2).primeFactors, l ≠ 2 ∧ A < l) →
      A < (n.factorization r).factorization 2 →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ A

def H3 : Prop :=
  ∀ q B W : ℕ, ∃ A : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →(∀ i < k, f i ∣ f (i+1)+1) →
    ∀ r ∈ S, B+W < n.factorization r →
      (A < (n.factorization 2).factorization 2 ∨ ∃ l ∈ (n.factorization 2).primeFactors, l ≠ 2 ∧ A < l) →
      (∃ l ∈ (n.factorization r).primeFactors, l ≠ 2 ∧ A < l) →
      ((Finset.range k).filter (fun i => r ∣ f (i+1)+1)).card ≤ A

theorem smooth_bound {e K V T : ℕ} (he : e ≠ 0) (hK : 0 < K)
    (hs : ∀ l ∈ e.primeFactors, l ≠ 2 → l ≤ K)
    (ho : ∀ l ∈ e.primeFactors, l ≠ 2 → e.factorization l ≤ V)
    (ht : e.factorization 2 ≤ T) : e ≤ 2^T * (K^V)^(K+1) := by
  classical
  let A := e.primeFactors.erase 2
  have count : A.card ≤ K+1 := by
    rw [←card_range (K+1)]
    apply card_le_card
    intro l hl
    exact mem_range.mpr (Nat.lt_succ_of_le (hs l (mem_erase.mp hl).2 (mem_erase.mp hl).1))
  have prod : (∏ l∈A,l^e.factorization l) ≤ (K^V)^A.card := by
    rw [←prod_const]
    apply prod_le_prod'
    intro l hl
    obtain ⟨hl2,hlp⟩ := mem_erase.mp hl
    exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hlp).pos (ho l hlp hl2)).trans
      (Nat.pow_le_pow_left (hs l hlp hl2) _)
  have cap : (∏ l∈A,l^e.factorization l) ≤ (K^V)^(K+1) := by
    exact prod.trans (Nat.pow_le_pow_right (pow_pos hK _) count)
  have prod_eq : (∏ l∈e.primeFactors,l^e.factorization l)=e := Nat.prod_factorization_pow_eq_self he
  by_cases h2 : 2 ∈ e.primeFactors
  · rw [←mul_prod_erase _ _ h2] at prod_eq
    exact prod_eq ▸ Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) ht) cap
  · have eqA : A=e.primeFactors := erase_eq_of_notMem h2
    rw [←eqA] at prod_eq
    exact prod_eq ▸ cap.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<2) _))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.H2 := by
  classical
  intro valuations highTwo highPrime q B W
  obtain ⟨A,ha⟩ := highTwo q B W
  obtain ⟨C,hc⟩ := highPrime q B W
  let K := max A C + 1
  let E := max K (2^K*(K^(B+W+1))^(K+1))
  have ak : A ≤ K := (le_max_left A C).trans (Nat.le_succ _)
  have ck : C ≤ K := (le_max_right A C).trans (Nat.le_succ _)
  refine ⟨E+2,?_⟩
  intro n hn S hS h3 hq hq3 table hB P0 hW f k hmem hedge r hr hlarge
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  let I := ((range k).filter (fun i => r ∣ f (i+1)+1)).card
  change I ≤ E+2
  have elem (p : ℕ) (hp : p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨hh,hpS⟩ := mem_filter.mp hp
    obtain ⟨hp2,hpn⟩ := mem_erase.mp hh
    have hp' := Nat.prime_of_mem_primeFactors hpn
    have hpos := hp'.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
    have hnot : ¬ 2 ≤ n.factorization p := fun he => hpS ((hS _).mpr
      ⟨hp',hp2,(hp'.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
    exact ⟨hpn,hp',hp2,by omega⟩
  have mono : StrictMonoOn f (Set.Iic k) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    have u := elem _ (hmem i (by omega))
    have v := elem _ (hmem (i+1) (by omega))
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le u.2.1 u.2.2.1 v.2.1 v.2.2.1 (hedge i hi)
    have := u.2.1.two_le
    change f i < f (i+1)
    omega
  have count (test : ℕ → Prop) [DecidablePred test] :
      ((range k).filter (fun i => test (f (i+1)))).card ≤ (P.filter test).card := by
    apply card_le_card_of_injOn (fun i => f (i+1))
    · intro i hi
      obtain ⟨hm,hw⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hmem _ (by have := mem_range.mp hm; omega),hw⟩
    · intro i hi j hj he
      apply Nat.add_right_cancel (m:=1)
      exact mono.injOn (show i+1 ≤ k by have := mem_range.mp (mem_filter.mp hi).1; omega)
        (show j+1 ≤ k by have := mem_range.mp (mem_filter.mp hj).1; omega) he

  have iCard : I ≤ n.primeFactors.card := (count (fun p => r ∣ p+1)).trans
    (card_le_card (fun p hp => (elem p (mem_filter.mp hp).1).1))
  have iExp : I ≤ n.factorization r :=
    (count (fun p => r ∣ p+1)).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.simple_charge hn ((hS r).mp hr).1
      ((hS r).mp hr).2.1 P (fun p hp => ⟨(elem p hp).1,(elem p hp).2.2.2⟩))
  let rough (j e : ℕ) := j < e.factorization 2 ∨ ∃ l ∈ e.primeFactors, l ≠ 2 ∧ j < l
  have down {j e : ℕ} (hj : j ≤ K) : rough K e → rough j e := by
    rintro (hv | ⟨l,hl,hl2,hlt⟩)
    · exact Or.inl (hj.trans_lt hv)
    · exact Or.inr ⟨l,hl,hl2,hj.trans_lt hlt⟩
  have tame (t : ℕ) (ht : t ∈ insert 2 S) (pos : 0 < n.factorization t)
      (h : ¬rough K (n.factorization t)) : n.factorization t ≤ E := by
    apply LE.le.trans _ (le_max_right ..)
    apply smooth_bound pos.ne' (Nat.succ_pos _) _ _ (Nat.le_of_not_gt (fun h2 => h (Or.inl h2)))
    · intro l hl hl2
      exact Nat.le_of_not_gt fun hlt => h (Or.inr ⟨l,hl,hl2,hlt⟩)
    · intro l hl hl2
      have v := valuations n hn S hS t ht l (Nat.prime_of_mem_primeFactors hl) hl2
      have one : (if t=2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
      exact v.trans (Nat.add_le_add (Nat.add_le_add hB hW) one)
  by_cases ab : rough K (n.factorization 2)
  · by_cases ar : rough K (n.factorization r)
    · rcases ar with v | ⟨l,hl,hl2,hlK⟩
      · have hits := ha n hn S hS h3 hq hq3 table hB hW f k hmem hedge r hr hlarge (down ak ab) (ak.trans_lt v)
        exact hits.trans (ak.trans ((le_max_left ..).trans (Nat.le_add_right E 2)))
      · have hits := hc n hn S hS h3 hq hq3 table hB hW f k hmem hedge r hr hlarge (down ck ab)
          ⟨l,hl,hl2,ck.trans_lt hlK⟩
        exact hits.trans (ck.trans ((le_max_left ..).trans (Nat.le_add_right E 2)))
    · have pos : 0 < n.factorization r := by omega
      exact iExp.trans ((tame r (mem_insert_of_mem hr) pos ar).trans (Nat.le_add_right E 2))
  · have h2 := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn)
    have cap := tame 2 (mem_insert_self ..) h2 ab
    have card := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
    rw [←Nat.factorization_def _ Nat.prime_two] at card
    exact iCard.trans (card.trans (Nat.add_le_add_right cap 2))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1
