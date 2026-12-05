import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

/-!
A large dyadic exponent needs a small simple prime paying the unique factor
of 3. A supplier divisible by 3 after shifting cannot also pay 5, since 5
itself pays 3, and it cannot pay 9. Below 83 this leaves a pure shifted
supplier (5, 11, 23, 47) or the mixed supplier 41, paying both 3 and 7.
The remaining analytic step is uniform in the exponent congruences.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →
    (∃ p ∈ ({5, 11, 23, 47} : Finset ℕ), p ∣ n) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →
    41 ∣ n → 7 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∀ (m e : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p →
    4 ≤ e → 11 ≤ m → (∀ p ∈ P, 3 ∣ p + 1 → 83 ≤ p) → False

private lemma small_supplier (p : ℕ) (hlt : p < 83) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : 3 ∣ p+1) (h9 : ¬ 9 ∣ p+1) (h5 : ¬ 5 ∣ p+1) :
    p ∈ ({5, 11, 23, 47} : Finset ℕ) ∨ p = 41 := by
  have table : ∀ i : Fin 83, i.val.Prime → i.val ≠ 2 → 3 ∣ i.val+1 →
      ¬ 9 ∣ i.val+1 → ¬ 5 ∣ i.val+1 →
      i.val ∈ ({5, 11, 23, 47} : Finset ℕ) ∨ i.val = 41 := by decide
  exact table ⟨p, hlt⟩ hp h2 h3 h9 h5

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H4 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ high
  refine ⟨max 10 (max A B), fun n h hrep he hm => ?_⟩
  by_cases low : padicValNat 2 n ≤ 10
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by norm_num
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have in_n (p) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have hK : ∀ q : ℕ, q.Prime → q ∣ 17 ^ n.factorization 17 → q ∈ ({17} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨close, _, uniq, _, _, sq, _, _⟩ := facts hP hK E
  by_cases far : ∀ p ∈ P, 3 ∣ p+1 → 83 ≤ p
  · exact (high _ _ _ hP E (by omega) (by omega) far).elim
  push_neg at far
  obtain ⟨p, hp, hd, hlt⟩ := far
  have not5 : ¬ 5 ∣ p+1 := by
    intro pays
    have hf := close 5 (by norm_num) (by norm_num) (by decide) p hp pays
    have eq := uniq 3 (by norm_num) (by norm_num) (by decide) p hp 5 hf hd (by norm_num)
    subst p
    norm_num at pays
  have not9 := sq 3 (by norm_num) (by norm_num) (by decide) p hp
  rcases small_supplier p hlt (hP p hp).1 (hP p hp).2 hd not9 not5 with pure | rfl
  · exact (hA n h hrep he hm ⟨p, pure, in_n p hp⟩).trans ((le_max_left A B).trans (le_max_right _ _))
  · have h7 := close 7 (by norm_num) (by norm_num) (by decide) 41 hp (by norm_num)
    exact (hB n h hrep he hm (in_n _ hp) (in_n _ h7)).trans ((le_max_right A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1
