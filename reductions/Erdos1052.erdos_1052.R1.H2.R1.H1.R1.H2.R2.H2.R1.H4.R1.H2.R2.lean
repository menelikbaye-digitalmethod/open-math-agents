import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1

/-!
A refinement of the ordinary-prime path bounds when 17 is the unique
repeated odd prime and 5 is absent. The first hypothesis is an explicit
finite-prime-support inequality. In particular, when 271 is absent it forces
both suppliers 487 and 823. The second hypothesis is the remaining branch.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)

def H1 : Prop :=
  ∀ a e : ℕ, ∀ P : Finset ℕ, 32 ≤ a → 6 ≤ e →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
    (2^a + 1) * (1 + 17^e) * (∏ p ∈ P, (p+1)) =
      2^(a+1) * 17^e * (∏ p ∈ P, p) →
    5 ∉ P → 11 ∈ P → 13 ∈ P → 43 ∈ P →
    61 ∈ P ∧ 103 ∈ P ∧ 127 ∈ P ∧ (271 ∈ P ∨ (487 ∈ P ∧ 823 ∈ P))

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 64 = 0 →
    padicValNat 2 n % 8 = 4 →
    ¬ 5 ∣ n →
    (∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n) →
    (271 ∣ n ∨ (487 ∣ n ∧ 823 ∣ n)) →
    (∀ d w : ℕ, 0 < d → Odd w → n.factorization 17 = d * w →
      Nat.Coprime w (1 + 17 ^ d) ∧ ∀ b : ℕ, b ∣ 2 ^ (n.factorization 2) + 1 → ∀ F : Finset ℕ,
      (∀ p ∈ F, (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 17 ∧ r ∣ (b * (1 + 17 ^ d)) ∧
        Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ y ≠ 2 ∧ y ≠ 17 ∧ y ∣ x + 1) r p)) →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 17 → ¬ q * q ∣ b * (1 + 17 ^ d) * ∏ p ∈ F, (p + 1)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1.H2 := by
  rintro h1 ⟨A,h2⟩
  refine ⟨max 31 A, ?_⟩
  intro n hn hs he64 ha8 h5 fixed pair clean
  by_cases low : padicValNat 2 n ≤ 31
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by decide
  have hzsq := ((hs 17).mpr rfl).2.2
  have he2 := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hzsq
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans hzsq, hn.2.ne'⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 17 → n.factorization r = 1 := by
    intro r hr hr2 hr17
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hh : ¬ 2 ≤ n.factorization r := fun k => hr17
      ((hs r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr k⟩)
    omega
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzpf (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({17} : Finset ℕ))
  have mem {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h17 : q ≠ 17) : q ∈ P ↔ q ∣ n := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    exact ⟨fun h => h.1.2.2.1, fun hd => ⟨⟨h2,hq,hd,hn.2.ne'⟩,h17⟩⟩
  have divides {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  obtain ⟨m61,m103,m127,choice⟩ := h1 _ _ P (by omega) (by omega) hP E
    (fun h => h5 (divides h))
    ((mem (by decide) (by decide) (by decide)).mpr (fixed 11 (by decide)))
    ((mem (by decide) (by decide) (by decide)).mpr (fixed 13 (by decide)))
    ((mem (by decide) (by decide) (by decide)).mpr pair.1)
  have required : ∀ q ∈ ({3,7,11,13,31,43,61,67,103,127} : Finset ℕ), q ∣ n := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact fixed _ (by decide) | exact pair.1 | exact pair.2 |
              exact divides m61 | exact divides m103 | exact divides m127
  have c : 271 ∣ n ∨ 487 ∣ n ∧ 823 ∣ n :=
    choice.imp divides (fun h => ⟨divides h.1, divides h.2⟩)
  exact (h2 n hn hs he64 ha8 h5 required c clean).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2_H2_R1_H4_R1_H2_R2
