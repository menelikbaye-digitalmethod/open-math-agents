import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Split the level-24 obstruction into compositeness of the fixed Fermat number
and a collision certificate for its factorizations. A shared prime factor supplies
a square in the seed. Otherwise two distinct forced primes can supply the same
odd prime greater than three through their successors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop := ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ 2 ^ (2 ^ 24 : ℕ) + 1 = a * b

def H2 : Prop :=
  ∀ a b : ℕ, 1 < a → 1 < b → 2 ^ (2 ^ 24 : ℕ) + 1 = a * b →
    (∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ a ∧ q ∣ b) ∨
    (let step := fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1
     ∃ i j x y q : ℕ, i.Prime ∧ 3 < i ∧ i ∣ a ∧ j.Prime ∧ 3 < j ∧ j ∣ b ∧
       Relation.ReflTransGen step i x ∧ Relation.ReflTransGen step j y ∧
       x ≠ y ∧ step x q ∧ step y q)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨a, b, ha, hb, hab⟩ cert
  refine ⟨0, fun n h hiff he hm => False.elim ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have upper : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have three : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (by omega), hn0⟩
  obtain ⟨hP, balance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h three (by decide) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at balance
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3^5 → c ∈ ({3} : Finset ℕ) := by
    intro c hc hd
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow hd))
  obtain ⟨shift, seed, uniqueSource, _, squareFree, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.UnitaryFermatLevels.facts hP hK balance
  let m := padicValNat 2 n
  have hm' : m = 2^24 * (2 * (m / 33554432) + 1) := by
    change m % 33554432 = 16777216 at hm
    omega
  have divides : a * b ∣ 2^m + 1 := by
    rw [← hab, hm']
    simpa only [pow_mul, one_pow] using
      (show Odd (2 * (m / 33554432) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (2^(2^24 : ℕ) : ℕ) 1
  have outside {q : ℕ} (hq : 3 < q) : q ∉ ({3} : Finset ℕ) := by simp; omega
  rcases cert a b ha hb hab with ⟨q, hp, hq, hqa, hqb⟩ |
    ⟨i, j, x, y, q, hi, hi3, hia, hj, hj3, hjb, hx, hy, hne, hqx, hqy⟩
  · exact squareFree q hp (by omega) (outside hq) ((mul_dvd_mul hqa hqb).trans divides)
  · have walk {u v : ℕ}
        (path : Relation.ReflTransGen (fun x y : ℕ => y.Prime ∧ 3 < y ∧ y ∣ x + 1) u v)
        (hu : u ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))) : v ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ)) := by
      induction path with
      | refl => exact hu
      | tail _ edge ih => exact shift _ edge.1 (by have := edge.2.1; omega) (outside edge.2.1) _ ih edge.2.2
    have mi := seed i hi (by omega) (outside hi3) ((hia.trans (dvd_mul_right a b)).trans divides)
    have mj := seed j hj (by omega) (outside hj3) ((hjb.trans (dvd_mul_left b a)).trans divides)
    exact hne (uniqueSource q hqx.1 (by have := hqx.2.1; omega) (outside hqx.2.1)
      x (walk hx mi) y (walk hy mj) hqx.2.2 hqy.2.2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
