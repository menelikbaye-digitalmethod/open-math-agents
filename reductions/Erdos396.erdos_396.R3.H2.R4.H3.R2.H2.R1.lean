import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R2

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R1

open Finset

/-- Count runs in the fixed set of integers dividing their own central
binomial coefficient, sampled just before factorial multiples. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B T : ℕ, 2 * (k + 1) ≤ B ∧
    let M := B.factorial ^ 2
    (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
      ((range T).filter fun t => ∀ i ∈ range (k + 1),
        let x := M * (t + 1) - 1 - i
        x ∣ x.centralBinom).card

/-- Translation preserves a prime divisor of the central coefficient when
the intervening denominator factors x+1 through x+i are prime to p. -/
def H2 : Prop :=
  ∀ x i p : ℕ, p.Prime → i < p → p ∣ x →
    p ∣ x.centralBinom → p ∣ (x + i).centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2.H2 := by
  intro hcount htranslate k
  obtain ⟨B, T, hB, hcard⟩ := hcount k
  let M := B.factorial ^ 2
  let G := (range T).filter fun t => ∀ i ∈ range (k + 1),
    let x := M * (t + 1) - 1 - i
    x ∣ x.centralBinom
  refine ⟨B, T, hB, G, filter_subset _ _, hcard, ?_⟩
  intro t ht i hi p hp hBp
  let n := M * (t + 1) - 1
  change p ∣ n - i → p ∣ n.centralBinom
  intro hd
  have hx := (mem_filter.mp ht).2 i (mem_range.mpr (by omega))
  have hfac := Nat.self_le_factorial B
  have hM : B ≤ M := by dsimp [M]; nlinarith [Nat.factorial_pos B]
  have hm : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hin : i ≤ n := by dsimp [n]; omega
  have hc := htranslate (n - i) i p hp (by omega) hd (hd.trans hx)
  simpa only [Nat.sub_add_cancel hin] using hc

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R1
