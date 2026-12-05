import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2

/-- Multiplication by a prime power appends zero digits and preserves
the number of carries in doubling. -/
def H1 : Prop :=
  ∀ p e m : ℕ, p.Prime →
    ((p ^ e * m).centralBinom).factorization p = m.centralBinom.factorization p

/-- In the desired interval, stripping the full prime power from each
member leaves a cofactor whose doubling supplies the required carries. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ a : ℕ, ∀ j < K, ∀ p : ℕ, p.Prime →
    let n := a + 1 + j
    let e := n.factorization p
    e ≤ (n / p ^ e).centralBinom.factorization p

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H2 := by
  intro hscale hblock K
  obtain ⟨a, ha⟩ := hblock K
  refine ⟨a, fun j hj => ?_⟩
  let n := a + 1 + j
  have hn : n ≠ 0 := by dsimp [n]; omega
  apply (Nat.factorization_le_iff_dvd hn (Nat.centralBinom_ne_zero n)).1
  intro p
  by_cases hp : p.Prime
  · let e := n.factorization p
    have hd : p ^ e ∣ n := (hp.pow_dvd_iff_le_factorization hn).2 le_rfl
    have h := hscale p e (n / p ^ e) hp
    rw [Nat.mul_div_cancel' hd] at h
    change e ≤ n.centralBinom.factorization p
    rw [h]
    exact ha j hj p hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R2
