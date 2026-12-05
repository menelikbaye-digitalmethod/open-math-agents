import OMAReductions.R_Erdos396_erdos_396_R4_H2_R4_H2_R2

namespace OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2

open Finset

/-- The first prime-power threshold beyond the available binomial valuation
converts a size bound into a digit-sum budget. -/
def H1 : Prop :=
  ∀ n m p u : ℕ, p.Prime → 0 < m → 0 < u →
    m < p ^ ((n.centralBinom.factorization p + 1) * u) →
    (p-1) * (Nat.log p m / u) + (p.digits (2*n)).sum ≤ 2*(p.digits n).sum

/-- Choose a power representation for each shift. Its totient ratio sets
the largest admissible budget. Test only prime divisors of that shift. -/
def H2 : Prop :=
  ∀ k : ℕ,
    let M := ∏ p ∈ (Icc 1 (k+1)).filter Nat.Prime, p^(k+1)
    ∃ X : ℕ, k+1 < X ∧ M ∣ X ∧ ∀ d : ℕ, 0 < d → d ≤ k+1 →
      ∃ r y : ℕ, 0 < r ∧ 2 ≤ y ∧ r ∣ X ∧ X = d*y^r ∧
        let q := r / (2*r.totient)
        3 ≤ q ∧ ∀ p ∈ (X-d).primeFactors, k+1 < p →
          X-d < p ^ (((X-1).centralBinom.factorization p + 1) * (q-1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2.H2 := by
  intro convertBudget select k
  obtain ⟨X,hX,hm,windows⟩ := select k
  refine ⟨X,hX,hm,?_⟩
  intro d hd hk
  obtain ⟨r,y,hr,hy,divides,shape,hq,bound⟩ := windows d hd hk
  let q := r / (2*r.totient)
  change 3 ≤ q at hq
  have ratio : q * (2*r.totient) ≤ r := Nat.div_mul_le_self ..
  refine ⟨q-1,r,y,by omega,hr,hy,divides,?_,shape,?_⟩
  · rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
    nlinarith only [ratio]
  · intro p hp high residue _
    have hit : p ∣ X-d := by
      rw [← residue]
      exact Nat.dvd_sub_mod X
    have pos : 0 < X-d := by omega
    exact convertBudget (X-1) (X-d) p (q-1) hp pos (by omega)
      (bound p (Nat.mem_primeFactors.mpr ⟨hp,hit,pos.ne'⟩) high)

end OMA.R_Erdos396_erdos_396_R4_H2_R4_H2_R2_H2_R2
