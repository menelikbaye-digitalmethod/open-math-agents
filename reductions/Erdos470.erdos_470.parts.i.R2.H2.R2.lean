import OMAReductions.R_Erdos470_erdos_470_parts_i_R2

/-! A small positive excess cannot be represented if every divisor allowed by
coprimality already misses it. Four pairs of moduli and excesses give
finite certificates. Only an arithmetic divisor-sum equality remains.
The parent core-gap formulation is due to @DevinWatson. -/
namespace OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2

def H1 : Prop :=
  ∀ n M E : ℕ, n.Coprime M → ∀ S ⊆ n.divisors, (∑ d ∈ S, d) = E →
    S ⊆ (Finset.range (E+1)).filter (fun d => d.Coprime M)

def H2 : Prop :=
  ∃ n M E : ℕ,
    ((M=6 ∧ E=10) ∨ (M=78 ∧ E=14) ∨ (M=30 ∧ E=22) ∨ (M=210 ∧ E=26)) ∧
    n.Coprime M ∧ (∑ d ∈ n.divisors, d) = 2*n+E

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_parts_i_R2.H2 := by
  intro small hit
  obtain ⟨n,M,E,pair,cop,balance⟩ := hit
  have certified : 0<E ∧ 2 ∣ M ∧
      ∀ S ∈ ((Finset.range (E+1)).filter (fun d => d.Coprime M)).powerset,
        (∑ d ∈ S, d) ≠ E := by
    rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  have oddN : Odd n := Nat.coprime_two_right.mp (cop.coprime_dvd_right certified.2.1)
  refine ⟨n,1,E,oddN,by decide,by simp,certified.1,?_,by simp,?_⟩
  · simpa using balance
  · intro S sub equal
    exact certified.2.2 S (Finset.mem_powerset.mpr (small n M E cop S sub equal)) equal

end OMA.R_Erdos470_erdos_470_parts_i_R2_H2_R2
