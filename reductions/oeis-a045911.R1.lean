import OMAStatements.S_oeis_a045911

/-! In a representation n = c³ + p where p divides c, the original
search over cube bases collapses to a test of the prime divisors of n.
For each prime divisor p, the remainder modulo p³ must be p and the
quotient must itself be a cube. The other representations have p ∤ c. -/
namespace OMA.R_oeis_a045911_R1
open OMA.S_oeis_a045911

private theorem quotient_test {n p : ℕ} (hp : p.Prime) :
    (∃ t : ℕ, n = (p*t)^3+p) ↔ n % p^3 = p ∧ IsCube (n / p^3) := by
  have hp3 : 0 < p^3 := pow_pos hp.pos _
  have hp_lt : p < p^3 := by
    have h := hp.two_le
    nlinarith [Nat.mul_le_mul_left (p*p) h, Nat.mul_le_mul_left p h]
  constructor
  · rintro ⟨t,rfl⟩
    rw [show (p*t)^3+p = p + p^3*t^3 by ring]
    constructor
    · simp [Nat.mod_eq_of_lt hp_lt]
    · refine ⟨t,?_⟩
      simp [Nat.add_mul_div_left _ _ hp3, Nat.div_eq_of_lt hp_lt]
  · rintro ⟨hr,t,ht⟩
    refine ⟨t,?_⟩
    calc
      n = n % p^3 + p^3*(n / p^3) := (Nat.mod_add_div _ _).symm
      _ = (p*t)^3+p := by rw [hr,ht]; ring

private theorem representation (n : ℕ) : CubePlusPrime n ↔
    (∃ c : ℕ, c^3 < n ∧ (n-c^3).Prime ∧ ¬ (n-c^3) ∣ c) ∨
    ∃ p ∈ n.primeFactors, n % p^3 = p ∧ IsCube (n / p^3) := by
  constructor
  · rintro ⟨c,p,hp,hn⟩
    by_cases h : p ∣ c
    · right
      obtain ⟨t,ht⟩ := h
      have he : n = (p*t)^3+p := by rw [hn,ht]
      have hd : p ∣ n := by
        rw [he]
        exact dvd_add (by exact ⟨p^2*t^3,by ring⟩) (dvd_refl p)
      exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,by have := hp.pos; omega⟩,(quotient_test hp).mp ⟨t,he⟩⟩
    · left
      have he : n - c^3 = p := by omega
      exact ⟨c,by have := hp.pos; omega,he.symm ▸ hp,he.symm ▸ h⟩
  · rintro (⟨c,hc,hp,_⟩ | ⟨p,hm,hr⟩)
    · exact ⟨c,n-c^3,hp,by omega⟩
    · have hp := (Nat.mem_primeFactors.mp hm).1
      obtain ⟨t,ht⟩ := (quotient_test hp).mpr hr
      exact ⟨p*t,p,hp,ht⟩

/-- No prime divisor passes the remainder test, leaving only prime complements
which do not divide the cube base. -/
def H1 : Prop := {n : ℕ | ¬ IsCube n ∧
  (∀ p ∈ n.primeFactors, n % p^3 ≠ p) ∧
  ¬ (∃ c : ℕ, c^3 < n ∧ (n-c^3).Prime ∧ ¬ (n-c^3) ∣ c)}.Finite

/-- At least one prime divisor passes the remainder test. Retain only
those inputs for which all of the corresponding cube tests fail. -/
def H2 : Prop := {n : ℕ | ¬ IsCube n ∧
  (∃ p ∈ n.primeFactors, n % p^3 = p) ∧
  (∀ p ∈ n.primeFactors, n % p^3 = p → ¬ IsCube (n / p^3)) ∧
  ¬ (∃ c : ℕ, c^3 < n ∧ (n-c^3).Prime ∧ ¬ (n-c^3) ∣ c)}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045911.main := by
  intro h1 h2
  apply (h1.union h2).subset
  rintro n ⟨hc,hn⟩
  have h := fun a => hn ((representation n).mpr a)
  by_cases hits : ∃ p ∈ n.primeFactors, n % p^3 = p
  · right
    exact ⟨hc,hits,fun p hp hr hq => h (Or.inr ⟨p,hp,hr,hq⟩),fun hw => h (Or.inl hw)⟩
  · left
    exact ⟨hc,fun p hp hr => hits ⟨p,hp,hr⟩,fun hw => h (Or.inl hw)⟩

end OMA.R_oeis_a045911_R1
