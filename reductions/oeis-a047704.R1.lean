import OMAStatements.S_oeis_a047704

namespace OMA.R_oeis_a047704_R1
open OMA.S_oeis_a047704

/-- Doubling all the summands' cube roots preserves their number. -/
private theorem scale {k n : ℕ} (h : isSumOfKCubes k n) (e : ℕ) :
    isSumOfKCubes k (8^e*n) := by
  obtain ⟨a,ha,hn⟩ := h
  refine ⟨fun i => 2^e*a i,fun i => Nat.mul_pos (by positivity) (ha i),?_⟩
  rw [hn, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow, ← pow_mul, Nat.mul_comm e 3, pow_mul]
  rfl

private theorem exclude {n h : ℕ} (hn : needsFiveCubes n)
    (lo : 1 ≤ h) (hi : h ≤ 4) : ¬ isSumOfKCubes h n := by
  rcases hn with ⟨_,n4,n3,n2,n1⟩
  interval_cases h <;> assumption

/-- Only finitely many integers indivisible by eight generate a ray with an exceptional term. -/
def H1 : Prop := Set.Finite {m : ℕ | ¬ (8 ∣ m) ∧ ∃ e : ℕ, needsFiveCubes (8^e*m)}

/-- Each exceptional ray eventually admits a representation with at most four positive cubes. -/
def H2 : Prop := ∀ m e : ℕ, ¬ (8 ∣ m) → needsFiveCubes (8^e*m) →
    ∃ j h : ℕ, 1 ≤ h ∧ h ≤ 4 ∧ isSumOfKCubes h (8^j*m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047704.main := by
  intro h1 h2
  let cores := {m : ℕ | ¬ (8 ∣ m) ∧ ∃ e : ℕ, needsFiveCubes (8^e*m)}
  have hc : cores.Finite := h1
  let ray := fun m : ℕ => {e : ℕ | needsFiveCubes (8^e*m)}
  have finiteRay (m : ℕ) (hm : m ∈ cores) : (ray m).Finite := by
    obtain ⟨hm8,e,he⟩ := hm
    obtain ⟨j,h,lo,hi,hj⟩ := h2 m e hm8 he
    apply (Set.finite_lt_nat j).subset
    intro t ht
    change t < j
    by_contra! le
    obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le le
    apply exclude ht lo hi
    rw [ed, Nat.add_comm j d, pow_add, mul_assoc]
    exact scale hj d
  have unionFinite : (⋃ m ∈ cores, (fun e : ℕ => 8^e*m) '' ray m).Finite :=
    hc.biUnion (fun m hm => (finiteRay m hm).image _)
  apply unionFinite.subset
  intro n hn
  have nz : n ≠ 0 := by
    obtain ⟨a,ha,eqn⟩ := hn.1
    have le := Finset.single_le_sum (f := fun i : Fin 5 => (a i)^3)
      (fun i _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 5))
    have pos := pow_pos (ha 0) 3
    omega
  obtain ⟨e,m,hm,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz 8 (by decide)
  rw [eqn] at hn ⊢
  exact Set.mem_iUnion₂_of_mem (show m ∈ cores from ⟨hm,e,hn⟩) ⟨e,hn,rfl⟩

end OMA.R_oeis_a047704_R1
