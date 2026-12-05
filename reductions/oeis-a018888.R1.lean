import OMAStatements.S_oeis_a018888

namespace OMA.R_oeis_a018888_R1
open OMA.S_oeis_a018888
open scoped Pointwise

/-- Below 455 only the eight cube roots from zero through seven can occur. -/
private lemma bounded {n : ℕ} (small : n ≤ 454) :
    SumSevenCubes n ↔ n ∈ (7:ℕ) • ((Finset.range 8).image (fun i : ℕ => i^3)) := by
  let cubes := (Finset.range 8).image (fun i : ℕ => i^3)
  change SumSevenCubes n ↔ n ∈ ((7 • cubes : Finset ℕ) : Set ℕ)
  rw [Finset.coe_nsmul, Set.mem_nsmul_iff_sum]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun i => (f i)^3,?_,hf.symm⟩
    intro i
    have le : (f i)^3 ≤ n := by
      rw [hf]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le ((f j)^3)) (Finset.mem_univ i)
    have lt : f i < 8 := by
      by_contra! ge
      have big : (8:ℕ)^3 ≤ (f i)^3 := by gcongr
      omega
    exact Finset.mem_image.mpr ⟨f i,Finset.mem_range.mpr lt,rfl⟩
  · rintro ⟨f,mem,sum⟩
    have roots (i : Fin 7) : ∃ j : ℕ, j^3 = f i := by
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show f i ∈ cubes from mem i)
      exact ⟨j,hj⟩
    choose g hg using roots
    exact ⟨g,by simpa only [hg] using sum.symm⟩

private lemma scale {n : ℕ} (h : SumSevenCubes n) : SumSevenCubes (8*n) := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨fun i => 2*f i,?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Scaling alone misses multiples of entries in the exceptional list.
Each such multiple has its own seven-cube certificate. -/
private lemma repair {n : ℕ} (h : n ∈ ({15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454} : Set ℕ)) : SumSevenCubes (8*n) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨![0, 0, 1, 1, 3, 3, 4], by decide⟩
  · exact ⟨![0, 0, 2, 2, 2, 3, 5], by decide⟩
  · exact ⟨![0, 1, 1, 3, 3, 4, 4], by decide⟩
  · exact ⟨![0, 1, 1, 1, 3, 3, 7], by decide⟩
  · exact ⟨![0, 1, 1, 2, 6, 7, 7], by decide⟩
  · exact ⟨![0, 1, 1, 1, 1, 1, 11], by decide⟩
  · exact ⟨![0, 1, 3, 7, 7, 7, 7], by decide⟩
  · exact ⟨![0, 1, 1, 1, 3, 9, 9], by decide⟩
  · exact ⟨![0, 1, 1, 2, 7, 7, 10], by decide⟩
  · exact ⟨![0, 1, 1, 3, 3, 4, 12], by decide⟩
  · exact ⟨![0, 1, 1, 6, 7, 7, 10], by decide⟩
  · exact ⟨![1, 1, 2, 6, 7, 7, 10], by decide⟩
  · exact ⟨![0, 0, 4, 7, 7, 7, 11], by decide⟩
  · exact ⟨![0, 0, 0, 5, 5, 11, 11], by decide⟩
  · exact ⟨![0, 0, 3, 4, 7, 9, 13], by decide⟩
  · exact ⟨![0, 0, 5, 5, 8, 11, 11], by decide⟩
  · exact ⟨![0, 1, 3, 4, 7, 10, 13], by decide⟩

/-- A finite sumset calculation for the exceptional list below 455. -/
def H1 : Prop := Finset.range 455 \ ((7:ℕ) • ((Finset.range 8).image fun i : ℕ => i^3)) =
    ({15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454} : Finset ℕ)

/-- The unbounded part only needs integers indivisible by eight. -/
def H2 : Prop := ∀ n : ℕ, 454 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a018888.main := by
  intro finiteCheck primitive
  let bad : Set ℕ := {15, 22, 23, 50, 114, 167, 175, 186, 212, 231, 238, 239, 303, 364, 420, 428, 454}
  have small {n : ℕ} (hn : n ≤ 454) : ¬ SumSevenCubes n ↔ n ∈ bad := by
    have h := Finset.ext_iff.mp finiteCheck n
    rw [Finset.mem_sdiff,Finset.mem_range] at h
    have val : n < 455 := by omega
    simpa only [val,true_and,← bounded hn,Finset.mem_insert,Finset.mem_singleton,
      bad,Set.mem_insert_iff,Set.mem_singleton_iff] using h
  have coverage (n : ℕ) (notBad : n ∉ bad) : SumSevenCubes n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases low : n ≤ 454
      · exact Classical.byContradiction fun hn => notBad ((small low).mp hn)
      by_cases mult : 8 ∣ n
      · obtain ⟨m,rfl⟩ := mult
        by_cases exception : m ∈ bad
        · exact repair exception
        · exact scale (ih m (by omega) exception)
      · exact primitive n (by omega) mult
  change {n : ℕ | ¬ SumSevenCubes n} = bad
  ext n
  change ¬ SumSevenCubes n ↔ n ∈ bad
  constructor
  · exact fun no => Classical.byContradiction (fun h => no (coverage n h))
  · intro hn
    have low : n ≤ 454 := by
      simp only [bad,Set.mem_insert_iff,Set.mem_singleton_iff] at hn
      omega
    exact (small low).mpr hn

end OMA.R_oeis_a018888_R1
