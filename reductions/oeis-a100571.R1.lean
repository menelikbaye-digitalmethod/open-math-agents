import OMAStatements.S_oeis_a100571

/-! For 512, starting at prime 67 or later makes the entire sum too large.
Checking the earlier starting positions excludes all remaining representations.
For the other cubes through 24³, explicit prime blocks provide witnesses. -/
namespace OMA.R_oeis_a100571_R1
open OMA.S_oeis_a100571

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
private theorem initial (m : ℕ) (hm : 1 < m) (bound : m ≤ 24) :
    IsCubeConsecPrimeSum m ↔ m ≠ 8 := by
  let p : ℕ → ℕ := fun j => ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137] : List ℕ).getD j 0
  let start : ℕ → ℕ := fun j => ([0, 0, 1, 1, 2, 2, 2, 2, 0, 1, 7, 3, 8, 3, 9, 1, 8, 5, 1, 7, 3, 12, 1, 3, 4] : List ℕ).getD j 0
  have indices : ∀ j : Fin 33, (p j).Prime ∧ Nat.count Nat.Prime (p j) = j.val := by decide +kernel
  have lookup (j : ℕ) (hj : j < 33) : Nat.nth Nat.Prime j = p j := by
    obtain ⟨hp,hc⟩ := indices ⟨j,hj⟩
    calc
      Nat.nth Nat.Prime j = Nat.nth Nat.Prime (Nat.count Nat.Prime (p j)) := congrArg _ hc.symm
      _ = p j := Nat.nth_count hp
  have block (i k : ℕ) (hk : i+k ≤ 33) :
      (∑ j ∈ Finset.range k, Nat.nth Nat.Prime (i+j)) = ∑ j ∈ Finset.range k, p (i+j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact lookup _ (by have := Finset.mem_range.mp hj; omega)
  have certified (x : ℕ) (hx : x ∈ ([5, 19, 41, 89, 163, 271, 631, 677, 1103, 1237, 1879, 2053, 3049, 3299, 4229, 5333, 5857, 7219, 7607, 9859, 11117, 12577] : List ℕ)) : x.Prime := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  constructor
  · rintro ⟨i,q,hq,hlarge,heq⟩ rfl
    change Nat.nth Nat.Prime (i+8-2) < q at hlarge
    change 512 = (∑ j ∈ Finset.range 7, Nat.nth Nat.Prime (i+j)) + q at heq
    by_cases hi : 18 ≤ i
    · have lower (j : ℕ) : 67 ≤ Nat.nth Nat.Prime (i+j) := by
        have h := (Nat.nth_monotone Nat.infinite_setOfPred_prime) (show 18 ≤ i+j by omega)
        rw [lookup 18 (by decide)] at h
        exact h
      have hs : 7*67 ≤ ∑ j ∈ Finset.range 7, Nat.nth Nat.Prime (i+j) := by
        calc
          7*67 = ∑ _j ∈ Finset.range 7, 67 := by decide
          _ ≤ _ := Finset.sum_le_sum fun j _ => lower j
      have hlast := lower 6
      rw [show i+8-2 = i+6 by omega] at hlarge
      omega
    · have check : ∀ t : Fin 18, let s := ∑ j ∈ Finset.range 7, p (t.val+j)
                              ¬(p (t.val+6) < 512-s ∧ (512-s).Prime) := by decide +kernel
      rw [block i 7 (by omega)] at heq
      rw [lookup _ (by omega)] at hlarge
      apply check ⟨i,by omega⟩
      dsimp only
      rw [show 512 - (∑ j ∈ Finset.range 7, p (i+j)) = q by omega]
      exact ⟨by simpa [show i+8-2 = i+6 by omega] using hlarge,hq⟩
  · intro h8
    have check : ∀ n : Fin 25, 1 < n.val → n.val ≠ 8 →
        let i := start n
        let s := ∑ j ∈ Finset.range (n.val-1), p (i+j)
        i+n.val ≤ 33+1 ∧ s ≤ n.val^3 ∧ p (i+n.val-2) < n.val^3-s ∧ (n.val^3-s) ∈ ([5, 19, 41, 89, 163, 271, 631, 677, 1103, 1237, 1879, 2053, 3049, 3299, 4229, 5333, 5857, 7219, 7607, 9859, 11117, 12577] : List ℕ) := by
      decide +kernel
    obtain ⟨hs,hle,hlt,hp⟩ := check ⟨m,by omega⟩ hm h8
    let i := start m
    let s := ∑ j ∈ Finset.range (m-1), p (i+j)
    change i+m ≤ 33+1 at hs
    change s ≤ m^3 at hle
    refine ⟨i,m^3-s,certified _ hp,?_,?_⟩
    · rw [lookup _ (by omega)]
      exact hlt
    · rw [block _ _ (by omega)]
      change m^3 = s + (m^3-s)
      omega

/-- Search for a prime complement for the remaining even cube roots. -/
def H1 : Prop := ∀ m : ℕ, 25 ≤ m → m % 2 = 0 →
  ∃ i : ℕ, let s := ∑ j ∈ Finset.range (m-1), Nat.nth Nat.Prime (i+j)
           s + Nat.nth Nat.Prime (i+m-2) < m^3 ∧ (m^3-s).Prime

/-- Search for a prime complement for the remaining odd cube roots. -/
def H2 : Prop := ∀ m : ℕ, 25 ≤ m → m % 2 = 1 →
  ∃ i : ℕ, let s := ∑ j ∈ Finset.range (m-1), Nat.nth Nat.Prime (i+j)
           s + Nat.nth Nat.Prime (i+m-2) < m^3 ∧ (m^3-s).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100571.main := by
  intro even odd m hm
  by_cases h : m ≤ 24
  · exact initial m hm h
  constructor
  · omega
  · intro _
    obtain ⟨i, hi, hp⟩ := (show m % 2 = 0 ∨ m % 2 = 1 by omega).elim
      (even m (by omega)) (odd m (by omega))
    refine ⟨i,_,hp,by omega,by omega⟩

end OMA.R_oeis_a100571_R1
