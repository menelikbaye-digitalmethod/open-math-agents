import OMAReductions.R_oeis_a326406_R1

-- Credit: @lania980
-- Reduce each neighbor to its row and column modulo four. Residues distinguish
-- cells within a three-by-three window. Exactly four of its eight positions
-- have odd labels in the infinite periodic pattern.
namespace ZigzagPrimeBound
open Finset OMA.S_oeis_a326406

private def neighbors (r c : ℕ) :=
  ((Icc (r-1) (r+1) ×ˢ Icc (c-1) (c+1)).filter
    (fun p => p ≠ (r,c) ∧ (val p.1 p.2).Prime))

private def pattern (r c : ℕ) :=
  ((range 4 ×ˢ range 4).filter fun p =>
    p.1 ≠ (r+2)%4 ∧ p.2 ≠ (c+2)%4 ∧ p ≠ (r,c) ∧ val p.1 p.2 % 2 = 1)

private theorem pattern_bound : ∀ r c : Fin 4, (pattern r.val c.val).card ≤ 4 := by
  decide +kernel

private theorem period (x y : ℕ) : val x y % 2 = val (x%4) (y%4) % 2 := by
  have hx : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
  have hy : y ≡ y%4 [MOD 4] := by simp [Nat.ModEq]
  have hsum := hx.add hy
  have hproduct := hsum.mul (hsum.add (Nat.ModEq.refl 1))
  change (x+y)*(x+y+1)%4 = (x%4+y%4)*(x%4+y%4+1)%4 at hproduct
  have hpar : (x+y)%2 = (x%4+y%4)%2 := by omega
  unfold OMA.S_oeis_a326406.val
  rw [hpar]
  split <;> omega

private theorem large_bound (r c : ℕ) (high : 4 ≤ r+c) : (neighbors r c).card ≤ 4 := by
  let reduce : ℕ × ℕ → ℕ × ℕ := fun p => (p.1%4,p.2%4)
  have maps : Set.MapsTo reduce (neighbors r c) (pattern (r%4) (c%4)) := by
    rintro ⟨x,y⟩ hp
    change (x,y) ∈ neighbors r c at hp
    simp only [neighbors, mem_filter, mem_product, mem_Icc] at hp
    obtain ⟨⟨⟨xl,xh⟩,⟨yl,yh⟩⟩, hne, hprime⟩ := hp
    change (x%4,y%4) ∈ pattern (r%4) (c%4)
    simp only [pattern, mem_filter, mem_product, mem_range]
    have hxy : 2 ≤ x+y := by omega
    have hpoly : 4 ≤ (x+y)*(x+y+1) := by nlinarith
    have ht : val x y ≠ 2 := by unfold OMA.S_oeis_a326406.val; omega
    have odd := hprime.eq_two_or_odd.resolve_left ht
    refine ⟨⟨by omega, by omega⟩, by omega, by omega, ?_, (period x y).symm.trans odd⟩
    intro eq
    have ex := congrArg Prod.fst eq
    have ey := congrArg Prod.snd eq
    simp only at ex ey
    apply hne
    exact Prod.ext (by omega) (by omega)
  have inj : ((neighbors r c : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).InjOn reduce := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv eq
    change (x,y) ∈ neighbors r c at hxy
    change (u,v) ∈ neighbors r c at huv
    simp only [neighbors, mem_filter, mem_product, mem_Icc] at hxy huv
    have ex : x%4 = u%4 := congrArg Prod.fst eq
    have ey : y%4 = v%4 := congrArg Prod.snd eq
    exact Prod.ext (by omega) (by omega)
  exact (Finset.card_le_card_of_injOn reduce maps inj).trans
    (pattern_bound ⟨r%4,by omega⟩ ⟨c%4,by omega⟩)

private theorem bound (r c : ℕ) : (neighbors r c).card ≤ 4 := by
  by_cases high : 4 ≤ r+c
  · exact large_bound r c high
  · have small : ∀ i j : Fin 4, i.val+j.val < 4 → (neighbors i.val j.val).card ≤ 4 := by
        decide +kernel
    exact small ⟨r,by omega⟩ ⟨c,by omega⟩ (by change r+c < 4; omega)

end ZigzagPrimeBound

theorem OMA.solution : OMA.R_oeis_a326406_R1.H1 := by
  intro n _
  unfold S_oeis_a326406.a
  split
  · norm_num
  · have h := ZigzagPrimeBound.bound (S_oeis_a326406.row n) (S_oeis_a326406.col n)
    change (_ : ℤ) < 5
    change ((ZigzagPrimeBound.neighbors _ _).card : ℤ) < 5
    omega
