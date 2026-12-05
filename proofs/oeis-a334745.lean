import OMAStatements.S_oeis_a334745
import Mathlib.Tactic

/-!
Each side of ring `r+1` consists of the interior entries of Pascal row `r+1`
followed by its final 1. The even and odd table rows split the same four
copies at different positions. The final induction keeps track of the
unused interior entries after each complete ring.
-/

open OMA.S_oeis_a334745

namespace SpiralComparison

private theorem offRing (r : ℕ) (u v : ℤ) (h : u.natAbs + v.natAbs ≠ r) :
    wave r u v = 0 := by
  cases r with
  | zero =>
    have : ¬ (u = 0 ∧ v = 0) := by rintro ⟨rfl, rfl⟩; exact h rfl
    simp [wave, this]
  | succ r => simp [wave, h]

private theorem rotate (r : ℕ) (u v : ℤ) : wave r v (-u) = wave r u v := by
  induction r generalizing u v with
  | zero => simp [wave, and_comm]
  | succ r ih =>
    simp only [wave, Int.natAbs_neg, Nat.add_comm v.natAbs u.natAbs]
    split
    · rw [show -u-1 = -(u+1) by omega, show -u+1 = -(u-1) by omega]
      rw [ih u (v-1), ih u (v+1), ih (u+1) v, ih (u-1) v]
      omega
    · rfl

private theorem quadrant (r u v : ℕ) (h : u+v = r) :
    wave r u v = r.choose u := by
  induction r generalizing u v with
  | zero =>
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 0 := by omega
    decide
  | succ r ih =>
    have axis : wave (r+1) (r+1 : ℕ) 0 = 1 := by
      have a := ih r 0 (by omega)
      have b := offRing r ((r+2 : ℕ) : ℤ) 0 (by change r+2+0 ≠ r; omega)
      have c := offRing r ((r+1 : ℕ) : ℤ) (-1) (by change r+1+1 ≠ r; omega)
      have d := offRing r ((r+1 : ℕ) : ℤ) 1 (by change r+1+1 ≠ r; omega)
      simp only [Nat.cast_zero, Nat.choose_self] at a
      rw [wave, if_pos (by change r+1+0 = r+1; omega)]
      rw [show ((r+1 : ℕ) : ℤ)-1 = (r : ℤ) by omega,
        show ((r+1 : ℕ) : ℤ)+1 = ((r+2 : ℕ) : ℤ) by omega, a, b]
      change 1+0+wave r _ (-1)+wave r _ 1 = 1
      rw [c, d]
    cases u with
    | zero =>
      obtain rfl : v = r+1 := by omega
      simpa only [Nat.cast_zero, Nat.choose_zero_right, neg_zero] using
        (rotate (r+1) 0 (r+1 : ℕ)).symm.trans (by simpa only [neg_zero] using axis)
    | succ i =>
      cases v with
      | zero =>
        obtain rfl : i = r := by omega
        simpa using axis
      | succ j =>
        have a := ih i (j+1) (by omega)
        have b := ih (i+1) j (by omega)
        have c := offRing r ((i+2 : ℕ) : ℤ) (j+1 : ℕ) (by change i+2+(j+1) ≠ r; omega)
        have d := offRing r (i+1 : ℕ) ((j+2 : ℕ) : ℤ) (by change i+1+(j+2) ≠ r; omega)
        rw [wave, if_pos (by exact h), Nat.choose_succ_succ]
        rw [show ((i+1 : ℕ) : ℤ)-1 = (i : ℤ) by omega,
          show ((j+1 : ℕ) : ℤ)-1 = (j : ℤ) by omega,
          show ((i+1 : ℕ) : ℤ)+1 = ((i+2 : ℕ) : ℤ) by omega,
          show ((j+1 : ℕ) : ℤ)+1 = ((j+2 : ℕ) : ℤ) by omega, a, b, c, d]
        simp only [Nat.succ_eq_add_one, Nat.add_zero]

private def EvenRows (r : ℕ) : Prop := ∀ j < r,
  table (2*r) j = r.choose j ∧ table (2*r) (r+j) = r.choose j

private theorem oddLeft (r : ℕ) (he : EvenRows r) (j : ℕ) (hj : j ≤ r) :
    table (2*r+1) j = r.choose j := by
  rw [table]
  by_cases hz : j = 0
  · subst j; simp
  · rw [if_neg hz, if_neg (by omega : j+1 ≠ 2*r+1),
        if_pos (by omega : (2*r+1)%2 = 1), if_pos (by omega : j ≤ (2*r+1)/2)]
    by_cases hlt : j < r
    · exact (he j hlt).1
    · obtain rfl : j = r := by omega
      simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.choose_self] using
        (he 0 (by omega)).2

private theorem evenNext (r : ℕ) (he : EvenRows r) : EvenRows (r+1) := by
  intro j hj
  have entry (i : ℕ) (hi : i = j ∨ i = r+1+j) :
      table (2*(r+1)) i = (r+1).choose j := by
    rw [show 2*(r+1) = (2*r+1)+1 by omega, table]
    have half : (2*r+1+1)/2 = r+1 := by omega
    have parity : (2*r+1+1)%2 ≠ 1 := by omega
    have last : (2*r+1+1+1)/2 = r+1 := by omega
    have idx : (if i < r+1 then i else i-(r+1)) = j := by split <;> omega
    simp only [if_neg parity, half, idx, last]
    split_ifs with hzero hend hk
    · obtain rfl : j = 0 := by omega
      simp
    · obtain rfl : j = r := by omega
      simp [Nat.choose_succ_self_right]
    · rw [hk, Nat.choose_zero_right]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Nat.succ_sub_one, oddLeft r he k (by omega), oddLeft r he (k+1) (by omega)]
      rfl
  exact ⟨entry j (Or.inl rfl), entry _ (Or.inr rfl)⟩

private theorem evenRows (r : ℕ) : EvenRows r := by
  induction r with
  | zero => intro j hj; omega
  | succ r ih => exact evenNext r ih

private theorem oddRight (r j : ℕ) (hj : 0 < j) (hr : j ≤ r) :
    table (2*r+1) (r+j) = (r+1).choose j := by
  rw [table]
  have hp : (2*r+1)%2 = 1 := by omega
  have hh : (2*r+1)/2 = r := by omega
  have hl : (2*r+1+1)/2 = r+1 := by omega
  simp only [if_pos hp, hh, hl, if_neg (show ¬r+j ≤ r by omega),
    if_neg (show r+j ≠ 0 by omega)]
  split_ifs with h
  · obtain rfl : j = r := by omega
    simp [Nat.choose_succ_self_right]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [show r+k.succ-1 = r+k by omega, (evenRows r k (by omega)).2,
      (evenRows r (k+1) (by omega)).2]
    rfl

/-- Interior entries of Pascal row r+1, omitting both ends. -/
private def interior (r : ℕ) : List ℕ :=
  (List.range r).map fun j => (r+1).choose (j+1)

private def block (r : ℕ) : List ℕ := (List.range r).map (Nat.choose r)

private theorem block_succ (r : ℕ) : block (r+1) = 1 :: interior r := by
  simp [block, List.range_succ_eq_map, interior, List.map_map, Function.comp_def]

private theorem rowEven (r : ℕ) :
    (List.range (2*r)).map (table (2*r)) = block r ++ block r := by
  rw [show List.range (2*r) = List.range r ++ (List.range r).map (r+·) by
    simpa only [two_mul] using (List.range_add (n := r) (m := r))]
  rw [List.map_append, List.map_map]
  congr 1
  · exact List.map_congr_left fun j hj => (evenRows r j (List.mem_range.mp hj)).1
  · exact List.map_congr_left fun j hj => (evenRows r j (List.mem_range.mp hj)).2

private theorem rowOdd (r : ℕ) :
    (List.range (2*r+1)).map (table (2*r+1)) = (block r ++ [1]) ++ interior r := by
  rw [show List.range (2*r+1) = List.range (r+1) ++ (List.range r).map (r+1+·) by
    convert (List.range_add (n := r+1) (m := r)) using 2; omega]
  rw [List.map_append, List.map_map]
  congr 1
  · rw [List.range_succ, List.map_append, List.map_singleton, oddLeft r (evenRows r) r (by omega),
        Nat.choose_self]
    congr 1
    exact List.map_congr_left fun j hj => oddLeft r (evenRows r) j (by have := List.mem_range.mp hj; omega)
  · apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    change table (2*r+1) (r+1+j) = (r+1).choose (j+1)
    rw [show r+1+j = r+(j+1) by omega]
    exact oddRight _ _ (by omega) (by omega)

private theorem oneEdge (r : ℕ) :
    edge (r+1) (wave (r+1)) = interior r ++ [1] := by
  unfold edge
  have entries : (List.range (r+1)).map (fun j =>
      wave (r+1) (j+1 : ℕ) (r+1-(j+1) : ℕ)) =
      (List.range (r+1)).map (fun j => (r+1).choose (j+1)) :=
    List.map_congr_left fun j hj => quadrant _ _ _ (by have := List.mem_range.mp hj; omega)
  rw [entries, List.range_succ, List.map_append, List.map_singleton, Nat.choose_self]
  rfl

private theorem ring (r : ℕ) :
    let side := interior r ++ [1]
    spiral (r+1) = spiral r ++ side ++ side ++ side ++ side := by
  dsimp only
  rw [spiral]
  have h₁ (u v : ℤ) := rotate (r+1) u v
  have h₂ (u v : ℤ) : wave (r+1) (-u) (-v) = wave (r+1) u v :=
    (h₁ v (-u)).trans (h₁ u v)
  have h₃ (u v : ℤ) : wave (r+1) (-v) u = wave (r+1) u v := by
    simpa only [neg_neg] using (h₁ (-u) (-v)).trans (h₂ u v)
  simp only [h₁, h₃, oneEdge]

private theorem completeRows (r : ℕ) : rows (2*r+1) = spiral r ++ interior r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2*(r+1)+1 = ((2*r+1)+1)+1 by omega, rows, rows, ih,
      show 2*r+1+1 = 2*(r+1) by omega, rowEven, rowOdd, ring, block_succ]
    simp [List.append_assoc]

end SpiralComparison

theorem OMA.solution : type_of% @OMA.S_oeis_a334745.main := by
  intro r
  exact ⟨_, (SpiralComparison.completeRows r).symm⟩
