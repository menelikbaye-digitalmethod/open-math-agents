import OMAReductions.R_oeis_a306250_R1

-- Zhi-Wei Sun proposed A306250; ceejcake registered the statement.
-- LordMike proved the finite range in the parent reduction.
namespace OMA.R_oeis_a306250_R1_H2_R1
open OMA.S_oeis_a306250

/-- Oriented representations in the residue class produced by norm-49 rotations. -/
def H1 : Prop := ∀ m : ℕ, ∃ (u : ℤ) (z w : ℕ), (6*u+1)^2+(6*(z:ℤ)+2)^2+(6*(w:ℤ)-2)^2=49*(12*(m:ℤ)+9)

/-- Outside that class, a failure of the first sphere must be covered by the second. -/
def H2 : Prop := ∀ n : ℕ, 50000 < n → n%49 ≠ 36 → ¬ (∃ (u : ℤ) (z w : ℕ), (6*u+1)^2+(6*(z:ℤ)+2)^2+(6*(w:ℤ)-2)^2=12*(n:ℤ)+9) → ∃ x y w : ℕ, (6*(x:ℤ)+1)^2+(6*(y:ℤ)-1)^2+(6*(w:ℤ)-2)^2=12*(n:ℤ)+6

theorem count_pos (n : ℕ) : 0 < a n ↔ ∃ x y z w : ℕ, x*y*z=0 ∧ (x:ℤ)*(3*x+1)+(y:ℤ)*(3*y-1)+(z:ℤ)*(3*z+2)+(w:ℤ)*(3*w-2)=n := by
  unfold a
  rw [Finset.card_pos]
  constructor
  · rintro ⟨⟨x,y,z,w⟩,h⟩
    exact ⟨x,y,z,w,(Finset.mem_filter.mp h).2⟩
  · rintro ⟨x,y,z,w,h,e⟩
    have term (u : ℕ) (b : ℤ) (lo : -2 ≤ b) : (u:ℤ)^2 ≤ u*(3*u+b) := by
      cases u with
      | zero => simp
      | succ u => push_cast; nlinarith [mul_nonneg (show (0:ℤ) ≤ u+1 by positivity) (show (0:ℤ) ≤ 2*u+(2+b) by omega)]
    have bounds := And.intro (term x 1 (by decide)) (And.intro (term y (-1) (by decide)) (And.intro (term z 2 (by decide)) (term w (-2) (by decide))))
    simp only [Int.add_neg_one, Int.reduceNeg] at bounds
    have pick (u : ℕ) (hu : (u:ℤ)^2 ≤ n) : u < n.sqrt+1 := by
      have hh : u*u ≤ n := by exact_mod_cast (by simpa [pow_two] using hu : (u:ℤ)*u ≤ n)
      exact Nat.lt_succ_of_le (Nat.le_sqrt.mpr hh)
    refine ⟨⟨x,y,z,w⟩,Finset.mem_filter.mpr ⟨?_,h,e⟩⟩
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨pick x (by grind),pick y (by grind),pick z (by grind),pick w (by grind)⟩

theorem from_spheres (n : ℕ) (h : (∃ (u : ℤ) (z w : ℕ), (6*u+1)^2+(6*(z:ℤ)+2)^2+(6*(w:ℤ)-2)^2=12*(n:ℤ)+9) ∨ (∃ x y w : ℕ, (6*(x:ℤ)+1)^2+(6*(y:ℤ)-1)^2+(6*(w:ℤ)-2)^2=12*(n:ℤ)+6)) : 0 < a n := by
  apply (count_pos _).mpr
  rcases h with (⟨u,z,w,e⟩|⟨x,y,w,e⟩)
  · cases u with
    | ofNat x => change (6*(x:ℤ)+1)^2+_+_= _ at e; exact ⟨x,0,z,w,by simp,by push_cast at *; nlinarith⟩
    | negSucc y => exact ⟨0,y+1,z,w,by simp,by push_cast at *; simp [Int.negSucc_eq] at e; nlinarith⟩
  · exact ⟨x,y,0,w,by simp,by push_cast; nlinarith⟩
theorem main : H1 → H2 → OMA.R_oeis_a306250_R1.H2 := by
  intro first rest n hn
  apply from_spheres
  by_cases h : n%49=36
  · obtain ⟨u,z,w,e⟩ := first (n/49)
    refine Or.inl ⟨u,z,w,?_⟩
    have eq : n = 49*(n/49)+36 := by omega
    have cast : (n:ℤ) = 49*((n/49:ℕ):ℤ)+36 := by exact_mod_cast eq
    linarith
  · exact or_iff_not_imp_left.mpr (rest n hn h)
end OMA.R_oeis_a306250_R1_H2_R1
