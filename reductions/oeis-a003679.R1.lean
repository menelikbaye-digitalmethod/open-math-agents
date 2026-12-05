import OMAStatements.S_oeis_a003679

namespace OMA.R_oeis_a003679_R1
open OMA.S_oeis_a003679
open scoped Pointwise

private theorem twice (k : ℕ) : 2 * pent k + 1*k = 3*k*k := by
  cases k with
  | zero => decide
  | succ k =>
    have sub : 3*(k+1)-1 = 3*k+2 := by omega
    have even : 2 ∣ (k+1)*(3*k+2) := by
      obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' k
      · exact ⟨(2*j+1)*(3*j+1), by ring⟩
      · exact ⟨(j+1)*(3*(2*j+1)+2), by ring⟩
    unfold pent
    rw [sub]
    nlinarith [Nat.div_mul_cancel even]

private theorem bound (k : ℕ) : k*k ≤ pent k := by
  cases k with
  | zero => decide
  | succ k =>
    have h := twice (k+1)
    nlinarith [Nat.mul_le_mul_left (k+1) (show 1 ≤ k+1 by omega)]

/-- Completing the square keeps the negative coordinate of the zeroth term. -/
private lemma square (k : ℕ) :
    (6*(k:ℤ)-1)^2 = 24*(pent k:ℤ)+1 := by
  have h : 2*(pent k:ℤ)+1*(k:ℤ) = 3*(k:ℤ)*k := by exact_mod_cast twice k
  nlinarith


private lemma decode {x : ℤ} (h : (-1 ≤ x ∧ 6 ∣ x+1)) : ∃ k : ℕ, x = 6*(k:ℤ)-1 := by
  obtain ⟨lower,j,hj⟩ := h
  exact ⟨j.toNat,by omega⟩

private lemma ternary (n : ℕ) :
    (∃ a b c : ℕ, n = pent a + pent b + pent c) ↔
    ∃ x y z : ℤ, (-1 ≤ x ∧ 6 ∣ x+1) ∧ (-1 ≤ y ∧ 6 ∣ y+1) ∧ (-1 ≤ z ∧ 6 ∣ z+1) ∧
      24*(n:ℤ)+3 = x^2+y^2+z^2 := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    have valid (k : ℕ) : (-1 ≤ 6*(k:ℤ)-1 ∧ (6:ℤ) ∣ (6*(k:ℤ)-1)+1) := ⟨by omega,k,by ring⟩
    exact ⟨_,_,_,valid a,valid b,valid c,by push_cast; nlinarith [square a,square b,square c]⟩
  · rintro ⟨x,y,z,hx,hy,hz,eq⟩
    obtain ⟨a,rfl⟩ := decode hx
    obtain ⟨b,rfl⟩ := decode hy
    obtain ⟨c,rfl⟩ := decode hz
    refine ⟨a,b,c,?_⟩
    have e : (n:ℤ) = (pent a:ℤ)+pent b+pent c := by nlinarith [square a,square b,square c]
    exact_mod_cast e


private lemma sumset {n : ℕ} (small : n ≤ 33066) :
    let values := (Finset.range ((33066:ℕ).sqrt+1)).image pent
    n ∈ values + values + values ↔ ∃ a b c : ℕ, n = pent a + pent b + pent c := by
  let values := (Finset.range ((33066:ℕ).sqrt+1)).image pent
  change n ∈ values + values + values ↔ _
  constructor
  · rintro hn
    obtain ⟨u,hu,w,hw,rfl⟩ := Finset.mem_add.mp hn
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨a,b,c,rfl⟩
  · rintro ⟨a,b,c,rfl⟩
    have mem (k : ℕ) (hk : pent k ≤ 33066) : pent k ∈ values :=
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ((bound k).trans hk))),rfl⟩
    exact Finset.add_mem_add (Finset.add_mem_add (mem a (by omega)) (mem b (by omega))) (mem c (by omega))


/-- The finite calculation uses only polygonal indices through the square root of 33066. -/
def H1 : Prop :=
  let v := (Finset.range ((33066:ℕ).sqrt+1)).image pent
  let finiteExceptions := Finset.Icc 1 33066 \ (v + v + v)
  finiteExceptions.card = 210 ∧ 33066 ∈ finiteExceptions

/-- Represent the shifted integers by three squares in the indicated residue class and half-line. -/
def H2 : Prop := ∀ n : ℕ, 33066 < n → ∃ x y z : ℤ, (-1 ≤ x ∧ 6 ∣ x+1) ∧ (-1 ≤ y ∧ 6 ∣ y+1) ∧ (-1 ≤ z ∧ 6 ∣ z+1) ∧
    24*(n:ℤ)+3 = x^2+y^2+z^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003679.main := by
  intro finiteCheck tail
  let values := (Finset.range ((33066:ℕ).sqrt+1)).image pent
  let exceptions := Finset.Icc 1 33066 \ (values + values + values)
  have eq : NotSum3 = (exceptions : Set ℕ) := by
    ext n
    change ¬ (∃ a b c : ℕ, n = pent a + pent b + pent c) ↔ n ∈ Finset.Icc 1 33066 \ (values + values + values)
    rw [Finset.mem_sdiff,Finset.mem_Icc]
    by_cases small : n ≤ 33066
    · have iffSum : n ∈ values + values + values ↔ ∃ a b c, n = pent a + pent b + pent c := sumset small
      rw [iffSum]
      constructor
      · intro h
        have nonzero : n ≠ 0 := by
          rintro rfl
          exact h ⟨0,0,0,rfl⟩
        exact ⟨⟨by omega,small⟩,h⟩
      · exact fun h => h.2
    · have rep := (ternary n).mpr (tail n (by omega))
      simp_all
  rw [eq]
  refine ⟨by simpa using finiteCheck.1,exceptions.finite_toSet,finiteCheck.2,?_⟩
  intro n hn
  exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp (show n ∈ exceptions from hn)).1).2

end OMA.R_oeis_a003679_R1
