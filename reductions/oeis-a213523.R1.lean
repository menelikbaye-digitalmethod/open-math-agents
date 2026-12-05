import OMAStatements.S_oeis_a213523

namespace OMA.R_oeis_a213523_R1
open OMA.S_oeis_a213523
open scoped Pointwise

private theorem twice (k : ℕ) : 2 * hept k + 3*k = 5*k*k := by
  cases k with
  | zero => decide
  | succ k =>
    have sub : 5*(k+1)-3 = 5*k+2 := by omega
    have even : 2 ∣ (k+1)*(5*k+2) := by
      obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' k
      · exact ⟨(2*j+1)*(5*j+1), by ring⟩
      · exact ⟨(j+1)*(5*(2*j+1)+2), by ring⟩
    unfold hept
    rw [sub]
    nlinarith [Nat.div_mul_cancel even]

private theorem bound (k : ℕ) : k*k ≤ hept k := by
  cases k with
  | zero => decide
  | succ k =>
    have h := twice (k+1)
    nlinarith [Nat.mul_le_mul_left (k+1) (show 1 ≤ k+1 by omega)]

/-- Completing the square keeps the negative coordinate of the zeroth term. -/
private lemma square (k : ℕ) :
    (10*(k:ℤ)-3)^2 = 40*(hept k:ℤ)+9 := by
  have h : 2*(hept k:ℤ)+3*(k:ℤ) = 5*(k:ℤ)*k := by exact_mod_cast twice k
  nlinarith


private lemma decode {x : ℤ} (h : (-3 ≤ x ∧ 10 ∣ x+3)) : ∃ k : ℕ, x = 10*(k:ℤ)-3 := by
  obtain ⟨lower,j,hj⟩ := h
  exact ⟨j.toNat,by omega⟩

private lemma ternary (n : ℕ) :
    (∃ a b c : ℕ, n = hept a + hept b + hept c) ↔
    ∃ x y z : ℤ, (-3 ≤ x ∧ 10 ∣ x+3) ∧ (-3 ≤ y ∧ 10 ∣ y+3) ∧ (-3 ≤ z ∧ 10 ∣ z+3) ∧
      40*(n:ℤ)+27 = x^2+y^2+z^2 := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    have valid (k : ℕ) : (-3 ≤ 10*(k:ℤ)-3 ∧ (10:ℤ) ∣ (10*(k:ℤ)-3)+3) := ⟨by omega,k,by ring⟩
    exact ⟨_,_,_,valid a,valid b,valid c,by push_cast; nlinarith [square a,square b,square c]⟩
  · rintro ⟨x,y,z,hx,hy,hz,eq⟩
    obtain ⟨a,rfl⟩ := decode hx
    obtain ⟨b,rfl⟩ := decode hy
    obtain ⟨c,rfl⟩ := decode hz
    refine ⟨a,b,c,?_⟩
    have e : (n:ℤ) = (hept a:ℤ)+hept b+hept c := by nlinarith [square a,square b,square c]
    exact_mod_cast e


private lemma sumset {n : ℕ} (small : n ≤ 273118) :
    let values := (Finset.range ((273118:ℕ).sqrt+1)).image hept
    n ∈ values + values + values ↔ ∃ a b c : ℕ, n = hept a + hept b + hept c := by
  let values := (Finset.range ((273118:ℕ).sqrt+1)).image hept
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
    have mem (k : ℕ) (hk : hept k ≤ 273118) : hept k ∈ values :=
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ((bound k).trans hk))),rfl⟩
    exact Finset.add_mem_add (Finset.add_mem_add (mem a (by omega)) (mem b (by omega))) (mem c (by omega))


/-- The finite calculation uses only polygonal indices through the square root of 273118. -/
def H1 : Prop :=
  let v := (Finset.range ((273118:ℕ).sqrt+1)).image hept
  let finiteExceptions := Finset.Icc 1 273118 \ (v + v + v)
  finiteExceptions.card = 1348

/-- Represent the shifted integers by three squares in the indicated residue class and half-line. -/
def H2 : Prop := ∀ n : ℕ, 273118 < n → ∃ x y z : ℤ, (-3 ≤ x ∧ 10 ∣ x+3) ∧ (-3 ≤ y ∧ 10 ∣ y+3) ∧ (-3 ≤ z ∧ 10 ∣ z+3) ∧
    40*(n:ℤ)+27 = x^2+y^2+z^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213523.main := by
  intro finiteCheck tail
  let values := (Finset.range ((273118:ℕ).sqrt+1)).image hept
  let exceptions := Finset.Icc 1 273118 \ (values + values + values)
  change exceptions.card = 1348 at finiteCheck
  have eq : {n : ℕ | 0 < n ∧ ¬ IsSum3 n} = (exceptions : Set ℕ) := by
    ext n
    change (0 < n ∧ ¬ (∃ a b c : ℕ, n = hept a + hept b + hept c)) ↔ n ∈ Finset.Icc 1 273118 \ (values + values + values)
    rw [Finset.mem_sdiff,Finset.mem_Icc]
    by_cases small : n ≤ 273118
    · have iffSum : n ∈ values + values + values ↔ ∃ a b c, n = hept a + hept b + hept c := sumset small
      rw [iffSum]
      exact ⟨fun h => ⟨⟨h.1,small⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    · have rep := (ternary n).mpr (tail n (by omega))
      simp_all
  rw [eq]
  exact ⟨by simpa using finiteCheck,exceptions.finite_toSet⟩

end OMA.R_oeis_a213523_R1
