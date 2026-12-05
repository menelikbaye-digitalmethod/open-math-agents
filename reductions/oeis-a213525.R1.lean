import OMAStatements.S_oeis_a213525

namespace OMA.R_oeis_a213525_R1
open OMA.S_oeis_a213525
open scoped Pointwise

private theorem twice (k : ℕ) : 2 * nonagonal k + 5*k = 7*k*k := by
  cases k with
  | zero => decide
  | succ k =>
    have sub : 7*(k+1)-5 = 7*k+2 := by omega
    have even : 2 ∣ (k+1)*(7*k+2) := by
      obtain ⟨j,rfl|rfl⟩ := Nat.even_or_odd' k
      · exact ⟨(2*j+1)*(7*j+1), by ring⟩
      · exact ⟨(j+1)*(7*(2*j+1)+2), by ring⟩
    unfold nonagonal
    rw [sub]
    nlinarith [Nat.div_mul_cancel even]

private theorem bound (k : ℕ) : k*k ≤ nonagonal k := by
  cases k with
  | zero => decide
  | succ k =>
    have h := twice (k+1)
    nlinarith [Nat.mul_le_mul_left (k+1) (show 1 ≤ k+1 by omega)]

/-- Completing the square keeps the negative coordinate of the zeroth term. -/
private lemma square (k : ℕ) :
    (14*(k:ℤ)-5)^2 = 56*(nonagonal k:ℤ)+25 := by
  have h : 2*(nonagonal k:ℤ)+5*(k:ℤ) = 7*(k:ℤ)*k := by exact_mod_cast twice k
  nlinarith


private lemma decode {x : ℤ} (h : (-5 ≤ x ∧ 14 ∣ x+5)) : ∃ k : ℕ, x = 14*(k:ℤ)-5 := by
  obtain ⟨lower,j,hj⟩ := h
  exact ⟨j.toNat,by omega⟩

private lemma ternary (n : ℕ) :
    (∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c) ↔
    ∃ x y z : ℤ, (-5 ≤ x ∧ 14 ∣ x+5) ∧ (-5 ≤ y ∧ 14 ∣ y+5) ∧ (-5 ≤ z ∧ 14 ∣ z+5) ∧
      56*(n:ℤ)+75 = x^2+y^2+z^2 := by
  constructor
  · rintro ⟨a,b,c,rfl⟩
    have valid (k : ℕ) : (-5 ≤ 14*(k:ℤ)-5 ∧ (14:ℤ) ∣ (14*(k:ℤ)-5)+5) := ⟨by omega,k,by ring⟩
    exact ⟨_,_,_,valid a,valid b,valid c,by push_cast; nlinarith [square a,square b,square c]⟩
  · rintro ⟨x,y,z,hx,hy,hz,eq⟩
    obtain ⟨a,rfl⟩ := decode hx
    obtain ⟨b,rfl⟩ := decode hy
    obtain ⟨c,rfl⟩ := decode hz
    refine ⟨a,b,c,?_⟩
    have e : (n:ℤ) = (nonagonal a:ℤ)+nonagonal b+nonagonal c := by nlinarith [square a,square b,square c]
    exact_mod_cast e


private lemma sumset {n : ℕ} (small : n ≤ 1274522) :
    let values := (Finset.range ((1274522:ℕ).sqrt+1)).image nonagonal
    n ∈ values + values + values ↔ ∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c := by
  let values := (Finset.range ((1274522:ℕ).sqrt+1)).image nonagonal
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
    have mem (k : ℕ) (hk : nonagonal k ≤ 1274522) : nonagonal k ∈ values :=
      Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ((bound k).trans hk))),rfl⟩
    exact Finset.add_mem_add (Finset.add_mem_add (mem a (by omega)) (mem b (by omega))) (mem c (by omega))


/-- The finite calculation uses only polygonal indices through the square root of 1274522. -/
def H1 : Prop :=
  let v := (Finset.range ((1274522:ℕ).sqrt+1)).image nonagonal
  let finiteExceptions := Finset.Icc 1 1274522 \ (v + v + v)
  finiteExceptions.card = 5282

/-- Represent the shifted integers by three squares in the indicated residue class and half-line. -/
def H2 : Prop := ∀ n : ℕ, 1274522 < n → ∃ x y z : ℤ, (-5 ≤ x ∧ 14 ∣ x+5) ∧ (-5 ≤ y ∧ 14 ∣ y+5) ∧ (-5 ≤ z ∧ 14 ∣ z+5) ∧
    56*(n:ℤ)+75 = x^2+y^2+z^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a213525.main := by
  intro finiteCheck tail
  let values := (Finset.range ((1274522:ℕ).sqrt+1)).image nonagonal
  let exceptions := Finset.Icc 1 1274522 \ (values + values + values)
  change exceptions.card = 5282 at finiteCheck
  have eq : S = (exceptions : Set ℕ) := by
    ext n
    change (0 < n ∧ ¬ (∃ a b c : ℕ, n = nonagonal a + nonagonal b + nonagonal c)) ↔ n ∈ Finset.Icc 1 1274522 \ (values + values + values)
    rw [Finset.mem_sdiff,Finset.mem_Icc]
    by_cases small : n ≤ 1274522
    · have iffSum : n ∈ values + values + values ↔ ∃ a b c, n = nonagonal a + nonagonal b + nonagonal c := sumset small
      rw [iffSum]
      exact ⟨fun h => ⟨⟨h.1,small⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    · have rep := (ternary n).mpr (tail n (by omega))
      simp_all
  rw [eq]
  simpa using finiteCheck

end OMA.R_oeis_a213525_R1
