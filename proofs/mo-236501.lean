import OMAStatements.S_mo_236501
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_236501

private def rotate : Index → Index := ![1, 2, 0]

private theorem reflects : ∀ i, reflection i ∈ refls := by decide
private theorem rotates : ∀ i, conjugate (reflection i) = reflection (rotate i) := by decide
private theorem faithful : ∀ i j, reflection i = reflection j → i = j := by decide

private theorem cycle_cases : ∀ i j : Index, i ≠ j →
    (rotate i = j ∧ rotate (rotate i) = rotate j ∧ rotate (rotate j) = i) ∨
    (rotate (rotate i) = j ∧ rotate (rotate j) = rotate i ∧ rotate j = i) := by decide

private theorem count_with (r : Index → Index → Prop) [d : DecidableRel r] :
    idealCount r = (@ideals r d).card := by
  unfold idealCount
  congr 2

private theorem intrinsic_eq (R : W → W → Prop) (hR : Intrinsic R) :
    onIndices R = Eq := by
  obtain ⟨reflR, transR, antiR, invR⟩ := hR
  have rot (i j : Index) (h : onIndices R i j) : onIndices R (rotate i) (rotate j) := by
    simpa only [onIndices, ← rotates] using invR _ (reflects i) _ (reflects j) h
  have tr (i j k : Index) : onIndices R i j → onIndices R j k → onIndices R i k :=
    transR _ (reflects i) _ (reflects j) _ (reflects k)
  funext i j
  apply propext
  constructor
  · intro h
    by_contra hn
    have h1 := rot i j h
    have h2 := rot _ _ h1
    have back : onIndices R j i := by
      rcases cycle_cases i j hn with ⟨a,b,c⟩ | ⟨a,b,c⟩
      · exact tr j (rotate j) i (a ▸ h1) (by simpa only [b,c] using h2)
      · exact tr j (rotate i) i (by simpa only [a,b] using h2) (c ▸ h1)
    exact hn (faithful i j (antiR _ (reflects i) _ (reflects j) h back))
  · rintro rfl
    exact reflR _ (reflects i)

set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_mo_236501.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide
  · intro R hR
    rw [intrinsic_eq R hR, count_with]
    decide
  · rw [count_with]
    decide
  · decide
  · intro h
    have eqn := intrinsic_eq labeled h
    have h02 : onIndices labeled 0 2 := by decide
    rw [eqn] at h02
    exact (by decide : (0 : Index) ≠ 2) h02
