import OMAStatements.S_mo_507683
import Mathlib

open Set Multiplicative
open OMA.S_mo_507683

theorem OMA.solution : type_of% @OMA.S_mo_507683.main := by
  let G := Multiplicative ℤ
  let S : Finset G := {ofAdd (1 : ℤ), ofAdd (-1 : ℤ)}
  have hgen (g : G) : (wordSizes S g).Nonempty := by
    cases h : g.toAdd with
    | ofNat k =>
      refine ⟨k, List.replicate k (ofAdd 1), ?_, ?_, by simp⟩
      · intro x hx
        rw [List.eq_of_mem_replicate hx]
        simp [S]
      · apply Multiplicative.toAdd.injective
        rw [List.prod_replicate, Int.toAdd_pow, h]
        change (1 : ℤ) * ↑k = ↑k
        simp
    | negSucc k =>
      refine ⟨k+1, List.replicate (k+1) (ofAdd (-1)), ?_, ?_, by simp⟩
      · intro x hx
        rw [List.eq_of_mem_replicate hx]
        simp [S]
      · apply Multiplicative.toAdd.injective
        rw [List.prod_replicate, Int.toAdd_pow, h, Int.negSucc_eq]
        change (-1 : ℤ) * (↑(k+1) : ℤ) = _
        push_cast
        ring
  have hL1 : wordLength S 1 = 0 := Nat.sInf_eq_zero.mpr
    (Or.inl ⟨[], by simp, by simp, by simp⟩)
  have hLzero (x : G) (hx : wordLength S x = 0) : x = 1 := by
    have hz := Nat.sInf_mem (hgen x)
    change wordLength S x ∈ _ at hz
    rw [hx] at hz
    obtain ⟨w, _, hw, hlen⟩ := hz
    simpa [List.length_eq_zero_iff.mp hlen] using hw.symm
  have hleft (x : G) : leftCoset ⊤ x = univ := by ext y; simp [leftCoset]
  refine ⟨G, inferInstance, inferInstance, S, ⊤, ?_, hgen, ?_, 1, 1, by decide, ?_⟩
  · intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · right; rfl
    · left; rfl
  · intro g
    apply (finite_singleton (univ : Set G)).subset
    rintro _ ⟨x, _, rfl⟩
    simp [hleft]
  have hdisp (g : G) : displacement S ⊤ g ≤ wordLength S g := by
    apply csSup_le'
    rintro _ ⟨x, hx, rfl⟩
    have hmin := hx.2 1 (by rw [hleft]; exact mem_univ _)
    have hzero : wordLength S x = 0 := by rw [hL1] at hmin; omega
    simp [hLzero x hzero]
  intro n _
  unfold growth
  apply csSup_le'
  rintro _ ⟨g, hg, rfl⟩
  change wordLength S g = n at hg
  have h := hdisp g
  rw [hg] at h
  simpa using h.trans (Nat.le_succ n)
