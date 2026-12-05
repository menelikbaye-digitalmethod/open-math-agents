import OMAStatements.S_mo_272637
import Mathlib

open OMA.S_mo_272637

theorem OMA.solution : type_of% @OMA.S_mo_272637.main := by
  constructor
  · intro L V
    have mem (c d : ℤ) : point L V c d ∈ L := L.add_mem (L.smul_mem c (V 0).property) (L.smul_mem d (V 1).property)
    have iffwin (C D c d : ℤ) : point L V c d ∈ array L V C D ↔ -C ≤ c ∧ c ≤ C ∧ 1 ≤ d ∧ d ≤ D := by
      constructor
      · rintro ⟨x, y, hx, hx', hy, hy', h⟩
        have he : x • V 0 + y • V 1 = c • V 0 + d • V 1 := Subtype.ext h
        have e0 := congrArg (fun z : L => V.repr z 0) he
        have e1 := congrArg (fun z : L => V.repr z 1) he
        simp at e0 e1
        exact ⟨e0 ▸ hx, e0 ▸ hx', e1 ▸ hy, e1 ▸ hy'⟩
      · rintro ⟨h₁,h₂,h₃,h₄⟩
        exact ⟨c,d,h₁,h₂,h₃,h₄,rfl⟩
    have rep (x : L) : point L V (V.repr x 0) (V.repr x 1) = x := by
      have h := V.sum_repr x
      rw [Fin.sum_univ_two] at h
      exact congrArg Subtype.val h
    refine ⟨mem, ?_, ?_⟩
    · intro T hT
      classical
      let f (x : L) : ℕ := (V.repr x 0).natAbs + (V.repr x 1).natAbs
      let N : ℕ := T.sup f
      refine ⟨(N : ℤ)+2, (N : ℤ)+1, by omega, by omega, ?_⟩
      intro x hx
      have h : f x ≤ N := Finset.le_sup (f := f) hx
      dsimp [f] at h
      have hd := hT x hx
      rw [← rep x, iffwin]
      omega
    · intro C D r a R A x _ _
      rw [← rep x, iffwin]
      omega
  · intro C D hD hC
    let k := D+3
    refine ⟨k,3*k-1,3*k-5,3*k,1,by dsimp [k]; omega,⟨-1,by unfold normForm; ring⟩,⟨k,rfl⟩,⟨0,1,by ring⟩,?_,?_,?_⟩
    · have h : 3*k - (3*k-1)*1 = 1 := by ring
      rw [h]
      refine ⟨by decide, fun p _ hp => ?_⟩
      exact (Nat.le_of_dvd (by decide : 0 < (1 : ℤ).natAbs) hp).trans (by decide)
    · have h : normForm k (3*k) 1 = 3 := by unfold normForm; ring
      rw [h]
      exact ⟨by decide, fun p _ hp => Nat.le_of_dvd (by decide : 0 < (3 : ℤ).natAbs) hp⟩
    · rintro ⟨c,d,_,_,_,hd,he⟩
      have h : 3*d = 3*k := congrArg Prod.fst he
      dsimp [k] at h
      omega
