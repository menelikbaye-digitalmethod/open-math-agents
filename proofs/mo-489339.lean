import OMAStatements.S_mo_489339
import Mathlib
open OMA.S_mo_489339
private lemma step {k : ℤ} {v u : M} (h : poly k (v+u)) : u ∈ generated k v := AddSubmonoid.subset_closure h
private lemma twice {S : AddSubmonoid M} {a b u : M} (ha : a ∈ S) (hb : b ∈ S) (m n : ℕ) (h : u = m • a + n • b) : u ∈ S := h ▸ S.add_mem (S.nsmul_mem ha m) (S.nsmul_mem hb n)
theorem OMA.solution : type_of% @OMA.S_mo_489339.main := by
  constructor
  · decide
  intro k hk v hv u ht
  obtain ⟨x,y⟩ := u
  simp only [verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl <;> simp [tangent] at ht
  · apply twice (a := (1,0)) (b := (0,1)) (m := x.toNat) (n := y.toNat)
    · apply step; simp [poly]; omega
    · apply step; simp [poly]; omega
    · ext <;> simp <;> omega
  · apply twice (a := (-1,0)) (b := (-2,1)) (m := (-x-2*y).toNat) (n := y.toNat)
    · apply step; simp [poly]; omega
    · apply step; simp [poly]; omega
    · ext <;> simp <;> omega
  · let t := x % 2
    have he : (t,-t) ∈ generated k (0,k) := by
      apply step; simp [poly,t]; omega
    have h : (x,y) = ((x-t)/2).toNat • ((2,-1) : M) + (-y-t-(x-t)/2).toNat • ((0,-1) : M) + (t,-t) := by
      ext <;> simp [t] <;> omega
    rw [h]
    apply AddSubmonoid.add_mem _ _ he
    apply AddSubmonoid.add_mem <;> apply AddSubmonoid.nsmul_mem <;> apply step <;> simp [poly] <;> omega
