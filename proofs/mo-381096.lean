import OMAStatements.S_mo_381096
import Mathlib
open OMA.S_mo_381096 OMA.S_mo_381096.Expr
private def liftA {n} (a : Fin n → Bool) (i : Fin n) : ℝ := if a i then 1 else 0
private theorem termVal {n} (a : Fin n → Bool) (l : Lit n) : val (liftA a) (term l) = if holds a l then 1 else 0 := by
  rcases l with ⟨s,i⟩
  cases s <;> cases h : a i <;> simp [holds, term, val, liftA, h]
private theorem rowOK {n} (a : Fin n → Bool) (c : Clause n) : 0 ≤ val (liftA a) (row c) ↔ sat a c := by
  simp only [row, val, termVal, sat]
  split_ifs <;> norm_num [*]

theorem OMA.solution : type_of% @OMA.S_mo_381096.main := by
  classical
  intro n F
  constructor
  · simp [reduce, two_mul, Nat.add_assoc]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨liftA a, ?_⟩
    intro p hp
    simp only [reduce, List.mem_append, List.mem_map] at hp
    rcases hp with ((⟨i,_,rfl⟩ | ⟨i,_,rfl⟩) | ⟨c,hc,rfl⟩)
    · cases h : a i <;> simp [bit,val,liftA,h]
    · cases h : a i <;> simp [bit,val,liftA,h]
    · exact (rowOK a c).2 (ha c hc)
  · rintro ⟨x,hx⟩
    have hbit (i : Fin n) : x i = 0 ∨ x i = 1 := by
      have h := hx (bit i) (by simp [reduce])
      have k := hx (sub (num 0) (bit i)) (by simp [reduce])
      simp [bit,val] at h k
      have e : x i * (1-x i) = 0 := by linarith
      rcases mul_eq_zero.mp e with e|e
      · exact Or.inl e
      · right; linarith
    let a : Fin n → Bool := fun i => decide (x i = 1)
    have he : liftA a = x := by
      funext i
      rcases hbit i with h|h <;> simp [liftA,a,h]
    refine ⟨a, fun c hc => (rowOK a c).1 ?_⟩
    rw [he]
    exact hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
