import OMAStatements.S_mo_486033
import Mathlib
open OMA.S_mo_486033
private theorem bound {d} (y : Fin d → ℤ) (hy : ∀ i, 0 ≤ y i) (i : Fin d) : y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => hy j) (Finset.mem_univ i)
theorem OMA.solution : type_of% @OMA.S_mo_486033.main := by
 intro d a ha
 constructor
 · intro u
   constructor
   · rintro ⟨hu, ht, he⟩
     refine ⟨ht, fun i => decide (u.2 i = a i * u.1), hu.1, ?_⟩
     intro i
     by_cases hi : u.2 i = a i * u.1
     · simpa [vertex, hi] using hi
     · simp [vertex, hi]
       by_contra hn
       let e : Fin d → ℤ := Pi.single i 1
       let p : L d := (u.1, u.2 + e)
       let q : L d := (u.1, u.2 - e)
       have hp : box a p := by
         refine ⟨hu.1, fun j => ?_⟩
         obtain ⟨h1,h2⟩ := hu.2 j
         by_cases h : j=i
         · subst j; simp [p,e]; omega
         · simpa [p,e,Pi.single_eq_of_ne h] using And.intro h1 h2
       have hq : box a q := by
         refine ⟨hu.1, fun j => ?_⟩
         obtain ⟨h1,h2⟩ := hu.2 j
         by_cases h : j=i
         · subst j; simp [q,e]; omega
         · simpa [q,e,Pi.single_eq_of_ne h] using And.intro h1 h2
       have h := (he p q hp hq ⟨by change 0 ≤ u.1+u.1; omega, fun j => by change ((u.2 j + e j)+(u.2 j-e j))*u.1 = _; change _ = u.2 j*(u.1+u.1); ring⟩).2 i
       simp [p,e] at h
       nlinarith
   · rintro ⟨ht,s,hs⟩
     have hu (i) := hs.2 i
     simp [vertex] at hu
     refine ⟨⟨ht.le, fun i => ?_⟩,ht,?_⟩
     · rw [hu i]; cases h : s i <;> simp [h, mul_nonneg (ha i).le ht.le]
     · intro p q hp hq hr
       refine ⟨hp.1, fun i => ?_⟩
       have h := hr.2 i
       change (p.2 i + q.2 i)*u.1 = u.2 i*(p.1+q.1) at h
       rw [hu i] at h ⊢
       obtain ⟨hp1,hp2⟩ := hp.2 i
       obtain ⟨hq1,hq2⟩ := hq.2 i
       cases hh : s i <;> simp [hh] at h ⊢
       · rcases h with h|h <;> omega
       · have h' : (p.2 i + q.2 i)*u.1 = (a i*(p.1+q.1))*u.1 := by nlinarith only [h]
         have hh' := mul_right_cancel₀ ht.ne' h'
         rw [mul_add] at hh'
         have : p.2 i = a i*p.1 := by omega
         rw [this]; ring
 · intro s
   let f : L d →+ (Fin d → ℤ) := { toFun := fun p i => if s i then a i*p.1-p.2 i else p.2 i, map_zero' := by ext i; simp, map_add' := by intro p q; ext i; cases h : s i <;> simp [h,mul_add] <;> ring }
   let lift (t : ℤ) (y : Fin d → ℤ) : L d := (t, fun i => if s i then a i*t-y i else y i)
   have inv (t y) : f (lift t y) = y := by ext i; cases h : s i <;> simp [f,lift,h]
   refine ⟨f, ?_, fun y => ⟨_,inv 0 y⟩, ?_⟩
   · intro p
     constructor
     · intro h
       apply Prod.ext
       · simp [vertex]
       · funext i
         have hh := congrFun h i
         cases he : s i <;> simp [f,vertex,he,mul_comm] at hh ⊢ <;> omega
     · intro h; ext i
       have hh := congrArg (fun z : L d => z.2 i) h
       cases he : s i <;> simp [vertex,he,f,mul_comm] at hh ⊢ <;> omega
   · intro y
     constructor
     · rintro ⟨p,hp,rfl⟩ i
       obtain ⟨h1,h2⟩ := hp.2 i
       cases h : s i <;> simp [f,h] <;> omega
     · intro hy
       let t := ∑ j, y j
       have ht : 0 ≤ t := Finset.sum_nonneg (fun j _ => hy j)
       refine ⟨lift t y, ⟨ht,fun i => ?_⟩, inv t y⟩
       have h := bound y hy i
       have h' : t ≤ a i*t := by nlinarith [mul_nonneg (show 0 ≤ a i-1 by have := ha i; omega) ht]
       change y i ≤ t at h
       cases he : s i <;> simp [lift,he] <;> have := hy i <;> omega
