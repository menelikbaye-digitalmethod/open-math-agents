import OMAStatements.S_mo_383422
import Mathlib
open OMA.S_mo_383422
private lemma conn {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] [PathConnectedSpace A] (f : A → B) (h : Continuous f) : IsPathConnected (Set.range f) := by
 simpa only [Set.image_univ] using isPathConnected_univ.image h

theorem OMA.solution : type_of% @OMA.S_mo_383422.main := by
 refine ⟨?_, ?_, ?_, ?_⟩
 · intro a b
   refine ⟨⟨(1,b,0), by simp [fib,F]⟩, (1,b+1,0), by simp [F]⟩
 · intro a b hab p hp
   change p.1^2*p.2.1+a*p.2.2=b at hp
   by_contra! hn
   apply hab
   simp_all
 · intro a b
   by_cases ha : a = 0
   · subst a
     by_cases hb : b = 0
     · subst b
       let f : ℂ × ℂ → V := fun q => (0,q.1,q.2)
       let g : ℂ × ℂ → V := fun q => (q.1,0,q.2)
       have hf := conn f (by dsimp [f]; fun_prop)
       have hg := conn g (by dsimp [g]; fun_prop)
       have he : fib 0 0 = Set.range f ∪ Set.range g := by
         ext ⟨y,w,z⟩
         simp [fib,F,f,g, Set.mem_union, Set.mem_range, Prod.ext_iff]
         tauto
       rw [he]
       apply hf.union hg
       exact ⟨(0,0,0), ⟨(0,0),rfl⟩, ⟨(0,0),rfl⟩⟩
     · let f : {y : ℂ // y ∈ ({0}ᶜ : Set ℂ)} × ℂ → V := fun q => (q.1.val,b/q.1.val^2,q.2)
       haveI : PathConnectedSpace ({0}ᶜ : Set ℂ) := isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ))
       have he : fib 0 b = Set.range f := by
         ext ⟨y,w,z⟩
         constructor
         · intro h
           change y^2*w+0*z=b at h
           have hy : y ≠ 0 := by intro hy; simp_all
           refine ⟨(⟨y,hy⟩,z), ?_⟩
           simp [f,← h,hy]
         · rintro ⟨⟨⟨t,ht⟩,s⟩,e⟩
           rw [← e]
           change t^2*(b/t^2)+0*s=b
           have ht' : t ≠ 0 := ht
           field_simp <;> ring
       rw [he]
       apply conn
       dsimp [f]
       fun_prop (disch := intro q; exact pow_ne_zero _ q.1.property)
   · let f : ℂ × ℂ → V := fun q => (q.1,q.2,(b-q.1^2*q.2)/a)
     have he : fib a b = Set.range f := by
       ext ⟨y,w,z⟩
       constructor
       · intro h
         change y^2*w+a*z=b at h
         refine ⟨(y,w), ?_⟩
         simp [f,← h,ha]
       · rintro ⟨⟨t,u⟩,e⟩
         rw [← e]
         change t^2*u+a*((b-t^2*u)/a)=b
         field_simp <;> ring
     rw [he]
     apply conn
     dsimp [f]; fun_prop
 · refine ⟨⟨(0,1,0), by simp [fib,F], one_ne_zero⟩, ?_⟩
   intro p hp
   simp [F,fib,hp,mul_comm]
