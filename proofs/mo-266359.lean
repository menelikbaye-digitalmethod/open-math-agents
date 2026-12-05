import OMAStatements.S_mo_266359
import Mathlib
open OMA.S_mo_266359 Filter Topology
private lemma splitSq (v x : ℂ) : v^2=x^2 ↔ v=x ∨ v= -x := by
 constructor
 · intro h
   have : (v-x)*(v+x)=0 := by linear_combination h
   rcases mul_eq_zero.mp this with h|h
   · left; linear_combination h
   · right; linear_combination h
 · rintro (rfl|rfl) <;> ring
private lemma branch (s : ℂ) (hs : s^2=1) : ((0,0,0) : P) ∈ closure offExceptional := by
 let t : ℕ → ℂ := fun n => 1/(n+1)
 have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
 have hv : Tendsto (fun n => s*t n) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x:=s)).mul ht
 apply mem_closure_of_tendsto (ht.prodMk_nhds (ht.prodMk_nhds hv))
 apply Eventually.of_forall
 intro n
 change t n ≠ 0 ∧ t n*t n*1=(t n)^2 ∧ (t n*(s*t n))^2=(t n*t n)^2
 refine ⟨?_, by ring, ?_⟩
 · dsimp [t]
   apply div_ne_zero one_ne_zero
   exact_mod_cast (Nat.succ_ne_zero n)
 · simp only [mul_pow, hs, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_266359.main := by
 refine ⟨fun x y z w => and_congr_right fun _ => splitSq z y, ?_, ?_, by norm_num [F], ?_, ?_⟩
 · intro x y z w h hn
   rcases h with ⟨h,k⟩
   constructor
   · rintro ⟨a,b,hab,_,hw,hz,hay⟩
     have hy : y=0 := by
       by_contra hy
       have ha := (mul_eq_zero.mp hay).resolve_right hy
       have hb : b ≠ 0 := hab.resolve_left (not_not_intro ha)
       have := (mul_eq_zero.mp hz).resolve_left hb
       have hz' : z=0 := by linear_combination this / 2
       simp [hz'] at k
       exact hy (sq_eq_zero_iff.mp k.symm)
     subst y
     have hx : x=0 := by simpa using h.symm
     have hz' : z=0 := by simpa using k
     subst x; subst z; simpa using hn
   · rintro ⟨rfl,rfl,rfl,_⟩; exact ⟨0,1, by norm_num⟩
 · apply Set.Subset.antisymm
   · apply (IsClosed.closure_subset_iff _).2
     · rintro ⟨x,u,v⟩ ⟨hx,h,k⟩
       change u=x ∧ v^2-x^2=0
       have hu : x*(u-x)=0 := by linear_combination h
       have he := sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_left hx)
       subst u
       simp only [mul_pow] at k
       exact ⟨rfl, sub_eq_zero.mpr (mul_left_cancel₀ (pow_ne_zero 2 hx) k)⟩
     · apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq (by unfold F; fun_prop) continuous_const)
   · rintro ⟨x,u,v⟩ ⟨hu,hv⟩
     change u=x at hu; subst u
     change v^2-x^2=0 at hv
     by_cases hx : x=0
     · subst x; have : v=0 := by simpa using hv
       subst v; exact branch 1 (by norm_num)
     · apply subset_closure
       exact ⟨hx, by ring, by simp only [mul_pow, sub_eq_zero.mp hv]⟩
 · unfold F; simp [deriv_fun_sub, deriv_fun_pow]
 · unfold F; simp [deriv_fun_sub, deriv_fun_pow]
