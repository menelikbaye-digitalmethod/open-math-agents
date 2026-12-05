import OMAStatements.S_mo_8255
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_8255
theorem OMA.solution : type_of% @OMA.S_mo_8255.main := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a b c d;funext i;simp [face];ring
  · intro a b c p;funext i;simp [face];ring
  · intro a b c;funext i;simp [face];ring
  · intro n hn p x hp sp hx sx
    obtain ⟨k,_,least⟩ := Finset.exists_min_image Finset.univ (fun i => x i/p i) Finset.univ_nonempty
    let t := x k/p k
    have pos : 0≤t := div_nonneg (hx k) (hp k).le
    have res (i) : 0≤x i-t*p i :=
      sub_nonneg.mpr ((le_div_iff₀ (hp i)).mp (least i (Finset.mem_univ _)))
    have sr : (∑ i, (x i-t*p i))=1-t := by
      rw [Finset.sum_sub_distrib,← Finset.mul_sum,sx,sp,mul_one]
    have nt : 0 ≤ ∑ i, (x i-t*p i) := Finset.sum_nonneg (fun i _ => res i)
    exact ⟨k,t,pos,by linarith,by dsimp [t];field_simp [(hp k).ne'] <;> ring,res,sr⟩
  · intro t u ht hT hu hU h e
    have q := congrFun e (1 : Fin 3)
    change ((0-0)*(1/4-0)-(1-0)*(t-0))/2 =
      ((0-0)*(1/4-0)-(1-0)*(u-0))/2 at q
    apply h;linarith
