import OMAStatements.S_mo_404989
import Mathlib
open OMA.S_mo_404989
private theorem germ {x y : A} (h : ∀ᶠ i in Filter.atTop, x i = y i) : algebraMap A B x = algebraMap A B y := by
 classical
 apply (IsLocalization.eq_iff_exists S B).2
 let c : A := fun i => if x i = y i then 1 else 0
 refine ⟨⟨c, ?_⟩, ?_⟩
 · filter_upwards [h] with i hi; simp [c,hi]
 · funext i; change c i * x i = c i * y i; by_cases hh : x i = y i <;> simp [c,hh]
theorem OMA.solution : type_of% @OMA.S_mo_404989.main := by
 classical
 refine ⟨?_, inferInstance, ?_, ?_⟩
 · intro x; constructor
   · intro h; refine ⟨x.2, Prod.ext (funext fun i => ?_) rfl⟩
     have e := congrArg (fun z : A × A => z.1 i) (h (Finsupp.single i 1))
     simpa [swapBits] using e.symm
   · rintro ⟨a,rfl⟩ g; simp [swapBits]
 · intro g x
   have h : ∀ᶠ i in Filter.atTop, g i = 0 := by
     filter_upwards [Filter.eventually_gt_atTop (g.support.sup id)] with i hi
     by_contra hn
     exact (not_le_of_gt hi) (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn))
   apply Prod.ext <;> apply germ <;> filter_upwards [h] with i hi <;> simp [swapBits,hi]
 · refine ⟨(0,1), fun b e => ?_⟩
   have he : (0:B) = 1 := (congrArg Prod.fst e).trans (congrArg Prod.snd e).symm
   have he' : algebraMap A B 0 = algebraMap A B 1 := by simpa using he
   obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists S B).1 he'
   simp only [mul_zero,mul_one] at hc
   have hh : ∀ᶠ i in Filter.atTop, (c:A) i = 1 := c.property
   obtain ⟨i,hi⟩ := hh.exists
   rw [← hc] at hi
   exact zero_ne_one hi
