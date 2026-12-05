import OMAStatements.S_mo_451044
import Mathlib
open OMA.S_mo_451044

theorem OMA.solution : type_of% @OMA.S_mo_451044.main := by
  classical
  intro A U B inst u b T hid hcomp hu hl hr hbase heq
  let R (r : Setoid A) (x y : A) := ∀ f ∈ T, r.r (f x) (f y)
  let d (r : Setoid A) (x y : A) : ℝ := if R r x y then 0 else 1
  let good (r : Setoid A) := {p : A × A | r.r p.1 p.2} ∈ uniformity A
  have stable (r : Setoid A) {x y : A} (h : R r x y) {g} (hg : g ∈ T) : R r (g x) (g y) := fun f hf => h (f ∘ g) (hcomp f hf g hg)
  have tri (r : Setoid A) {x y z : A} (h : R r x y) (k : R r y z) : R r x z := fun f hf => r.iseqv.trans (h f hf) (k f hf)
  refine ⟨d '' {r | good r}, ?_, Filter.hasBasis_iff.mpr ?_⟩
  · rintro _ ⟨r, _, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; exact if_pos (fun f hf => r.iseqv.refl _)
    · intro x y; simp only [d]; split <;> norm_num
    · intro x y; have h : R r x y ↔ R r y x := ⟨fun k f hf => r.iseqv.symm (k f hf), fun k f hf => r.iseqv.symm (k f hf)⟩; simp only [d,h]
    · intro x y z; by_cases h : R r x y <;> by_cases k : R r y z
      · simp only [d, if_pos h, if_pos k, if_pos (tri r h k)]; norm_num
      all_goals simp only [d, h, k, ite_true, ite_false]; split_ifs <;> norm_num
    · intro i x y; by_cases h : R r x y
      · simp only [d,if_pos h,if_pos (stable r h (hu i)),le_refl]
      · simp only [d,if_neg h]; split_ifs <;> norm_num
    · intro i x y z w; by_cases h : R r x y <;> by_cases k : R r z w
      · have hh := tri r (stable r h (hr i z)) (stable r k (hl i y)); simp only [d,if_pos h,if_pos k,if_pos hh]; norm_num
      all_goals simp only [d,h,k,ite_true,ite_false]; split_ifs <;> norm_num
  · intro V; constructor
    · intro h; obtain ⟨r, hg, hs⟩ := hbase V h
      refine ⟨(d r,1), ⟨⟨r,hg,rfl⟩,one_pos⟩, ?_⟩
      intro p hp; apply hs; change d r p.1 p.2 < 1 at hp
      by_contra hn; have hh : ¬ R r p.1 p.2 := fun k => hn (k id hid); simp only [d,if_neg hh,lt_self_iff_false] at hp
    · rintro ⟨⟨_,e⟩, ⟨⟨r,hg,rfl⟩,he⟩, hs⟩
      apply Filter.mem_of_superset (heq _ hg) _
      intro p hp; apply hs; change d r p.1 p.2 < e; exact (if_pos (show R r p.1 p.2 from hp)).trans_lt he
