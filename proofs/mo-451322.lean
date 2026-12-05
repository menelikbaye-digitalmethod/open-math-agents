import OMAStatements.S_mo_451322
import Mathlib
open OMA.S_mo_451322 Finset
private theorem arbitrary (s : Finset ℤ) (D : ℤ → Prop) (v : ℤ → ℝ)
    (h : ∃ i ∈ s, ¬ D i) (t : ℝ) : Compatible s D v t := by
  obtain ⟨k,hk,hn⟩ := h
  refine ⟨fun i => v i + (if k = i then t - ∑ j ∈ s, v j else 0), ?_, ?_⟩
  · intro i hi hd
    have ne : k ≠ i := fun e => hn (e ▸ hd)
    simp [ne]
  · simp [sum_add_distrib, hk]
private theorem criterion (s : Finset ℤ) (D : ℤ → Prop) (v : ℤ → ℝ) : (∃! t, Compatible s D v t) ↔ ∀ i ∈ s, D i := by
 classical
 constructor
 · rintro ⟨t,ht,h⟩ k hk
   by_contra hn
   have h₁ := h 0 (arbitrary s D v ⟨k,hk,hn⟩ 0)
   have h₂ := h 1 (arbitrary s D v ⟨k,hk,hn⟩ 1)
   linarith
 · intro h
   refine ⟨∑ i ∈ s, v i, ⟨v,by simp,rfl⟩, ?_⟩
   rintro y ⟨g,hg,rfl⟩
   exact sum_congr rfl (fun i hi => hg i hi (h i hi))
private theorem dom (i : ℤ) : gammaDom i ↔ 0 < i := by
 constructor
 · intro h
   by_contra! hn
   have e : ((-i).toNat : ℤ) = -i := Int.toNat_of_nonneg (by omega)
   apply h (-i).toNat
   exact_mod_cast (show i = -(((-i).toNat : ℤ)) by omega)
 · intro h n
   have hp : (0 : ℝ) < i := by exact_mod_cast h
   have hn : (0 : ℝ) ≤ n := by positivity
   linarith

theorem OMA.solution : type_of% @OMA.S_mo_451322.main := by
 refine ⟨criterion, arbitrary, ?_, ?_⟩
 · intro a b f hf
   dsimp only
   simp only [criterion, dom]
   have H : (∀ i ∈ Icc a b, 0 < i) ↔ b < a ∨ 0 < a := by
     simp only [mem_Icc]; constructor
     · intro h; by_cases e : a ≤ b
       · exact Or.inr (h a ⟨le_rfl,e⟩)
       · omega
     · rintro h i ⟨h₁,h₂⟩; omega
   refine ⟨H, ⟨fun h => H.mp (fun i hi => (h i hi).1), ?_⟩, trivial,trivial⟩
   intro h i hi
   have e := H.mpr h i hi
   exact ⟨e, Real.Gamma_pos_of_pos (by exact_mod_cast e)⟩
 · intro a b q k hk hn
   classical
   let p : ℝ → ℝ := fun x => ∏ y ∈ q, (x - y) / ((k : ℝ) - y)
   refine ⟨fun x => (1 - p x)^2, ?_, ?_, fun x => sq_nonneg _, ?_⟩
   · have hp : Continuous p := continuous_finset_prod _ (fun y _ => by fun_prop)
     fun_prop
   · intro x hx
     have hz : p x = 0 := prod_eq_zero hx (by simp)
     simp [hz]
   · have he : p k = 1 := prod_eq_one (fun y hy => div_self (sub_ne_zero.mpr (fun e => hn (e ▸ hy))))
     simp [he]
