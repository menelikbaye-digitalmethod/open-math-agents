import OMAStatements.S_mo_509808
import Mathlib
open OMA.S_mo_509808
private theorem affine (m k : ℚ) (hm : m ≠ 0) : ∃ p : Equiv.Perm ℚ, Aut p ∧ ∀ x, p x = m*x+k := by
  let p : Equiv.Perm ℚ := { toFun := fun x => m*x+k, invFun := fun y => (y-k)/m, left_inv := by intro x; field_simp; ring, right_inv := by intro y; field_simp; ring }
  refine ⟨p, ⟨p.injective.injOn, ?_⟩, fun _ => rfl⟩
  intro x _ y _ z _ t
  change (z = x+t*(y-x)) ↔ m*z+k = m*x+k+t*(m*y+k-(m*x+k))
  constructor
  · rintro rfl; ring
  · intro h
    apply (mul_right_inj' hm).mp
    linear_combination h
private theorem pairMap (a b c d : ℚ) (h : a ≠ b) (h' : c ≠ d) : ∃ p : Equiv.Perm ℚ, Aut p ∧ p a = c ∧ p b = d := by
  let m := (d-c)/(b-a)
  have hn : b-a ≠ 0 := sub_ne_zero.mpr h.symm
  obtain ⟨p,hp,F⟩ := affine m (c-m*a) (div_ne_zero (sub_ne_zero.mpr h'.symm) hn)
  refine ⟨p,hp, ?_, ?_⟩ <;> rw [F] <;> dsimp [m] <;> field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_509808.main := by
  classical
  refine ⟨?_, pairMap, ?_⟩
  · intro A f hf
    by_cases he : ∃ a ∈ A, ∃ b ∈ A, a ≠ b
    · obtain ⟨a,ha,b,hb,hab⟩ := he
      obtain ⟨p,hp,hpa,hpb⟩ := pairMap a b (f a) (f b) hab (fun h => hab (hf.1 ha hb h))
      refine ⟨p,hp,?_⟩
      intro x hx
      let t := (x-a)/(b-a)
      have hr : R t a b x := by unfold R t; field_simp [sub_ne_zero.mpr hab.symm]; ring
      have H := (hp.2 a trivial b trivial x trivial t).mp hr
      have G := (hf.2 a ha b hb x hx t).mp hr
      unfold R at H G
      rwa [hpa,hpb,← G] at H
    · by_cases hn : A.Nonempty
      · obtain ⟨a,ha⟩ := hn
        obtain ⟨p,hp,F⟩ := affine 1 (f a-a) one_ne_zero
        refine ⟨p,hp,?_⟩
        intro x hx
        have : a = x := by by_contra h; exact he ⟨a,ha,x,hx,h⟩
        subst x
        rw [F]; ring
      · obtain ⟨p,hp,_⟩ := affine 1 0 one_ne_zero
        exact ⟨p,hp,fun x hx => (hn ⟨x,hx⟩).elim⟩
  · refine ⟨{0,1},{0,1,2},?_,?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with (rfl | rfl | rfl) <;> simp
    · rintro ⟨f,g,hf,hg,H,D⟩
      have aux (u : ℚ → ℚ) (hu : Emb (↑({0,1,2} : Finset ℚ)) u) : R 2 (u 0) (u 1) (u 2) := (hu.2 0 (by simp) 1 (by simp) 2 (by simp) 2).mp (by norm_num [R])
      have F := aux f hf
      have G := aux g hg
      unfold R at F G
      rw [H 0 (by simp),H 1 (by simp),← G] at F
      have := D 2 (by simp) 2 (by simp) F
      norm_num at this
