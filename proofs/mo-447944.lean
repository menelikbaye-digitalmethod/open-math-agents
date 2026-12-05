import OMAStatements.S_mo_447944
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_447944.main := by
  classical
  intro Y X p hp U D H T hd hfib hlift hdesc
  have norm (u : Equiv.Perm Y) (hu : u ∈ U) (f : Equiv.Perm X) (h : ∀ y, p (u y) = f (p y)) : u ∈ Subgroup.normalizer (D : Set (Equiv.Perm Y)) := by
    rw [Subgroup.mem_normalizer_iff]
    intro d
    have hm : u * d * u⁻¹ ∈ U ↔ d ∈ U := by
      rw [U.mul_mem_cancel_right (U.inv_mem hu), U.mul_mem_cancel_left hu]
    rw [hd, hd, hm]
    refine and_congr_right fun _ => ⟨fun hh y => ?_, fun hh y => ?_⟩
    · change p (u (d (u.symm y))) = p y
      rw [h, hh, ← h, u.apply_symm_apply]
    · apply f.injective
      simpa [← h, Equiv.Perm.mul_apply] using hh (u y)
  have down (u : Equiv.Perm Y) (hu : u ∈ U) (hn : u ∈ Subgroup.normalizer (D : Set (Equiv.Perm Y))) : ∃ f ∈ H, ∀ y, p (u y) = f (p y) := by
    have pres (v : Equiv.Perm Y) (hv : v ∈ Subgroup.normalizer (D : Set (Equiv.Perm Y))) (a b : Y) (hab : p a = p b) : p (v a) = p (v b) := by
      obtain ⟨d, hd', rfl⟩ := hfib a b hab
      have he := ((hd _).1 (((Subgroup.mem_normalizer_iff.mp hv) d).1 hd')).2 (v a)
      simpa [Equiv.Perm.mul_apply] using he.symm
    let s := Function.surjInv hp
    have hs : ∀ x, p (s x) = x := Function.rightInverse_surjInv hp
    let g (v : Equiv.Perm Y) (x : X) := p (v (s x))
    have hg (v : Equiv.Perm Y) (hv : v ∈ Subgroup.normalizer (D : Set (Equiv.Perm Y))) (y : Y) : g v (p y) = p (v y) := pres v hv _ _ (hs _)
    have hi := (Subgroup.normalizer (D : Set (Equiv.Perm Y))).inv_mem hn
    let f : Equiv.Perm X := { toFun := g u, invFun := g u⁻¹, left_inv := fun x => by change g u⁻¹ (p (u (s x))) = x; rw [hg _ hi]; simpa using hs x, right_inv := fun x => by change g u (p (u⁻¹ (s x))) = x; rw [hg _ hn]; simpa using hs x }
    have he : ∀ y, p (u y) = f (p y) := fun y => (hg u hn y).symm
    exact ⟨f, hdesc u hu f he, he⟩
  refine ⟨fun u hu => ⟨down u hu, fun ⟨f, _, h⟩ => norm u hu f h⟩, ?_, ?_⟩
  · constructor
    · rintro ⟨f, hf, ht⟩
      obtain ⟨u, hu, h⟩ := hlift f hf
      refine ⟨u, hu, norm u hu f h, ?_⟩
      rintro ⟨g, hg, hh⟩
      have heq : f = g := Equiv.ext fun x => by obtain ⟨y, rfl⟩ := hp x; exact (h y).symm.trans (hh y)
      exact ht (heq ▸ hg)
    · rintro ⟨u, hu, hn, ht⟩
      obtain ⟨f, hf, h⟩ := down u hu hn
      exact ⟨f, hf, fun hh => ht ⟨f, hh, h⟩⟩
  · constructor
    · intro he
      apply le_antisymm _ (le_inf (fun d hd' => ((hd d).1 hd').1) Subgroup.le_normalizer)
      intro u hu
      obtain ⟨f, hf, h⟩ := down u hu.1 hu.2
      rw [he, Subgroup.mem_bot] at hf
      subst f
      exact (hd u).2 ⟨hu.1, h⟩
    · intro he
      apply le_antisymm _ bot_le
      intro f hf
      obtain ⟨u, hu, h⟩ := hlift f hf
      have hh : u ∈ U ⊓ Subgroup.normalizer (D : Set (Equiv.Perm Y)) := ⟨hu, norm u hu f h⟩
      rw [he] at hh
      apply Equiv.ext
      intro x
      obtain ⟨y, rfl⟩ := hp x
      exact (h y).symm.trans (((hd u).1 hh).2 y)
