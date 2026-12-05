import OMAReductions.R_arxiv_2309_16252_R1

/-!
# Balanced commutator presentations (`arxiv-2309.16252.R1.H2`)

Given `w : Fin n → commutator (FreeGroup (Fin n))` and relators
`R = Set.range (fun i => FreeGroup.of i * (w i).val⁻¹)`:
1. In `PresentedGroup R`, every generator `mk (FreeGroup.of i)` equals `mk (w i).val`, which lies
   in `commutator (PresentedGroup R)` because `mk` maps commutators into commutators. By induction
   on `FreeGroup (Fin n)` and surjectivity of `mk`, `commutator (PresentedGroup R) = ⊤`.
2. Any surjective homomorphism `f : FreeGroup (Fin n) →* H` satisfying
   `f (FreeGroup.of i) = f (w i).val` vanishes on `R`, hence on `Subgroup.normalClosure R`, and
   descends via `QuotientGroup.lift` to a surjective homomorphism `PresentedGroup R →* H`.
-/

theorem OMA.solution : OMA.R_arxiv_2309_16252_R1.H2 := by
  intro n w
  let R : Set (FreeGroup (Fin n)) := Set.range fun i => FreeGroup.of i * (w i).val⁻¹
  let N : Subgroup (FreeGroup (Fin n)) := Subgroup.normalClosure R
  constructor
  · have hmap : ∀ z ∈ commutator (FreeGroup (Fin n)),
        PresentedGroup.mk R z ∈ commutator (PresentedGroup R) := by
      have hle : commutator (FreeGroup (Fin n)) ≤
          (commutator (PresentedGroup R)).comap (PresentedGroup.mk R) := by
        rw [commutator_def, Subgroup.commutator_le]
        intro a _ b _
        rw [Subgroup.mem_comap, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
          ← commutatorElement_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
      exact fun z hz => hle hz
    have hgen : ∀ i : Fin n,
        PresentedGroup.mk R (FreeGroup.of i) = PresentedGroup.mk R (w i).val := by
      intro i
      have h1 : PresentedGroup.mk R (FreeGroup.of i * (w i).val⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    have hall : ∀ x : FreeGroup (Fin n),
        PresentedGroup.mk R x ∈ commutator (PresentedGroup R) := by
      intro x
      induction x using FreeGroup.induction_on with
      | C1 =>
        rw [map_one]
        exact Subgroup.one_mem _
      | of i =>
        rw [hgen i]
        exact hmap (w i).val (w i).2
      | inv_of i _ =>
        rw [map_inv]
        exact Subgroup.inv_mem _ (by rw [hgen i]; exact hmap (w i).val (w i).2)
      | mul x y hx hy =>
        rw [map_mul]
        exact Subgroup.mul_mem _ hx hy
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective R y
    exact hall x
  · intro H _ f hf hfeq
    have hker : N ≤ f.ker := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hfeq i, mul_inv_cancel]
    let g : PresentedGroup R →* H := QuotientGroup.lift N f (fun x hx => hker hx)
    refine ⟨g, fun y => ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨PresentedGroup.mk R x, rfl⟩
