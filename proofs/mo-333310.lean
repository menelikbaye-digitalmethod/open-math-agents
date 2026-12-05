import OMAStatements.S_mo_333310

-- Statement by @marcusbuffett. Original proof in PR #60683.

open OMA.S_mo_333310

private theorem forward {n m : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {f : Fin n → Fin n} (hf : IsKernelMatchingMap G D f)
    (hm : (D.image f).card = m) : HasMatching G m ∧ HasIndependentSet G m := by
  classical
  let e := Finset.equivFinOfCardEq hm
  let c (i : Fin m) : Fin n := (e.symm i).val
  have hc : Function.Injective c := Subtype.val_injective.comp e.symm.injective
  have hpre (i : Fin m) : ∃ x ∈ D, f x = c i := Finset.mem_image.mp (e.symm i).prop
  choose a ha hfa using hpre
  choose b hb hne hfb hed using fun i => hf.2.1 (a i) (ha i)
  have hbc (i : Fin m) : f (b i) = c i := (hfb i).trans (hfa i)
  have idx {i j : Fin m} {u v : Fin n} (hu : f u = c i) (hv : f v = c j)
      (h : u = v) : i = j := hc (hu.symm.trans ((congrArg f h).trans hv))
  refine ⟨⟨a, b, hed, Function.Injective.sumElim
    (fun i j h => idx (hfa i) (hfa j) h) (fun i j h => idx (hbc i) (hbc j) h) ?_⟩,
    ⟨c, hc, ?_⟩⟩
  · intro i j h
    obtain rfl := idx (hfa i) (hbc j) h
    exact hne i h.symm
  · intro i j
    simpa only [hfa] using hf.1 (a i) (ha i) (a j) (ha j)

private theorem matchingMap_of_matching_independent {n m : ℕ} {G : SimpleGraph (Fin n)}
    (hm : HasMatching G m) (hi : HasIndependentSet G m) :
    ∃ (D : Finset (Fin n)) (f : Fin n → Fin n),
      IsKernelMatchingMap G D f ∧ (D.image f).card = m := by
  classical
  obtain ⟨a, b, hab, hg⟩ := hm
  obtain ⟨c, hcinj, hc⟩ := hi
  let g := Sum.elim a b
  let p : Fin m ⊕ Fin m → Fin m := Sum.elim id id
  let f := Function.extend g (c ∘ p) id
  have hf (i) : f (g i) = c (p i) := hg.extend_apply _ _ _
  refine ⟨Finset.univ.image g, f, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies, hf]
    exact fun i j => hc (p i) (p j)
  · simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
    intro i
    refine ⟨g i.swap, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_, ?_, ?_⟩
    · intro h
      have e := hg h
      cases i <;> cases e
    · rw [hf, hf]
      cases i <;> rfl
    · cases i with
      | inl i => exact hab i
      | inr i => exact (hab i).symm
  · simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies, hf]
    intro i j k hij hjk
    have h₁ := hcinj hij
    have h₂ := hcinj hjk
    cases i <;> cases j <;> cases k <;> simp_all [p]
  · have hp : Function.Surjective p := fun i => ⟨.inl i, rfl⟩
    rw [Finset.image_image, show f ∘ g = c ∘ p from funext hf,
      ← Finset.image_image, Finset.image_univ_of_surjective hp,
      Finset.card_image_of_injective _ hcinj]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_333310.main := by
  intro n G m
  constructor
  · rintro ⟨D, f, hf, hm⟩
    exact forward hf hm
  · rintro ⟨hm, hi⟩
    exact matchingMap_of_matching_independent hm hi
