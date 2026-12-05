import OMAStatements.S_arxiv_2309_16252

-- Reduction arxiv-2309.16252.R1 of On the finite images of finitely generated perfect groups
-- Credit: @ilpoli
-- Nikolov's balanced-presentation construction: https://arxiv.org/abs/2309.16252

namespace OMA.R_arxiv_2309_16252_R1

/-- For fixed d, a finite dictionary of commutator words works in all finite targets.
The generating tuple and the word chosen for each generator may depend on the target. -/
def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (n : ℕ) (W : Finset (commutator (FreeGroup (Fin n)))),
    ∀ (H : Type) [Group H] [Finite H], commutator H = ⊤ →
      (∃ s : Finset H, s.card ≤ d ∧ Subgroup.closure (s : Set H) = ⊤) →
      ∃ f : FreeGroup (Fin n) →* H, Function.Surjective f ∧
        ∀ i, ∃ w ∈ W, f (FreeGroup.of i) = f w.val

/-- Equating each free generator to a commutator word gives a perfect presentation.
Every generating solution of these equations in any group induces a quotient map. -/
def H2 : Prop :=
  ∀ (n : ℕ) (w : Fin n → commutator (FreeGroup (Fin n))),
    let R := Set.range fun i ↦ FreeGroup.of i * (w i).val⁻¹
    commutator (PresentedGroup R) = ⊤ ∧
      ∀ (H : Type) [Group H] (f : FreeGroup (Fin n) →* H), Function.Surjective f →
        (∀ i, f (FreeGroup.of i) = f (w i).val) →
        ∃ g : PresentedGroup R →* H, Function.Surjective g

lemma product_perfect {I : Type} [Finite I] (G : I → Type) [∀ i, Group (G i)]
    (h : ∀ i, commutator (G i) = ⊤) : commutator (∀ i, G i) = ⊤ := by
  have p := Subgroup.commutator_pi_pi_of_finite (fun i ↦ (⊤ : Subgroup (G i)))
    (fun i ↦ (⊤ : Subgroup (G i)))
  simpa only [Subgroup.pi_top, ← commutator_def, h] using p

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2309_16252.main := by
  classical
  intro h₁ h₂ d hd
  obtain ⟨n, W, hW⟩ := h₁ d hd
  let G (v : Fin n → W) := PresentedGroup (Set.range fun i ↦ FreeGroup.of i * (v i).val.val⁻¹)
  let (v : Fin n → W) : Group (G v) := inferInstanceAs (Group (PresentedGroup _))
  let (v : Fin n → W) : Group.FG (G v) := Group.fg_of_surjective (PresentedGroup.mk_surjective _)
  have hp (v : Fin n → W) : commutator (G v) = ⊤ := (h₂ n (fun i ↦ (v i).val)).1
  refine ⟨∀ v, G v, inferInstance, inferInstance, product_perfect G hp, ?_⟩
  intro H _ _ hH hs
  obtain ⟨f, hf, h⟩ := hW H hH hs
  choose w hw heq using h
  let v : Fin n → W := fun i ↦ ⟨w i, hw i⟩
  obtain ⟨g, hg⟩ := (h₂ n (fun i ↦ (v i).val)).2 H f hf heq
  exact ⟨g.comp (Pi.evalMonoidHom G v), hg.comp (Function.surjective_eval v)⟩

end OMA.R_arxiv_2309_16252_R1
