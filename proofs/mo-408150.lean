import OMAStatements.S_mo_408150

open Finset
open scoped BigOperators

namespace OMA.S_mo_408150

/-- The multiplicity of a face in a family of blocks. -/
private def multiplicity (C : Finset (Finset (Fin 7))) (S : Finset (Fin 7)) : ℕ :=
  (C.filter fun B => S ⊆ B).card

private lemma complement_card (S : Finset (Fin 7)) : Sᶜ.card = 7 - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

/-- A block containing S contributes one for each of its vertices outside S. -/
private lemma sum_extensions (C : Finset (Finset (Fin 7)))
    (hC : ∀ B ∈ C, B.card = 4) (S : Finset (Fin 7)) :
    ∑ x ∈ Sᶜ, multiplicity C (insert x S) = (4 - S.card) * multiplicity C S := by
  calc
    _ = ∑ x ∈ Sᶜ, ∑ B ∈ C, if insert x S ⊆ B then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      exact (Finset.sum_boole (R := ℕ) (fun B => insert x S ⊆ B) C).symm
    _ = ∑ B ∈ C, if S ⊆ B then 4 - S.card else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro B hB
      by_cases h : S ⊆ B
      · simp only [Finset.insert_subset_iff, h, and_true, if_true]
        rw [Finset.sum_boole (R := ℕ)]
        have hfilter : (Sᶜ.filter fun x => x ∈ B) = B \ S := by
          ext x
          simp [and_comm]
        rw [hfilter, Finset.card_sdiff_of_subset h, hC B hB, Nat.cast_id]
      · simp [Finset.insert_subset_iff, h]
    _ = _ := by
      unfold multiplicity
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.mul_comm, Nat.cast_id]

private lemma constant_le_sum {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ s, k ≤ f x) : s.card * k ≤ ∑ x ∈ s, f x := by
  calc
    s.card * k = ∑ _x ∈ s, k := by simp
    _ ≤ _ := Finset.sum_le_sum h

private lemma sum_le_constant {α : Type*} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ x ∈ s, f x ≤ k) : (∑ x ∈ s, f x) ≤ s.card * k := by
  calc
    _ ≤ ∑ _x ∈ s, k := Finset.sum_le_sum h
    _ = _ := by simp

private lemma single_add_lower_bound {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (k : ℕ) (h : ∀ x ∈ s, k ≤ f x) {x : α} (hx : x ∈ s) :
    (s.card - 1) * k + f x ≤ ∑ y ∈ s, f y := by
  rw [← Finset.sum_erase_add s f hx]
  apply Nat.add_le_add_right
  rw [← Finset.card_erase_of_mem hx]
  exact constant_le_sum (s.erase x) f k fun y hy => h y (Finset.mem_of_mem_erase hy)

private lemma pair_card {x y : Fin 7} (h : x ≠ y) : ({x, y} : Finset (Fin 7)).card = 2 := by
  simp [h]

/-- Eleven four-element blocks cannot cover all the triples on seven vertices. -/
private lemma no_cover (C : Finset (Finset (Fin 7))) (hcard : C.card = 11)
    (hC : ∀ B ∈ C, B.card = 4)
    (cover : ∀ S : Finset (Fin 7), S.card = 3 → 1 ≤ multiplicity C S) : False := by
  have triple_extensions (S : Finset (Fin 7)) (hS : S.card = 2) (x : Fin 7)
      (hx : x ∈ Sᶜ) : 1 ≤ multiplicity C (insert x S) :=
    cover _ (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hx), hS])
  -- Each pair needs three blocks, so each vertex needs six.
  have pair_lower (S : Finset (Fin 7)) (hS : S.card = 2) : 3 ≤ multiplicity C S := by
    have h := constant_le_sum Sᶜ (fun x => multiplicity C (insert x S)) 1 (triple_extensions S hS)
    rw [sum_extensions C hC, complement_card, hS] at h
    omega
  have vertex_sum (x : Fin 7) :
      ∑ y ∈ ({x} : Finset (Fin 7))ᶜ, multiplicity C {y, x} = 3 * multiplicity C {x} := by
    simpa using sum_extensions C hC {x}
  have pair_at_vertex (x y : Fin 7) (hy : y ∈ ({x} : Finset (Fin 7))ᶜ) :
      3 ≤ multiplicity C {y, x} :=
    pair_lower _ (pair_card (by simpa using hy))
  have vertex_lower (x : Fin 7) : 6 ≤ multiplicity C {x} := by
    have h := constant_le_sum ({x} : Finset (Fin 7))ᶜ
      (fun y => multiplicity C {y, x}) 3 (pair_at_vertex x)
    rw [vertex_sum, complement_card] at h
    simp only [Finset.card_singleton] at h
    omega
  have vertex_total : ∑ x : Fin 7, multiplicity C {x} = 44 := by
    simpa [multiplicity, hcard] using sum_extensions C hC ∅
  have pair_at_low (x y : Fin 7) (hy : y ∈ ({x} : Finset (Fin 7))ᶜ)
      (hlow : multiplicity C {x} = 6) : multiplicity C {y, x} = 3 := by
    have h := single_add_lower_bound ({x} : Finset (Fin 7))ᶜ
      (fun z => multiplicity C {z, x}) 3 (pair_at_vertex x) hy
    rw [vertex_sum, complement_card, hlow] at h
    simp only [Finset.card_singleton] at h
    have hl := pair_at_vertex x y hy
    omega
  -- The total of 44 forces a vertex above six and a pair through it above three.
  obtain ⟨a, ha⟩ : ∃ a : Fin 7, 6 < multiplicity C {a} := by
    by_contra! h
    have hu := sum_le_constant Finset.univ (fun x : Fin 7 => multiplicity C {x}) 6
      (fun x _ => h x)
    rw [vertex_total] at hu
    simp at hu
  obtain ⟨b, hb, habove⟩ :
      ∃ b ∈ ({a} : Finset (Fin 7))ᶜ, 3 < multiplicity C {b, a} := by
    by_contra! h
    have hu := sum_le_constant ({a} : Finset (Fin 7))ᶜ
      (fun y => multiplicity C {y, a}) 3 h
    rw [vertex_sum, complement_card] at hu
    simp only [Finset.card_singleton] at hu
    omega
  have hba : b ≠ a := by simpa using hb
  have hab : a ≠ b := Ne.symm hba
  have hbhigh : 6 < multiplicity C {b} := by
    have hl := vertex_lower b
    by_contra! h
    have h' := pair_at_low b a (by simpa using hab) (by omega)
    rw [Finset.pair_comm] at h'
    omega
  have vertex_balance :
      (∑ x ∈ ({b, a} : Finset (Fin 7))ᶜ, multiplicity C {x}) +
        (multiplicity C {b} + multiplicity C {a}) = 44 := by
    have h := Finset.sum_compl_add_sum ({b, a} : Finset (Fin 7)) (fun x => multiplicity C {x})
    rwa [vertex_total, Finset.sum_pair hba] at h
  -- Both endpoints are above six and account for the two excess incidences.
  have hexcess : multiplicity C {a} + multiplicity C {b} ≤ 14 := by
    have h := constant_le_sum ({b, a} : Finset (Fin 7))ᶜ
      (fun x => multiplicity C {x}) 6 (fun x _ => vertex_lower x)
    rw [complement_card, pair_card hba] at h
    omega
  have ha7 : multiplicity C {a} = 7 := by omega
  have others_low (x : Fin 7) (hx : x ∈ ({b, a} : Finset (Fin 7))ᶜ) :
      multiplicity C {x} = 6 := by
    have h := single_add_lower_bound ({b, a} : Finset (Fin 7))ᶜ
      (fun y => multiplicity C {y}) 6 (fun y _ => vertex_lower y) hx
    rw [complement_card, pair_card hba] at h
    have hl := vertex_lower x
    omega
  have pair_high : multiplicity C {b, a} = 6 := by
    have hs := vertex_sum a
    rw [ha7, ← Finset.sum_erase_add _ _ hb] at hs
    have herase : (({a} : Finset (Fin 7))ᶜ).erase b = ({b, a} : Finset (Fin 7))ᶜ := by
      ext x
      simp
    rw [herase] at hs
    have hconstant := Finset.sum_const_nat (s := ({b, a} : Finset (Fin 7))ᶜ)
      (f := fun x => multiplicity C {x, a}) (m := 3) (by
        intro x hx
        have hne : x ≠ b ∧ x ≠ a := by simpa using hx
        rw [Finset.pair_comm]
        exact pair_at_low x a (by simpa using Ne.symm hne.2) (others_low x hx))
    rw [complement_card, pair_card hba] at hconstant
    omega
  -- Each of the five triples through the high pair has multiplicity at most two.
  have triple_cap (x : Fin 7) (hx : x ∈ ({b, a} : Finset (Fin 7))ᶜ) :
      multiplicity C (insert x {b, a}) ≤ 2 := by
    have ⟨hxb, hxa⟩ : x ≠ b ∧ x ≠ a := by simpa using hx
    have hpair : multiplicity C {a, x} = 3 :=
      pair_at_low x a (by simpa using Ne.symm hxa) (others_low x hx)
    have hbmem : b ∈ ({a, x} : Finset (Fin 7))ᶜ := by
      simp [hba, Ne.symm hxb]
    have hacard := pair_card (Ne.symm hxa)
    have h := single_add_lower_bound ({a, x} : Finset (Fin 7))ᶜ
      (fun y => multiplicity C (insert y {a, x})) 1 (triple_extensions {a, x} hacard) hbmem
    rw [sum_extensions C hC, complement_card, hacard, hpair] at h
    have htriple : insert b ({a, x} : Finset (Fin 7)) = insert x {b, a} := by
      ext z
      simp [or_left_comm, or_comm]
    rw [htriple] at h
    omega
  have hu := sum_le_constant ({b, a} : Finset (Fin 7))ᶜ
    (fun x => multiplicity C (insert x {b, a})) 2 triple_cap
  rw [sum_extensions C hC, complement_card, pair_card hba, pair_high] at hu
  omega

/-- The complements of the missing triples would give an eleven-block cover. -/
private lemma tetrahedron_finset (E : Finset (Finset (Fin 7))) (hE : E.card = 24)
    (hUniform : ∀ e ∈ E, e.card = 3) :
    ∃ Q : Finset (Fin 7), Q.card = 4 ∧ Q.powersetCard 3 ⊆ E := by
  by_contra hNoTet
  let T := (Finset.univ : Finset (Fin 7)).powersetCard 3
  have hT : T.card = 35 := by
    rw [Finset.card_powersetCard]
    decide
  have hET : E ⊆ T := by
    intro e he
    exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hUniform e he⟩
  let C := (T \ E).image (fun e => eᶜ)
  have hcard : C.card = 11 := by
    dsimp only [C]
    rw [Finset.card_image_of_injective _ (compl_involutive.injective),
      Finset.card_sdiff_of_subset hET, hT, hE]
  have hC : ∀ B ∈ C, B.card = 4 := by
    intro B hB
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hB
    have he3 := (Finset.mem_powersetCard.1 (Finset.mem_sdiff.1 he).1).2
    rw [complement_card, he3]
  apply no_cover C hcard hC
  intro S hS
  have hScard : Sᶜ.card = 4 := by rw [complement_card, hS]
  have hnsub : ¬ Sᶜ.powersetCard 3 ⊆ E := fun hs => hNoTet ⟨Sᶜ, hScard, hs⟩
  obtain ⟨e, he, hne⟩ := Finset.not_subset.1 hnsub
  obtain ⟨hes, he3⟩ := Finset.mem_powersetCard.1 he
  have heC : eᶜ ∈ C := Finset.mem_image.2 ⟨e, Finset.mem_sdiff.2
    ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, he3⟩, hne⟩, rfl⟩
  apply Finset.card_pos.2
  refine ⟨eᶜ, Finset.mem_filter.2 ⟨heC, ?_⟩⟩
  simpa only [compl_compl] using (Finset.compl_subset_compl.2 hes)

end OMA.S_mo_408150

theorem OMA.solution : type_of% @OMA.S_mo_408150.main := by
  classical
  intro H hV hEdgeCount hUniform
  let toFinset (s : Set (Fin 7)) : Finset (Fin 7) := s.toFinite.toFinset
  have hcoe (s : Set (Fin 7)) : (↑(toFinset s) : Set (Fin 7)) = s :=
    Set.Finite.coe_toFinset _
  have hinj : Function.Injective toFinset := by
    intro s t h
    rw [← hcoe s, ← hcoe t, h]
  let E := H.edgeSet.toFinite.toFinset.image toFinset
  have hE : E.card = 24 := by
    dsimp only [E]
    rw [Finset.card_image_of_injective _ hinj]
    rw [Set.Finite.encard_eq_coe_toFinset_card H.edgeSet.toFinite] at hEdgeCount
    exact_mod_cast hEdgeCount
  have hEUniform : ∀ e ∈ E, e.card = 3 := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 he
    have h := hUniform s ((Set.Finite.mem_toFinset _).1 hs)
    rw [← hcoe s, Set.encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  obtain ⟨Q, hQ, hTet⟩ := OMA.S_mo_408150.tetrahedron_finset E hE hEUniform
  refine ⟨↑Q, by simp [hQ], by simp [hV], ?_⟩
  intro s hs hs3
  have hsQ : toFinset s ⊆ Q := by
    rw [← Finset.coe_subset, hcoe]
    exact hs
  have hsCard : (toFinset s).card = 3 := by
    rw [← hcoe s, Set.encard_coe_eq_coe_finsetCard] at hs3
    exact_mod_cast hs3
  obtain ⟨t, ht, hts⟩ := Finset.mem_image.1 (hTet (Finset.mem_powersetCard.2 ⟨hsQ, hsCard⟩))
  rwa [hinj hts, Set.Finite.mem_toFinset] at ht
