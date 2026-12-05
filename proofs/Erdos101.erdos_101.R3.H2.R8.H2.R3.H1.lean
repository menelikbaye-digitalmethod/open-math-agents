import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R3

namespace OMA.S101bx

lemma fin2_cases (u : Fin 2) : u = 0 ∨ u = 1 := by
  revert u; decide

lemma fin2_ne : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  decide

lemma shp_sum (j : Fin 4) :
    ∑ i : Fin 4, (if i = j then 0 else if (i : ℕ) < (j : ℕ) then 2 else 1) = 3 + (j : ℕ) := by
  revert j; decide

lemma degen_sum (j : Fin 4) : ∑ i : Fin 4, (if i = j then 1 else 2) = 7 := by
  revert j; decide

/-- Cauchy-Schwarz along the fibres of a map. -/
lemma card_sq_le {α β : Type*} [DecidableEq β] (S : Finset α) (T : Finset β) (φ : α → β)
    (h : ∀ s ∈ S, φ s ∈ T) :
    S.card ^ 2 ≤ T.card * ((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).card := by
  have h1 : S.card = ∑ t ∈ T, (S.filter (fun s => φ s = t)).card :=
    Finset.card_eq_sum_card_fiberwise h
  have h2 : ((S ×ˢ S).filter (fun p => φ p.1 = φ p.2)).card
      = ∑ t ∈ T, (S.filter (fun s => φ s = t)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => φ p.1) (t := T)]
    · apply Finset.sum_congr rfl
      intro t _
      rw [sq, ← Finset.card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hat⟩
        exact ⟨⟨ha, hat⟩, hb, hab.symm.trans hat⟩
      · rintro ⟨⟨ha, hat⟩, hb, hbt⟩
        exact ⟨⟨⟨ha, hb⟩, hat.trans hbt.symm⟩, hat⟩
    · intro p hp
      exact h _ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

lemma pi_card_le {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*}
    (t : ∀ i, Finset (β i)) (c : ι → ℕ) (n : ℕ) (h : ∀ i, (t i).card ≤ n ^ c i) :
    (Fintype.piFinset t).card ≤ n ^ ∑ i, c i := by
  rw [Fintype.card_piFinset, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => h i)

open scoped Classical

variable {X : Type*}

lemma const_of_eq {f : Fin 2 → X} (h : f 0 = f 1) : (fun _ : Fin 2 => f 0) = f := by
  funext u
  rcases fin2_cases u with rfl | rfl
  · rfl
  · exact h

lemma upd_zero (s : Fin 4 → Fin 2 → X) (j : Fin 4) (a b : X) :
    Function.update s j ![a, b] j 0 = a := by
  simp

lemma upd_one (s : Fin 4 → Fin 2 → X) (j : Fin 4) (a b : X) :
    Function.update s j ![a, b] j 1 = b := by
  simp

/-- Level `j`: coordinates `i ≥ j` are constant pairs, all transversals lie in `E`. -/
noncomputable def lvl (B : Finset X) (E : Finset (Fin 4 → X)) (j : ℕ) :
    Finset (Fin 4 → Fin 2 → X) :=
  (Fintype.piFinset (fun _ : Fin 4 => Fintype.piFinset (fun _ : Fin 2 => B))).filter
    (fun g => (∀ i : Fin 4, j ≤ i.val → g i 0 = g i 1) ∧
      ∀ v : Fin 4 → Fin 2, (fun i => g i (v i)) ∈ E)

lemma mem_lvl {B : Finset X} {E : Finset (Fin 4 → X)} {j : ℕ} {g : Fin 4 → Fin 2 → X} :
    g ∈ lvl B E j ↔ (∀ i u, g i u ∈ B) ∧ (∀ i : Fin 4, j ≤ i.val → g i 0 = g i 1) ∧
      ∀ v : Fin 4 → Fin 2, (fun i => g i (v i)) ∈ E := by
  unfold lvl
  rw [Finset.mem_filter]
  simp only [Fintype.mem_piFinset]

/-- Forget coordinate `j`. -/
def phi (j : Fin 4) (s : Fin 4 → Fin 2 → X) : Fin 4 → Option (Fin 2 → X) :=
  fun i => if i = j then none else some (s i)

lemma phi_eq {j : Fin 4} {s s' : Fin 4 → Fin 2 → X} (h : phi j s = phi j s')
    {i : Fin 4} (hij : i ≠ j) : s i = s' i := by
  have h' := congrFun h i
  simpa [phi, hij] using h'

noncomputable def shp (B : Finset X) (j : Fin 4) (i : Fin 4) : Finset (Option (Fin 2 → X)) :=
  if i = j then {none} else
    if (i : ℕ) < (j : ℕ) then (Fintype.piFinset (fun _ : Fin 2 => B)).image some
    else (B.image (fun x => fun _ : Fin 2 => x)).image some

lemma shp_card (B : Finset X) (j i : Fin 4) :
    (shp B j i).card ≤
      B.card ^ (if i = j then 0 else if (i : ℕ) < (j : ℕ) then 2 else 1) := by
  unfold shp
  split_ifs
  · simp
  · refine Finset.card_image_le.trans ?_
    simp
  · refine Finset.card_image_le.trans (Finset.card_image_le.trans ?_)
    simp

lemma double (B : Finset X) (E : Finset (Fin 4 → X)) (j : Fin 4) :
    (lvl B E (j : ℕ)).card ^ 2 ≤ B.card ^ (3 + (j : ℕ)) * (lvl B E ((j : ℕ) + 1)).card := by
  have hmap : ∀ s ∈ lvl B E (j : ℕ), phi j s ∈ Fintype.piFinset (shp B j) := by
    intro s hs
    rw [mem_lvl] at hs
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hij : i = j
    · simp [phi, shp, hij]
    · by_cases hlt : (i : ℕ) < (j : ℕ)
      · simp only [phi, shp, if_neg hij, if_pos hlt]
        exact Finset.mem_image_of_mem _ (Fintype.mem_piFinset.mpr (hs.1 i))
      · simp only [phi, shp, if_neg hij, if_neg hlt]
        apply Finset.mem_image_of_mem
        exact Finset.mem_image.mpr ⟨s i 0, hs.1 i 0, const_of_eq (hs.2.1 i (not_lt.mp hlt))⟩
  have hT : (Fintype.piFinset (shp B j)).card ≤ B.card ^ (3 + (j : ℕ)) := by
    have h := pi_card_le (shp B j)
      (fun i => if i = j then 0 else if (i : ℕ) < (j : ℕ) then 2 else 1) B.card (shp_card B j)
    rw [shp_sum j] at h
    exact h
  have hpairs : (((lvl B E (j : ℕ)) ×ˢ (lvl B E (j : ℕ))).filter
      (fun p => phi j p.1 = phi j p.2)).card ≤ (lvl B E ((j : ℕ) + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun p => Function.update p.1 j ![p.1 j 0, p.2 j 0])
    · rintro ⟨s, s'⟩ hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hs, hs'⟩ := Finset.mem_product.mp hp'.1
      have hφ : phi j s = phi j s' := hp'.2
      rw [mem_lvl] at hs hs'
      change Function.update s j ![s j 0, s' j 0] ∈ lvl B E ((j : ℕ) + 1)
      rw [mem_lvl]
      refine ⟨?_, ?_, ?_⟩
      · intro i u
        by_cases hij : i = j
        · subst hij
          rcases fin2_cases u with rfl | rfl
          · rw [upd_zero]
            exact hs.1 i 0
          · rw [upd_one]
            exact hs'.1 i 0
        · rw [Function.update_of_ne hij]
          exact hs.1 i u
      · intro i hi
        have hij : i ≠ j := by
          intro h
          subst h
          omega
        rw [Function.update_of_ne hij]
        exact hs.2.1 i (by omega)
      · intro v
        rcases fin2_cases (v j) with hv | hv
        · have hfun : (fun i => Function.update s j ![s j 0, s' j 0] i (v i))
              = fun i => s i (v i) := by
            funext i
            by_cases hij : i = j
            · subst hij
              rw [hv, upd_zero]
            · rw [Function.update_of_ne hij]
          rw [hfun]
          exact hs.2.2 v
        · have hfun : (fun i => Function.update s j ![s j 0, s' j 0] i (v i))
              = fun i => s' i (v i) := by
            funext i
            by_cases hij : i = j
            · subst hij
              rw [hv, upd_one]
              exact hs'.2.1 i le_rfl
            · rw [Function.update_of_ne hij, phi_eq hφ hij]
          rw [hfun]
          exact hs'.2.2 v
    · rintro ⟨s, s'⟩ hp ⟨t, t'⟩ hq heq
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hs, hs'⟩ := Finset.mem_product.mp hp'.1
      obtain ⟨ht, ht'⟩ := Finset.mem_product.mp hq'.1
      have hφ : phi j s = phi j s' := hp'.2
      have hψ : phi j t = phi j t' := hq'.2
      rw [mem_lvl] at hs hs' ht ht'
      have heq' : Function.update s j ![s j 0, s' j 0]
          = Function.update t j ![t j 0, t' j 0] := heq
      have hne : ∀ i, i ≠ j → s i = t i := by
        intro i hij
        have h := congrFun heq' i
        rwa [Function.update_of_ne hij, Function.update_of_ne hij] at h
      have h0 : s j 0 = t j 0 := by
        have h := congrFun (congrFun heq' j) 0
        rwa [upd_zero, upd_zero] at h
      have h1 : s' j 0 = t' j 0 := by
        have h := congrFun (congrFun heq' j) 1
        rwa [upd_one, upd_one] at h
      have hst : s = t := by
        funext i
        by_cases hij : i = j
        · subst hij
          funext u
          rcases fin2_cases u with rfl | rfl
          · exact h0
          · exact (hs.2.1 i le_rfl).symm.trans (h0.trans (ht.2.1 i le_rfl))
        · exact hne i hij
      have hst' : s' = t' := by
        funext i
        by_cases hij : i = j
        · subst hij
          funext u
          rcases fin2_cases u with rfl | rfl
          · exact h1
          · exact (hs'.2.1 i le_rfl).symm.trans (h1.trans (ht'.2.1 i le_rfl))
        · exact (phi_eq hφ hij).symm.trans ((hne i hij).trans (phi_eq hψ hij))
      exact Prod.ext hst hst'
  exact (card_sq_le _ _ (phi j) hmap).trans (Nat.mul_le_mul hT hpairs)

lemma chain (B : Finset X) (E : Finset (Fin 4 → X)) :
    (lvl B E 0).card ^ 16 ≤ B.card ^ 56 * (lvl B E 4).card := by
  have h0 : (lvl B E 0).card ^ 2 ≤ B.card ^ 3 * (lvl B E 1).card := double B E 0
  have h1 : (lvl B E 1).card ^ 2 ≤ B.card ^ 4 * (lvl B E 2).card := double B E 1
  have h2 : (lvl B E 2).card ^ 2 ≤ B.card ^ 5 * (lvl B E 3).card := double B E 2
  have h3 : (lvl B E 3).card ^ 2 ≤ B.card ^ 6 * (lvl B E 4).card := double B E 3
  generalize (lvl B E 0).card = a0 at *
  generalize (lvl B E 1).card = a1 at *
  generalize (lvl B E 2).card = a2 at *
  generalize (lvl B E 3).card = a3 at *
  generalize (lvl B E 4).card = a4 at *
  generalize B.card = n at *
  calc a0 ^ 16 = (a0 ^ 2) ^ 8 := by ring
    _ ≤ (n ^ 3 * a1) ^ 8 := Nat.pow_le_pow_left h0 8
    _ = n ^ 24 * (a1 ^ 2) ^ 4 := by ring
    _ ≤ n ^ 24 * (n ^ 4 * a2) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 4)
    _ = n ^ 40 * (a2 ^ 2) ^ 2 := by ring
    _ ≤ n ^ 40 * (n ^ 5 * a3) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
    _ = n ^ 50 * a3 ^ 2 := by ring
    _ ≤ n ^ 50 * (n ^ 6 * a4) := Nat.mul_le_mul_left _ h3
    _ = n ^ 56 * a4 := by ring

lemma card_le_lvl0 (B : Finset X) (E : Finset (Fin 4 → X)) (hE : ∀ e ∈ E, ∀ i, e i ∈ B) :
    E.card ≤ (lvl B E 0).card := by
  apply Finset.card_le_card_of_injOn (fun e => fun i _ => e i)
  · intro e he
    have he' : e ∈ E := Finset.mem_coe.mp he
    change (fun i (_ : Fin 2) => e i) ∈ lvl B E 0
    rw [mem_lvl]
    exact ⟨fun i _ => hE e he' i, fun _ _ => rfl, fun _ => he'⟩
  · intro e _ e' _ h
    funext i
    exact congrFun (congrFun h i) 0

lemma degen_card (B : Finset X) (j : Fin 4) :
    ((Fintype.piFinset (fun _ : Fin 4 => Fintype.piFinset (fun _ : Fin 2 => B))).filter
      (fun g => g j 0 = g j 1)).card ≤ B.card ^ 7 := by
  have hsub : (Fintype.piFinset (fun _ : Fin 4 => Fintype.piFinset (fun _ : Fin 2 => B))).filter
      (fun g => g j 0 = g j 1) ⊆ Fintype.piFinset (fun i : Fin 4 =>
        if i = j then B.image (fun x => fun _ : Fin 2 => x)
        else Fintype.piFinset (fun _ : Fin 2 => B)) := by
    intro g hg
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hg
    rw [Fintype.mem_piFinset]
    intro i
    by_cases hi : i = j
    · subst hi
      rw [if_pos rfl]
      exact Finset.mem_image.mpr ⟨g i 0, Fintype.mem_piFinset.mp (hg.1 i) 0, const_of_eq hg.2⟩
    · rw [if_neg hi]
      exact hg.1 i
  refine (Finset.card_le_card hsub).trans ?_
  have h := pi_card_le (fun i : Fin 4 =>
        if i = j then B.image (fun x => fun _ : Fin 2 => x)
        else Fintype.piFinset (fun _ : Fin 2 => B)) (fun i => if i = j then 1 else 2) B.card ?_
  · rw [degen_sum j] at h
    exact h
  · intro i
    split_ifs
    · refine Finset.card_image_le.trans ?_
      simp
    · simp

lemma box_le (B : Finset X) (E : Finset (Fin 4 → X)) :
    (lvl B E 4).card ≤
      ((lvl B E 4).filter (fun f => ∀ i, f i 0 ≠ f i 1)).card + 4 * B.card ^ 7 := by
  have hsub : lvl B E 4 ⊆ (lvl B E 4).filter (fun f => ∀ i, f i 0 ≠ f i 1) ∪
      (Finset.univ : Finset (Fin 4)).biUnion (fun j =>
        (Fintype.piFinset (fun _ : Fin 4 => Fintype.piFinset (fun _ : Fin 2 => B))).filter
          (fun g => g j 0 = g j 1)) := by
    intro f hf
    by_cases h : ∀ i, f i 0 ≠ f i 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hf, h⟩)
    · obtain ⟨j, hj'⟩ := not_forall.mp h
      have hj : f j 0 = f j 1 := not_not.mp hj'
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩)
      refine Finset.mem_filter.mpr ⟨?_, hj⟩
      rw [mem_lvl] at hf
      exact Fintype.mem_piFinset.mpr (fun i => Fintype.mem_piFinset.mpr (hf.1 i))
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((Finset.univ : Finset (Fin 4)).biUnion (fun j =>
        (Fintype.piFinset (fun _ : Fin 4 => Fintype.piFinset (fun _ : Fin 2 => B))).filter
          (fun g => g j 0 = g j 1))).card ≤ (Finset.univ : Finset (Fin 4)).card * B.card ^ 7 :=
    Finset.card_biUnion_le_card_mul _ _ _ (fun j _ => degen_card B j)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  exact h1.trans (Nat.add_le_add_left h2 _)

theorem key (X : Type*) : ∀ d : ℕ, 0 < d → ∃ k m : ℕ, 0 < k ∧ ∀ B : Finset X, m ≤ B.card →
    ∀ E : Finset (Fin 4 → X), (∀ e ∈ E, ∀ i, e i ∈ B) →
    B.card ^ 4 ≤ d * E.card →
    ∃ F : Finset (Fin 4 → Fin 2 → X), B.card ^ 8 ≤ k * F.card ∧
      ∀ f ∈ F, (∀ i, Function.Injective (f i)) ∧
        ∀ v : Fin 4 → Fin 2, (fun i => f i (v i)) ∈ E := by
  intro d hd
  refine ⟨2 * d ^ 16, 8 * d ^ 16 + 1, by positivity, ?_⟩
  intro B hB E hE hdens
  refine ⟨(lvl B E 4).filter (fun f => ∀ i, f i 0 ≠ f i 1), ?_, ?_⟩
  · have h1 := card_le_lvl0 B E hE
    have h2 := chain B E
    have h3 := box_le B E
    generalize ((lvl B E 4).filter (fun f => ∀ i, f i 0 ≠ f i 1)).card = c at *
    generalize (lvl B E 0).card = a0 at *
    generalize (lvl B E 4).card = a4 at *
    generalize B.card = n at *
    have hnpos : 0 < n := Nat.lt_of_lt_of_le (Nat.succ_pos _) hB
    have h4 : n ^ 56 * n ^ 8 ≤ n ^ 56 * (d ^ 16 * a4) := by
      calc n ^ 56 * n ^ 8 = (n ^ 4) ^ 16 := by ring
        _ ≤ (d * E.card) ^ 16 := Nat.pow_le_pow_left hdens 16
        _ = d ^ 16 * E.card ^ 16 := by ring
        _ ≤ d ^ 16 * a0 ^ 16 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 16)
        _ ≤ d ^ 16 * (n ^ 56 * a4) := Nat.mul_le_mul_left _ h2
        _ = n ^ 56 * (d ^ 16 * a4) := by ring
    have h5 : n ^ 8 ≤ d ^ 16 * a4 := Nat.le_of_mul_le_mul_left h4 (pow_pos hnpos 56)
    have h6 : d ^ 16 * a4 ≤ d ^ 16 * c + 4 * (d ^ 16 * n ^ 7) := by
      calc d ^ 16 * a4 ≤ d ^ 16 * (c + 4 * n ^ 7) := Nat.mul_le_mul_left _ h3
        _ = d ^ 16 * c + 4 * (d ^ 16 * n ^ 7) := by ring
    have h7 : 8 * (d ^ 16 * n ^ 7) ≤ n ^ 8 := by
      calc 8 * (d ^ 16 * n ^ 7) = (8 * d ^ 16) * n ^ 7 := by ring
        _ ≤ n * n ^ 7 := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hB)
        _ = n ^ 8 := by ring
    have h8 : n ^ 8 ≤ 2 * (d ^ 16 * c) := by linarith
    calc n ^ 8 ≤ 2 * (d ^ 16 * c) := h8
      _ = 2 * d ^ 16 * c := by ring
  · intro f hf
    rw [Finset.mem_filter, mem_lvl] at hf
    refine ⟨fun i a b hab => ?_, hf.1.2.2⟩
    by_contra hne
    rcases fin2_ne a b hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hf.2 i hab
    · exact hf.2 i hab.symm

end OMA.S101bx

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R3.H1 := by
  intro d hd
  exact OMA.S101bx.key _ d hd
