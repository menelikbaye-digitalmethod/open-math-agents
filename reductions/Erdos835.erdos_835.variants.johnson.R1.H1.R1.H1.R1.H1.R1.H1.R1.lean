import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Data.ZMod.Basic

/-! A complement-based certificate for the cyclic Johnson construction. -/

open Finset

namespace OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-- It suffices to specify blocks with at most eight points in the cycle.
The extra intersection restriction involves only blocks with exactly eight. -/
def H1 : Prop :=
  let M := (Finset.univ : Finset (Fin 32)).filter (fun a => a.val < 17)
  let rot := fun (i : Fin 17) (a : Fin 32) =>
    if a.val < 17 then Fin.ofNat 32 ((a.val + i.val) % 17) else a
  ∃ E : Finset (Finset (Fin 32)),
    (∀ A ∈ E, A.card = 16 ∧ (A ∩ M).card ≤ 8) ∧
    (∀ A : Finset (Fin 32), A.card = 16 → (A ∩ M).card ≤ 8 →
      ∃! i : Fin 17, A.image (rot i) ∈ E) ∧
    (∀ A ∈ E, ∀ B ∈ E, A ≠ B → (A ∩ B).card ≠ 15) ∧
    (∀ A ∈ E, ∀ B ∈ E, (A ∩ M).card = 8 → (B ∩ M).card = 8 → (A ∩ B).card ≠ 1)

/-- On a clique of seventeen one-point completions, orbit selection is
injective when the selected blocks form a packing. It is then bijective. -/
def H2 : Prop :=
  ∀ (D : Finset (Finset (Fin 32))) (r : Fin 17 → Fin 32 → Fin 32),
    (∀ i, Function.Injective (r i)) → (∀ a, r 0 a = a) →
    (∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≠ 15) →
    (∀ A : Finset (Fin 32), A.card = 16 → (31 : Fin 32) ∈ A →
      ∃! i : Fin 17, A.image (r i) ∈ D) →
    ∀ S : Finset (Fin 32), S.card = 15 → (31 : Fin 32) ∈ S →
      ∃! a : Fin 32, a ∉ S ∧ insert a S ∈ D

/-- The packing and orbit conditions force exact coverage on the anchor slice. -/
theorem packing_covers : H2 := by
  classical
  intro D r hr hzero hpack horbit S hS h31
  let T := ↥(Sᶜ : Finset (Fin 32))
  have hnot (a : T) : (a : Fin 32) ∉ S := Finset.mem_compl.mp a.property
  have hor (a : T) : ∃! i : Fin 17, (insert (a : Fin 32) S).image (r i) ∈ D :=
    horbit _ (by rw [Finset.card_insert_of_notMem (hnot a), hS]) (Finset.mem_insert_of_mem h31)
  let f (a : T) : Fin 17 := (hor a).exists.choose
  have hf (a : T) : (insert (a : Fin 32) S).image (r (f a)) ∈ D := (hor a).exists.choose_spec
  have hinj : Function.Injective f := by
    intro a b he
    by_contra hab
    have hab' : (a : Fin 32) ≠ b := fun h => hab (Subtype.ext h)
    have hAB : insert (a : Fin 32) S ≠ insert (b : Fin 32) S := by
      intro eq
      have hm : (a : Fin 32) ∈ insert (b : Fin 32) S := eq ▸ Finset.mem_insert_self _ _
      simp [hab', hnot a] at hm
    have hI : insert (a : Fin 32) S ∩ insert (b : Fin 32) S = S := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_insert]
      by_cases hy : y ∈ S
      · simp [hy]
      · simpa [hy] using (fun h : y = (a : Fin 32) ∧ y = (b : Fin 32) => hab' (h.1.symm.trans h.2))
    have hB := hf b
    rw [← he] at hB
    have hdiff := (Finset.image_injective (hr (f a))).ne hAB
    apply hpack _ (hf a) _ hB hdiff
    rw [← Finset.image_inter _ _ (hr (f a)), hI, Finset.card_image_of_injective _ (hr _), hS]
  have hcard : Fintype.card T = Fintype.card (Fin 17) := by
    simp [T, hS]
  have hsurj : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩).2
  obtain ⟨a, ha⟩ := hsurj 0
  have idImage (A : Finset (Fin 32)) : A.image (r 0) = A := by
    rw [show r 0 = id from funext hzero, Finset.image_id]
  have hD : insert (a : Fin 32) S ∈ D := by
    have h := hf a
    rwa [ha, idImage] at h
  refine ⟨a, ⟨hnot a, hD⟩, ?_⟩
  intro b hb
  let b' : T := ⟨b, Finset.mem_compl.mpr hb.1⟩
  have hzeroB : (insert b S).image (r 0) ∈ D := by rw [idImage]; exact hb.2
  have hb' : f b' = 0 := (hor b').unique (hf b') hzeroB
  exact congrArg Subtype.val (hinj (hb'.trans ha.symm))

/-- A representative family with exact coverage cannot be invariant under
negation of the moved points with every fixed point left in place. -/
theorem no_reflection_symmetry (D : Finset (Finset (Fin 32))) :
    let rot := fun (i : Fin 17) (a : Fin 32) =>
      if a.val < 17 then Fin.ofNat 32 ((a.val + i.val) % 17) else a
    let reflect := fun (a : Fin 32) =>
      if a.val < 17 then Fin.ofNat 32 ((17 - a.val) % 17) else a
    (∀ S : Finset (Fin 32), S.card = 15 → (31 : Fin 32) ∈ S →
      ∃! a : Fin 32, a ∉ S ∧ insert a S ∈ D) →
    (∀ A : Finset (Fin 32), A.card = 16 → (31 : Fin 32) ∈ A →
      ∃! i : Fin 17, A.image (rot i) ∈ D) →
    ¬ (∀ A ∈ D, A.image reflect ∈ D) := by
  intro rot reflect cover orbit symmetric
  let F := (Finset.univ : Finset (Fin 32)).filter (fun a => 17 ≤ a.val)
  let S := insert (1 : Fin 32) (insert (16 : Fin 32) ((F.erase 17).erase 18))
  let flip (i : Fin 17) := Fin.ofNat 17 (17 - i.val)
  have fixed : ∀ i : Fin 17, flip i = i → i = 0 := by
    dsimp only [flip]
    decide
  have block_forced (A : Finset (Fin 32)) (hsize : A.card = 16) (ha : (31 : Fin 32) ∈ A)
      (hflip : ∀ i, (A.image (rot i)).image reflect = A.image (rot (flip i)))
      (hzero : A.image (rot 0) = A) : A ∈ D := by
    obtain ⟨i, hi, uniq⟩ := orbit A hsize ha
    have hmirror := symmetric _ hi
    rw [hflip] at hmirror
    have h0 := fixed i (uniq _ hmirror)
    rwa [h0, hzero] at hi
  have h17 : insert (17 : Fin 32) S ∈ D := by
    apply block_forced <;> dsimp only [S, F, rot, reflect, flip] <;> decide
  have h18 : insert (18 : Fin 32) S ∈ D := by
    apply block_forced <;> dsimp only [S, F, rot, reflect, flip] <;> decide
  have n17 : (17 : Fin 32) ∉ S := by dsimp only [S, F]; decide
  have n18 : (18 : Fin 32) ∉ S := by dsimp only [S, F]; decide
  have hS : S.card = 15 := by dsimp only [S, F]; decide
  have ha : (31 : Fin 32) ∈ S := by dsimp only [S, F]; decide
  exact (show (17 : Fin 32) ≠ 18 by decide) ((cover S hS ha).unique ⟨n17,h17⟩ ⟨n18,h18⟩)

/-- The nonzero multipliers modulo seventeen form a group of order sixteen.
Any nonidentity multiplier has negation among its powers. -/
theorem no_multiplier_symmetry (D : Finset (Finset (Fin 32))) (u : ZMod 17)
    (hu : u ≠ 0) (hn : u ≠ 1) :
    let scale := fun (a : Fin 32) =>
      if a.val < 17 then Fin.ofNat 32 ((u * (a.val : ZMod 17)).val) else a
    let rot := fun (i : Fin 17) (a : Fin 32) =>
      if a.val < 17 then Fin.ofNat 32 ((a.val + i.val) % 17) else a
    (∀ S : Finset (Fin 32), S.card = 15 → (31 : Fin 32) ∈ S →
      ∃! a : Fin 32, a ∉ S ∧ insert a S ∈ D) →
    (∀ A : Finset (Fin 32), A.card = 16 → (31 : Fin 32) ∈ A →
      ∃! i : Fin 17, A.image (rot i) ∈ D) →
    ¬ (∀ A ∈ D, A.image scale ∈ D) := by
  intro scale rot cover orbit symm
  let sc (w : ZMod 17) (a : Fin 32) :=
    if a.val < 17 then Fin.ofNat 32 ((w * (a.val : ZMod 17)).val) else a
  have comp : ∀ v w : ZMod 17, ∀ a : Fin 32, sc v (sc w a) = sc (v * w) a := by
    dsimp only [sc]
    decide +kernel
  have one : ∀ a : Fin 32, sc 1 a = a := by dsimp only [sc]; decide
  have neg : ∀ a : Fin 32, sc (-1) a =
      (if a.val < 17 then Fin.ofNat 32 ((17 - a.val) % 17) else a) := by
    dsimp only [sc]
    decide
  have horder : ∀ w : ZMod 17, w ≠ 0 → w ≠ 1 → ∃ k : Fin 16, w ^ k.val = -1 := by decide
  have iterate (A : Finset (Fin 32)) (hA : A ∈ D) (k : ℕ) : A.image (sc (u ^ k)) ∈ D := by
    induction k with
    | zero => rw [pow_zero, show sc 1 = id from funext one, Finset.image_id]; exact hA
    | succ k ih =>
      have hx := symm _ ih
      change (A.image (sc (u ^ k))).image (sc u) ∈ D at hx
      rw [Finset.image_image, show sc u ∘ sc (u ^ k) = sc (u * u ^ k) from funext (comp _ _),
        ← pow_succ'] at hx
      exact hx
  obtain ⟨k, hk⟩ := horder u hu hn
  apply no_reflection_symmetry D cover orbit
  intro A hA
  have hc := iterate A hA k.val
  rwa [hk, funext neg] at hc

private theorem inter_compl_card (A B : Finset (Fin 32)) :
    (A ∩ B).card + (A ∩ Bᶜ).card = A.card := by
  have h := Finset.card_sdiff_add_card_inter A B
  have he : A \ B = A ∩ Bᶜ := by
    ext a
    simp
  rw [he, add_comm] at h
  exact h

/-- Completing by complements introduces an intersection obstruction only
between two central-layer representatives. -/
theorem main : H1 → H2 →
    OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro ⟨E,hE,hori,hpack,hcentral⟩ hCover
  let M := (Finset.univ : Finset (Fin 32)).filter (fun a => a.val < 17)
  let rot := fun (i : Fin 17) (a : Fin 32) =>
    if a.val < 17 then Fin.ofNat 32 ((a.val + i.val) % 17) else a
  let D : Finset (Finset (Fin 32)) := E ∪ E.image compl
  have hM : M.card = 17 := by decide
  have hF : (Mᶜ).card = 15 := by rw [Finset.card_compl, Fintype.card_fin, hM]
  have hr (i : Fin 17) : Function.Injective (rot i) :=
    OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1.rot_injective i
  have hr₀ (a : Fin 32) : rot 0 a = a := by
    by_cases ha : a.val < 17
    · apply Fin.ext
      simp [rot, ha, Nat.mod_eq_of_lt ha]
    · simp [rot, ha]
  have moves (i : Fin 17) (a : Fin 32) : rot i a ∈ M ↔ a ∈ M := by
    by_cases ha : a.val < 17
    · have hmod := Nat.mod_lt (a.val + i.val) (show 0 < 17 by decide)
      have hmod32 := hmod.trans (show 17 < 32 by decide)
      simp [M, rot, ha, Nat.mod_eq_of_lt hmod32, hmod]
    · simp [rot, ha]
  have stable (A : Finset (Fin 32)) (i : Fin 17) : ((A.image (rot i)) ∩ M).card = (A ∩ M).card := by
    have eq : (A ∩ M).image (rot i) = A.image (rot i) ∩ M := by
      ext b
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨a, ⟨ha, hm⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, (moves i a).mpr hm⟩
      · rintro ⟨⟨a, ha, rfl⟩, hm⟩
        exact ⟨a, ⟨ha, (moves i a).mp hm⟩, rfl⟩
    rw [← eq, Finset.card_image_of_injective _ (hr i)]
  have moved_compl (A : Finset (Fin 32)) : (A ∩ M).card + (Aᶜ ∩ M).card = 17 := by
    have h := inter_compl_card M A
    rwa [Finset.inter_comm M A, Finset.inter_comm M Aᶜ, hM] at h
  have image_comp (i : Fin 17) (A : Finset (Fin 32)) :
      Aᶜ.image (rot i) = (A.image (rot i))ᶜ := by
    ext b
    obtain ⟨a, rfl⟩ := (Finite.surjective_of_injective (hr i)) b
    simp only [Finset.mem_compl, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, he⟩ ⟨t, ht, he'⟩
      have hne := hr i (he.trans he'.symm)
      exact hu (hne ▸ ht)
    · intro h
      exact ⟨a, fun ha => h ⟨a, ha, rfl⟩, rfl⟩
  have low_mem (A : Finset (Fin 32)) (hA : (A ∩ M).card ≤ 8) : A ∈ D ↔ A ∈ E := by
    constructor
    · intro hm
      rcases Finset.mem_union.mp hm with hx | hx
      · exact hx
      · obtain ⟨B, hB, eq⟩ := Finset.mem_image.mp hx
        have hb : (B ∩ M).card ≤ 8 := (hE B hB).2
        have h := moved_compl B
        change Bᶜ = A at eq
        rw [eq] at h
        omega
    · exact Finset.mem_union_left _
  have closed (A : Finset (Fin 32)) (ha : A ∈ D) : Aᶜ ∈ D := by
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨A, h, rfl⟩)
    · obtain ⟨B, hb, he⟩ := Finset.mem_image.mp h
      change Bᶜ = A at he
      exact Finset.mem_union_left _ (by simpa [← he] using hb)
  have comp_mem (A : Finset (Fin 32)) : Aᶜ ∈ D ↔ A ∈ D :=
    ⟨fun h => by simpa only [compl_compl] using closed Aᶜ h, closed A⟩
  have low_orbit (A : Finset (Fin 32)) (hA : A.card = 16) (hlo : (A ∩ M).card ≤ 8) :
      ∃! i : Fin 17, A.image (rot i) ∈ D := by
    have low' (i : Fin 17) : (A.image (rot i) ∩ M).card ≤ 8 := by rwa [stable]
    obtain ⟨i, hi, huniq⟩ := hori A hA hlo
    exact ⟨i, (low_mem _ (low' i)).mpr hi,
      fun j hj => huniq j ((low_mem _ (low' j)).mp hj)⟩
  have orbit (A : Finset (Fin 32)) (hA : A.card = 16) : ∃! i : Fin 17, A.image (rot i) ∈ D := by
    by_cases hlo : (A ∩ M).card ≤ 8
    · exact low_orbit A hA hlo
    · have hc : (Aᶜ).card = 16 := by rw [Finset.card_compl, Fintype.card_fin, hA]
      have hc' : (Aᶜ ∩ M).card ≤ 8 := by have h := moved_compl A; omega
      obtain ⟨i, hi, huniq⟩ := low_orbit Aᶜ hc hc'
      rw [image_comp, comp_mem] at hi
      refine ⟨i, hi, fun j hj => huniq j ?_⟩
      change Aᶜ.image (rot j) ∈ D
      rwa [image_comp, comp_mem]
  have cross (A B : Finset (Fin 32)) (hA : A ∈ E) (hB : B ∈ E) : (A ∩ Bᶜ).card ≠ 15 := by
    intro hf
    have ha : A.card = 16 ∧ (A ∩ M).card ≤ 8 := hE A hA
    have hb : B.card = 16 ∧ (B ∩ M).card ≤ 8 := hE B hB
    have hab := inter_compl_card A B
    have haM := inter_compl_card A M
    have hbM := inter_compl_card B M
    let X := A ∩ Mᶜ
    let Y := B ∩ Mᶜ
    have hUnion : (X ∪ Y).card ≤ 15 := by
      rw [← hF]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hInt : (X ∩ Y).card ≤ (A ∩ B).card := by
      exact Finset.card_le_card (Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left)
    have ht := Finset.card_union_add_card_inter X Y
    change (A ∩ M).card + X.card = A.card at haM
    change (B ∩ M).card + Y.card = B.card at hbM
    have ha8 : (A ∩ M).card = 8 := by omega
    have hb8 : (B ∩ M).card = 8 := by omega
    exact hcentral A hA B hB ha8 hb8 (by omega)
  have dpack : ∀ A ∈ D, ∀ B ∈ D, A ≠ B → (A ∩ B).card ≠ 15 := by
    intro A ha B hb hne
    rcases Finset.mem_union.mp ha with hA | hA <;> rcases Finset.mem_union.mp hb with hB | hB
    · exact hpack A hA B hB hne
    · obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp hB
      exact cross A Y hA hy
    · obtain ⟨X, hx, rfl⟩ := Finset.mem_image.mp hA
      simpa only [Finset.inter_comm Xᶜ B] using cross B X hB hx
    · obtain ⟨X, hx, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨Y, hy, rfl⟩ := Finset.mem_image.mp hB
      have hn : X ≠ Y := fun h => hne (congrArg compl h)
      have hc := Finset.card_union_add_card_inter X Y
      rw [(hE X hx).1, (hE Y hy).1] at hc
      have eq : (Xᶜ ∩ Yᶜ).card = (X ∩ Y).card := by
        rw [← Finset.compl_union, Finset.card_compl, Fintype.card_fin]
        omega
      exact eq ▸ hpack X hx Y hy hn
  exact ⟨D, hCover D rot hr hr₀ dpack (fun A hA _ => orbit A hA), fun A hA _ => orbit A hA⟩

/-- The lower-movement packing is the sole remaining premise. -/
theorem of_low_blocks (h : H1) :
    OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1.H1 :=
  main h packing_covers

end OMA.R_Erdos835_erdos_835_variants_johnson_R1_H1_R1_H1_R1_H1_R1_H1_R1
