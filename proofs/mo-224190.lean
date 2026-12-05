import OMAStatements.S_mo_224190

/-!
The presentation relation makes `a ^ 2 = b ^ 3` central. Pulling the center back to the
free group contains both modular relators, hence contains their normal closure. For a
central extension, multiplying arbitrary generator lifts by the common central correction
`x ^ 2 * (y ^ 3)⁻¹` enforces the braid relation. Two such choices differ by central elements
`u, v` with `u ^ 2 = v ^ 3`; the unique parameter is `u * v⁻¹`.
-/

open OMA.S_mo_224190

private theorem braid_relation : a ^ 2 = b ^ 3 := by
  have h : genA ^ 2 * (genB ^ 3)⁻¹ ∈ braidRels := by simp [braidRels]
  change (PresentedGroup.mk braidRels genA) ^ 2 = (PresentedGroup.mk braidRels genB) ^ 3
  simpa only [map_pow] using PresentedGroup.mk_eq_mk_of_mul_inv_mem h

private theorem modular_s : s ^ 2 = 1 := by
  change (PresentedGroup.mk modRels genA) ^ 2 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by simp [modRels])

private theorem modular_t : t ^ 3 = 1 := by
  change (PresentedGroup.mk modRels genB) ^ 3 = 1
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (by simp [modRels])

private theorem project_a : project a = s := by simp [project]

private theorem project_b : project b = t := by simp [project]

private theorem project_comp_mk : project.comp (PresentedGroup.mk braidRels) =
    PresentedGroup.mk modRels := by
  apply FreeGroup.ext_hom
  intro j
  cases j
  · exact project_a
  · exact project_b

private theorem square_central : a ^ 2 ∈ Subgroup.center Braid3 := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subgroup.mem_centralizer_singleton_iff.mp
  refine PresentedGroup.generated_by braidRels (Subgroup.centralizer {a ^ 2}) ?_ x
  intro j
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  cases j
  · exact ((Commute.refl a).pow_right 2).eq
  · change b * a ^ 2 = a ^ 2 * b
    rw [braid_relation]
    exact ((Commute.refl b).pow_right 3).eq

private theorem project_central : CentralKernel project := by
  intro z hz x
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective braidRels z
  have hw : w ∈ Subgroup.normalClosure modRels := PresentedGroup.mk_eq_one_iff.mp (by
    rw [← project_comp_mk]
    exact hz)
  have hcenter : Subgroup.normalClosure modRels ≤
      (Subgroup.center Braid3).comap (PresentedGroup.mk braidRels) := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    change r ∈ ({genA ^ 2, genB ^ 3} : Set (FreeGroup Bool)) at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    change PresentedGroup.mk braidRels r ∈ Subgroup.center Braid3
    rcases hr with rfl | rfl
    · rw [map_pow]
      exact square_central
    · rw [map_pow]
      exact braid_relation ▸ square_central
  exact (Subgroup.mem_center_iff.mp (hcenter hw) x).symm

private theorem lift_pair {E : Type} [Group E] (q : E →* Modular) {x y : E}
    (hx : q x = s) (hy : q y = t) (hpow : x ^ 2 = y ^ 3) :
    ∃ f : Lift q, f.val a = x ∧ f.val b = y := by
  have h : ∀ r ∈ braidRels, FreeGroup.lift (fun j : Bool => if j then y else x) r = 1 := by
    intro r hr
    have he : r = genA ^ 2 * (genB ^ 3)⁻¹ := Set.mem_singleton_iff.mp hr
    subst r
    simp [hpow]
  let f := PresentedGroup.toGroup h
  have hfa : f a = x := PresentedGroup.toGroup.of h
  have hfb : f b = y := PresentedGroup.toGroup.of h
  refine ⟨⟨f, ?_⟩, hfa, hfb⟩
  apply PresentedGroup.ext
  intro j
  cases j
  · change q (f a) = project a
    rw [hfa, hx, project_a]
  · change q (f b) = project b
    rw [hfb, hy, project_b]

private theorem lift_a {E : Type} [Group E] {q : E →* Modular} (f : Lift q) :
    q (f.val a) = s := by
  change (q.comp f.val) a = s
  rw [f.property, project_a]

private theorem lift_b {E : Type} [Group E] {q : E →* Modular} (f : Lift q) :
    q (f.val b) = t := by
  change (q.comp f.val) b = t
  rw [f.property, project_b]

private theorem lift_pow {E : Type} [Group E] {q : E →* Modular} (f : Lift q) :
    f.val a ^ 2 = f.val b ^ 3 := by
  rw [← map_pow, braid_relation, map_pow]

private theorem exists_lift {E : Type} [Group E] (q : E →* Modular)
    (hsurj : Function.Surjective q) (hc : CentralKernel q) : Nonempty (Lift q) := by
  obtain ⟨x, hx⟩ := hsurj s
  obtain ⟨y, hy⟩ := hsurj t
  let z := x ^ 2 * (y ^ 3)⁻¹
  have hz : q z = 1 := by simp [z, hx, hy, modular_s, modular_t]
  have hpow : (z * x) ^ 2 = (z * y) ^ 3 := by
    rw [(hc z hz x).mul_pow, (hc z hz y).mul_pow]
    have eq : x ^ 2 = z * y ^ 3 := by dsimp [z]; group
    rw [eq]
    group
  obtain ⟨f, _, _⟩ := lift_pair q (by simp [hz, hx]) (by simp [hz, hy]) hpow
  exact ⟨f⟩

private theorem unique_parameter {E : Type} [Group E] {q : E →* Modular}
    (hc : CentralKernel q) (f g : Lift q) :
    ∃! c : E, q c = 1 ∧ g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b := by
  let u := g.val a * (f.val a)⁻¹
  let v := g.val b * (f.val b)⁻¹
  have hu : q u = 1 := by simp [u, lift_a]
  have hv : q v = 1 := by simp [v, lift_b]
  have hua : u * f.val a = g.val a := by simp [u]
  have hvb : v * f.val b = g.val b := by simp [v]
  have huv : u ^ 2 = v ^ 3 := mul_right_cancel <| calc
    u ^ 2 * f.val b ^ 3 = u ^ 2 * f.val a ^ 2 := by rw [lift_pow f]
    _ = (u * f.val a) ^ 2 := ((hc u hu (f.val a)).mul_pow 2).symm
    _ = (v * f.val b) ^ 3 := by rw [hua, hvb, lift_pow g]
    _ = v ^ 3 * f.val b ^ 3 := (hc v hv (f.val b)).mul_pow 3
  let c := u * v⁻¹
  have hqc : q c = 1 := by simp [c, hu, hv]
  have hc2 : c ^ 2 = v := calc
    c ^ 2 = u ^ 2 * (v⁻¹) ^ 2 := (hc u hu v⁻¹).mul_pow 2
    _ = v := by rw [huv]; group
  have hc3 : c ^ 3 = u := calc
    c ^ 3 = u ^ 3 * (v⁻¹) ^ 3 := (hc u hu v⁻¹).mul_pow 3
    _ = u ^ 3 * (v ^ 3)⁻¹ := by group
    _ = u := by rw [← huv]; group
  refine ⟨c, ⟨hqc, by rw [hc3, hua], by rw [hc2, hvb]⟩, ?_⟩
  intro d hd
  have hd3 : d ^ 3 = u := by dsimp [u]; rw [hd.2.1]; group
  have hd2 : d ^ 2 = v := by dsimp [v]; rw [hd.2.2]; group
  calc
    d = d ^ 3 * (d ^ 2)⁻¹ := by group
    _ = c := by rw [hd3, hd2]

private theorem shift_lift {E : Type} [Group E] {q : E →* Modular}
    (hc : CentralKernel q) (f : Lift q) (c : E) (hqc : q c = 1) :
    ∃ g : Lift q, g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b := by
  apply lift_pair q (by simp [hqc, lift_a]) (by simp [hqc, lift_b])
  rw [((hc c hqc (f.val a)).pow_left 3).mul_pow,
    ((hc c hqc (f.val b)).pow_left 2).mul_pow, lift_pow f]
  group

theorem OMA.solution : type_of% @OMA.S_mo_224190.main := by
  refine ⟨?_, project_central, ?_⟩
  · intro z
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective modRels z
    refine ⟨PresentedGroup.mk braidRels w, ?_⟩
    change (project.comp (PresentedGroup.mk braidRels)) w = _
    rw [project_comp_mk]
  · intro E _ q hsurj hc
    obtain ⟨f⟩ := exists_lift q hsurj hc
    exact ⟨f, unique_parameter hc f, shift_lift hc f⟩
