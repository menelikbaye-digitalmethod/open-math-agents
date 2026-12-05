import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3

open EuclideanGeometry
open scoped Classical BigOperators

private abbrev Pair := ℝ² × ℝ²
private abbrev incident (T : Finset ℝ²) (u v : Pair) : Prop :=
  ∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
    line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
    z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]

private noncomputable def marked (G : Finset Pair) (A C Z : Finset ℝ²) :=
  (G ×ˢ (A ×ˢ C)).filter (fun e => incident Z e.2 e.1)

private theorem mark_card (G A C Z) : (marked G A C Z).card =
    ∑ v ∈ G, ((A ×ˢ C).filter (fun u => incident Z u v)).card := by
  simp only [marked, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private theorem mark_mem {G A C Z v u} : (v,u) ∈ marked G A C Z ↔
    v ∈ G ∧ u ∈ A ×ˢ C ∧ incident Z u v := by
  simp only [marked,Finset.mem_filter,Finset.mem_product,and_assoc]

-- Finite palette lemma from the merged Erdos101 R1.H1.R1.H1.R2 reduction.
private theorem exists_anchor_roles {V L I : Type*} [Fintype V] [Fintype L] [Fintype I]
    [Nonempty I] (w : L → I ↪ V) :
    ∃ c : V → I, Fintype.card L ≤ Fintype.card I ^ Fintype.card I *
      (Finset.univ.filter (fun l : L => ∀ i, c (w l i) = i)).card := by
  classical
  let Col := V → I
  let Good (c : Col) := {l : L // ∀ i, c (w l i) = i}
  let paint (l : L) (c : Col) : Col := fun v =>
    if h : ∃ i, w l i = v then Classical.choose h else c v
  have painted (l : L) (c : Col) (i : I) : paint l c (w l i) = i := by
    have h : ∃ j, w l j = w l i := ⟨i, rfl⟩
    change (if h' : ∃ j, w l j = w l i then Classical.choose h' else c (w l i)) = i
    rw [dif_pos h]
    exact (w l).injective (Classical.choose_spec h)
  let Code := (Σ c : Col, Good c) × (I → I)
  let encode : L × Col → Code := fun ⟨l, c⟩ =>
    (⟨paint l c, ⟨l, painted l c⟩⟩, fun i => c (w l i))
  have hinj : Function.Injective encode := by
    rintro ⟨l,c⟩ ⟨l',c'⟩ h
    have hl : l = l' := congrArg (fun z : Code => z.1.2.1) h
    subst l'
    have hp : paint l c = paint l c' := congrArg (fun z : Code => z.1.1) h
    have hv : (fun i => c (w l i)) = (fun i => c' (w l i)) :=
      congrArg (fun z : Code => z.2) h
    apply congrArg (Prod.mk l)
    funext v
    by_cases hmem : ∃ i, w l i = v
    · obtain ⟨i,rfl⟩ := hmem
      exact congrFun hv i
    · simpa [paint,hmem] using congrFun hp v
  have counted : Fintype.card L * Fintype.card Col ≤
      (∑ c : Col, Fintype.card (Good c)) * Fintype.card I ^ Fintype.card I := by
    simpa only [Code, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective encode hinj
  have colors_nonempty : (Finset.univ : Finset Col).Nonempty := ⟨fun _ => Classical.choice ‹Nonempty I›, Finset.mem_univ _⟩
  obtain ⟨c, -, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun c : Col => Fintype.card (Good c)) colors_nonempty
  have hsum : (∑ d : Col, Fintype.card (Good d)) ≤
      Fintype.card Col * Fintype.card (Good c) := calc
    _ ≤ ∑ _d : Col, Fintype.card (Good c) := Finset.sum_le_sum hmax
    _ = _ := by simp [Finset.sum_const]
  have all := counted.trans (Nat.mul_le_mul_right (Fintype.card I ^ Fintype.card I) hsum)
  have drop : Fintype.card Col * Fintype.card L ≤
      Fintype.card Col * (Fintype.card I ^ Fintype.card I * Fintype.card (Good c)) := by
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using all
  have hpos : 0 < Fintype.card Col := Fintype.card_pos_iff.mpr ⟨fun _ => Classical.choice ‹Nonempty I›⟩
  refine ⟨c, ?_⟩
  simpa only [Good, Fintype.card_subtype] using Nat.le_of_mul_le_mul_left drop hpos


private theorem five_roles {a b c d z : ℝ²} (hab : a ≠ b) (hcd : c ≠ d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    (hne : line[ℝ,a,b] ≠ line[ℝ,c,d]) (hz1 : z ∈ line[ℝ,a,b]) (hz2 : z ∈ line[ℝ,c,d]) :
    Function.Injective ![a,b,c,d,z] := by
  have uniq (x) (hx : x ∈ line[ℝ,a,b]) (hy : x ∈ line[ℝ,c,d]) : z = x :=
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2.unique_inter_of_ne_lines hne hz1 hz2 hx hy
  have hac : a ≠ c := fun he => hza (uniq a (left_mem_affineSpan_pair ..) (he ▸ left_mem_affineSpan_pair ..))
  have had : a ≠ d := fun he => hza (uniq a (left_mem_affineSpan_pair ..) (he ▸ right_mem_affineSpan_pair ..))
  have hbc : b ≠ c := fun he => hzb (uniq b (right_mem_affineSpan_pair ..) (he ▸ left_mem_affineSpan_pair ..))
  have hbd : b ≠ d := fun he => hzb (uniq b (right_mem_affineSpan_pair ..) (he ▸ right_mem_affineSpan_pair ..))
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab,Ne.symm hcd,Ne.symm hac,Ne.symm had,
    Ne.symm hbc,Ne.symm hbd,Ne.symm hza,Ne.symm hzb,Ne.symm hzc,Ne.symm hzd]

private theorem select_roles {V L I : Type*} [Fintype V] [Fintype L] [Fintype I] [Nonempty I]
    (w : L → I ↪ V) : ∃ (col : V → I) (F : Finset L),
      Fintype.card L ≤ Fintype.card I ^ Fintype.card I * F.card ∧
      ∀ l ∈ F, ∀ i, col (w l i) = i := by
  obtain ⟨col,avg⟩ := exists_anchor_roles w
  refine ⟨col,_,avg,?_⟩
  intro l hl
  simp only [Finset.mem_filter] at hl
  exact hl.2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R3.H1 := by
  classical
  intro S G hG
  let E := marked G S S S
  have marked_roles (e : ↥E) : ∃ w : Fin 5 ↪ ↥S,
      (w 0).val = e.val.2.1 ∧ (w 1).val = e.val.1.1 ∧ (w 2).val = e.val.2.2 ∧ (w 3).val = e.val.1.2 ∧
      incident ({(w 4).val} : Finset ℝ²) e.val.2 e.val.1 := by
    obtain ⟨hv,hu,z,hz,hab,hcd,hza,hzb,hzc,hzd,hne,hz1,hz2⟩ := mark_mem.mp e.property
    obtain ⟨ha,hc⟩ := Finset.mem_product.mp hu
    obtain ⟨hb,hd⟩ := Finset.mem_product.mp (hG hv)
    let pts := ![e.val.2.1,e.val.1.1,e.val.2.2,e.val.1.2,z]
    have mem (i : Fin 5) : pts i ∈ S := by fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact hz
    have inj : Function.Injective pts := five_roles hab hcd hza hzb hzc hzd hne hz1 hz2
    let w : Fin 5 ↪ ↥S := ⟨fun i => ⟨pts i,mem i⟩,fun i j h => inj (congrArg (fun x : ↥S => x.val) h)⟩
    exact ⟨w,rfl,rfl,rfl,rfl,z,Finset.mem_singleton_self _,hab,hcd,hza,hzb,hzc,hzd,hne,hz1,hz2⟩
  choose w hw using marked_roles
  obtain ⟨col,F,avg,keepF⟩ := select_roles w
  let part (i : Fin 5) := S.filter (fun x => ∃ h : x ∈ S, col ⟨x,h⟩ = i)
  have dis (i j : Fin 5) (hne : i ≠ j) : Disjoint (part i) (part j) := Finset.disjoint_left.mpr (by
    intro x hi hj
    obtain ⟨_,_,h1⟩ := Finset.mem_filter.mp hi
    obtain ⟨_,_,h2⟩ := Finset.mem_filter.mp hj
    exact hne (h1.symm.trans h2))
  refine ⟨part 0,part 1,part 2,part 3,part 4,Finset.filter_subset ..,Finset.filter_subset ..,
    Finset.filter_subset ..,Finset.filter_subset ..,Finset.filter_subset ..,?_,?_⟩
  · intro i j hij
    change Disjoint (![part 0,part 1,part 2,part 3,part 4] i) (![part 0,part 1,part 2,part 3,part 4] j)
    have he : ![part 0,part 1,part 2,part 3,part 4] = part := by funext k; fin_cases k <;> rfl
    rw [he]
    exact dis i j hij
  · let H := G.filter (fun v => v.1 ∈ part 1 ∧ v.2 ∈ part 3)
    have hc : F.card ≤ (marked H (part 0) (part 2) (part 4)).card := by
      apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro e he
      have colors := keepF e he
      have co (i) : (w e i).val ∈ part i :=
        Finset.mem_filter.mpr ⟨(w e i).2,(w e i).2,colors i⟩
      obtain ⟨h0,h1,h2,h3,hz⟩ := hw e
      apply mark_mem.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_,?_,?_⟩, Finset.mem_product.mpr ⟨?_,?_⟩,?_⟩
      · exact (mark_mem.mp e.property).1
      · exact h1 ▸ co 1
      · exact h3 ▸ co 3
      · exact h0 ▸ co 0
      · exact h2 ▸ co 2
      · obtain ⟨z,hz',rest⟩ := hz
        exact ⟨z,(Finset.mem_singleton.mp hz') ▸ co 4,rest⟩
    have ha : E.card ≤ 3125 * F.card := by
      simpa only [Fintype.card_coe,Fintype.card_fin,show 5^5 = 3125 by decide] using avg
    have hh := ha.trans (Nat.mul_le_mul_left 3125 hc)
    simpa only [E,H,mark_card,incident] using hh
