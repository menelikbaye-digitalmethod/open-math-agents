import OMAStatements.S_oeis_a229816
-- Credit: @LordMike. Shortened from the proof by @xor2k.
import Mathlib

open OMA.S_oeis_a229816

open Multiset

namespace OMA.S_oeis_a229816.Proof

private noncomputable def partCount (m : ℕ) : ℕ :=
  Fintype.card (Nat.Partition m)

private noncomputable def noOnes (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter (fun P => 1 ∉ P.parts)

private noncomputable def q (m : ℕ) : ℕ :=
  (noOnes m).card

private noncomputable def withLen (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter (fun P => P.parts.card ∈ P.parts)

private noncomputable def rankSet (n : ℕ) : Finset (Nat.Partition (2 * n)) :=
  Finset.univ.filter (fun P => rank P = (n : ℤ))

private lemma sum_map_add_one (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    simp only [map_cons, sum_cons, card_cons, ih]
    omega

private lemma sum_map_sub_one (s : Multiset ℕ) (hs : ∀ x ∈ s, 1 ≤ x) :
    (s.map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hx : 1 ≤ x := hs x (mem_cons_self x t)
    have ht : ∀ y ∈ t, 1 ≤ y := fun y hy => hs y (mem_cons_of_mem hy)
    have iht := ih ht
    simp only [map_cons, sum_cons, card_cons]
    omega

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma a_add_withLen (m : ℕ) : a m + (withLen m).card = partCount m := by
  unfold a withLen partCount
  have h := card_filter_add_not (Finset.univ : Finset (Nat.Partition m))
    (fun P => P.parts.card ∈ P.parts)
  rw [Finset.card_univ] at h
  omega

private lemma q_add_partCount_prev (m : ℕ) :
    q (m + 1) + partCount m = partCount (m + 1) := by
  unfold q noOnes partCount
  have hsplit := card_filter_add_not (Finset.univ : Finset (Nat.Partition (m + 1)))
    (fun P => 1 ∈ P.parts)
  rw [Finset.card_univ] at hsplit
  have h1 : ((Finset.univ : Finset (Nat.Partition (m + 1))).filter (fun P => 1 ∈ P.parts)).card =
      Fintype.card (Nat.Partition m) := by
    rw [← Fintype.card_subtype]
    have e := Nat.Partition.partitionWithPartEquiv (n := m + 1) (a := 1) le_rfl (Nat.succ_pos m)
    simpa using Fintype.card_congr e
  omega

private lemma q_zero : q 0 = 1 := by
  unfold q noOnes
  have h : (Finset.univ.filter (fun P : Nat.Partition 0 => 1 ∉ P.parts)) = Finset.univ := by
    ext P
    simp
  rw [h, Finset.card_univ]
  exact Fintype.card_unique

private lemma partCount_zero : partCount 0 = 1 :=
  Fintype.card_unique

private lemma partCount_one : partCount 1 = 1 :=
  Fintype.card_unique

private lemma sum_q_eq_partCount (k : ℕ) :
    ∑ r ∈ Finset.range (k + 1), q r = partCount k := by
  induction k with
  | zero =>
    simp [q_zero, partCount_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := q_add_partCount_prev m
    omega

private lemma withLen_card_eq_q (m : ℕ) : (withLen (m + 1)).card = q m := by
  unfold withLen q noOnes
  refine Finset.card_nbij'
    (fun P =>
      if h : P.parts.card ∈ P.parts then
        ⟨(P.parts.erase P.parts.card).map (· + 1),
          by
            intro i hi
            rcases mem_map.mp hi with ⟨x, _, rfl⟩
            omega,
          by
            have hcons := cons_erase h
            have hsum : P.parts.card + (P.parts.erase P.parts.card).sum = m + 1 := by
              simpa [P.parts_sum] using congrArg sum hcons
            have hcard : (P.parts.erase P.parts.card).card + 1 = P.parts.card := by
              have hc := congrArg card hcons
              simp only [card_cons] at hc
              omega
            rw [sum_map_add_one]
            omega⟩
      else Nat.Partition.indiscrete m)
    (fun R =>
      if h : 1 ∉ R.parts then
        ⟨(R.parts.card + 1) ::ₘ R.parts.map (· - 1),
          by
            intro i hi
            rcases mem_cons.mp hi with rfl | hmem
            · omega
            · rcases mem_map.mp hmem with ⟨x, hx, rfl⟩
              have hxpos := R.parts_pos hx
              have hxne : x ≠ 1 := fun h1 => h (h1 ▸ hx)
              omega,
          by
            have hge1 : ∀ x ∈ R.parts, 1 ≤ x := fun x hx => R.parts_pos hx
            have hsub := sum_map_sub_one R.parts hge1
            rw [R.parts_sum] at hsub
            simp only [sum_cons]
            omega⟩
      else Nat.Partition.indiscrete (m + 1))
    ?_ ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
    rw [dif_pos hP]
    intro h1
    rcases mem_map.mp h1 with ⟨x, hx, hx1⟩
    have hxpos := P.parts_pos (erase_subset _ _ hx)
    omega
  · intro R hR
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    rw [dif_pos hR]
    simp only [card_cons, card_map, mem_cons, true_or]
  · intro P hP
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    dsimp only
    rw [dif_pos hP]
    have hnot1 : 1 ∉ (P.parts.erase P.parts.card).map (· + 1) := by
      intro h1
      rcases mem_map.mp h1 with ⟨x, hx, hx1⟩
      have hxpos := P.parts_pos (erase_subset _ _ hx)
      omega
    rw [dif_pos hnot1]
    apply Nat.Partition.ext
    simp only [card_map, map_map, Function.comp_def, Nat.add_sub_cancel,
      map_id']
    have hcons := cons_erase hP
    have hcard : (P.parts.erase P.parts.card).card + 1 = P.parts.card := by
      have hc := congrArg card hcons
      simp only [card_cons] at hc
      omega
    rw [hcard, hcons]
  · intro R hR
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    dsimp only
    rw [dif_pos hR]
    have hmem : ((R.parts.card + 1) ::ₘ R.parts.map (· - 1)).card ∈
        ((R.parts.card + 1) ::ₘ R.parts.map (· - 1)) := by
      simp
    rw [dif_pos hmem]
    apply Nat.Partition.ext
    simp only [card_cons, card_map, erase_cons_head, map_map]
    conv_rhs => rw [← map_id' R.parts]
    refine map_congr rfl fun x hx => ?_
    have hxpos := R.parts_pos hx
    dsimp only [Function.comp_def, id]
    omega

private lemma maxPart_mem_of_pos {n : ℕ} (hn : 0 < n) (P : Nat.Partition n) :
    maxPart P ∈ P.parts := by
  have hne : P.parts.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp0 : P.parts = 0 := by
      ext x
      have hx := Finset.notMem_empty x
      rw [← hemp, mem_toFinset] at hx
      simp [hx]
    have hsum := P.parts_sum
    rw [hp0, sum_zero] at hsum
    omega
  obtain ⟨x, hx, hsup⟩ := Finset.exists_mem_eq_sup P.parts.toFinset hne id
  unfold maxPart
  rw [hsup]
  exact mem_toFinset.mp hx

private lemma le_maxPart {n : ℕ} (P : Nat.Partition n) {x : ℕ} (hx : x ∈ P.parts) :
    x ≤ maxPart P := by
  unfold maxPart
  exact Finset.le_sup (f := id) (mem_toFinset.mpr hx)

private lemma rankDistinctTotal_eq (m : ℕ) :
    rankDistinctTotal (m + 1) = ∑ R ∈ noOnes m, (1 + distinctParts R) := by
  unfold rankDistinctTotal
  change ∑ P ∈ rankSet (m + 1), distinctParts P = ∑ R ∈ noOnes m, (1 + distinctParts R)
  refine Finset.sum_bij'
    (fun P hP =>
      ⟨(P.parts.erase (maxPart P)).map (· + 1),
        by
          intro i hi
          rcases mem_map.mp hi with ⟨x, _, rfl⟩
          omega,
        by
          simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP
          have hmem : maxPart P ∈ P.parts := maxPart_mem_of_pos (by omega) P
          have hcons := cons_erase hmem
          have hsum : maxPart P + (P.parts.erase (maxPart P)).sum = 2 * (m + 1) := by
            simpa [P.parts_sum] using congrArg sum hcons
          have hcard : (P.parts.erase (maxPart P)).card + 1 = P.parts.card := by
            have hc := congrArg card hcons
            simp only [card_cons] at hc
            omega
          have hrank : maxPart P = m + 1 + P.parts.card := by
            unfold rank at hP
            omega
          rw [sum_map_add_one]
          omega⟩)
    (fun R hR =>
      ⟨(m + R.parts.card + 2) ::ₘ R.parts.map (· - 1),
        by
          simp only [noOnes, Finset.mem_filter, Finset.mem_univ, true_and] at hR
          intro i hi
          rcases mem_cons.mp hi with rfl | hmem
          · omega
          · rcases mem_map.mp hmem with ⟨x, hx, rfl⟩
            have hxpos := R.parts_pos hx
            have hxne : x ≠ 1 := fun h1 => hR (h1 ▸ hx)
            omega,
        by
          have hge1 : ∀ x ∈ R.parts, 1 ≤ x := fun x hx => R.parts_pos hx
          have hsub := sum_map_sub_one R.parts hge1
          rw [R.parts_sum] at hsub
          simp only [sum_cons]
          omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro P hP
    simp only [noOnes, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h1
    rcases mem_map.mp h1 with ⟨x, hx, hx1⟩
    have hxpos := P.parts_pos (erase_subset _ _ hx)
    omega
  · intro R hR
    simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and]
    set P' : Nat.Partition (2 * (m + 1)) :=
      ⟨(m + R.parts.card + 2) ::ₘ R.parts.map (· - 1),
        by
          simp only [noOnes, Finset.mem_filter, Finset.mem_univ, true_and] at hR
          intro i hi
          rcases mem_cons.mp hi with rfl | hmem
          · omega
          · rcases mem_map.mp hmem with ⟨x, hx, rfl⟩
            have hxpos := R.parts_pos hx
            have hxne : x ≠ 1 := fun h1 => hR (h1 ▸ hx)
            omega,
        by
          have hge1 : ∀ x ∈ R.parts, 1 ≤ x := fun x hx => R.parts_pos hx
          have hsub := sum_map_sub_one R.parts hge1
          rw [R.parts_sum] at hsub
          simp only [sum_cons]
          omega⟩
    have hmax : maxPart P' = m + R.parts.card + 2 := by
      apply le_antisymm
      · unfold maxPart
        refine Finset.sup_le fun y hy => ?_
        rw [mem_toFinset] at hy
        rcases mem_cons.mp hy with rfl | hmem
        · exact le_rfl
        · rcases mem_map.mp hmem with ⟨x, hx, rfl⟩
          have hxle := R.le_of_mem_parts hx
          dsimp only [id]
          omega
      · exact le_maxPart P' (mem_cons_self _ _)
    have hcard : P'.parts.card = R.parts.card + 1 := by
      simp [P']
    unfold rank
    rw [hmax, hcard]
    omega
  · intro P hP
    simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    have hmem : maxPart P ∈ P.parts := maxPart_mem_of_pos (by omega) P
    have hcons := cons_erase hmem
    have hcard : (P.parts.erase (maxPart P)).card + 1 = P.parts.card := by
      have hc := congrArg card hcons
      simp only [card_cons] at hc
      omega
    have hrank : maxPart P = m + 1 + P.parts.card := by
      unfold rank at hP
      omega
    ext
    simp only [card_map, map_map, Function.comp_def, Nat.add_sub_cancel,
      map_id']
    have hhead : m + (P.parts.erase (maxPart P)).card + 2 = maxPart P := by omega
    rw [hhead, hcons]
  · intro R hR
    simp only [noOnes, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    set P' : Nat.Partition (2 * (m + 1)) :=
      ⟨(m + R.parts.card + 2) ::ₘ R.parts.map (· - 1),
        by
          intro i hi
          rcases mem_cons.mp hi with rfl | hmem
          · omega
          · rcases mem_map.mp hmem with ⟨x, hx, rfl⟩
            have hxpos := R.parts_pos hx
            have hxne : x ≠ 1 := fun h1 => hR (h1 ▸ hx)
            omega,
        by
          have hge1 : ∀ x ∈ R.parts, 1 ≤ x := fun x hx => R.parts_pos hx
          have hsub := sum_map_sub_one R.parts hge1
          rw [R.parts_sum] at hsub
          simp only [sum_cons]
          omega⟩
    have hmax : maxPart P' = m + R.parts.card + 2 := by
      apply le_antisymm
      · unfold maxPart
        refine Finset.sup_le fun y hy => ?_
        rw [mem_toFinset] at hy
        rcases mem_cons.mp hy with rfl | hmem
        · exact le_rfl
        · rcases mem_map.mp hmem with ⟨x, hx, rfl⟩
          have hxle := R.le_of_mem_parts hx
          dsimp only [id]
          omega
      · exact le_maxPart P' (mem_cons_self _ _)
    apply Nat.Partition.ext
    change ((P'.parts.erase (maxPart P')).map (· + 1)) = R.parts
    rw [hmax]
    simp only [P', erase_cons_head, map_map]
    conv_rhs => rw [← map_id' R.parts]
    refine map_congr rfl fun x hx => ?_
    have hxpos := R.parts_pos hx
    dsimp only [Function.comp_def, id]
    omega
  · intro P hP
    simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and] at hP
    have hmem : maxPart P ∈ P.parts := maxPart_mem_of_pos (by omega) P
    have hcons := cons_erase hmem
    have hsum : maxPart P + (P.parts.erase (maxPart P)).sum = 2 * (m + 1) := by
      simpa [P.parts_sum] using congrArg sum hcons
    have hcard_pos : 1 ≤ P.parts.card := by
      have hc := congrArg card hcons
      simp only [card_cons] at hc
      omega
    have hrank : maxPart P = m + 1 + P.parts.card := by
      unfold rank at hP
      omega
    have hnotmem : maxPart P ∉ P.parts.erase (maxPart P) := by
      intro hm2
      have hle := le_sum_of_mem hm2
      omega
    unfold distinctParts
    have hfinset : P.parts.toFinset = insert (maxPart P) (P.parts.erase (maxPart P)).toFinset := by
      conv_lhs => rw [← hcons]
      exact toFinset_cons _ _
    have hfinset_map : ((P.parts.erase (maxPart P)).map (· + 1)).toFinset =
        (P.parts.erase (maxPart P)).toFinset.image (· + 1) := by
      ext y
      simp
    rw [hfinset, Finset.card_insert_of_notMem (by simpa using hnotmem), hfinset_map,
      Finset.card_image_of_injective _ Nat.succ_injective]
    omega

private lemma sum_distinctParts_noOnes (m : ℕ) :
    ∑ R ∈ noOnes m, distinctParts R = ∑ j ∈ Finset.Icc 2 m, q (m - j) := by
  have h1 : ∀ R ∈ noOnes m,
      distinctParts R = ∑ j ∈ Finset.Icc 2 m, if j ∈ R.parts then 1 else 0 := by
    intro R hR
    simp only [noOnes, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    unfold distinctParts
    congr 1
    ext j
    simp only [mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hj
      have hjpos := R.parts_pos hj
      have hjne : j ≠ 1 := fun h1 => hR (h1 ▸ hj)
      have hjle := R.le_of_mem_parts hj
      exact ⟨⟨by omega, hjle⟩, hj⟩
    · exact fun h => h.2
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  unfold q noOnes
  refine Finset.card_nbij'
    (fun R =>
      if h : j ∈ R.parts then
        ⟨R.parts.erase j,
          fun hi => R.parts_pos (mem_of_mem_erase hi),
          by
            have hcons := cons_erase h
            have hsum : j + (R.parts.erase j).sum = m := by
              simpa [R.parts_sum] using congrArg sum hcons
            omega⟩
      else Nat.Partition.indiscrete (m - j))
    (fun R' =>
      ⟨j ::ₘ R'.parts,
        by
          intro i hi
          rcases mem_cons.mp hi with rfl | hmem
          · omega
          · exact R'.parts_pos hmem,
        by
          simp only [sum_cons, R'.parts_sum]
          omega⟩)
    ?_ ?_ ?_ ?_
  · intro R hR
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
    rw [dif_pos hR.2]
    intro h1
    exact hR.1 (mem_of_mem_erase h1)
  · intro R' hR'
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR' ⊢
    refine ⟨?_, mem_cons_self _ _⟩
    intro h1
    rcases mem_cons.mp h1 with h1j | h1r
    · omega
    · exact hR' h1r
  · intro R hR
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    dsimp only
    rw [dif_pos hR.2]
    apply Nat.Partition.ext
    exact cons_erase hR.2
  · intro R' hR'
    dsimp only
    have hmem : j ∈ j ::ₘ R'.parts := mem_cons_self _ _
    rw [dif_pos hmem]
    apply Nat.Partition.ext
    exact erase_cons_head j R'.parts

end OMA.S_oeis_a229816.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a229816.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  simp only [Nat.add_sub_cancel]
  rw [OMA.S_oeis_a229816.Proof.rankDistinctTotal_eq m, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, mul_one]
  change OMA.S_oeis_a229816.a m =
    OMA.S_oeis_a229816.Proof.q m +
      ∑ R ∈ OMA.S_oeis_a229816.Proof.noOnes m, OMA.S_oeis_a229816.distinctParts R
  rw [OMA.S_oeis_a229816.Proof.sum_distinctParts_noOnes m]
  match m with
  | 0 =>
    have ha0 : OMA.S_oeis_a229816.a 0 = 1 := by
      unfold OMA.S_oeis_a229816.a
      have h : (Finset.univ.filter (fun P : Nat.Partition 0 => P.parts.card ∉ P.parts)) =
          Finset.univ := by
        ext P; simp
      rw [h, Finset.card_univ]
      exact Fintype.card_unique
    have hq0 := OMA.S_oeis_a229816.Proof.q_zero
    simp [ha0, hq0]
  | 1 =>
    have ha1 := OMA.S_oeis_a229816.Proof.a_add_withLen 1
    have hw1 : (OMA.S_oeis_a229816.Proof.withLen 1).card = OMA.S_oeis_a229816.Proof.q 0 :=
      OMA.S_oeis_a229816.Proof.withLen_card_eq_q 0
    have hq1 : OMA.S_oeis_a229816.Proof.q 1 + OMA.S_oeis_a229816.Proof.partCount 0 =
        OMA.S_oeis_a229816.Proof.partCount 1 :=
      OMA.S_oeis_a229816.Proof.q_add_partCount_prev 0
    have hq0 := OMA.S_oeis_a229816.Proof.q_zero
    have hp0 := OMA.S_oeis_a229816.Proof.partCount_zero
    have hp1 := OMA.S_oeis_a229816.Proof.partCount_one
    have hemp : Finset.Icc 2 1 = ∅ := by decide
    rw [hemp, Finset.sum_empty]
    omega
  | k + 2 =>
    have hshift :
        (∑ j ∈ Finset.Icc 2 (k + 2), OMA.S_oeis_a229816.Proof.q (k + 2 - j)) =
        ∑ r ∈ Finset.range (k + 1), OMA.S_oeis_a229816.Proof.q r := by
      refine Finset.sum_bij (fun j _ => k + 2 - j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_Icc] at ha hb; omega
      · intro r hr
        simp only [Finset.mem_range] at hr
        exact ⟨k + 2 - r, by simp [Finset.mem_Icc]; omega, by omega⟩
      · intro _ _; rfl
    rw [hshift, OMA.S_oeis_a229816.Proof.sum_q_eq_partCount k]
    have h1 := OMA.S_oeis_a229816.Proof.a_add_withLen (k + 2)
    have h2 : (OMA.S_oeis_a229816.Proof.withLen (k + 2)).card =
        OMA.S_oeis_a229816.Proof.q (k + 1) :=
      OMA.S_oeis_a229816.Proof.withLen_card_eq_q (k + 1)
    have h3 : OMA.S_oeis_a229816.Proof.q (k + 2) + OMA.S_oeis_a229816.Proof.partCount (k + 1) =
        OMA.S_oeis_a229816.Proof.partCount (k + 2) :=
      OMA.S_oeis_a229816.Proof.q_add_partCount_prev (k + 1)
    have h4 := OMA.S_oeis_a229816.Proof.q_add_partCount_prev k
    omega
