import OMAReductions.R_mo_295408_R1

/-! Count balanced partitions of distinct labels by ordering blocks and their entries. -/

open OMA.S_mo_295408
open Finset

namespace OMA.Mo295408.Count

private abbrev Row {N k : ℕ} (f : Fin N → Fin k) (j : Fin k) :=
  {i : Fin N // f i = j}

private abbrev Grid (N k b : ℕ) := Fin k × Fin b ≃ Fin N

private def assignment {N k b : ℕ} (e : Grid N k b) (i : Fin N) : Fin k :=
  (e.symm i).1

private theorem card_row (xs : List ℕ) {k : ℕ} (f : Fin xs.length → Fin k) (j : Fin k) :
    Fintype.card (Row f j) = (partAt xs f j).card := by
  rw [Fintype.card_subtype, partAt, Multiset.card_map]
  rfl

private def rowEquiv {N k b : ℕ} (e : Grid N k b) {f : Fin N → Fin k}
    (he : assignment e = f) (j : Fin k) : Fin b ≃ Row f j where
  toFun t := ⟨e (j, t), by
    rw [← he]
    simp [assignment]⟩
  invFun i := (e.symm i.val).2
  left_inv := by intro t; simp
  right_inv := by
    intro i
    apply Subtype.ext
    change e (j, (e.symm i.val).2) = i.val
    have hi : (e.symm i.val).1 = j := (congrFun he i.val).trans i.property
    have ep : (j, (e.symm i.val).2) = e.symm i.val := Prod.ext hi.symm rfl
    rw [ep, Equiv.apply_symm_apply]

private theorem grid_mem {xs : List ℕ} {k b : ℕ} (e : Grid xs.length k b) (j : Fin k) :
    (partAt xs (assignment e) j).card = b := by
  rw [← card_row]
  simpa using (Fintype.card_congr (rowEquiv e rfl j)).symm

private def gridOfRows {N k b : ℕ} (f : Fin N → Fin k)
    (rows : ∀ j : Fin k, Fin b ≃ Row f j) : Grid N k b :=
  (Equiv.sigmaEquivProd (Fin k) (Fin b)).symm.trans
    ((Equiv.sigmaCongrRight rows).trans (Equiv.sigmaFiberEquiv f))

private theorem gridOfRows_assignment {N k b : ℕ} (f : Fin N → Fin k)
    (rows : ∀ j : Fin k, Fin b ≃ Row f j) : assignment (gridOfRows f rows) = f := by
  funext i
  rfl

private def gridFiberEquiv {N k b : ℕ} (f : Fin N → Fin k) :
    {e : Grid N k b // assignment e = f} ≃ (∀ j : Fin k, Fin b ≃ Row f j) where
  toFun e := rowEquiv e.val e.property
  invFun rows := ⟨gridOfRows f rows, gridOfRows_assignment f rows⟩
  left_inv := by
    intro e
    apply Subtype.ext
    ext p
    rfl
  right_inv := by
    intro rows
    funext j
    ext t
    rfl

private def labels (xs : List ℕ) (k b : ℕ) : Finset (Fin xs.length → Fin k) := by
  classical
  exact univ.filter fun f => ∀ j : Fin k, (partAt xs f j).card = b

private theorem mem_labels {xs : List ℕ} {k b : ℕ} {f : Fin xs.length → Fin k} :
    f ∈ labels xs k b ↔ ∀ j : Fin k, (partAt xs f j).card = b := by
  classical
  simp [labels]

private theorem labeled_count (xs : List ℕ) (k b : ℕ) (hlen : xs.length = k * b) :
    (labels xs k b).card * b.factorial ^ k = xs.length.factorial := by
  classical
  have hgrid : Fintype.card (Grid xs.length k b) = xs.length.factorial := by
    let eqv : (Fin k × Fin b) ≃ Fin xs.length :=
      Fintype.equivOfCardEq (by simp [hlen])
    simpa [Grid, hlen] using Fintype.card_equiv eqv
  have hcount :
      (univ : Finset (Grid xs.length k b)).card =
        ∑ f ∈ labels xs k b, ((univ : Finset (Grid xs.length k b)).filter
          (fun e => assignment e = f)).card := by
    apply card_eq_sum_card_fiberwise
    intro e _
    exact mem_labels.mpr (grid_mem e)
  have hfiber (f : Fin xs.length → Fin k) (hf : f ∈ labels xs k b) :
      ((univ : Finset (Grid xs.length k b)).filter (fun e => assignment e = f)).card =
        b.factorial ^ k := by
    rw [← Fintype.card_subtype]
    rw [Fintype.card_congr (gridFiberEquiv f), Fintype.card_pi]
    have hrow (j : Fin k) : Fintype.card (Fin b ≃ Row f j) = b.factorial := by
      let eqv : Fin b ≃ Row f j := (Fintype.equivFinOfCardEq
        ((card_row xs f j).trans (mem_labels.mp hf j))).symm
      simpa using Fintype.card_equiv eqv
    simp [hrow]
  rw [sum_congr rfl hfiber] at hcount
  simpa [hgrid] using hcount.symm

private abbrev Shape := Multiset (Multiset ℕ)

private def shape (xs : List ℕ) {k : ℕ} (f : Fin xs.length → Fin k) : Shape :=
  (univ : Finset (Fin k)).val.map (partAt xs f)

private theorem mem_partAt {xs : List ℕ} {k : ℕ} (f : Fin xs.length → Fin k)
    (j : Fin k) (x : ℕ) : x ∈ partAt xs f j ↔ ∃ i, f i = j ∧ xs.get i = x := by
  simp [partAt, Multiset.mem_map]

private theorem get_inj {xs : List ℕ} (h : xs.Nodup) : Function.Injective xs.get := by
  simpa using List.nodup_iff_injective_get.mp h

private theorem label_congr {xs : List ℕ} (hnodup : xs.Nodup) {k : ℕ}
    {f g : Fin xs.length → Fin k} (σ : Fin k → Fin k)
    (h : ∀ j, partAt xs f j = partAt xs g (σ j)) : σ ∘ f = g := by
  funext i
  have hi : xs.get i ∈ partAt xs f (f i) := (mem_partAt f _ _).2 ⟨i, rfl, rfl⟩
  rw [h (f i)] at hi
  obtain ⟨l, hl, eq⟩ := (mem_partAt g _ _).1 hi
  have e : l = i := get_inj hnodup eq
  simpa [Function.comp_apply, e] using hl.symm

private theorem label_surj {xs : List ℕ} {k b : ℕ} {f : Fin xs.length → Fin k}
    (hb : 0 < b) (hf : f ∈ labels xs k b) : Function.Surjective f := by
  intro j
  have hc : 0 < (partAt xs f j).card := by
    rw [mem_labels.mp hf j]
    exact hb
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  obtain ⟨i, hi, _⟩ := (mem_partAt f j x).mp hx
  exact ⟨i, hi⟩

private theorem partAt_inj {xs : List ℕ} (hnodup : xs.Nodup) {k b : ℕ}
    {f : Fin xs.length → Fin k} (hb : 0 < b) (hf : f ∈ labels xs k b) :
    Function.Injective (partAt xs f) := by
  intro j l h
  obtain ⟨i, hi⟩ := label_surj hb hf j
  have hx : xs.get i ∈ partAt xs f j := (mem_partAt _ _ _).mpr ⟨i, hi, rfl⟩
  rw [h] at hx
  obtain ⟨t, ht, he⟩ := (mem_partAt _ _ _).mp hx
  simpa [get_inj hnodup he, hi] using ht

private theorem partAt_relabel {xs : List ℕ} {k : ℕ}
    (f : Fin xs.length → Fin k) (σ : Equiv.Perm (Fin k)) (j : Fin k) :
    partAt xs (σ ∘ f) (σ j) = partAt xs f j := by
  have eq : ((univ : Finset (Fin xs.length)).filter fun i => (σ ∘ f) i = σ j) =
      univ.filter (fun i => f i = j) := by
    ext i
    simp [Function.comp_apply, σ.injective.eq_iff]
  simp only [partAt, eq]

private theorem shape_relabel {xs : List ℕ} {k : ℕ}
    (f : Fin xs.length → Fin k) (σ : Equiv.Perm (Fin k)) :
    shape xs (σ ∘ f) = shape xs f := by
  classical
  have hval : (univ : Finset (Fin k)).val.map σ = univ.val := by
    change ((univ : Finset (Fin k)).map σ.toEmbedding).val = univ.val
    rw [Finset.univ_map_equiv_to_embedding]
  unfold shape
  conv_lhs =>
    rw [← hval, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro j _
  exact partAt_relabel f σ j

private theorem equalPartition_shape (xs : List ℕ) (k b : ℕ) :
    equalPartitions xs k b = (labels xs k b).image (shape xs) := by
  classical
  ext p
  simp [equalPartitions, labels, shape]

private theorem unlabeled_count (xs : List ℕ) (k b : ℕ) (hnodup : xs.Nodup) (hb : 0 < b) :
    (labels xs k b).card = countPartitions xs k b * k.factorial := by
  classical
  have hall : (labels xs k b).card =
      ∑ p ∈ equalPartitions xs k b, ((labels xs k b).filter (fun f => shape xs f = p)).card := by
    rw [equalPartition_shape]
    exact card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem _ hx)
  have hfiber (p : Shape) (hp : p ∈ equalPartitions xs k b) :
      ((labels xs k b).filter (fun f => shape xs f = p)).card = k.factorial := by
    rw [equalPartition_shape] at hp
    obtain ⟨g, hg, hgp⟩ := mem_image.mp hp
    let relabel (σ : Equiv.Perm (Fin k)) :
        ↥((labels xs k b).filter (fun f => shape xs f = p)) := by
      refine ⟨σ ∘ g, mem_filter.mpr ⟨mem_labels.mpr ?_, (shape_relabel g σ).trans hgp⟩⟩
      intro j
      rw [← σ.apply_symm_apply j, partAt_relabel]
      exact mem_labels.mp hg _
    have hinj : Function.Injective relabel := by
      intro σ τ he
      apply Equiv.ext
      intro j
      obtain ⟨i, hi⟩ := label_surj hb hg j
      have hh := congrFun (congrArg Subtype.val he) i
      change σ (g i) = τ (g i) at hh
      simpa [hi] using hh
    have hsurj : Function.Surjective relabel := by
      intro ⟨f, hf⟩
      obtain ⟨hf, hfp⟩ := mem_filter.mp hf
      have hshape : shape xs f = shape xs g := hfp.trans hgp.symm
      have align (j : Fin k) : ∃ l : Fin k, partAt xs f l = partAt xs g j := by
        have hm : partAt xs g j ∈ shape xs g := Multiset.mem_map.mpr ⟨j, by simp, rfl⟩
        rw [← hshape] at hm
        obtain ⟨l, _, he⟩ := Multiset.mem_map.mp hm
        exact ⟨l, he⟩
      choose fwd hfwd using align
      have hfwd_inj : Function.Injective fwd := by
        intro j l he
        apply partAt_inj hnodup hb hg
        rw [← hfwd j, ← hfwd l, he]
      let σ : Equiv.Perm (Fin k) :=
        Equiv.ofBijective fwd ⟨hfwd_inj, Finite.injective_iff_surjective.mp hfwd_inj⟩
      refine ⟨σ, Subtype.ext (label_congr hnodup σ ?_)⟩
      intro j
      exact (hfwd j).symm
    let e := Equiv.ofBijective relabel ⟨hinj, hsurj⟩
    rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]
  rw [sum_congr rfl hfiber] at hall
  simpa [countPartitions] using hall

theorem solve : OMA.R_mo_295408_R1.H1 := by
  intro xs k b hnodup _ hb hlen
  have hc := labeled_count xs k b hlen
  rw [unlabeled_count xs k b hnodup hb] at hc
  exact (mul_assoc _ _ _).symm.trans hc

end OMA.Mo295408.Count

theorem OMA.solution : OMA.R_mo_295408_R1.H1 := OMA.Mo295408.Count.solve
