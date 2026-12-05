import OMAStatements.S_mo_307121

open OMA.S_mo_307121
open Set
open scoped Pointwise

private theorem frontier_union_fin {ι : Type*} [Finite ι] (A : ι → Set Plane) :
    frontier (⋃ i, A i) ⊆ ⋃ i, frontier (A i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((closure_iUnion_of_finite A) ▸ hx.1)
  exact mem_iUnion.mpr ⟨i, hi, fun h => hx.2 (interior_mono (subset_iUnion A i) h)⟩

private theorem frontier_inter_fin {ι : Type*} [Finite ι] (A : ι → Set Plane) :
    frontier (⋂ i, A i) ⊆ ⋃ i, frontier (A i) := by
  intro x hx
  by_contra hn
  apply hx.2
  rw [interior_iInter_of_finite]
  refine mem_iInter.mpr fun i => ?_
  by_contra hi
  exact hn (mem_iUnion.mpr ⟨i, closure_mono (iInter_subset A i) hx.1, hi⟩)

private theorem line_cont (a b : ℝ) : Continuous (lineValue a b) := by
  unfold lineValue
  fun_prop

private theorem boundary_halfPlane (a b c : ℝ) :
    frontier (halfPlane a b c) ⊆ {x | lineValue a b x = c} := by
  intro x hx
  have hc : IsClosed (halfPlane a b c) := isClosed_Iic.preimage (line_cont a b)
  have hle : lineValue a b x ≤ c := by
    have hh := hx.1
    rwa [hc.closure_eq] at hh
  have hn : ¬lineValue a b x < c := by
    intro hh
    apply hx.2
    have hsub : lineValue a b ⁻¹' Iio c ⊆ halfPlane a b c :=
      preimage_mono Iio_subset_Iic_self
    exact interior_maximal hsub (isOpen_Iio.preimage (line_cont a b)) hh
  exact le_antisymm hle (le_of_not_gt hn)

private theorem parallel_eval {a b d e : ℝ} {x y : Plane}
    (hne : d ≠ 0 ∨ e ≠ 0) (hdet : a * e - d * b = 0)
    (heq : lineValue d e y = lineValue d e x) :
    lineValue a b y = lineValue a b x := by
  unfold lineValue at heq ⊢
  rcases hne with hd | he
  · have hh : d * (a * y.1 + b * y.2 - (a * x.1 + b * x.2)) = 0 := by
      linear_combination a * heq - (y.2 - x.2) * hdet
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hd)
  · have hh : e * (a * y.1 + b * y.2 - (a * x.1 + b * x.2)) = 0 := by
      linear_combination b * heq + (y.1 - x.1) * hdet
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left he)

private theorem corner_intersection {ι : Type*} [Finite ι]
    (a b c : ι → ℝ) (hline : ∀ i, a i ≠ 0 ∨ b i ≠ 0) (S : Set Plane)
    (hboundary : frontier S ⊆ ⋃ i, {x | lineValue (a i) (b i) x = c i})
    {x : Plane} (hx : x ∈ corners S) :
    ∃ i j, lineValue (a i) (b i) x = c i ∧ lineValue (a j) (b j) x = c j ∧
      a i * b j - a j * b i ≠ 0 := by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hboundary hx.1)
  change lineValue (a i) (b i) x = c i at hi
  by_contra hn
  apply hx.2
  let V := ⋂ j : {j // lineValue (a j) (b j) x ≠ c j},
    (lineValue (a j.val) (b j.val)) ⁻¹' ({c j.val}ᶜ : Set ℝ)
  have hV : IsOpen V := isOpen_iInter_of_finite fun j =>
    isClosed_singleton.isOpen_compl.preimage (line_cont _ _)
  have hxV : x ∈ V := mem_iInter.mpr fun j => j.property
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hxV
  refine ⟨a i, b i, hline i, r, hr, fun y hy hdist => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hboundary hy)
  change lineValue (a j) (b j) y = c j at hj
  have hjx : lineValue (a j) (b j) x = c j := by
    by_contra hne
    have hyV : y ∈ V := hball hdist
    exact ((mem_iInter.mp hyV ⟨j, hne⟩) : lineValue (a j) (b j) y ≠ c j) hj
  have hdet : a i * b j - a j * b i = 0 := by
    by_contra hne
    exact hn ⟨i, j, hi, hjx, hne⟩
  exact parallel_eval (hline j) hdet (hj.trans hjx.symm)

theorem OMA.solution : type_of% @OMA.S_mo_307121.main := by
  classical
  intro m n P Q a b c hline hpieces
  let ι := (Fin m × Fin n) × Fin 9
  let S := (⋃ i, P i) + (⋃ j, Q j)
  let W (ij : Fin m × Fin n) := ⋂ k : Fin 9, halfPlane (a (ij, k)) (b (ij, k)) (c (ij, k))
  have hW (i : Fin m) (j : Fin n) : P i + Q j = W (i, j) := hpieces i j
  have hS : S = ⋃ ij, W ij := by
    ext x
    change x ∈ (⋃ i, P i) + (⋃ j, Q j) ↔ x ∈ ⋃ ij, W ij
    simp only [mem_add, mem_iUnion]
    constructor
    · rintro ⟨y, ⟨i, hi⟩, z, ⟨j, hj⟩, rfl⟩
      exact ⟨(i, j), hW i j ▸ add_mem_add hi hj⟩
    · rintro ⟨⟨i, j⟩, h⟩
      have hh : x ∈ P i + Q j := (hW i j).symm ▸ h
      obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hh
      exact ⟨y, ⟨i, hy⟩, z, ⟨j, hz⟩, rfl⟩
  have hboundary : frontier S ⊆ ⋃ k : ι, {x | lineValue (a k) (b k) x = c k} := by
    rw [hS]
    intro x hx
    obtain ⟨ij, hij⟩ := mem_iUnion.mp (frontier_union_fin W hx)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (frontier_inter_fin _ hij)
    exact mem_iUnion.mpr ⟨(ij, k), boundary_halfPlane _ _ _ hk⟩
  let inter (p : ι × ι) : Plane :=
    let i := p.1
    let j := p.2
    let d := a i * b j - a j * b i
    ((c i * b j - c j * b i) / d, (a i * c j - a j * c i) / d)
  have hsub : corners S ⊆ range inter := by
    intro x hx
    obtain ⟨i, j, hi, hj, hd⟩ := corner_intersection a b c hline S hboundary hx
    refine ⟨(i,j), Prod.ext ?_ ?_⟩
    · change (c i * b j - c j * b i) / (a i * b j - a j * b i) = x.1
      apply (div_eq_iff hd).mpr
      unfold lineValue at hi hj
      linear_combination b i * hj - b j * hi
    · change (a i * c j - a j * c i) / (a i * b j - a j * b i) = x.2
      apply (div_eq_iff hd).mpr
      unfold lineValue at hi hj
      linear_combination a j * hi - a i * hj
  refine ⟨(finite_range inter).subset hsub, (ncard_le_ncard hsub (finite_range inter)).trans ?_⟩
  rw [← image_univ]
  refine (ncard_image_le (s := (univ : Set (ι × ι)))).trans ?_
  simp only [ncard_univ, Nat.card_eq_fintype_card, ι, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  exact le_rfl
