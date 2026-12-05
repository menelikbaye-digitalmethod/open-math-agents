import OMAStatements.S_mo_406152
import Mathlib
open OMA.S_mo_406152
private theorem coeff {d N} (t : Test d N) (A : Mat d N) :
    weight t A = (A * (gen t.1 : Mat d N) - (gen t.1 : Mat d N) * A : Mat d N) t.2.1 t.2.2 := by
  classical
  simp [weight, Matrix.mul_apply, gen, mul_ite, ite_mul]
private noncomputable def lin {d N} (t : Test d N) : Mat d N →ₗ[ℂ] ℂ where
  toFun := weight t
  map_add' A B := by simp [coeff, add_mul, mul_add]; ring
  map_smul' c A := by simp [coeff, Matrix.smul_mul, Matrix.mul_smul, ← mul_sub]
private theorem cut {d N} (t : Test d N) (s : Finset (Mat d N)) (x : Mat d N) :
    x ∈ Submodule.span ℂ (↑(step s t) : Set _) ↔ x ∈ Submodule.span ℂ (↑s : Set _) ∧ weight t x = 0 := by
  classical
  let f := lin t
  change _ ↔ _ ∧ f x = 0
  unfold step
  split
  next h =>
    let p := h.choose
    have hp : p ∈ s := h.choose_spec.1
    have hn : f p ≠ 0 := h.choose_spec.2
    let g : Mat d N →ₗ[ℂ] Mat d N := f p • LinearMap.id - f.smulRight p
    change x ∈ Submodule.span ℂ (↑(s.image g) : Set _) ↔ _
    rw [Finset.coe_image, ← Submodule.map_span]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change f p • y - f y • p ∈ _ ∧ f (f p • y - f y • p) = 0
      exact ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ (Submodule.subset_span hp)), by simp [mul_comm]⟩
    · rintro ⟨hx, hz⟩
      refine ⟨(f p)⁻¹ • x, Submodule.smul_mem _ _ hx, ?_⟩
      change f p • ((f p)⁻¹ • x) - f ((f p)⁻¹ • x) • p = x
      simp [smul_smul, hn, hz]
  next h =>
    constructor
    · intro hx
      refine ⟨hx, ?_⟩
      have hh : Submodule.span ℂ (↑s : Set _) ≤ LinearMap.ker f := by
        apply Submodule.span_le.mpr
        intro b hb
        exact not_not.mp (fun hn => h ⟨b,hb,hn⟩)
      exact hh hx
    · exact And.left
private theorem run {d N} (ts : List (Test d N)) (s : Finset (Mat d N)) (x : Mat d N) :
    x ∈ Submodule.span ℂ (↑(ts.foldl step s) : Set _) ↔ x ∈ Submodule.span ℂ (↑s : Set _) ∧ ∀ t ∈ ts, weight t x = 0 := by
  induction ts generalizing s with
  | nil => simp
  | cons a l ih => simp [List.foldl, ih, cut, and_assoc]
private theorem base {d N} (x : Mat d N) : x ∈ Submodule.span ℂ (↑(units d N) : Set _) := by
  classical
  have e : x = ∑ i, ∑ j, x i j • Matrix.single i j (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single x
  rw [e]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩
theorem OMA.solution : type_of% @OMA.S_mo_406152.main := by
  intro d N hd hN ts hall A
  rw [run, and_iff_right (base A)]
  constructor
  · intro h t _
    simp [coeff, h]
  · intro h i
    ext u w
    have z := h (i,u,w) (hall _)
    simpa [coeff, sub_eq_zero] using z
