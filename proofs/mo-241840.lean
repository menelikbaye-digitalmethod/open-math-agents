import OMAStatements.S_mo_241840

namespace OMA.S_mo_241840

open Matrix NumberField
open scoped MatrixGroups BigOperators

variable {K : Type*} [Field K] {d : ℕ} (b : Module.Basis (Fin d) ℤ (𝓞 K))

private theorem combine_repr (a : 𝓞 K) :
    combine b (fun i => b.repr a i) = a :=
  b.sum_repr a

private theorem elementary_inv (t : Bool) (a : 𝓞 K) :
    (elementary t a)⁻¹ = elementary t (-a) := by
  cases t <;> simp [elementary, SpecialLinearGroup.transvection_inv]

private theorem exists_word (A : SL(2, 𝓞 K))
    (hA : A ∈ Subgroup.closure (Set.range (fun p : Bool × 𝓞 K => elementary p.1 p.2))) :
    ∃ w, wordValue b w = A := by
  have prepend (t : Bool) (a : 𝓞 K) (w : Word d) :
      wordValue b ((t, fun i => b.repr a i) :: w) = elementary t a * wordValue b w := by
    simp [wordValue, combine_repr]
  induction hA using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl⟩
  | mul_left x hx y hy ih =>
    obtain ⟨⟨t, a⟩, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := ih
    exact ⟨_, prepend t a w⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨⟨t, a⟩, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := ih
    exact ⟨_, (prepend t (-a) w).trans (by rw [elementary_inv])⟩

private theorem map_combine (x : Fin d → ℤ) :
    Algebra.leftMulMatrix b (combine b x) = combine (fun i => Algebra.leftMulMatrix b (b i)) x := by
  simp [combine]

private theorem blockProduct_eq (w : Word d) :
    blockProduct (fun i => Algebra.leftMulMatrix b (b i)) w =
      (Algebra.leftMulMatrix b).toRingHom.mapMatrix (wordValue b w).val := by
  induction w with
  | nil =>
    change 1 = (Algebra.leftMulMatrix b).toRingHom.mapMatrix 1
    rw [map_one]
  | cons p w ih =>
    obtain ⟨t, x⟩ := p
    simp only [blockProduct, List.map_cons, List.prod_cons] at ih ⊢
    change _ = (Algebra.leftMulMatrix b).toRingHom.mapMatrix
      ((elementary t (combine b x)).val * (wordValue b w).val)
    rw [map_mul, ih]
    congr 1
    cases t <;>
      simp [elementary, SpecialLinearGroup.transvection_coe, ← map_combine,
        RingHom.mapMatrix_apply, Matrix.map_add]

private theorem block_test_iff (w : Word d) (A : SL(2, 𝓞 K)) :
    blockProduct (fun i => Algebra.leftMulMatrix b (b i)) w =
      (A.val.map fun a i => b.repr a i).map (combine (fun i => Algebra.leftMulMatrix b (b i))) ↔
        wordValue b w = A := by
  have entries : (A.val.map fun a i => b.repr a i).map
      (combine (fun i => Algebra.leftMulMatrix b (b i))) =
      (Algebra.leftMulMatrix b).toRingHom.mapMatrix A.val := by
    ext i j : 1
    simp [Matrix.map_apply, ← map_combine, combine_repr]
  rw [blockProduct_eq, entries]
  constructor
  · intro h
    apply Subtype.ext
    ext i j : 1
    exact Algebra.leftMulMatrix_injective b (congrArg (fun M : Matrix (Fin 2) (Fin 2) (Block d) => M i j) h)
  · rintro rfl
    rfl

private theorem trial_spec (table : Fin d → Block d) (target : Matrix (Fin 2) (Fin 2) (Block d))
    (n : ℕ) (w : Word d) (h : w ∈ trial table target n) : blockProduct table w = target := by
  unfold trial at h
  cases e : Encodable.decode (α := Word d) n with
  | none => simp [e] at h
  | some v =>
    by_cases hv : blockProduct table v = target
    · simp [e, hv] at h
      subst w
      exact hv
    · simp [e, hv] at h

end OMA.S_mo_241840

open OMA.S_mo_241840 in
theorem OMA.solution : type_of% @OMA.S_mo_241840.main := by
  intro K _ _ hgen hinf d b A
  let table := fun i => Algebra.leftMulMatrix b (b i)
  let entries := A.val.map fun a i => b.repr a i
  have hA : A ∈ Subgroup.closure (Set.range
      (fun p : Bool × NumberField.RingOfIntegers K => elementary p.1 p.2)) := by
    rw [hgen hinf]
    exact Subgroup.mem_top A
  obtain ⟨w, hw⟩ := exists_word b A hA
  have hit : blockProduct table w = entries.map (combine table) := (block_test_iff b w A).2 hw
  have dom : (factor table entries).Dom := by
    apply Nat.rfindOpt_dom.mpr
    refine ⟨Encodable.encode w, w, ?_⟩
    simp [trial, Encodable.encodek, hit]
  obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp dom
  refine ⟨v, hv, (block_test_iff b v A).1 ?_⟩
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hv
  exact trial_spec table _ n v hn
