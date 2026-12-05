import OMAStatements.S_mo_323218
import Mathlib
open OMA.S_mo_323218
private theorem shift {K : Type*} [CommMonoid K] (D : Skein K) (k : K) (n) (s : D.S n) : MonoidAlgebra.single k 1 * value D n s = value D n (D.attach k s) := by
  induction n with
  | zero => simp [value, D.base, MonoidAlgebra.single_mul_single]
  | succ n ih => simp [value, mul_sub, ih, D.plus, D.minus]
theorem OMA.solution : type_of% @OMA.S_mo_323218.main := by
  intro K inst D n
  have mono (k : K) (x) (hx : x ∈ layer D n) : MonoidAlgebra.single k 1 * x ∈ layer D n := by
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨s,rfl⟩ := hx; rw [shift]; exact Submodule.subset_span ⟨_,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa only [mul_add] using (layer D n).add_mem hx hy
    | smul z x _ hx => simpa only [mul_smul_comm] using (layer D n).smul_mem z hx
  have ideal (a : MonoidAlgebra ℤ K) (x) (hx : x ∈ layer D n) : a*x ∈ layer D n := by
    induction a using MonoidAlgebra.induction_on with
    | of k => exact mono k x hx
    | add a b ha hb => simpa only [add_mul] using (layer D n).add_mem ha hb
    | smul z a ha => simpa only [smul_mul_assoc] using (layer D n).smul_mem z ha
  exact ⟨fun x _ y hy => ideal x y hy, ideal⟩
