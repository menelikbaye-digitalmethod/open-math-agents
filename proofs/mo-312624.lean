import OMAStatements.S_mo_312624
import Mathlib
open OMA.S_mo_312624
private theorem trconj {p n : ℕ} [Fact p.Prime] (u x : GLine p n) : (conjM u x).trace = (x : Mat p n).trace := by
  unfold conjM
  simp only [Units.val_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
private theorem cmul {p n : ℕ} [Fact p.Prime] (u x y : GLine p n) : conjM u (x*y) = conjM u x * conjM u y := by
  unfold conjM
  change ↑(u*(x*y)*u⁻¹) = ((↑((u*x*u⁻¹)*(u*y*u⁻¹))) : Mat p n)
  congr 1
  group

theorem OMA.solution : type_of% @OMA.S_mo_312624.main := by
  classical
  intro p n hp hn r s cr cs ir is hne h a b ha hb
  obtain ⟨H,u,agree,spanH⟩ := h
  apply le_antisymm
  · apply ha.2
    obtain ⟨w,hw⟩ := hb.1
    intro g
    rw [← trconj w (s g)]
    unfold cong Matrix.trace
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hw g i i
  · apply hb.2
    refine ⟨u, ?_⟩
    intro g i j
    let D := (r g : Mat p n) - conjM u (s g)
    have test (X : Mat p n) (hx : X ∈ Submodule.span (PadicInt p) ((fun h => (r h : Mat p n)) '' (H : Set G))) : (p : PadicInt p)^a ∣ (D*X).trace := by
      induction hx using Submodule.span_induction with
      | mem X hX =>
        obtain ⟨h,hh,rfl⟩ := hX
        have ht := ha.1 (g*h)
        change (p : PadicInt p)^a ∣ (r (g*h) : Mat p n).trace - (s (g*h) : Mat p n).trace at ht
        rw [← trconj u (s (g*h)), map_mul, map_mul, cmul, Units.val_mul, ← agree h hh] at ht
        simpa only [D, sub_mul, Matrix.trace_sub] using ht
      | zero => simp
      | add X Y _ _ ih jh => simpa only [mul_add, Matrix.trace_add] using dvd_add ih jh
      | smul c X _ ih =>
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        exact dvd_mul_of_dvd_right ih c
    have hh := test (Matrix.single j i 1) (by rw [spanH]; trivial)
    rw [Matrix.trace_mul_single] at hh
    simpa [D, cong] using hh
