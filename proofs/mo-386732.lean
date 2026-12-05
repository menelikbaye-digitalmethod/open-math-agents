import OMAStatements.S_mo_386732
import Mathlib
open Polynomial
open OMA.S_mo_386732
private theorem deg_single {k : Type*} (a : Option k) (n : ℤ) : OMA.S_mo_386732.degree (Finsupp.single a n) = n := by apply Finsupp.liftAddHom_apply_single
private theorem zero_deg {k : Type*} [Field k] [IsAlgClosed k] (d : ℕ) (p : k[X]) : degree (zeroDiv d p) = d := by
  classical
  have hm (s : Multiset k) : degree (s.map (fun a => Finsupp.single (some a) (1 : ℤ))).sum = s.card := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [deg_single, ih]; omega
  rw [zeroDiv, map_add, deg_single, hm, ← (IsAlgClosed.splits p).natDegree_eq_card_roots]
  abel
private theorem zero_linear {k : Type*} [Field k] (d : ℕ) (a : k) : zeroDiv d (X - C a) = Finsupp.single (some a) 1 + Finsupp.single none ((d : ℤ) - 1) := by
  simp [zeroDiv, roots_X_sub_C]
private theorem zero_one {k : Type*} [Field k] (d : ℕ) : zeroDiv d (1 : k[X]) = Finsupp.single none (d : ℤ) := by simp [zeroDiv]
private theorem basis {k : Type*} [Field k] (a : k) :
    (0, Finsupp.single (some a) 1 - Finsupp.single none 1) ∈ (rational : AddSubgroup (Cycles k)) ∧
    (0, Finsupp.single (some a) 1 - Finsupp.single none 1) ∈ (algebraic : AddSubgroup (Cycles k)) := by
  constructor
  · apply AddSubgroup.subset_closure
    refine ⟨X - C a, 1, (monic_X_sub_C a).ne_zero, one_ne_zero, ?_⟩
    rw [zero_linear, zero_one]
    simp [sub_eq_add_neg]
  · apply AddSubgroup.subset_closure
    refine ⟨1, X - C a, 1, by simp, by simp, ?_, by simp [zero_linear, zero_one]⟩
    intro t h
    have hc := congrArg (fun p : k[X] => p.coeff 1) h
    simp [coeff_C_mul, sub_mul] at hc
    have ht : t = 1 := by linear_combination -hc
    subst t
    simp at h
private theorem lower {k : Type*} [Field k] (H : AddSubgroup (Cycles k))
    (hb : ∀ a : k, (0, Finsupp.single (some a) 1 - Finsupp.single none 1) ∈ H)
    (f : Option k →₀ ℤ) : (0, f - Finsupp.single none (degree f)) ∈ H := by
  classical
  have hz : (0, 0) ∈ H := H.zero_mem
  induction f using Finsupp.induction with
  | zero => simpa using hz
  | single_add a b f ha hb' ih =>
    have hsingle : (0, Finsupp.single a b - Finsupp.single none b) ∈ H := by
      cases a with
      | none => simpa using hz
      | some a => simpa [Prod.smul_mk, smul_sub, Finsupp.smul_single] using H.zsmul_mem (hb a) b
    have h := H.add_mem hsingle ih
    simpa only [map_add, deg_single, Finsupp.single_add, Prod.mk_add_mk, add_zero, add_sub_add_comm] using h
private noncomputable def invariant {k : Type*} : Cycles k →+ ℤ × ℤ where
  toFun z := (z.1, degree z.2)
  map_zero' := by simp
  map_add' x y := by simp
private theorem inv_rat {k : Type*} [Field k] [IsAlgClosed k] :
    (rational : AddSubgroup (Cycles k)) ≤ invariant.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨p, q, hp, hq, rfl⟩
  simp [AddMonoidHom.mem_ker, invariant, zero_deg]
private theorem inv_alg {k : Type*} [Field k] [IsAlgClosed k] :
    (algebraic : AddSubgroup (Cycles k)) ≤ invariant.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨d, p, q, _, _, h, rfl⟩
  simp [AddMonoidHom.mem_ker, invariant, zero_deg]
private theorem characterize {k : Type*} [Field k] (H : AddSubgroup (Cycles k))
    (hu : H ≤ invariant.ker)
    (hb : ∀ a : k, (0, Finsupp.single (some a) 1 - Finsupp.single none 1) ∈ H)
    (Z W : Cycles k) : Z - W ∈ H ↔ Z.1 = W.1 ∧ degree Z.2 = degree W.2 := by
  constructor
  · intro h
    have hh := hu h
    simpa [AddMonoidHom.mem_ker, invariant, Prod.sub_def, Prod.ext_iff, sub_eq_zero] using hh
  · rintro ⟨h1, h2⟩
    have hh := lower H hb (Z.2 - W.2)
    simpa [Prod.sub_def, h1, h2] using hh
theorem OMA.solution : type_of% @OMA.S_mo_386732.main := by
  intro k _ _ Z W
  have hr := characterize rational inv_rat (fun a => (basis a).1) Z W
  have ha := characterize algebraic inv_alg (fun a => (basis a).2) Z W
  exact ⟨ha.trans hr.symm, hr⟩
