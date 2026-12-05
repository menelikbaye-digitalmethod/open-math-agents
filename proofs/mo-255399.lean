import OMAStatements.S_mo_255399
import Mathlib

namespace MO255399
open OMA.S_mo_255399

variable (p : ℕ) [Fact p.Prime]

/-- upper unipotent `[[1, x], [0, 1]]` -/
noncomputable def N (x : ℤ_[p]) : GL (Fin 2) ℤ_[p] :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

/-- lower unipotent `[[1, 0], [p, 1]]`, congruent to `1` mod `p` -/
noncomputable def u : GL (Fin 2) ℤ_[p] :=
  ⟨!![1, 0; (p : ℤ_[p]), 1], !![1, 0; -(p : ℤ_[p]), 1], by simp [Matrix.mul_fin_two, Matrix.one_fin_two],
    by simp [Matrix.mul_fin_two, Matrix.one_fin_two]⟩

noncomputable def Nh : Multiplicative ℤ_[p] →* GL (Fin 2) ℤ_[p] where
  toFun x := N p (Multiplicative.toAdd x)
  map_one' := by
    apply Units.ext; simp [N, Matrix.one_fin_two]
  map_mul' x y := by
    apply Units.ext
    simp [N, Matrix.mul_fin_two, add_comm]

noncomputable def G : Subgroup (GL (Fin 2) ℤ_[p]) := (Nh p).range

noncomputable def H : Subgroup (GL (Fin 2) ℤ_[p]) := (G p).map (MulAut.conj (u p)).toMonoidHom

lemma mem_G_iff (g : GL (Fin 2) ℤ_[p]) :
    g ∈ G p ↔ (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 0 = 1 ∧ (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 1 = 1 ∧
      (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 0 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [Nh, N]
  · rintro ⟨h00, h11, h10⟩
    refine ⟨Multiplicative.ofAdd ((g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 1), ?_⟩
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Nh, N, h00, h11, h10]

lemma mem_H_iff (g : GL (Fin 2) ℤ_[p]) : g ∈ H p ↔ (u p)⁻¹ * g * u p ∈ G p := by
  rw [H, Subgroup.mem_map_equiv]
  simp [MulAut.conj_symm_apply]

lemma cont_entry (i j : Fin 2) :
    Continuous fun g : GL (Fin 2) ℤ_[p] => (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) i j :=
  Units.continuous_val.matrix_elem i j

lemma G_closed : IsClosed (G p : Set (GL (Fin 2) ℤ_[p])) := by
  have : (G p : Set (GL (Fin 2) ℤ_[p])) =
      {g : GL (Fin 2) ℤ_[p] | (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 0 = 1} ∩
        ({g : GL (Fin 2) ℤ_[p] | (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 1 = 1} ∩
          {g : GL (Fin 2) ℤ_[p] | (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 0 = 0}) := by
    ext g; simp only [SetLike.mem_coe, mem_G_iff, Set.mem_inter_iff, Set.mem_setOf_eq]
  rw [this]
  exact (isClosed_eq (cont_entry p 0 0) continuous_const).inter
    ((isClosed_eq (cont_entry p 1 1) continuous_const).inter
      (isClosed_eq (cont_entry p 1 0) continuous_const))

lemma H_closed : IsClosed (H p : Set (GL (Fin 2) ℤ_[p])) := by
  have : (H p : Set (GL (Fin 2) ℤ_[p])) =
      (fun g => (u p)⁻¹ * g * u p) ⁻¹' (G p : Set (GL (Fin 2) ℤ_[p])) := by
    ext g; simp [mem_H_iff]
  rw [this]
  exact (G_closed p).preimage ((continuous_const.mul continuous_id).mul continuous_const)

lemma N_inj : Function.Injective (N p) := by
  intro x y h
  have := congrArg (fun g : GL (Fin 2) ℤ_[p] => (g : Matrix (Fin 2) (Fin 2) ℤ_[p]) 0 1) h
  simpa [N] using this

lemma G_inf : (G p : Set (GL (Fin 2) ℤ_[p])).Infinite :=
  Set.infinite_of_injective_forall_mem (N_inj p) (fun x => ⟨Multiplicative.ofAdd x, rfl⟩)

lemma H_inf : (H p : Set (GL (Fin 2) ℤ_[p])).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun x => u p * N p x * (u p)⁻¹) ?_ ?_
  · intro x y h
    apply N_inj p
    simpa using h
  · intro x
    rw [SetLike.mem_coe, mem_H_iff]
    have e : (u p)⁻¹ * (u p * N p x * (u p)⁻¹) * u p = N p x := by group
    rw [e]
    exact ⟨Multiplicative.ofAdd x, rfl⟩

lemma eta_u : Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := p)) (u p) = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u, Matrix.GeneralLinearGroup.map, Matrix.one_fin_two]

lemma maps_eq : (G p).map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := p))) =
    (H p).map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := p))) := by
  rw [H, Subgroup.map_map]
  congr 1
  ext g : 1
  simp [MulAut.conj_apply, eta_u]

lemma disj : Disjoint (G p) (H p) := by
  rw [Subgroup.disjoint_def]
  intro g hG hH
  obtain ⟨x, rfl⟩ := hG
  rw [mem_H_iff, mem_G_iff] at hH
  obtain ⟨-, -, h10⟩ := hH
  have hu : (((u p)⁻¹ : GL (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) =
      !![1, 0; -(p : ℤ_[p]), 1] := rfl
  have e : (((u p)⁻¹ * Nh p x * u p : GL (Fin 2) ℤ_[p]) : Matrix (Fin 2) (Fin 2) ℤ_[p]) 1 0 =
      -(p : ℤ_[p]) ^ 2 * Multiplicative.toAdd x := by
    simp only [Units.val_mul, hu]
    simp [Nh, N, u, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [e] at h10
  have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hx : Multiplicative.toAdd x = 0 := by
    rcases mul_eq_zero.mp h10 with h | h
    · exact absurd (pow_eq_zero_iff (two_ne_zero) |>.mp (neg_eq_zero.mp h)) hp
    · exact h
  have hx1 : x = 1 := hx
  rw [hx1, map_one]

theorem disproof : ¬ (∀ (n p : ℕ) [Fact p.Prime] (G H : Subgroup (GL (Fin n) ℤ_[p])),
    IsClosed (G : Set (GL (Fin n) ℤ_[p])) → IsClosed (H : Set (GL (Fin n) ℤ_[p])) →
    (G : Set (GL (Fin n) ℤ_[p])).Infinite → (H : Set (GL (Fin n) ℤ_[p])).Infinite →
    G.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := p))) =
      H.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := p))) →
    G.relIndex H ≠ 0 ∧ H.relIndex G ≠ 0) := by
  intro h
  have h2 := (h 2 2 (G 2) (H 2) (G_closed 2) (H_closed 2) (G_inf 2) (H_inf 2) (maps_eq 2)).1
  apply h2
  have hbot : (G 2).subgroupOf (H 2) = ⊥ := Subgroup.subgroupOf_eq_bot.mpr (disj 2)
  rw [Subgroup.relIndex, hbot, Subgroup.index_bot]
  haveI : Infinite (H 2) := (H_inf 2).to_subtype
  exact Nat.card_eq_zero_of_infinite

end MO255399

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255399.main) := MO255399.disproof
