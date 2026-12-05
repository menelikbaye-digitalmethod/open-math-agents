import OMAStatements.S_mo_282938
import Mathlib

namespace OMA.S_mo_282938.Sol
open OMA.S_mo_282938
noncomputable section

abbrev N := Multiplicative (ℕ →₀ ℤ)
abbrev H := Multiplicative (ZMod 2)

def triv (G A : Type) [Group G] [Group A] : MulDistribMulAction G A where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

local instance trivInst (G A : Type) [Group G] [Group A] : MulDistribMulAction G A := triv G A

lemma hH : ∀ a b : H, a = 1 ∨ b = 1 ∨ a * b = 1 := by decide

def phi : H →* MulAut N where
  toFun h := if h = 1 then 1 else MulEquiv.inv N
  map_one' := by simp
  map_mul' a b := by
    rcases hH a b with ha | hb | hab
    · simp [ha]
    · simp [hb]
    · by_cases ha : a = 1
      · simp [ha]
      by_cases hb : b = 1
      · simp [hb]
      have : a * b = 1 := hab
      rw [if_neg ha, if_neg hb, if_pos this]
      ext x; simp

lemma phi_apply (h : H) (n : N) : phi h n = if h = 1 then n else n⁻¹ := by
  by_cases hh : h = 1 <;> simp [phi, hh]

abbrev B := N ⋊[phi] H

def psi (x : B) : Multiplicative (ℕ →₀ ZMod 2) :=
  Multiplicative.ofAdd (Finsupp.mapRange (Int.castAddHom (ZMod 2)) (by simp) (Multiplicative.toAdd x.left))

lemma psi_mul (x y : B) : psi (x * y) = psi x * psi y := by
  unfold psi
  rw [SemidirectProduct.mul_left, phi_apply]
  rw [← ofAdd_add]
  congr 1
  ext n
  split_ifs
  all_goals (try simp [ZMod.neg_eq_self_mod_two])

lemma finsupp_two (v : ℕ →₀ ℤ) (h : v + v = 0) : v = 0 := by
  ext n
  have := congrArg (fun y => y n) h
  simp at this
  simp; omega

lemma fin_A : Finite (@H1 H N _ _ (triv _ _)) := by
  have : Subsingleton (@H1 H N _ _ (triv _ _)) := by
    constructor
    have key : ∀ f : @Z1 H N _ _ (triv _ _), f.1 = fun _ => 1 := by
      intro f
      have h1 : f.1 1 = 1 := by
        have := f.2 1 1
        simp at this
        exact this
      funext g
      have h2 := f.2 g g
      have hg : g * g = 1 := (by decide : ∀ g : H, g * g = 1) g
      rw [hg, h1] at h2
      have h3 : Multiplicative.toAdd (f.1 g) + Multiplicative.toAdd (f.1 g) = 0 := by
        have : f.1 g * f.1 g = 1 := h2.symm
        exact congrArg Multiplicative.toAdd this
      exact congrArg Multiplicative.ofAdd (finsupp_two _ h3) |>.trans (by simp)
    intro a b
    induction a using Quot.ind
    induction b using Quot.ind
    rename_i f f'
    apply Quot.sound
    refine ⟨1, fun g => ?_⟩
    rw [key f, key f']
    simp
  infer_instance

lemma fin_C : Finite (@H1 H H _ _ (triv _ _)) := by
  have : Finite (@Z1 H H _ _ (triv _ _)) := by
    unfold Z1
    infer_instance
  exact Finite.of_surjective (Quot.mk _) Quot.mk_surjective

def cocyc (n : ℕ) : H → B := fun g => if g = 1 then 1 else ⟨Multiplicative.ofAdd (Finsupp.single n 1), g⟩

lemma cocyc_prop (n : ℕ) : ∀ g h : H, cocyc n (g * h) = cocyc n g * (triv H B).smul g (cocyc n h) := by
  intro g h
  show cocyc n (g * h) = cocyc n g * cocyc n h
  rcases hH g h with hg | hh | hgh
  · simp [hg, cocyc]
  · simp [hh, cocyc]
  · by_cases hg : g = 1
    · simp [hg, cocyc]
    by_cases hh : h = 1
    · simp [hh, cocyc]
    simp only [cocyc, hgh, if_pos, if_neg hg, if_neg hh]
    apply SemidirectProduct.ext
    · simp [phi_apply, hg]
    · simp
      try exact hgh.symm

lemma inf_B : Infinite (@H1 H B _ _ (triv _ _)) := by
  let t : H := Multiplicative.ofAdd 1
  have ht : t ≠ 1 := by decide
  let F : ℕ → @H1 H B _ _ (triv _ _) := fun n => Quot.mk _ ⟨cocyc n, cocyc_prop n⟩
  let L : @H1 H B _ _ (triv _ _) → Multiplicative (ℕ →₀ ZMod 2) :=
    Quot.lift (fun f => psi (f.1 t)) (by
      rintro f f' ⟨a, ha⟩
      show psi (f.1 t) = psi (f'.1 t)
      rw [ha t]
      show _ = psi (a⁻¹ * f.1 t * a)
      rw [psi_mul, psi_mul]
      have : psi a⁻¹ * psi a = 1 := by rw [← psi_mul]; simp [psi]
      rw [mul_comm (psi a⁻¹), mul_assoc, this]
      try simp)
  apply Infinite.of_injective F
  intro n m h
  have := congrArg L h
  simp only [F, L, cocyc, if_neg ht, psi] at this
  have h2 := congrArg (fun y => (Multiplicative.toAdd y) n) this
  simp at h2
  by_contra hne
  simp [Finsupp.single_apply, hne] at h2
  try exact absurd h2 (by decide)

end
end OMA.S_mo_282938.Sol

open OMA.S_mo_282938 OMA.S_mo_282938.Sol in
theorem OMA.solution : type_of% @OMA.S_mo_282938.main := by
  refine ⟨H, inferInstance, inferInstance, N, B, H, inferInstance, inferInstance, inferInstance,
    triv _ _, triv _ _, triv _ _, SemidirectProduct.inl, SemidirectProduct.rightHom,
    fun _ _ => rfl, fun g b => ?_, SemidirectProduct.inl_injective, ?_,
    SemidirectProduct.rightHom_surjective, fin_A, fin_C, inf_B⟩
  · rfl
  · exact SemidirectProduct.range_inl_eq_ker_rightHom
