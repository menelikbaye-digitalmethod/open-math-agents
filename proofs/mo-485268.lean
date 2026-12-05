import OMAStatements.S_mo_485268
import Mathlib

/-!
# Disproof of the conjecture in MathOverflow question 485268

Idea, step by step (all computations take place in `ℤ[S_3]`):

1. Put `a = (0 1)`, `x = 1 + (1 2) - (0 1 2) - (0 2)` and `y = x (1 + a)`, where `(0 1 2)`
   is the cycle `0 ↦ 1 ↦ 2 ↦ 0`. A finite computation gives `x^2 = 3 x`, `y^2 = 3 y`,
   `y (a - (0 2 1)) = 3 x` and `y = N - 3 w` with `w = (0 1 2) + (0 2)`, where `N` is the sum of the
   six group elements.
2. Right multiplication by `1 + a` maps the left ideal `ℤ[S_3] x` onto `ℤ[S_3] y`. It is
   injective: if `b x (1 + a) = 0` then `3 b x = b y (a - (0 2 1)) = 0`, and `ℤ[S_3]` has no
   additive torsion. So the two left ideals are isomorphic, and the conjecture would give
   units `α, β` with `α x = y β`, that is `x = α⁻¹ y β`.
3. Every group element fixes `N` under left multiplication, so `z N = k N` for some integer
   `k`, for every `z`. Hence `(a - 1) α⁻¹ N = 0`, and step 1 gives
   `(a - 1) x = (a - 1) α⁻¹ (N - 3 w) β = 3 · (-(a - 1) α⁻¹ w β)`.
4. But the coefficient of the identity in `(a - 1) x` is `-1`, which is not divisible by 3.
-/

open Equiv MonoidAlgebra

namespace OMA.P_mo_485268

abbrev R3 : Type := OMA.S_mo_485268.ZS 3

noncomputable def sg (g : Perm (Fin 3)) : R3 := single g 1

def pa : Perm (Fin 3) := swap 0 1
def pb : Perm (Fin 3) := swap 1 2
def pc : Perm (Fin 3) := swap 0 2
def pr : Perm (Fin 3) := swap 0 1 * swap 1 2
def pr2 : Perm (Fin 3) := swap 1 2 * swap 0 1

lemma perm_cases (g : Perm (Fin 3)) :
    g = 1 ∨ g = pa ∨ g = pb ∨ g = pc ∨ g = pr ∨ g = pr2 := by
  revert g; decide

lemma sg_mul (g h : Perm (Fin 3)) : sg g * sg h = sg (g * h) := by
  simp [sg, single_mul_single]

lemma sg_apply (g h : Perm (Fin 3)) : (sg g).coeff h = if g = h then 1 else 0 := by
  simp [sg, coeff_single, Finsupp.single_apply]

lemma one_eq : (1 : R3) = sg 1 := rfl

noncomputable def X : R3 := sg 1 + sg pb - sg pr - sg pc
noncomputable def Q : R3 := sg 1 + sg pa
noncomputable def Q' : R3 := sg pa - sg pr2
noncomputable def Y : R3 := X * Q
noncomputable def N : R3 := sg 1 + sg pa + sg pb + sg pc + sg pr + sg pr2
noncomputable def W : R3 := sg pr + sg pc

lemma X_sq : X * X = (3 : ℕ) • X := by
  ext g
  simp only [X, add_mul, mul_add, sub_mul, mul_sub, sg_mul, coeff_add, coeff_sub, coeff_smul,
    Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, sg_apply]
  rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma Y_sq : Y * Y = (3 : ℕ) • Y := by
  ext g
  simp only [Y, X, Q, add_mul, mul_add, sub_mul, mul_sub, sg_mul, coeff_add, coeff_sub,
    coeff_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, sg_apply]
  rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma Y_Q' : Y * Q' = (3 : ℤ) • X := by
  ext g
  simp only [Y, X, Q, Q', add_mul, mul_add, sub_mul, mul_sub, sg_mul, coeff_add, coeff_sub,
    coeff_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, sg_apply]
  rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma Y_eq : Y = N - (3 : ℤ) • W := by
  ext g
  simp only [Y, X, Q, N, W, add_mul, mul_add, sub_mul, mul_sub, sg_mul, coeff_add, coeff_sub,
    coeff_smul, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, sg_apply]
  rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma sg_N (h : Perm (Fin 3)) : sg h * N = N := by
  rcases perm_cases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · ext g
    simp only [N, add_mul, mul_add, sg_mul, coeff_add, Finsupp.add_apply, sg_apply]
    rcases perm_cases g with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma coeff_key : ((sg pa - 1) * X).coeff 1 = -1 := by
  simp only [one_eq, X, add_mul, mul_add, sub_mul, mul_sub, sg_mul, coeff_add, coeff_sub,
    Finsupp.add_apply, Finsupp.sub_apply, sg_apply]
  decide

lemma mul_N (z : R3) : ∃ k : ℤ, z * N = k • N := by
  induction z using MonoidAlgebra.induction_on with
  | of m => exact ⟨1, by simpa [sg] using sg_N m⟩
  | add x y hx hy =>
    obtain ⟨k1, h1⟩ := hx
    obtain ⟨k2, h2⟩ := hy
    exact ⟨k1 + k2, by rw [add_mul, h1, h2, add_smul]⟩
  | smul r x hx =>
    obtain ⟨k, hk⟩ := hx
    exact ⟨r * k, by rw [smul_mul_assoc, hk, smul_smul]⟩

/-- Right multiplication by `Q`, as a map from the left ideal of `X` to the left ideal of `Y`. -/
noncomputable def phi : Submodule.span R3 {X} →ₗ[R3] Submodule.span R3 {Y} where
  toFun v := ⟨(v : R3) * Q, by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp v.2
    refine Submodule.mem_span_singleton.mpr ⟨a, ?_⟩
    rw [← ha, smul_eq_mul, smul_eq_mul, Y, mul_assoc]⟩
  map_add' v w := by
    ext1
    simp [add_mul]
  map_smul' r v := by
    ext1
    simp [smul_eq_mul, mul_assoc]

lemma three_smul_eq_zero (v : R3) (h : (3 : ℤ) • v = 0) : v = 0 := by
  ext g
  have := congrArg (fun z : R3 => z.coeff g) h
  simp only [coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply] at this
  simp only [coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  omega

lemma phi_bijective : Function.Bijective phi := by
  constructor
  · intro v w hvw
    have h1 : ((v : R3) - w) * Q = 0 := by
      have := congrArg Subtype.val hvw
      simp only [phi, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [sub_mul, this, sub_self]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (Submodule.sub_mem _ v.2 w.2)
    have h2 : (3 : ℤ) • ((v : R3) - w) = 0 := by
      rw [← ha, smul_eq_mul]
      rw [← ha, smul_eq_mul] at h1
      calc (3 : ℤ) • (a * X) = a * ((3 : ℤ) • X) := by rw [mul_smul_comm]
        _ = a * (Y * Q') := by rw [Y_Q']
        _ = (a * X * Q) * Q' := by rw [Y]; noncomm_ring
        _ = 0 := by rw [h1, zero_mul]
    exact Subtype.ext (sub_eq_zero.mp (three_smul_eq_zero _ h2))
  · intro w
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp w.2
    refine ⟨⟨b * X, Submodule.mem_span_singleton.mpr ⟨b, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    simp only [phi, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hb, smul_eq_mul, Y, mul_assoc]

end OMA.P_mo_485268

open OMA.P_mo_485268 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485268.main) := by
  intro h
  obtain ⟨α, β, hab⟩ := (h 3 X Y X_sq Y_sq).mp ⟨LinearEquiv.ofBijective phi phi_bijective⟩
  -- X = α⁻¹ * Y * β
  have hX : X = ((α⁻¹ : R3ˣ) : R3) * (Y * (β : R3)) := by
    rw [← hab, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨k, hk⟩ := mul_N ((α⁻¹ : R3ˣ) : R3)
  have hNk : (sg pa - 1) * (k • N) = 0 := by
    rw [mul_smul_comm, sub_mul, sg_N, one_mul, sub_self, smul_zero]
  have hkey : (sg pa - 1) * X =
      (3 : ℤ) • (-((sg pa - 1) * ((α⁻¹ : R3ˣ) : R3) * W * (β : R3))) := by
    have e1 : (sg pa - 1) * X =
        ((sg pa - 1) * ((α⁻¹ : R3ˣ) : R3) * N) * (β : R3)
          - (3 : ℤ) • ((sg pa - 1) * ((α⁻¹ : R3ˣ) : R3) * W * (β : R3)) := by
      rw [hX, Y_eq]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
    have e2 : (sg pa - 1) * ((α⁻¹ : R3ˣ) : R3) * N = 0 := by
      rw [mul_assoc, hk, hNk]
    rw [e1, e2, zero_mul, zero_sub, smul_neg]
  have := congrArg (fun z : R3 => z.coeff 1) hkey
  simp only [coeff_key, coeff_smul, Finsupp.smul_apply, smul_eq_mul] at this
  omega
