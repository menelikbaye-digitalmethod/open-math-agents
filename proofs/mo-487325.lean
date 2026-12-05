import OMAStatements.S_mo_487325
import Mathlib
open scoped BigOperators ComplexConjugate
namespace OMA.S_mo_487325
variable {r n : ℕ} {l : Fin r → ℕ}
private theorem reidx (U : Matrix (Fin n) (Fin n) ℂ) (x : Tensor l n) (w : Word l n) (p : Equiv.Perm (Cell l)) :
 (∑ v, kernel U w v * x (v ∘ p)) = act U x (w ∘ p) := by
 classical
 let e : Word l n ≃ Word l n := { toFun := fun v => v ∘ p, invFun := fun v => v ∘ p.symm, left_inv := by intro v; funext i; simp [Function.comp_def], right_inv := by intro v; funext i; simp [Function.comp_def] }
 change (∑ v, kernel U w v * x (v ∘ p)) = ∑ v, kernel U (w ∘ p) v * x v
 apply Fintype.sum_equiv e
 intro v
 change kernel U w v * x (v ∘ p) = kernel U (w ∘ p) (v ∘ p) * x (v ∘ p)
 have hk : kernel U (w ∘ p) (v ∘ p) = kernel U w v := Equiv.prod_comp p (fun i => U (w i) (v i))
 rw [hk]
private theorem comm (U : Matrix (Fin n) (Fin n) ℂ) (x : Tensor l n) : act U (young x) = young (act U x) := by
 classical
 apply WithLp.ofLp_injective 2
 funext w
 change (∑ v, kernel U w v * ∑ a : Rows l, ∑ b : Cols l, signC b * x (v ∘ a.val ∘ b.val)) = ∑ a : Rows l, ∑ b : Cols l, signC b * act U x (w ∘ a.val ∘ b.val)
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro a _
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro b _
 let p := b.val.trans a.val
 change (∑ v, kernel U w v * (signC b * x (v ∘ p))) = signC b * act U x (w ∘ p)
 rw [← reidx U x w p, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro v _
 ring
private theorem orth (U : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i j, ∑ k, conj (U k i) * U k j = if i = j then 1 else 0) (v z : Word l n) :
 (∑ w, conj (kernel U w v) * kernel U w z) = if v = z then 1 else 0 := by
 classical
 calc
  _ = ∑ w : Word l n, ∏ i : Cell l, conj (U (w i) (v i)) * U (w i) (z i) := by
    simp only [kernel, map_prod, Finset.prod_mul_distrib]
  _ = ∏ i : Cell l, ∑ k : Fin n, conj (U k (v i)) * U k (z i) :=
    (Fintype.prod_sum (fun (i : Cell l) (k : Fin n) => conj (U k (v i)) * U k (z i))).symm
  _ = _ := by
    simp_rw [h]
    simp [Finset.prod_ite_zero, funext_iff]
private theorem wordInner (x y : Tensor l n) : inner ℂ x y = ∑ w, conj (x w) * y w := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
private theorem iso (U : Matrix (Fin n) (Fin n) ℂ) (h : ∀ i j, ∑ k, conj (U k i) * U k j = if i = j then 1 else 0) (x y : Tensor l n) : inner ℂ (act U x) (act U y) = inner ℂ x y := by
 classical
 rw [wordInner, wordInner]
 change (∑ w, conj (∑ v, kernel U w v * x v) * (∑ z, kernel U w z * y z)) = _
 let f (w v z : Word l n) : ℂ := (conj (x v) * y z) * (conj (kernel U w v) * kernel U w z)
 calc
  _ = ∑ w, ∑ v, ∑ z, f w v z := by
    apply Finset.sum_congr rfl
    intro w _
    rw [map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_mul]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro z _
    dsimp only [f]
    ring
  _ = ∑ v, ∑ z, ∑ w, f w v z := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_comm]
  _ = _ := by
    simp [f, ← Finset.mul_sum, orth U h, mul_ite]
private theorem tableCoord (t w : Word l n) : (tableVec t).val w = coeff t w := by
  change (∑ a : Rows l, ∑ b : Cols l, signC b * (if w ∘ a.val ∘ b.val = t then 1 else 0)) = _
  simp only [coeff, mul_ite, mul_one, mul_zero]
private theorem gram_eq (t s : Tableau l n) : inner ℂ (tableVec t.val) (tableVec s.val) = gram t s := by
  change inner ℂ (tableVec t.val).val (tableVec s.val).val = _
  simp only [wordInner, tableCoord, gram]
end OMA.S_mo_487325
open OMA.S_mo_487325 in
theorem OMA.solution : type_of% @OMA.S_mo_487325.main := by
 classical
 intro r n l _ _ _
 refine ⟨?_, ?_⟩
 · intro U h
   constructor
   · rintro ⟨x, hx⟩
     change x ∈ LinearMap.range young at hx
     obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
     change act U (young z) ∈ LinearMap.range young
     rw [comm]
     exact LinearMap.mem_range.mpr ⟨_, rfl⟩
   · intro x y; exact iso U h x.val y.val
 · exact gram_eq
