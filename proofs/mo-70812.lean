import OMAStatements.S_mo_70812
import Mathlib

namespace OMA.S_mo_70812

theorem sigma_fin_heq {a b μ n : ℕ} (h : a = b)
    (ha : n < 2 * μ + a + 1) (hb : n < 2 * μ + b + 1) :
    (⟨μ, ⟨n, ha⟩⟩ : Σ μ : ℕ, Fin (2 * μ + a + 1)) ≍
      (⟨μ, ⟨n, hb⟩⟩ : Σ μ : ℕ, Fin (2 * μ + b + 1)) := by
  subst b
  rfl

def reindex : (Σ n : ℕ, Σ m : ℕ, Fin ((m + n) / 2 + 1)) ≃
    (Σ l : ℕ, Σ μ : ℕ, Fin (2 * μ + l + 1)) where
  toFun x := ⟨x.1 + x.2.1 - 2 * x.2.2.val, x.2.2.val,
    ⟨x.1, by have h := x.2.2.isLt; omega⟩⟩
  invFun x := ⟨x.2.2.val, 2 * x.2.1 + x.1 - x.2.2.val,
    ⟨x.2.1, by have h := x.2.2.isLt; omega⟩⟩
  left_inv := by
    rintro ⟨n,m,⟨μ,h⟩⟩
    have he : 2 * μ + (n + m - 2 * μ) - n = m := by omega
    dsimp only
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Sigma.ext he
      apply (Fin.heq_ext_iff ?_).2
      · rfl
      · change ((2 * μ + (n + m - 2 * μ) - n + n) / 2 + 1) = ((m + n) / 2 + 1)
        rw [he]
  right_inv := by
    rintro ⟨l,μ,⟨n,h⟩⟩
    have he : n + (2 * μ + l - n) - 2 * μ = l := by omega
    apply Sigma.ext he
    exact sigma_fin_heq he _ _


end OMA.S_mo_70812

open OMA.S_mo_70812

theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  calc
    _ = ∑' n : ℕ, ∑' m : ℕ, ∑' μ : Fin ((m+n)/2+1), f n m μ.val (n+m-2*μ.val) := by
      apply tsum_congr; intro n
      apply tsum_congr; intro m
      rw [tsum_fintype]
      exact (Fin.sum_univ_eq_sum_range (fun μ => f n m μ (n + m - 2 * μ)) _).symm
    _ = ∑' x : (Σ n : ℕ, Σ m : ℕ, Fin ((m+n)/2+1)),
        f x.1 x.2.1 x.2.2.val (x.1+x.2.1-2*x.2.2.val) := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr; intro n
      rw [ENNReal.tsum_sigma']
    _ = ∑' x : (Σ l : ℕ, Σ μ : ℕ, Fin (2*μ+l+1)),
        f x.2.2.val (2*x.2.1+x.1-x.2.2.val) x.2.1 x.1 := by
      have h := reindex.tsum_eq (fun x => f x.2.2.val (2*x.2.1+x.1-x.2.2.val) x.2.1 x.1)
      convert h using 1
      apply tsum_congr
      rintro ⟨n,m,⟨μ,hm⟩⟩
      change f n m μ (n + m - 2 * μ) =
        f n (2 * μ + (n + m - 2 * μ) - n) μ (n + m - 2 * μ)
      have he : 2 * μ + (n + m - 2 * μ) - n = m := by omega
      rw [he]
    _ = ∑' l : ℕ, ∑' μ : ℕ, ∑ n ∈ Finset.range (2*μ+l+1), f n (2*μ+l-n) μ l := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr; intro l
      rw [ENNReal.tsum_sigma']
      apply tsum_congr; intro μ
      rw [tsum_fintype]
      simpa using (Fin.sum_univ_eq_sum_range (fun n => f n (2 * μ + l - n) μ l) _)
