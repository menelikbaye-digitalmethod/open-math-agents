import OMAStatements.S_mo_496219
import Mathlib
open OMA.S_mo_496219
variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ} (x : Fin n → A)
private theorem ctx (p s : List (Fin n)) {a : A} {d : ℕ} (h : a ∈ low (K := K) x d) : word x p * a * word x s ∈ low (K := K) x (p.length + d + s.length) := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨w,hw,rfl⟩ := ha
    apply Submodule.subset_span
    exact ⟨p ++ w ++ s, by simp; omega, by simp [word,mul_assoc]⟩
  | zero => simp
  | add a b ha hb ia ib => simpa [mul_add,add_mul] using Submodule.add_mem _ ia ib
  | smul r a ha ia => simpa [mul_smul_comm,smul_mul_assoc] using Submodule.smul_mem _ r ia
private theorem reorder (hc : ∀ i j, x i * x j - x j * x i ∈ low (K := K) x 2) {u v : List (Fin n)} (h : u.Perm v) : ∀ p : List (Fin n), word x (p ++ u) - word x (p ++ v) ∈ low (K := K) x (p.length + u.length) := by
  induction h with
  | nil => simp
  | cons a h ih => intro p; simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (p ++ [a])
  | swap a b l => intro p; simpa [word,mul_sub,sub_mul,mul_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ctx x p l (hc b a)
  | trans h₁ h₂ ih₁ ih₂ =>
    intro p
    have hh := ih₂ p
    rw [← h₁.length_eq] at hh
    simpa using Submodule.add_mem _ (ih₁ p) hh
theorem OMA.solution : type_of% @OMA.S_mo_496219.main := by
  intro K A _ _ _ n x b hb hc
  have H : ∀ u v : List (Fin n), u.Perm v → word x u - word x v ∈ low (K := K) x u.length := by
    intro u v h; simpa using reorder x hc h []
  refine ⟨H, ?_⟩
  let S := fun d : ℕ => Submodule.span K {a | ∃ w : Ordered n, w.val.length < d ∧ b w = a}
  have aux : ∀ d, low (K := K) x d ≤ S d := by
    intro d; induction d using Nat.strong_induction_on with
    | h d ih =>
      apply Submodule.span_le.mpr
      rintro a ⟨u,hu,rfl⟩
      let v := u.mergeSort (fun i j => decide (i ≤ j))
      have hp : u.Perm v := (List.mergeSort_perm ..).symm
      have hv : v.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) u
      have hm : S u.length ≤ S d := Submodule.span_mono (by rintro a ⟨w,hw,rfl⟩; exact ⟨w,lt_trans hw hu,rfl⟩)
      have h1 := hm (ih u.length hu (H u v hp))
      have h2 : word x v ∈ S d := Submodule.subset_span ⟨⟨v,hv⟩,hp.length_eq ▸ hu,hb _⟩
      simpa using (S d).add_mem h1 h2
  intro d; apply le_antisymm (aux d); apply Submodule.span_le.mpr
  rintro a ⟨w,hw,rfl⟩; exact Submodule.subset_span ⟨w.val,hw,(hb w).symm⟩
