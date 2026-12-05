import OMAStatements.S_mo_262336
import Mathlib

open Finset OMA.S_mo_262336

private def rest {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : S ↪ Fin n :=
  (Function.Embedding.subtype (· ∈ S)).trans σ.toEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_262336.main := by
  classical
  refine ⟨fun R _ n M a => ?_, fun a ha => ?_⟩
  · unfold perm
    simp_rw [prod_add (fun _ => _) (fun _ => (a : R)), powerset_univ, prod_const,
      card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    rw [sum_comm]; refine sum_congr rfl fun S _ => ?_
    rw [← sum_mul]
    have hcard (e : S ↪ Fin n) : Fintype.card {σ : Equiv.Perm (Fin n) // rest S σ = e} = (n - S.card).factorial := by
      let f : (S : Set (Fin n)) ≃ Set.range e := e.toEquivRange
      have eqv := (Equiv.subtypeEquivRight (p := fun σ : Equiv.Perm (Fin n) => rest S σ = e)
        (q := fun σ : Equiv.Perm (Fin n) => ∀ x : (S : Set (Fin n)), σ x = f x)
        fun _ => ⟨fun h x => congrArg (· x) h, fun h => Function.Embedding.ext h⟩).trans (Equiv.Set.compl f)
      rw [Fintype.card_congr eqv]
      let fc : ((S : Set (Fin n))ᶜ : Set (Fin n)) ≃ ((Set.range e)ᶜ : Set (Fin n)) := f.toCompl
      exact (Fintype.card_equiv fc).trans (by rw [Fintype.card_compl_set]; simp)
    have hrow : (∑ σ : Equiv.Perm (Fin n), ∏ i ∈ S, M i (σ i)) = ((n - S.card).factorial : R) * minors M S := by
      have he (σ : Equiv.Perm (Fin n)) : (∏ i ∈ S, M i (σ i)) = ∏ i : S, M i (rest S σ i) :=
        (prod_coe_sort S fun i => M i (σ i)).symm
      simp_rw [he, ← Fintype.sum_fiberwise' (rest S) fun e : S ↪ Fin n => ∏ i : S, M i (e i)]
      simp only [sum_const, card_univ, hcard, nsmul_eq_mul, mul_sum, minors]
    rw [hrow]; ring
  · have p2 (M : Matrix (Fin 2) (Fin 2) ℤ) : perm M = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
      have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
      have hu : ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 2))) = univ :=
        eq_of_subset_of_card_le (subset_univ _) (by simp [Fintype.card_perm, hn])
      rw [perm, ← hu]; simp [hn, Fin.prod_univ_two]
    refine ⟨0, !![1, 0; 0, 0], by simp [p2], ?_⟩
    rw [p2 (fun _ _ => (0 : Matrix (Fin 2) (Fin 2) ℤ) _ _ + a), p2 (fun i j => (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j + a)]
    simp; intro h; exact ha (by nlinarith)
