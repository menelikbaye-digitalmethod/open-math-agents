import OMAStatements.S_arxiv_2405_12836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_12836.main := by
  intro n d _ p v D _ maxc h
  classical
  have h2 := (OMA.S_arxiv_2405_12836.conflictGraph p v D).sum_degrees_eq_twice_card_edges
  have h3 : ∑ i : Fin n, (OMA.S_arxiv_2405_12836.conflictGraph p v D).degree i ≤ ∑ _i : Fin n, maxc :=
    Finset.sum_le_sum (fun i _ => by convert h i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  have h4 : 2 * (OMA.S_arxiv_2405_12836.conflictGraph p v D).edgeFinset.card ≤ n * maxc := by
    rw [← h2]; convert h3
  apply Nat.le_div_iff_mul_le (by norm_num) |>.mpr
  convert (by omega : (OMA.S_arxiv_2405_12836.conflictGraph p v D).edgeFinset.card * 2 ≤ n * maxc)
