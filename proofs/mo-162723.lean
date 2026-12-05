import OMAStatements.S_mo_162723

-- Credit: @connoranderson

open Finset Matrix OMA.S_mo_162723
open scoped Matrix.Norms.Frobenius Classical ComplexOrder

private noncomputable def sc {n : ℕ} (A : Mat n) (S : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ‖A i j‖ ^ 2

private lemma nsq {n : ℕ} (A : Mat n) (S : Finset (Fin n)) : principalNorm A S ^ 2 = sc A S := by
  rw [principalNorm, Matrix.frobenius_norm_def]
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Matrix.submatrix_apply]
  rw [Real.sq_sqrt (by positivity)]; unfold sc
  calc _ = ∑ i ∈ S.attach, ∑ j ∈ S, ‖A i j‖ ^ 2 :=
        sum_congr rfl fun i _ => S.sum_attach fun j => ‖A i j‖ ^ 2
    _ = _ := S.sum_attach fun i => ∑ j ∈ S, ‖A i j‖ ^ 2

private lemma msc {n : ℕ} (A : Mat n) {S T : Finset (Fin n)} (h : S ⊆ T) : sc A S ≤ sc A T :=
  (sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans
    (sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg h fun _ _ _ => sq_nonneg _)

private lemma th_iff {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) (S : Finset (Fin n)) :
    threshold S.card d ≤ sc (input G d) S ↔ G.IsClique (S : Set (Fin n)) := by
  have hp (p : Fin n × Fin n) : ‖input G d p.1 p.2‖ ^ 2 =
      (if p.1 = p.2 then (d : ℝ) ^ 2 else 0) + if G.Adj p.1 p.2 then 1 else 0 := by
    rcases eq_or_ne p.1 p.2 with h | h <;> by_cases ha : G.Adj p.1 p.2 <;>
      [exact absurd h ha.ne; simp [input, h]; simp [input, h, ha]; simp [input, h, ha]]
  have hs : (S ×ˢ S).filter (fun p => G.Adj p.1 p.2) = S.offDiag.filter fun p => G.Adj p.1 p.2 := by
    ext p; simp only [mem_filter, mem_product, mem_offDiag]
    exact ⟨fun h => ⟨⟨h.1.1, h.1.2, h.2.ne⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩⟩
  have his : sc (input G d) S = S.card * d ^ 2 + (S.offDiag.filter fun p => G.Adj p.1 p.2).card := by
    unfold sc; rw [← sum_product']; simp only [hp, sum_add_distrib, sum_boole, hs]
    congr 1; rw [sum_product]; simp
  rw [his, threshold, show S.card * (S.card - 1) = S.offDiag.card by rw [offDiag_card, Nat.mul_sub, Nat.mul_one],
    add_le_add_iff_left, Nat.cast_le,
    show S.offDiag.card ≤ (S.offDiag.filter _).card ↔ (S.offDiag.filter _).card = S.offDiag.card from
      ⟨fun h => h.antisymm' (card_filter_le ..), fun h => h.ge⟩, card_filter_eq_iff]
  exact ⟨fun h i hi j hj hij => h (i, j) (mem_offDiag.mpr ⟨hi, hj, hij⟩),
    fun h p hp => h (mem_offDiag.mp hp).1 (mem_offDiag.mp hp).2.1 (mem_offDiag.mp hp).2.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_162723.main := by
  intro n
  refine ⟨fun A _ => ⟨fun b => ?_, fun s hs => ?_⟩, fun G => ⟨?_, fun d => ⟨?_, fun s hs => ?_⟩⟩⟩
  · rw [nsq]; simp only [sc, binary, sum_filter]
    exact sum_congr rfl fun i _ => by cases b i <;> simp [mul_ite]
  · obtain ⟨S, hS, hmax⟩ := exists_max_image (univ.powersetCard s) (principalNorm A)
      (powersetCard_nonempty.mpr (by simpa using hs))
    refine ⟨S, (mem_powersetCard.mp hS).2, fun J hJ => ?_⟩
    obtain ⟨W, hJW, hW⟩ := exists_superset_card_eq hJ (by simpa using hs)
    have hh := msc A hJW
    rw [← nsq, ← nsq] at hh
    exact (le_of_sq_le_sq hh (norm_nonneg _)).trans (hmax W (mem_powersetCard.mpr ⟨subset_univ _, hW⟩))
  · let B := G.incMatrix ℂ
    have hb : B.conjTranspose = B.transpose := by ext; simp [B, SimpleGraph.incMatrix_apply']
    have hM : input G n = B * B.conjTranspose + diagonal fun i => ((n - G.degree i : ℕ) : ℂ) := by
      rw [hb, G.incMatrix_mul_transpose]; ext i j
      rcases eq_or_ne i j with rfl | h
      · simp [input, Nat.cast_sub (show G.degree i ≤ n by simpa using (G.degree_lt_card_verts i).le)]
      · simp [input, h]
    rw [hM]; exact (posSemidef_self_mul_conjTranspose B).add (PosSemidef.diagonal fun _ => by positivity)
  · ext i j; rcases eq_or_ne i j with rfl | h
    · simp [input]
    · by_cases ha : G.Adj i j <;> simp [input, h, h.symm, ha, G.adj_comm]
  · refine ⟨fun ⟨J, hJ, hg⟩ => ?_, fun ⟨S, hS, hc⟩ => ⟨S, hS.le, by rw [nsq, ← hS]; exact (th_iff G d S).mpr hc⟩⟩
    obtain ⟨S, hJS, hS⟩ := exists_superset_card_eq hJ (by simpa using hs)
    exact ⟨S, hS, (th_iff G d S).mp (hS ▸ hg.trans (nsq _ J ▸ msc _ hJS))⟩
