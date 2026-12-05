import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2

open Finset
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2.H1 := fun η hη => by
  refine ⟨⌈2 / η⌉₊, fun Z Q hN hQ hlin hdeg => ?_⟩
  let n := Z.card
  have hx : 2 ≤ η * n := ((div_le_iff₀ hη).1 ((Nat.le_ceil _).trans (by exact_mod_cast hN))).trans_eq (mul_comm _ _)
  let R (w : ℂ) (zz : ℂ × ℂ) := ∃ F1 ∈ Q, ∃ F2 ∈ Q, F1 ≠ F2 ∧ zz.1 ∈ F1 ∧ w ∈ F1 ∧ zz.2 ∈ F2 ∧ w ∈ F2
  have two_le {s t : Finset ℂ} {x y : ℂ} (hxy : x ≠ y) (x1 : x ∈ s) (x2 : x ∈ t) (y1 : y ∈ s) (y2 : y ∈ t) :
      2 ≤ (s ∩ t).card := card_pair hxy ▸ card_le_card fun z hz => by
    rcases mem_insert.1 hz with rfl | hz
    · exact mem_inter.2 ⟨x1, x2⟩
    · exact mem_singleton.1 hz ▸ mem_inter.2 ⟨y1, y2⟩
  have hPwR : ∀ w ∈ Z, 9 * (η * n) * (η * n - 1) ≤ ((Z.offDiag.filter (R w)).card : ℝ) := fun w hw => by
    let Qw := Q.filter (w ∈ ·)
    have hsub : Qw.offDiag.biUnion (fun FF => FF.1.erase w ×ˢ FF.2.erase w) ⊆ Z.offDiag.filter (R w) :=
      fun zz hzz => by
      obtain ⟨FF, hFF, hzzF⟩ := mem_biUnion.1 hzz
      obtain ⟨hF1, hF2, hne⟩ := mem_offDiag.1 hFF
      obtain ⟨h1, h2⟩ := mem_product.1 hzzF
      obtain ⟨h1ne, h1m⟩ := mem_erase.1 h1
      have h2m := mem_of_mem_erase h2
      obtain ⟨hq1, hw1⟩ := mem_filter.1 hF1
      obtain ⟨hq2, hw2⟩ := mem_filter.1 hF2
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨(hQ _ hq1).1 h1m, (hQ _ hq2).1 h2m,
        fun heq => hne (hlin _ hq1 _ hq2 (two_le h1ne h1m (heq ▸ h2m) hw1 hw2))⟩,
        FF.1, hq1, FF.2, hq2, hne, h1m, hw1, h2m, hw2⟩
    have hdisj : (Qw.offDiag : Set (Finset ℂ × Finset ℂ)).PairwiseDisjoint
        (fun FF => FF.1.erase w ×ˢ FF.2.erase w) := fun FF hFF GG hGG hne =>
      disjoint_left.2 fun zz hz1 hz2 => hne <| by
        obtain ⟨hF1, hF2, _⟩ := mem_offDiag.1 hFF
        obtain ⟨hG1, hG2, _⟩ := mem_offDiag.1 hGG
        obtain ⟨a1, a2⟩ := mem_product.1 hz1
        obtain ⟨b1, b2⟩ := mem_product.1 hz2
        exact Prod.ext
          (hlin _ (mem_filter.1 hF1).1 _ (mem_filter.1 hG1).1
            (two_le (ne_of_mem_erase a1) (mem_of_mem_erase a1) (mem_of_mem_erase b1) (mem_filter.1 hF1).2 (mem_filter.1 hG1).2))
          (hlin _ (mem_filter.1 hF2).1 _ (mem_filter.1 hG2).1
            (two_le (ne_of_mem_erase a2) (mem_of_mem_erase a2) (mem_of_mem_erase b2) (mem_filter.1 hF2).2 (mem_filter.1 hG2).2))
    have hnat : 9 * (Qw.card * Qw.card - Qw.card) ≤ (Z.offDiag.filter (R w)).card := calc
      _ = ∑ _ ∈ Qw.offDiag, 9 := by rw [sum_const, offDiag_card, smul_eq_mul, mul_comm]
      _ = ∑ FF ∈ Qw.offDiag, (FF.1.erase w ×ˢ FF.2.erase w).card := (sum_congr rfl fun FF hFF => by
            obtain ⟨hF1, hF2, _⟩ := mem_offDiag.1 hFF
            obtain ⟨hq1, hw1⟩ := mem_filter.1 hF1; obtain ⟨hq2, hw2⟩ := mem_filter.1 hF2
            rw [card_product, card_erase_of_mem hw1, card_erase_of_mem hw2, (hQ _ hq1).2, (hQ _ hq2).2]).symm
      _ = _ := (card_biUnion hdisj).symm
      _ ≤ _ := card_le_card hsub
    have hR : ((9 * (Qw.card * Qw.card - Qw.card) : ℕ) : ℝ) ≤ (Z.offDiag.filter (R w)).card := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub (Nat.le_mul_self _)] at hR; push_cast at hR
    nlinarith [hdeg w hw]
  by_contra! hcon
  have hlow : (n : ℝ) * (9 * (η * n) * (η * n - 1)) ≤ ∑ w ∈ Z, ((Z.offDiag.filter (R w)).card : ℝ) := by
    simpa [sum_const, nsmul_eq_mul] using sum_le_sum hPwR
  have hsw : ∑ w ∈ Z, ((Z.offDiag.filter (R w)).card : ℝ) = ∑ zz ∈ Z.offDiag, ((Z.filter (R · zz)).card : ℝ) := by
    exact_mod_cast (by simp only [card_filter]; exact sum_comm :
      ∑ w ∈ Z, (Z.offDiag.filter (R w)).card = ∑ zz ∈ Z.offDiag, (Z.filter (R · zz)).card)
  have hup : ∑ zz ∈ Z.offDiag, ((Z.filter (R · zz)).card : ℝ) ≤ Z.offDiag.card * (η ^ 2 * n) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun zz hzz =>
      let ⟨h1, h2, hne⟩ := mem_offDiag.1 hzz; (hcon zz.1 h1 zz.2 h2 hne).le
  have hoff : (Z.offDiag.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [offDiag_card, sq]; exact_mod_cast Nat.sub_le (n * n) n
  have hnpos : (0 : ℝ) < n := by nlinarith
  have := le_of_mul_le_mul_left (a := (n : ℝ))
    (by nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ η ^ 2 * n) (sub_nonneg.2 hoff)] :
      (n : ℝ) * (9 * (η * n) * (η * n - 1)) ≤ n * (η * n) ^ 2) hnpos
  nlinarith
