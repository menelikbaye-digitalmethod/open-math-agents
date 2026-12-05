import OMAStatements.S_mo_215361

/- References:
Xi Wu, Existence of a block design, 2015, https://mathoverflow.net/questions/215361
YoInaOwO, Refute the two-chunk block design by counting first occurrences, 2026, https://github.com/lefttosolve2/open-math-agents/pull/171931
-/

open scoped BigOperators Finset

namespace OMA.TwoChunkCounting

open OMA.S_mo_215361

private theorem design_bound {d m ℓ : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (design : HasTwoChunkDesign d m ℓ β) :
    (m : ℝ) * (β * ℓ) ^ 2 ≤ (d : ℝ) ^ 2 := by
  classical
  obtain ⟨blocks, _, hblocks⟩ := design
  choose A B cut hA hB _ hcardA hcardB _ hfirst hsecond using hblocks
  let pairs (i : Fin m) := A i ×ˢ B i
  have earlier (i j : Fin m) (hij : i < j) : Disjoint (pairs i) (pairs j) := by
    apply Finset.disjoint_left.mpr
    intro p hi hj
    obtain ⟨hiA, hiB⟩ := Finset.mem_product.mp hi
    obtain ⟨hjA, hjB⟩ := Finset.mem_product.mp hj
    by_cases hcut : i.val < cut j
    · exact Finset.disjoint_left.mp (hfirst j i hcut) (hA i hiA) hjA
    · exact Finset.disjoint_left.mp (hsecond j i (Nat.le_of_not_gt hcut) hij) (hB i hiB) hjB
  have disjointPairs :
      (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint pairs := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact earlier i j hij
    · exact (earlier j i hji).symm
  have count : (∑ i, (pairs i).card) ≤ d ^ 2 := by
    rw [← Finset.card_biUnion disjointPairs]
    simpa [Fintype.card_prod, pow_two] using
      (Finset.card_le_univ (Finset.univ.biUnion pairs))
  calc
    (m : ℝ) * (β * ℓ) ^ 2 = ∑ _i : Fin m, (β * ℓ) ^ 2 := by simp
    _ ≤ ∑ i, ((pairs i).card : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      change (β * (ℓ : ℝ)) ^ 2 ≤ ((A i ×ˢ B i).card : ℝ)
      rw [Finset.card_product, Nat.cast_mul, pow_two]
      exact mul_le_mul (hcardA i) (hcardB i) (mul_nonneg hβ (Nat.cast_nonneg ℓ))
        (Nat.cast_nonneg _)
    _ ≤ (d : ℝ) ^ 2 := by exact_mod_cast count

end OMA.TwoChunkCounting

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215361.main) := by
  rintro ⟨β, hβ, _, C, L, hdesign⟩
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (max (L : ℝ) (C / β))
  have hL : (L : ℝ) < ℓ := (le_max_left _ _).trans_lt hℓ
  have hLnat : L < ℓ := by exact_mod_cast hL
  have hpos : 0 < (ℓ : ℝ) := (Nat.cast_nonneg L).trans_lt hL
  have hlarge : (C : ℝ) < (ℓ : ℝ) * β :=
    (div_lt_iff₀ hβ).mp ((le_max_right _ _).trans_lt hℓ)
  obtain ⟨d, hd, hblocks⟩ := hdesign ℓ hLnat.le
  have hstrict : (d : ℝ) < (ℓ : ℝ) * (β * ℓ) := calc
    (d : ℝ) ≤ C * ℓ := by exact_mod_cast hd
    _ < ((ℓ : ℝ) * β) * ℓ := mul_lt_mul_of_pos_right hlarge hpos
    _ = (ℓ : ℝ) * (β * ℓ) := mul_assoc _ _ _
  have hsq := mul_self_lt_mul_self (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) hstrict
  have hbound := OMA.TwoChunkCounting.design_bound hβ.le hblocks
  push_cast at hbound
  nlinarith only [hsq, hbound]
