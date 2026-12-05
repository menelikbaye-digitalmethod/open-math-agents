import OMAStatements.S_mo_227246
import Mathlib

private lemma no_many_equal_cols {m r : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hr : 0 < r) (hm : 3 * r + 4 ≤ m)
    (hdist : OMA.S_mo_227246.DistinctFrom A r)
    {a b : Fin m} (ha : a.1 < 3) (hb : b.1 < 3) (hab : a ≠ b)
    (hcard : r ≤ (Finset.univ.filter fun c : Fin m => A a c = A b c).card) : False := by
  let S : Finset (Fin m) := Finset.univ.filter fun c : Fin m => A a c = A b c
  have hrS : r ≤ S.card := hcard
  let embLE : Fin r ↪o Fin S.card :=
    OrderEmbedding.ofStrictMono (Fin.castLE hrS) (fun _ _ h => h)
  let j : Fin r ↪o Fin m := embLE.trans (S.orderEmbOfFin rfl)
  have hj : ∀ t : Fin r, A a (j t) = A b (j t) := by
    intro t
    have hmem : j t ∈ S := Finset.orderEmbOfFin_mem S rfl (embLE t)
    exact (Finset.mem_filter.mp hmem).2
  let i : Fin r ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun k => if k.1 = 0 then a else ⟨k.1 + 2, by omega⟩)
    (by
      intro k₁ k₂ hk
      have hk' : k₁.1 < k₂.1 := hk
      dsimp only
      split_ifs with h1 h2 h2
      · omega
      · exact Fin.lt_def.mpr (by dsimp only; omega)
      · omega
      · exact Fin.lt_def.mpr (by dsimp only; omega))
  let i' : Fin r ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun k => if k.1 = 0 then b else ⟨k.1 + 2, by omega⟩)
    (by
      intro k₁ k₂ hk
      have hk' : k₁.1 < k₂.1 := hk
      dsimp only
      split_ifs with h1 h2 h2
      · omega
      · exact Fin.lt_def.mpr (by dsimp only; omega)
      · omega
      · exact Fin.lt_def.mpr (by dsimp only; omega))
  have hsub : A.submatrix i j = A.submatrix i' j := by
    ext k t
    change A (if k.1 = 0 then a else ⟨k.1 + 2, by omega⟩) (j t) =
      A (if k.1 = 0 then b else ⟨k.1 + 2, by omega⟩) (j t)
    split_ifs
    · exact hj t
    · rfl
  have hii' : i = i' := (hdist r le_rfl i j i' j hsub).1
  have h0 : a = b := congrArg (fun f : Fin r ↪o Fin m => f ⟨0, hr⟩) hii'
  exact hab h0

private lemma part1 (m r : ℕ) (A : Matrix (Fin m) (Fin m) ℝ)
    (hr : 0 < r) (hbin : OMA.S_mo_227246.Binary A)
    (hdist : OMA.S_mo_227246.DistinctFrom A r) : m ≤ 3 * r + 3 := by
  by_contra hle
  have hm : 3 * r + 4 ≤ m := by omega
  let r0 : Fin m := ⟨0, by omega⟩
  let r1 : Fin m := ⟨1, by omega⟩
  let r2 : Fin m := ⟨2, by omega⟩
  let S01 : Finset (Fin m) := Finset.univ.filter fun c => A r0 c = A r1 c
  let S12 : Finset (Fin m) := Finset.univ.filter fun c => A r1 c = A r2 c
  let S02 : Finset (Fin m) := Finset.univ.filter fun c => A r0 c = A r2 c
  have hcov : (Finset.univ : Finset (Fin m)) ⊆ (S01 ∪ S12) ∪ S02 := by
    intro c _
    simp only [Finset.mem_union, S01, S12, S02, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbin r0 c with h0 | h0 <;>
      rcases hbin r1 c with h1 | h1 <;>
      rcases hbin r2 c with h2 | h2
    · exact Or.inl (Or.inl (h0.trans h1.symm))
    · exact Or.inl (Or.inl (h0.trans h1.symm))
    · exact Or.inr (h0.trans h2.symm)
    · exact Or.inl (Or.inr (h1.trans h2.symm))
    · exact Or.inl (Or.inr (h1.trans h2.symm))
    · exact Or.inr (h0.trans h2.symm)
    · exact Or.inl (Or.inl (h0.trans h1.symm))
    · exact Or.inl (Or.inl (h0.trans h1.symm))
  have hcard_le : m ≤ S01.card + S12.card + S02.card := by
    calc m = (Finset.univ : Finset (Fin m)).card := by simp
      _ ≤ ((S01 ∪ S12) ∪ S02).card := Finset.card_le_card hcov
      _ ≤ (S01 ∪ S12).card + S02.card := Finset.card_union_le _ _
      _ ≤ S01.card + S12.card + S02.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  by_cases h01 : r ≤ S01.card
  · exact no_many_equal_cols hr hm hdist (by dsimp [r0]; omega) (by dsimp [r1]; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [r0, r1] at this; omega) h01
  · by_cases h12 : r ≤ S12.card
    · exact no_many_equal_cols hr hm hdist (by dsimp [r1]; omega) (by dsimp [r2]; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [r1, r2] at this; omega) h12
    · have h02 : r ≤ S02.card := by omega
      exact no_many_equal_cols hr hm hdist (by dsimp [r0]; omega) (by dsimp [r2]; omega)
        (by intro h; have := congrArg Fin.val h; dsimp [r0, r2] at this; omega) h02

private lemma part2 (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ¬ ∃ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
        A.rank = n ∧ OMA.S_mo_227246.Binary A ∧ OMA.S_mo_227246.DistinctFrom A ⌈(n : ℝ) ^ γ⌉₊ := by
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - γ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - γ)).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (9 : ℝ) < (n : ℝ) ^ (1 - γ) :=
    htend.eventually (Filter.eventually_gt_atTop 9)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  filter_upwards [hev1, hev2] with n hn9 hn1
  rintro ⟨m, A, hrank, hbin, hdist⟩
  have hrank_le : A.rank ≤ m := by
    simpa [Fintype.card_fin] using A.rank_le_card_height
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ γ := Real.rpow_pos_of_pos hn_pos γ
  have hr_pos : 0 < ⌈(n : ℝ) ^ γ⌉₊ := Nat.ceil_pos.mpr hrpow_pos
  have hm_le : m ≤ 3 * ⌈(n : ℝ) ^ γ⌉₊ + 3 := part1 m ⌈(n : ℝ) ^ γ⌉₊ A hr_pos hbin hdist
  have hn_le : n ≤ 3 * ⌈(n : ℝ) ^ γ⌉₊ + 3 := by omega
  have hn_real : (n : ℝ) ≤ 3 * (⌈(n : ℝ) ^ γ⌉₊ : ℝ) + 3 := by exact_mod_cast hn_le
  have hceil_lt : (⌈(n : ℝ) ^ γ⌉₊ : ℝ) < (n : ℝ) ^ γ + 1 := Nat.ceil_lt_add_one hrpow_pos.le
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have h1_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ γ := Real.one_le_rpow h1_le_n hγ0.le
  have hlt1 : (n : ℝ) < 9 * (n : ℝ) ^ γ := by linarith
  have hlt2 : 9 * (n : ℝ) ^ γ < (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ γ :=
    mul_lt_mul_of_pos_right hn9 hrpow_pos
  have hprod : (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ γ = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_227246.main :=
  ⟨part1, part2⟩
