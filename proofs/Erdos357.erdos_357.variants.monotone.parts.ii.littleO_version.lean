import FormalConjectures.ErdosProblems.«357»

/-!
Erdős Problem 357 (monotone `littleO` version). Answer: `n ↦ √n / log n`.
The tail sequence `n - √n + 1, ..., n` has `⌊√n⌋` strictly increasing terms in `[1, n]`
whose contiguous subsums are all distinct, giving `√n = O(h n)` and hence `√n / log n = o(h n)`.
-/

namespace OMA.E357

open Finset Filter Asymptotics

lemma ordConnected_eq_of_card_sum {k : ℕ} {J K : Finset (Fin k)}
    (hJ : (J : Set (Fin k)).OrdConnected) (hK : (K : Set (Fin k)).OrdConnected)
    (hcard : J.card = K.card) (hsum : ∑ i ∈ J, (i.1 : ℤ) = ∑ i ∈ K, (i.1 : ℤ)) : J = K := by
  by_cases hJne : J.Nonempty
  · have hKne : K.Nonempty := card_pos.1 (hcard ▸ hJne.card_pos)
    have hIcc (S : Finset (Fin k)) (hS : (S : Set (Fin k)).OrdConnected) (hne : S.Nonempty) :
        S = Icc (S.min' hne) (S.max' hne) := by
      ext x; simp only [mem_Icc]
      exact ⟨fun hx => ⟨min'_le _ _ hx, le_max' _ _ hx⟩, fun ⟨h1, h2⟩ => hS.out (min'_mem _ _) (max'_mem _ _) ⟨h1, h2⟩⟩
    have hJf := hIcc J hJ hJne; have hKf := hIcc K hK hKne
    set jl := J.min' hJne; set ju := J.max' hJne; set kl := K.min' hKne; set ku := K.max' hKne
    have hjle : jl.1 ≤ ju.1 := min'_le_max' J hJne
    have hkle : kl.1 ≤ ku.1 := min'_le_max' K hKne
    have hlen : ju.1 + 1 - jl.1 = ku.1 + 1 - kl.1 := by simpa [hJf, hKf, Fin.card_Icc] using hcard
    have hneq : ∀ {a b c d : Fin k}, a.1 ≤ b.1 → c.1 ≤ d.1 → b.1 + 1 - a.1 = d.1 + 1 - c.1 → a.1 < c.1 →
        ∑ i ∈ Icc a b, (i.1 : ℤ) ≠ ∑ i ∈ Icc c d, (i.1 : ℤ) := by
      intro a b c d hab hcd hl hlt heq
      have hshift : ∑ i ∈ Icc a b, ((i.1 : ℤ) + (c.1 - a.1 : ℕ)) = ∑ j ∈ Icc c d, (j.1 : ℤ) := by
        refine sum_bij (fun i hi => ⟨i.1 + (c.1 - a.1), by simp only [mem_Icc] at hi; have := d.2; omega⟩)
          (fun i hi => by simp only [mem_Icc, Fin.le_iff_val_le_val] at hi ⊢; omega)
          (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun j hj => ⟨⟨j.1 - (c.1 - a.1), by simp only [mem_Icc] at hj; have := j.2; omega⟩,
            by simp only [mem_Icc, Fin.le_iff_val_le_val] at hj ⊢; omega,
            Fin.ext (by simp only [mem_Icc, Fin.le_iff_val_le_val] at hj; dsimp; omega)⟩)
          (fun _ _ => by push_cast; rfl)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, heq] at hshift
      have h1 : (0 : ℤ) < (Icc a b).card := by exact_mod_cast (show 0 < (Icc a b).card by rw [Fin.card_Icc]; omega)
      have h2 : (0 : ℤ) < (c.1 - a.1 : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
      nlinarith
    rcases lt_trichotomy jl.1 kl.1 with h | h | h
    · exact (hneq hjle hkle hlen h (by simpa [hJf, hKf] using hsum)).elim
    · rw [hJf, hKf, Fin.ext h, Fin.ext (show ju.1 = ku.1 by omega)]
    · exact (hneq hkle hjle hlen.symm h (by simpa [hJf, hKf] using hsum.symm)).elim
  · rw [not_nonempty_iff_eq_empty.1 hJne] at hcard ⊢
    exact (card_eq_zero.1 hcard.symm).symm

def tailSeq (n : ℕ) (i : Fin n.sqrt) : ℤ := (n : ℤ) - n.sqrt + 1 + i.1

lemma tailSeq_hasDistinctSums (n : ℕ) : Erdos357.HasDistinctSums (tailSeq n) := by
  intro J hJ K hK hsum
  have hbnd (L : Finset (Fin n.sqrt)) :
      (L.card : ℤ) * ((n : ℤ) - n.sqrt + 1) ≤ ∑ i ∈ L, tailSeq n i ∧
      ∑ i ∈ L, tailSeq n i ≤ (L.card : ℤ) * n := by
    refine ⟨?_, ?_⟩
    · simpa using sum_le_sum fun (i : Fin n.sqrt) _ => show (n : ℤ) - n.sqrt + 1 ≤ tailSeq n i by simp [tailSeq]
    · simpa using sum_le_sum fun (i : Fin n.sqrt) _ => show tailSeq n i ≤ n by have := i.2; simp [tailSeq]; omega
  have hlt_ne {A B : Finset (Fin n.sqrt)} (hAB : A.card < B.card) :
      ∑ i ∈ A, tailSeq n i ≠ ∑ i ∈ B, tailSeq n i := by
    have h1 : (A.card : ℤ) + 1 ≤ B.card := by exact_mod_cast hAB
    have h2 : (B.card : ℤ) ≤ n.sqrt := by exact_mod_cast (show B.card ≤ n.sqrt by simpa using card_le_univ B)
    have h3 : (n.sqrt : ℤ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
    have h4 := (hbnd A).2; have h5 := (hbnd B).1
    nlinarith
  have hcard : J.card = K.card := by
    rcases lt_trichotomy J.card K.card with h | h | h
    · exact (hlt_ne h hsum).elim
    · exact h
    · exact (hlt_ne h hsum.symm).elim
  have hsumVal : ∑ i ∈ J, (i.1 : ℤ) = ∑ i ∈ K, (i.1 : ℤ) := by
    simp only [tailSeq, sum_add_distrib, sum_const, nsmul_eq_mul, hcard] at hsum; linarith
  exact ordConnected_eq_of_card_sum hJ hK hcard hsumVal

lemma sqrt_le_h (n : ℕ) : n.sqrt ≤ Erdos357.h n := by
  refine le_csSup ⟨n, ?_⟩ ⟨tailSeq n, ?_, ?_, tailSeq_hasDistinctSums n⟩
  · rintro k ⟨a, haRange, _, hsums⟩
    have hinj : Function.Injective a := fun i j hij => singleton_injective <| hsums
      (by simpa using (Set.ordConnected_singleton : Set.OrdConnected ({i} : Set (Fin k))))
      (by simpa using (Set.ordConnected_singleton : Set.OrdConnected ({j} : Set (Fin k)))) (by simp [hij])
    have hc := card_le_card (show univ.image a ⊆ Icc (1 : ℤ) n by
      intro z hz; obtain ⟨i, _, rfl⟩ := mem_image.1 hz; exact mem_Icc.2 (haRange ⟨i, rfl⟩))
    rw [card_image_of_injective _ hinj] at hc
    simpa [Int.card_Icc] using hc
  · rintro _ ⟨i, rfl⟩
    have h1 := Nat.sqrt_le_self n; have h2 := i.2
    simp only [tailSeq, Set.mem_Icc]; omega
  · intro i j hij; simp only [tailSeq]; have : i.1 ≤ j.1 := hij; omega

end OMA.E357

noncomputable def OMA.answer : ℕ → ℝ := fun n ↦ √(n : ℝ) / Real.log (n : ℝ)

open Filter Asymptotics OMA.E357 in
theorem OMA.solution : Erdos357.erdos_357.variants.monotone.parts.ii.littleO_version.answer = OMA.answer →
    type_of% @Erdos357.erdos_357.variants.monotone.parts.ii.littleO_version := by
  intro h; rw [h]
  have hbig : (fun n : ℕ ↦ √(n : ℝ)) =O[atTop] (fun n ↦ (Erdos357.h n : ℝ)) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have h1 : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast Nat.sqrt_pos.2 hn
    have h2 : √(n : ℝ) < (n.sqrt : ℝ) + 1 := (Real.sqrt_lt' (by positivity)).2 <| by
      exact_mod_cast (show n < (n.sqrt + 1) ^ 2 by simpa [pow_two] using Nat.lt_succ_sqrt n)
    have h3 : (n.sqrt : ℝ) ≤ Erdos357.h n := by exact_mod_cast sqrt_le_h n
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] using (by nlinarith : √(n : ℝ) ≤ 2 * Erdos357.h n)
  have hlit : (fun n : ℕ ↦ √(n : ℝ) / Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ √(n : ℝ)) := by
    have h1 : (fun n : ℕ ↦ (Real.log (n : ℝ))⁻¹) =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      (isLittleO_one_iff ℝ).2 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using (isBigO_refl (fun n : ℕ ↦ √(n : ℝ)) atTop).mul_isLittleO h1
  exact hlit.trans_isBigO hbig
