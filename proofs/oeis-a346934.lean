import OMAStatements.S_oeis_a346934
import Mathlib

-- Original Lean proof: @Volkopat, PR #37735.

namespace OMA.P_oeis_a346934

open OMA.S_oeis_a346934

/-- Two distinct positive entries of a factorial contribute their product. -/
private lemma mul_dvd_factorial_of_ne {a b M : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (haM : a ≤ M) (hbM : b ≤ M) : a * b ∣ M.factorial := by
  have hs : ({a - 1, b - 1} : Finset ℕ) ⊆ Finset.range M := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => i + 1) hs
  rw [Finset.prod_insert (by simp only [Finset.mem_singleton]; omega), Finset.prod_singleton,
    Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Finset.prod_range_add_one_eq_factorial] at h
  exact h

/-- For any odd composite `m ≥ 9` and any `0 ≤ k < m`, `m ∣ k! * (m - 1 - k)!`. -/
private lemma odd_composite_dvd_factorial_mul {m k : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hnotp : ¬ m.Prime) (hk : k ≤ m - 1) :
    m ∣ k.factorial * (m - 1 - k).factorial := by
  by_cases hm9 : m = 9
  · subst hm9
    interval_cases k <;> decide
  let M := max k (m - 1 - k)
  have hM : m ≤ 2 * M + 1 := by dsimp [M]; omega
  have hM_dvd : M.factorial ∣ k.factorial * (m - 1 - k).factorial := by
    dsimp [M]
    rcases le_total k (m - 1 - k) with h | h
    · rw [max_eq_right h]; exact dvd_mul_left _ _
    · rw [max_eq_left h]; exact dvd_mul_right _ _
  refine dvd_trans ?_ hM_dvd
  obtain ⟨p, q, hp, hq, hpq⟩ := (Nat.not_prime_iff_exists_mul_eq (by omega)).mp hnotp
  have hodd : Odd (p * q) := hpq.symm ▸ hm_odd
  obtain ⟨hpo, hqo⟩ := Nat.odd_mul.mp hodd
  have factor_ge_three (a b : ℕ) (e : a * b = m) (hb : b < m) (ha : Odd a) : 3 ≤ a := by
    have h1 : a ≠ 1 := by
      intro h
      simp [h] at e
      omega
    obtain ⟨t, ht⟩ := ha
    omega
  have hp3 := factor_ge_three p q hpq hq hpo
  have hq3 := factor_ge_three q p (by rwa [mul_comm]) hp hqo
  by_cases he : p = q
  · subst q
    have hp5 : 5 ≤ p := by
      have hpne : p ≠ 3 := by
        rintro rfl
        exact hm9 (by simpa using hpq.symm)
      obtain ⟨t, ht⟩ := hpo
      omega
    have hlarge := Nat.mul_le_mul_left p hp5
    rw [← hpq]
    exact dvd_trans ⟨2, by ring⟩
      (mul_dvd_factorial_of_ne (by omega : 0 < p) (by omega : 0 < 2 * p) (by omega)
        (by omega) (by omega))
  · have hpM := Nat.mul_le_mul_left p hq3
    have hqM := Nat.mul_le_mul_right q hp3
    rw [← hpq]
    exact mul_dvd_factorial_of_ne (by omega) (by omega) he (by omega) (by omega)

/-- For any finite type `α`, subset `S : Finset α`, and `g : α → ℤ`,
`S.card! * (Fintype.card α - S.card)!` divides `∑ σ : Equiv.Perm α, ∏ i ∈ S, g (σ i)`. -/
private lemma card_fact_mul_dvd_sum_perm_prod {m : ℕ} (S : Finset (Fin m)) (g : Fin m → ℤ) :
    ((S.card.factorial * (m - S.card).factorial : ℕ) : ℤ) ∣
      ∑ σ : Equiv.Perm (Fin m), ∏ i ∈ S, g (σ i) := by
  -- Fiber `σ` by its image `T = S.image σ` in `Finset.univ.powersetCard S.card`!
  have hmem : ∀ σ : Equiv.Perm (Fin m), S.image σ ∈ Finset.univ.powersetCard S.card := by
    intro σ
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, Finset.card_image_of_injective S σ.injective⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin m) => S.image σ)
    (fun σ _ => hmem σ)]
  refine Finset.dvd_sum (fun T hT => ?_)
  rw [Finset.mem_powersetCard] at hT
  -- On the fiber `S.image σ = T`, `∏ i ∈ S, g (σ i) = ∏ j ∈ T, g j` is constant!
  have hconst : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => S.image σ = T),
      ∏ i ∈ S, g (σ i) = ∏ j ∈ T, g j := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [← hσ.2, Finset.prod_image (fun x _ y _ h => σ.injective h)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  -- Show the fiber has cardinality `S.card! * (m - S.card)!`!
  suffices hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => S.image σ = T)).card =
      S.card.factorial * (m - S.card).factorial by
    rw [hcard]; exact dvd_mul_right _ _
  -- Explicit bijection `{σ : Equiv.Perm (Fin m) // S.image σ = T} ≃ ({x // x ∈ S} ≃ {y // y ∈ T}) × ({x // x ∉ S} ≃ {y // y ∉ T})`!
  let e : {σ : Equiv.Perm (Fin m) // S.image σ = T} ≃
      ({x : Fin m // x ∈ S} ≃ {y : Fin m // y ∈ T}) ×
      ({x : Fin m // x ∉ S} ≃ {y : Fin m // y ∉ T}) :=
    { toFun := fun ⟨σ, hσ⟩ =>
        ( { toFun := fun x => ⟨σ x.1, hσ ▸ Finset.mem_image_of_mem σ x.2⟩
            invFun := fun y => ⟨σ.symm y.1, by
              have hy : y.1 ∈ S.image σ := hσ.symm ▸ y.2
              obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
              have : σ.symm y.1 = x := by rw [← hxy, Equiv.symm_apply_apply]
              rwa [this]⟩
            left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
            right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) },
          { toFun := fun x => ⟨σ x.1, by
              intro hy
              have hy' : σ x.1 ∈ S.image σ := hσ.symm ▸ hy
              obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hy'
              exact x.2 (σ.injective hzx ▸ hz)⟩
            invFun := fun y => ⟨σ.symm y.1, by
              intro hx
              have : y.1 ∈ S.image σ := by
                rw [Finset.mem_image]
                exact ⟨σ.symm y.1, hx, Equiv.apply_symm_apply σ y.1⟩
              exact y.2 (hσ ▸ this)⟩
            left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply σ x.1)
            right_inv := fun y => Subtype.ext (Equiv.apply_symm_apply σ y.1) } )
      invFun := fun ⟨e1, e2⟩ =>
        ⟨ (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T))), by
          ext y
          simp only [Finset.mem_image, Equiv.trans_apply]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have h1 : (Equiv.sumCompl (· ∈ S)).symm x = Sum.inl ⟨x, hx⟩ := by
              simp [Equiv.sumCompl_symm_apply_of_pos hx]
            rw [h1]
            simp
          · intro hy
            refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
            have h1 : (Equiv.sumCompl (· ∈ S)).symm (e1.symm ⟨y, hy⟩).1 = Sum.inl (e1.symm ⟨y, hy⟩) := by
              simp [Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]
            rw [h1]
            simp ⟩
      left_inv := by
        rintro ⟨σ, hσ⟩
        apply Subtype.ext
        ext x
        simp only [Equiv.trans_apply]
        by_cases hx : x ∈ S
        · rw [Equiv.sumCompl_symm_apply_of_pos hx]; simp
        · rw [Equiv.sumCompl_symm_apply_of_neg hx]; simp
      right_inv := by
        rintro ⟨e1, e2⟩
        apply Prod.ext
        · ext x
          simp
        · ext x
          simp }
  have h1 : (Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => S.image σ = T)).card =
      Fintype.card {σ : Equiv.Perm (Fin m) // S.image σ = T} :=
    (Fintype.card_subtype _).symm
  rw [h1, Fintype.card_congr e, Fintype.card_prod]
  have hSc : Fintype.card {x : Fin m // x ∈ S} = S.card := Fintype.card_coe S
  have hTc : Fintype.card {y : Fin m // y ∈ T} = S.card := by rw [Fintype.card_coe, hT.2]
  have hSnc : Fintype.card {x : Fin m // x ∉ S} = m - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hTnc : Fintype.card {y : Fin m // y ∉ T} = m - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hT.2]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (hSc.trans hTc.symm)),
    Fintype.card_equiv (Fintype.equivOfCardEq (hSnc.trans hTnc.symm)), hSc, hSnc]

private lemma prove_a346934 :
    ∀ n : ℕ, 1 ≤ n → ¬ Nat.Prime (2 * n + 1) →
      ((2 * n + 1 : ℕ) : ℤ) ∣ permanent (diffMatrix n) := by
  intro n hn hnotp
  -- Expand `∏ i, (f i - g (σ i)) = ∑ S, (∏ i ∈ Sᶜ, f i) * (-1)^|S| * (∏ i ∈ S, g (σ i))`!
  let f : Fin (2 * n) → ℤ := fun i => ((i.val + 1 : ℕ) : ℤ)
  have hexp : permanent (diffMatrix n) =
      ∑ S : Finset (Fin (2 * n)),
        ((-1 : ℤ) ^ S.card * ∏ i ∈ Sᶜ, f i) *
        (∑ σ : Equiv.Perm (Fin (2 * n)), ∏ i ∈ S, f (σ i)) := by
    dsimp [permanent, diffMatrix]
    change ∑ σ : Equiv.Perm (Fin (2 * n)), ∏ i : Fin (2 * n), (f i - f (σ i)) = _
    simp_rw [Finset.prod_sub, Finset.powerset_univ, ← Finset.compl_eq_univ_sdiff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [← Finset.mul_sum]
  rw [hexp]
  refine Finset.dvd_sum (fun S _ => ?_)
  have hk_le : S.card ≤ 2 * n := by
    have := S.card_le_univ
    rwa [Fintype.card_fin] at this
  have h1 : (2 * n + 1) ∣ S.card.factorial * (2 * n - S.card).factorial := by
    have h := odd_composite_dvd_factorial_mul (m := 2 * n + 1) (k := S.card)
      ⟨n, rfl⟩ (by omega) hnotp (by omega)
    rw [show 2 * n + 1 - 1 = 2 * n by omega] at h
    exact h
  have h1z : ((2 * n + 1 : ℕ) : ℤ) ∣ ((S.card.factorial * (2 * n - S.card).factorial : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.mpr h1
  have h2z := card_fact_mul_dvd_sum_perm_prod S f
  exact dvd_mul_of_dvd_right (dvd_trans h1z h2z) _

end OMA.P_oeis_a346934

theorem OMA.solution : type_of% @OMA.S_oeis_a346934.main :=
  OMA.P_oeis_a346934.prove_a346934
