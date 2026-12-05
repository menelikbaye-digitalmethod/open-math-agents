import OMAStatements.S_mo_311217

/-!
# Proof of MathOverflow 311217

For `n, m : ℕ` with `m ≤ n`, the random subset `successSet m σ` takes each
`m`-element subset `S ⊆ Fin n` equally often (`c > 0` times, via right
multiplication by a permutation sending `belowM` to `S`). Conditioning on
`r = (S ∩ A).card` factors the expectation of `f (S ∩ A) * g (S ∩ B)` over
`U ∈ powersetCard r A` and `T ∈ powersetCard (m - r) (Aᶜ)`. By double counting
single-element extensions on `powersetCard`, the conditional average of `f` is
monotone increasing in `r` and that of `T ↦ g (T ∩ B)` is monotone increasing
in `m - r` (hence antitone in `r`), so weighted Chebyshev's sum inequality
gives the negative association inequality.
-/

namespace OMA.Mo311217Proof

open OMA.S_mo_311217 Finset

private def belowM (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.val < m

private lemma card_belowM {n m : ℕ} (hm : m ≤ n) : (belowM n m).card = m := by
  have hEq : belowM n m = Finset.univ.map (Fin.castLEEmb hm) := by
    ext j
    simp only [belowM, mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro hj
      exact ⟨⟨j.val, hj⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact x.isLt
  rw [hEq, card_map, card_univ, Fintype.card_fin]

private lemma successSet_mem_powersetCard {n m : ℕ} (hm : m ≤ n) (σ : Equiv.Perm (Fin n)) :
    successSet m σ ∈ powersetCard m (Finset.univ : Finset (Fin n)) := by
  have hEq : successSet m σ = (belowM n m).map σ.symm.toEmbedding := by
    ext i
    simp only [successSet, belowM, mem_filter, mem_univ, true_and, mem_map,
      Equiv.coe_toEmbedding]
    constructor
    · intro hi
      exact ⟨σ i, hi, σ.symm_apply_apply i⟩
    · rintro ⟨j, hj, rfl⟩
      simpa using hj
  rw [mem_powersetCard, hEq, card_map, card_belowM hm]
  exact ⟨subset_univ _, rfl⟩

private lemma exists_perm_map_belowM {n m : ℕ} (hm : m ≤ n)
    {S : Finset (Fin n)} (hS : S.card = m) :
    ∃ τ : Equiv.Perm (Fin n), ∀ i : Fin n, i ∈ S ↔ τ i ∈ belowM n m := by
  have hSc : (Sᶜ : Finset (Fin n)).card = (belowM n m)ᶜ.card := by
    rw [card_compl, card_compl, Fintype.card_fin, hS, card_belowM hm]
  have he1 : ↥S ≃ ↥(belowM n m) := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Fintype.card_coe, hS, card_belowM hm])
  have he2 : ↥(Sᶜ : Finset (Fin n)) ≃ ↥((belowM n m)ᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_coe, Fintype.card_coe, hSc])
  let toFun : Fin n → Fin n := fun i =>
    if h : i ∈ S then (he1 ⟨i, h⟩).1 else (he2 ⟨i, mem_compl.mpr h⟩).1
  let invFun : Fin n → Fin n := fun j =>
    if h : j ∈ belowM n m then (he1.symm ⟨j, h⟩).1 else (he2.symm ⟨j, mem_compl.mpr h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    by_cases hi : i ∈ S
    · have him : (he1 ⟨i, hi⟩).1 ∈ belowM n m := (he1 ⟨i, hi⟩).2
      dsimp only [toFun, invFun]
      rw [dif_pos hi, dif_pos him]
      exact congrArg Subtype.val (he1.symm_apply_apply ⟨i, hi⟩)
    · have him : (he2 ⟨i, mem_compl.mpr hi⟩).1 ∉ belowM n m :=
        mem_compl.mp (he2 ⟨i, mem_compl.mpr hi⟩).2
      dsimp only [toFun, invFun]
      rw [dif_neg hi, dif_neg him]
      exact congrArg Subtype.val (he2.symm_apply_apply ⟨i, mem_compl.mpr hi⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro j
    by_cases hj : j ∈ belowM n m
    · have hjm : (he1.symm ⟨j, hj⟩).1 ∈ S := (he1.symm ⟨j, hj⟩).2
      dsimp only [toFun, invFun]
      rw [dif_pos hj, dif_pos hjm]
      exact congrArg Subtype.val (he1.apply_symm_apply ⟨j, hj⟩)
    · have hjm : (he2.symm ⟨j, mem_compl.mpr hj⟩).1 ∉ S :=
        mem_compl.mp (he2.symm ⟨j, mem_compl.mpr hj⟩).2
      dsimp only [toFun, invFun]
      rw [dif_neg hj, dif_neg hjm]
      exact congrArg Subtype.val (he2.apply_symm_apply ⟨j, mem_compl.mpr hj⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, fun i => ?_⟩
  change i ∈ S ↔ toFun i ∈ belowM n m
  by_cases hi : i ∈ S
  · simp [toFun, hi, (he1 ⟨i, hi⟩).2]
  · have hnot : (he2 ⟨i, mem_compl.mpr hi⟩).1 ∉ belowM n m :=
      mem_compl.mp (he2 ⟨i, mem_compl.mpr hi⟩).2
    simp [toFun, hi, hnot]

private lemma sum_perm_successSet {n m : ℕ} (hm : m ≤ n) :
    ∃ c : ℕ, 0 < c ∧
      Fintype.card (Equiv.Perm (Fin n)) = c * Nat.choose n m ∧
      ∀ H : Finset (Fin n) → ℝ,
        ∑ σ : Equiv.Perm (Fin n), H (successSet m σ) =
          (c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), H S := by
  let fib := fun S : Finset (Fin n) =>
    (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => successSet m σ = S
  let c := (fib (belowM n m)).card
  have hss : ∀ (π : Equiv.Perm (Fin n)) (i : Fin n), i ∈ successSet m π ↔ (π i).val < m :=
    fun π i => by simp [successSet]
  have hc_pos : 0 < c := by
    refine Finset.card_pos.mpr ⟨1, ?_⟩
    simp only [fib, mem_filter, mem_univ, true_and]
    ext i
    simp only [hss, Equiv.Perm.one_apply, belowM, mem_filter, mem_univ, true_and]
  have hfib_card : ∀ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), (fib S).card = c := by
    intro S hS
    rw [mem_powersetCard] at hS
    obtain ⟨τ, hτ⟩ := exists_perm_map_belowM hm hS.2
    symm
    refine Finset.card_bij (fun σ _ => σ * τ) ?_ ?_ ?_
    · intro σ hσ
      simp only [fib, mem_filter, mem_univ, true_and] at hσ ⊢
      ext i
      rw [hss, Equiv.Perm.mul_apply, ← hss σ (τ i), hσ, ← hτ i]
    · intro σ₁ _ σ₂ _ h
      exact mul_right_cancel h
    · intro σ' hσ'
      refine ⟨σ' * τ⁻¹, ?_, by simp⟩
      simp only [fib, mem_filter, mem_univ, true_and] at hσ' ⊢
      ext j
      rw [hss, Equiv.Perm.mul_apply, ← hss σ' (τ⁻¹ j), hσ', hτ (τ⁻¹ j),
        show τ (τ⁻¹ j) = j from τ.apply_symm_apply j]
  have hsum_all : ∀ H : Finset (Fin n) → ℝ,
      ∑ σ : Equiv.Perm (Fin n), H (successSet m σ) =
        (c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), H S := by
    intro H
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        successSet m σ ∈ powersetCard m (Finset.univ : Finset (Fin n)) :=
      fun σ _ => successSet_mem_powersetCard hm σ
    have hfw := Finset.sum_fiberwise_of_maps_to hmaps (fun σ => H (successSet m σ))
    rw [← hfw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hcongr : ∑ σ ∈ fib S, H (successSet m σ) = ∑ _σ ∈ fib S, H S := by
      refine Finset.sum_congr rfl fun σ hσ => ?_
      simp only [fib, mem_filter] at hσ
      rw [hσ.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hfib_card S hS]
  have hcard_eq : Fintype.card (Equiv.Perm (Fin n)) = c * Nat.choose n m := by
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        successSet m σ ∈ powersetCard m (Finset.univ : Finset (Fin n)) :=
      fun σ _ => successSet_mem_powersetCard hm σ
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ] at h
    have hconst : ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), (fib S).card =
        ∑ _S ∈ powersetCard m (Finset.univ : Finset (Fin n)), c :=
      Finset.sum_congr rfl fun S hS => hfib_card S hS
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm] at h
    exact h
  exact ⟨c, hc_pos, hcard_eq, hsum_all⟩

private lemma double_count_step {n : ℕ} (X : Finset (Fin n)) (h : Finset (Fin n) → ℝ)
    (hh : Monotone h) (r : ℕ) :
    ((X.card - r : ℕ) : ℝ) * ∑ U ∈ powersetCard r X, h U ≤
      ((r + 1 : ℕ) : ℝ) * ∑ U' ∈ powersetCard (r + 1) X, h U' := by
  have hL : ((X.card - r : ℕ) : ℝ) * ∑ U ∈ powersetCard r X, h U =
      ∑ U ∈ powersetCard r X, ∑ _a ∈ X \ U, h U := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [mem_powersetCard] at hU
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hU.1, hU.2]
  have hle : ∑ U ∈ powersetCard r X, ∑ _a ∈ X \ U, h U ≤
      ∑ U ∈ powersetCard r X, ∑ a ∈ X \ U, h (insert a U) := by
    refine Finset.sum_le_sum fun U _ => Finset.sum_le_sum fun a _ => hh (subset_insert a U)
  have hbij : ∑ U ∈ powersetCard r X, ∑ a ∈ X \ U, h (insert a U) =
      ∑ U' ∈ powersetCard (r + 1) X, ∑ _a ∈ U', h U' := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p => ⟨insert p.2 p.1, p.2⟩)
      (fun q => ⟨q.1.erase q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨U, a⟩ hp
      simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hp ⊢
      rcases hp with ⟨⟨hUX, hUc⟩, haX, haU⟩
      refine ⟨⟨insert_subset_iff.mpr ⟨haX, hUX⟩, ?_⟩, mem_insert_self a U⟩
      rw [card_insert_of_notMem haU, hUc]
    · rintro ⟨U', a⟩ hq
      simp only [mem_sigma, mem_powersetCard, mem_sdiff] at hq ⊢
      rcases hq with ⟨⟨hUX, hUc⟩, haU⟩
      refine ⟨⟨(erase_subset a U').trans hUX, ?_⟩, hUX haU, notMem_erase a U'⟩
      rw [card_erase_of_mem haU, hUc, Nat.add_sub_cancel]
    · rintro ⟨U, a⟩ hp
      simp only [mem_sigma, mem_sdiff] at hp
      ext <;> simp [erase_insert hp.2.2]
    · rintro ⟨U', a⟩ hq
      simp only [mem_sigma] at hq
      ext <;> simp [insert_erase hq.2]
    · rintro ⟨U, a⟩ _
      rfl
  have hR : ∑ U' ∈ powersetCard (r + 1) X, ∑ _a ∈ U', h U' =
      ((r + 1 : ℕ) : ℝ) * ∑ U' ∈ powersetCard (r + 1) X, h U' := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun U' hU' => ?_
    rw [mem_powersetCard] at hU'
    rw [Finset.sum_const, nsmul_eq_mul, hU'.2]
  rw [hL, ← hR]
  exact hle.trans hbij.le

private lemma avg_step {n : ℕ} (X : Finset (Fin n)) (h : Finset (Fin n) → ℝ)
    (hh : Monotone h) {r : ℕ} (hr : r + 1 ≤ X.card) :
    (∑ U ∈ powersetCard r X, h U) / (X.card.choose r : ℝ) ≤
      (∑ U' ∈ powersetCard (r + 1) X, h U') / (X.card.choose (r + 1) : ℝ) := by
  have hcr : (0 : ℝ) < X.card.choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have hcr1 : (0 : ℝ) < X.card.choose (r + 1) := by exact_mod_cast Nat.choose_pos hr
  have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hcr hcr1]
  have hdc := double_count_step X h hh r
  have hmul : (X.card.choose r : ℝ) * (((X.card - r : ℕ) : ℝ) * ∑ U ∈ powersetCard r X, h U) ≤
      (X.card.choose r : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ U' ∈ powersetCard (r + 1) X, h U') :=
    mul_le_mul_of_nonneg_left hdc (le_of_lt hcr)
  have hch : (X.card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
      (X.card.choose r : ℝ) * ((X.card - r : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq X.card r
  have hmul2 : ((r + 1 : ℕ) : ℝ) * ((∑ U ∈ powersetCard r X, h U) * (X.card.choose (r + 1) : ℝ)) ≤
      ((r + 1 : ℕ) : ℝ) * ((∑ U' ∈ powersetCard (r + 1) X, h U') * (X.card.choose r : ℝ)) := by
    calc
      ((r + 1 : ℕ) : ℝ) * ((∑ U ∈ powersetCard r X, h U) * (X.card.choose (r + 1) : ℝ))
          = ((X.card.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ)) * ∑ U ∈ powersetCard r X, h U := by
            ring
      _ = (X.card.choose r : ℝ) * (((X.card - r : ℕ) : ℝ) * ∑ U ∈ powersetCard r X, h U) := by
            rw [hch]; ring
      _ ≤ (X.card.choose r : ℝ) * (((r + 1 : ℕ) : ℝ) * ∑ U' ∈ powersetCard (r + 1) X, h U') := hmul
      _ = ((r + 1 : ℕ) : ℝ) * ((∑ U' ∈ powersetCard (r + 1) X, h U') * (X.card.choose r : ℝ)) := by
            ring
  exact le_of_mul_le_mul_left hmul2 hr1_pos

private lemma avg_mono {n : ℕ} (X : Finset (Fin n)) (h : Finset (Fin n) → ℝ)
    (hh : Monotone h) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ X.card) :
    (∑ U ∈ powersetCard r X, h U) / (X.card.choose r : ℝ) ≤
      (∑ U' ∈ powersetCard s X, h U') / (X.card.choose s : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  clear hrs
  induction d with
  | zero => simp
  | succ d ih =>
    exact (ih (by omega)).trans (avg_step X h hh (by omega))

private lemma weighted_chebyshev (I : Finset ℕ) (w μ ψ : ℕ → ℝ)
    (hw : ∀ r ∈ I, 0 ≤ w r)
    (hμ : MonotoneOn μ I)
    (hψ : AntitoneOn ψ I) :
    (∑ r ∈ I, w r) * (∑ r ∈ I, w r * μ r * ψ r) ≤
      (∑ r ∈ I, w r * μ r) * (∑ r ∈ I, w r * ψ r) := by
  have hnonneg : 0 ≤ ∑ r ∈ I, ∑ s ∈ I, w r * w s * (μ r - μ s) * (ψ s - ψ r) := by
    refine Finset.sum_nonneg fun r hr => Finset.sum_nonneg fun s hs => ?_
    have hwr : 0 ≤ w r := hw r hr
    have hws : 0 ≤ w s := hw s hs
    have hprod : 0 ≤ (μ r - μ s) * (ψ s - ψ r) := by
      rcases le_total r s with hrs | hsr
      · have h1 : μ r - μ s ≤ 0 := sub_nonpos.mpr (hμ hr hs hrs)
        have h2 : ψ s - ψ r ≤ 0 := sub_nonpos.mpr (hψ hr hs hrs)
        exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      · have h1 : 0 ≤ μ r - μ s := sub_nonneg.mpr (hμ hs hr hsr)
        have h2 : 0 ≤ ψ s - ψ r := sub_nonneg.mpr (hψ hs hr hsr)
        exact mul_nonneg h1 h2
    rw [mul_assoc]
    exact mul_nonneg (mul_nonneg hwr hws) hprod
  have hid : ∑ r ∈ I, ∑ s ∈ I, w r * w s * (μ r - μ s) * (ψ s - ψ r) =
      2 * ((∑ r ∈ I, w r * μ r) * (∑ r ∈ I, w r * ψ r) -
        (∑ r ∈ I, w r) * (∑ r ∈ I, w r * μ r * ψ r)) := by
    have hstep : ∀ r s : ℕ, w r * w s * (μ r - μ s) * (ψ s - ψ r) =
        (w r * μ r) * (w s * ψ s) + (w s * μ s) * (w r * ψ r) -
          w r * (w s * μ s * ψ s) - w s * (w r * μ r * ψ r) := fun r s => by ring
    simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  linarith

private lemma sum_powersetCard_split {n m : ℕ} (_hm : m ≤ n) {A B : Finset (Fin n)}
    (hAB : Disjoint A B) (φ ψ : Finset (Fin n) → ℝ) :
    ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), φ (S ∩ A) * ψ (S ∩ B) =
      ∑ r ∈ (Finset.range (m + 1)).filter (fun r => r ≤ A.card ∧ m - r ≤ (Aᶜ).card),
        (∑ U ∈ powersetCard r A, φ U) * (∑ T ∈ powersetCard (m - r) (Aᶜ), ψ (T ∩ B)) := by
  let I := (Finset.range (m + 1)).filter fun r => r ≤ A.card ∧ m - r ≤ (Aᶜ).card
  have hiu : ∀ S : Finset (Fin n), S ∩ A ∪ S ∩ Aᶜ = S := by
    intro S
    ext x
    simp only [mem_union, mem_inter, mem_compl]
    tauto
  have hmaps : ∀ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), (S ∩ A).card ∈ I := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hsplit : S.card = (S ∩ A).card + (S ∩ Aᶜ).card := by
      have hdisj : Disjoint (S ∩ A) (S ∩ Aᶜ) := by
        rw [disjoint_left]
        intro x hx1 hx2
        rw [mem_inter] at hx1 hx2
        exact (mem_compl.mp hx2.2) hx1.2
      rw [← card_union_of_disjoint hdisj, hiu]
    have hle_m : (S ∩ A).card ≤ m := (card_le_card inter_subset_left).trans_eq hS.2
    have hle_A : (S ∩ A).card ≤ A.card := card_le_card inter_subset_right
    have hle_Ac : m - (S ∩ A).card ≤ (Aᶜ).card := by
      have hc : (S ∩ Aᶜ).card = m - (S ∩ A).card := by omega
      rw [← hc]
      exact card_le_card inter_subset_right
    simp only [I, mem_filter, mem_range]
    exact ⟨by omega, hle_A, hle_Ac⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun S => φ (S ∩ A) * ψ (S ∩ B))]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [mem_filter, mem_range] at hr
  have hrm : r ≤ m := by omega
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun S => (S ∩ A, S ∩ Aᶜ)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard, mem_product] at hS ⊢
    rcases hS with ⟨⟨_, hSc⟩, hSAc⟩
    have hsplit : S.card = (S ∩ A).card + (S ∩ Aᶜ).card := by
      have hdisj : Disjoint (S ∩ A) (S ∩ Aᶜ) := by
        rw [disjoint_left]
        intro x hx1 hx2
        rw [mem_inter] at hx1 hx2
        exact (mem_compl.mp hx2.2) hx1.2
      rw [← card_union_of_disjoint hdisj, hiu]
    exact ⟨⟨inter_subset_right, hSAc⟩, ⟨inter_subset_right, by omega⟩⟩
  · rintro ⟨U, T⟩ hp
    simp only [mem_product, mem_powersetCard, mem_filter] at hp ⊢
    rcases hp with ⟨⟨hUA, hUc⟩, ⟨hTAc, hTc⟩⟩
    have hdisj : Disjoint U T := by
      rw [disjoint_left]
      intro x hxU hxT
      exact (mem_compl.mp (hTAc hxT)) (hUA hxU)
    have hcard : (U ∪ T).card = m := by
      rw [card_union_of_disjoint hdisj, hUc, hTc]
      omega
    have hinter : (U ∪ T) ∩ A = U := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hxU | hxT, hxA⟩
        · exact hxU
        · exact absurd hxA (mem_compl.mp (hTAc hxT))
      · intro hxU
        exact ⟨Or.inl hxU, hUA hxU⟩
    exact ⟨⟨subset_univ _, hcard⟩, by rw [hinter, hUc]⟩
  · intro S _
    exact hiu S
  · rintro ⟨U, T⟩ hp
    simp only [mem_product, mem_powersetCard] at hp
    rcases hp with ⟨⟨hUA, _⟩, ⟨hTAc, _⟩⟩
    ext x
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hxU | hxT, hxA⟩
        · exact hxU
        · exact absurd hxA (mem_compl.mp (hTAc hxT))
      · intro hxU
        exact ⟨Or.inl hxU, hUA hxU⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hxU | hxT, hxAc⟩
        · exact absurd (hUA hxU) (mem_compl.mp hxAc)
        · exact hxT
      · intro hxT
        exact ⟨Or.inr hxT, hTAc hxT⟩
  · intro S _
    congr 2
    ext x
    simp only [mem_inter, mem_compl]
    have hdisj := Finset.disjoint_left.mp hAB
    tauto

private lemma main_proof : ∀ (n k m : ℕ), k ≤ n → m ≤ n → ∀ A B : Finset (Fin n),
    (∀ i ∈ A ∪ B, i.val < k) → Disjoint A B →
    ∀ f g : Finset (Fin n) → ℝ, Monotone f → Monotone g →
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
        (∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A) * g (successSet m σ ∩ B)) ≤
      (∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A)) *
      (∑ σ : Equiv.Perm (Fin n), g (successSet m σ ∩ B)) := by
  intro n k m _hm_k hm A B _hk hAB f g hf hg
  obtain ⟨c, hc_pos, hcard_perm, hperm⟩ := sum_perm_successSet (n := n) (m := m) hm
  have hc_real_pos : (0 : ℝ) < c := by exact_mod_cast hc_pos
  have hLHS : ∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A) * g (successSet m σ ∩ B) =
      (c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A) * g (S ∩ B) :=
    hperm fun S => f (S ∩ A) * g (S ∩ B)
  have hf_sum : ∑ σ : Equiv.Perm (Fin n), f (successSet m σ ∩ A) =
      (c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A) :=
    hperm fun S => f (S ∩ A)
  have hg_sum : ∑ σ : Equiv.Perm (Fin n), g (successSet m σ ∩ B) =
      (c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), g (S ∩ B) :=
    hperm fun S => g (S ∩ B)
  have hcard_R : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (c : ℝ) * (Nat.choose n m : ℝ) := by
    exact_mod_cast hcard_perm
  rw [hcard_R, hLHS, hf_sum, hg_sum]
  have hsplit_fg := sum_powersetCard_split hm hAB f g
  have hsplit_f := sum_powersetCard_split hm hAB f (fun _ => 1)
  have hsplit_g := sum_powersetCard_split hm hAB (fun _ => 1) g
  have hsplit_1 := sum_powersetCard_split hm hAB (fun _ => 1) (fun _ => 1)
  simp only [mul_one, one_mul, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at hsplit_f hsplit_g hsplit_1
  rw [Finset.card_univ, Fintype.card_fin] at hsplit_1
  let I := (Finset.range (m + 1)).filter fun r => r ≤ A.card ∧ m - r ≤ (Aᶜ).card
  let w : ℕ → ℝ := fun r => (A.card.choose r : ℝ) * ((Aᶜ).card.choose (m - r) : ℝ)
  let μ : ℕ → ℝ := fun r => (∑ U ∈ powersetCard r A, f U) / (A.card.choose r : ℝ)
  let ψ : ℕ → ℝ := fun r => (∑ T ∈ powersetCard (m - r) (Aᶜ), g (T ∩ B)) / ((Aᶜ).card.choose (m - r) : ℝ)
  have hw_nonneg : ∀ r ∈ I, 0 ≤ w r := fun _ _ => by positivity
  have hμ_mono : MonotoneOn μ I := by
    intro r hr s hs hrs
    rw [Finset.mem_coe, mem_filter, mem_range] at hr hs
    exact avg_mono A f hf hrs hs.2.1
  have hg_inter : Monotone (fun T : Finset (Fin n) => g (T ∩ B)) :=
    fun _ _ hT => hg (Finset.inter_subset_inter hT Subset.rfl)
  have hψ_anti : AntitoneOn ψ I := by
    intro r hr s hs hrs
    rw [Finset.mem_coe, mem_filter, mem_range] at hr hs
    exact avg_mono (Aᶜ) (fun T => g (T ∩ B)) hg_inter (by omega) hr.2.2
  have hcheb := weighted_chebyshev I w μ ψ hw_nonneg hμ_mono hψ_anti
  have hw_eq : ∑ r ∈ I, w r = (Nat.choose n m : ℝ) := by
    rw [hsplit_1]
  have hwμ_eq : ∑ r ∈ I, w r * μ r =
      ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A) := by
    rw [hsplit_f]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [mem_filter, mem_range] at hr
    have hca : (A.card.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr.2.1).ne'
    dsimp only [w, μ]
    field_simp [hca]
  have hwψ_eq : ∑ r ∈ I, w r * ψ r =
      ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), g (S ∩ B) := by
    rw [hsplit_g]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [mem_filter, mem_range] at hr
    have hcb : ((Aᶜ).card.choose (m - r) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hr.2.2).ne'
    dsimp only [w, ψ]
    field_simp [hcb]
  have hwμψ_eq : ∑ r ∈ I, w r * μ r * ψ r =
      ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A) * g (S ∩ B) := by
    rw [hsplit_fg]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [mem_filter, mem_range] at hr
    have hca : (A.card.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr.2.1).ne'
    have hcb : ((Aᶜ).card.choose (m - r) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos hr.2.2).ne'
    dsimp only [w, μ, ψ]
    field_simp [hca, hcb]
  rw [hw_eq, hwμ_eq, hwψ_eq, hwμψ_eq] at hcheb
  have hc2 : (0 : ℝ) ≤ (c : ℝ) * (c : ℝ) := by positivity
  calc
    (c : ℝ) * (Nat.choose n m : ℝ) *
        ((c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A) * g (S ∩ B))
        = ((c : ℝ) * (c : ℝ)) * ((Nat.choose n m : ℝ) *
            ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A) * g (S ∩ B)) := by
          ring
    _ ≤ ((c : ℝ) * (c : ℝ)) *
          ((∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A)) *
            (∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), g (S ∩ B))) :=
        mul_le_mul_of_nonneg_left hcheb hc2
    _ = ((c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), f (S ∩ A)) *
          ((c : ℝ) * ∑ S ∈ powersetCard m (Finset.univ : Finset (Fin n)), g (S ∩ B)) := by
        ring

end OMA.Mo311217Proof

theorem OMA.solution : type_of% @OMA.S_mo_311217.main :=
  OMA.Mo311217Proof.main_proof
