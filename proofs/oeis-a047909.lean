import OMAStatements.S_oeis_a047909
import Mathlib

namespace OMA.A047909Proof

open OMA.S_oeis_a047909 Asymptotics Filter Topology
open scoped BigOperators

/-! ### 1. General multinomial counting lemma -/

/-- The number of functions `α → Fin k` with prescribed fiber cardinalities `c : Fin k → ℕ`
satisfies `card * ∏ v, (c v)! = |α|!`. -/
theorem card_fiber_eq {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (k : ℕ) (c : Fin k → ℕ), (∑ v, c v) = Fintype.card α →
      Fintype.card {f : α → Fin k // ∀ v, (Finset.univ.filter fun i => f i = v).card = c v} *
        (∏ v, (c v).factorial) = (Fintype.card α).factorial
  | 0, c, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, mul_one] at hsum ⊢
    have hEmpty : IsEmpty α := Fintype.card_eq_zero_iff.1 hsum.symm
    have hcard : Fintype.card {f : α → Fin 0 // ∀ v, (Finset.univ.filter fun i => f i = v).card = c v} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨fun a => (IsEmpty.false a).elim, fun v => Fin.elim0 v⟩, ?_⟩
      rintro ⟨f, _⟩
      ext a
      exact (IsEmpty.false a).elim
    rw [hcard, ← hsum, Nat.factorial_zero]
  | k + 1, c, hsum => by
    let T := {f : α → Fin (k + 1) // ∀ v, (Finset.univ.filter fun i => f i = v).card = c v}
    let P := (Finset.univ : Finset α).powersetCard (c (Fin.last k))
    let c' : Fin k → ℕ := fun v => c v.castSucc
    let E := Σ S : P, {g : {i : α // i ∉ S.1} → Fin k //
      ∀ v, (Finset.univ.filter fun i => g i = v).card = c' v}
    have hbij : T ≃ E :=
      { toFun := fun f =>
          let S : Finset α := Finset.univ.filter fun i => f.1 i = Fin.last k
          have hS : S ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, f.2 (Fin.last k)⟩
          ⟨⟨S, hS⟩, ⟨fun i => (f.1 i.1).castPred (by
              intro hlast
              exact i.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩)), by
            intro v
            dsimp only [c']
            have h1 := f.2 v.castSucc
            rw [← h1]
            refine Finset.card_bij (fun (i : {i : α // i ∉ S}) _ => i.1) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have : (f.1 i.1).castPred _ = v := hi
              calc f.1 i.1 = ((f.1 i.1).castPred _).castSucc := (Fin.castSucc_castPred _ _).symm
                _ = v.castSucc := by rw [this]
            · intro i₁ _ i₂ _ heq
              exact Subtype.ext heq
            · intro a ha
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
              have haS : a ∉ S := by
                intro hmem
                simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                exact Fin.castSucc_ne_last v (ha.symm.trans hmem)
              refine ⟨⟨a, haS⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              apply Fin.castSucc_injective
              rw [Fin.castSucc_castPred, ha]⟩⟩
        invFun := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ =>
          ⟨fun i => if hi : i ∈ S then Fin.last k else (g ⟨i, hi⟩).castSucc, by
            intro v
            refine Fin.lastCases ?_ ?_ v
            · have hSc : S.card = c (Fin.last k) := (Finset.mem_powersetCard.1 hS).2
              rw [← hSc]
              congr 1
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases hi : i ∈ S
              · simp [hi]
              · simp [hi, Fin.castSucc_ne_last]
            · intro u
              have hgu : (Finset.univ.filter fun i => g i = u).card = c u.castSucc := hg u
              rw [← hgu]
              refine Finset.card_bij (fun i hi => ⟨i, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                intro hmem
                simp only [hmem, ↓reduceDIte] at hi
                exact Fin.castSucc_ne_last u hi.symm⟩) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                split_ifs at hi with hmem
                · exact (Fin.castSucc_ne_last u hi.symm).elim
                · exact Fin.castSucc_injective k hi
              · intro i₁ _ i₂ _ heq
                exact congrArg Subtype.val heq
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                refine ⟨j.1, ?_, Subtype.ext rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.2, ↓reduceDIte, hj]⟩
        left_inv := fun ⟨f, hf⟩ => by
          ext i
          dsimp
          by_cases hi : f i = Fin.last k
          · have hmem : i ∈ Finset.univ.filter (fun x => f x = Fin.last k) :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
            simp [hmem, hi]
          · have hmem : i ∉ Finset.univ.filter (fun x => f x = Fin.last k) := by
              simp [hi]
            simp [hmem]
        right_inv := fun ⟨⟨S, hS⟩, ⟨g, hg⟩⟩ => by
          have hS_eq : Finset.univ.filter (fun x => (if hx : x ∈ S then Fin.last k else (g ⟨x, hx⟩).castSucc) = Fin.last k) = S := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hx : x ∈ S <;> simp [hx, Fin.castSucc_ne_last]
          have hS_sub : (⟨Finset.univ.filter (fun x => (if hx : x ∈ S then Fin.last k else (g ⟨x, hx⟩).castSucc) = Fin.last k),
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by rw [hS_eq]; exact (Finset.mem_powersetCard.1 hS).2⟩⟩ : P) = ⟨S, hS⟩ :=
            Subtype.ext hS_eq
          refine Sigma.ext hS_sub ?_
          have hheq : ∀ (S' : P) (h : S' = ⟨S, hS⟩)
              (hp : ∀ i : {x // x ∉ S'.1}, (if hx : i.1 ∈ S then Fin.last k else (g ⟨i.1, hx⟩).castSucc) ≠ Fin.last k)
              (hf' : ∀ v, (Finset.univ.filter fun i : {x // x ∉ S'.1} =>
                (if hx : i.1 ∈ S then Fin.last k else (g ⟨i.1, hx⟩).castSucc).castPred (hp i) = v).card = c' v),
              HEq (⟨fun i : {x // x ∉ S'.1} => (if hx : i.1 ∈ S then Fin.last k else (g ⟨i.1, hx⟩).castSucc).castPred (hp i), hf'⟩ :
                {g : {i : α // i ∉ S'.1} → Fin k // ∀ v, (Finset.univ.filter fun i => g i = v).card = c' v})
                (⟨g, hg⟩ : {g : {i : α // i ∉ S.1} → Fin k // ∀ v, (Finset.univ.filter fun i => g i = v).card = c' v}) := by
            rintro S' rfl hp hf'; apply heq_of_eq; apply Subtype.ext; funext ⟨i, hi⟩; simp [hi]
          exact hheq _ hS_sub _ _ }
    have hcardT : Fintype.card T = Fintype.card E := Fintype.card_congr hbij
    rw [hcardT, Fintype.card_sigma, Fin.prod_univ_castSucc, ← mul_assoc]
    rw [Finset.sum_mul]
    have hsum' : ∀ S : P, (∑ v : Fin k, c' v) = Fintype.card {i : α // i ∉ S.1} := by
      intro S
      have hSc : S.1.card = c (Fin.last k) := (Finset.mem_powersetCard.1 S.2).2
      have hcompl : Fintype.card {i : α // i ∉ S.1} = Fintype.card α - S.1.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe]
      dsimp only [c']
      rw [hcompl, hSc, ← hsum, Fin.sum_univ_castSucc]
      omega
    have hterm : ∀ S : P,
        Fintype.card {g : {i : α // i ∉ S.1} → Fin k //
          ∀ v, (Finset.univ.filter fun i => g i = v).card = c' v} * (∏ v : Fin k, (c v.castSucc).factorial) =
          (Fintype.card α - c (Fin.last k)).factorial := by
      intro S
      have hSc : S.1.card = c (Fin.last k) := (Finset.mem_powersetCard.1 S.2).2
      have hcompl : Fintype.card {i : α // i ∉ S.1} = Fintype.card α - c (Fin.last k) := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, hSc]
      have ih := card_fiber_eq k c' (hsum' S)
      dsimp only [c'] at ih
      rwa [hcompl] at ih
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, smul_eq_mul, mul_assoc]
    have hle : c (Fin.last k) ≤ Fintype.card α := by
      rw [← hsum, Fin.sum_univ_castSucc]; omega
    have hch := Nat.choose_mul_factorial_mul_factorial hle
    calc (Fintype.card α).choose (c (Fin.last k)) *
          ((Fintype.card α - c (Fin.last k)).factorial * (c (Fin.last k)).factorial)
        = (Fintype.card α).choose (c (Fin.last k)) *
            (c (Fin.last k)).factorial * (Fintype.card α - c (Fin.last k)).factorial := by ring
      _ = (Fintype.card α).factorial := hch

/-! ### 2. Stirling asymptotic helpers -/

theorem tendsto_stirlingSeq_mul (c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => Stirling.stirlingSeq (c * n)) atTop (𝓝 (Real.sqrt Real.pi)) :=
  Stirling.tendsto_stirlingSeq_sqrt_pi.comp
    (tendsto_id.const_mul_atTop' (by positivity : (0 : ℕ) < c) |>.mono_left le_rfl |> fun _ =>
      Filter.tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn => by nlinarith⟩)

theorem factorial_eq_stirling (m : ℕ) (hm : 0 < m) :
    (m.factorial : ℝ) =
      Stirling.stirlingSeq m * Real.sqrt (2 * m) * ((m : ℝ) / Real.exp 1) ^ m := by
  unfold Stirling.stirlingSeq
  have h1 : Real.sqrt (2 * (m : ℝ)) ≠ 0 := by positivity
  have h2 : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  field_simp

/-! ### 3. Conjunct 1: Column asymptotics (`k > 1` fixed, `n → ∞`) -/

/-- Balanced sequences of length `n * k` with `n` copies of each symbol in `Fin k`. -/
abbrev Balanced (n k : ℕ) :=
  {f : Fin (n * k) → Fin k // ∀ v : Fin k, (Finset.univ.filter fun i => f i = v).card = n}

theorem card_balanced (n k : ℕ) :
    Fintype.card (Balanced n k) * (n.factorial ^ k) = (n * k).factorial := by
  have h := card_fiber_eq (α := Fin (n * k)) k (fun _ => n) (by simp [mul_comm])
  simpa [Finset.prod_const, Finset.card_univ] using h

theorem descFactorial_ratio_le (k n : ℕ) (hk : 2 ≤ k) :
    ∀ m ≤ n, (((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ m ≤
      ((k * n).descFactorial m : ℝ) * ((k - 1 : ℕ) : ℝ) ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := descFactorial_ratio_le k n hk m (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast
    have hstep : (((k - 1) * n - m : ℕ) : ℝ) * (k : ℝ) ≤
        ((k * n - m : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hnat : ((k - 1) * n - m) * k ≤ (k * n - m) * (k - 1) := by
        have hk1 : 1 ≤ k - 1 := by omega
        have h1 : m ≤ (k - 1) * n := by nlinarith
        have h2 : m ≤ k * n := by nlinarith
        have h3 : 1 ≤ k := by omega
        zify [h1, h2, h3]
        nlinarith
      exact_mod_cast hnat
    have hnn1 : 0 ≤ (((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ m := by positivity
    have hnn2 : 0 ≤ ((k * n - m : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ) := by positivity
    calc (((k - 1) * n - m : ℕ) : ℝ) * (((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ (m + 1)
        = ((((k - 1) * n).descFactorial m : ℝ) * (k : ℝ) ^ m) * ((((k - 1) * n - m : ℕ) : ℝ) * (k : ℝ)) := by ring
      _ ≤ (((k * n).descFactorial m : ℝ) * ((k - 1 : ℕ) : ℝ) ^ m) * (((k * n - m : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = ((k * n - m : ℕ) : ℝ) * ((k * n).descFactorial m : ℝ) * ((k - 1 : ℕ) : ℝ) ^ (m + 1) := by ring

theorem card_balanced_missing_block (n k : ℕ) (hk : 2 ≤ k) (v : Fin k) :
    (Fintype.card {f : Balanced n k //
      ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} : ℝ) ≤
      (Fintype.card (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
  let block : Finset (Fin (n * k)) :=
    Finset.univ.filter fun i => v.val * n ≤ i.val ∧ i.val < (v.val + 1) * n
  have hblock_card : block.card = n := by
    refine Finset.card_eq_of_bijective
      (fun j (hj : j < n) => ⟨v.val * n + j, by
        have hv : v.val + 1 ≤ k := v.2
        have h1 : (v.val + 1) * n ≤ k * n := Nat.mul_le_mul_right n hv
        have h2 : (v.val + 1) * n = v.val * n + n := by ring
        have h3 : k * n = n * k := mul_comm k n
        omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hmul : (v.val + 1) * n = v.val * n + n := by ring
      exact ⟨i.val - v.val * n, by omega, Fin.ext (by dsimp; omega)⟩
    · intro j hj
      simp only [block, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmul : (v.val + 1) * n = v.val * n + n := by ring
      omega
    · intro j₁ j₂ _ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
  have hcompl_card : blockᶜ.card = (k - 1) * n := by
    rw [Finset.card_compl, Fintype.card_fin, hblock_card]
    have : 1 ≤ k := by omega
    calc n * k - n = k * n - 1 * n := by ring
      _ = (k - 1) * n := (Nat.sub_mul k 1 n).symm
  -- Bijection between missing-block balanced functions and (S ⊆ blockᶜ of size n, rest : Sᶜ → Fin (k-1))
  let P := blockᶜ.powersetCard n
  let e_v : {u : Fin k // u ≠ v} ≃ Fin (k - 1) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])
  let E := Σ S : P, {g : {i : Fin (n * k) // i ∉ S.1} → Fin (k - 1) //
    ∀ u : Fin (k - 1), (Finset.univ.filter fun i => g i = u).card = n}
  have hcard_le : Fintype.card {f : Balanced n k //
      ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} ≤
      Fintype.card E := by
    refine Fintype.card_le_of_injective
      (fun f =>
        let S : Finset (Fin (n * k)) := Finset.univ.filter fun i => f.1.1 i = v
        have hSsub : S ⊆ blockᶜ := by
          intro i hi
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_compl, block, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro h1 h2
          exact f.2 i h1 h2 hi
        have hS : S ∈ P := Finset.mem_powersetCard.2 ⟨hSsub, f.1.2 v⟩
        ⟨⟨S, hS⟩, ⟨fun i => e_v ⟨f.1.1 i.1, fun h => i.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩, by
          intro u
          obtain ⟨⟨w, hw⟩, rfl⟩ := e_v.surjective u
          refine Eq.trans ?_ (f.1.2 w)
          refine Finset.card_bij (fun (i : {i : Fin (n * k) // i ∉ S}) _ => i.1) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have := e_v.injective hi
            exact congrArg Subtype.val this
          · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            have haS : a ∉ S := by
              simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [ha]; exact hw
            refine ⟨⟨a, haS⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            congr 1; exact Subtype.ext ha⟩⟩) ?_
    rintro ⟨⟨f₁, hf₁⟩, h1⟩ ⟨⟨f₂, hf₂⟩, h2⟩ heq
    have hS : (Finset.univ.filter fun i => f₁ i = v) = (Finset.univ.filter fun i => f₂ i = v) :=
      congrArg (fun x => x.1.1) heq
    apply Subtype.ext; apply Subtype.ext; funext i
    by_cases hi : f₁ i = v
    · have : i ∈ Finset.univ.filter (fun i => f₂ i = v) := by
        rw [← hS]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact hi.trans this.symm
    · have hi1 : i ∉ Finset.univ.filter (fun i => f₁ i = v) := by simp [hi]
      have hi2 : i ∉ Finset.univ.filter (fun i => f₂ i = v) := by rwa [← hS]
      have hfeq : e_v ⟨f₁ i, hi⟩ = e_v ⟨f₂ i, fun h => hi2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)⟩ := by
        have hsigma : ∀ (x₁ x₂ : E), x₁ = x₂ →
            ∀ (h₁ : i ∉ x₁.1.1) (h₂ : i ∉ x₂.1.1), x₁.2.1 ⟨i, h₁⟩ = x₂.2.1 ⟨i, h₂⟩ := by
          rintro x _ rfl _ _; rfl
        exact hsigma _ _ heq hi1 hi2
      exact congrArg Subtype.val (e_v.injective hfeq)
  -- Compute Fintype.card E * n!^k
  have hE_mul : Fintype.card E * (n.factorial ^ k) =
      ((k - 1) * n).descFactorial n * ((k - 1) * n).factorial := by
    rw [Fintype.card_sigma]
    have hpow : n.factorial ^ k = n.factorial ^ (k - 1) * n.factorial := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow, ← mul_assoc, Finset.sum_mul]
    have hterm : ∀ S : P,
        Fintype.card {g : {i : Fin (n * k) // i ∉ S.1} → Fin (k - 1) //
          ∀ u : Fin (k - 1), (Finset.univ.filter fun i => g i = u).card = n} * n.factorial ^ (k - 1) =
          ((k - 1) * n).factorial := by
      intro S
      have hSc : S.1.card = n := (Finset.mem_powersetCard.1 S.2).2
      have hcardS : Fintype.card {i : Fin (n * k) // i ∉ S.1} = (k - 1) * n := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hSc]
        calc n * k - n = k * n - 1 * n := by ring
          _ = (k - 1) * n := (Nat.sub_mul k 1 n).symm
      have hf := card_fiber_eq (α := {i : Fin (n * k) // i ∉ S.1}) (k - 1) (fun _ => n)
        (by simp [hcardS])
      simpa [Finset.prod_const, Finset.card_univ, hcardS] using hf
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      hcompl_card, smul_eq_mul]
    calc ((k - 1) * n).choose n * ((k - 1) * n).factorial * n.factorial
        = (((k - 1) * n).choose n * n.factorial) * ((k - 1) * n).factorial := by ring
      _ = ((k - 1) * n).descFactorial n * ((k - 1) * n).factorial := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
  have hB_mul : Fintype.card (Balanced n k) * (n.factorial ^ k) =
      (k * n).descFactorial n * ((k - 1) * n).factorial := by
    rw [card_balanced, mul_comm n k]
    have h1 : k * n - n = (k - 1) * n := by
      calc k * n - n = k * n - 1 * n := by ring
        _ = (k - 1) * n := (Nat.sub_mul k 1 n).symm
    rw [← h1]
    have hch := Nat.choose_mul_factorial_mul_factorial (show n ≤ k * n by nlinarith)
    rw [mul_comm ((k * n).choose n) n.factorial, ← Nat.descFactorial_eq_factorial_mul_choose] at hch
    exact hch.symm
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) ^ k := by positivity
  have hfac2_pos : (0 : ℝ) < (((k - 1) * n).factorial : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hle_R : (Fintype.card {f : Balanced n k //
      ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} : ℝ) ≤
      (Fintype.card E : ℝ) := by exact_mod_cast hcard_le
  have hE_R : (Fintype.card E : ℝ) * (n.factorial : ℝ) ^ k =
      (((k - 1) * n).descFactorial n : ℝ) * (((k - 1) * n).factorial : ℝ) := by exact_mod_cast hE_mul
  have hB_R : (Fintype.card (Balanced n k) : ℝ) * (n.factorial : ℝ) ^ k =
      ((k * n).descFactorial n : ℝ) * (((k - 1) * n).factorial : ℝ) := by exact_mod_cast hB_mul
  have hdesc := descFactorial_ratio_le k n hk n le_rfl
  rw [div_pow]
  have hgoal : (Fintype.card E : ℝ) ≤ (Fintype.card (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) ^ n / (k : ℝ) ^ n) := by
    rw [← mul_div_assoc, le_div_iff₀ hk_pos]
    have : ((Fintype.card E : ℝ) * (k : ℝ) ^ n) * (n.factorial : ℝ) ^ k ≤
        ((Fintype.card (Balanced n k) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ n) * (n.factorial : ℝ) ^ k := by
      calc ((Fintype.card E : ℝ) * (k : ℝ) ^ n) * (n.factorial : ℝ) ^ k
          = ((Fintype.card E : ℝ) * (n.factorial : ℝ) ^ k) * (k : ℝ) ^ n := by ring
        _ = ((((k - 1) * n).descFactorial n : ℝ) * (k : ℝ) ^ n) * (((k - 1) * n).factorial : ℝ) := by rw [hE_R]; ring
        _ ≤ (((k * n).descFactorial n : ℝ) * ((k - 1 : ℕ) : ℝ) ^ n) * (((k - 1) * n).factorial : ℝ) :=
            mul_le_mul_of_nonneg_right hdesc (by positivity)
        _ = ((Fintype.card (Balanced n k) : ℝ) * (n.factorial : ℝ) ^ k) * ((k - 1 : ℕ) : ℝ) ^ n := by rw [hB_R]; ring
        _ = ((Fintype.card (Balanced n k) : ℝ) * ((k - 1 : ℕ) : ℝ) ^ n) * (n.factorial : ℝ) ^ k := by ring
    exact le_of_mul_le_mul_right this hfact_pos
  linarith

theorem h_le_balanced (n k : ℕ) : h n k ≤ Fintype.card (Balanced n k) := by
  unfold h
  rw [Nat.card_eq_fintype_card]
  refine Fintype.card_le_of_injective (fun f => ⟨f.1, f.2.1⟩) ?_
  rintro ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩ hab
  exact Subtype.ext (congrArg (fun x : Balanced n k => x.1) hab)

theorem balanced_sub_h_le (n k : ℕ) (hk : 2 ≤ k) :
    (Fintype.card (Balanced n k) : ℝ) - (h n k : ℝ) ≤
      (k : ℝ) * (Fintype.card (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
  -- Every balanced f not counted by h has some v missing from block v
  let Good : Finset (Balanced n k) := Finset.univ.filter fun f =>
    ∃ g : Fin k → Fin (n * k), StrictMono g ∧ ∀ j, f.1 (g j) = j
  have hGood_card : Good.card = h n k := by
    unfold h
    rw [Nat.card_eq_fintype_card]
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨f, hf⟩, hg⟩ => ⟨f, hf, (Finset.mem_filter.1 hg).2⟩
        invFun := fun ⟨f, hf, hg⟩ => ⟨⟨f, hf⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  let Bad (v : Fin k) : Finset (Balanced n k) := Finset.univ.filter fun f =>
    ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v
  have hsub : Goodᶜ ⊆ Finset.univ.biUnion Bad := by
    intro f hf
    simp only [Finset.mem_compl, Good, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    rw [Finset.mem_biUnion]
    by_contra hall
    push Not at hall
    have hex : ∀ v : Fin k, ∃ i : Fin (n * k), v.val * n ≤ i.val ∧ i.val < (v.val + 1) * n ∧ f.1 i = v := by
      intro v
      have hv := hall v (Finset.mem_univ v)
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hv
      rcases hv with ⟨i, h1, h2, h3⟩
      exact ⟨i, h1, h2, h3⟩
    choose g hg1 hg2 hg3 using hex
    refine hf ⟨g, ?_, hg3⟩
    intro u w huw
    have h1 := hg2 u
    have h2 := hg1 w
    have h3 : (u.val + 1) * n ≤ w.val * n := Nat.mul_le_mul_right n huw
    exact Fin.lt_def.2 (by omega)
  have hcompl : (Fintype.card (Balanced n k) : ℝ) - (h n k : ℝ) = (Goodᶜ.card : ℝ) := by
    rw [Finset.card_compl, hGood_card, Nat.cast_sub (h_le_balanced n k)]
  rw [hcompl]
  have h1 : (Goodᶜ.card : ℝ) ≤ ∑ v : Fin k, ((Bad v).card : ℝ) := by
    have hnat : Goodᶜ.card ≤ ∑ v : Fin k, (Bad v).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have h2 : ∀ v : Fin k, ((Bad v).card : ℝ) ≤
      (Fintype.card (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
    intro v
    have hcard : (Bad v).card = Fintype.card {f : Balanced n k //
        ∀ i : Fin (n * k), v.val * n ≤ i.val → i.val < (v.val + 1) * n → f.1 i ≠ v} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun f => by simp [Bad])
    rw [hcard]
    exact card_balanced_missing_block n k hk v
  calc (Goodᶜ.card : ℝ) ≤ ∑ v : Fin k, ((Bad v).card : ℝ) := h1
    _ ≤ ∑ _v : Fin k, (Fintype.card (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n :=
        Finset.sum_le_sum fun v _ => h2 v
    _ = (k : ℝ) * (Fintype.card (Balanced n k) : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n := by
        simp [Finset.sum_const, mul_assoc]

theorem conjunct1 (k : ℕ) (hk : 1 < k) :
    IsEquivalent atTop (fun n : ℕ => (h n k : ℝ))
      (fun n : ℕ => (k : ℝ) ^ ((k * n : ℝ) + 1 / 2) / (2 * Real.pi * n) ^ (((k : ℝ) - 1) / 2)) := by
  have hk2 : 2 ≤ k := hk
  have hk_pos : (0 : ℝ) < k := by positivity
  rw [isEquivalent_iff_tendsto_one]
  · -- Show (h n k / M n k) → 1 and (M n k / asymp n) → 1
    let M : ℕ → ℝ := fun n => (Fintype.card (Balanced n k) : ℝ)
    let G : ℕ → ℝ := fun n => (k : ℝ) ^ ((k * n : ℝ) + 1 / 2) / (2 * Real.pi * n) ^ (((k : ℝ) - 1) / 2)
    have hM_pos : ∀ n : ℕ, 0 < M n := by
      intro n
      have hprod : M n * (n.factorial : ℝ) ^ k = ((n * k).factorial : ℝ) := by
        dsimp only [M]; exact_mod_cast card_balanced n k
      have h1 : (0 : ℝ) < ((n * k).factorial : ℝ) := by positivity
      have h2 : (0 : ℝ) < (n.factorial : ℝ) ^ k := by positivity
      nlinarith
    have hRatio1 : Tendsto (fun n => (h n k : ℝ) / M n) atTop (𝓝 1) := by
      have hlow : Tendsto (fun n : ℕ => 1 - (k : ℝ) * (((k - 1 : ℕ) : ℝ) / k) ^ n) atTop (𝓝 1) := by
        have hlt : (((k - 1 : ℕ) : ℝ) / k) < 1 := by
          rw [div_lt_one hk_pos]; exact_mod_cast (by omega : k - 1 < k)
        have hnn : 0 ≤ (((k - 1 : ℕ) : ℝ) / k) := by positivity
        have hpow : Tendsto (fun n : ℕ => (((k - 1 : ℕ) : ℝ) / k) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt
        simpa using (tendsto_const_nhds.sub (hpow.const_mul (k : ℝ)))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
      · intro n
        have hsub := balanced_sub_h_le n k hk2
        have hMp := hM_pos n
        rw [le_div_iff₀ hMp]
        dsimp only [M] at hMp ⊢
        linarith
      · intro n
        rw [div_le_one (hM_pos n)]
        dsimp only [M]
        exact_mod_cast h_le_balanced n k
    have hRatio2 : Tendsto (fun n => M n / G n) atTop (𝓝 1) := by
      have hEq : ∀ᶠ n : ℕ in atTop,
          M n / G n = (Stirling.stirlingSeq (k * n) / (Stirling.stirlingSeq n) ^ k) *
            (Real.sqrt Real.pi) ^ (k - 1) := by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := by positivity
        have hM_eq : M n = ((k * n).factorial : ℝ) / (n.factorial : ℝ) ^ k := by
          have hcb : M n * (n.factorial : ℝ) ^ k = ((k * n).factorial : ℝ) := by
            dsimp only [M]; rw [mul_comm k n]; exact_mod_cast card_balanced n k
          exact eq_div_of_mul_eq (by positivity) hcb
        rw [hM_eq, factorial_eq_stirling (k * n) (by nlinarith), factorial_eq_stirling n hn]
        dsimp only [G]
        have hkn_cast : ((k * n : ℕ) : ℝ) = (k : ℝ) * (n : ℝ) := by push_cast; ring
        have hpow_k : (k : ℝ) ^ ((k * n : ℝ) + 1 / 2) = (k : ℝ) ^ (k * n) * Real.sqrt k := by
          rw [Real.rpow_add hk_pos, Real.sqrt_eq_rpow, ← Nat.cast_mul, Real.rpow_natCast]
        have hpow_2pn : (2 * Real.pi * (n : ℝ)) ^ (((k : ℝ) - 1) / 2) =
            (Real.sqrt (2 * n)) ^ (k - 1) * (Real.sqrt Real.pi) ^ (k - 1) := by
          have h1 : (((k : ℝ) - 1) / 2) = (1 / 2 : ℝ) * ((k - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
          rw [h1, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow, Real.rpow_natCast]
          rw [show 2 * Real.pi * (n : ℝ) = (2 * (n : ℝ)) * Real.pi by ring,
            Real.sqrt_mul (by positivity), mul_pow]
        have hsqrt_kn : Real.sqrt (2 * ((k * n : ℕ) : ℝ)) = Real.sqrt k * Real.sqrt (2 * (n : ℝ)) := by
          rw [hkn_cast, show 2 * ((k : ℝ) * (n : ℝ)) = (k : ℝ) * (2 * (n : ℝ)) by ring,
            Real.sqrt_mul (by positivity)]
        have hsqrt_pow : (Real.sqrt (2 * (n : ℝ))) ^ k =
            Real.sqrt (2 * (n : ℝ)) * (Real.sqrt (2 * (n : ℝ))) ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have hdiv_pow : (((k * n : ℕ) : ℝ) / Real.exp 1) ^ (k * n) =
            (k : ℝ) ^ (k * n) * (((n : ℝ) / Real.exp 1) ^ n) ^ k := by
          rw [hkn_cast, mul_div_assoc, mul_pow, ← pow_mul, mul_comm n k]
        rw [hpow_k, hpow_2pn, hsqrt_kn, mul_pow, mul_pow, hsqrt_pow, hdiv_pow]
        have hne1 : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
        have hne2 : Real.sqrt (k : ℝ) ≠ 0 := by positivity
        have hne3 : (k : ℝ) ^ (k * n) ≠ 0 := by positivity
        have hne4 : (((n : ℝ) / Real.exp 1) ^ n) ^ k ≠ 0 := by positivity
        have hne5 : (Real.sqrt (2 * (n : ℝ))) ^ (k - 1) ≠ 0 := by positivity
        have hne6 : (Real.sqrt Real.pi) ^ (k - 1) ≠ 0 := by positivity
        field_simp
      have hLim : Tendsto (fun n : ℕ =>
          (Stirling.stirlingSeq (k * n) / (Stirling.stirlingSeq n) ^ k) *
            (Real.sqrt Real.pi) ^ (k - 1)) atTop (𝓝 1) := by
        have h1 := tendsto_stirlingSeq_mul k (by omega)
        have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi.pow k
        have hsq_pos : (0 : ℝ) < Real.sqrt Real.pi := by positivity
        have h3 := (h1.div h2 (by positivity)).mul_const ((Real.sqrt Real.pi) ^ (k - 1))
        have hval : (Real.sqrt Real.pi / (Real.sqrt Real.pi) ^ k) * (Real.sqrt Real.pi) ^ (k - 1) = 1 := by
          have hk1 : (Real.sqrt Real.pi) ^ k = Real.sqrt Real.pi * (Real.sqrt Real.pi) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [hk1]
          have hne1 : Real.sqrt Real.pi ≠ 0 := ne_of_gt hsq_pos
          have hne2 : (Real.sqrt Real.pi) ^ (k - 1) ≠ 0 := pow_ne_zero _ hne1
          field_simp
        rwa [hval] at h3
      exact hLim.congr' (hEq.mono fun _ hx => hx.symm)
    have hProd : Tendsto (fun n => ((h n k : ℝ) / M n) * (M n / G n)) atTop (𝓝 (1 * 1)) :=
      hRatio1.mul hRatio2
    rw [one_mul] at hProd
    refine hProd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hMp : M n ≠ 0 := ne_of_gt (hM_pos n)
    simp only [Pi.div_apply]
    exact div_mul_div_cancel₀ hMp
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    positivity

/-! ### 4. Exact Inclusion-Exclusion formula for `h(n, k)` -/

theorem sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (s : Finset α) :
    ∑ A ∈ s.powerset, (-1 : ℝ) ^ A.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image (by
        intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => ha (Finset.mem_powerset.1 ht₁ h)
        have h2 : a ∉ t₂ := fun h => ha (Finset.mem_powerset.1 ht₂ h)
        ext x
        by_cases hx : x = a
        · subst hx; simp [h1, h2]
        · have := Finset.ext_iff.1 heq x
          simpa [hx] using this)]
      have hcard : ∀ t ∈ s.powerset, (-1 : ℝ) ^ (insert a t).card = -((-1 : ℝ) ^ t.card) := by
        intro t ht
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.1 ht h)
        rw [Finset.card_insert_of_notMem hat, pow_succ]; ring
      rw [Finset.sum_congr rfl hcard, Finset.sum_neg_distrib, add_neg_cancel,
        if_neg (Finset.insert_ne_empty a s)]
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.1 ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.1 ht1 (Finset.mem_insert_self a u))

/-- Pairs `(f, p)` where `f` is balanced and `p` is a strictly increasing subsequence with `f (p j) = j`. -/
abbrev GoodPair (n k : ℕ) :=
  {x : Balanced n k × (Fin k → Fin (n * k)) // StrictMono x.2 ∧ ∀ j, x.1.1 (x.2 j) = j}

/-- For a `GoodPair`, the set of "earlier" occurrences of `j` strictly between `p (j-1)` and `p j`. -/
def badSet {n k : ℕ} (x : GoodPair n k) (j : Fin k) : Finset (Fin (n * k)) :=
  Finset.univ.filter fun i =>
    x.1.1.1 i = j ∧ i < x.1.2 j ∧ (∀ h : 0 < j.val, x.1.2 ⟨j.val - 1, by omega⟩ < i)

/-- Every balanced function with an increasing `0..k-1` subsequence has a UNIQUE greedy witness `p`. -/
theorem card_h_eq_card_greedy (n k : ℕ) :
    h n k = Fintype.card {x : GoodPair n k // ∀ j, badSet x j = ∅} := by
  unfold h
  rw [Nat.card_eq_fintype_card]
  -- Existence and uniqueness of greedy p for each f counted by h
  have hex_uniq : ∀ f : Balanced n k,
      (∃ g : Fin k → Fin (n * k), StrictMono g ∧ ∀ j, f.1 (g j) = j) →
      ∃! p : Fin k → Fin (n * k),
        ∃ hp : StrictMono p ∧ ∀ j, f.1 (p j) = j, ∀ j, badSet ⟨(f, p), hp⟩ j = ∅ := by
    intro f ⟨g, hg_mono, hg_val⟩
    -- Build greedy p by recursion on j : ℕ
    have hrec : ∀ m : ℕ, (hm : m ≤ k) →
        ∃ p : Fin m → Fin (n * k),
          StrictMono p ∧ (∀ j, f.1 (p j) = ⟨j.val, by omega⟩) ∧
          (∀ j : Fin m, p j ≤ g ⟨j.val, by omega⟩) ∧
          (∀ (j : Fin m) (i : Fin (n * k)), f.1 i = ⟨j.val, by omega⟩ →
            (∀ h : 0 < j.val, p ⟨j.val - 1, by omega⟩ < i) → p j ≤ i) := by
      intro m
      induction m with
      | zero =>
        intro _; exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
      | succ m ih =>
        intro hm
        obtain ⟨p, hp_mono, hp_val, hp_le, hp_min⟩ := ih (by omega)
        let S : Finset (Fin (n * k)) := Finset.univ.filter fun i =>
          f.1 i = ⟨m, by omega⟩ ∧ (∀ h : 0 < m, p ⟨m - 1, by omega⟩ < i)
        have hSne : S.Nonempty := by
          refine ⟨g ⟨m, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg_val _, ?_⟩⟩
          intro hm0
          exact lt_of_le_of_lt (hp_le ⟨m - 1, by omega⟩) (hg_mono (Fin.lt_def.2 (by dsimp; omega)))
        let pm := S.min' hSne
        have hpm_mem := Finset.mem_filter.1 (S.min'_mem hSne)
        let p' : Fin (m + 1) → Fin (n * k) := Fin.snoc p pm
        refine ⟨p', ?_, ?_, ?_, ?_⟩
        · intro a b
          refine Fin.lastCases ?_ ?_ b
          · intro hab
            have ha : a.val < m := Fin.lt_def.1 hab
            have hm0 : 0 < m := by omega
            have hle : p ⟨a.val, ha⟩ ≤ p ⟨m - 1, by omega⟩ :=
              hp_mono.monotone (Fin.le_def.2 (by dsimp; omega))
            have hsnoc : p' a = p ⟨a.val, ha⟩ := by
              have h1 : p' (⟨a.val, ha⟩ : Fin m).castSucc = p ⟨a.val, ha⟩ := by
                dsimp only [p']; exact Fin.snoc_castSucc _ _ _
              have h2 : a = (⟨a.val, ha⟩ : Fin m).castSucc := Fin.ext rfl
              rwa [← h2] at h1
            dsimp only [p']; rw [Fin.snoc_last]
            change p' a < pm
            rw [hsnoc]
            exact lt_of_le_of_lt hle (hpm_mem.2.2 hm0)
          · intro b' hab
            have ha : a.val < m := by have := Fin.lt_def.1 hab; simp only [Fin.val_castSucc] at this; omega
            have ha_eq : a = (⟨a.val, ha⟩ : Fin m).castSucc := Fin.ext rfl
            dsimp only [p']
            rw [ha_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hp_mono (Fin.lt_def.2 (by have := Fin.lt_def.1 hab; simpa using this))
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · simpa [p'] using hpm_mem.2.1
          · intro j'; simpa [p'] using hp_val j'
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · dsimp only [p']; rw [Fin.snoc_last]
            exact S.min'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg_val _, fun hm0 =>
              lt_of_le_of_lt (hp_le ⟨m - 1, by omega⟩) (hg_mono (Fin.lt_def.2 (by dsimp; omega)))⟩)
          · intro j'; simpa [p'] using hp_le j'
        · intro j
          refine Fin.lastCases ?_ ?_ j
          · intro i hi hprev
            dsimp only [p']; rw [Fin.snoc_last]
            apply S.min'_le
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hi, fun hm0 => ?_⟩
            have h := hprev (by simp [hm0])
            have hEq : (⟨(Fin.last m).val - 1, by omega⟩ : Fin (m + 1)) = (⟨m - 1, by omega⟩ : Fin m).castSucc :=
              Fin.ext (by simp)
            dsimp only [p'] at h
            rwa [hEq, Fin.snoc_castSucc] at h
          · intro j' i hi hprev
            dsimp only [p']; rw [Fin.snoc_castSucc]
            refine hp_min j' i hi fun hj' => ?_
            have h := hprev (by simpa using hj')
            have hEq : (⟨j'.castSucc.val - 1, by omega⟩ : Fin (m + 1)) = (⟨j'.val - 1, by omega⟩ : Fin m).castSucc :=
              Fin.ext (by simp)
            dsimp only [p'] at h
            rwa [hEq, Fin.snoc_castSucc] at h
    obtain ⟨p, hp_mono, hp_val, _, hp_min⟩ := hrec k le_rfl
    refine ⟨p, ⟨⟨hp_mono, hp_val⟩, ?_⟩, ?_⟩
    · intro j
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact not_le_of_gt hi.2.1 (hp_min j i hi.1 hi.2.2)
    · rintro q ⟨⟨hq_mono, hq_val⟩, hq_empty⟩
      funext j
      have hind : ∀ m : ℕ, (hm : m < k) → q ⟨m, hm⟩ = p ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero =>
          intro hm
          have h1 : p ⟨0, hm⟩ ≤ q ⟨0, hm⟩ := hp_min ⟨0, hm⟩ (q ⟨0, hm⟩) (hq_val _) (fun h => by dsimp at h; omega)
          have h2 : ¬ p ⟨0, hm⟩ < q ⟨0, hm⟩ := by
            intro hlt
            have hmem : p ⟨0, hm⟩ ∈ badSet ⟨(f, q), ⟨hq_mono, hq_val⟩⟩ ⟨0, hm⟩ :=
              Finset.mem_filter.2 ⟨Finset.mem_univ _, hp_val _, hlt, fun h => by dsimp at h; omega⟩
            rw [hq_empty] at hmem; exact Finset.notMem_empty _ hmem
          exact le_antisymm (le_of_not_gt h2) h1
        | succ m ih =>
          intro hm
          have hprev := ih (by omega)
          have h1 : p ⟨m + 1, hm⟩ ≤ q ⟨m + 1, hm⟩ := by
            refine hp_min ⟨m + 1, hm⟩ (q ⟨m + 1, hm⟩) (hq_val _) fun _ => ?_
            change p ⟨m, by omega⟩ < q ⟨m + 1, hm⟩
            rw [← hprev]
            exact hq_mono (Fin.lt_def.2 (by dsimp; omega))
          have h2 : ¬ p ⟨m + 1, hm⟩ < q ⟨m + 1, hm⟩ := by
            intro hlt
            have hmem : p ⟨m + 1, hm⟩ ∈ badSet ⟨(f, q), ⟨hq_mono, hq_val⟩⟩ ⟨m + 1, hm⟩ := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hp_val _, hlt, fun _ => ?_⟩
              change q ⟨m, by omega⟩ < p ⟨m + 1, hm⟩
              rw [hprev]
              exact hp_mono (Fin.lt_def.2 (by dsimp; omega))
            rw [hq_empty] at hmem; exact Finset.notMem_empty _ hmem
          exact le_antisymm (le_of_not_gt h2) h1
      exact hind j.val j.2
  -- Now construct the bijection
  refine Fintype.card_of_bijective
    (f := fun (y : {x : GoodPair n k // ∀ j, badSet x j = ∅}) =>
      (⟨y.1.1.1.1, y.1.1.1.2, ⟨y.1.1.2, y.1.2.1, y.1.2.2⟩⟩ :
        {f : Fin (n * k) → Fin k //
          (∀ v : Fin k, (Finset.univ.filter fun i => f i = v).card = n) ∧
          ∃ g : Fin k → Fin (n * k), StrictMono g ∧ ∀ j, f (g j) = j})) ?_ |>.symm
  constructor
  · rintro ⟨⟨⟨f₁, p₁⟩, hp₁⟩, h1⟩ ⟨⟨⟨f₂, p₂⟩, hp₂⟩, h2⟩ heq
    have hf : f₁ = f₂ := Subtype.ext (congrArg (fun z => z.1) heq)
    subst hf
    obtain ⟨p₀, _, huniq⟩ := hex_uniq f₁ ⟨p₁, hp₁⟩
    have hp : p₁ = p₂ := (huniq p₁ ⟨hp₁, h1⟩).trans (huniq p₂ ⟨hp₂, h2⟩).symm
    subst hp
    rfl
  · rintro ⟨f, hf, hg⟩
    obtain ⟨p, ⟨hp, hempty⟩, _⟩ := hex_uniq ⟨f, hf⟩ hg
    exact ⟨⟨⟨(⟨f, hf⟩, p), hp⟩, hempty⟩, rfl⟩

/-- Cumulative block offsets `off a j = ∑_{i < j} ((a i).val + 1)` for `j ≤ k`. -/
def blockOff {n k : ℕ} (a : Fin k → Fin n) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < j), ((a i).val + 1)

theorem blockOff_zero {n k : ℕ} (a : Fin k → Fin n) : blockOff a 0 = 0 := by
  simp [blockOff]

theorem blockOff_succ {n k : ℕ} (a : Fin k → Fin n) (j : Fin k) :
    blockOff a (j.val + 1) = blockOff a j.val + ((a j).val + 1) := by
  unfold blockOff
  have hset : Finset.univ.filter (fun i : Fin k => i.val < j.val + 1) =
      insert j (Finset.univ.filter (fun i : Fin k => i.val < j.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases hEq : i.val = j.val
      · left; exact Fin.ext hEq
      · right; omega
    · rintro (rfl | h) <;> omega
  rw [hset, Finset.sum_insert (by simp)]
  ring

theorem blockOff_k {n k : ℕ} (a : Fin k → Fin n) :
    blockOff a k = k + ∑ j : Fin k, (a j).val := by
  unfold blockOff
  have hset : Finset.univ.filter (fun i : Fin k => i.val < k) = Finset.univ := by
    ext i; simp
  rw [hset, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]

theorem blockOff_mono {n k : ℕ} (a : Fin k → Fin n) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    blockOff a j₁ ≤ blockOff a j₂ := by
  unfold blockOff
  exact Finset.sum_le_sum_of_subset (fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)

/-- For fixed `a : Fin k → Fin n`, count triples `(x : GoodPair n k, A : ∀ j, A j ⊆ badSet x j ∧ |A j| = a j)`. -/
theorem card_marked_eq (n k : ℕ) (hn : 1 ≤ n) (a : Fin k → Fin n) :
    (Fintype.card {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
        ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} : ℝ) =
      ((n * k).factorial : ℝ) /
        (((k + ∑ j, (a j).val).factorial : ℝ) * ∏ j, ((n - 1 - (a j).val).factorial : ℝ)) := by
  let S_tot := k + ∑ j : Fin k, (a j).val
  have hS_le : S_tot ≤ n * k := by
    have h1 : ∑ j : Fin k, (a j).val ≤ ∑ _j : Fin k, (n - 1) :=
      Finset.sum_le_sum fun j _ => by have := (a j).2; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : k + k * (n - 1) = n * k := by
      calc k + k * (n - 1) = k * 1 + k * (n - 1) := by ring
        _ = k * (1 + (n - 1)) := (Nat.mul_add k 1 (n - 1)).symm
        _ = n * k := by rw [Nat.add_sub_of_le hn, mul_comm]
    omega
  -- Bijection with (Q : powersetCard S_tot univ, f_rest : Qᶜ → Fin k with counts n - 1 - a j)
  let P := (Finset.univ : Finset (Fin (n * k))).powersetCard S_tot
  let c : Fin k → ℕ := fun j => n - 1 - (a j).val
  let RHS := Σ Q : P, {g : {i : Fin (n * k) // i ∉ Q.1} → Fin k //
    ∀ j, (Finset.univ.filter fun i => g i = j).card = c j}
  -- Helper: given a tuple (x, A), the blocks B j = insert (p j) (A j) are pairwise ordered and disjoint!
  have hB_lt : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val})
      (j₁ j₂ : Fin k), j₁ < j₂ →
      ∀ u ∈ insert (y.1.1.1.2 j₁) (y.1.2 j₁), ∀ v ∈ insert (y.1.1.1.2 j₂) (y.1.2 j₂), u < v := by
    intro y j₁ j₂ hlt u hu v hv
    have hu_le : u ≤ y.1.1.1.2 j₁ := by
      rcases Finset.mem_insert.1 hu with rfl | huA
      · exact le_rfl
      · exact le_of_lt (Finset.mem_filter.1 ((y.2 j₁).1 huA)).2.2.1
    have hv_gt : y.1.1.1.2 j₁ < v := by
      rcases Finset.mem_insert.1 hv with rfl | hvA
      · exact y.1.1.2.1 hlt
      · have hfilt := Finset.mem_filter.1 ((y.2 j₂).1 hvA)
        have hj2 : 0 < j₂.val := by have := Fin.lt_def.1 hlt; omega
        have h1 : y.1.1.1.2 j₁ ≤ y.1.1.1.2 ⟨j₂.val - 1, by omega⟩ :=
          y.1.1.2.1.monotone (Fin.le_def.2 (by have := Fin.lt_def.1 hlt; dsimp; omega))
        exact lt_of_le_of_lt h1 (hfilt.2.2.2 hj2)
    exact lt_of_le_of_lt hu_le hv_gt
  have hB_card : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}) (j : Fin k),
      (insert (y.1.1.1.2 j) (y.1.2 j)).card = (a j).val + 1 := by
    intro y j
    have hnot : y.1.1.1.2 j ∉ y.1.2 j := fun hm =>
      lt_irrefl _ (Finset.mem_filter.1 ((y.2 j).1 hm)).2.2.1
    rw [Finset.card_insert_of_notMem hnot, (y.2 j).2]
  have hQ_card : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}),
      (Finset.univ.biUnion fun j : Fin k => insert (y.1.1.1.2 j) (y.1.2 j)).card = S_tot := by
    intro y
    rw [Finset.card_biUnion]
    · simp_rw [hB_card y]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, add_comm]
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.2 fun u hu1 hu2 => by
        rcases lt_or_gt_of_ne hne with h | h
        · exact lt_irrefl u (hB_lt y j₁ j₂ h u hu1 u hu2)
        · exact lt_irrefl u (hB_lt y j₂ j₁ h u hu2 u hu1)
  -- Construct bijection via Fin.orderIsoOfFin on Q
  have hbij : Fintype.card {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
      ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} = Fintype.card RHS := by
    -- Forward map: y ↦ (Q, f|_{Qᶜ})
    let toF : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
        ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} → RHS := fun y =>
      let Q : Finset (Fin (n * k)) := Finset.univ.biUnion fun j : Fin k => insert (y.1.1.1.2 j) (y.1.2 j)
      have hQ : Q ∈ P := Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hQ_card y⟩
      ⟨⟨Q, hQ⟩, ⟨fun i => y.1.1.1.1.1 i.1, by
        intro j
        let Bj := insert (y.1.1.1.2 j) (y.1.2 j)
        have hBj_sub : Bj ⊆ Finset.univ.filter (fun i => y.1.1.1.1.1 i = j) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_insert.1 hi with rfl | hiA
          · exact y.1.1.2.2 j
          · exact (Finset.mem_filter.1 ((y.2 j).1 hiA)).2.1
        have hQ_inter : ∀ i, i ∈ Q → y.1.1.1.1.1 i = j → i ∈ Bj := by
          intro i hiQ hfj
          rcases Finset.mem_biUnion.1 hiQ with ⟨j', _, hij'⟩
          have hfj' : y.1.1.1.1.1 i = j' := by
            rcases Finset.mem_insert.1 hij' with rfl | hiA
            · exact y.1.1.2.2 j'
            · exact (Finset.mem_filter.1 ((y.2 j').1 hiA)).2.1
          have : j' = j := hfj'.symm.trans hfj
          subst this; exact hij'
        have htot := y.1.1.1.1.2 j
        have hBj_c := hB_card y j
        have hcard_sdiff : ((Finset.univ.filter fun i => y.1.1.1.1.1 i = j) \ Bj).card = c j := by
          rw [Finset.card_sdiff_of_subset hBj_sub, htot, hBj_c]; dsimp [c]; omega
        rw [← hcard_sdiff]
        refine Finset.card_bij (fun (i : {i : Fin (n * k) // i ∉ Q}) _ => i.1) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩,
            fun hBj => i.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hBj⟩)⟩
        · intro i₁ _ i₂ _ heq; exact Subtype.ext heq
        · intro i hi
          rcases Finset.mem_sdiff.1 hi with ⟨hfj, hnotBj⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfj
          have hiQ : i ∉ Q := fun hmem => hnotBj (hQ_inter i hmem hfj)
          exact ⟨⟨i, hiQ⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hfj⟩, rfl⟩⟩⟩
    -- Prove toF is bijective!
    refine Fintype.card_of_bijective (f := toF) ⟨?_, ?_⟩
    · -- Injective: Q uniquely determines the sorted blocks B j = insert (p j) (A j), hence p j, A j, and f!
      intro y₁ y₂ heq
      have hQ : (Finset.univ.biUnion fun j : Fin k => insert (y₁.1.1.1.2 j) (y₁.1.2 j)) =
          (Finset.univ.biUnion fun j : Fin k => insert (y₂.1.1.1.2 j) (y₂.1.2 j)) :=
        congrArg (fun z => z.1.1) heq
      -- Key: in Q, the set of elements strictly less than any element of B_j has size in [blockOff a j, blockOff a (j+1))
      have hrank : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
            ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}) (j : Fin k) (u : Fin (n * k)),
            u ∈ insert (y.1.1.1.2 j) (y.1.2 j) ↔
            ∃ hu : u ∈ (Finset.univ.biUnion fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')),
              blockOff a j.val ≤ ((Finset.univ.biUnion fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')).filter (· < u)).card ∧
              ((Finset.univ.biUnion fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')).filter (· < u)).card < blockOff a (j.val + 1) := by
        intro y j u
        let Qy := Finset.univ.biUnion fun j' : Fin k => insert (y.1.1.1.2 j') (y.1.2 j')
        have hlt_count : ∀ (j₀ : Fin k) (v : Fin (n * k)), v ∈ insert (y.1.1.1.2 j₀) (y.1.2 j₀) →
            blockOff a j₀.val ≤ (Qy.filter (· < v)).card ∧ (Qy.filter (· < v)).card < blockOff a (j₀.val + 1) := by
          intro j₀ v hv
          let Prev := (Finset.univ.filter fun j' : Fin k => j'.val < j₀.val).biUnion fun j' => insert (y.1.1.1.2 j') (y.1.2 j')
          have hPrev_card : Prev.card = blockOff a j₀.val := by
            rw [Finset.card_biUnion]
            · unfold blockOff; exact Finset.sum_congr rfl fun j' _ => hB_card y j'
            · intro j₁ _ j₂ _ hne
              exact Finset.disjoint_left.2 fun z hz1 hz2 => by
                rcases lt_or_gt_of_ne hne with h | h
                · exact lt_irrefl z (hB_lt y j₁ j₂ h z hz1 z hz2)
                · exact lt_irrefl z (hB_lt y j₂ j₁ h z hz2 z hz1)
          have hsub1 : Prev ⊆ Qy.filter (· < v) := by
            intro z hz
            rcases Finset.mem_biUnion.1 hz with ⟨j', hj', hzj'⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            exact Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hzj'⟩,
              hB_lt y j' j₀ (Fin.lt_def.2 hj') z hzj' v hv⟩
          have hsub2 : Qy.filter (· < v) ⊆ (Prev ∪ insert (y.1.1.1.2 j₀) (y.1.2 j₀)).erase v := by
            intro z hz
            rcases Finset.mem_filter.1 hz with ⟨hzQ, hzv⟩
            refine Finset.mem_erase.2 ⟨ne_of_lt hzv, ?_⟩
            rcases Finset.mem_biUnion.1 hzQ with ⟨j', _, hzj'⟩
            rcases lt_trichotomy j' j₀ with hlt | rfl | hgt
            · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.lt_def.1 hlt⟩, hzj'⟩)
            · exact Finset.mem_union_right _ hzj'
            · exact (not_lt_of_gt (hB_lt y j₀ j' hgt v hv z hzj') hzv).elim
          have hdisj : Disjoint Prev (insert (y.1.1.1.2 j₀) (y.1.2 j₀)) := by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            rcases Finset.mem_biUnion.1 hz1 with ⟨j', hj', hzj'⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
            exact lt_irrefl z (hB_lt y j' j₀ (Fin.lt_def.2 hj') z hzj' z hz2)
          constructor
          · rw [← hPrev_card]; exact Finset.card_le_card hsub1
          · have hlt2 := Finset.card_le_card hsub2
            rw [Finset.card_erase_of_mem (Finset.mem_union_right _ hv), Finset.card_union_of_disjoint hdisj,
              hPrev_card, hB_card y j₀, ← blockOff_succ a j₀] at hlt2
            have hpos : 0 < blockOff a (j₀.val + 1) := by rw [blockOff_succ]; omega
            omega
        constructor
        · intro hu
          exact ⟨Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hu⟩, hlt_count j u hu⟩
        · rintro ⟨huQ, hlo, hhi⟩
          rcases Finset.mem_biUnion.1 huQ with ⟨j', _, huj'⟩
          obtain ⟨hlo', hhi'⟩ := hlt_count j' u huj'
          have hEq : j' = j := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have hm : blockOff a (j'.val + 1) ≤ blockOff a j.val := blockOff_mono a (by have := Fin.lt_def.1 h; omega)
              have hlt : (Qy.filter (· < u)).card < blockOff a j.val := lt_of_lt_of_le hhi' hm
              exact not_lt_of_ge hlo hlt
            · have hm : blockOff a (j.val + 1) ≤ blockOff a j'.val := blockOff_mono a (by have := Fin.lt_def.1 h; omega)
              have hlt : (Qy.filter (· < u)).card < blockOff a j'.val := lt_of_lt_of_le hhi hm
              exact not_lt_of_ge hlo' hlt
          subst hEq; exact huj'
      -- Therefore B_j(y₁) = B_j(y₂) for all j!
      have hB_eq : ∀ j : Fin k, insert (y₁.1.1.1.2 j) (y₁.1.2 j) = insert (y₂.1.1.1.2 j) (y₂.1.2 j) := by
        intro j; ext u; rw [hrank y₁ j u, hrank y₂ j u, hQ]
      -- And p_j is the maximum element of B_j!
      have hp_eq : y₁.1.1.1.2 = y₂.1.1.1.2 := by
        funext j
        have hmax : ∀ (y : {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
            ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val}),
            (insert (y.1.1.1.2 j) (y.1.2 j)).max' (Finset.insert_nonempty _ _) = y.1.1.1.2 j := by
          intro y
          refine le_antisymm (Finset.max'_le _ _ _ fun u hu => ?_) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
          rcases Finset.mem_insert.1 hu with rfl | huA
          · exact le_rfl
          · exact le_of_lt (Finset.mem_filter.1 ((y.2 j).1 huA)).2.2.1
        rw [← hmax y₁, ← hmax y₂]
        simp_rw [hB_eq j]
      -- Hence A_j = B_j.erase (p_j) is equal!
      have hA_eq : y₁.1.2 = y₂.1.2 := by
        funext j
        have h1 : y₁.1.1.1.2 j ∉ y₁.1.2 j := fun hm => lt_irrefl _ (Finset.mem_filter.1 ((y₁.2 j).1 hm)).2.2.1
        have h2 : y₂.1.1.1.2 j ∉ y₂.1.2 j := fun hm => lt_irrefl _ (Finset.mem_filter.1 ((y₂.2 j).1 hm)).2.2.1
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, hB_eq j, hp_eq]
      -- And f agrees on Q (each B_j has value j) and on Qᶜ (from heq)!
      have hf_eq : y₁.1.1.1.1 = y₂.1.1.1.1 := by
        apply Subtype.ext; funext i
        by_cases hi : i ∈ (Finset.univ.biUnion fun j : Fin k => insert (y₁.1.1.1.2 j) (y₁.1.2 j))
        · rcases Finset.mem_biUnion.1 hi with ⟨j, _, hij⟩
          have hij2 : i ∈ insert (y₂.1.1.1.2 j) (y₂.1.2 j) := by rwa [← hB_eq j]
          have hv1 : y₁.1.1.1.1.1 i = j := by
            rcases Finset.mem_insert.1 hij with rfl | hiA
            · exact y₁.1.1.2.2 j
            · exact (Finset.mem_filter.1 ((y₁.2 j).1 hiA)).2.1
          have hv2 : y₂.1.1.1.1.1 i = j := by
            rcases Finset.mem_insert.1 hij2 with rfl | hiA
            · exact y₂.1.1.2.2 j
            · exact (Finset.mem_filter.1 ((y₂.2 j).1 hiA)).2.1
          exact hv1.trans hv2.symm
        · have hi2 : i ∉ (Finset.univ.biUnion fun j : Fin k => insert (y₂.1.1.1.2 j) (y₂.1.2 j)) := by
            rwa [← hQ]
          have hsigma : ∀ (x₁ x₂ : RHS), x₁ = x₂ →
              ∀ (h₁ : i ∉ x₁.1.1) (h₂ : i ∉ x₂.1.1), x₁.2.1 ⟨i, h₁⟩ = x₂.2.1 ⟨i, h₂⟩ := by
            rintro x _ rfl _ _; rfl
          exact hsigma (toF y₁) (toF y₂) heq hi hi2
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext; exact Prod.ext hf_eq hp_eq
      · exact hA_eq
    · -- Surjective: given (Q, g), split Q via orderIsoOfFin into blocks B_j!
      rintro ⟨⟨Q, hQ⟩, ⟨g, hg⟩⟩
      have hQcard : Q.card = S_tot := (Finset.mem_powersetCard.1 hQ).2
      let e : Fin S_tot ≃o Q := Q.orderIsoOfFin hQcard
      have hlt_S : ∀ j : Fin k, blockOff a j.val + (a j).val < S_tot := by
        intro j
        have h1 : blockOff a (j.val + 1) ≤ blockOff a k := blockOff_mono a j.2
        rw [blockOff_succ, blockOff_k] at h1
        dsimp [S_tot]; omega
      let p : Fin k → Fin (n * k) := fun j => (e ⟨blockOff a j.val + (a j).val, hlt_S j⟩).1
      let A : Fin k → Finset (Fin (n * k)) := fun j =>
        Finset.univ.image fun t : Fin (a j).val =>
          (e ⟨blockOff a j.val + t.val, by have := hlt_S j; have := t.2; omega⟩).1
      have hp_mono : StrictMono p := by
        intro j₁ j₂ hlt
        apply e.strictMono
        simp only [Fin.lt_def]
        have h1 : blockOff a (j₁.val + 1) ≤ blockOff a j₂.val := blockOff_mono a (by have := Fin.lt_def.1 hlt; omega)
        rw [blockOff_succ] at h1
        omega
      -- Every element of Q lies in a unique block B_j = insert (p j) (A j)!
      have hmem_e : ∀ m : Fin S_tot, ∃! j : Fin k, blockOff a j.val ≤ m.val ∧ m.val < blockOff a (j.val + 1) := by
        intro m
        have hex : ∃ j : Fin k, blockOff a j.val ≤ m.val ∧ m.val < blockOff a (j.val + 1) := by
          have hS : (Finset.univ.filter fun j : Fin k => m.val < blockOff a (j.val + 1)).Nonempty := by
            have hk0 : 0 < k := by
              by_contra h0; push Not at h0
              have hk' : k = 0 := by omega
              subst hk'
              have hS0 : S_tot = 0 := by simp [S_tot]
              have hm0 := m.2
              omega
            refine ⟨⟨k - 1, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
            rw [Nat.sub_add_cancel hk0, blockOff_k]
            exact m.2
          let j := (Finset.univ.filter fun j : Fin k => m.val < blockOff a (j.val + 1)).min' hS
          have hj_hi : m.val < blockOff a (j.val + 1) := (Finset.mem_filter.1 (Finset.min'_mem _ hS)).2
          refine ⟨j, ?_, hj_hi⟩
          by_cases hj0 : j.val = 0
          · rw [hj0, blockOff_zero]; omega
          · by_contra hlt
            push Not at hlt
            let j' : Fin k := ⟨j.val - 1, by omega⟩
            have hj'_mem : j' ∈ Finset.univ.filter (fun j : Fin k => m.val < blockOff a (j.val + 1)) := by
              refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
              have : j'.val + 1 = j.val := by dsimp [j']; omega
              rwa [this]
            have hle := Finset.min'_le _ j' hj'_mem
            have : j'.val < j.val := by dsimp [j']; omega
            exact not_lt_of_ge (Fin.le_def.1 hle) this
        obtain ⟨j, hj⟩ := hex
        refine ⟨j, hj, ?_⟩
        intro j' hj'
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hm := blockOff_mono a (show j'.val + 1 ≤ j.val by have := Fin.lt_def.1 h; omega)
          omega
        · have hm := blockOff_mono a (show j.val + 1 ≤ j'.val by have := Fin.lt_def.1 h; omega)
          omega
      let idxOf (i : Fin (n * k)) (hi : i ∈ Q) : Fin k := (hmem_e (e.symm ⟨i, hi⟩)).choose
      have hidx_spec : ∀ i (hi : i ∈ Q),
          blockOff a (idxOf i hi).val ≤ (e.symm ⟨i, hi⟩).val ∧
          (e.symm ⟨i, hi⟩).val < blockOff a ((idxOf i hi).val + 1) :=
        fun i hi => (hmem_e (e.symm ⟨i, hi⟩)).choose_spec.1
      have hidx_eq : ∀ i (hi : i ∈ Q) (j : Fin k),
          blockOff a j.val ≤ (e.symm ⟨i, hi⟩).val → (e.symm ⟨i, hi⟩).val < blockOff a (j.val + 1) →
          idxOf i hi = j :=
        fun i hi j h1 h2 => ((hmem_e (e.symm ⟨i, hi⟩)).choose_spec.2 j ⟨h1, h2⟩).symm
      let f : Fin (n * k) → Fin k := fun i => if hi : i ∈ Q then idxOf i hi else g ⟨i, hi⟩
      have hfp : ∀ j : Fin k, f (p j) = j := by
        intro j
        have hpQ : p j ∈ Q := (e ⟨blockOff a j.val + (a j).val, hlt_S j⟩).2
        simp only [f, hpQ, ↓reduceDIte]
        apply hidx_eq
        · have : e.symm ⟨p j, hpQ⟩ = ⟨blockOff a j.val + (a j).val, hlt_S j⟩ := e.symm_apply_apply _
          rw [this]; dsimp; omega
        · have : e.symm ⟨p j, hpQ⟩ = ⟨blockOff a j.val + (a j).val, hlt_S j⟩ := e.symm_apply_apply _
          rw [this, blockOff_succ]; dsimp; omega
      have hfA : ∀ j : Fin k, ∀ i ∈ A j, f i = j := by
        intro j i hi
        rcases Finset.mem_image.1 hi with ⟨t, _, rfl⟩
        have hlt_t : blockOff a j.val + t.val < S_tot := by have := hlt_S j; have := t.2; omega
        have htQ : (e ⟨blockOff a j.val + t.val, hlt_t⟩).1 ∈ Q := (e ⟨blockOff a j.val + t.val, hlt_t⟩).2
        simp only [f, htQ, ↓reduceDIte]
        apply hidx_eq
        · rw [e.symm_apply_apply]; dsimp; omega
        · rw [e.symm_apply_apply, blockOff_succ]; dsimp; have := t.2; omega
      have hQ_eq : (Finset.univ.biUnion fun j : Fin k => insert (p j) (A j)) = Q := by
        ext i
        constructor
        · intro hi
          rcases Finset.mem_biUnion.1 hi with ⟨j, _, hij⟩
          rcases Finset.mem_insert.1 hij with rfl | hiA
          · exact (e _).2
          · rcases Finset.mem_image.1 hiA with ⟨t, _, rfl⟩; exact (e _).2
        · intro hiQ
          let m := e.symm ⟨i, hiQ⟩
          let j := idxOf i hiQ
          obtain ⟨hlo, hhi⟩ := hidx_spec i hiQ
          rw [blockOff_succ] at hhi
          refine Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ?_⟩
          rw [Finset.mem_insert]
          by_cases hlast : m.val = blockOff a j.val + (a j).val
          · left
            have hm : m = ⟨blockOff a j.val + (a j).val, hlt_S j⟩ := Fin.ext hlast
            have := congrArg (fun x => (e x).1) hm
            simpa [m, p] using this
          · right
            have hlt_aj : m.val - blockOff a j.val < (a j).val := by
              change blockOff a j.val ≤ m.val at hlo
              change m.val < blockOff a j.val + ((a j).val + 1) at hhi
              omega
            refine Finset.mem_image.2 ⟨⟨m.val - blockOff a j.val, hlt_aj⟩, Finset.mem_univ _, ?_⟩
            have hm_eq : (⟨blockOff a j.val + (m.val - blockOff a j.val), by have := hlt_S j; omega⟩ : Fin S_tot) = m :=
              Fin.ext (by change blockOff a j.val ≤ m.val at hlo; dsimp; omega)
            have := congrArg (fun x => (e x).1) hm_eq
            simpa [m] using this
      have hA_card : ∀ j : Fin k, (A j).card = (a j).val := by
        intro j
        rw [Finset.card_image_of_injective _ (fun t₁ t₂ ht => by
          have := e.injective (Subtype.ext ht)
          exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega))]
        simp
      have hBj_card : ∀ j : Fin k, (insert (p j) (A j)).card = (a j).val + 1 := by
        intro j
        have hnot : p j ∉ A j := by
          intro hm
          rcases Finset.mem_image.1 hm with ⟨t, _, ht⟩
          have := congrArg Fin.val (e.injective (Subtype.ext ht))
          dsimp at this; have := t.2; omega
        rw [Finset.card_insert_of_notMem hnot, hA_card j]
      have hf_bal : ∀ j : Fin k, (Finset.univ.filter fun i => f i = j).card = n := by
        intro j
        have hsplit : Finset.univ.filter (fun i => f i = j) =
            insert (p j) (A j) ∪ (Finset.univ.filter fun i => i ∉ Q ∧ f i = j) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          by_cases hiQ : i ∈ Q
          · simp only [hiQ, not_true_eq_false, false_and, or_false]
            constructor
            · intro hfj
              have hiU : i ∈ Finset.univ.biUnion (fun j' : Fin k => insert (p j') (A j')) := by rwa [hQ_eq]
              rcases Finset.mem_biUnion.1 hiU with ⟨j', _, hij'⟩
              have hfj' : f i = j' := by
                rcases Finset.mem_insert.1 hij' with rfl | hiA
                · exact hfp j'
                · exact hfA j' i hiA
              have : j' = j := hfj'.symm.trans hfj
              subst this; exact hij'
            · intro hij
              rcases Finset.mem_insert.1 hij with rfl | hiA
              · exact hfp j
              · exact hfA j i hiA
          · have hnot : i ∉ insert (p j) (A j) := fun hm =>
              hiQ (by rw [← hQ_eq]; exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hm⟩)
            simp [hiQ, hnot]
        have hdisj : Disjoint (insert (p j) (A j)) (Finset.univ.filter fun i => i ∉ Q ∧ f i = j) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          have hiQ : i ∈ Q := by rw [← hQ_eq]; exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hi1⟩
          exact (Finset.mem_filter.1 hi2).2.1 hiQ
        rw [hsplit, Finset.card_union_of_disjoint hdisj, hBj_card j]
        have hrest : (Finset.univ.filter fun i => i ∉ Q ∧ f i = j).card = c j := by
          rw [← hg j]
          refine Finset.card_bij (fun i hi => ⟨i, (Finset.mem_filter.1 hi).2.1⟩) ?_ ?_ ?_
          · intro i hi
            rcases (Finset.mem_filter.1 hi).2 with ⟨hiQ, hfj⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            simpa [f, hiQ] using hfj
          · intro i₁ _ i₂ _ heq; exact congrArg Subtype.val heq
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨i.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, i.2, by simp [f, i.2, hi]⟩, Subtype.ext rfl⟩
        rw [hrest]; dsimp [c]; have := (a j).2; omega
      let x : GoodPair n k := ⟨(⟨f, hf_bal⟩, p), ⟨hp_mono, hfp⟩⟩
      have hA_sub : ∀ j : Fin k, A j ⊆ badSet x j := by
        intro j i hi
        rcases Finset.mem_image.1 hi with ⟨t, _, rfl⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hfA j _ hi, ?_, ?_⟩
        · apply e.strictMono; simp only [Fin.lt_def]; have := t.2; omega
        · intro hj0
          apply e.strictMono; simp only [Fin.lt_def]
          let jprev : Fin k := ⟨j.val - 1, by omega⟩
          have h1 : blockOff a (jprev.val + 1) = blockOff a j.val := by congr 1; dsimp [jprev]; omega
          rw [blockOff_succ a jprev] at h1
          dsimp [jprev] at h1 ⊢
          omega
      refine ⟨⟨(x, A), fun j => ⟨hA_sub j, hA_card j⟩⟩, ?_⟩
      have hQ_eq' : (Finset.univ.biUnion fun j : Fin k => insert (x.1.2 j) (A j)) = Q := hQ_eq
      have hQ_sub : (⟨Finset.univ.biUnion fun j : Fin k => insert (x.1.2 j) (A j),
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hQ_card ⟨(x, A), fun j => ⟨hA_sub j, hA_card j⟩⟩⟩⟩ : P) = ⟨Q, hQ⟩ :=
        Subtype.ext hQ_eq'
      dsimp only [toF]
      refine Sigma.ext hQ_sub ?_
      have hheq : ∀ (Q' : P) (h : Q' = ⟨Q, hQ⟩)
          (hf' : ∀ j, (Finset.univ.filter fun i : {z // z ∉ Q'.1} => x.1.1.1 i.1 = j).card = c j),
          HEq (⟨fun i : {z // z ∉ Q'.1} => x.1.1.1 i.1, hf'⟩ :
            {g : {z // z ∉ Q'.1} → Fin k // ∀ j, (Finset.univ.filter fun i => g i = j).card = c j})
            (⟨g, hg⟩ : {g : {z // z ∉ Q.1} → Fin k // ∀ j, (Finset.univ.filter fun i => g i = j).card = c j}) := by
        rintro Q' rfl hf'; apply heq_of_eq; apply Subtype.ext; funext i; simp [x, f, i.2]
      exact hheq _ hQ_sub _
  -- Compute Fintype.card RHS using card_fiber_eq!
  rw [hbij]
  have hRHS_mul : Fintype.card RHS * (S_tot.factorial * ∏ j : Fin k, (c j).factorial) = (n * k).factorial := by
    rw [Fintype.card_sigma]
    calc (∑ Q : P, Fintype.card {g : {i : Fin (n * k) // i ∉ Q.1} → Fin k //
            ∀ j, (Finset.univ.filter fun i => g i = j).card = c j}) *
            (S_tot.factorial * ∏ j : Fin k, (c j).factorial)
        = (∑ Q : P, Fintype.card {g : {i : Fin (n * k) // i ∉ Q.1} → Fin k //
            ∀ j, (Finset.univ.filter fun i => g i = j).card = c j} *
            ∏ j : Fin k, (c j).factorial) * S_tot.factorial := by
          rw [Finset.sum_mul, Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
      _ = (∑ _Q : P, (n * k - S_tot).factorial) * S_tot.factorial := by
          congr 1; apply Finset.sum_congr rfl; intro Q _
          have hQc : Q.1.card = S_tot := (Finset.mem_powersetCard.1 Q.2).2
          have hcardQ : Fintype.card {i : Fin (n * k) // i ∉ Q.1} = n * k - S_tot := by
            rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hQc]
          have hsum_c : ∑ j : Fin k, c j = n * k - S_tot := by
            have h1 : ∑ j : Fin k, (c j + ((a j).val + 1)) = ∑ _j : Fin k, n :=
              Finset.sum_congr rfl fun j _ => by dsimp [c]; have := (a j).2; omega
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul, mul_one, mul_comm k n] at h1
            dsimp [S_tot]; omega
          have := card_fiber_eq (α := {i : Fin (n * k) // i ∉ Q.1}) k c (by rw [hcardQ, hsum_c])
          rwa [hcardQ] at this
      _ = (n * k).choose S_tot * S_tot.factorial * (n * k - S_tot).factorial := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      _ = (n * k).factorial := Nat.choose_mul_factorial_mul_factorial hS_le
  have hR : (Fintype.card RHS : ℝ) * ((S_tot.factorial : ℝ) * ∏ j : Fin k, ((c j).factorial : ℝ)) =
      ((n * k).factorial : ℝ) := by exact_mod_cast hRHS_mul
  exact eq_div_of_mul_eq (by positivity) hR

/-- Exact Inclusion-Exclusion formula for `h(n, k)`. -/
theorem h_eq_ie (n k : ℕ) (hn : 1 ≤ n) :
    (h n k : ℝ) = ∑ a : Fin k → Fin n,
      (-1 : ℝ) ^ (∑ j, (a j).val) *
        (((n * k).factorial : ℝ) /
          (((k + ∑ j, (a j).val).factorial : ℝ) * ∏ j, ((n - 1 - (a j).val).factorial : ℝ))) := by
  rw [card_h_eq_card_greedy]
  -- Write card as sum of indicators over GoodPair
  have h1 : (Fintype.card {x : GoodPair n k // ∀ j, badSet x j = ∅} : ℝ) =
      ∑ x : GoodPair n k, ∏ j : Fin k, (if badSet x j = ∅ then (1 : ℝ) else 0) := by
    have hnat : Fintype.card {x : GoodPair n k // ∀ j, badSet x j = ∅} =
        (Finset.univ.filter fun x : GoodPair n k => ∀ j, badSet x j = ∅).card := by
      rw [Fintype.card_subtype]
    rw [hnat, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : ∀ j, badSet x j = ∅
    · simp [hx]
    · rw [if_neg hx, Nat.cast_zero]; push Not at hx; rcases hx with ⟨j₀, hj₀⟩
      symm; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      exact if_neg hj₀.ne_empty
  rw [h1]
  simp_rw [← sum_powerset_neg_one_pow]
  -- Swap product and sum, then swap with outer sum over x
  have h2 : ∀ x : GoodPair n k,
      ∏ j : Fin k, ∑ A ∈ (badSet x j).powerset, (-1 : ℝ) ^ A.card =
        ∑ A ∈ Finset.univ.pi (fun j : Fin k => (badSet x j).powerset),
          (-1 : ℝ) ^ (∑ j : Fin k, (A j (Finset.mem_univ j)).card) := by
    intro x
    rw [Finset.prod_sum]
    apply Finset.sum_congr rfl; intro A _
    have hpow : ∀ (s : Finset (Fin k)) (g : Fin k → ℕ),
        ∏ j ∈ s, (-1 : ℝ) ^ g j = (-1 : ℝ) ^ (∑ j ∈ s, g j) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, pow_add]
    have h := hpow Finset.univ (fun j => (A j (Finset.mem_univ j)).card)
    rw [← h]
    exact Finset.prod_attach (Finset.univ : Finset (Fin k)) (fun j => (-1 : ℝ) ^ (A j (Finset.mem_univ j)).card)
  simp_rw [h2]
  -- Rewrite as sum over ALL marked triples (x, A) with A j ⊆ badSet x j
  let Marked := {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) // ∀ j, y.2 j ⊆ badSet y.1 j}
  have h3 : (∑ x : GoodPair n k,
        ∑ A ∈ Finset.univ.pi (fun j : Fin k => (badSet x j).powerset),
          (-1 : ℝ) ^ (∑ j : Fin k, (A j (Finset.mem_univ j)).card)) =
      ∑ y : Marked, (-1 : ℝ) ^ (∑ j : Fin k, (y.1.2 j).card) := by
    have hsig : (∑ p ∈ (Finset.univ : Finset (GoodPair n k)).sigma
          (fun x => Finset.univ.pi (fun j : Fin k => (badSet x j).powerset)),
          (-1 : ℝ) ^ (∑ j : Fin k, (p.2 j (Finset.mem_univ j)).card)) =
        ∑ x : GoodPair n k,
          ∑ A ∈ Finset.univ.pi (fun j : Fin k => (badSet x j).powerset),
            (-1 : ℝ) ^ (∑ j : Fin k, (A j (Finset.mem_univ j)).card) :=
      Finset.sum_sigma _ _ _
    rw [← hsig]
    refine Finset.sum_bij (fun (p : Σ x : GoodPair n k, (j : Fin k) → j ∈ Finset.univ → Finset (Fin (n * k))) hp =>
      ⟨(p.1, fun j => p.2 j (Finset.mem_univ j)), fun j =>
        Finset.mem_powerset.1 ((Finset.mem_pi.1 (Finset.mem_sigma.1 hp).2) j (Finset.mem_univ j))⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨x₁, A₁⟩ _ ⟨x₂, A₂⟩ _ heq
      have hx : x₁ = x₂ := congrArg (fun z => z.1.1) heq
      subst hx
      congr 1; funext j _; exact congrFun (congrArg (fun z => z.1.2) heq) j
    · rintro ⟨⟨x, A⟩, hA⟩ _
      refine ⟨⟨x, fun j _ => A j⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
        Finset.mem_pi.2 fun j _ => Finset.mem_powerset.2 (hA j)⟩, rfl⟩
  rw [h3]
  -- Partition Marked by a j = (A j).card (always < n because p j ∉ badSet x j and f (p j) = j)
  have hcard_lt : ∀ (y : Marked) (j : Fin k), (y.1.2 j).card < n := by
    intro y j
    have hnot : y.1.1.1.2 j ∉ y.1.2 j := fun hm =>
      lt_irrefl _ (Finset.mem_filter.1 (y.2 j hm)).2.2.1
    have hsub : insert (y.1.1.1.2 j) (y.1.2 j) ⊆ Finset.univ.filter (fun i => y.1.1.1.1.1 i = j) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases Finset.mem_insert.1 hi with rfl | hiA
      · exact y.1.1.2.2 j
      · exact (Finset.mem_filter.1 (y.2 j hiA)).2.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, y.1.1.1.1.2 j] at hle
    omega
  let fiberMap : Marked → (Fin k → Fin n) := fun y j => ⟨(y.1.2 j).card, hcard_lt y j⟩
  rw [← Finset.sum_fiberwise_of_maps_to (g := fiberMap) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl; intro a _
  have hconst : ∀ y ∈ Finset.univ.filter (fun y : Marked => fiberMap y = a),
      (-1 : ℝ) ^ (∑ j : Fin k, (y.1.2 j).card) = (-1 : ℝ) ^ (∑ j : Fin k, (a j).val) := by
    intro y hy
    have heq : fiberMap y = a := (Finset.mem_filter.1 hy).2
    congr 1; apply Finset.sum_congr rfl; intro j _
    exact congrArg Fin.val (congrFun heq j)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard_eq : (Finset.univ.filter (fun y : Marked => fiberMap y = a)).card =
      Fintype.card {y : GoodPair n k × (Fin k → Finset (Fin (n * k))) //
        ∀ j, y.2 j ⊆ badSet y.1 j ∧ (y.2 j).card = (a j).val} := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun y => ⟨y.1.1, fun j => ⟨y.1.2 j, congrArg Fin.val (congrFun y.2 j)⟩⟩
        invFun := fun y => ⟨⟨y.1, fun j => (y.2 j).1⟩, funext fun j => Fin.ext (y.2 j).2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  rw [hcard_eq, card_marked_eq n k hn a]

/-! ### 5. Elementary tail bound and limit of the alternating sum `S(n, k) → exp(-(n - 1))` -/

/-- `C n k A = ∑_{a : Fin k → Fin n, ∑ a_j = A} ∏_j (n - 1).descFactorial (a j)`. -/
def Csum (n k A : ℕ) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin k → Fin n => (∑ j, (a j).val) = A),
    ∏ j : Fin k, (n - 1).descFactorial (a j).val

theorem descFactorial_mul_fact_sub {m a : ℕ} (h : a ≤ m) :
    m.descFactorial a * (m - a).factorial = m.factorial := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm a.factorial]
  exact Nat.choose_mul_factorial_mul_factorial h

theorem h_eq_stirling_sum (n k : ℕ) (hn : 1 ≤ n) :
    (h n k : ℝ) = (((n * k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 1).factorial : ℝ) ^ k)) *
      ∑ A ∈ Finset.range ((n - 1) * k + 1),
        (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ)) := by
  rw [h_eq_ie n k hn]
  have hbound : ∀ a : Fin k → Fin n, (∑ j, (a j).val) ∈ Finset.range ((n - 1) * k + 1) := by
    intro a
    rw [Finset.mem_range]
    have h1 : ∑ j : Fin k, (a j).val ≤ ∑ _j : Fin k, (n - 1) :=
      Finset.sum_le_sum fun j _ => by have := (a j).2; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    nlinarith
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : Fin k → Fin n => ∑ j, (a j).val) (fun a _ => hbound a)]
  rw [Finset.mul_sum]
  have hfact_add : ∀ B : ℕ, ((k + B).factorial : ℝ) =
      (k.factorial : ℝ) * ∏ i ∈ Finset.range B, ((k + 1 + i : ℕ) : ℝ) := by
    intro B
    induction B with
    | zero => simp
    | succ B ih =>
      rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
      push_cast; ring
  apply Finset.sum_congr rfl; intro A _
  have hterm : ∀ a ∈ Finset.univ.filter (fun a : Fin k → Fin n => (∑ j, (a j).val) = A),
      (-1 : ℝ) ^ (∑ j, (a j).val) *
        (((n * k).factorial : ℝ) /
          (((k + ∑ j, (a j).val).factorial : ℝ) * ∏ j, ((n - 1 - (a j).val).factorial : ℝ))) =
      (((n * k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 1).factorial : ℝ) ^ k)) *
        ((-1 : ℝ) ^ A * (∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
          (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))) := by
    intro a ha
    have hA : ∑ j, (a j).val = A := (Finset.mem_filter.1 ha).2
    rw [hA, hfact_add A]
    have hdesc : ∀ j : Fin k,
        ((n - 1).descFactorial (a j).val : ℝ) * ((n - 1 - (a j).val).factorial : ℝ) =
          ((n - 1).factorial : ℝ) := by
      intro j
      exact_mod_cast descFactorial_mul_fact_sub (show (a j).val ≤ n - 1 by have := (a j).2; omega)
    have hprod : (∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) *
        (∏ j : Fin k, ((n - 1 - (a j).val).factorial : ℝ)) = ((n - 1).factorial : ℝ) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [hdesc]
      simp [Finset.prod_const]
    have hne1 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hne2 : (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by positivity
    have hne3 : (∏ j : Fin k, ((n - 1 - (a j).val).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => by positivity
    have hne4 : ((n - 1).factorial : ℝ) ^ k ≠ 0 := by positivity
    have hne5 : (∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod; exact hne4 hprod.symm
    rw [← hprod]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  unfold Csum
  rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  simp [Nat.cast_prod]

theorem descFactorial_mul_fact_le (m a : ℕ) (ha : a ≤ m) :
    (m.descFactorial a : ℝ) * (a.factorial : ℝ) ≤ ((m : ℝ) ^ 2) ^ a := by
  have h1 : m.descFactorial a ≤ m ^ a := Nat.descFactorial_le_pow m a
  have h2 : a.factorial ≤ m ^ a := by
    calc a.factorial ≤ a ^ a := Nat.factorial_le_pow a
      _ ≤ m ^ a := Nat.pow_le_pow_left ha a
  have h1r : (m.descFactorial a : ℝ) ≤ (m : ℝ) ^ a := by exact_mod_cast h1
  have h2r : (a.factorial : ℝ) ≤ (m : ℝ) ^ a := by exact_mod_cast h2
  calc (m.descFactorial a : ℝ) * (a.factorial : ℝ)
      ≤ (m : ℝ) ^ a * (m : ℝ) ^ a := mul_le_mul h1r h2r (by positivity) (by positivity)
    _ = ((m : ℝ) ^ 2) ^ a := by rw [← mul_pow, sq]

/-- Uniform exponential bound `Csum n k A ≤ (M * k)^A / A!` proved by 5-line induction on `k`! -/
theorem Csum_le_exp_term (n : ℕ) :
    ∀ (k A : ℕ), (Csum n k A : ℝ) ≤ (((n - 1 : ℕ) : ℝ) ^ 2 * (k : ℝ)) ^ A / (A.factorial : ℝ)
  | 0, A => by
    unfold Csum
    cases A with
    | zero => simp
    | succ A =>
      have hempty : Finset.univ.filter (fun a : Fin 0 → Fin n => (∑ j, (a j).val) = A + 1) = ∅ := by
        ext a; simp
      rw [hempty, Finset.sum_empty, Nat.cast_zero]
      positivity
  | k + 1, A => by
    -- Split a : Fin (k + 1) → Fin n into (a' : Fin k → Fin n, last : Fin n)
    have hsplit : (Csum n (k + 1) A : ℝ) =
        ∑ d : Fin n, if d.val ≤ A then
          ((n - 1).descFactorial d.val : ℝ) * (Csum n k (A - d.val) : ℝ) else 0 := by
      unfold Csum
      rw [Nat.cast_sum]
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun a : Fin (k + 1) → Fin n => a (Fin.last k))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro d _
      by_cases hd : d.val ≤ A
      · rw [if_pos hd, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun a _ => fun j : Fin k => a j.castSucc) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
          rw [Fin.sum_univ_castSucc, ha.2] at ha
          omega
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
          funext j
          refine Fin.lastCases ?_ ?_ j
          · exact ha₁.2.trans ha₂.2.symm
          · intro j'; exact congrFun heq j'
        · intro a' ha'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha'
          refine ⟨Fin.snoc a' d, ?_, by funext j; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last, and_true]
          rw [Fin.sum_univ_castSucc, Fin.snoc_last]
          simp only [Fin.snoc_castSucc, ha']
          omega
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rw [Fin.prod_univ_castSucc, ha.2, Nat.cast_mul, mul_comm]
      · rw [if_neg hd]
        apply Finset.sum_eq_zero; intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Fin.sum_univ_castSucc, ha.2] at ha
        omega
    rw [hsplit]
    let M : ℝ := ((n - 1 : ℕ) : ℝ) ^ 2
    have hM_nn : 0 ≤ M := by positivity
    have h1 : ∑ d : Fin n, (if d.val ≤ A then
          ((n - 1).descFactorial d.val : ℝ) * (Csum n k (A - d.val) : ℝ) else 0) ≤
        ∑ d ∈ Finset.range (A + 1),
          (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)) := by
      have hterm_le : ∀ d : Fin n,
          (if d.val ≤ A then ((n - 1).descFactorial d.val : ℝ) * (Csum n k (A - d.val) : ℝ) else 0) ≤
          (if d.val ≤ A then (M ^ d.val / (d.val.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d.val) / ((A - d.val).factorial : ℝ)) else 0) := by
        intro d
        split_ifs with hd
        · refine mul_le_mul ?_ (Csum_le_exp_term n k (A - d.val)) (by positivity) (by positivity)
          rw [le_div_iff₀ (by positivity)]
          exact descFactorial_mul_fact_le (n - 1) d.val (by have := d.2; omega)
        · exact le_rfl
      refine (Finset.sum_le_sum fun d _ => hterm_le d).trans ?_
      rw [← Finset.sum_filter]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun d : ℕ => (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)))
        (s := (Finset.univ.filter fun d : Fin n => d.val ≤ A).image Fin.val)
        (t := Finset.range (A + 1))
        (fun x hx => by
          rcases Finset.mem_image.1 hx with ⟨d, hd, rfl⟩
          exact Finset.mem_range.2 (by have := (Finset.mem_filter.1 hd).2; omega))
        (fun x _ _ => by positivity)
      rwa [Finset.sum_image (fun d₁ _ d₂ _ h => Fin.ext h)] at hsub
    refine h1.trans ?_
    have hbinom : ∑ d ∈ Finset.range (A + 1),
        (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)) =
        (M * ((k + 1 : ℕ) : ℝ)) ^ A / (A.factorial : ℝ) := by
      have hterm : ∀ d ∈ Finset.range (A + 1),
          (M ^ d / (d.factorial : ℝ)) * ((M * (k : ℝ)) ^ (A - d) / ((A - d).factorial : ℝ)) =
          ((A.choose d : ℝ) * M ^ d * (M * (k : ℝ)) ^ (A - d)) / (A.factorial : ℝ) := by
        intro d hd
        have hdle : d ≤ A := Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)
        have hch : (A.choose d : ℝ) * (d.factorial : ℝ) * ((A - d).factorial : ℝ) = (A.factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hdle
        have hne1 : (d.factorial : ℝ) ≠ 0 := by positivity
        have hne2 : ((A - d).factorial : ℝ) ≠ 0 := by positivity
        have hne3 : (A.factorial : ℝ) ≠ 0 := by positivity
        have hne4 : (A.choose d : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hdle).ne'
        rw [← hch]; field_simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      congr 1
      have hadd := add_pow M (M * (k : ℝ)) A
      rw [show M + M * (k : ℝ) = M * ((k + 1 : ℕ) : ℝ) by push_cast; ring] at hadd
      rw [hadd]
      apply Finset.sum_congr rfl; intro d _; ring
    exact le_of_eq hbinom

theorem tendsto_Csum_term (n A : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ => (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ)))
      atTop (𝓝 ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ))) := by
  -- Split Csum n k A = C₁ (all a_j ≤ 1) + C₂ (some a_j ≥ 2)
  let S (k : ℕ) := Finset.univ.filter (fun a : Fin k → Fin n => (∑ j, (a j).val) = A)
  let S1 (k : ℕ) := (S k).filter (fun a => ∀ j, (a j).val ≤ 1)
  let S2 (k : ℕ) := (S k).filter (fun a => ¬ ∀ j, (a j).val ≤ 1)
  have hsplit : ∀ k : ℕ, (Csum n k A : ℝ) =
      (k.choose A : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A +
        (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) := by
    intro k
    unfold Csum
    rw [Nat.cast_sum, ← Finset.sum_filter_add_sum_filter_not (S k) (fun a => ∀ j, (a j).val ≤ 1)]
    congr 1
    · -- S1 k has card k.choose A, and each term has product (n - 1)^A!
      have hval : ∀ a ∈ S1 k, ((∏ j : Fin k, (n - 1).descFactorial (a j).val : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) ^ A := by
        intro a ha
        rcases Finset.mem_filter.1 ha with ⟨haS, ha1⟩
        have hA : ∑ j, (a j).val = A := (Finset.mem_filter.1 haS).2
        rw [Nat.cast_prod]
        have hterm : ∀ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) = ((n - 1 : ℕ) : ℝ) ^ (a j).val := by
          intro j
          have hle := ha1 j
          interval_cases (a j).val <;> simp
        simp_rw [hterm, Finset.prod_pow_eq_pow_sum, hA]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
      congr 1
      norm_cast
      -- Bijection between S1 k and powersetCard A (univ : Finset (Fin k))
      have hcard_pc : ((Finset.univ : Finset (Fin k)).powersetCard A).card = k.choose A := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [← hcard_pc]
      refine Finset.card_bij (fun a _ => Finset.univ.filter fun j : Fin k => (a j).val = 1) ?_ ?_ ?_
      · intro a ha
        rcases Finset.mem_filter.1 ha with ⟨haS, ha1⟩
        have hA : ∑ j, (a j).val = A := (Finset.mem_filter.1 haS).2
        refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
        rw [← hA]
        rw [Finset.card_filter]
        apply Finset.sum_congr rfl; intro j _
        have hle := ha1 j; interval_cases (a j).val <;> simp
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1 := (Finset.mem_filter.1 ha₁).2
        have h2 := (Finset.mem_filter.1 ha₂).2
        funext j
        have hj := Finset.ext_iff.1 heq j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have l1 := h1 j; have l2 := h2 j
        exact Fin.ext (by omega)
      · intro T hT
        have hTc : T.card = A := (Finset.mem_powersetCard.1 hT).2
        refine ⟨fun j => if j ∈ T then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_, ?_⟩
        · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, fun j => by dsimp; split_ifs <;> simp⟩
          rw [← hTc, Finset.card_eq_sum_ones]
          have hite : (∑ j : Fin k, ((fun j => if j ∈ T then (⟨1, by omega⟩ : Fin n) else ⟨0, by omega⟩) j).val) =
              ∑ j : Fin k, if j ∈ T then 1 else 0 := Finset.sum_congr rfl fun j _ => by dsimp; split_ifs <;> rfl
          rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
        · ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with h <;> simp [h]
    · apply Finset.sum_congr rfl; intro a _; simp [Nat.cast_prod]
  -- Part 1 limit: (-1)^A * k.choose A * (n-1)^A / ∏_{i<A} (k+1+i) → (-(n-1))^A / A!
  have hLim1 : Tendsto (fun k : ℕ =>
      (-1 : ℝ) ^ A * ((k.choose A : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A) /
        (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ)))
      atTop (𝓝 ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ))) := by
    have hEq : ∀ᶠ k : ℕ in atTop,
        (-1 : ℝ) ^ A * ((k.choose A : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A) /
          (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ)) =
        ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ)) *
          ∏ i ∈ Finset.range A, (((k : ℝ) - i) / ((k : ℝ) + 1 + i)) := by
      filter_upwards [eventually_ge_atTop A] with k hkA
      have hdesc_prod : (k.descFactorial A : ℝ) = ∏ i ∈ Finset.range A, ((k : ℝ) - i) := by
        have haux : ∀ m ≤ k, (k.descFactorial m : ℝ) = ∏ i ∈ Finset.range m, ((k : ℝ) - i) := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ih =>
            intro hm
            rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih (by omega),
              Nat.cast_sub (by omega), mul_comm]
        exact haux A hkA
      have hch : (k.choose A : ℝ) = (k.descFactorial A : ℝ) / (A.factorial : ℝ) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose k A
        have hr : (k.descFactorial A : ℝ) = (A.factorial : ℝ) * (k.choose A : ℝ) := by exact_mod_cast h
        exact eq_div_of_mul_eq (by positivity) (by linarith)
      rw [hch, hdesc_prod, Finset.prod_div_distrib]
      have hsign : (-1 : ℝ) ^ A * ((n - 1 : ℕ) : ℝ) ^ A = (-(n - 1 : ℝ)) ^ A := by
        rw [← mul_pow, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
      have hden_eq : ∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ) =
          ∏ i ∈ Finset.range A, ((k : ℝ) + 1 + i) := by
        apply Finset.prod_congr rfl; intro i _; push_cast; ring
      rw [hden_eq]
      have hne1 : (A.factorial : ℝ) ≠ 0 := by positivity
      have hne2 : (∏ i ∈ Finset.range A, ((k : ℝ) + 1 + i)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => by positivity
      calc (-1 : ℝ) ^ A * ((∏ i ∈ Finset.range A, ((k : ℝ) - i)) / (A.factorial : ℝ) * ((n - 1 : ℕ) : ℝ) ^ A) /
            (∏ i ∈ Finset.range A, ((k : ℝ) + 1 + i))
          = ((-1 : ℝ) ^ A * ((n - 1 : ℕ) : ℝ) ^ A / (A.factorial : ℝ)) *
              ((∏ i ∈ Finset.range A, ((k : ℝ) - i)) / (∏ i ∈ Finset.range A, ((k : ℝ) + 1 + i))) := by ring
        _ = ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ)) *
              ((∏ i ∈ Finset.range A, ((k : ℝ) - i)) / (∏ i ∈ Finset.range A, ((k : ℝ) + 1 + i))) := by rw [hsign]
    have hProd : Tendsto (fun k : ℕ => ∏ i ∈ Finset.range A, (((k : ℝ) - i) / ((k : ℝ) + 1 + i)))
        atTop (𝓝 1) := by
      suffices h : Tendsto (fun k : ℕ => ∏ i ∈ Finset.range A, (((k : ℝ) - i) / ((k : ℝ) + 1 + i)))
          atTop (𝓝 (∏ _i ∈ Finset.range A, (1 : ℝ))) by
        simpa using h
      refine tendsto_finsetProd _ fun i _ => ?_
      have hdiv : ∀ᶠ k : ℕ in atTop,
          ((k : ℝ) - i) / ((k : ℝ) + 1 + i) = (1 - (i : ℝ) / k) / (1 + ((1 : ℝ) + i) / k) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have hnum : Tendsto (fun k : ℕ => (1 : ℝ) - (i : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun k : ℕ => (1 : ℝ) + ((1 : ℝ) + i) / (k : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ) + i)).div_atTop tendsto_natCast_atTop_atTop)
      have hq := hnum.div hden one_ne_zero
      rw [div_one] at hq
      exact hq.congr' (hdiv.mono fun _ h => h.symm)
    have hL := hProd.const_mul ((-(n - 1 : ℝ)) ^ A / (A.factorial : ℝ))
    rw [mul_one] at hL
    exact hL.congr' (hEq.mono fun _ h => h.symm)
  -- Part 2 limit: S2 contribution → 0!
  have hLim2 : Tendsto (fun k : ℕ =>
      (-1 : ℝ) ^ A * (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
        (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))) atTop (𝓝 0) := by
    by_cases hA2 : A < 2
    · have hS2_empty : ∀ k : ℕ, S2 k = ∅ := by
        intro k; ext a
        simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
        intro hsum hnot
        push Not at hnot; rcases hnot with ⟨j₀, hj₀⟩
        have hle : (a j₀).val ≤ ∑ j : Fin k, (a j).val :=
          Finset.single_le_sum (f := fun j : Fin k => (a j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
        omega
      have hzero : (fun k : ℕ => (-1 : ℝ) ^ A * (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
          (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))) = fun _ => 0 := by
        funext k; simp [hS2_empty k]
      rw [hzero]; exact tendsto_const_nhds
    · push Not at hA2
      let Bconst : ℝ := (A : ℝ) * (n : ℝ) ^ A * ((n - 1).factorial : ℝ) ^ A
      have hbound : ∀ k : ℕ, 1 ≤ k →
          |(-1 : ℝ) ^ A * (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
            (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))| ≤ Bconst / (k : ℝ) := by
        intro k hk1
        have hden_ge : (k : ℝ) ^ A ≤ ∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ) := by
          calc (k : ℝ) ^ A = ∏ _i ∈ Finset.range A, (k : ℝ) := by simp
            _ ≤ ∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ) :=
                Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => by push_cast; linarith)
        have hprod_le : ∀ a ∈ S2 k,
            ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) ≤ ((n - 1).factorial : ℝ) ^ A := by
          intro a ha
          have hsumA : ∑ j, (a j).val = A := (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2
          have hsupp : (Finset.univ.filter fun j : Fin k => 0 < (a j).val).card ≤ A := by
            calc (Finset.univ.filter fun j : Fin k => 0 < (a j).val).card
                = ∑ j ∈ Finset.univ.filter (fun j : Fin k => 0 < (a j).val), 1 := by simp
              _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin k => 0 < (a j).val), (a j).val :=
                  Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2
              _ ≤ ∑ j : Fin k, (a j).val :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ _)
              _ = A := hsumA
          calc ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)
              = ∏ j ∈ Finset.univ.filter (fun j : Fin k => 0 < (a j).val),
                  ((n - 1).descFactorial (a j).val : ℝ) := by
                symm; apply Finset.prod_subset (Finset.subset_univ _)
                intro j _ hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
                simp [hj]
            _ ≤ ∏ _j ∈ Finset.univ.filter (fun j : Fin k => 0 < (a j).val), ((n - 1).factorial : ℝ) :=
                Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => by
                  have hdf : (n - 1).descFactorial (a j).val ≤ (n - 1).factorial := by
                    have hle : (a j).val ≤ n - 1 := by have := (a j).2; omega
                    have hmul := descFactorial_mul_fact_sub hle
                    have hpos := Nat.factorial_pos (n - 1 - (a j).val)
                    nlinarith
                  exact_mod_cast hdf
            _ = ((n - 1).factorial : ℝ) ^ (Finset.univ.filter fun j : Fin k => 0 < (a j).val).card := by
                simp [Finset.prod_const]
            _ ≤ ((n - 1).factorial : ℝ) ^ A :=
                pow_le_pow_right₀ (by exact_mod_cast Nat.factorial_pos (n - 1)) hsupp
        have hS2_card : ((S2 k).card : ℝ) ≤ (A : ℝ) * (n : ℝ) ^ A * (k : ℝ) ^ (A - 1) := by
          have hsupp_lt : ∀ a ∈ S2 k, (Finset.univ.filter fun j : Fin k => 0 < (a j).val).card < A := by
            intro a ha
            rcases Finset.mem_filter.1 ha with ⟨haS, hnot⟩
            have hsumA : ∑ j, (a j).val = A := (Finset.mem_filter.1 haS).2
            push Not at hnot; rcases hnot with ⟨j₀, hj₀⟩
            let T := Finset.univ.filter fun j : Fin k => 0 < (a j).val
            have hj0T : j₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
            have h1 : T.card + 1 ≤ ∑ j ∈ T, (a j).val := by
              rw [← Finset.add_sum_erase _ _ hj0T, ← Finset.card_erase_add_one hj0T]
              have hrest : (T.erase j₀).card ≤ ∑ j ∈ T.erase j₀, (a j).val := by
                calc (T.erase j₀).card = ∑ _j ∈ T.erase j₀, 1 := by simp
                  _ ≤ ∑ j ∈ T.erase j₀, (a j).val := Finset.sum_le_sum fun j hj =>
                      (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2
              omega
            have h2 : ∑ j ∈ T, (a j).val ≤ A := by
              rw [← hsumA]; exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            change T.card < A; omega
          let Supp := (Finset.range A).biUnion fun s => (Finset.univ : Finset (Fin k)).powersetCard s
          have hmap : ∀ a ∈ S2 k, (Finset.univ.filter fun j : Fin k => 0 < (a j).val) ∈ Supp := by
            intro a ha
            exact Finset.mem_biUnion.2 ⟨_, Finset.mem_range.2 (hsupp_lt a ha),
              Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩⟩
          have hfib : ∀ T ∈ Supp,
              ((S2 k).filter fun a => (Finset.univ.filter fun j : Fin k => 0 < (a j).val) = T).card ≤ n ^ A := by
            intro T hT
            rcases Finset.mem_biUnion.1 hT with ⟨s, hs, hTs⟩
            have hTc : T.card = s := (Finset.mem_powersetCard.1 hTs).2
            have hsA : s ≤ A := le_of_lt (Finset.mem_range.1 hs)
            have hinj : ((S2 k).filter fun a => (Finset.univ.filter fun j : Fin k => 0 < (a j).val) = T).card ≤
                Fintype.card (T → Fin n) := by
              rw [← Fintype.card_coe]
              refine Fintype.card_le_of_injective (fun a => fun j : T => a.1 j.1) ?_
              rintro ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ heq
              apply Subtype.ext; funext j
              have hT1 := (Finset.mem_filter.1 ha₁).2
              have hT2 := (Finset.mem_filter.1 ha₂).2
              by_cases hj : j ∈ T
              · exact congrFun heq ⟨j, hj⟩
              · have h01 : (a₁ j).val = 0 := by
                  have : j ∉ Finset.univ.filter (fun j : Fin k => 0 < (a₁ j).val) := by rwa [hT1]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at this
                  exact this
                have h02 : (a₂ j).val = 0 := by
                  have : j ∉ Finset.univ.filter (fun j : Fin k => 0 < (a₂ j).val) := by rwa [hT2]
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at this
                  exact this
                exact Fin.ext (h01.trans h02.symm)
            calc _ ≤ Fintype.card (T → Fin n) := hinj
              _ = n ^ T.card := by simp
              _ = n ^ s := by rw [hTc]
              _ ≤ n ^ A := Nat.pow_le_pow_right (by omega) hsA
          have hSupp_card : Supp.card ≤ A * k ^ (A - 1) := by
            calc Supp.card ≤ ∑ s ∈ Finset.range A, ((Finset.univ : Finset (Fin k)).powersetCard s).card :=
                  Finset.card_biUnion_le
              _ = ∑ s ∈ Finset.range A, k.choose s := by simp
              _ ≤ ∑ _s ∈ Finset.range A, k ^ (A - 1) := by
                  refine Finset.sum_le_sum fun s hs => ?_
                  have hs' : s ≤ A - 1 := by have := Finset.mem_range.1 hs; omega
                  have hch_le : k.choose s ≤ k ^ s := by
                    have h1 := Nat.descFactorial_le_pow k s
                    have h2 := Nat.descFactorial_eq_factorial_mul_choose k s
                    have h3 := Nat.factorial_pos s
                    nlinarith
                  exact hch_le.trans (Nat.pow_le_pow_right hk1 hs')
              _ = A * k ^ (A - 1) := by simp
          have hnat : (S2 k).card ≤ A * n ^ A * k ^ (A - 1) := by
            have hfilt : (S2 k).card =
                ((S2 k).filter fun a => (Finset.univ.filter fun j : Fin k => 0 < (a j).val) ∈ Supp).card := by
              congr 1; symm; exact Finset.filter_true_of_mem hmap
            rw [hfilt, ← Finset.sum_card_fiberwise_eq_card_filter (s := S2 k) (t := Supp)
              (g := fun a => Finset.univ.filter fun j : Fin k => 0 < (a j).val)]
            calc (∑ T ∈ Supp, ((S2 k).filter fun a => (Finset.univ.filter fun j : Fin k => 0 < (a j).val) = T).card)
                ≤ ∑ _T ∈ Supp, n ^ A := Finset.sum_le_sum hfib
              _ = Supp.card * n ^ A := by simp
              _ ≤ (A * k ^ (A - 1)) * n ^ A := Nat.mul_le_mul_right _ hSupp_card
              _ = A * n ^ A * k ^ (A - 1) := by ring
          exact_mod_cast hnat
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have hsum_nn : 0 ≤ ∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) :=
          Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
        have hden_pos : 0 < ∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ) :=
          Finset.prod_pos fun _ _ => by positivity
        rw [abs_of_nonneg hsum_nn, abs_of_pos hden_pos]
        have hnum_le : ∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ) ≤
            Bconst * (k : ℝ) ^ (A - 1) := by
          calc ∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)
              ≤ ∑ _a ∈ S2 k, ((n - 1).factorial : ℝ) ^ A := Finset.sum_le_sum hprod_le
            _ = ((S2 k).card : ℝ) * ((n - 1).factorial : ℝ) ^ A := by simp
            _ ≤ ((A : ℝ) * (n : ℝ) ^ A * (k : ℝ) ^ (A - 1)) * ((n - 1).factorial : ℝ) ^ A :=
                mul_le_mul_of_nonneg_right hS2_card (by positivity)
            _ = Bconst * (k : ℝ) ^ (A - 1) := by dsimp [Bconst]; ring
        calc (∑ a ∈ S2 k, ∏ j : Fin k, ((n - 1).descFactorial (a j).val : ℝ)) /
              (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))
            ≤ (Bconst * (k : ℝ) ^ (A - 1)) / (k : ℝ) ^ A :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = Bconst / (k : ℝ) := by
              have hkA : (k : ℝ) ^ A = (k : ℝ) ^ (A - 1) * (k : ℝ) := by
                conv_lhs => rw [show A = (A - 1) + 1 by omega, pow_succ]
              rw [hkA]
              have hne : (k : ℝ) ^ (A - 1) ≠ 0 := by positivity
              field_simp
      have hzero : Tendsto (fun k : ℕ => Bconst / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' ?_ hzero
      filter_upwards [eventually_ge_atTop 1] with k hk1
      rw [Real.norm_eq_abs]
      exact hbound k hk1
  have hAdd := hLim1.add hLim2
  rw [add_zero] at hAdd
  refine hAdd.congr fun k => ?_
  rw [hsplit k]; ring

theorem tendsto_S_exp (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun k : ℕ => ∑ A ∈ Finset.range ((n - 1) * k + 1),
        (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ)))
      atTop (𝓝 (Real.exp (-((n - 1 : ℕ) : ℝ)))) := by
  let M : ℝ := ((n - 1 : ℕ) : ℝ) ^ 2
  let t (k A : ℕ) : ℝ := (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))
  let L (A : ℕ) : ℝ := (-((n - 1 : ℕ) : ℝ)) ^ A / (A.factorial : ℝ)
  have hhasSum_L : HasSum L (Real.exp (-((n - 1 : ℕ) : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-((n - 1 : ℕ) : ℝ))
  have hhasSum_M : HasSum (fun A : ℕ => M ^ A / (A.factorial : ℝ)) (Real.exp M) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp M
  have ht_bound : ∀ k A : ℕ, 1 ≤ k → |t k A| ≤ M ^ A / (A.factorial : ℝ) := by
    intro k A hk1
    dsimp [t]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hden_pos : 0 < ∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ) :=
      Finset.prod_pos fun _ _ => by positivity
    rw [abs_of_nonneg (by positivity), abs_of_pos hden_pos]
    have hden_ge : (k : ℝ) ^ A ≤ ∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ) := by
      calc (k : ℝ) ^ A = ∏ _i ∈ Finset.range A, (k : ℝ) := by simp
        _ ≤ ∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => by push_cast; linarith)
    have hC := Csum_le_exp_term n k A
    calc (Csum n k A : ℝ) / (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))
        ≤ ((M * (k : ℝ)) ^ A / (A.factorial : ℝ)) / (k : ℝ) ^ A :=
          div_le_div₀ (by positivity) hC (by positivity) hden_ge
      _ = M ^ A / (A.factorial : ℝ) := by
          rw [mul_pow]
          have hne : (k : ℝ) ^ A ≠ 0 := by positivity
          field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick N so that both the L-partial sum is within ε/3 of exp(-(n-1)) and the M-tail is < ε/3
  have hL_lim := hhasSum_L.tendsto_sum_nat
  have hM_lim := hhasSum_M.tendsto_sum_nat
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hL_lim (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hM_lim (ε / 3) (by positivity)
  let N := max N₁ N₂
  have hL_close : |(∑ A ∈ Finset.range N, L A) - Real.exp (-((n - 1 : ℕ) : ℝ))| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ N (le_max_left _ _)
  have hM_tail : ∀ K : ℕ, N ≤ K →
      ∑ A ∈ Finset.Ico N K, M ^ A / (A.factorial : ℝ) < ε / 3 := by
    intro K hNK
    have h1 : ∑ A ∈ Finset.range K, M ^ A / (A.factorial : ℝ) ≤ Real.exp M :=
      sum_le_hasSum (Finset.range K) (fun _ _ => by positivity) hhasSum_M
    have h2 : |Real.exp M - ∑ A ∈ Finset.range N, M ^ A / (A.factorial : ℝ)| < ε / 3 := by
      simpa [Real.dist_eq, abs_sub_comm] using hN₂ N (le_max_right _ _)
    have h3 : 0 ≤ Real.exp M - ∑ A ∈ Finset.range N, M ^ A / (A.factorial : ℝ) :=
      sub_nonneg.2 (sum_le_hasSum (Finset.range N) (fun _ _ => by positivity) hhasSum_M)
    rw [abs_of_nonneg h3] at h2
    have hsplit_r : ∑ A ∈ Finset.range K, M ^ A / (A.factorial : ℝ) =
        (∑ A ∈ Finset.range N, M ^ A / (A.factorial : ℝ)) +
          ∑ A ∈ Finset.Ico N K, M ^ A / (A.factorial : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    linarith
  -- Finite prefix converges termwise
  have hPref : Tendsto (fun k : ℕ => ∑ A ∈ Finset.range N, t k A) atTop (𝓝 (∑ A ∈ Finset.range N, L A)) := by
    refine tendsto_finsetSum _ fun A _ => ?_
    have h := tendsto_Csum_term n A hn
    simpa [t, L, Nat.cast_sub (by omega : 1 ≤ n)] using h
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.1 hPref (ε / 3) (by positivity)
  refine ⟨max K₀ (max N 1), fun k hk => ?_⟩
  have hkK0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hkN : N ≤ (n - 1) * k + 1 := by
    have h1 : N ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
    have h2 : 1 ≤ n - 1 := by omega
    nlinarith
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
  have hsplit_t : ∑ A ∈ Finset.range ((n - 1) * k + 1), t k A =
      (∑ A ∈ Finset.range N, t k A) + ∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A := by
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun x hx1 hx2 => by
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega)]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  rw [Real.dist_eq, hsplit_t]
  have hpref_close : |(∑ A ∈ Finset.range N, t k A) - ∑ A ∈ Finset.range N, L A| < ε / 3 := by
    simpa [Real.dist_eq] using hK₀ k hkK0
  have htail_close : |∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A| < ε / 3 := by
    calc |∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A|
        ≤ ∑ A ∈ Finset.Ico N ((n - 1) * k + 1), |t k A| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ A ∈ Finset.Ico N ((n - 1) * k + 1), M ^ A / (A.factorial : ℝ) :=
          Finset.sum_le_sum fun A _ => ht_bound k A hk1
      _ < ε / 3 := hM_tail ((n - 1) * k + 1) hkN
  have htri : |(∑ A ∈ Finset.range N, t k A) + (∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A) -
      Real.exp (-((n - 1 : ℕ) : ℝ))| ≤
      |(∑ A ∈ Finset.range N, t k A) - ∑ A ∈ Finset.range N, L A| +
      |(∑ A ∈ Finset.range N, L A) - Real.exp (-((n - 1 : ℕ) : ℝ))| +
      |∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A| := by
    have := abs_add_le ((∑ A ∈ Finset.range N, t k A) - ∑ A ∈ Finset.range N, L A)
      (((∑ A ∈ Finset.range N, L A) - Real.exp (-((n - 1 : ℕ) : ℝ))) +
        ∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A)
    have h2 := abs_add_le ((∑ A ∈ Finset.range N, L A) - Real.exp (-((n - 1 : ℕ) : ℝ)))
      (∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A)
    have hrew : (∑ A ∈ Finset.range N, t k A) + (∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A) -
        Real.exp (-((n - 1 : ℕ) : ℝ)) =
        ((∑ A ∈ Finset.range N, t k A) - ∑ A ∈ Finset.range N, L A) +
        (((∑ A ∈ Finset.range N, L A) - Real.exp (-((n - 1 : ℕ) : ℝ))) +
          ∑ A ∈ Finset.Ico N ((n - 1) * k + 1), t k A) := by ring
    rw [hrew]; linarith
  linarith

/-! ### 6. Conjunct 2: Row asymptotics (`n > 1` fixed, `k → ∞`) -/

theorem conjunct2 (n : ℕ) (hn : 1 < n) :
    IsEquivalent atTop (fun k : ℕ => (h n k : ℝ))
      (fun k : ℕ => Real.sqrt n * ((n : ℝ) ^ n / (n - 1).factorial) ^ k *
        (k : ℝ) ^ ((n - 1) * k) / Real.exp (((n : ℝ) - 1) * (k + 1))) := by
  have hn2 : 2 ≤ n := hn
  let S : ℕ → ℝ := fun k => ∑ A ∈ Finset.range ((n - 1) * k + 1),
    (-1 : ℝ) ^ A * (Csum n k A : ℝ) / (∏ i ∈ Finset.range A, ((k + 1 + i : ℕ) : ℝ))
  let G : ℕ → ℝ := fun k => Real.sqrt n * ((n : ℝ) ^ n / (n - 1).factorial) ^ k *
    (k : ℝ) ^ ((n - 1) * k) / Real.exp (((n : ℝ) - 1) * (k + 1))
  rw [isEquivalent_iff_tendsto_one]
  · have hEq : ∀ᶠ k : ℕ in atTop,
        (h n k : ℝ) / G k =
          (Stirling.stirlingSeq (n * k) / Stirling.stirlingSeq k) *
            (Real.exp ((n - 1 : ℕ) : ℝ) * S k) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      rw [h_eq_stirling_sum n k (by omega)]
      rw [factorial_eq_stirling (n * k) (by nlinarith), factorial_eq_stirling k hk]
      dsimp only [G, S]
      have hnk_cast : ((n * k : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) := by push_cast; ring
      have hsqrt : Real.sqrt (2 * ((n * k : ℕ) : ℝ)) = Real.sqrt n * Real.sqrt (2 * k) := by
        rw [hnk_cast, show 2 * ((n : ℝ) * (k : ℝ)) = (n : ℝ) * (2 * (k : ℝ)) by ring,
          Real.sqrt_mul (by positivity)]
      have hpow_nk : (((n * k : ℕ) : ℝ) / Real.exp 1) ^ (n * k) =
          ((n : ℝ) ^ n) ^ k * ((k : ℝ) ^ ((n - 1) * k) * (k : ℝ) ^ k) /
            ((Real.exp 1) ^ ((n - 1) * k) * (Real.exp 1) ^ k) := by
        rw [hnk_cast, div_pow, mul_pow, pow_mul, ← pow_add, ← pow_add]
        have hadd : (n - 1) * k + k = n * k := by
          calc (n - 1) * k + k = (n - 1) * k + 1 * k := by ring
            _ = (n - 1 + 1) * k := (Nat.add_mul (n - 1) 1 k).symm
            _ = n * k := by rw [Nat.sub_add_cancel (by omega)]
        rw [hadd]
      have hexp1 : Real.exp (((n : ℝ) - 1) * ((k : ℝ) + 1)) =
          (Real.exp 1) ^ ((n - 1) * k) * Real.exp ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [show ((n : ℝ) - 1) * ((k : ℝ) + 1) = (((n - 1) * k : ℕ) : ℝ) * 1 + ((n : ℝ) - 1) by
          push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; ring]
        rw [Real.exp_add, ← Real.exp_nat_mul]
      have hpow_k : ((k : ℝ) / Real.exp 1) ^ k = (k : ℝ) ^ k / (Real.exp 1) ^ k := div_pow _ _ _
      rw [hsqrt, hpow_nk, hpow_k, hexp1, div_pow]
      have hne1 : Real.sqrt (2 * (k : ℝ)) ≠ 0 := by positivity
      have hne2 : Real.sqrt (n : ℝ) ≠ 0 := by positivity
      have hne3 : ((n : ℝ) ^ n) ^ k ≠ 0 := by positivity
      have hne4 : ((n - 1).factorial : ℝ) ^ k ≠ 0 := by positivity
      have hne5 : (k : ℝ) ^ ((n - 1) * k) ≠ 0 := by positivity
      have hne6 : (k : ℝ) ^ k ≠ 0 := by positivity
      have hne7 : (Real.exp 1) ^ ((n - 1) * k) ≠ 0 := by positivity
      have hne8 : (Real.exp 1) ^ k ≠ 0 := by positivity
      have hne9 : Real.exp ((n - 1 : ℕ) : ℝ) ≠ 0 := Real.exp_ne_zero _
      have hne10 : Stirling.stirlingSeq k ≠ 0 := by
        unfold Stirling.stirlingSeq; positivity
      field_simp
    have hLim : Tendsto (fun k : ℕ =>
        (Stirling.stirlingSeq (n * k) / Stirling.stirlingSeq k) *
          (Real.exp ((n - 1 : ℕ) : ℝ) * S k)) atTop (𝓝 1) := by
      have h1 := tendsto_stirlingSeq_mul n (by omega)
      have h2 := Stirling.tendsto_stirlingSeq_sqrt_pi
      have h12 : Tendsto (fun k : ℕ => Stirling.stirlingSeq (n * k) / Stirling.stirlingSeq k) atTop (𝓝 1) := by
        have := h1.div h2 (by positivity)
        rwa [div_self (by positivity : Real.sqrt Real.pi ≠ 0)] at this
      have h3 : Tendsto (fun k : ℕ => Real.exp ((n - 1 : ℕ) : ℝ) * S k) atTop (𝓝 1) := by
        have := (tendsto_S_exp n hn2).const_mul (Real.exp ((n - 1 : ℕ) : ℝ))
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      simpa using h12.mul h3
    exact hLim.congr' (hEq.mono fun _ h => h.symm)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := by positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    positivity

end OMA.A047909Proof

open OMA.A047909Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a047909.main :=
  ⟨conjunct1, conjunct2⟩
