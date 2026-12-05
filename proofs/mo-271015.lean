import OMAStatements.S_mo_271015
import Mathlib
open OMA.S_mo_271015
open scoped BigOperators
noncomputable section
private def ind {α : Type} (t : ℝ) (f : α → ℝ) (a : α) : ℝ := if t < f a then 1 else 0
private theorem grid (k : ℕ) (hk : 0 < k) (y : ℝ) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |y - (∑ j ∈ Finset.range k, if (j : ℝ) / k < y then (1 : ℝ) else 0) / k| ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  let n := ⌈y * (k : ℝ)⌉₊
  have hn : n ≤ k := by
    apply Nat.ceil_le.mpr
    simpa using (mul_le_mul_of_nonneg_right hy.2 hk'.le)
  have he : ∀ j : ℕ, (j : ℝ) / k < y ↔ j < n := by
    intro j
    rw [div_lt_iff₀ hk', Nat.lt_ceil]
  have hs : (∑ j ∈ Finset.range k, if (j : ℝ) / k < y then (1 : ℝ) else 0) = n := by
    simp_rw [he]
    rw [← Finset.sum_filter]
    have hf : (Finset.range k).filter (· < n) = Finset.range n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf]
    simp
  rw [hs, abs_le]
  have h₁ : y * k ≤ n := Nat.le_ceil _
  have h₂ : (n : ℝ) < y * k + 1 := Nat.ceil_lt_add_one (mul_nonneg hy.1 hk'.le)
  constructor <;> field_simp <;> nlinarith
private theorem score_bdd {α : Type} {m : ℕ} (hm : 0 < m) (x : Fin m → α)
    (s : Fin m → Bool) (F : Set (α → ℝ))
    (hF : ∀ f ∈ F, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : BddAbove (score x s '' F) := by
  refine ⟨1, ?_⟩
  rintro z ⟨f, hf, rfl⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold score
  apply (div_le_iff₀ hm').2
  calc
    _ ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      have h := hF f hf (x i)
      cases s i <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] <;> linarith [h.1, h.2]
    _ = _ := by simp
 theorem OMA.solution : type_of% @OMA.S_mo_271015.main := by
  classical
  intro C _ hbin α F d m hne hF hd hm x
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let G (t : ℝ) := ind t '' F
  have hGne (t : ℝ) : (G t).Nonempty := hne.image _
  have hG01 (t : ℝ) : ∀ g ∈ G t, ∀ a, g a = 0 ∨ g a = 1 := by
    rintro g ⟨f, hf, rfl⟩ a
    unfold ind
    split <;> simp
  have hGvc (t : ℝ) : VCBound (G t) d := by
    intro S hS
    apply hd S
    refine ⟨fun _ => t, ?_⟩
    intro A hA
    obtain ⟨g, ⟨f, hf, rfl⟩, hg⟩ := hS A hA
    refine ⟨f, hf, fun a ha => (hg a ha).trans ?_⟩
    simp only [ind]
    split <;> simp_all
  have hGb (t : ℝ) : ∀ g ∈ G t, ∀ a, g a ∈ Set.Icc (0 : ℝ) 1 := by
    intro g hg a
    rcases hG01 t g hg a with hzero | hone
    · rw [hzero]; constructor <;> norm_num
    · rw [hone]; constructor <;> norm_num
  have hmain (k : ℕ) (hk : 0 < k) : rad x F ≤ C * Real.sqrt ((d : ℝ) / m) + 1 / k := by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    let t (j : ℕ) : ℝ := (j : ℝ) / k
    let M (s : Fin m → Bool) (j : ℕ) := sSup (score x s '' G (t j))
    have hpoint (s : Fin m → Bool) : sSup (score x s '' F) ≤
        (∑ j ∈ Finset.range k, M s j) / k + 1 / k := by
      apply csSup_le (hne.image _)
      rintro z ⟨f, hf, rfl⟩
      let q (a : α) := (∑ j ∈ Finset.range k, ind (t j) f a) / k
      have hq (a : α) : |f a - q a| ≤ 1 / k := grid k hk _ (hF f hf a)
      have happrox : score x s f ≤ score x s q + 1 / k := by
        have hh : score x s f - score x s q ≤ 1 / k := by
          unfold score
          rw [← sub_div, ← Finset.sum_sub_distrib]
          apply (div_le_iff₀ hm').2
          calc
            _ ≤ ∑ _i : Fin m, (1 : ℝ) / k := Finset.sum_le_sum fun i _ => by
              have h := abs_le.mp (hq (x i))
              cases s i <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul] <;> linarith [h.1, h.2]
            _ = _ := by simp [mul_comm]
        linarith
      have hlinear : score x s q = (∑ j ∈ Finset.range k, score x s (ind (t j) f)) / k := by
        simp only [score, q, Finset.sum_div, mul_div_assoc, Finset.mul_sum]
        simp_rw [div_right_comm (c := (m : ℝ))]
        rw [Finset.sum_comm]
      rw [hlinear] at happrox
      refine happrox.trans (add_le_add_left (div_le_div_of_nonneg_right (Finset.sum_le_sum ?_) hk'.le) _)
      intro j hj
      exact le_csSup (score_bdd hm x s _ (hGb (t j))) ⟨ind (t j) f, ⟨f, hf, rfl⟩, rfl⟩
    let N : ℝ := Fintype.card (Fin m → Bool)
    have hN : 0 < N := by dsimp [N]; positivity
    have havg (j : ℕ) : (∑ s : Fin m → Bool, M s j) / N ≤ C * Real.sqrt ((d : ℝ) / m) :=
      hbin α (G (t j)) d m (hGne _) (hG01 _) (hGvc _) hm x
    change (∑ s : Fin m → Bool, sSup (score x s '' F)) / N ≤ _
    calc
      _ ≤ (∑ s : Fin m → Bool, ((∑ j ∈ Finset.range k, M s j) / k + 1 / k)) / N :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => hpoint s) hN.le
      _ = (∑ j ∈ Finset.range k, ((∑ s : Fin m → Bool, M s j) / N)) / k + 1 / k := by
        rw [Finset.sum_add_distrib, add_div]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (∑ s : Fin m → Bool, (∑ j ∈ Finset.range k, M s j) / k) / N + N * (1 / k) / N = _
        rw [← Finset.sum_div, Finset.sum_comm, div_right_comm, Finset.sum_div]
        field_simp
      _ ≤ _ := by
        apply add_le_add_left
        calc
          _ ≤ (∑ _j ∈ Finset.range k, C * Real.sqrt ((d : ℝ) / m)) / k :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => havg j) hk'.le
          _ = _ := by simp [hk'.ne', mul_div_cancel_left₀]
  by_contra! hn
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (1 / (rad x F - C * Real.sqrt ((d : ℝ) / m))))
  have hk₀ : (0 : ℝ) < k := lt_of_le_of_lt (le_max_left _ _) hk
  have hk₁ : 1 / (rad x F - C * Real.sqrt ((d : ℝ) / m)) < k := lt_of_le_of_lt (le_max_right _ _) hk
  have hh := (div_lt_iff₀ (sub_pos.mpr hn)).1 hk₁
  have hh' := (div_lt_iff₀ hk₀).2 (by simpa [mul_comm] using hh : (1 : ℝ) < (rad x F - C * Real.sqrt ((d : ℝ) / m)) * k)
  linarith [hmain k (by exact_mod_cast hk₀)]
