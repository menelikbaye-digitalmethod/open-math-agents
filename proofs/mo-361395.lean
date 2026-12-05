import OMAStatements.S_mo_361395
import Mathlib

namespace OMA.S_mo_361395

private theorem w_main :
    ∀ (k d c : ℕ) (a : Fin k → ℕ), (∀ i, 1 ≤ a i) →
      (({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard : ℕ) : ℤ) =
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1) ^ A.card * (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ) := by
  intro k d c a ha
  classical
  let Sol : Finset (Fin k → ℕ) :=
    (Fintype.piFinset fun _ : Fin k => Finset.range (c + 1)).filter fun x => ∑ i, a i * x i = c
  have hmem_Sol : ∀ x : Fin k → ℕ, x ∈ Sol ↔ ∑ i, a i * x i = c := by
    intro x
    simp only [Sol, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hsum i
    have hle : a i * x i ≤ ∑ j, a j * x j :=
      Finset.single_le_sum (f := fun j => a j * x j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hxi : x i ≤ a i * x i := Nat.le_mul_of_pos_left (x i) (ha i)
    omega
  have hLHS : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard =
      (Sol.filter fun x => ∀ i, x i ≤ d).card := by
    have hset : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c} =
        ((Sol.filter fun x => ∀ i, x i ≤ d) : Set (Fin k → ℕ)) := by
      ext x
      simp [hmem_Sol, and_comm]
    rw [hset, Set.ncard_coe_finset]
  have hterm : ∀ A : Finset (Fin k),
      f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) =
        (Sol.filter fun y => ∀ i ∈ A, d + 1 ≤ y i).card := by
    intro A
    unfold f
    set m : ℤ := (c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)
    by_cases hm : m < 0
    · have hempty1 : {x : Fin k → ℕ | ((∑ i, a i * x i : ℕ) : ℤ) = m} = ∅ := by
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        change ((∑ i, a i * x i : ℕ) : ℤ) = m at hx
        have hnn : (0 : ℤ) ≤ ((∑ i, a i * x i : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
      have hempty2 : (Sol.filter fun y => ∀ i ∈ A, d + 1 ≤ y i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y hy hA
        have hyc : ∑ i, a i * y i = c := (hmem_Sol y).mp hy
        have hsub : (d + 1) * ∑ i ∈ A, a i ≤ ∑ i, a i * y i := by
          calc (d + 1) * ∑ i ∈ A, a i
              = ∑ i ∈ A, a i * (d + 1) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => mul_comm _ _
            _ ≤ ∑ i ∈ A, a i * y i := Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hA i hi)
            _ ≤ ∑ i ∈ Finset.univ, a i * y i :=
                Finset.sum_le_sum_of_subset (Finset.subset_univ A)
        have hcast : ((d + 1) * ∑ i ∈ A, (a i : ℤ)) ≤ (c : ℤ) := by
          rw [← hyc]
          exact_mod_cast hsub
        dsimp only [m] at hm
        linarith
      rw [hempty1, hempty2, Set.ncard_empty, Finset.card_empty]
    · push Not at hm
      set sA : ℕ := (d + 1) * ∑ i ∈ A, a i
      have hsA_le : sA ≤ c := by
        have : (sA : ℤ) ≤ (c : ℤ) := by
          dsimp only [m, sA] at hm ⊢
          push_cast
          linarith
        exact_mod_cast this
      let T : Finset (Fin k → ℕ) := Sol.filter fun y => ∀ i ∈ A, d + 1 ≤ y i
      let φ : (Fin k → ℕ) → (Fin k → ℕ) := fun x i => x i + if i ∈ A then d + 1 else 0
      let ψ : (Fin k → ℕ) → (Fin k → ℕ) := fun y i => y i - if i ∈ A then d + 1 else 0
      have hS_eq : {x : Fin k → ℕ | ((∑ i, a i * x i : ℕ) : ℤ) = m} = (ψ '' (T : Set (Fin k → ℕ))) := by
        ext x
        constructor
        · intro hx
          have hxnat : ∑ i, a i * x i + sA = c := by
            have hx' : ((∑ i, a i * x i : ℕ) : ℤ) = m := hx
            have hcast : ((∑ i, a i * x i + sA : ℕ) : ℤ) = (c : ℤ) := by
              dsimp only [m, sA] at hx' ⊢
              push_cast at hx' ⊢
              linarith
            exact_mod_cast hcast
          refine ⟨φ x, ?_, ?_⟩
          · simp only [Finset.mem_coe, T, Finset.mem_filter, hmem_Sol]
            refine ⟨?_, fun i hi => by simp [φ, hi]⟩
            calc ∑ i : Fin k, a i * (x i + if i ∈ A then d + 1 else 0)
                = (∑ i : Fin k, a i * x i) + ∑ i : Fin k, a i * (if i ∈ A then d + 1 else 0) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun i _ => mul_add _ _ _
              _ = (∑ i : Fin k, a i * x i) + sA := by
                  congr 1
                  simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, sA,
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => mul_comm _ _
              _ = c := hxnat
          · funext i
            simp [φ, ψ]
        · rintro ⟨y, hyT, rfl⟩
          simp only [Finset.mem_coe, T, Finset.mem_filter, hmem_Sol] at hyT
          rcases hyT with ⟨hyc, hyA⟩
          have hsum_add : (∑ i : Fin k, a i * ψ y i) + sA = c := by
            rw [← hyc]
            have hstep : ∀ i : Fin k, a i * ψ y i + a i * (if i ∈ A then d + 1 else 0) = a i * y i := by
              intro i
              by_cases hi : i ∈ A
              · simp only [ψ, hi, ↓reduceIte, ← mul_add, Nat.sub_add_cancel (hyA i hi)]
              · simp [ψ, hi]
            calc (∑ i : Fin k, a i * ψ y i) + sA
                = (∑ i : Fin k, a i * ψ y i) + ∑ i : Fin k, a i * (if i ∈ A then d + 1 else 0) := by
                  congr 1
                  simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, sA,
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => mul_comm _ _
              _ = ∑ i : Fin k, (a i * ψ y i + a i * (if i ∈ A then d + 1 else 0)) :=
                  (Finset.sum_add_distrib).symm
              _ = ∑ i : Fin k, a i * y i := Finset.sum_congr rfl fun i _ => hstep i
          show ((∑ i, a i * ψ y i : ℕ) : ℤ) = m
          have hcast : (((∑ i, a i * ψ y i) + sA : ℕ) : ℤ) = (c : ℤ) := by
            exact_mod_cast hsum_add
          dsimp only [m, sA] at hcast ⊢
          push_cast at hcast ⊢
          linarith
      have hinj : Set.InjOn ψ (T : Set (Fin k → ℕ)) := by
        intro y₁ hy₁ y₂ hy₂ h
        simp only [Finset.mem_coe, T, Finset.mem_filter] at hy₁ hy₂
        funext i
        have hi := congrFun h i
        dsimp only [ψ] at hi
        by_cases hA : i ∈ A
        · simp only [hA, ↓reduceIte] at hi
          have h1 := hy₁.2 i hA
          have h2 := hy₂.2 i hA
          omega
        · simp only [hA, ↓reduceIte, Nat.sub_zero] at hi
          exact hi
      rw [hS_eq, hinj.ncard_image, Set.ncard_coe_finset]
  rw [hLHS]
  calc ((Sol.filter fun x => ∀ i, x i ≤ d).card : ℤ)
      = ∑ y ∈ Sol, (if (Finset.univ.filter fun i => d + 1 ≤ y i) = ∅ then (1 : ℤ) else 0) := by
        rw [Finset.sum_boole]
        congr 1
        refine Finset.card_bij (fun x _ => x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          refine ⟨hx.1, ?_⟩
          rw [Finset.filter_eq_empty_iff]
          intro i _
          have := hx.2 i
          omega
        · intro _ _ _ _ h; exact h
        · intro y hy
          simp only [Finset.mem_filter, Finset.filter_eq_empty_iff] at hy ⊢
          refine ⟨y, ⟨hy.1, fun i => by have := hy.2 (Finset.mem_univ i); omega⟩, rfl⟩
    _ = ∑ y ∈ Sol, ∑ A ∈ (Finset.univ.filter fun i => d + 1 ≤ y i).powerset, (-1 : ℤ) ^ A.card := by
        refine Finset.sum_congr rfl fun y _ => ?_
        have hpow_sum : ∀ s : Finset (Fin k),
            (if s = ∅ then (1 : ℤ) else 0) = ∑ A ∈ s.powerset, (-1 : ℤ) ^ A.card := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
            rw [if_neg hne, Finset.powerset_insert]
            have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
              rw [Finset.disjoint_left]
              intro A hAs hAi
              rcases Finset.mem_image.mp hAi with ⟨B, _, rfl⟩
              exact ha (Finset.mem_powerset.mp hAs (Finset.mem_insert_self a B))
            rw [Finset.sum_union hdisj]
            have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset (Fin k))) := by
              intro B₁ hB₁ B₂ hB₂ h
              have h1 : a ∉ B₁ := fun hmem => ha (Finset.mem_powerset.mp hB₁ hmem)
              have h2 : a ∉ B₂ := fun hmem => ha (Finset.mem_powerset.mp hB₂ hmem)
              have he := congrArg (fun S => S.erase a) h
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using he
            rw [Finset.sum_image hinj]
            have hneg : ∑ B ∈ s.powerset, (-1 : ℤ) ^ (insert a B).card =
                -∑ B ∈ s.powerset, (-1 : ℤ) ^ B.card := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun B hB => ?_
              have haB : a ∉ B := fun hmem => ha (Finset.mem_powerset.mp hB hmem)
              rw [Finset.card_insert_of_notMem haB, pow_succ]
              ring
            rw [hneg, add_neg_cancel]
        exact hpow_sum _
    _ = ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℤ) ^ A.card * ((Sol.filter fun y => ∀ i ∈ A, d + 1 ≤ y i).card : ℤ) := by
        have h1 : ∀ y ∈ Sol,
            ∑ A ∈ (Finset.univ.filter fun i => d + 1 ≤ y i).powerset, (-1 : ℤ) ^ A.card =
              ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
                if ∀ i ∈ A, d + 1 ≤ y i then (-1 : ℤ) ^ A.card else 0 := by
          intro y _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext A
          simp only [Finset.mem_powerset, Finset.mem_filter, Finset.subset_univ, true_and]
          constructor
          · intro hsub i hi; exact (Finset.mem_filter.mp (hsub hi)).2
          · intro hall i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hall i hi⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1) ^ A.card * (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ) := by
        refine Finset.sum_congr rfl fun A _ => by rw [hterm A]

end OMA.S_mo_361395

theorem OMA.solution : type_of% @OMA.S_mo_361395.main := OMA.S_mo_361395.w_main
