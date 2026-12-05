import OMAStatements.S_mo_70357

namespace OMA.P_mo_70357

open Finset

private lemma exists_cover_one {n m t s : ℕ} (hm : 0 < m) (htm : t ≤ m)
    (X : Finset (Fin n)) (hX0 : t = 0 → X = ∅) (hX : X.card * (m - t + 1) ≤ m * s) :
    ∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), t ≤ I.card → X ⊆ I.biUnion S := by
  classical
  by_cases ht0 : t = 0
  · refine ⟨fun _ => ∅, fun _ => by simp, fun _ _ => ?_⟩
    simp [hX0 ht0]
  · set k := X.card
    set w := m - t + 1
    have hw1 : 1 ≤ w := by omega
    have hwm : w ≤ m := by omega
    let e : Fin k ≃ X := X.equivFin.symm
    let idx (p : Fin k × Fin w) : ℕ := p.1.val * w + p.2.val
    let S (i : Fin m) : Finset (Fin n) :=
      (univ.filter (fun p : Fin k × Fin w => idx p % m = i.val)).image (fun p => (e p.1).val)
    refine ⟨S, fun i => ?_, fun I hI a ha => ?_⟩
    · refine (card_image_le).trans ?_
      have hle : (univ.filter (fun p : Fin k × Fin w => idx p % m = i.val)).card ≤
          (Finset.range s).card := by
        refine card_le_card_of_injOn (fun p => idx p / m) (fun p _ => ?_) (fun p hp q hq hpq => ?_)
        · simp only [mem_coe, mem_range]
          have hlt : idx p < m * s := by
            have h1 : idx p < (p.1.val + 1) * w := by
              change p.1.val * w + p.2.val < (p.1.val + 1) * w
              nlinarith [p.2.isLt]
            have h2 : (p.1.val + 1) * w ≤ k * w := Nat.mul_le_mul_right w p.1.isLt
            exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hX
          exact (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [mul_comm] using hlt)
        · rw [mem_coe, mem_filter] at hp hq
          dsimp only at hpq
          have hidx : idx p = idx q := by
            rw [← Nat.div_add_mod (idx p) m, ← Nat.div_add_mod (idx q) m, hpq, hp.2, hq.2]
          have h1 : p.1.val = q.1.val := by
            change p.1.val * w + p.2.val = q.1.val * w + q.2.val at hidx
            nlinarith [p.2.isLt, q.2.isLt]
          have h2 : p.2.val = q.2.val := by
            change p.1.val * w + p.2.val = q.1.val * w + q.2.val at hidx
            nlinarith
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      simpa using hle
    · let r : Fin k := X.equivFin ⟨a, ha⟩
      have her : (e r).val = a := by
        simp [e, r]
      let g (q : Fin w) : Fin m := ⟨(r.val * w + q.val) % m, Nat.mod_lt _ hm⟩
      have hg_inj : Function.Injective g := by
        intro q₁ q₂ hq
        have hmod : Nat.ModEq m (r.val * w + q₁.val) (r.val * w + q₂.val) :=
          congrArg Fin.val hq
        have hmod' : Nat.ModEq m q₁.val q₂.val := hmod.add_left_cancel' (r.val * w)
        change q₁.val % m = q₂.val % m at hmod'
        rw [Nat.mod_eq_of_lt (lt_of_lt_of_le q₁.isLt hwm),
            Nat.mod_eq_of_lt (lt_of_lt_of_le q₂.isLt hwm)] at hmod'
        exact Fin.ext hmod'
      let H : Finset (Fin m) := univ.image g
      have hHcard : H.card = w := by
        rw [card_image_of_injective _ hg_inj, card_univ, Fintype.card_fin]
      have hnotdisj : ¬ Disjoint H I := by
        intro hdisj
        have hu : (H ∪ I).card ≤ m := by
          simpa using card_le_univ (H ∪ I)
        rw [card_union_of_disjoint hdisj, hHcard] at hu
        omega
      obtain ⟨i, hiH, hiI⟩ := not_disjoint_iff.mp hnotdisj
      obtain ⟨q, -, rfl⟩ := mem_image.mp hiH
      refine mem_biUnion.mpr ⟨g q, hiI, mem_image.mpr ⟨(r, q), ?_, her⟩⟩
      simp [idx, g]

theorem main_proof : ∀ (n m : ℕ), 0 < n → 0 < m → ∀ (ε : ℝ),
    0 ≤ ε → ε < 1 / 2 → ∀ (A B : Finset (Fin n)) (s : ℕ),
    let t := ⌈ε * (m : ℝ)⌉₊
    (∃ S : Fin m → Finset (Fin n), (∀ i, (S i).card ≤ s) ∧
      ∀ I : Finset (Fin m), ε * (m : ℝ) ≤ (I.card : ℝ) → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S) ↔
      (t = 0 → A = ∅ ∨ B = ∅) ∧ min A.card B.card * (m - t + 1) ≤ m * s := by
  classical
  intro n m _ hm ε _ hε1 A B s
  dsimp only
  set t := ⌈ε * (m : ℝ)⌉₊
  have htm : t ≤ m := Nat.ceil_le.mpr (by nlinarith [show (0 : ℝ) < m by exact_mod_cast hm])
  constructor
  · rintro ⟨S, hcard, hcov⟩
    have hcov' : ∀ I : Finset (Fin m), t ≤ I.card → A ⊆ I.biUnion S ∨ B ⊆ I.biUnion S :=
      fun I hI => hcov I (Nat.ceil_le.mp hI)
    have ht0_imp : t = 0 → A = ∅ ∨ B = ∅ := by
      intro ht0
      simpa using hcov' ∅ (by simp [ht0])
    refine ⟨ht0_imp, ?_⟩
    by_cases ht0 : t = 0
    · rcases ht0_imp ht0 with rfl | rfl <;> simp
    · set k := min A.card B.card
      let C := A ∩ B
      let A' := A \ B
      let B' := B \ A
      have hCA : C.card + A'.card = A.card := card_inter_add_card_sdiff A B
      have hCB : C.card + B'.card = B.card := by
        simpa [C, B', inter_comm] using card_inter_add_card_sdiff B A
      let eC : Fin C.card ≃ C := C.equivFin.symm
      let eA : Fin A'.card ≃ A' := A'.equivFin.symm
      let eB : Fin B'.card ≃ B' := B'.equivFin.symm
      let a_fn (r : Fin k) : Fin n :=
        if h : r.val < C.card then (eC ⟨r.val, h⟩).val
        else (eA ⟨r.val - C.card, by omega⟩).val
      let b_fn (r : Fin k) : Fin n :=
        if h : r.val < C.card then (eC ⟨r.val, h⟩).val
        else (eB ⟨r.val - C.card, by omega⟩).val
      have ha_mem : ∀ r, a_fn r ∈ A := fun r => by
        dsimp only [a_fn]
        split_ifs with h
        · exact (mem_inter.mp (eC ⟨r.val, h⟩).2).1
        · exact (mem_sdiff.mp (eA ⟨r.val - C.card, by omega⟩).2).1
      have hb_mem : ∀ r, b_fn r ∈ B := fun r => by
        dsimp only [b_fn]
        split_ifs with h
        · exact (mem_inter.mp (eC ⟨r.val, h⟩).2).2
        · exact (mem_sdiff.mp (eB ⟨r.val - C.card, by omega⟩).2).1
      let P (r : Fin k) : Finset (Fin n) := {a_fn r, b_fn r}
      have hP_disj : ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂) := by
        intro r₁ r₂ hne
        rw [disjoint_left]
        intro x hx₁ hx₂
        have ha_ne_a : a_fn r₁ ≠ a_fn r₂ := by
          dsimp only [a_fn]
          by_cases h₁ : r₁.val < C.card <;> by_cases h₂ : r₂.val < C.card <;>
            simp only [h₁, h₂, ↓reduceDIte]
          · intro heq
            have hval := congrArg Fin.val (eC.injective (Subtype.ext heq))
            exact hne (Fin.ext hval)
          · intro heq
            have h1 : (eC ⟨r₁.val, h₁⟩).val ∈ B := (mem_inter.mp (eC ⟨r₁.val, h₁⟩).2).2
            have h2 : (eA ⟨r₂.val - C.card, by omega⟩).val ∉ B :=
              (mem_sdiff.mp (eA ⟨r₂.val - C.card, by omega⟩).2).2
            exact h2 (heq ▸ h1)
          · intro heq
            have h1 : (eA ⟨r₁.val - C.card, by omega⟩).val ∉ B :=
              (mem_sdiff.mp (eA ⟨r₁.val - C.card, by omega⟩).2).2
            have h2 : (eC ⟨r₂.val, h₂⟩).val ∈ B := (mem_inter.mp (eC ⟨r₂.val, h₂⟩).2).2
            exact h1 (heq.symm ▸ h2)
          · intro heq
            have hval := congrArg Fin.val (eA.injective (Subtype.ext heq))
            dsimp only at hval
            exact hne (Fin.ext (by omega))
        have hb_ne_b : b_fn r₁ ≠ b_fn r₂ := by
          dsimp only [b_fn]
          by_cases h₁ : r₁.val < C.card <;> by_cases h₂ : r₂.val < C.card <;>
            simp only [h₁, h₂, ↓reduceDIte]
          · intro heq
            have hval := congrArg Fin.val (eC.injective (Subtype.ext heq))
            exact hne (Fin.ext hval)
          · intro heq
            have h1 : (eC ⟨r₁.val, h₁⟩).val ∈ A := (mem_inter.mp (eC ⟨r₁.val, h₁⟩).2).1
            have h2 : (eB ⟨r₂.val - C.card, by omega⟩).val ∉ A :=
              (mem_sdiff.mp (eB ⟨r₂.val - C.card, by omega⟩).2).2
            exact h2 (heq ▸ h1)
          · intro heq
            have h1 : (eB ⟨r₁.val - C.card, by omega⟩).val ∉ A :=
              (mem_sdiff.mp (eB ⟨r₁.val - C.card, by omega⟩).2).2
            have h2 : (eC ⟨r₂.val, h₂⟩).val ∈ A := (mem_inter.mp (eC ⟨r₂.val, h₂⟩).2).1
            exact h1 (heq.symm ▸ h2)
          · intro heq
            have hval := congrArg Fin.val (eB.injective (Subtype.ext heq))
            dsimp only at hval
            exact hne (Fin.ext (by omega))
        have hab : ∀ u v : Fin k, u ≠ v → a_fn u ≠ b_fn v := by
          intro u v huv
          dsimp only [a_fn, b_fn]
          by_cases h₁ : u.val < C.card <;> by_cases h₂ : v.val < C.card <;>
            simp only [h₁, h₂, ↓reduceDIte]
          · intro heq
            have hval := congrArg Fin.val (eC.injective (Subtype.ext heq))
            exact huv (Fin.ext hval)
          · intro heq
            have h1 : (eC ⟨u.val, h₁⟩).val ∈ A := (mem_inter.mp (eC ⟨u.val, h₁⟩).2).1
            have h2 : (eB ⟨v.val - C.card, by omega⟩).val ∉ A :=
              (mem_sdiff.mp (eB ⟨v.val - C.card, by omega⟩).2).2
            exact h2 (heq ▸ h1)
          · intro heq
            have h1 : (eA ⟨u.val - C.card, by omega⟩).val ∉ B :=
              (mem_sdiff.mp (eA ⟨u.val - C.card, by omega⟩).2).2
            have h2 : (eC ⟨v.val, h₂⟩).val ∈ B := (mem_inter.mp (eC ⟨v.val, h₂⟩).2).2
            exact h1 (heq.symm ▸ h2)
          · intro heq
            have h1 : (eA ⟨u.val - C.card, by omega⟩).val ∉ B :=
              (mem_sdiff.mp (eA ⟨u.val - C.card, by omega⟩).2).2
            have h2 : (eB ⟨v.val - C.card, by omega⟩).val ∈ B :=
              (mem_sdiff.mp (eB ⟨v.val - C.card, by omega⟩).2).1
            exact h1 (heq.symm ▸ h2)
        simp only [P, mem_insert, mem_singleton] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
        · exact ha_ne_a h
        · exact hab r₁ r₂ hne h
        · exact hab r₂ r₁ hne.symm h.symm
        · exact hb_ne_b h
      have hhit : ∀ r : Fin k, m - t + 1 ≤
          (univ.filter (fun i : Fin m => ¬ Disjoint (S i) (P r))).card := by
        intro r
        let Z := univ.filter (fun i : Fin m => Disjoint (S i) (P r))
        have hZt : Z.card < t := by
          by_contra hlt
          have hge : t ≤ Z.card := Nat.le_of_not_lt hlt
          rcases hcov' Z hge with hA | hB
          · obtain ⟨i, hiZ, hia⟩ := mem_biUnion.mp (hA (ha_mem r))
            exact disjoint_left.mp (mem_filter.mp hiZ).2 hia (by simp [P])
          · obtain ⟨i, hiZ, hib⟩ := mem_biUnion.mp (hB (hb_mem r))
            exact disjoint_left.mp (mem_filter.mp hiZ).2 hib (by simp [P])
        have hsum : Z.card + (univ.filter (fun i : Fin m => ¬ Disjoint (S i) (P r))).card = m := by
          simp only [Z, card_filter, ← sum_add_distrib]
          calc ∑ i : Fin m, ((if Disjoint (S i) (P r) then 1 else 0) +
                  (if ¬ Disjoint (S i) (P r) then 1 else 0))
              = ∑ _i : Fin m, 1 := sum_congr rfl fun i _ => by by_cases h : Disjoint (S i) (P r) <;> simp [h]
            _ = m := by simp
        omega
      have hrow : ∀ i : Fin m,
          (univ.filter (fun r : Fin k => ¬ Disjoint (S i) (P r))).card ≤ (S i).card := by
        intro i
        let f (r : Fin k) : Fin n :=
          if h : ¬ Disjoint (S i) (P r) then (not_disjoint_iff.mp h).choose else a_fn r
        refine card_le_card_of_injOn f (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ heq => ?_)
        · rw [mem_coe, mem_filter] at hr
          simp only [f, dif_pos hr.2]
          exact (not_disjoint_iff.mp hr.2).choose_spec.1
        · rw [mem_coe, mem_filter] at hr₁ hr₂
          by_contra hne
          have h1 : f r₁ ∈ P r₁ := by
            simp only [f, dif_pos hr₁.2]
            exact (not_disjoint_iff.mp hr₁.2).choose_spec.2
          have h2 : f r₂ ∈ P r₂ := by
            simp only [f, dif_pos hr₂.2]
            exact (not_disjoint_iff.mp hr₂.2).choose_spec.2
          exact disjoint_left.mp (hP_disj r₁ r₂ hne) h1 (heq ▸ h2)
      have hswap : ∑ r : Fin k, (univ.filter (fun i : Fin m => ¬ Disjoint (S i) (P r))).card =
          ∑ i : Fin m, (univ.filter (fun r : Fin k => ¬ Disjoint (S i) (P r))).card := by
        simp only [card_filter]
        exact sum_comm
      calc k * (m - t + 1)
          = ∑ _r : Fin k, (m - t + 1) := by simp
        _ ≤ ∑ r : Fin k, (univ.filter (fun i : Fin m => ¬ Disjoint (S i) (P r))).card :=
            sum_le_sum fun r _ => hhit r
        _ = ∑ i : Fin m, (univ.filter (fun r : Fin k => ¬ Disjoint (S i) (P r))).card := hswap
        _ ≤ ∑ i : Fin m, (S i).card := sum_le_sum fun i _ => hrow i
        _ ≤ ∑ _i : Fin m, s := sum_le_sum fun i _ => hcard i
        _ = m * s := by simp
  · rintro ⟨ht0, hineq⟩
    by_cases hAB : A.card ≤ B.card
    · rw [min_eq_left hAB] at hineq
      have hA0 : t = 0 → A = ∅ := fun h => by
        rcases ht0 h with rfl | rfl
        · rfl
        · exact card_eq_zero.mp (by simpa using hAB)
      obtain ⟨S, hcard, hcov⟩ := exists_cover_one hm htm A hA0 hineq
      exact ⟨S, hcard, fun I hI => Or.inl (hcov I (Nat.ceil_le.mpr hI))⟩
    · have hBA : B.card ≤ A.card := by omega
      rw [min_eq_right hBA] at hineq
      have hB0 : t = 0 → B = ∅ := fun h => by
        rcases ht0 h with rfl | rfl
        · exact card_eq_zero.mp (by simpa using hBA)
        · rfl
      obtain ⟨S, hcard, hcov⟩ := exists_cover_one hm htm B hB0 hineq
      exact ⟨S, hcard, fun I hI => Or.inr (hcov I (Nat.ceil_le.mpr hI))⟩

end OMA.P_mo_70357

theorem OMA.solution : type_of% @OMA.S_mo_70357.main :=
  OMA.P_mo_70357.main_proof
