import OMAReductions.R_oeis_a351413_R1
import Mathlib

/-!
Constructive proof of oeis-a351413.R1.H1: the C2^3 XOR Latin stable-marriage instance of
order 8 has 268 stable matchings.
-/

private def xor8 (a b : Fin 8) : Fin 8 :=
  match a.val, b.val with
  | 0, x => ⟨x % 8, Nat.mod_lt _ (by decide)⟩
  | x, 0 => ⟨x % 8, Nat.mod_lt _ (by decide)⟩
  | 1, 1 => 0 | 1, 2 => 3 | 1, 3 => 2 | 1, 4 => 5 | 1, 5 => 4 | 1, 6 => 7 | 1, 7 => 6
  | 2, 1 => 3 | 2, 2 => 0 | 2, 3 => 1 | 2, 4 => 6 | 2, 5 => 7 | 2, 6 => 4 | 2, 7 => 5
  | 3, 1 => 2 | 3, 2 => 1 | 3, 3 => 0 | 3, 4 => 7 | 3, 5 => 6 | 3, 6 => 5 | 3, 7 => 4
  | 4, 1 => 5 | 4, 2 => 6 | 4, 3 => 7 | 4, 4 => 0 | 4, 5 => 1 | 4, 6 => 2 | 4, 7 => 3
  | 5, 1 => 4 | 5, 2 => 7 | 5, 3 => 6 | 5, 4 => 1 | 5, 5 => 0 | 5, 6 => 3 | 5, 7 => 2
  | 6, 1 => 7 | 6, 2 => 4 | 6, 3 => 5 | 6, 4 => 2 | 6, 5 => 3 | 6, 6 => 0 | 6, 7 => 1
  | 7, 1 => 6 | 7, 2 => 5 | 7, 3 => 4 | 7, 4 => 3 | 7, 5 => 2 | 7, 6 => 1 | 7, 7 => 0
  | _, _ => 0

private theorem xor8_symm : ∀ a b : Fin 8, xor8 a b = xor8 b a := by
  decide

private theorem xor8_invol : ∀ a b : Fin 8, xor8 a (xor8 a b) = b := by
  decide

private def rev8 (a : Fin 8) : Fin 8 :=
  ⟨7 - a.val, by omega⟩

private theorem rev8_invol : ∀ a : Fin 8, rev8 (rev8 a) = a := by
  decide

private def permXor (a : Fin 8) : Equiv.Perm (Fin 8) where
  toFun := xor8 a
  invFun := xor8 a
  left_inv := xor8_invol a
  right_inv := xor8_invol a

private def inst8 : OMA.S_oeis_a351413.Instance 8 :=
  (permXor, fun w => (permXor w).trans ⟨rev8, rev8, rev8_invol, rev8_invol⟩)

private theorem inst8_isLatin : OMA.S_oeis_a351413.IsLatin inst8 := by
  intro m w
  change (xor8 m w).val + (rev8 (xor8 w m)).val = 8 - 1
  rw [xor8_symm w m]
  simp only [rev8]
  omega

private def noBlockB (m wm j wj : Fin 8) : Bool :=
  !(xor8 m wj < xor8 m wm && xor8 j wj < xor8 m wj)

private theorem isStable_inst8_iff (μ : Equiv.Perm (Fin 8)) :
    OMA.S_oeis_a351413.IsStable inst8 μ ↔
      ∀ m j : Fin 8, noBlockB m (μ m) j (μ j) = true := by
  simp only [noBlockB, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    ← not_and_or]
  constructor
  · intro h m j ⟨hm, hj⟩
    apply h m (μ j)
    refine ⟨hm, ?_⟩
    simp only [inst8, Equiv.trans_apply, Equiv.coe_fn_mk, permXor, rev8,
      Equiv.symm_apply_apply]
    have hs1 : xor8 (μ j) j = xor8 j (μ j) := xor8_symm (μ j) j
    have hs2 : xor8 (μ j) m = xor8 m (μ j) := xor8_symm (μ j) m
    have h1 : (xor8 (μ j) j).val < 8 := (xor8 (μ j) j).isLt
    have h2 : (xor8 (μ j) m).val < 8 := (xor8 (μ j) m).isLt
    change 7 - (xor8 (μ j) m).val < 7 - (xor8 (μ j) j).val
    rw [hs1, hs2]
    change (xor8 j (μ j)).val < (xor8 m (μ j)).val at hj
    omega
  · intro h m w ⟨hm, hw⟩
    apply h m (μ.symm w)
    refine ⟨by simpa [inst8, permXor] using hm, ?_⟩
    simp only [inst8, Equiv.trans_apply, Equiv.coe_fn_mk, permXor, rev8,
      Equiv.apply_symm_apply] at hw ⊢
    have hs1 : xor8 w (μ.symm w) = xor8 (μ.symm w) w := xor8_symm w (μ.symm w)
    have hs2 : xor8 w m = xor8 m w := xor8_symm w m
    have h1 : (xor8 w (μ.symm w)).val < 8 := (xor8 w (μ.symm w)).isLt
    have h2 : (xor8 w m).val < 8 := (xor8 w m).isLt
    change 7 - (xor8 w m).val < 7 - (xor8 w (μ.symm w)).val at hw
    change (xor8 (μ.symm w) w).val < (xor8 m w).val
    rw [← hs1, ← hs2]
    omega

private def canExtend (m w : Fin 8) (acc : List (Fin 8 × Fin 8)) : Bool :=
  acc.all fun p => w != p.2 && noBlockB m w p.1 p.2 && noBlockB p.1 p.2 m w

private def sum8 (f : Fin 8 → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

private theorem sum8_eq (f : Fin 8 → ℕ) : sum8 f = ∑ w : Fin 8, f w := by
  simp [sum8, Fin.sum_univ_eight]

private def countAux : ℕ → List (Fin 8 × Fin 8) → ℕ
  | 0, _ => 1
  | n + 1, acc =>
    let m : Fin 8 := ⟨7 - n, by omega⟩
    sum8 fun w => if canExtend m w acc then countAux n ((m, w) :: acc) else 0

private theorem countAux_eq : countAux 8 [] = 268 := by
  rfl

private def GoodAcc (n : ℕ) (acc : List (Fin 8 × Fin 8)) : Prop :=
  n ≤ 8 ∧
  (∀ p ∈ acc, p.1.val < 8 - n) ∧
  (∀ j : Fin 8, j.val < 8 - n → ∃ w, (j, w) ∈ acc) ∧
  (∀ p ∈ acc, ∀ q ∈ acc, (p.1 = q.1 ↔ p.2 = q.2) ∧ noBlockB p.1 p.2 q.1 q.2 = true)

private theorem goodAcc_cons {n : ℕ} {acc : List (Fin 8 × Fin 8)}
    (hn : n + 1 ≤ 8) (hgood : GoodAcc (n + 1) acc) {w : Fin 8}
    (hext : canExtend ⟨7 - n, by omega⟩ w acc = true) :
    GoodAcc n ((⟨7 - n, by omega⟩, w) :: acc) := by
  rcases hgood with ⟨_, hlt, hcov, hpair⟩
  have hm_lt : (⟨7 - n, by omega⟩ : Fin 8).val < 8 - n := by simp; omega
  have hext' : ∀ p ∈ acc, w ≠ p.2 ∧ noBlockB ⟨7 - n, by omega⟩ w p.1 p.2 = true ∧
      noBlockB p.1 p.2 ⟨7 - n, by omega⟩ w = true := by
    intro p hp
    have := List.all_eq_true.mp hext p hp
    simpa [Bool.and_eq_true, bne_iff_ne, and_assoc] using this
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hm_lt
    · exact Nat.lt_trans (hlt p hp) (by omega)
  · intro j hj
    by_cases hjm : j.val = 7 - n
    · have hj' : j = ⟨7 - n, by omega⟩ := Fin.ext hjm
      rw [hj']
      exact ⟨w, List.mem_cons_self⟩
    · obtain ⟨wj, hwj⟩ := hcov j (by omega)
      exact ⟨wj, List.mem_cons_of_mem _ hwj⟩
  · intro p hp q hq
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · refine ⟨⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
      simp [noBlockB]
    · obtain ⟨hne, hnb, _⟩ := hext' q hq
      have hqm : (⟨7 - n, by omega⟩ : Fin 8) ≠ q.1 := by
        intro heq
        have := hlt q hq
        rw [← heq] at this
        simp at this
      exact ⟨⟨fun h => absurd h hqm, fun h => absurd h hne⟩, hnb⟩
    · obtain ⟨hne, _, hnb⟩ := hext' p hp
      have hpm : p.1 ≠ ⟨7 - n, by omega⟩ := by
        intro heq
        have := hlt p hp
        rw [heq] at this
        simp at this
      exact ⟨⟨fun h => absurd h hpm, fun h => absurd h.symm hne⟩, hnb⟩
    · exact hpair p hp q hq

private noncomputable def matchingFinset (acc : List (Fin 8 × Fin 8)) :
    Finset (Equiv.Perm (Fin 8)) := by
  classical
  exact Finset.univ.filter fun μ =>
    OMA.S_oeis_a351413.IsStable inst8 μ ∧ ∀ p ∈ acc, μ p.1 = p.2

private theorem matchingFinset_card :
    ∀ (n : ℕ) (acc : List (Fin 8 × Fin 8)),
      GoodAcc n acc → (matchingFinset acc).card = countAux n acc
  | 0, acc, hgood => by
    classical
    rcases hgood with ⟨_, _, hcov, hpair⟩
    have huniq : ∀ j : Fin 8, ∃! w : Fin 8, (j, w) ∈ acc := by
      intro j
      obtain ⟨w, hw⟩ := hcov j (by simp)
      exact ⟨w, hw, fun w' hw' => ((hpair (j, w') hw' (j, w) hw).1.mp rfl)⟩
    let f : Fin 8 → Fin 8 := fun j => Classical.choose (huniq j)
    have hf_mem : ∀ j, (j, f j) ∈ acc := fun j => (Classical.choose_spec (huniq j)).1
    have hf_inj : Function.Injective f := by
      intro j₁ j₂ heq
      exact (hpair (j₁, f j₁) (hf_mem j₁) (j₂, f j₂) (hf_mem j₂)).1.mpr heq
    let μ₀ : Equiv.Perm (Fin 8) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    have hμ₀_acc : ∀ p ∈ acc, μ₀ p.1 = p.2 := by
      intro p hp
      have := (Classical.choose_spec (huniq p.1)).2 p.2 hp
      exact this.symm
    have hμ₀_stab : OMA.S_oeis_a351413.IsStable inst8 μ₀ := by
      rw [isStable_inst8_iff]
      intro m j
      exact (hpair (m, μ₀ m) (by simpa [μ₀] using hf_mem m)
        (j, μ₀ j) (by simpa [μ₀] using hf_mem j)).2
    have hset : matchingFinset acc = {μ₀} := by
      ext μ
      simp only [matchingFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hacc⟩
        ext j
        exact congrArg Fin.val (hacc (j, μ₀ j) (by simpa [μ₀] using hf_mem j))
      · rintro rfl
        exact ⟨hμ₀_stab, hμ₀_acc⟩
    rw [hset, Finset.card_singleton]
    rfl
  | n + 1, acc, hgood => by
    classical
    have hn : n + 1 ≤ 8 := hgood.1
    let m : Fin 8 := ⟨7 - n, by omega⟩
    have hm_not : ∀ p ∈ acc, p.1 ≠ m := by
      intro p hp heq
      have := hgood.2.1 p hp
      rw [heq] at this
      simp [m] at this
    have hpart : matchingFinset acc =
        (Finset.univ.filter fun w : Fin 8 => canExtend m w acc = true).biUnion
          fun w => matchingFinset ((m, w) :: acc) := by
      ext μ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        matchingFinset, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨hstab, hacc⟩
        refine ⟨μ m, ?_, hstab, rfl, hacc⟩
        rw [canExtend, List.all_eq_true]
        intro p hp
        have hpm : p.1 ≠ m := hm_not p hp
        have hwp : μ m ≠ p.2 := by
          rw [← hacc p hp]
          exact μ.injective.ne hpm.symm
        have hnb := (isStable_inst8_iff μ).mp hstab
        have h1 : noBlockB m (μ m) p.1 p.2 = true := by
          rw [← hacc p hp]; exact hnb m p.1
        have h2 : noBlockB p.1 p.2 m (μ m) = true := by
          rw [← hacc p hp]; exact hnb p.1 m
        simp [hwp, h1, h2]
      · rintro ⟨w, _, hstab, _, hacc⟩
        exact ⟨hstab, hacc⟩
    have hdisj : Set.PairwiseDisjoint
        (↑(Finset.univ.filter fun w : Fin 8 => canExtend m w acc = true) : Set (Fin 8))
        fun w => matchingFinset ((m, w) :: acc) := by
      intro w₁ _ w₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro μ h₁ h₂
      simp only [matchingFinset, Finset.mem_filter, Finset.mem_univ, true_and,
        List.mem_cons, forall_eq_or_imp] at h₁ h₂
      exact hne (h₁.2.1.symm.trans h₂.2.1)
    rw [hpart, Finset.card_biUnion hdisj]
    have hsum : ∑ w ∈ Finset.univ.filter (fun w : Fin 8 => canExtend m w acc = true),
        (matchingFinset ((m, w) :: acc)).card =
        ∑ w : Fin 8, if canExtend m w acc = true then countAux n ((m, w) :: acc) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro w hw
      rw [Finset.mem_filter] at hw
      exact matchingFinset_card n ((m, w) :: acc) (goodAcc_cons hn hgood hw.2)
    rw [hsum, ← sum8_eq]
    rfl

theorem OMA.solution : OMA.R_oeis_a351413_R1.H1 := by
  classical
  refine ⟨inst8, inst8_isLatin, ?_⟩
  have hgood0 : GoodAcc 8 [] := by
    refine ⟨le_rfl, by simp, ?_, by simp⟩
    intro j hj
    simp at hj
  have hcard : (matchingFinset []).card = 268 := by
    rw [matchingFinset_card 8 [] hgood0, countAux_eq]
  rw [OMA.S_oeis_a351413.numStable, Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert hcard using 2
  ext μ
  simp [matchingFinset]
