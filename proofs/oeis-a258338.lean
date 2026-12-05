import OMAStatements.S_oeis_a258338

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators
open Filter Topology

namespace OEISA258338

/-! ## Section 1: Matrix permutation lower bound -/

private lemma card_filter_true_add_not {α : Type*} [Fintype α] [DecidableEq α] (f : α → Bool) :
    (Finset.univ.filter (fun x => f x = true)).card +
    (Finset.univ.filter (fun x => (!f x) = true)).card = Fintype.card α := by
  rw [← Finset.card_union_of_disjoint]
  · convert Finset.card_univ
    ext x; cases f x <;> simp
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    simp [hx1] at hx2

private lemma card_valid_perms_ge_aux :
    ∀ (k : ℕ) (M : Fin (k + 4) → Fin (k + 4) → Bool),
      (∀ i, (Finset.univ.filter (fun j => (!M i j) = true)).card ≤ 2) →
      (∀ j, (Finset.univ.filter (fun i => (!M i j) = true)).card ≤ 2) →
      (k + 2).factorial ≤
        2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin (k + 4)) => ∀ i, M i (π i) = true)).card
  | 0, M, hrow, hcol => by
    let t : Fin 4 → Finset (Fin 4) := fun i => Finset.univ.filter (fun j => M i j = true)
    have ht_card : ∀ i, 2 ≤ (t i).card := by
      intro i
      have hsum : (t i).card + (Finset.univ.filter (fun j : Fin 4 => (!M i j) = true)).card = 4 := by
        simpa [t] using card_filter_true_add_not (M i)
      have hr : (Finset.univ.filter (fun j : Fin 4 => (!M i j) = true)).card ≤ 2 := hrow i
      omega
    have hhall : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases h0 : s.card = 0
      · omega
      · by_cases h2 : s.card ≤ 2
        · obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
          have hsub : t i ⊆ s.biUnion t := Finset.subset_biUnion_of_mem t hi
          have := ht_card i
          have := Finset.card_le_card hsub
          omega
        · have h3 : 3 ≤ s.card := by omega
          have huniv : s.biUnion t = Finset.univ := by
            ext j
            simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
            by_contra hnot
            push Not at hnot
            have hsub : s ⊆ Finset.univ.filter (fun i => (!M i j) = true) := by
              intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              have hni := hnot i hi
              simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hni
              cases hM : M i j <;> simp_all
            have hle : s.card ≤ (Finset.univ.filter (fun i => (!M i j) = true)).card :=
              Finset.card_le_card hsub
            have hcj := hcol j
            omega
          rw [huniv, Finset.card_univ, Fintype.card_fin]
          exact Finset.card_le_univ s
    obtain ⟨f, hf_inj, hf_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hπ : π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ∀ i, M i (π i) = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have := hf_mem i
      simpa [t, π] using this
    have hpos : 1 ≤ (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ∀ i, M i (π i) = true)).card :=
      Finset.card_pos.mpr ⟨π, hπ⟩
    change 2 ≤ 2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin 4) => ∀ i, M i (π i) = true)).card
    omega
  | k + 1, M, hrow, hcol => by
    let S := Finset.univ.filter (fun π : Equiv.Perm (Fin (k + 5)) => ∀ i, M i (π i) = true)
    let J := Finset.univ.filter (fun j : Fin (k + 5) => M 0 j = true)
    have hJ : k + 3 ≤ J.card := by
      have hsum : J.card + (Finset.univ.filter (fun j : Fin (k + 5) => (!M 0 j) = true)).card = k + 5 := by
        simpa [J] using card_filter_true_add_not (M 0)
      have hr : (Finset.univ.filter (fun j : Fin (k + 5) => (!M 0 j) = true)).card ≤ 2 := hrow 0
      omega
    have hpart : ∑ j ∈ J, (S.filter (fun π => π 0 = j)).card = S.card := by
      rw [← Finset.card_eq_sum_card_fiberwise]
      intro π hπ
      simp only [Finset.mem_coe, S, J, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact hπ 0
    have hfiber : ∀ j ∈ J, (k + 2).factorial ≤ 2 * (S.filter (fun π => π 0 = j)).card := by
      intro j hj
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let g : Fin (k + 4) → Fin (k + 5) := fun r => (Equiv.swap 0 j) r.succ
      have hg_inj : Function.Injective g :=
        (Equiv.swap 0 j).injective.comp (Fin.succ_injective _)
      let M' : Fin (k + 4) → Fin (k + 4) → Bool := fun i r => M i.succ (g r)
      have hrow' : ∀ i, (Finset.univ.filter (fun r => (!M' i r) = true)).card ≤ 2 := by
        intro i
        have hsub : (Finset.univ.filter (fun r => (!M' i r) = true)).image g ⊆
            Finset.univ.filter (fun c => (!M i.succ c) = true) := by
          intro c hc
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          rcases hc with ⟨r, hr, rfl⟩
          exact hr
        calc (Finset.univ.filter (fun r => (!M' i r) = true)).card
            = ((Finset.univ.filter (fun r => (!M' i r) = true)).image g).card :=
              (Finset.card_image_of_injective _ hg_inj).symm
          _ ≤ (Finset.univ.filter (fun c => (!M i.succ c) = true)).card := Finset.card_le_card hsub
          _ ≤ 2 := hrow i.succ
      have hcol' : ∀ r, (Finset.univ.filter (fun i => (!M' i r) = true)).card ≤ 2 := by
        intro r
        have hsub : (Finset.univ.filter (fun i => (!M' i r) = true)).image Fin.succ ⊆
            Finset.univ.filter (fun c => (!M c (g r)) = true) := by
          intro c hc
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          rcases hc with ⟨i, hi, rfl⟩
          exact hi
        calc (Finset.univ.filter (fun i => (!M' i r) = true)).card
            = ((Finset.univ.filter (fun i => (!M' i r) = true)).image Fin.succ).card :=
              (Finset.card_image_of_injective _ (Fin.succ_injective _)).symm
          _ ≤ (Finset.univ.filter (fun c => (!M c (g r)) = true)).card := Finset.card_le_card hsub
          _ ≤ 2 := hcol (g r)
      have hIH := card_valid_perms_ge_aux k M' hrow' hcol'
      let S' := Finset.univ.filter (fun π' : Equiv.Perm (Fin (k + 4)) => ∀ i, M' i (π' i) = true)
      have hle : S'.card ≤ (S.filter (fun π => π 0 = j)).card := by
        let φ : Equiv.Perm (Fin (k + 4)) → Equiv.Perm (Fin (k + 5)) :=
          fun π' => Equiv.Perm.decomposeFin.symm (j, π')
        have hφ_inj : Function.Injective φ := fun a b hab => by
          have := Equiv.Perm.decomposeFin.symm.injective hab
          exact (Prod.mk.inj this).2
        have hφ_sub : S'.image φ ⊆ S.filter (fun π => π 0 = j) := by
          intro π hπ
          simp only [Finset.mem_image, S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
          rcases hπ with ⟨π', hπ', rfl⟩
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.cases ?_ ?_ i
            · simpa [φ] using hj
            · intro r
              simpa [φ, M', g] using hπ' r
          · simp [φ]
        calc S'.card = (S'.image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
          _ ≤ (S.filter (fun π => π 0 = j)).card := Finset.card_le_card hφ_sub
      exact hIH.trans (Nat.mul_le_mul_left 2 hle)
    calc (k + 3).factorial = (k + 3) * (k + 2).factorial := Nat.factorial_succ (k + 2)
      _ ≤ J.card * (k + 2).factorial := Nat.mul_le_mul_right _ hJ
      _ = ∑ _j ∈ J, (k + 2).factorial := by simp
      _ ≤ ∑ j ∈ J, 2 * (S.filter (fun π => π 0 = j)).card := Finset.sum_le_sum hfiber
      _ = 2 * ∑ j ∈ J, (S.filter (fun π => π 0 = j)).card := (Finset.mul_sum ..).symm
      _ = 2 * S.card := by rw [hpart]

private lemma card_valid_perms_ge (m : ℕ) (hm : 4 ≤ m) (M : Fin m → Fin m → Bool)
    (hrow : ∀ i, (Finset.univ.filter (fun j => (!M i j) = true)).card ≤ 2)
    (hcol : ∀ j, (Finset.univ.filter (fun i => (!M i j) = true)).card ≤ 2) :
    (m - 2).factorial ≤
      2 * (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => ∀ i, M i (π i) = true)).card := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa using card_valid_perms_ge_aux k M hrow hcol

/-! ## Section 2: Relating `a n` to circular binary patterns `B n` -/

private def NoThreeAdj (n : ℕ) (s : Fin (2 * n) → Bool) : Prop :=
  ∀ i j k : Fin (2 * n), j.val = (i.val + 1) % (2 * n) → k.val = (j.val + 1) % (2 * n) →
    ¬ (s i = s j ∧ s j = s k)

private noncomputable def B (n : ℕ) : Finset (Fin (2 * n) → Bool) := by
  classical
  exact Finset.univ.filter (fun s =>
    (Finset.univ.filter (fun i => s i = false)).card = n ∧ NoThreeAdj n s)

private abbrev Adj2n (n : ℕ) (i j : Fin (2 * n)) : Prop :=
  j.val = (i.val + 1) % (2 * n) ∨ i.val = (j.val + 1) % (2 * n)

private lemma card_adj2n_le_two (n : ℕ) (hn : 1 ≤ n) (x : Fin (2 * n))
    [DecidablePred (Adj2n n x)] :
    (Finset.univ.filter (fun y : Fin (2 * n) => Adj2n n x y)).card ≤ 2 := by
  let y₁ : Fin (2 * n) := ⟨(x.val + 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
  let y₂ : Fin (2 * n) := ⟨(x.val + 2 * n - 1) % (2 * n), Nat.mod_lt _ (by omega)⟩
  have hsub : Finset.univ.filter (fun y : Fin (2 * n) => Adj2n n x y) ⊆ {y₁, y₂} := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Adj2n] at hy
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hy with h1 | h2
    · left; exact Fin.ext h1
    · right
      apply Fin.ext
      change y.val = (x.val + 2 * n - 1) % (2 * n)
      have hx := x.isLt
      have hy' := y.isLt
      by_cases hy0 : y.val + 1 < 2 * n
      · rw [Nat.mod_eq_of_lt hy0] at h2
        have hEq : x.val + 2 * n - 1 = y.val + 2 * n := by omega
        rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt hy']
      · have hy_eq : y.val + 1 = 2 * n := by omega
        rw [hy_eq, Nat.mod_self] at h2
        have hEq : x.val + 2 * n - 1 = y.val := by omega
        rw [hEq, Nat.mod_eq_of_lt hy']
  calc (Finset.univ.filter (fun y : Fin (2 * n) => Adj2n n x y)).card
      ≤ ({y₁, y₂} : Finset (Fin (2 * n))).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

private def mkSeating {n : ℕ} (s : Fin (2 * n) → Bool)
    (σ₀ : {i // s i = false} ≃ Fin n) (σ₁ : {i // s i = true} ≃ Fin n) :
    Fin (2 * n) ≃ Fin n × Bool where
  toFun i := if h : s i = false then (σ₀ ⟨i, h⟩, false)
    else (σ₁ ⟨i, by cases hs : s i <;> simp_all⟩, true)
  invFun x := match x with
    | (u, false) => (σ₀.symm u).1
    | (u, true) => (σ₁.symm u).1
  left_inv i := by
    by_cases h : s i = false
    · simp [h]
    · simp [h]
  right_inv x := by
    rcases x with ⟨u, b⟩
    cases b
    · simp [(σ₀.symm u).2]
    · have h : ¬ s (σ₁.symm u).1 = false := by simp [(σ₁.symm u).2]
      simp [h]

private lemma mkSeating_snd {n : ℕ} (s : Fin (2 * n) → Bool)
    (σ₀ : {i // s i = false} ≃ Fin n) (σ₁ : {i // s i = true} ≃ Fin n) (i : Fin (2 * n)) :
    (mkSeating s σ₀ σ₁ i).2 = s i := by
  by_cases h : s i = false
  · simp [mkSeating, h]
  · cases hs : s i <;> simp [mkSeating, hs]

private lemma card_true_of_mem_B {n : ℕ} {s : Fin (2 * n) → Bool} (hs : s ∈ B n) :
    (Finset.univ.filter (fun i => s i = true)).card = n := by
  classical
  simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  have hsum := card_filter_true_add_not s
  have hneg : Finset.univ.filter (fun i => (!s i) = true) =
      Finset.univ.filter (fun i => s i = false) := by
    ext i; cases s i <;> simp
  rw [hneg, hs.1, Fintype.card_fin] at hsum
  omega

private lemma a_le_B_mul_fact_sq (n : ℕ) :
    OMA.S_oeis_a258338.a n ≤ (B n).card * (Nat.factorial n) ^ 2 := by
  classical
  rw [OMA.S_oeis_a258338.a, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let V := Finset.univ.filter (fun p : Fin (2 * n) ≃ Fin n × Bool => OMA.S_oeis_a258338.Valid n p)
  have hmap : ∀ p ∈ V, (fun i => (p i).2) ∈ B n := by
    intro p hp
    simp only [V, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, hp.2⟩
    let e : {i : Fin (2 * n) // (p i).2 = false} ≃ Fin n :=
      { toFun := fun ⟨i, _⟩ => (p i).1
        invFun := fun u => ⟨p.symm (u, false), by simp⟩
        left_inv := fun ⟨i, hi⟩ => by
          apply Subtype.ext
          change p.symm ((p i).1, false) = i
          have : ((p i).1, false) = p i := Prod.ext rfl hi.symm
          rw [this, p.symm_apply_apply]
        right_inv := fun u => by simp }
    rw [← Fintype.card_subtype]
    simpa using Fintype.card_congr e
  rw [Finset.card_eq_sum_card_fiberwise (fun p hp => hmap p (Finset.mem_coe.mp hp))]
  calc ∑ s ∈ B n, (V.filter (fun p => (fun i => (p i).2) = s)).card
      ≤ ∑ _s ∈ B n, (Nat.factorial n) ^ 2 := by
        apply Finset.sum_le_sum
        intro s hs
        have h0 : Fintype.card {i // s i = false} = n := by
          rw [Fintype.card_subtype]
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact hs.1
        have h1 : Fintype.card {i // s i = true} = n := by
          rw [Fintype.card_subtype]
          exact card_true_of_mem_B hs
        let Vs := V.filter (fun p => (fun i => (p i).2) = s)
        let F := ({i // s i = false} ≃ Fin n) × ({i // s i = true} ≃ Fin n)
        let ψ : Vs → F := fun ⟨p, hp⟩ =>
          have hps : ∀ i, (p i).2 = s i := fun i => congrFun (Finset.mem_filter.mp hp).2 i
          ( { toFun := fun ⟨i, _⟩ => (p i).1
              invFun := fun u => ⟨p.symm (u, false), by rw [← hps]; simp⟩
              left_inv := fun ⟨i, hi⟩ => by
                apply Subtype.ext
                change p.symm ((p i).1, false) = i
                have : ((p i).1, false) = p i := Prod.ext rfl (by rw [hps, hi])
                rw [this, p.symm_apply_apply]
              right_inv := fun u => by simp },
            { toFun := fun ⟨i, _⟩ => (p i).1
              invFun := fun u => ⟨p.symm (u, true), by rw [← hps]; simp⟩
              left_inv := fun ⟨i, hi⟩ => by
                apply Subtype.ext
                change p.symm ((p i).1, true) = i
                have : ((p i).1, true) = p i := Prod.ext rfl (by rw [hps, hi])
                rw [this, p.symm_apply_apply]
              right_inv := fun u => by simp } )
        have hψ_inj : Function.Injective ψ := by
          intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq
          apply Subtype.ext
          apply Equiv.ext
          intro i
          have hps₁ : (p₁ i).2 = s i := congrFun (Finset.mem_filter.mp hp₁).2 i
          have hps₂ : (p₂ i).2 = s i := congrFun (Finset.mem_filter.mp hp₂).2 i
          apply Prod.ext
          · cases hs_i : s i
            · have := congrArg (fun x => x.1 ⟨i, hs_i⟩) hEq
              simpa [ψ] using this
            · have := congrArg (fun x => x.2 ⟨i, hs_i⟩) hEq
              simpa [ψ] using this
          · rw [hps₁, hps₂]
        have hcardF : Fintype.card F = (Nat.factorial n) ^ 2 := by
          simp only [F, Fintype.card_prod]
          have e0 := Fintype.equivFinOfCardEq h0
          have e1 := Fintype.equivFinOfCardEq h1
          have c0 : Fintype.card ({i // s i = false} ≃ Fin n) = Nat.factorial n := by
            rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin n)))]
            simp [Fintype.card_perm]
          have c1 : Fintype.card ({i // s i = true} ≃ Fin n) = Nat.factorial n := by
            rw [Fintype.card_congr (Equiv.equivCongr e1 (Equiv.refl (Fin n)))]
            simp [Fintype.card_perm]
          rw [c0, c1, sq]
        calc Vs.card
            = Fintype.card Vs := (Fintype.card_coe Vs).symm
          _ ≤ Fintype.card F := Fintype.card_le_of_injective ψ hψ_inj
          _ = (Nat.factorial n) ^ 2 := hcardF
    _ = (B n).card * (Nat.factorial n) ^ 2 := by simp

private lemma B_mul_fact_le_two_a (n : ℕ) (hn : 4 ≤ n) :
    (B n).card * Nat.factorial n * (n - 2).factorial ≤ 2 * OMA.S_oeis_a258338.a n := by
  classical
  rw [OMA.S_oeis_a258338.a, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let V := Finset.univ.filter (fun p : Fin (2 * n) ≃ Fin n × Bool => OMA.S_oeis_a258338.Valid n p)
  have hmap : ∀ p ∈ V, (fun i => (p i).2) ∈ B n := by
    intro p hp
    simp only [V, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, hp.2⟩
    let e : {i : Fin (2 * n) // (p i).2 = false} ≃ Fin n :=
      { toFun := fun ⟨i, _⟩ => (p i).1
        invFun := fun u => ⟨p.symm (u, false), by simp⟩
        left_inv := fun ⟨i, hi⟩ => by
          apply Subtype.ext
          change p.symm ((p i).1, false) = i
          have : ((p i).1, false) = p i := Prod.ext rfl hi.symm
          rw [this, p.symm_apply_apply]
        right_inv := fun u => by simp }
    rw [← Fintype.card_subtype]
    simpa using Fintype.card_congr e
  rw [Finset.card_eq_sum_card_fiberwise (fun p hp => hmap p (Finset.mem_coe.mp hp)), Finset.mul_sum]
  calc (B n).card * Nat.factorial n * (n - 2).factorial
      = ∑ _s ∈ B n, Nat.factorial n * (n - 2).factorial := by simp [mul_assoc]
    _ ≤ ∑ s ∈ B n, 2 * (V.filter (fun p => (fun i => (p i).2) = s)).card := by
        apply Finset.sum_le_sum
        intro s hs
        have h0 : Fintype.card {i // s i = false} = n := by
          rw [Fintype.card_subtype]
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          exact hs.1
        have h1 : Fintype.card {i // s i = true} = n := by
          rw [Fintype.card_subtype]
          exact card_true_of_mem_B hs
        have hno3 : NoThreeAdj n s := (Finset.mem_filter.mp hs).2.2
        let e1 : Fin n ≃ {j // s j = true} := (Fintype.equivFinOfCardEq h1).symm
        let e0 : {i // s i = false} ≃ Fin n := Fintype.equivFinOfCardEq h0
        have hc0 : Fintype.card ({i // s i = false} ≃ Fin n) = Nat.factorial n := by
          rw [Fintype.card_congr (Equiv.equivCongr e0 (Equiv.refl (Fin n)))]
          simp [Fintype.card_perm]
        let Vs := V.filter (fun p => (fun i => (p i).2) = s)
        let proj₀ : Fin (2 * n) ≃ Fin n × Bool → ({i // s i = false} → Fin n) :=
          fun p i => (p i.1).1
        -- Count over all σ₀ : {i // s i = false} ≃ Fin n
        have hsum_σ₀ :
            ∑ σ₀ : ({i // s i = false} ≃ Fin n), (n - 2).factorial ≤ 2 * Vs.card := by
          have hdisj :
              ∑ σ₀ : ({i // s i = false} ≃ Fin n),
                (Vs.filter (fun p => ∀ i : {i // s i = false}, (p i.1).1 = σ₀ i)).card ≤ Vs.card := by
            have hbi :
                (Finset.univ.biUnion (fun σ₀ : ({i // s i = false} ≃ Fin n) =>
                  Vs.filter (fun p => ∀ i : {i // s i = false}, (p i.1).1 = σ₀ i))) ⊆ Vs := by
              intro p hp
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hp
              exact hp.choose_spec.1
            rw [← Finset.card_biUnion]
            · exact Finset.card_le_card hbi
            · intro σ₀ _ σ₀' _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro p hp₁ hp₂
              simp only [Finset.mem_filter] at hp₁ hp₂
              apply hne
              apply Equiv.ext
              intro i
              rw [← hp₁.2 i, hp₂.2 i]
          calc ∑ σ₀ : ({i // s i = false} ≃ Fin n), (n - 2).factorial
              ≤ ∑ σ₀ : ({i // s i = false} ≃ Fin n),
                  2 * (Vs.filter (fun p => ∀ i : {i // s i = false}, (p i.1).1 = σ₀ i)).card := by
                apply Finset.sum_le_sum
                intro σ₀ _
                let M : Fin n → Fin n → Bool :=
                  fun u v => !decide (Adj2n n (e1 u).1 (σ₀.symm v).1)
                have hrow : ∀ u, (Finset.univ.filter (fun v => (!M u v) = true)).card ≤ 2 := by
                  intro u
                  have hsub : (Finset.univ.filter (fun v => (!M u v) = true)).image (fun v => (σ₀.symm v).1) ⊆
                      Finset.univ.filter (fun y => Adj2n n (e1 u).1 y) := by
                    intro y hy
                    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, M,
                      Bool.not_not, decide_eq_true_eq] at hy ⊢
                    rcases hy with ⟨v, hv, rfl⟩
                    exact hv
                  have hinj : Function.Injective (fun v : Fin n => (σ₀.symm v).1) :=
                    Subtype.val_injective.comp σ₀.symm.injective
                  calc (Finset.univ.filter (fun v => (!M u v) = true)).card
                      = ((Finset.univ.filter (fun v => (!M u v) = true)).image (fun v => (σ₀.symm v).1)).card :=
                        (Finset.card_image_of_injective _ hinj).symm
                    _ ≤ (Finset.univ.filter (fun y => Adj2n n (e1 u).1 y)).card :=
                        Finset.card_le_card hsub
                    _ ≤ 2 := card_adj2n_le_two n (by omega) (e1 u).1
                have hcol : ∀ v, (Finset.univ.filter (fun u => (!M u v) = true)).card ≤ 2 := by
                  intro v
                  have hsub : (Finset.univ.filter (fun u => (!M u v) = true)).image (fun u => (e1 u).1) ⊆
                      Finset.univ.filter (fun y => Adj2n n (σ₀.symm v).1 y) := by
                    intro y hy
                    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, M,
                      Bool.not_not, decide_eq_true_eq] at hy ⊢
                    rcases hy with ⟨u, hu, rfl⟩
                    exact hu.symm
                  have hinj : Function.Injective (fun u : Fin n => (e1 u).1) :=
                    Subtype.val_injective.comp e1.injective
                  calc (Finset.univ.filter (fun u => (!M u v) = true)).card
                      = ((Finset.univ.filter (fun u => (!M u v) = true)).image (fun u => (e1 u).1)).card :=
                        (Finset.card_image_of_injective _ hinj).symm
                    _ ≤ (Finset.univ.filter (fun y => Adj2n n (σ₀.symm v).1 y)).card :=
                        Finset.card_le_card hsub
                    _ ≤ 2 := card_adj2n_le_two n (by omega) (σ₀.symm v).1
                have hperm := card_valid_perms_ge n hn M hrow hcol
                let P := Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ u, M u (π u) = true)
                let mkP : Equiv.Perm (Fin n) → Fin (2 * n) ≃ Fin n × Bool :=
                  fun π => mkSeating s σ₀ (e1.symm.trans π)
                have hmkP_inj : Function.Injective mkP := by
                  intro π₁ π₂ hEq
                  apply Equiv.ext
                  intro u
                  have := congrArg (fun p => (p (e1 u).1).1) hEq
                  have hnot : ¬ s (e1 u).1 = false := by simp [(e1 u).2]
                  simpa [mkP, mkSeating, hnot] using this
                have hmkP_sub : P.image mkP ⊆
                    Vs.filter (fun p => ∀ i : {i // s i = false}, (p i.1).1 = σ₀ i) := by
                  intro p hp
                  simp only [Finset.mem_image, P, Vs, V, Finset.mem_filter, Finset.mem_univ,
                    true_and] at hp ⊢
                  rcases hp with ⟨π, hπ, rfl⟩
                  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
                  · intro i j hij hEq
                    have hij_ne : i ≠ j := by
                      intro h
                      subst h
                      have hi := i.isLt
                      by_cases hlt : i.val + 1 < 2 * n
                      · rw [Nat.mod_eq_of_lt hlt] at hij; omega
                      · have : i.val + 1 = 2 * n := by omega
                        rw [this, Nat.mod_self] at hij; omega
                    cases hsi : s i <;> cases hsj : s j
                    · have h1 : (mkP π i).2 = (mkP π j).2 := by
                        rw [mkSeating_snd, mkSeating_snd, hsi, hsj]
                      exact hij_ne ((mkP π).injective (Prod.ext hEq h1))
                    · have hnot : ¬ s j = false := by simp [hsj]
                      simp only [mkP, mkSeating, Equiv.coe_fn_mk, hsi, hnot, ↓reduceDIte,
                        Equiv.trans_apply] at hEq
                      let u : Fin n := e1.symm ⟨j, hsj⟩
                      have hM := hπ u
                      simp only [M, Bool.not_eq_true', decide_eq_false_iff_not] at hM
                      apply hM
                      have he1u : (e1 u).1 = j := by simp [u]
                      have hσu : (σ₀.symm (π u)).1 = i := by
                        have : σ₀ ⟨i, hsi⟩ = π u := hEq
                        rw [← this, σ₀.symm_apply_apply]
                      rw [he1u, hσu]
                      exact Or.inr hij
                    · have hnot : ¬ s i = false := by simp [hsi]
                      simp only [mkP, mkSeating, Equiv.coe_fn_mk, hsj, hnot, ↓reduceDIte,
                        Equiv.trans_apply] at hEq
                      let u : Fin n := e1.symm ⟨i, hsi⟩
                      have hM := hπ u
                      simp only [M, Bool.not_eq_true', decide_eq_false_iff_not] at hM
                      apply hM
                      have he1u : (e1 u).1 = i := by simp [u]
                      have hσu : (σ₀.symm (π u)).1 = j := by
                        have : π u = σ₀ ⟨j, hsj⟩ := hEq
                        rw [this, σ₀.symm_apply_apply]
                      rw [he1u, hσu]
                      exact Or.inl hij
                    · have h1 : (mkP π i).2 = (mkP π j).2 := by
                        rw [mkSeating_snd, mkSeating_snd, hsi, hsj]
                      exact hij_ne ((mkP π).injective (Prod.ext hEq h1))
                  · intro i j k hij hjk
                    simp only [mkP, mkSeating_snd]
                    exact hno3 i j k hij hjk
                  · ext i; exact mkSeating_snd s σ₀ (e1.symm.trans π) i
                  · intro ⟨i, hi⟩
                    simp [mkP, mkSeating, hi]
                have hcardP : P.card ≤
                    (Vs.filter (fun p => ∀ i : {i // s i = false}, (p i.1).1 = σ₀ i)).card := by
                  calc P.card = (P.image mkP).card := (Finset.card_image_of_injective _ hmkP_inj).symm
                    _ ≤ _ := Finset.card_le_card hmkP_sub
                exact hperm.trans (Nat.mul_le_mul_left 2 hcardP)
            _ = 2 * ∑ σ₀ : ({i // s i = false} ≃ Fin n),
                  (Vs.filter (fun p => ∀ i : {i // s i = false}, (p i.1).1 = σ₀ i)).card :=
                (Finset.mul_sum ..).symm
            _ ≤ 2 * Vs.card := Nat.mul_le_mul_left 2 hdisj
        simpa [hc0] using hsum_σ₀

/-! ## Section 3: Compositions into {1, 2}, run-length encoding, and bounds on `(B n).card` -/

private def runLen (b : Bool) : ℕ := if b then 2 else 1

private def weight : List Bool → ℕ
  | [] => 0
  | b :: t => runLen b + weight t

private def comp12 : ℕ → Finset (List Bool)
  | 0 => {[]}
  | 1 => {[false]}
  | n + 2 => (comp12 (n + 1)).image (false :: ·) ∪ (comp12 n).image (true :: ·)

private lemma card_comp12 : ∀ n : ℕ, (comp12 n).card = Nat.fib (n + 1)
  | 0 => by simp [comp12]
  | 1 => by simp [comp12]
  | n + 2 => by
    simp only [comp12]
    have hdisj : Disjoint ((comp12 (n + 1)).image (false :: ·)) ((comp12 n).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      simp only [Finset.mem_image] at hl₁ hl₂
      rcases hl₁ with ⟨_, _, rfl⟩
      rcases hl₂ with ⟨_, _, h⟩
      exact Bool.noConfusion (List.cons.inj h).1
    rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
        card_comp12 (n + 1), card_comp12 n]
    have hfib : Nat.fib (n + 2 + 1) = Nat.fib (n + 1) + Nat.fib (n + 1 + 1) := Nat.fib_add_two
    omega

private lemma mem_comp12 : ∀ (n : ℕ) (l : List Bool), l ∈ comp12 n ↔ weight l = n
  | 0, [] => by simp [comp12, weight]
  | 0, b :: t => by cases b <;> simp [comp12, weight, runLen]
  | 1, [] => by simp [comp12, weight]
  | 1, false :: t => by
    simp only [comp12, Finset.mem_singleton, List.cons.injEq, true_and, weight, runLen]
    constructor
    · rintro rfl; rfl
    · intro h
      cases t with
      | nil => rfl
      | cons b t' => cases b <;> simp [weight, runLen] at h
  | 1, true :: t => by simp [comp12, weight, runLen]; omega
  | n + 2, [] => by simp [comp12, weight]
  | n + 2, false :: t => by
    simp [comp12, weight, runLen, mem_comp12 (n + 1) t]
    omega
  | n + 2, true :: t => by
    simp [comp12, weight, runLen, mem_comp12 n t]
    omega

private lemma length_le_weight : ∀ l : List Bool, l.length ≤ weight l
  | [] => by simp [weight]
  | b :: t => by
    have := length_le_weight t
    cases b <;> simp [weight, runLen] <;> omega

private def interleave (c : Bool) : List Bool → List Bool → List Bool
  | [], _ => []
  | u :: us, vs => List.replicate (runLen u) c ++ interleave (!c) vs us
termination_by us vs => us.length + vs.length

private def splitRuns : List Bool → List Bool × List Bool
  | [] => ([], [])
  | [_] => ([false], [])
  | a :: b :: rest =>
    if a = b then
      let (vs, us) := splitRuns rest
      (true :: us, vs)
    else
      let (vs, us) := splitRuns (b :: rest)
      (false :: us, vs)

private def noThreeLin : List Bool → Prop
  | a :: b :: c :: rest => ¬ (a = b ∧ b = c) ∧ noThreeLin (b :: c :: rest)
  | _ => True

private lemma noThreeLin_tail : ∀ {a : Bool} {L : List Bool}, noThreeLin (a :: L) → noThreeLin L
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, h => h.2

private lemma noThreeLin_of_getElem {L : List Bool}
    (h : ∀ i (hi : i + 2 < L.length), ¬ (L[i] = L[i + 1] ∧ L[i + 1] = L[i + 2])) :
    noThreeLin L := by
  induction L with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t' =>
      cases t' with
      | nil => trivial
      | cons c rest =>
        refine ⟨h 0 (by simp), ih (fun i hi => ?_)⟩
        have := h (i + 1) (by simpa using hi)
        simpa using this

private lemma getElem_of_noThreeLin {L : List Bool} (h : noThreeLin L) :
    ∀ i (hi : i + 2 < L.length), ¬ (L[i] = L[i + 1] ∧ L[i + 1] = L[i + 2]) := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    cases t with
    | nil => intro i hi; simp at hi
    | cons b t' =>
      cases t' with
      | nil => intro i hi; simp at hi
      | cons c rest =>
        intro i hi
        cases i with
        | zero => exact h.1
        | succ i' => exact ih h.2 i' (by simpa using hi)

private lemma splitRuns_spec_aux : ∀ (m : ℕ) (L : List Bool), L.length ≤ m →
    (hL : L ≠ []) → noThreeLin L →
    let c := L.head hL
    let p := splitRuns L
    interleave c p.1 p.2 = L ∧ weight p.1 = L.count c ∧ weight p.2 = L.count (!c)
  | 0, [], _, hL, _ => absurd rfl hL
  | 0, _ :: _, hlen, _, _ => by simp at hlen
  | _ + 1, [], _, hL, _ => absurd rfl hL
  | _ + 1, [a], _, _, _ => by
    simp [splitRuns, interleave, runLen, weight]
  | m + 1, a :: b :: rest, hlen, _, hno3 => by
    by_cases hab : a = b
    · subst hab
      cases rest with
      | nil =>
        simp [splitRuns, interleave, runLen, weight]
      | cons d rest' =>
        have hda : d = !a := by
          have h1 := hno3.1
          cases a <;> cases d <;> simp_all
        have hno3' : noThreeLin (d :: rest') := noThreeLin_tail (noThreeLin_tail hno3)
        have hIH := splitRuns_spec_aux m (d :: rest') (by simp at hlen ⊢; omega)
          (List.cons_ne_nil _ _) hno3'
        dsimp only at hIH
        simp only [List.head_cons, hda, Bool.not_not] at hIH
        simp only [splitRuns, ↓reduceIte, List.head_cons]
        refine ⟨?_, ?_, ?_⟩
        · simp [interleave, runLen, hda, hIH.1]
        · simp [weight, runLen, hda, hIH.2.2]; omega
        · simp [hda, hIH.2.1]
    · have hba : b = !a := by cases a <;> cases b <;> simp_all
      have hno3' : noThreeLin (b :: rest) := noThreeLin_tail hno3
      have hIH := splitRuns_spec_aux m (b :: rest) (by simp at hlen ⊢; omega)
        (List.cons_ne_nil _ _) hno3'
      dsimp only at hIH
      simp only [List.head_cons, hba, Bool.not_not] at hIH
      simp only [splitRuns, hab, ↓reduceIte, List.head_cons]
      refine ⟨?_, ?_, ?_⟩
      · simp [interleave, runLen, hba, hIH.1]
      · simp [weight, runLen, hba, hIH.2.2]; omega
      · simp [hba, hIH.2.1]

private lemma interleave_spec_aux : ∀ (m : ℕ) (c : Bool) (u v : List Bool),
    u.length + v.length ≤ m →
    (u.length = v.length ∨ u.length = v.length + 1) →
    splitRuns (interleave c u v) = (u, v) ∧
    (interleave c u v).length = weight u + weight v ∧
    (interleave c u v).count c = weight u ∧
    (interleave c u v).count (!c) = weight v ∧
    noThreeLin (interleave c u v) ∧
    (u ≠ [] → (interleave c u v).head? = some c) ∧
    (u ≠ [] → (interleave c u v).getLast? = some (if u.length = v.length then !c else c))
  | 0, c, u, v, hlen, _ => by
    cases u <;> cases v <;> simp_all [interleave, splitRuns, weight, noThreeLin]
  | _ + 1, c, [], [], _, _ => by
    simp [interleave, splitRuns, weight, noThreeLin]
  | _ + 1, _, [], _ :: _, _, hbal => by
    simp at hbal
  | _ + 1, c, [x], [], _, _ => by
    cases x <;> simp [interleave, splitRuns, runLen, weight, noThreeLin]
  | _ + 1, _, _ :: _ :: _, [], _, hbal => by
    simp at hbal
  | m + 1, c, x :: us, y :: vs, hlen, hbal => by
      have hbal' : (y :: vs).length = us.length ∨ (y :: vs).length = us.length + 1 := by
        simp at hbal ⊢; omega
      have hlen' : (y :: vs).length + us.length ≤ m := by
        simp at hlen ⊢; omega
      have hIH := interleave_spec_aux m (!c) (y :: vs) us hlen' hbal'
      have hnotnot : (!(!c)) = c := Bool.not_not c
      rw [hnotnot] at hIH
      have hne_y : y :: vs ≠ [] := List.cons_ne_nil _ _
      have hhead := hIH.2.2.2.2.2.1 hne_y
      obtain ⟨R', hR'⟩ : ∃ R', interleave (!c) (y :: vs) us = (!c) :: R' := by
        cases hR : interleave (!c) (y :: vs) us with
        | nil => simp [hR] at hhead
        | cons d rest =>
          simp [hR] at hhead
          exact ⟨rest, by rw [hhead]⟩
      have hR'_ne : interleave (!c) (y :: vs) us ≠ [] := by rw [hR']; exact List.cons_ne_nil _ _
      have hlast' := hIH.2.2.2.2.2.2 hne_y
      have hne_c : c ≠ !c := by cases c <;> decide
      cases x
      · -- x = false (run length 1)
        have hEq : interleave c (false :: us) (y :: vs) = c :: (!c) :: R' := by
          simp [interleave, runLen, hR']
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hEq, splitRuns, if_neg hne_c, ← hR', hIH.1]
        · rw [hEq]
          have := hIH.2.1; rw [hR'] at this
          simp [weight, runLen] at this ⊢; omega
        · rw [hEq]
          have := hIH.2.2.2.1; rw [hR'] at this
          simp [weight, runLen] at this ⊢; omega
        · rw [hEq]
          have := hIH.2.2.1; rw [hR'] at this
          simp [this]
        · rw [hEq]
          cases R' with
          | nil => trivial
          | cons d R'' =>
            refine ⟨fun h => hne_c h.1, ?_⟩
            rw [← hR']
            exact hIH.2.2.2.2.1
        · intro _; rw [hEq]; rfl
        · intro _
          rw [hEq, List.getLast?_cons_cons, ← hR', hlast']
          simp only [List.length_cons]
          by_cases heq : us.length = vs.length
          · simp [heq]
          · have h1 : vs.length + 1 = us.length := by simp at hbal; omega
            simp [h1]
      · -- x = true (run length 2)
        have hEq : interleave c (true :: us) (y :: vs) = c :: c :: (!c) :: R' := by
          simp [interleave, runLen, hR']
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hEq, splitRuns, if_pos rfl, ← hR', hIH.1]
        · rw [hEq]
          have := hIH.2.1; rw [hR'] at this
          simp [weight, runLen] at this ⊢; omega
        · rw [hEq]
          have := hIH.2.2.2.1; rw [hR'] at this
          simp [weight, runLen] at this ⊢; omega
        · rw [hEq]
          have := hIH.2.2.1; rw [hR'] at this
          simp [this]
        · rw [hEq]
          refine ⟨fun h => hne_c h.2, ?_⟩
          cases R' with
          | nil => trivial
          | cons d R'' =>
            refine ⟨fun h => hne_c h.1, ?_⟩
            rw [← hR']
            exact hIH.2.2.2.2.1
        · intro _; rw [hEq]; rfl
        · intro _
          rw [hEq, List.getLast?_cons_cons, List.getLast?_cons_cons, ← hR', hlast']
          simp only [List.length_cons]
          by_cases heq : us.length = vs.length
          · simp [heq]
          · have h1 : vs.length + 1 = us.length := by simp at hbal; omega
            simp [h1]

private lemma count_ofFn_eq_card_filter : ∀ {m : ℕ} (s : Fin m → Bool) (b : Bool),
    (List.ofFn s).count b = (Finset.univ.filter (fun i : Fin m => s i = b)).card
  | 0, s, b => by simp
  | m + 1, s, b => by
    rw [List.ofFn_succ, List.count_cons, count_ofFn_eq_card_filter (fun i => s i.succ) b]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    cases h : s 0 <;> cases b <;> simp [Nat.add_comm]

private lemma card_B_le (n : ℕ) (hn : 1 ≤ n) :
    (B n).card ≤ 2 * (Nat.fib (n + 1)) ^ 2 := by
  classical
  let T : Finset (Bool × List Bool × List Bool) :=
    Finset.univ ×ˢ (comp12 n ×ˢ comp12 n)
  let enc : (Fin (2 * n) → Bool) → Bool × List Bool × List Bool := fun s =>
    let L := List.ofFn s
    let p := splitRuns L
    (s ⟨0, by omega⟩, p.1, p.2)
  have henc_mem : ∀ s ∈ B n, enc s ∈ T := by
    intro s hs
    have hcard0 : (Finset.univ.filter (fun i => s i = false)).card = n :=
      (Finset.mem_filter.mp hs).2.1
    have hcard1 : (Finset.univ.filter (fun i => s i = true)).card = n :=
      card_true_of_mem_B hs
    have hno3adj : NoThreeAdj n s := (Finset.mem_filter.mp hs).2.2
    let L := List.ofFn s
    have hL_len : L.length = 2 * n := List.length_ofFn
    have hL_ne : L ≠ [] := by
      intro h; rw [h] at hL_len; simp at hL_len; omega
    have hL_no3 : noThreeLin L := by
      apply noThreeLin_of_getElem
      intro i hi
      rw [hL_len] at hi
      have h1 : (⟨i + 1, by omega⟩ : Fin (2 * n)).val =
          ((⟨i, by omega⟩ : Fin (2 * n)).val + 1) % (2 * n) := by
        simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2 * n)]
      have h2 : (⟨i + 2, by omega⟩ : Fin (2 * n)).val =
          ((⟨i + 1, by omega⟩ : Fin (2 * n)).val + 1) % (2 * n) := by
        simp [Nat.mod_eq_of_lt (by omega : i + 2 < 2 * n)]
      simpa [L] using hno3adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ h1 h2
    have hspec := splitRuns_spec_aux L.length L le_rfl hL_ne hL_no3
    have hcount_b : ∀ b : Bool, L.count b = (Finset.univ.filter (fun i => s i = b)).card := by
      intro b
      convert count_ofFn_eq_card_filter s b
    have hcount_eq_n : ∀ b : Bool, L.count b = n := by
      intro b; rw [hcount_b]; cases b <;> assumption
    simp only [enc, T, Finset.mem_product, Finset.mem_univ, true_and, mem_comp12]
    exact ⟨hspec.2.1.trans (hcount_eq_n _), hspec.2.2.trans (hcount_eq_n _)⟩
  have henc_inj : Set.InjOn enc (B n) := by
    intro s₁ hs₁ s₂ hs₂ hEq
    have hmk : ∀ s ∈ B n,
        interleave (s ⟨0, by omega⟩) (splitRuns (List.ofFn s)).1 (splitRuns (List.ofFn s)).2 =
          List.ofFn s := by
      intro s hs
      have hno3adj : NoThreeAdj n s := (Finset.mem_filter.mp hs).2.2
      let L := List.ofFn s
      have hL_len : L.length = 2 * n := List.length_ofFn
      have hL_ne : L ≠ [] := by
        intro h; rw [h] at hL_len; simp at hL_len; omega
      have hL_no3 : noThreeLin L := by
        apply noThreeLin_of_getElem
        intro i hi
        rw [hL_len] at hi
        have h1 : (⟨i + 1, by omega⟩ : Fin (2 * n)).val =
            ((⟨i, by omega⟩ : Fin (2 * n)).val + 1) % (2 * n) := by
          simp [Nat.mod_eq_of_lt (by omega : i + 1 < 2 * n)]
        have h2 : (⟨i + 2, by omega⟩ : Fin (2 * n)).val =
            ((⟨i + 1, by omega⟩ : Fin (2 * n)).val + 1) % (2 * n) := by
          simp [Nat.mod_eq_of_lt (by omega : i + 2 < 2 * n)]
        simpa [L] using hno3adj ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, by omega⟩ h1 h2
      have hspec := splitRuns_spec_aux L.length L le_rfl hL_ne hL_no3
      have hhead : L.head hL_ne = s ⟨0, by omega⟩ := by
        rw [← List.getElem_zero (by omega : 0 < L.length)]
        simp [L]
      rw [hhead] at hspec
      exact hspec.1
    have hL1 := hmk s₁ hs₁
    have hL2 := hmk s₂ hs₂
    have hc : s₁ ⟨0, by omega⟩ = s₂ ⟨0, by omega⟩ := congrArg Prod.fst hEq
    have hp1 : (splitRuns (List.ofFn s₁)).1 = (splitRuns (List.ofFn s₂)).1 :=
      congrArg (fun x => x.2.1) hEq
    have hp2 : (splitRuns (List.ofFn s₁)).2 = (splitRuns (List.ofFn s₂)).2 :=
      congrArg (fun x => x.2.2) hEq
    have hofFn : List.ofFn s₁ = List.ofFn s₂ := by
      rw [← hL1, ← hL2, hc, hp1, hp2]
    exact List.ofFn_injective hofFn
  calc (B n).card = ((B n).image enc).card := (Finset.card_image_of_injOn henc_inj).symm
    _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr henc_mem)
    _ = 2 * (Nat.fib (n + 1)) ^ 2 := by
        simp [T, card_comp12, sq]

private lemma fib_sq_le_n_mul_card_B (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (n + 1)) ^ 2 ≤ n * (B n).card := by
  classical
  let C : ℕ → Finset (List Bool) := fun k => (comp12 n).filter (fun l => l.length = k)
  have hsum_C : ∑ k ∈ Finset.Icc 1 n, (C k).card = Nat.fib (n + 1) := by
    rw [← card_comp12 n]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro l hl
    rw [Finset.mem_coe, mem_comp12] at hl
    simp only [Finset.mem_coe, Finset.mem_Icc]
    refine ⟨?_, ?_⟩
    · cases l with
      | nil => simp [weight] at hl; omega
      | cons _ _ => simp
    · have := length_le_weight l; omega
  -- Map pairs (u, v) with u.length = v.length into B n
  let P := (comp12 n ×ˢ comp12 n).filter (fun uv => uv.1.length = uv.2.length)
  have hcard_P : P.card = ∑ k ∈ Finset.Icc 1 n, (C k).card ^ 2 := by
    have hmap : ∀ uv ∈ P, uv.1.length ∈ Finset.Icc 1 n := by
      intro uv huv
      simp only [P, Finset.mem_filter, Finset.mem_product, mem_comp12] at huv
      simp only [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · cases h : uv.1 with
        | nil => rw [h] at huv; simp [weight] at huv; omega
        | cons _ _ => simp
      · have := length_le_weight uv.1; omega
    rw [Finset.card_eq_sum_card_fiberwise (fun uv huv => hmap uv (Finset.mem_coe.mp huv))]
    apply Finset.sum_congr rfl
    intro k _
    have heq : P.filter (fun uv => uv.1.length = k) = C k ×ˢ C k := by
      ext ⟨u, v⟩
      simp only [P, C, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hu, hv⟩, hlen⟩, hk⟩
        exact ⟨⟨hu, hk⟩, ⟨hv, hlen.symm.trans hk⟩⟩
      · rintro ⟨⟨hu, hku⟩, ⟨hv, hkv⟩⟩
        exact ⟨⟨⟨hu, hv⟩, hku.trans hkv.symm⟩, hku⟩
    rw [heq, Finset.card_product, sq]
  have hP_le_B : P.card ≤ (B n).card := by
    let dec : List Bool × List Bool → Fin (2 * n) → Bool := fun uv i =>
      (interleave false uv.1 uv.2).getD i.val false
    have hdec_mem : ∀ uv ∈ P, dec uv ∈ B n := by
      intro ⟨u, v⟩ huv
      simp only [P, Finset.mem_filter, Finset.mem_product, mem_comp12] at huv
      rcases huv with ⟨⟨hu, hv⟩, hlen⟩
      have hu_ne : u ≠ [] := by
        intro h; rw [h] at hu; simp [weight] at hu; omega
      have hspec := interleave_spec_aux (u.length + v.length) false u v le_rfl (Or.inl hlen)
      let L := interleave false u v
      have hL_len : L.length = 2 * n := by
        dsimp only [L]; rw [hspec.2.1, hu, hv]; ring
      have hofFn : List.ofFn (dec (u, v)) = L := by
        apply List.ext_getElem
        · simp [hL_len]
        · intro i h1 h2
          simp [dec, L, List.getD_eq_getElem?_getD, h2]
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · have hcnt : L.count false = (Finset.univ.filter (fun i => dec (u, v) i = false)).card := by
          rw [← hofFn]
          convert count_ofFn_eq_card_filter (dec (u, v)) false
        rw [← hcnt]
        exact hspec.2.2.1.trans hu
      · intro i j k hij hjk
        have hhead : L.head? = some false := hspec.2.2.2.2.2.1 hu_ne
        have hlast : L.getLast? = some true := by
          simpa [hlen] using hspec.2.2.2.2.2.2 hu_ne
        have hL0 : L[0]'(by omega) = false := by
          have := List.head?_eq_getElem? (l := L)
          rw [hhead, List.getElem?_eq_getElem (by omega : 0 < L.length)] at this
          exact Option.some.inj this.symm
        have hLend : L[2 * n - 1]'(by omega) = true := by
          have := List.getLast?_eq_getElem? (l := L)
          rw [hlast, hL_len, List.getElem?_eq_getElem (by omega : 2 * n - 1 < L.length)] at this
          exact Option.some.inj this.symm
        have hget : ∀ idx : Fin (2 * n), dec (u, v) idx = L[idx.val]'(by omega) := by
          intro idx
          simp [dec, L, List.getD_eq_getElem?_getD, show idx.val < L.length by omega]
        rw [hget i, hget j, hget k]
        by_cases h1 : i.val + 2 < 2 * n
        · have hjv : j.val = i.val + 1 := by
            rw [hij, Nat.mod_eq_of_lt (by omega)]
          have hkv : k.val = i.val + 2 := by
            rw [hjk, hjv, Nat.mod_eq_of_lt (by omega)]
          have hno3 := getElem_of_noThreeLin hspec.2.2.2.2.1 i.val (by omega)
          simpa [hjv, hkv] using hno3
        · by_cases h2 : i.val + 1 < 2 * n
          · have hiv : i.val = 2 * n - 2 := by omega
            have hjv : j.val = 2 * n - 1 := by
              rw [hij, Nat.mod_eq_of_lt h2]; omega
            have hkv : k.val = 0 := by
              rw [hjk, hjv, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
            intro ⟨_, hjk_eq⟩
            simp [hjv, hkv, hLend, hL0] at hjk_eq
          · have hiv : i.val = 2 * n - 1 := by omega
            have hjv : j.val = 0 := by
              rw [hij, hiv, show 2 * n - 1 + 1 = 2 * n by omega, Nat.mod_self]
            intro ⟨hij_eq, _⟩
            simp [hiv, hjv, hLend, hL0] at hij_eq
    have hdec_inj : Set.InjOn dec P := by
      intro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 hEq
      simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, mem_comp12] at h1 h2
      have hspec1 := interleave_spec_aux (u₁.length + v₁.length) false u₁ v₁ le_rfl (Or.inl h1.2)
      have hspec2 := interleave_spec_aux (u₂.length + v₂.length) false u₂ v₂ le_rfl (Or.inl h2.2)
      have hlen1 : (interleave false u₁ v₁).length = 2 * n := by
        rw [hspec1.2.1, h1.1.1, h1.1.2]; ring
      have hlen2 : (interleave false u₂ v₂).length = 2 * n := by
        rw [hspec2.2.1, h2.1.1, h2.1.2]; ring
      have hL_eq : interleave false u₁ v₁ = interleave false u₂ v₂ := by
        apply List.ext_getElem (by omega)
        intro i hi1 hi2
        have h := congrFun hEq ⟨i, by omega⟩
        simpa [dec, List.getD_eq_getElem?_getD, hi1, hi2] using h
      have hsp := congrArg splitRuns hL_eq
      rw [hspec1.1, hspec2.1] at hsp
      exact hsp
    calc P.card = (P.image dec).card := (Finset.card_image_of_injOn hdec_inj).symm
      _ ≤ (B n).card := Finset.card_le_card (Finset.image_subset_iff.mpr hdec_mem)
  have hcs : (∑ k ∈ Finset.Icc 1 n, (C k).card) ^ 2 ≤
      (Finset.Icc 1 n).card * ∑ k ∈ Finset.Icc 1 n, (C k).card ^ 2 := by
    have hcsR := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 n) (f := fun k => ((C k).card : ℝ))
    exact_mod_cast hcsR
  rw [hsum_C, Nat.card_Icc, Nat.add_sub_cancel, ← hcard_P] at hcs
  exact hcs.trans (Nat.mul_le_mul_left n hP_le_B)

/-! ## Section 4: Fibonacci growth and Squeeze Theorem -/

private noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

private lemma φ_pos : 0 < φ := by
  unfold φ
  have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  linarith

private lemma φ_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma φ_sq_eq : φ ^ 2 = (3 + Real.sqrt 5) / 2 := by
  rw [φ_sq]; unfold φ; ring

private lemma fib_bounds : ∀ n : ℕ,
    (1 / 2 : ℝ) * φ ^ n ≤ (Nat.fib (n + 1) : ℝ) ∧ (Nat.fib (n + 1) : ℝ) ≤ φ ^ n
  | 0 => by norm_num
  | 1 => by
    change (1 / 2 : ℝ) * φ ^ 1 ≤ ((Nat.fib 2 : ℕ) : ℝ) ∧ ((Nat.fib 2 : ℕ) : ℝ) ≤ φ ^ 1
    simp only [Nat.fib_two, Nat.cast_one, pow_one, φ]
    have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : Real.sqrt 5 ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by norm_num]; exact Real.sqrt_le_sqrt (by norm_num)
    constructor <;> linarith
  | n + 2 => by
    have h0 := fib_bounds n
    have h1 := fib_bounds (n + 1)
    have hfib : (Nat.fib (n + 3) : ℝ) = (Nat.fib (n + 2) : ℝ) + (Nat.fib (n + 1) : ℝ) := by
      have h : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
      have hR : (Nat.fib (n + 3) : ℝ) = (Nat.fib (n + 1) : ℝ) + (Nat.fib (n + 2) : ℝ) := by
        exact_mod_cast h
      linarith
    have hφ : φ ^ (n + 2) = φ ^ (n + 1) + φ ^ n := by
      calc φ ^ (n + 2) = φ ^ n * φ ^ 2 := by ring
        _ = φ ^ n * (φ + 1) := by rw [φ_sq]
        _ = φ ^ (n + 1) + φ ^ n := by ring
    constructor <;> linarith

private lemma tendsto_const_rpow_inv (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => c ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun x : ℝ => c ^ x) (𝓝 0) (𝓝 (c ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hc.ne').tendsto
  simpa [Function.comp_def] using h1.comp h0

private lemma tendsto_nat_rpow_inv :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Real.rpow_def_of_pos hn_pos, mul_one_div]

private lemma main_tendsto :
    Tendsto (fun n : ℕ => ((OMA.S_oeis_a258338.a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2)) ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 ((3 + Real.sqrt 5) / 2)) := by
  rw [← φ_sq_eq]
  let low : ℕ → ℝ := fun n =>
    ((8 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ^ 3)⁻¹ * φ ^ 2
  let high : ℕ → ℝ := fun n => (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * φ ^ 2
  have hlow : Tendsto low atTop (𝓝 (φ ^ 2)) := by
    have h8 := tendsto_const_rpow_inv 8 (by norm_num)
    have hn := tendsto_nat_rpow_inv.pow 3
    have hprod := (h8.mul hn).inv₀ (by norm_num)
    simpa [low] using hprod.mul_const (φ ^ 2)
  have hhigh : Tendsto high atTop (𝓝 (φ ^ 2)) := by
    simpa [high] using (tendsto_const_rpow_inv 2 (by norm_num)).mul_const (φ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hfact_eq : n * (n - 1) * (n - 2).factorial = Nat.factorial n := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      simp [Nat.factorial_succ, mul_assoc]
    have hnat : (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n) ^ 2 ≤
        2 * n ^ 3 * OMA.S_oeis_a258338.a n := by
      have h1 := fib_sq_le_n_mul_card_B n (by omega)
      have h2 := B_mul_fact_le_two_a n hn
      have h3 : (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n) ^ 2
          ≤ n * (B n).card * (Nat.factorial n) ^ 2 := Nat.mul_le_mul_right _ h1
      have h4 : n * (B n).card * (Nat.factorial n) ^ 2
          = n * (n * (n - 1)) * ((B n).card * Nat.factorial n * (n - 2).factorial) := by
        calc n * (B n).card * (Nat.factorial n) ^ 2
            = n * (B n).card * (Nat.factorial n * (n * (n - 1) * (n - 2).factorial)) := by
              rw [sq, hfact_eq]
          _ = n * (n * (n - 1)) * ((B n).card * Nat.factorial n * (n - 2).factorial) := by ring
      have h5 : n * (n * (n - 1)) * ((B n).card * Nat.factorial n * (n - 2).factorial)
          ≤ n * (n * (n - 1)) * (2 * OMA.S_oeis_a258338.a n) := Nat.mul_le_mul_left _ h2
      have h6 : n * (n * (n - 1)) * (2 * OMA.S_oeis_a258338.a n)
          ≤ 2 * n ^ 3 * OMA.S_oeis_a258338.a n := by
        have hle : n - 1 ≤ n := Nat.sub_le n 1
        have : n * (n * (n - 1)) ≤ n ^ 3 := by
          calc n * (n * (n - 1)) ≤ n * (n * n) := Nat.mul_le_mul_left n (Nat.mul_le_mul_left n hle)
            _ = n ^ 3 := by ring
        nlinarith
      omega
    have hreal : (8 * (n : ℝ) ^ 3)⁻¹ * (φ ^ 2) ^ n ≤
        (OMA.S_oeis_a258338.a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2) := by
      have hnatR : ((Nat.fib (n + 1) : ℝ) ^ 2) * ((Nat.factorial n : ℝ) ^ 2) ≤
          2 * (n : ℝ) ^ 3 * (OMA.S_oeis_a258338.a n : ℝ) := by exact_mod_cast hnat
      have hfib_lb : (1 / 4 : ℝ) * (φ ^ 2) ^ n ≤ (Nat.fib (n + 1) : ℝ) ^ 2 := by
        have hf := (fib_bounds n).1
        have hφp : 0 ≤ (1 / 2 : ℝ) * φ ^ n := by have := φ_pos; positivity
        have hsq := mul_self_le_mul_self hφp hf
        calc (1 / 4 : ℝ) * (φ ^ 2) ^ n = ((1 / 2 : ℝ) * φ ^ n) * ((1 / 2 : ℝ) * φ ^ n) := by
              rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
          _ ≤ (Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 1) : ℝ) := hsq
          _ = (Nat.fib (n + 1) : ℝ) ^ 2 := (sq _).symm
      have h8n : (0 : ℝ) < 8 * (n : ℝ) ^ 3 := by positivity
      have h2n : (0 : ℝ) < 2 * (n : ℝ) ^ 3 := by positivity
      rw [le_div_iff₀ (sq_pos_of_pos hfact_pos)]
      have hmul : (1 / 4 : ℝ) * (φ ^ 2) ^ n * (Nat.factorial n : ℝ) ^ 2 ≤
          2 * (n : ℝ) ^ 3 * (OMA.S_oeis_a258338.a n : ℝ) :=
        (mul_le_mul_of_nonneg_right hfib_lb (sq_nonneg _)).trans hnatR
      rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ h8n]
      linarith
    have hpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_pos φ_pos
    have hrhs : ((8 * (n : ℝ) ^ 3)⁻¹ * (φ ^ 2) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = low n := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (n : ℝ) 3,
          ← Real.rpow_mul hn_pos.le,
          mul_comm ((3 : ℕ) : ℝ),
          Real.rpow_mul hn_pos.le,
          Real.rpow_natCast,
          ← Real.rpow_natCast (φ ^ 2) n,
          ← Real.rpow_mul hφ2_pos.le,
          mul_one_div_cancel hn_pos.ne',
          Real.rpow_one]
    rw [hrhs] at hpow
    exact hpow
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hnat : OMA.S_oeis_a258338.a n ≤ 2 * (Nat.fib (n + 1)) ^ 2 * (Nat.factorial n) ^ 2 := by
      have h1 := a_le_B_mul_fact_sq n
      have h2 := card_B_le n (by omega)
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hreal : (OMA.S_oeis_a258338.a n : ℝ) / ((Nat.factorial n : ℝ) ^ 2) ≤
        2 * (φ ^ 2) ^ n := by
      have hnatR : (OMA.S_oeis_a258338.a n : ℝ) ≤
          2 * (Nat.fib (n + 1) : ℝ) ^ 2 * (Nat.factorial n : ℝ) ^ 2 := by exact_mod_cast hnat
      rw [div_le_iff₀ (sq_pos_of_pos hfact_pos)]
      have hfib_ub : (Nat.fib (n + 1) : ℝ) ^ 2 ≤ (φ ^ 2) ^ n := by
        have hf := (fib_bounds n).2
        have hsq := mul_self_le_mul_self (Nat.cast_nonneg _) hf
        calc (Nat.fib (n + 1) : ℝ) ^ 2 = (Nat.fib (n + 1) : ℝ) * (Nat.fib (n + 1) : ℝ) := sq _
          _ ≤ φ ^ n * φ ^ n := hsq
          _ = (φ ^ 2) ^ n := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
      calc (OMA.S_oeis_a258338.a n : ℝ)
          ≤ 2 * (Nat.fib (n + 1) : ℝ) ^ 2 * (Nat.factorial n : ℝ) ^ 2 := hnatR
        _ ≤ 2 * (φ ^ 2) ^ n * (Nat.factorial n : ℝ) ^ 2 := by
            gcongr
    have hpow := Real.rpow_le_rpow (by positivity) hreal (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hφ2_pos : 0 < φ ^ 2 := sq_pos_of_pos φ_pos
    have hrhs : (2 * (φ ^ 2) ^ n) ^ ((1 : ℝ) / (n : ℝ)) = high n := by
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (φ ^ 2) n,
          ← Real.rpow_mul hφ2_pos.le,
          mul_one_div_cancel hn_pos.ne',
          Real.rpow_one]
    rw [hrhs] at hpow
    exact hpow

end OEISA258338

theorem OMA.solution : type_of% @OMA.S_oeis_a258338.main := by
  have hpos : (3 + Real.sqrt 5) / 2 ≠ 0 := by
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  exact (Asymptotics.isEquivalent_const_iff_tendsto hpos).mpr OEISA258338.main_tendsto
