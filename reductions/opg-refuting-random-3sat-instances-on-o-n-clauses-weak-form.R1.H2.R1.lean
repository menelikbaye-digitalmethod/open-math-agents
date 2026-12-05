import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1
import Mathlib

/-!
Feige's weak random `3`-SAT refutation conjecture (`OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1.H2`):
Johnson `7/8` + collision-Markov elimination of `1 / 8 < ε < 1 / 2` and density split of `0 < ε ≤ 1 / 8`.

-- Credit: @Dugongue

Proves `OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1.H2` unconditionally for all
`1 / 8 < ε < 1 / 2` and `7 / 8 < Δ` (by showing every distinct-variable `3`-clause is satisfied by `7 / 8` of
all assignments, while more than `1 / 2` of all random `m`-clause instances have `O(Δ)` variable-collision
clauses, forcing any sound refuter to output `false` on `> 1 / 2` of instances for large `n`), and splits the
genuine Feige regime `0 < ε ≤ 1 / 8` into near-threshold density `7 / 8 < Δ ≤ 6` (`H1`) and high linear density
`6 < Δ` (`H2`).
-/

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form

private lemma distinct_clause_sat_card {n : ℕ} (c : Fin 3 → Fin n × Bool)
    (hd : (c 0).1 ≠ (c 1).1 ∧ (c 0).1 ≠ (c 2).1 ∧ (c 1).1 ≠ (c 2).1) :
    8 * (Finset.univ.filter (fun a : Fin n → Bool =>
      ∃ k : Fin 3, a (c k).1 = (c k).2)).card = 7 * Fintype.card (Fin n → Bool) := by
  rcases hd with ⟨h01, h02, h12⟩
  let v₀ : Fin n := (c 0).1
  let v₁ : Fin n := (c 1).1
  let v₂ : Fin n := (c 2).1
  let s₀ : Bool := (c 0).2
  let s₁ : Bool := (c 1).2
  let s₂ : Bool := (c 2).2
  let Sat : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun a => ∃ k : Fin 3, a (c k).1 = (c k).2)
  let Unsat : Finset (Fin n → Bool) :=
    Finset.univ.filter (fun a => a v₀ = !s₀ ∧ a v₁ = !s₁ ∧ a v₂ = !s₂)
  have hpart : Sat.card + Unsat.card = Fintype.card (Fin n → Bool) := by
    have hdisj : Disjoint Sat Unsat := by
      refine Finset.disjoint_left.mpr fun a haS haU => ?_
      rcases (Finset.mem_filter.mp haS).2 with ⟨k, hk⟩
      rcases (Finset.mem_filter.mp haU).2 with ⟨hu0, hu1, hu2⟩
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by
        rcases k with ⟨kv, hkv⟩
        have hkv3 : kv = 0 ∨ kv = 1 ∨ kv = 2 := by omega
        rcases hkv3 with rfl | rfl | rfl
        · exact Or.inl (Fin.ext rfl)
        · exact Or.inr (Or.inl (Fin.ext rfl))
        · exact Or.inr (Or.inr (Fin.ext rfl))
      rcases hk3 with rfl | rfl | rfl
      · change a v₀ = s₀ at hk; rw [hk] at hu0; cases s₀ <;> simp at hu0
      · change a v₁ = s₁ at hk; rw [hk] at hu1; cases s₁ <;> simp at hu1
      · change a v₂ = s₂ at hk; rw [hk] at hu2; cases s₂ <;> simp at hu2
    have hunion : Sat ∪ Unsat = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h0 : a v₀ = s₀
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ a, 0, h0⟩)
      · by_cases h1 : a v₁ = s₁
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ a, 1, h1⟩)
        · by_cases h2 : a v₂ = s₂
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ a, 2, h2⟩)
          · refine Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_, ?_, ?_⟩)
            · cases ha0 : a v₀ <;> cases hs0 : s₀ <;> simp_all
            · cases ha1 : a v₁ <;> cases hs1 : s₁ <;> simp_all
            · cases ha2 : a v₂ <;> cases hs2 : s₂ <;> simp_all
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  let toF : {a // a ∈ Unsat} × (Bool × Bool × Bool) → (Fin n → Bool) :=
    fun p i =>
      if i = v₀ then p.2.1
      else if i = v₁ then p.2.2.1
      else if i = v₂ then p.2.2.2
      else p.1.1 i
  let invA : (Fin n → Bool) → (Fin n → Bool) :=
    fun g i =>
      if i = v₀ then !s₀
      else if i = v₁ then !s₁
      else if i = v₂ then !s₂
      else g i
  have hinv_mem : ∀ g : Fin n → Bool, invA g ∈ Unsat := by
    intro g
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only [invA]; rw [if_pos rfl]
    · dsimp only [invA]; rw [if_neg h01.symm, if_pos rfl]
    · dsimp only [invA]; rw [if_neg h02.symm, if_neg h12.symm, if_pos rfl]
  let invF : (Fin n → Bool) → {a // a ∈ Unsat} × (Bool × Bool × Bool) :=
    fun g => (⟨invA g, hinv_mem g⟩, (g v₀, g v₁, g v₂))
  have hleft : Function.LeftInverse invF toF := by
    rintro ⟨⟨a, ha⟩, ⟨b₀, b₁, b₂⟩⟩
    rcases (Finset.mem_filter.mp ha).2 with ⟨ha0, ha1, ha2⟩
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext i
      dsimp only [invF, invA, toF]
      by_cases hi0 : i = v₀
      · rw [if_pos hi0, hi0, ha0]
      · rw [if_neg hi0]
        by_cases hi1 : i = v₁
        · rw [if_pos hi1, hi1, ha1]
        · rw [if_neg hi1]
          by_cases hi2 : i = v₂
          · rw [if_pos hi2, hi2, ha2]
          · rw [if_neg hi2, if_neg hi0, if_neg hi1, if_neg hi2]
    · dsimp only [invF, toF]
      rw [if_pos rfl, if_neg h01.symm, if_pos rfl, if_neg h02.symm, if_neg h12.symm, if_pos rfl]
  have hright : Function.RightInverse invF toF := by
    intro g
    funext i
    dsimp only [toF, invF, invA]
    by_cases hi0 : i = v₀
    · rw [if_pos hi0, hi0]
    · rw [if_neg hi0]
      by_cases hi1 : i = v₁
      · rw [if_pos hi1, hi1]
      · rw [if_neg hi1]
        by_cases hi2 : i = v₂
        · rw [if_pos hi2, hi2]
        · rw [if_neg hi2, if_neg hi0, if_neg hi1, if_neg hi2]
  have hcard_eq : Fintype.card ({a // a ∈ Unsat} × (Bool × Bool × Bool)) =
      Fintype.card (Fin n → Bool) :=
    Fintype.card_congr ⟨toF, invF, hleft, hright⟩
  have hbool3 : Fintype.card (Bool × Bool × Bool) = 8 := by decide
  rw [Fintype.card_prod, Fintype.card_coe, hbool3] at hcard_eq
  change 8 * Sat.card = 7 * Fintype.card (Fin n → Bool)
  omega

private lemma exists_seven_eighths_distinct_sat {n m : ℕ}
    (I : Fin m → Fin 3 → Fin n × Bool) :
    ∃ a : Fin n → Bool,
      7 * (Finset.univ.filter (fun j : Fin m =>
        (I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1)).card ≤
      8 * numSat I a := by
  let G : Finset (Fin m) := Finset.univ.filter (fun j : Fin m =>
    (I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1)
  let A : Type := Fin n → Bool
  have hsum_ge : G.card * (7 * Fintype.card A) ≤ 8 * ∑ a : A, numSat I a := by
    have ha_le : ∀ a : A,
        (G.filter (fun j => ∃ k : Fin 3, a (I j k).1 = (I j k).2)).card ≤ numSat I a := by
      intro a
      unfold numSat
      refine Finset.card_le_card fun j hj => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
    calc G.card * (7 * Fintype.card A)
        = ∑ _j ∈ G, (7 * Fintype.card A) := by rw [Finset.sum_const, smul_eq_mul]
      _ = ∑ j ∈ G, 8 * (Finset.univ.filter (fun a : A =>
            ∃ k : Fin 3, a (I j k).1 = (I j k).2)).card := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact (distinct_clause_sat_card (I j) (Finset.mem_filter.mp hj).2).symm
      _ = 8 * ∑ j ∈ G, ∑ a : A, (if ∃ k : Fin 3, a (I j k).1 = (I j k).2 then 1 else 0) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_filter]
      _ = 8 * ∑ a : A, (G.filter (fun j => ∃ k : Fin 3, a (I j k).1 = (I j k).2)).card := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.card_filter]
      _ ≤ 8 * ∑ a : A, numSat I a :=
          Nat.mul_le_mul_left 8 (Finset.sum_le_sum fun a _ => ha_le a)
  change ∃ a : A, 7 * G.card ≤ 8 * numSat I a
  by_contra hno
  have hall_lt : ∀ a : A, 8 * numSat I a + 1 ≤ 7 * G.card := fun a => by
    by_contra hge
    exact hno ⟨a, by omega⟩
  have hsum_ub : 8 * (∑ a : A, numSat I a) + Fintype.card A ≤ Fintype.card A * (7 * G.card) := by
    calc 8 * (∑ a : A, numSat I a) + Fintype.card A
        = ∑ a : A, (8 * numSat I a + 1) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, smul_eq_mul, mul_one]
      _ ≤ ∑ _a : A, (7 * G.card) := Finset.sum_le_sum fun a _ => hall_lt a
      _ = Fintype.card A * (7 * G.card) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hA_pos : 1 ≤ Fintype.card A := by
    have : Nonempty A := ⟨fun _ => false⟩
    exact Fintype.card_pos
  have hcomm : Fintype.card A * (7 * G.card) = G.card * (7 * Fintype.card A) := by ring
  rw [hcomm] at hsum_ub
  omega

private lemma collision_pair_card_le {n m : ℕ} (j : Fin m) {k₁ k₂ : Fin 3} (hk : k₁ ≠ k₂) :
    n * (Finset.univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
      (I j k₁).1 = (I j k₂).1)).card ≤
      Fintype.card (Fin m → Fin 3 → Fin n × Bool) := by
  let Ω : Type := Fin m → Fin 3 → Fin n × Bool
  let C : Finset Ω := Finset.univ.filter (fun I : Ω => (I j k₁).1 = (I j k₂).1)
  let ψ : {I : Ω // I ∈ C} × Fin n → Ω :=
    fun p j' k' => if j' = j ∧ k' = k₂ then (p.2, (p.1.1 j k₂).2) else p.1.1 j' k'
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨I, hI⟩, v⟩ ⟨⟨I', hI'⟩, v'⟩ heq
    have hjk₂ : ψ (⟨I, hI⟩, v) j k₂ = ψ (⟨I', hI'⟩, v') j k₂ :=
      congrFun (congrFun heq j) k₂
    dsimp only [ψ] at hjk₂
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩] at hjk₂
    have hv_eq : v = v' := (Prod.mk.inj hjk₂).1
    have hsnd_eq : (I j k₂).2 = (I' j k₂).2 := (Prod.mk.inj hjk₂).2
    have hjk₁ : ψ (⟨I, hI⟩, v) j k₁ = ψ (⟨I', hI'⟩, v') j k₁ :=
      congrFun (congrFun heq j) k₁
    dsimp only [ψ] at hjk₁
    rw [if_neg (fun h => hk h.2), if_neg (fun h => hk h.2)] at hjk₁
    have hfst_eq : (I j k₂).1 = (I' j k₂).1 := by
      have hcI : (I j k₁).1 = (I j k₂).1 := (Finset.mem_filter.mp hI).2
      have hcI' : (I' j k₁).1 = (I' j k₂).1 := (Finset.mem_filter.mp hI').2
      rw [← hcI, ← hcI', hjk₁]
    have hI_eq : I = I' := by
      funext j' k'
      by_cases hcond : j' = j ∧ k' = k₂
      · rcases hcond with ⟨rfl, rfl⟩
        exact Prod.ext hfst_eq hsnd_eq
      · have hval : ψ (⟨I, hI⟩, v) j' k' = ψ (⟨I', hI'⟩, v') j' k' :=
          congrFun (congrFun heq j') k'
        dsimp only [ψ] at hval
        rw [if_neg hcond, if_neg hcond] at hval
        exact hval
    exact Prod.ext (Subtype.ext hI_eq) hv_eq
  have hle := Fintype.card_le_of_injective ψ hψ_inj
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm] at hle
  exact hle

private lemma bad_instances_lt_half {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    2 * (Finset.univ.filter (fun I : Fin m → Fin 3 → Fin n × Bool =>
      7 * m ≤ n * (Finset.univ.filter (fun j : Fin m =>
        ¬ ((I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1))).card)).card <
      Fintype.card (Fin m → Fin 3 → Fin n × Bool) := by
  classical
  let Ω : Type := Fin m → Fin 3 → Fin n × Bool
  let badAt (I : Ω) : Finset (Fin m) := Finset.univ.filter (fun j : Fin m =>
    ¬ ((I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1))
  have hclause_bd : ∀ j : Fin m,
      n * (Finset.univ.filter (fun I : Ω => ¬ ((I j 0).1 ≠ (I j 1).1 ∧
        (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1))).card ≤ 3 * Fintype.card Ω := by
    intro j
    let C01 : Finset Ω := Finset.univ.filter (fun I : Ω => (I j 0).1 = (I j 1).1)
    let C02 : Finset Ω := Finset.univ.filter (fun I : Ω => (I j 0).1 = (I j 2).1)
    let C12 : Finset Ω := Finset.univ.filter (fun I : Ω => (I j 1).1 = (I j 2).1)
    have hsub : Finset.univ.filter (fun I : Ω => ¬ ((I j 0).1 ≠ (I j 1).1 ∧
        (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1)) ⊆ C01 ∪ C02 ∪ C12 := by
      intro I hI
      have hnot := (Finset.mem_filter.mp hI).2
      by_cases h01 : (I j 0).1 = (I j 1).1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h01⟩))
      · by_cases h02 : (I j 0).1 = (I j 2).1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h02⟩))
        · by_cases h12 : (I j 1).1 = (I j 2).1
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ I, h12⟩)
          · exact False.elim (hnot ⟨h01, h02, h12⟩)
    have hcard_le : (Finset.univ.filter (fun I : Ω => ¬ ((I j 0).1 ≠ (I j 1).1 ∧
        (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1))).card ≤
        C01.card + C02.card + C12.card := by
      calc _ ≤ (C01 ∪ C02 ∪ C12).card := Finset.card_le_card hsub
        _ ≤ (C01 ∪ C02).card + C12.card := Finset.card_union_le _ _
        _ ≤ C01.card + C02.card + C12.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hb01 : n * C01.card ≤ Fintype.card Ω := collision_pair_card_le j (by decide : (0 : Fin 3) ≠ 1)
    have hb02 : n * C02.card ≤ Fintype.card Ω := collision_pair_card_le j (by decide : (0 : Fin 3) ≠ 2)
    have hb12 : n * C12.card ≤ Fintype.card Ω := collision_pair_card_le j (by decide : (1 : Fin 3) ≠ 2)
    have hmul := Nat.mul_le_mul_left n hcard_le
    rw [Nat.mul_add, Nat.mul_add] at hmul
    omega
  have hsum_bad : n * (∑ I : Ω, (badAt I).card) ≤ 3 * m * Fintype.card Ω := by
    calc n * (∑ I : Ω, (badAt I).card)
        = n * ∑ I : Ω, ∑ j : Fin m,
            (if ¬ ((I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1)
             then 1 else 0) := by
          congr 1
          refine Finset.sum_congr rfl fun I _ => ?_
          dsimp only [badAt]
          rw [Finset.card_filter]
      _ = ∑ j : Fin m, n * (Finset.univ.filter (fun I : Ω =>
            ¬ ((I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1))).card := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ _j : Fin m, (3 * Fintype.card Ω) := Finset.sum_le_sum fun j _ => hclause_bd j
      _ = m * (3 * Fintype.card Ω) := by rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      _ = 3 * m * Fintype.card Ω := by ring
  let Bad : Finset Ω := Finset.univ.filter (fun I : Ω => 7 * m ≤ n * (badAt I).card)
  have hmarkov : (7 * m) * Bad.card ≤ 3 * m * Fintype.card Ω := by
    calc (7 * m) * Bad.card
        = Bad.card * (7 * m) := Nat.mul_comm _ _
      _ = ∑ _I ∈ Bad, (7 * m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ I ∈ Bad, n * (badAt I).card :=
          Finset.sum_le_sum fun I hI => (Finset.mem_filter.mp hI).2
      _ ≤ ∑ I : Ω, n * (badAt I).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = n * ∑ I : Ω, (badAt I).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 3 * m * Fintype.card Ω := hsum_bad
  have hΩ_pos : 0 < Fintype.card Ω := by
    have : Nonempty (Fin n × Bool) := ⟨(⟨0, hn⟩, false)⟩
    exact Fintype.card_pos
  have hstrict : (7 * m) * (2 * Bad.card) < (7 * m) * Fintype.card Ω := by
    have hpos_mΩ : 0 < m * Fintype.card Ω := Nat.mul_pos hm hΩ_pos
    calc (7 * m) * (2 * Bad.card)
        = 2 * ((7 * m) * Bad.card) := by ring
      _ ≤ 2 * (3 * m * Fintype.card Ω) := Nat.mul_le_mul_left 2 hmarkov
      _ = 6 * (m * Fintype.card Ω) := by ring
      _ < 7 * (m * Fintype.card Ω) := by omega
      _ = (7 * m) * Fintype.card Ω := by ring
  exact Nat.lt_of_mul_lt_mul_left hstrict

private lemma gt_one_eighth_no_refuter {ε Δ : ℚ}
    (_hε_half : ε < 1 / 2) (hε8 : 1 / 8 < ε) (hΔ : 7 / 8 < Δ) :
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ)) := by
  classical
  rintro ⟨f, _, hsound, hprob⟩
  rw [Filter.eventually_atTop] at hprob
  obtain ⟨N, hN⟩ := hprob
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((49 / 8) / (ε - 1 / 8))
  let n : ℕ := max (max N 2) N₁
  have hnN : N ≤ n := le_trans (le_max_left N 2) (le_max_left _ N₁)
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) (le_max_left _ N₁)
  have hn1 : 1 ≤ n := by omega
  have hnN₁ : N₁ ≤ n := le_max_right _ N₁
  have hn_q_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
  have hn_eps : (1 - ε) * (n : ℚ) ≤ (7 / 8 : ℚ) * ((n : ℚ) - 7) := by
    have hpos_diff : (0 : ℚ) < ε - 1 / 8 := by linarith
    have hn_gt : (49 / 8) / (ε - 1 / 8) < (n : ℚ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast hnN₁)
    have hmul_gt : (49 / 8 : ℚ) < (n : ℚ) * (ε - 1 / 8) :=
      (div_lt_iff₀ hpos_diff).mp hn_gt
    linarith
  let m : ℕ := ⌊Δ * (n : ℚ)⌋.toNat
  have hm1 : 1 ≤ m := by
    have hn2_q : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    have hΔn_ge1 : ((1 : ℤ) : ℚ) ≤ Δ * (n : ℚ) := by
      rw [Int.cast_one]
      nlinarith
    have hfl : (1 : ℤ) ≤ ⌊Δ * (n : ℚ)⌋ := Int.le_floor.mpr hΔn_ge1
    dsimp only [m]
    omega
  let Ω : Type := Fin m → Fin 3 → Fin n × Bool
  let badAt (I : Ω) : Finset (Fin m) := Finset.univ.filter (fun j : Fin m =>
    ¬ ((I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1))
  let goodAt (I : Ω) : Finset (Fin m) := Finset.univ.filter (fun j : Fin m =>
    (I j 0).1 ≠ (I j 1).1 ∧ (I j 0).1 ≠ (I j 2).1 ∧ (I j 1).1 ≠ (I j 2).1)
  let Bad : Finset Ω := Finset.univ.filter (fun I : Ω => 7 * m ≤ n * (badAt I).card)
  have hsub_true : Finset.univ.filter (fun I : Ω => f (encInst I) = true) ⊆ Bad := by
    intro I hI_true
    by_contra hnot_bad
    have hlt_bad : n * (badAt I).card < 7 * m := by
      by_contra hge
      exact hnot_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ I, by omega⟩)
    have hgb_sum : (goodAt I).card + (badAt I).card = m := by
      have hdisj : Disjoint (goodAt I) (badAt I) :=
        Finset.disjoint_left.mpr fun j hjG hjB =>
          (Finset.mem_filter.mp hjB).2 (Finset.mem_filter.mp hjG).2
      have hun : goodAt I ∪ badAt I = Finset.univ := by
        ext j
        simp only [goodAt, badAt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_fin]
    obtain ⟨a, ha_sat⟩ := exists_seven_eighths_distinct_sat I
    have ha_q : 7 * ((goodAt I).card : ℚ) ≤ 8 * (numSat I a : ℚ) := by exact_mod_cast ha_sat
    have hbad_q : (n : ℚ) * ((badAt I).card : ℚ) ≤ 7 * (m : ℚ) := by
      exact_mod_cast (le_of_lt hlt_bad)
    have hgb_q : ((goodAt I).card : ℚ) + ((badAt I).card : ℚ) = (m : ℚ) := by
      exact_mod_cast hgb_sum
    have hm_q_nonneg : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hsat_target : (1 - ε) * (m : ℚ) ≤ (numSat I a : ℚ) := by
      have hscaled : 8 * (n : ℚ) * ((1 - ε) * (m : ℚ)) ≤
          8 * (n : ℚ) * ((7 / 8 : ℚ) * ((goodAt I).card : ℚ)) := by
        nlinarith
      have h8n_pos : (0 : ℚ) < 8 * (n : ℚ) := by linarith
      have hmid : (1 - ε) * (m : ℚ) ≤ (7 / 8 : ℚ) * ((goodAt I).card : ℚ) :=
        le_of_mul_le_mul_left hscaled h8n_pos
      linarith
    have hfalse : f (encInst I) = false := hsound n I ⟨a, hsat_target⟩
    have htrue : f (encInst I) = true := (Finset.mem_filter.mp hI_true).2
    rw [hfalse] at htrue
    exact Bool.false_ne_true htrue
  have htrue_le_bad :
      (Finset.univ.filter (fun I : Ω => f (encInst I) = true)).card ≤ Bad.card :=
    Finset.card_le_card hsub_true
  have hbad_lt : 2 * Bad.card < Fintype.card Ω := bad_instances_lt_half hn1 hm1
  have htrue_lt :
      2 * (Finset.univ.filter (fun I : Ω => f (encInst I) = true)).card < Fintype.card Ω :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 htrue_le_bad) hbad_lt
  have htrue_q :
      2 * ((Finset.univ.filter (fun I : Ω => f (encInst I) = true)).card : ℚ) <
        (Fintype.card Ω : ℚ) := by
    exact_mod_cast htrue_lt
  have hprob_n := hN n hnN
  change (1 / 2 : ℚ) * (Fintype.card Ω : ℚ) ≤
    ((Finset.univ.filter (fun I : Ω => f (encInst I) = true)).card : ℚ) at hprob_n
  linarith

/-- Feige's weak random `3`-SAT refutation impossibility for `0 < ε ≤ 1 / 8` and near-threshold density `7 / 8 < Δ ≤ 6`. -/
def H1 : Prop :=
  ∀ ε Δ : ℚ, 0 < ε → ε ≤ 1 / 8 → 7 / 8 < Δ → Δ ≤ 6 →
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ))

/-- Feige's weak random `3`-SAT refutation impossibility for `0 < ε ≤ 1 / 8` and super-threshold linear density `6 < Δ`. -/
def H2 : Prop :=
  ∀ ε Δ : ℚ, 0 < ε → ε ≤ 1 / 8 → 6 < Δ →
    ¬ ∃ f : List Bool → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
        (fun b : Bool => [b]) f) ∧
      (∀ (n : ℕ) (I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool),
        (∃ a : Fin n → Bool, (1 - ε) * (⌊Δ * n⌋.toNat : ℚ) ≤ numSat I a) →
          f (encInst I) = false) ∧
      (∀ᶠ n : ℕ in Filter.atTop,
        (1 / 2 : ℚ) * (Fintype.card (Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool) : ℚ) ≤
          ((Finset.univ.filter (fun I : Fin (⌊Δ * n⌋.toNat) → Fin 3 → Fin n × Bool =>
            f (encInst I) = true)).card : ℚ))

theorem main : H1 → H2 → OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1.H2 := by
  intro h1 h2 ε Δ hε0 hε_half hΔ
  by_cases hε8 : ε ≤ 1 / 8
  · by_cases hΔ6 : Δ ≤ 6
    · exact h1 ε Δ hε0 hε8 hΔ hΔ6
    · exact h2 ε Δ hε0 hε8 (lt_of_not_ge hΔ6)
  · exact gt_one_eighth_no_refuter hε_half (lt_of_not_ge hε8) hΔ

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R1_H2_R1
