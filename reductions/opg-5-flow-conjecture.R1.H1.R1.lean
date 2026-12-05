import OMAReductions.R_opg_5_flow_conjecture_R1
import Mathlib

/-!
Tutte's `5`-Flow Conjecture for Subcubic Multigraphs (`OMA.R_opg_5_flow_conjecture_R1.H1`):
`|V| = 3`, parallel-bundle multigraphs, loop elimination, and Kochol's small-order split.

-- Credit: @biondadave, @DevinWatson

Proves `OMA.R_opg_5_flow_conjecture_R1.H1` unconditionally for:
1. all `3`-vertex bridgeless multigraphs (`Fintype.card V = 3`),
2. all multigraphs on arbitrary `|V|` in which every non-loop edge has a parallel companion, and
3. loop elimination reducing arbitrary bridgeless subcubic multigraphs to loopless (`∀ e, tail e ≠ head e`)
   bridgeless subcubic multigraphs,
and splits remaining `4 ≤ Fintype.card V` loopless bridgeless subcubic multigraphs containing a
multiplicity-`1` edge into the verified small-order regime `4 ≤ Fintype.card V ≤ 27` (`H1`, Celmins / Kochol)
and the open `28 ≤ Fintype.card V` subcubic Tutte `5`-flow regime (`H2`).
-/

namespace OMA.R_opg_5_flow_conjecture_R1_H1_R1

open OMA.S_opg_5_flow_conjecture


private lemma sum_alt_even (m : ℕ) :
    (∑ i : Fin (2 * m), (if i.val % 2 = 0 then (1 : ℤ) else -1)) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have h0 : (2 * m) % 2 = 0 := by omega
    have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    rw [if_pos h0, if_neg h1, ih]
    norm_num

private lemma zero_sum_fin (N : ℕ) (hN : 2 ≤ N) :
    ∃ g : Fin N → ℤ, (∀ i : Fin N, 0 < |g i| ∧ |g i| < 5) ∧ (∑ i : Fin N, g i) = 0 := by
  by_cases heven : N % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = 2 * m := ⟨N / 2, by omega⟩
    subst hm
    refine ⟨fun i => if i.val % 2 = 0 then 1 else -1, ?_, sum_alt_even m⟩
    intro i
    by_cases h : i.val % 2 = 0 <;> simp [h]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = 2 * m + 3 := ⟨(N - 3) / 2, by omega⟩
    subst hm
    let g : Fin (2 * m + 3) → ℤ := fun i =>
      if i.val = 0 then 2
      else if i.val = 1 then -1
      else if i.val = 2 then -1
      else if (i.val - 3) % 2 = 0 then 1 else -1
    refine ⟨g, ?_, ?_⟩
    · intro i
      dsimp only [g]
      split_ifs <;> norm_num
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hg0 : g 0 = 2 := by dsimp only [g]; norm_num
      have hg1 : g (Fin.succ 0) = -1 := by
        dsimp only [g]
        simp only [Fin.val_succ, Fin.val_zero]
        norm_num
      have hg2 : g (Fin.succ (Fin.succ 0)) = -1 := by
        dsimp only [g]
        simp only [Fin.val_succ, Fin.val_zero]
        norm_num
      have hrest : (∑ j : Fin (2 * m), g j.succ.succ.succ) =
          ∑ j : Fin (2 * m), (if j.val % 2 = 0 then (1 : ℤ) else -1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        simp only [Fin.val_succ]
        have hj0 : j.val + 1 + 1 + 1 ≠ 0 := by omega
        have hj1 : j.val + 1 + 1 + 1 ≠ 1 := by omega
        have hj2 : j.val + 1 + 1 + 1 ≠ 2 := by omega
        have hsub : j.val + 1 + 1 + 1 - 3 = j.val := by omega
        rw [if_neg hj0, if_neg hj1, if_neg hj2]
        simp only [hsub]
      rw [hg0, hg1, hg2, hrest, sum_alt_even m]
      norm_num

private lemma unit_sum_fin (N : ℕ) (hN : 1 ≤ N) :
    ∃ g : Fin N → ℤ, (∀ i : Fin N, 0 < |g i| ∧ |g i| < 5) ∧ (∑ i : Fin N, g i) = 1 := by
  by_cases hodd : N % 2 = 1
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = 2 * m + 1 := ⟨N / 2, by omega⟩
    subst hm
    let g : Fin (2 * m + 1) → ℤ := fun i =>
      if i.val = 0 then 1 else if (i.val - 1) % 2 = 0 then 1 else -1
    refine ⟨g, ?_, ?_⟩
    · intro i
      dsimp only [g]
      split_ifs <;> norm_num
    · rw [Fin.sum_univ_succ]
      have hg0 : g 0 = 1 := by dsimp only [g]; norm_num
      have hrest : (∑ j : Fin (2 * m), g j.succ) =
          ∑ j : Fin (2 * m), (if j.val % 2 = 0 then (1 : ℤ) else -1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        simp only [Fin.val_succ]
        have hj0 : j.val + 1 ≠ 0 := by omega
        rw [if_neg hj0]
        simp only [Nat.add_sub_cancel]
      rw [hg0, hrest, sum_alt_even m]
      norm_num
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, N = 2 * m + 2 := ⟨(N - 2) / 2, by omega⟩
    subst hm
    let g : Fin (2 * m + 2) → ℤ := fun i =>
      if i.val = 0 then 2
      else if i.val = 1 then -1
      else if (i.val - 2) % 2 = 0 then 1 else -1
    refine ⟨g, ?_, ?_⟩
    · intro i
      dsimp only [g]
      split_ifs <;> norm_num
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hg0 : g 0 = 2 := by dsimp only [g]; norm_num
      have hg1 : g (Fin.succ 0) = -1 := by
        dsimp only [g]
        simp only [Fin.val_succ, Fin.val_zero]
        norm_num
      have hrest : (∑ j : Fin (2 * m), g j.succ.succ) =
          ∑ j : Fin (2 * m), (if j.val % 2 = 0 then (1 : ℤ) else -1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        simp only [Fin.val_succ]
        have hj0 : j.val + 1 + 1 ≠ 0 := by omega
        have hj1 : j.val + 1 + 1 ≠ 1 := by omega
        have hsub : j.val + 1 + 1 - 2 = j.val := by omega
        rw [if_neg hj0, if_neg hj1]
        simp only [hsub]
      rw [hg0, hg1, hrest, sum_alt_even m]
      norm_num

private lemma realize_bundle_fin (N : ℕ) (t : ℤ)
    (ht : (t = 0 ∧ (N = 0 ∨ 2 ≤ N)) ∨ ((t = 1 ∨ t = -1) ∧ 1 ≤ N)) :
    ∃ g : Fin N → ℤ, (∀ i : Fin N, 0 < |g i| ∧ |g i| < 5) ∧ (∑ i : Fin N, g i) = t := by
  rcases ht with ⟨rfl, rfl | hN2⟩ | ⟨rfl | rfl, hN1⟩
  · exact ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  · exact zero_sum_fin N hN2
  · exact unit_sum_fin N hN1
  · obtain ⟨g, hg_bd, hg_sum⟩ := unit_sum_fin N hN1
    refine ⟨fun i => -g i, fun i => by rw [abs_neg]; exact hg_bd i, ?_⟩
    rw [Finset.sum_neg_distrib, hg_sum]

private lemma exists_pair_flow {n : ℕ} {E : Type} [Fintype E]
    (tail head : E → Fin n) (i j : Fin n) (t : ℤ) :
    ∃ φ : E → ℤ,
      (i < j →
        ((t = 0 ∧ ((Finset.univ.filter (fun e : E =>
            (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))).card = 0 ∨
          2 ≤ (Finset.univ.filter (fun e : E =>
            (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))).card)) ∨
         ((t = 1 ∨ t = -1) ∧ 1 ≤ (Finset.univ.filter (fun e : E =>
            (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))).card)) →
        (∀ e ∈ Finset.univ.filter (fun e : E =>
            (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i)),
          0 < |φ e| ∧ |φ e| < 5) ∧
        (∀ v : Fin n,
          (∑ e ∈ Finset.univ.filter (fun e : E =>
              (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i)),
            ((if head e = v then φ e else 0) - (if tail e = v then φ e else 0))) =
            if v = j then t else if v = i then -t else 0)) := by
  classical
  let B : Finset E := Finset.univ.filter (fun e : E =>
    (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))
  by_cases hcond : i < j ∧
      ((t = 0 ∧ (B.card = 0 ∨ 2 ≤ B.card)) ∨ ((t = 1 ∨ t = -1) ∧ 1 ≤ B.card))
  · obtain ⟨hij, hreal⟩ := hcond
    have hij_ne : i ≠ j := ne_of_lt hij
    obtain ⟨g, hg_bd, hg_sum⟩ := realize_bundle_fin B.card t hreal
    let eB : B ≃ Fin B.card :=
      (Fintype.equivFin B).trans (Fin.castOrderIso (Fintype.card_coe B)).toEquiv
    let sgn : E → ℤ := fun e => if head e = j then 1 else -1
    let φ : E → ℤ := fun e => if he : e ∈ B then sgn e * g (eB ⟨e, he⟩) else 1
    refine ⟨φ, fun _ _ => ⟨?_, ?_⟩⟩
    · intro e he
      dsimp only [φ]
      rw [dif_pos he]
      have hbd := hg_bd (eB ⟨e, he⟩)
      dsimp only [sgn]
      split_ifs with hh
      · rw [one_mul]; exact hbd
      · rw [neg_one_mul, abs_neg]; exact hbd
    · have hsum_sgn : (∑ e ∈ B, sgn e * φ e) = t := by
        calc (∑ e ∈ B, sgn e * φ e)
            = ∑ e : B, sgn e.1 * φ e.1 := (Finset.sum_coe_sort B (fun e => sgn e * φ e)).symm
          _ = ∑ e : B, g (eB e) := by
            refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
            dsimp only [φ]
            rw [dif_pos he]
            dsimp only [sgn]
            split_ifs <;> ring
          _ = ∑ k : Fin B.card, g k := Fintype.sum_equiv eB _ g (fun _ => rfl)
          _ = t := hg_sum
      intro v
      by_cases hvj : v = j
      · subst hvj
        rw [if_pos rfl]
        have hcongr : (∑ e ∈ B, ((if head e = v then φ e else 0) - (if tail e = v then φ e else 0))) =
            ∑ e ∈ B, sgn e * φ e := by
          refine Finset.sum_congr rfl fun e he => ?_
          rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · dsimp only [sgn]; simp [ht, hh, hij_ne]
          · dsimp only [sgn]; simp [ht, hh, hij_ne]
        rw [hcongr, hsum_sgn]
      · rw [if_neg hvj]
        by_cases hvi : v = i
        · subst hvi
          rw [if_pos rfl]
          have hcongr : (∑ e ∈ B, ((if head e = v then φ e else 0) - (if tail e = v then φ e else 0))) =
              - ∑ e ∈ B, sgn e * φ e := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e he => ?_
            rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · dsimp only [sgn]; simp [ht, hh, hij_ne.symm]
            · dsimp only [sgn]
              rw [ht, hh, if_pos rfl, if_neg hij_ne.symm, if_neg hij_ne]
              ring
          rw [hcongr, hsum_sgn]
        · rw [if_neg hvi]
          refine Finset.sum_eq_zero fun e he => ?_
          rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩ <;>
            simp [ht, hh, Ne.symm hvj, Ne.symm hvi]
  · refine ⟨fun _ => 1, fun hij hreal => (hcond ⟨hij, hreal⟩).elim⟩

private lemma flow_from_net_matrix {n : ℕ} {E : Type} [Fintype E]
    (tail head : E → Fin n) (T : Fin n → Fin n → ℤ)
    (hskew : ∀ i j : Fin n, T j i = - T i j)
    (hkirch : ∀ v : Fin n, (∑ u : Fin n, T u v) = 0)
    (hreal : ∀ i j : Fin n, i < j →
      ((T i j = 0 ∧ ((Finset.univ.filter (fun e : E =>
          (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))).card = 0 ∨
        2 ≤ (Finset.univ.filter (fun e : E =>
          (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))).card)) ∨
       ((T i j = 1 ∨ T i j = -1) ∧ 1 ≤ (Finset.univ.filter (fun e : E =>
          (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))).card))) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  classical
  let B : Fin n → Fin n → Finset E := fun i j =>
    Finset.univ.filter (fun e : E => (tail e = i ∧ head e = j) ∨ (tail e = j ∧ head e = i))
  let φ : Fin n → Fin n → E → ℤ := fun i j =>
    Classical.choose (exists_pair_flow tail head i j (T i j))
  have hφ_spec : ∀ i j : Fin n, i < j →
      (∀ e ∈ B i j, 0 < |φ i j e| ∧ |φ i j e| < 5) ∧
      (∀ v : Fin n,
        (∑ e ∈ B i j, ((if head e = v then φ i j e else 0) - (if tail e = v then φ i j e else 0))) =
          if v = j then T i j else if v = i then - T i j else 0) :=
    fun i j hij => Classical.choose_spec (exists_pair_flow tail head i j (T i j)) hij (hreal i j hij)
  have hmin_max_of_mem : ∀ {i j : Fin n} {e : E}, i < j → e ∈ B i j →
      tail e ≠ head e ∧ min (tail e) (head e) = i ∧ max (tail e) (head e) = j := by
    intro i j e hij he
    rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh]
      exact ⟨ne_of_lt hij, min_eq_left hij.le, max_eq_right hij.le⟩
    · rw [ht, hh]
      exact ⟨(ne_of_lt hij).symm, min_eq_right hij.le, max_eq_left hij.le⟩
  let f : E → ℤ := fun e =>
    if tail e = head e then 1 else φ (min (tail e) (head e)) (max (tail e) (head e)) e
  refine ⟨f, ?_, ?_⟩
  · intro e
    dsimp only [f]
    by_cases hloop : tail e = head e
    · rw [if_pos hloop]; norm_num
    · rw [if_neg hloop]
      have hlt : min (tail e) (head e) < max (tail e) (head e) := min_lt_max.mpr hloop
      have hmem : e ∈ B (min (tail e) (head e)) (max (tail e) (head e)) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
        rcases le_total (tail e) (head e) with hle | hle
        · left; exact ⟨(min_eq_left hle).symm, (max_eq_right hle).symm⟩
        · right; exact ⟨(max_eq_left hle).symm, (min_eq_right hle).symm⟩
      exact (hφ_spec _ _ hlt).1 e hmem
  · intro v
    rw [← sub_eq_zero]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)
    let U : Finset E := P.biUnion (fun p => B p.1 p.2)
    have hdisj : (P : Set (Fin n × Fin n)).PairwiseDisjoint (fun p => B p.1 p.2) := by
      intro p₁ hp₁ p₂ hp₂ hp_ne
      change Disjoint (B p₁.1 p₁.2) (B p₂.1 p₂.2)
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      have h₁ := hmin_max_of_mem (Finset.mem_filter.mp hp₁).2 he₁
      have h₂ := hmin_max_of_mem (Finset.mem_filter.mp hp₂).2 he₂
      exact hp_ne (Prod.ext (h₁.2.1.symm.trans h₂.2.1) (h₁.2.2.symm.trans h₂.2.2))
    have hsplit : (∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) =
        (∑ e ∈ U, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) +
        (∑ e ∈ Finset.univ \ U, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) :=
      (Finset.sum_sdiff (Finset.subset_univ U)).symm.trans (add_comm _ _)
    have hloops : (∑ e ∈ Finset.univ \ U,
        ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have heq : tail e = head e := by
        by_contra hne
        have hlt : min (tail e) (head e) < max (tail e) (head e) := min_lt_max.mpr hne
        have hp_mem : (min (tail e) (head e), max (tail e) (head e)) ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hb_mem : e ∈ B (min (tail e) (head e)) (max (tail e) (head e)) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
          rcases le_total (tail e) (head e) with hle | hle
          · left; exact ⟨(min_eq_left hle).symm, (max_eq_right hle).symm⟩
          · right; exact ⟨(max_eq_left hle).symm, (min_eq_right hle).symm⟩
        exact (Finset.mem_sdiff.mp he).2 (Finset.mem_biUnion.mpr ⟨_, hp_mem, hb_mem⟩)
      simp [heq]
    rw [hsplit, hloops, add_zero, Finset.sum_biUnion hdisj]
    have hp_sum : ∀ p ∈ P,
        (∑ e ∈ B p.1 p.2, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) =
          if v = p.2 then T p.1 v else if v = p.1 then T p.2 v else 0 := by
      rintro ⟨i, j⟩ hp
      have hij : i < j := (Finset.mem_filter.mp hp).2
      have hcongr : (∑ e ∈ B i j, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) =
          ∑ e ∈ B i j, ((if head e = v then φ i j e else 0) - (if tail e = v then φ i j e else 0)) := by
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨hne, hmin, hmax⟩ := hmin_max_of_mem hij he
        have hfe : f e = φ i j e := by
          dsimp only [f]
          rw [if_neg hne, hmin, hmax]
        rw [hfe]
      rw [hcongr, (hφ_spec i j hij).2 v]
      dsimp
      split_ifs with hvj hvi
      · subst hvj; rfl
      · subst hvi; exact (hskew v j).symm
      · rfl
    rw [Finset.sum_congr rfl hp_sum]
    dsimp only [P]
    rw [Finset.sum_filter]
    change (∑ p : Fin n × Fin n,
      if p.1 < p.2 then (if v = p.2 then T p.1 v else if v = p.1 then T p.2 v else 0) else 0) = 0
    rw [Fintype.sum_prod_type]
    have hsplit_ite : ∀ i j : Fin n,
        (if i < j then (if v = j then T i v else if v = i then T j v else 0) else 0) =
          (if j = v then (if i < v then T i v else 0) else 0) +
          (if i = v then (if v < j then T j v else 0) else 0) := by
      intro i j
      by_cases hij : i < j <;> by_cases hvj : v = j <;> by_cases hvi : v = i
      · subst hvj; exact (lt_irrefl _ (hvi ▸ hij)).elim
      · subst hvj; simp [hij, Ne.symm hvi]
      · subst hvi; simp [hij, hvj, Ne.symm hvj]
      · simp [hij, hvj, hvi, Ne.symm hvj, Ne.symm hvi]
      · subst hvj; subst hvi; simp
      · subst hvj; simp [hij, Ne.symm hvi]
      · subst hvi; simp [hij, Ne.symm hvj]
      · simp [hij, Ne.symm hvj, Ne.symm hvi]
    simp_rw [hsplit_ite, Finset.sum_add_distrib]
    have h1 : (∑ x : Fin n, ∑ y : Fin n, if y = v then (if x < v then T x v else 0) else 0) =
        ∑ u : Fin n, if u < v then T u v else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      simp
    have h2 : (∑ x : Fin n, ∑ y : Fin n, if x = v then (if v < y then T y v else 0) else 0) =
        ∑ u : Fin n, if v < u then T u v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hTvv : T v v = 0 := by
      have := hskew v v
      omega
    have hcomb : (∑ u : Fin n, ((if u < v then T u v else 0) + (if v < u then T u v else 0))) =
        ∑ u : Fin n, T u v := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · rw [if_pos hlt, if_neg (lt_asymm hlt), add_zero]
      · simp [hTvv]
      · rw [if_neg (lt_asymm hgt), if_pos hgt, zero_add]
    rw [hcomb, hkirch v]

private lemma transport_flow {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {n : ℕ} (eV : V ≃ Fin n) (tail head : E → V)
    (hflow : ∃ f : E → ℤ, IsNowhereZeroFlow (fun e => eV (tail e)) (fun e => eV (head e)) 5 f) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  obtain ⟨f, hf_bd, hf_bal⟩ := hflow
  refine ⟨f, hf_bd, fun v => ?_⟩
  have h1 : Finset.univ.filter (fun e : E => head e = v) =
      Finset.univ.filter (fun e : E => eV (head e) = eV v) := by
    ext e
    simp [eV.apply_eq_iff_eq]
  have h2 : Finset.univ.filter (fun e : E => tail e = v) =
      Finset.univ.filter (fun e : E => eV (tail e) = eV v) := by
    ext e
    simp [eV.apply_eq_iff_eq]
  rw [h1, h2]
  exact hf_bal (eV v)

private lemma transport_bridgeless {V E : Type} {n : ℕ} (eV : V ≃ Fin n)
    (tail head : E → V) (hbr : Bridgeless tail head) :
    Bridgeless (fun e => eV (tail e)) (fun e => eV (head e)) := by
  intro e
  have hreach : ∀ x y : V,
      Relation.ReflTransGen (AdjWithout tail head e) x y →
        Relation.ReflTransGen (AdjWithout (fun e' => eV (tail e')) (fun e' => eV (head e')) e)
          (eV x) (eV y) := by
    intro x y hr
    induction hr with
    | refl => exact .refl
    | @tail b c _ hstep ih =>
      obtain ⟨e', he'_ne, ⟨ht, hh⟩ | ⟨ht, hh⟩⟩ := hstep
      · exact ih.tail ⟨e', he'_ne, Or.inl ⟨congrArg eV ht, congrArg eV hh⟩⟩
      · exact ih.tail ⟨e', he'_ne, Or.inr ⟨congrArg eV ht, congrArg eV hh⟩⟩
  exact hreach (tail e) (head e) (hbr e)

private lemma companion_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hcomp : ¬ ∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  apply transport_flow eV tail head
  let tail' : E → Fin (Fintype.card V) := fun e => eV (tail e)
  let head' : E → Fin (Fintype.card V) := fun e => eV (head e)
  refine flow_from_net_matrix tail' head' (fun _ _ => 0) (fun _ _ => by simp) (fun _ => by simp) ?_
  intro i j hij
  left
  refine ⟨rfl, ?_⟩
  let B : Finset E := Finset.univ.filter (fun e : E =>
    (tail' e = i ∧ head' e = j) ∨ (tail' e = j ∧ head' e = i))
  by_cases hB0 : B.card = 0
  · exact Or.inl hB0
  · right
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hB0)
    have hne₀ : tail e₀ ≠ head e₀ := by
      intro heq
      have h' : tail' e₀ = head' e₀ := congrArg eV heq
      rcases (Finset.mem_filter.mp he₀).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact (ne_of_lt hij) (ht.symm.trans (h'.trans hh))
      · exact (ne_of_lt hij) (hh.symm.trans (h'.symm.trans ht))
    have hex_comp : ∃ e' : E, e' ≠ e₀ ∧
        ((tail e' = tail e₀ ∧ head e' = head e₀) ∨ (tail e' = head e₀ ∧ head e' = tail e₀)) := by
      by_contra hnone
      refine hcomp ⟨e₀, hne₀, fun e' he' hpar => hnone ⟨e', he', hpar⟩⟩
    obtain ⟨e₁, he₁_ne, hpar⟩ := hex_comp
    have he₁_mem : e₁ ∈ B := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, ?_⟩
      have hpar' : (tail' e₁ = tail' e₀ ∧ head' e₁ = head' e₀) ∨
          (tail' e₁ = head' e₀ ∧ head' e₁ = tail' e₀) := by
        rcases hpar with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact Or.inl ⟨congrArg eV ht, congrArg eV hh⟩
        · exact Or.inr ⟨congrArg eV ht, congrArg eV hh⟩
      rcases (Finset.mem_filter.mp he₀).2 with ⟨ht₀, hh₀⟩ | ⟨ht₀, hh₀⟩ <;>
        rcases hpar' with ⟨ht₁, hh₁⟩ | ⟨ht₁, hh₁⟩
      · exact Or.inl ⟨ht₁.trans ht₀, hh₁.trans hh₀⟩
      · exact Or.inr ⟨ht₁.trans hh₀, hh₁.trans ht₀⟩
      · exact Or.inr ⟨ht₁.trans ht₀, hh₁.trans hh₀⟩
      · exact Or.inl ⟨ht₁.trans hh₀, hh₁.trans ht₀⟩
    have hsub : ({e₁, e₀} : Finset E) ⊆ B :=
      Finset.insert_subset_iff.mpr ⟨he₁_mem, Finset.singleton_subset_iff.mpr he₀⟩
    have hpair : ({e₁, e₀} : Finset E).card = 2 := Finset.card_pair he₁_ne
    have hle := Finset.card_le_card hsub
    change 2 ≤ B.card
    omega

private lemma no_isolated_nonloop_vertex_cut {E : Type} [Fintype E]
    (tail head : E → Fin 3) (hbr : Bridgeless tail head)
    (z w₁ w₂ : Fin 3) (hz₁ : z ≠ w₁) (hz₂ : z ≠ w₂) (hw₁₂ : w₁ ≠ w₂)
    (hempty : (Finset.univ.filter (fun e : E =>
      (tail e = z ∧ head e = w₁) ∨ (tail e = w₁ ∧ head e = z))).card = 0) :
    (Finset.univ.filter (fun e : E =>
      (tail e = z ∧ head e = w₂) ∨ (tail e = w₂ ∧ head e = z))).card ≠ 1 := by
  intro hcard1
  let B₁ := Finset.univ.filter (fun e : E =>
    (tail e = z ∧ head e = w₁) ∨ (tail e = w₁ ∧ head e = z))
  let B₂ := Finset.univ.filter (fun e : E =>
    (tail e = z ∧ head e = w₂) ∨ (tail e = w₂ ∧ head e = z))
  change B₁.card = 0 at hempty
  change B₂.card = 1 at hcard1
  have hB₁_empty : B₁ = ∅ := Finset.card_eq_zero.mp hempty
  obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp hcard1
  have he₀_mem : e₀ ∈ B₂ := he₀_eq ▸ Finset.mem_singleton_self e₀
  have huniv3 : ∀ x : Fin 3, x = z ∨ x = w₁ ∨ x = w₂ := by
    intro x
    fin_cases x <;> fin_cases z <;> fin_cases w₁ <;> fin_cases w₂ <;> simp_all
  have hstep_inv : ∀ x y : Fin 3, AdjWithout tail head e₀ x y → (x = z ↔ y = z) := by
    intro x y ⟨e', he'_ne, hdir⟩
    have he'_not₁ : e' ∉ B₁ := by rw [hB₁_empty]; exact Finset.notMem_empty e'
    have he'_not₂ : e' ∉ B₂ := by rw [he₀_eq, Finset.mem_singleton]; exact he'_ne
    have hloop_at_z : tail e' = z ∨ head e' = z → tail e' = z ∧ head e' = z := by
      intro htouch
      rcases htouch with htz | hhz
      · refine ⟨htz, ?_⟩
        rcases huniv3 (head e') with hhz | hhw₁ | hhw₂
        · exact hhz
        · exfalso; exact he'_not₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ e', Or.inl ⟨htz, hhw₁⟩⟩)
        · exfalso; exact he'_not₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ e', Or.inl ⟨htz, hhw₂⟩⟩)
      · refine ⟨?_, hhz⟩
        rcases huniv3 (tail e') with htz | htw₁ | htw₂
        · exact htz
        · exfalso; exact he'_not₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ e', Or.inr ⟨htw₁, hhz⟩⟩)
        · exfalso; exact he'_not₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ e', Or.inr ⟨htw₂, hhz⟩⟩)
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · constructor
      · intro htz; exact (hloop_at_z (Or.inl htz)).2
      · intro hhz; exact (hloop_at_z (Or.inr hhz)).1
    · constructor
      · intro hhz; exact (hloop_at_z (Or.inr hhz)).1
      · intro htz; exact (hloop_at_z (Or.inl htz)).2
  have hreach_inv : ∀ x y : Fin 3,
      Relation.ReflTransGen (AdjWithout tail head e₀) x y → (x = z ↔ y = z) := by
    intro x y hr
    induction hr with
    | refl => exact Iff.rfl
    | tail _ hstep ih => exact ih.trans (hstep_inv _ _ hstep)
  have hiff := hreach_inv (tail e₀) (head e₀) (hbr e₀)
  rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact hz₂ ((hiff.mp ht).symm.trans hh)
  · exact hz₂ ((hiff.mpr hh).symm.trans ht)

private lemma card_three_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hV3 : Fintype.card V = 3) (hbr : Bridgeless tail head) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  let eV : V ≃ Fin 3 := Fintype.equivFinOfCardEq hV3
  apply transport_flow eV tail head
  let tail' : E → Fin 3 := fun e => eV (tail e)
  let head' : E → Fin 3 := fun e => eV (head e)
  have hbr' : Bridgeless tail' head' := transport_bridgeless eV tail head hbr
  let B : Fin 3 → Fin 3 → Finset E := fun i j =>
    Finset.univ.filter (fun e : E => (tail' e = i ∧ head' e = j) ∨ (tail' e = j ∧ head' e = i))
  have hsymm_card : ∀ i j : Fin 3, (B i j).card = (B j i).card := by
    intro i j
    refine congrArg Finset.card ?_
    ext e
    simp [B, or_comm]
  by_cases hall_pos : 1 ≤ (B 0 1).card ∧ 1 ≤ (B 0 2).card ∧ 1 ≤ (B 1 2).card
  · let T : Fin 3 → Fin 3 → ℤ := fun i j =>
      if i = 0 ∧ j = 1 then 1
      else if i = 1 ∧ j = 0 then -1
      else if i = 1 ∧ j = 2 then 1
      else if i = 2 ∧ j = 1 then -1
      else if i = 0 ∧ j = 2 then -1
      else if i = 2 ∧ j = 0 then 1
      else 0
    have hskew : ∀ i j : Fin 3, T j i = - T i j := by decide
    have hkirch : ∀ v : Fin 3, (∑ u : Fin 3, T u v) = 0 := by decide
    refine flow_from_net_matrix tail' head' T hskew hkirch ?_
    intro i j hij
    right
    fin_cases i <;> fin_cases j
    all_goals
      try exact ( absurd hij (by decide) )
    · exact ⟨Or.inl (by decide), hall_pos.1⟩
    · exact ⟨Or.inr (by decide), hall_pos.2.1⟩
    · exact ⟨Or.inl (by decide), hall_pos.2.2⟩
  · have hzero : (B 0 1).card = 0 ∨ (B 0 2).card = 0 ∨ (B 1 2).card = 0 := by omega
    have hno1_01 : (B 0 1).card ≠ 1 := by
      rcases hzero with h01 | h02 | h12
      · omega
      · exact no_isolated_nonloop_vertex_cut tail' head' hbr' 0 2 1
          (by decide) (by decide) (by decide) h02
      · have h12' : (B 1 2).card = 0 := h12
        have h10_ne1 := no_isolated_nonloop_vertex_cut tail' head' hbr' 1 2 0
          (by decide) (by decide) (by decide) h12'
        rwa [hsymm_card 0 1]
    have hno1_02 : (B 0 2).card ≠ 1 := by
      rcases hzero with h01 | h02 | h12
      · exact no_isolated_nonloop_vertex_cut tail' head' hbr' 0 1 2
          (by decide) (by decide) (by decide) h01
      · omega
      · have h21 : (B 2 1).card = 0 := (hsymm_card 2 1).trans h12
        have h20_ne1 := no_isolated_nonloop_vertex_cut tail' head' hbr' 2 1 0
          (by decide) (by decide) (by decide) h21
        rwa [hsymm_card 0 2]
    have hno1_12 : (B 1 2).card ≠ 1 := by
      rcases hzero with h01 | h02 | h12
      · have h10 : (B 1 0).card = 0 := (hsymm_card 1 0).trans h01
        exact no_isolated_nonloop_vertex_cut tail' head' hbr' 1 0 2
          (by decide) (by decide) (by decide) h10
      · have h20 : (B 2 0).card = 0 := (hsymm_card 2 0).trans h02
        have h21_ne1 := no_isolated_nonloop_vertex_cut tail' head' hbr' 2 0 1
          (by decide) (by decide) (by decide) h20
        rwa [hsymm_card 1 2]
      · omega
    refine flow_from_net_matrix tail' head' (fun _ _ => 0) (fun _ _ => by simp) (fun _ => by simp) ?_
    intro i j hij
    left
    refine ⟨rfl, ?_⟩
    fin_cases i <;> fin_cases j
    all_goals
      try exact ( absurd hij (by decide) )
    · change (B 0 1).card = 0 ∨ 2 ≤ (B 0 1).card; omega
    · change (B 0 2).card = 0 ∨ 2 ≤ (B 0 2).card; omega
    · change (B 1 2).card = 0 ∨ 2 ≤ (B 1 2).card; omega


private lemma loop_free_reduction {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hbr : Bridgeless tail head)
    (hdeg : ∀ v : V, (Finset.univ.filter (fun e : E => head e = v)).card +
      (Finset.univ.filter (fun e : E => tail e = v)).card ≤ 3)
    (hsimp : ∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e)))
    (hsolve : ∀ (E' : Type) [Fintype E'] (tail' head' : E' → V),
      Bridgeless tail' head' →
      (∀ e' : E', tail' e' ≠ head' e') →
      (∀ v : V, (Finset.univ.filter (fun e' : E' => head' e' = v)).card +
        (Finset.univ.filter (fun e' : E' => tail' e' = v)).card ≤ 3) →
      (∃ e' : E', ∀ d' : E', d' ≠ e' →
        ¬ ((tail' d' = tail' e' ∧ head' d' = head' e') ∨
          (tail' d' = head' e' ∧ head' d' = tail' e'))) →
      ∃ f' : E' → ℤ, IsNowhereZeroFlow tail' head' 5 f') :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  have : DecidableEq E := Classical.decEq E
  let NL : Finset E := Finset.univ.filter (fun e : E => tail e ≠ head e)
  let tail' : ↥NL → V := fun e' => tail e'.1
  let head' : ↥NL → V := fun e' => head e'.1
  have hloopless' : ∀ e' : ↥NL, tail' e' ≠ head' e' :=
    fun e' => (Finset.mem_filter.mp e'.2).2
  have hbr' : Bridgeless tail' head' := by
    intro e₀
    have hreach : ∀ x y : V,
        Relation.ReflTransGen (AdjWithout tail head e₀.1) x y →
          Relation.ReflTransGen (AdjWithout tail' head' e₀) x y := by
      intro x y hr
      induction hr with
      | refl => exact .refl
      | @tail b c _ hstep ih =>
        obtain ⟨e₁, he₁_ne, hdir⟩ := hstep
        by_cases hloop : tail e₁ = head e₁
        · have hbc : b = c := by
            rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
            · exact ht.symm.trans (hloop.trans hh)
            · exact hh.symm.trans (hloop.symm.trans ht)
          rwa [← hbc]
        · have he₁_NL : e₁ ∈ NL := Finset.mem_filter.mpr ⟨Finset.mem_univ e₁, hloop⟩
          have hsub_ne : (⟨e₁, he₁_NL⟩ : ↥NL) ≠ e₀ :=
            fun h => he₁_ne (congrArg Subtype.val h)
          exact ih.tail ⟨⟨e₁, he₁_NL⟩, hsub_ne, hdir⟩
    exact hreach (tail e₀.1) (head e₀.1) (hbr e₀.1)
  have hval_inj : Function.Injective (fun e' : ↥NL => e'.1) :=
    fun _ _ h => Subtype.ext h
  have hdeg' : ∀ v : V,
      (Finset.univ.filter (fun e' : ↥NL => head' e' = v)).card +
        (Finset.univ.filter (fun e' : ↥NL => tail' e' = v)).card ≤ 3 := by
    intro v
    have hle_h :
        (Finset.univ.filter (fun e' : ↥NL => head' e' = v)).card ≤
          (Finset.univ.filter (fun e : E => head e = v)).card := by
      rw [← Finset.card_image_of_injective _ hval_inj]
      refine Finset.card_le_card ?_
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, (Finset.mem_filter.mp he').2⟩
    have hle_t :
        (Finset.univ.filter (fun e' : ↥NL => tail' e' = v)).card ≤
          (Finset.univ.filter (fun e : E => tail e = v)).card := by
      rw [← Finset.card_image_of_injective _ hval_inj]
      refine Finset.card_le_card ?_
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ e'.1, (Finset.mem_filter.mp he').2⟩
    exact (Nat.add_le_add hle_h hle_t).trans (hdeg v)
  have hsimp' : ∃ e' : ↥NL, ∀ d' : ↥NL, d' ≠ e' →
      ¬ ((tail' d' = tail' e' ∧ head' d' = head' e') ∨
        (tail' d' = head' e' ∧ head' d' = tail' e')) := by
    obtain ⟨e₀, he₀_nl, he₀_simp⟩ := hsimp
    exact ⟨⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀_nl⟩⟩,
      fun d' hd' hpar => he₀_simp d'.1 (fun h => hd' (Subtype.ext h)) hpar⟩
  obtain ⟨f', hf'_bd, hf'_bal⟩ := hsolve ↥NL tail' head' hbr' hloopless' hdeg' hsimp'
  let f : E → ℤ := fun e => if he : e ∈ NL then f' ⟨e, he⟩ else 1
  refine ⟨f, ?_, ?_⟩
  · intro e
    dsimp only [f]
    by_cases he : e ∈ NL
    · rw [dif_pos he]
      exact hf'_bd ⟨e, he⟩
    · rw [dif_neg he]
      norm_num
  · intro v
    rw [← sub_eq_zero, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    have hsplit :
        (∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) =
          (∑ e ∈ NL, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) +
          (∑ e ∈ Finset.univ \ NL,
            ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) :=
      (Finset.sum_sdiff (Finset.subset_univ NL)).symm.trans (add_comm _ _)
    have hloops :
        (∑ e ∈ Finset.univ \ NL,
          ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have heq : tail e = head e := by
        by_contra hne
        exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
      simp [heq]
    have hnonloops :
        (∑ e ∈ NL, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) =
          ∑ e' : ↥NL, ((if head' e' = v then f' e' else 0) - (if tail' e' = v then f' e' else 0)) := by
      rw [← Finset.sum_coe_sort NL
        (fun e => (if head e = v then f e else 0) - (if tail e = v then f e else 0))]
      refine Finset.sum_congr rfl fun e' _ => ?_
      have hfe : f e'.1 = f' e' := by
        dsimp only [f]
        rw [dif_pos e'.2]
      dsimp only [tail', head']
      rw [hfe]
    have hbal' :
        (∑ e' : ↥NL,
          ((if head' e' = v then f' e' else 0) - (if tail' e' = v then f' e' else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]
      exact hf'_bal v
    rw [hsplit, hloops, add_zero, hnonloops, hbal']

/-- Celmins (1984) / Kochol (2004): every loopless bridgeless subcubic multigraph on `4 ≤ |V| ≤ 27` vertices with a simple edge admits a nowhere-zero `5`-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    4 ≤ Fintype.card V → Fintype.card V ≤ 27 →
    Bridgeless tail head →
    (∀ e : E, tail e ≠ head e) →
    (∀ v : V, (Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card ≤ 3) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

/-- Open subcubic Tutte `5`-flow core: loopless bridgeless subcubic multigraphs on `28 ≤ |V|` vertices with a simple edge. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    28 ≤ Fintype.card V →
    Bridgeless tail head →
    (∀ e : E, tail e ≠ head e) →
    (∀ v : V, (Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card ≤ 3) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f


theorem main : H1 → H2 → OMA.R_opg_5_flow_conjecture_R1.H1 := by
  intro h1 h2 V E _ _ _ tail head hV3 hbr hdeg
  by_cases hsimp : ∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))
  · by_cases hcard3 : Fintype.card V = 3
    · exact card_three_case tail head hcard3 hbr
    · refine loop_free_reduction tail head hbr hdeg hsimp ?_
      intro E' _ tail' head' hbr' hloopless' hdeg' hsimp'
      by_cases hcard27 : Fintype.card V ≤ 27
      · exact h1 V E' tail' head' (by omega) hcard27 hbr' hloopless' hdeg' hsimp'
      · exact h2 V E' tail' head' (by omega) hbr' hloopless' hdeg' hsimp'
  · exact companion_case tail head hsimp

end OMA.R_opg_5_flow_conjecture_R1_H1_R1
