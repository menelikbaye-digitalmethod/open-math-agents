import OMAReductions.R_opg_3_flow_conjecture_R1
import Mathlib

/-!
Tutte's `3`-Flow Conjecture for `4`- and `5`-Edge-Connected Multigraphs (`OMA.R_opg_3_flow_conjecture_R1.H1`):
`|V| = 3`, parallel-bundle multigraphs, loop elimination, and `4`-cut vs `5`-edge-connected split.

-- Credit: @biondadave, @DevinWatson

Proves `OMA.R_opg_3_flow_conjecture_R1.H1` unconditionally for:
1. all `3`-vertex `4`-edge-connected multigraphs (`Fintype.card V = 3`, via `t = 0` bundle flows when one
   pair has `0` edges and `{±1, ±2}` bundle sums equal to `2` around `v₀ → v₁ → v₂ → v₀` when all three
   pairs are nonempty),
2. all multigraphs on arbitrary `|V|` in which every non-loop edge has a parallel companion, and
3. loop elimination reducing arbitrary multigraphs to loopless (`∀ e, tail e ≠ head e`) multigraphs,
and splits remaining `4 ≤ Fintype.card V` loopless multigraphs containing a multiplicity-`1` edge into
exact edge-connectivity `4` (`H1`, `¬ EdgeConnected tail head 5`) and exact edge-connectivity `5`
(`H2`, `EdgeConnected tail head 5`).
-/

namespace OMA.R_opg_3_flow_conjecture_R1_H1_R1

open OMA.S_opg_3_flow_conjecture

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

private lemma zero_sum_fin_ne1 (N : ℕ) (hN : N ≠ 1) :
    ∃ g : Fin N → ℤ, (∀ i, 0 < |g i| ∧ |g i| < 3) ∧ (∑ i : Fin N, g i) = 0 := by
  by_cases h0 : N = 0
  · subst h0
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
  · by_cases heven : N % 2 = 0
    · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
      subst hm
      refine ⟨fun i => if i.val % 2 = 0 then 1 else -1, ?_, sum_alt_even m⟩
      intro i
      by_cases h : i.val % 2 = 0 <;> simp [h]
    · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 3 := ⟨(N - 3) / 2, by omega⟩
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
        have h1 : (Fin.succ (0 : Fin (2 * m + 2)) : Fin (2 * m + 3)) = ⟨1, by omega⟩ := rfl
        have h2 : (Fin.succ (Fin.succ (0 : Fin (2 * m + 1))) : Fin (2 * m + 3)) = ⟨2, by omega⟩ := rfl
        have h3 : ∀ j : Fin (2 * m), (j.succ.succ.succ : Fin (2 * m + 3)) = ⟨j.val + 3, by omega⟩ :=
          fun j => Fin.ext (by simp)
        simp only [h1, h2, h3]
        have hg0 : g 0 = 2 := by dsimp only [g]; norm_num
        have hg1 : g ⟨1, by omega⟩ = -1 := by dsimp only [g]; norm_num
        have hg2 : g ⟨2, by omega⟩ = -1 := by dsimp only [g]; norm_num
        have hrest : (∑ j : Fin (2 * m), g ⟨j.val + 3, by omega⟩) =
            ∑ j : Fin (2 * m), (if j.val % 2 = 0 then (1 : ℤ) else -1) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [g]
          have hj0 : j.val + 3 ≠ 0 := by omega
          have hj1 : j.val + 3 ≠ 1 := by omega
          have hj2 : j.val + 3 ≠ 2 := by omega
          rw [if_neg hj0, if_neg hj1, if_neg hj2]
          simp only [Nat.add_sub_cancel]
        rw [hg0, hg1, hg2, hrest, sum_alt_even m]
        norm_num

private lemma unit_sum_fin_ge1 (N : ℕ) (hN : 1 ≤ N) :
    ∃ g : Fin N → ℤ, (∀ i, 0 < |g i| ∧ |g i| < 3) ∧ (∑ i : Fin N, g i) = 1 := by
  by_cases hodd : N % 2 = 1
  · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 1 := ⟨N / 2, by omega⟩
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
  · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m + 2 := ⟨(N - 2) / 2, by omega⟩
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
      have h1 : (Fin.succ (0 : Fin (2 * m + 1)) : Fin (2 * m + 2)) = ⟨1, by omega⟩ := rfl
      have h2 : ∀ j : Fin (2 * m), (j.succ.succ : Fin (2 * m + 2)) = ⟨j.val + 2, by omega⟩ :=
        fun j => Fin.ext (by simp)
      simp only [h1, h2]
      have hg0 : g 0 = 2 := by dsimp only [g]; norm_num
      have hg1 : g ⟨1, by omega⟩ = -1 := by dsimp only [g]; norm_num
      have hrest : (∑ j : Fin (2 * m), g ⟨j.val + 2, by omega⟩) =
          ∑ j : Fin (2 * m), (if j.val % 2 = 0 then (1 : ℤ) else -1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        have hj0 : j.val + 2 ≠ 0 := by omega
        have hj1 : j.val + 2 ≠ 1 := by omega
        rw [if_neg hj0, if_neg hj1]
        simp only [Nat.add_sub_cancel]
      rw [hg0, hg1, hrest, sum_alt_even m]
      norm_num

private lemma bundle_partial_flow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) {u w : V} (huw : u ≠ w) (B : Finset E)
    (hB : ∀ e ∈ B, (tail e = u ∧ head e = w) ∨ (tail e = w ∧ head e = u))
    (t : ℤ) (ht : (t = 0 ∧ B.card ≠ 1) ∨ (t = 1 ∧ 1 ≤ B.card)) :
    ∃ fB : E → ℤ,
      (∀ e ∉ B, fB e = 0) ∧
      (∀ e ∈ B, 0 < |fB e| ∧ |fB e| < 3) ∧
      (∀ v : V, (∑ e : E, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) =
        if v = w then t else if v = u then -t else 0) := by
  classical
  have hg_ex : ∃ g : Fin B.card → ℤ, (∀ i, 0 < |g i| ∧ |g i| < 3) ∧ (∑ i : Fin B.card, g i) = t := by
    rcases ht with ⟨rfl, hne1⟩ | ⟨rfl, hge1⟩
    · exact zero_sum_fin_ne1 B.card hne1
    · exact unit_sum_fin_ge1 B.card hge1
  rcases hg_ex with ⟨g_fin, hg_bd, hg_sum⟩
  let eB : B ≃ Fin B.card := (Fintype.equivFin B).trans (Fin.castOrderIso (Fintype.card_coe B)).toEquiv
  let sgn : E → ℤ := fun e => if head e = w then 1 else -1
  let fB : E → ℤ := fun e => if he : e ∈ B then sgn e * g_fin (eB ⟨e, he⟩) else 0
  have hsum_B : (∑ e ∈ B, sgn e * fB e) = t := by
    calc (∑ e ∈ B, sgn e * fB e)
        = ∑ e : B, sgn e.1 * fB e.1 := (Finset.sum_coe_sort B (fun e => sgn e * fB e)).symm
      _ = ∑ e : B, g_fin (eB e) := by
          refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
          dsimp only [fB]
          rw [dif_pos he]
          dsimp only [sgn]
          split_ifs <;> ring
      _ = ∑ i : Fin B.card, g_fin i := Fintype.sum_equiv eB _ g_fin (fun _ => rfl)
      _ = t := hg_sum
  refine ⟨fB, ?_, ?_, ?_⟩
  · intro e he
    dsimp only [fB]
    exact dif_neg he
  · intro e he
    dsimp only [fB]
    rw [dif_pos he]
    have hbd := hg_bd (eB ⟨e, he⟩)
    dsimp only [sgn]
    by_cases hh : head e = w
    · rw [if_pos hh, one_mul]; exact hbd
    · rw [if_neg hh, neg_one_mul, abs_neg]; exact hbd
  · intro v
    have hsplit : (∑ e : E, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) =
        (∑ e ∈ Finset.univ \ B, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) +
        (∑ e ∈ B, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) :=
      (Finset.sum_sdiff (Finset.subset_univ B)).symm
    have hout : (∑ e ∈ Finset.univ \ B,
        ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hnot : e ∉ B := (Finset.mem_sdiff.mp he).2
      have hf0 : fB e = 0 := by dsimp only [fB]; exact dif_neg hnot
      rw [hf0]
      simp
    rw [hsplit, hout, zero_add]
    by_cases hvw : v = w
    · rw [if_pos hvw, hvw]
      have hin : (∑ e ∈ B, ((if head e = w then fB e else 0) - (if tail e = w then fB e else 0))) =
          ∑ e ∈ B, sgn e * fB e := by
        refine Finset.sum_congr rfl fun e he => ?_
        dsimp only [sgn]
        rcases hB e he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
        · simp [ht_eq, hh_eq, huw]
        · simp [ht_eq, hh_eq, huw]
      rw [hin, hsum_B]
    · rw [if_neg hvw]
      by_cases hvu : v = u
      · rw [if_pos hvu, hvu]
        have hin : (∑ e ∈ B, ((if head e = u then fB e else 0) - (if tail e = u then fB e else 0))) =
            - ∑ e ∈ B, sgn e * fB e := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun e he => ?_
          dsimp only [sgn]
          rcases hB e he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
          · rw [ht_eq, hh_eq, if_neg huw.symm, if_pos rfl, if_pos rfl]; ring
          · rw [ht_eq, hh_eq, if_pos rfl, if_neg huw.symm, if_neg huw]; ring
        rw [hin, hsum_B]
      · rw [if_neg hvu]
        refine Finset.sum_eq_zero fun e he => ?_
        rcases hB e he with ⟨ht_eq, hh_eq⟩ | ⟨ht_eq, hh_eq⟩
        · simp [ht_eq, hh_eq, Ne.symm hvw, Ne.symm hvu]
        · simp [ht_eq, hh_eq, Ne.symm hvw, Ne.symm hvu]

private lemma net_flow_add {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (g₁ g₂ : E → ℤ) (v : V) :
    (∑ e : E, ((if head e = v then g₁ e + g₂ e else 0) -
        (if tail e = v then g₁ e + g₂ e else 0))) =
      (∑ e : E, ((if head e = v then g₁ e else 0) - (if tail e = v then g₁ e else 0))) +
      (∑ e : E, ((if head e = v then g₂ e else 0) - (if tail e = v then g₂ e else 0))) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hh : head e = v
  · rw [if_pos hh, if_pos hh, if_pos hh]
    by_cases ht : tail e = v
    · rw [if_pos ht, if_pos ht, if_pos ht]; ring
    · rw [if_neg ht, if_neg ht, if_neg ht]; ring
  · rw [if_neg hh, if_neg hh, if_neg hh]
    by_cases ht : tail e = v
    · rw [if_pos ht, if_pos ht, if_pos ht]; ring
    · rw [if_neg ht, if_neg ht, if_neg ht]; ring

private lemma net_flow_finset_sum {V E ι : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (S : Finset ι) (g : ι → E → ℤ) (v : V) :
    (∑ e : E, ((if head e = v then ∑ i ∈ S, g i e else 0) -
        (if tail e = v then ∑ i ∈ S, g i e else 0))) =
      ∑ i ∈ S, ∑ e : E, ((if head e = v then g i e else 0) -
        (if tail e = v then g i e else 0)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hcongr : (∑ e : E, ((if head e = v then ∑ i ∈ insert a s, g i e else 0) -
          (if tail e = v then ∑ i ∈ insert a s, g i e else 0))) =
        ∑ e : E, ((if head e = v then g a e + ∑ i ∈ s, g i e else 0) -
          (if tail e = v then g a e + ∑ i ∈ s, g i e else 0)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_insert ha]
    rw [hcongr, net_flow_add, ih, Finset.sum_insert ha]

private lemma net_flow_loops {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (v : V) :
    (∑ e : E, ((if head e = v then (if tail e = head e then (1 : ℤ) else 0) else 0) -
        (if tail e = v then (if tail e = head e then (1 : ℤ) else 0) else 0))) = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases hth : tail e = head e
  · rw [if_pos hth, hth]
    simp
  · rw [if_neg hth]
    simp

private lemma flow_conservation_of_net_zero {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (f : E → ℤ)
    (hnet : ∀ v : V, (∑ e : E, ((if head e = v then f e else 0) -
        (if tail e = v then f e else 0))) = 0) :
    ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
      ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e := by
  intro v
  rw [← sub_eq_zero, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact hnet v

private lemma no_simple_edge_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hnosimp : ¬ ∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  let m : ℕ := Fintype.card V
  let eV : V ≃ Fin m := Fintype.equivFin V
  let P : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
  let B : Fin m × Fin m → Finset E := fun p =>
    Finset.univ.filter (fun e =>
      (tail e = eV.symm p.1 ∧ head e = eV.symm p.2) ∨
      (tail e = eV.symm p.2 ∧ head e = eV.symm p.1))
  have hp_ne : ∀ p : {p // p ∈ P}, eV.symm p.1.1 ≠ eV.symm p.1.2 := by
    intro p h
    have hlt : p.1.1 < p.1.2 := (Finset.mem_filter.mp p.2).2
    exact ne_of_lt hlt (eV.symm.injective h)
  have hp_card : ∀ p : {p // p ∈ P}, (B p.1).card ≠ 1 := by
    intro p hc1
    rcases Finset.card_eq_one.mp hc1 with ⟨e₀, he₀_eq⟩
    have he₀_mem : e₀ ∈ B p.1 := he₀_eq ▸ Finset.mem_singleton_self e₀
    have hne₀ : tail e₀ ≠ head e₀ := by
      rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rw [ht, hh]; exact hp_ne p
      · rw [ht, hh]; exact (hp_ne p).symm
    apply hnosimp
    refine ⟨e₀, hne₀, fun e' he'_ne hpar => he'_ne ?_⟩
    have he'_mem : e' ∈ B p.1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ e', ?_⟩
      rcases (Finset.mem_filter.mp he₀_mem).2 with ⟨ht₀, hh₀⟩ | ⟨ht₀, hh₀⟩ <;>
        rcases hpar with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
      · exact Or.inl ⟨ht'.trans ht₀, hh'.trans hh₀⟩
      · exact Or.inr ⟨ht'.trans hh₀, hh'.trans ht₀⟩
      · exact Or.inr ⟨ht'.trans ht₀, hh'.trans hh₀⟩
      · exact Or.inl ⟨ht'.trans hh₀, hh'.trans ht₀⟩
    rw [he₀_eq] at he'_mem
    exact Finset.mem_singleton.mp he'_mem
  have hex : ∀ p : {p // p ∈ P}, ∃ fB : E → ℤ,
      (∀ e ∉ B p.1, fB e = 0) ∧
      (∀ e ∈ B p.1, 0 < |fB e| ∧ |fB e| < 3) ∧
      (∀ v : V, (∑ e : E, ((if head e = v then fB e else 0) - (if tail e = v then fB e else 0))) =
        if v = eV.symm p.1.2 then 0 else if v = eV.symm p.1.1 then -(0 : ℤ) else 0) :=
    fun p => bundle_partial_flow tail head (hp_ne p) (B p.1)
      (fun e he => (Finset.mem_filter.mp he).2) 0 (Or.inl ⟨rfl, hp_card p⟩)
  let fp : {p // p ∈ P} → E → ℤ := fun p => Classical.choose (hex p)
  have hfp := fun p => Classical.choose_spec (hex p)
  let lp : E → ℤ := fun e => if tail e = head e then 1 else 0
  let f : E → ℤ := fun e => lp e + ∑ p : {p // p ∈ P}, fp p e
  refine ⟨f, ?_, flow_conservation_of_net_zero tail head f ?_⟩
  · intro e
    by_cases hth : tail e = head e
    · have hsum0 : (∑ p : {p // p ∈ P}, fp p e) = 0 := by
        refine Finset.sum_eq_zero fun p _ => (hfp p).1 e ?_
        intro heB
        rcases (Finset.mem_filter.mp heB).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · exact hp_ne p (ht.symm.trans (hth.trans hh))
        · exact (hp_ne p).symm (ht.symm.trans (hth.trans hh))
      dsimp only [f, lp]
      rw [if_pos hth, hsum0]
      norm_num
    · have hij_ne : eV (tail e) ≠ eV (head e) := eV.injective.ne hth
      have hp₀_ex : ∃ p₀ : {p // p ∈ P}, e ∈ B p₀.1 ∧ ∀ q : {p // p ∈ P}, q ≠ p₀ → e ∉ B q.1 := by
        by_cases hij : eV (tail e) < eV (head e)
        · let p₀ : {p // p ∈ P} := ⟨(eV (tail e), eV (head e)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
          refine ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            Or.inl ⟨(eV.symm_apply_apply _).symm, (eV.symm_apply_apply _).symm⟩⟩, ?_⟩
          intro q hq heqB
          apply hq
          apply Subtype.ext
          have hqlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
          rcases (Finset.mem_filter.mp heqB).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have h1 : q.1.1 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.2 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact Prod.ext h1 h2
          · have h1 : q.1.2 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.1 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact False.elim (lt_asymm hij (h2 ▸ h1 ▸ hqlt))
        · have hji : eV (head e) < eV (tail e) := lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm
          let p₀ : {p // p ∈ P} := ⟨(eV (head e), eV (tail e)),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩
          refine ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e,
            Or.inr ⟨(eV.symm_apply_apply _).symm, (eV.symm_apply_apply _).symm⟩⟩, ?_⟩
          intro q hq heqB
          apply hq
          apply Subtype.ext
          have hqlt : q.1.1 < q.1.2 := (Finset.mem_filter.mp q.2).2
          rcases (Finset.mem_filter.mp heqB).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
          · have h1 : q.1.1 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.2 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact False.elim (lt_asymm hji (h1 ▸ h2 ▸ hqlt))
          · have h1 : q.1.2 = eV (tail e) := by rw [ht, eV.apply_symm_apply]
            have h2 : q.1.1 = eV (head e) := by rw [hh, eV.apply_symm_apply]
            exact Prod.ext h2 h1
      rcases hp₀_ex with ⟨p₀, hp₀_mem, hp₀_uniq⟩
      have hsum_eq : (∑ p : {p // p ∈ P}, fp p e) = fp p₀ e :=
        Finset.sum_eq_single p₀ (fun q _ hq => (hfp q).1 e (hp₀_uniq q hq))
          (fun habs => False.elim (habs (Finset.mem_univ p₀)))
      dsimp only [f, lp]
      rw [if_neg hth, zero_add, hsum_eq]
      exact (hfp p₀).2.1 e hp₀_mem
  · intro v
    dsimp only [f]
    rw [net_flow_add, net_flow_loops tail head v, zero_add, net_flow_finset_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [(hfp p).2.2 v]
    simp

private lemma vertex_cut_ge4 {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (hconn : EdgeConnected tail head 4)
    {x y : V} (hxy : x ≠ y) :
    4 ≤ (Finset.univ.filter (fun e : E =>
      (tail e = x ∧ head e ≠ x) ∨ (tail e ≠ x ∧ head e = x))).card := by
  classical
  let C : Finset E := Finset.univ.filter (fun e =>
    (tail e = x ∧ head e ≠ x) ∨ (tail e ≠ x ∧ head e = x))
  change 4 ≤ C.card
  by_contra hlt
  have hreach := hconn C (by omega) x y
  have heq : x = y := by
    clear hxy
    induction hreach with
    | refl => rfl
    | @tail b c _ hstep ih =>
      subst ih
      obtain ⟨e, he_not, hdir⟩ := hstep
      rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · by_contra hne
        exact he_not (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨rfl, Ne.symm hne⟩⟩)
      · by_contra hne
        exact he_not (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨Ne.symm hne, rfl⟩⟩)
  exact hxy heq

private lemma v_three_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hV : Fintype.card V = 3) (hconn : EdgeConnected tail head 4) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  let eV : V ≃ Fin 3 := Fintype.equivFinOfCardEq hV
  let v0 : V := eV.symm 0
  let v1 : V := eV.symm 1
  let v2 : V := eV.symm 2
  have hv01 : v0 ≠ v1 := fun h =>
    absurd (congrArg Fin.val (eV.symm.injective h)) (by decide)
  have hv12 : v1 ≠ v2 := fun h =>
    absurd (congrArg Fin.val (eV.symm.injective h)) (by decide)
  have hv20 : v2 ≠ v0 := fun h =>
    absurd (congrArg Fin.val (eV.symm.injective h)) (by decide)
  have hv_univ : ∀ v : V, v = v0 ∨ v = v1 ∨ v = v2 := by
    intro v
    have h012 : eV v = 0 ∨ eV v = 1 ∨ eV v = 2 := by
      rcases eV v with ⟨k, hk⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exact Or.inl (Fin.ext rfl)
      · exact Or.inr (Or.inl (Fin.ext rfl))
      · exact Or.inr (Or.inr (Fin.ext rfl))
    rcases h012 with h | h | h
    · exact Or.inl (by dsimp only [v0]; rw [← h, eV.symm_apply_apply])
    · exact Or.inr (Or.inl (by dsimp only [v1]; rw [← h, eV.symm_apply_apply]))
    · exact Or.inr (Or.inr (by dsimp only [v2]; rw [← h, eV.symm_apply_apply]))
  let B01 : Finset E := Finset.univ.filter (fun e =>
    (tail e = v0 ∧ head e = v1) ∨ (tail e = v1 ∧ head e = v0))
  let B12 : Finset E := Finset.univ.filter (fun e =>
    (tail e = v1 ∧ head e = v2) ∨ (tail e = v2 ∧ head e = v1))
  let B20 : Finset E := Finset.univ.filter (fun e =>
    (tail e = v2 ∧ head e = v0) ∨ (tail e = v0 ∧ head e = v2))
  have hcut0 : 4 ≤ B01.card + B20.card := by
    have hc := vertex_cut_ge4 tail head hconn hv01
    have hsub : Finset.univ.filter (fun e : E =>
        (tail e = v0 ∧ head e ≠ v0) ∨ (tail e ≠ v0 ∧ head e = v0)) ⊆ B01 ∪ B20 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rcases hv_univ (head e) with hh0 | hh1 | hh2
        · exact False.elim (hh hh0)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht, hh1⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht, hh2⟩⟩)
      · rcases hv_univ (tail e) with ht0 | ht1 | ht2
        · exact False.elim (ht ht0)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht1, hh⟩⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht2, hh⟩⟩)
    exact hc.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le B01 B20))
  have hcut1 : 4 ≤ B01.card + B12.card := by
    have hc := vertex_cut_ge4 tail head hconn hv12
    have hsub : Finset.univ.filter (fun e : E =>
        (tail e = v1 ∧ head e ≠ v1) ∨ (tail e ≠ v1 ∧ head e = v1)) ⊆ B01 ∪ B12 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rcases hv_univ (head e) with hh0 | hh1 | hh2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht, hh0⟩⟩)
        · exact False.elim (hh hh1)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht, hh2⟩⟩)
      · rcases hv_univ (tail e) with ht0 | ht1 | ht2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht0, hh⟩⟩)
        · exact False.elim (ht ht1)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht2, hh⟩⟩)
    exact hc.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le B01 B12))
  have hcut2 : 4 ≤ B12.card + B20.card := by
    have hc := vertex_cut_ge4 tail head hconn hv20
    have hsub : Finset.univ.filter (fun e : E =>
        (tail e = v2 ∧ head e ≠ v2) ∨ (tail e ≠ v2 ∧ head e = v2)) ⊆ B12 ∪ B20 := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · rcases hv_univ (head e) with hh0 | hh1 | hh2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht, hh0⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht, hh1⟩⟩)
        · exact False.elim (hh hh2)
      · rcases hv_univ (tail e) with ht0 | ht1 | ht2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht0, hh⟩⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht1, hh⟩⟩)
        · exact False.elim (ht ht2)
    exact hc.trans ((Finset.card_le_card hsub).trans (Finset.card_union_le B12 B20))
  let t : ℤ := if B01.card = 0 ∨ B12.card = 0 ∨ B20.card = 0 then 0 else 1
  have ht01 : (t = 0 ∧ B01.card ≠ 1) ∨ (t = 1 ∧ 1 ≤ B01.card) := by
    dsimp only [t]
    split_ifs with hz
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  have ht12 : (t = 0 ∧ B12.card ≠ 1) ∨ (t = 1 ∧ 1 ≤ B12.card) := by
    dsimp only [t]
    split_ifs with hz
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  have ht20 : (t = 0 ∧ B20.card ≠ 1) ∨ (t = 1 ∧ 1 ≤ B20.card) := by
    dsimp only [t]
    split_ifs with hz
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩
  rcases bundle_partial_flow tail head hv01 B01
      (fun e he => (Finset.mem_filter.mp he).2) t ht01 with ⟨f01, hf01_out, hf01_bd, hf01_net⟩
  rcases bundle_partial_flow tail head hv12 B12
      (fun e he => (Finset.mem_filter.mp he).2) t ht12 with ⟨f12, hf12_out, hf12_bd, hf12_net⟩
  rcases bundle_partial_flow tail head hv20 B20
      (fun e he => (Finset.mem_filter.mp he).2) t ht20 with ⟨f20, hf20_out, hf20_bd, hf20_net⟩
  let lp : E → ℤ := fun e => if tail e = head e then 1 else 0
  let f : E → ℤ := fun e => ((lp e + f01 e) + f12 e) + f20 e
  have hnotB : ∀ {a b c d : Fin 3} {e : E},
      tail e = eV.symm a → head e = eV.symm b →
      ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) →
      e ∉ Finset.univ.filter (fun e' : E =>
        (tail e' = eV.symm c ∧ head e' = eV.symm d) ∨
        (tail e' = eV.symm d ∧ head e' = eV.symm c)) := by
    intro a b c d e ht hh hne hm
    rcases (Finset.mem_filter.mp hm).2 with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
    · exact hne (Or.inl ⟨eV.symm.injective (ht.symm.trans ht'),
        eV.symm.injective (hh.symm.trans hh')⟩)
    · exact hne (Or.inr ⟨eV.symm.injective (ht.symm.trans ht'),
        eV.symm.injective (hh.symm.trans hh')⟩)
  refine ⟨f, ?_, flow_conservation_of_net_zero tail head f ?_⟩
  · intro e
    dsimp only [f, lp]
    rcases hv_univ (tail e) with ht0 | ht1 | ht2 <;>
      rcases hv_univ (head e) with hh0 | hh1 | hh2
    · rw [if_pos (ht0.trans hh0.symm),
        hf01_out e (hnotB ht0 hh0 (by decide)),
        hf12_out e (hnotB ht0 hh0 (by decide)),
        hf20_out e (hnotB ht0 hh0 (by decide))]
      norm_num
    · have hin : e ∈ B01 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht0, hh1⟩⟩
      have hne : tail e ≠ head e := by rw [ht0, hh1]; exact hv01
      rw [if_neg hne,
        hf12_out e (hnotB ht0 hh1 (by decide)),
        hf20_out e (hnotB ht0 hh1 (by decide))]
      simpa using hf01_bd e hin
    · have hin : e ∈ B20 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht0, hh2⟩⟩
      have hne : tail e ≠ head e := by rw [ht0, hh2]; exact hv20.symm
      rw [if_neg hne,
        hf01_out e (hnotB ht0 hh2 (by decide)),
        hf12_out e (hnotB ht0 hh2 (by decide))]
      simpa using hf20_bd e hin
    · have hin : e ∈ B01 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht1, hh0⟩⟩
      have hne : tail e ≠ head e := by rw [ht1, hh0]; exact hv01.symm
      rw [if_neg hne,
        hf12_out e (hnotB ht1 hh0 (by decide)),
        hf20_out e (hnotB ht1 hh0 (by decide))]
      simpa using hf01_bd e hin
    · rw [if_pos (ht1.trans hh1.symm),
        hf01_out e (hnotB ht1 hh1 (by decide)),
        hf12_out e (hnotB ht1 hh1 (by decide)),
        hf20_out e (hnotB ht1 hh1 (by decide))]
      norm_num
    · have hin : e ∈ B12 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht1, hh2⟩⟩
      have hne : tail e ≠ head e := by rw [ht1, hh2]; exact hv12
      rw [if_neg hne,
        hf01_out e (hnotB ht1 hh2 (by decide)),
        hf20_out e (hnotB ht1 hh2 (by decide))]
      simpa using hf12_bd e hin
    · have hin : e ∈ B20 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inl ⟨ht2, hh0⟩⟩
      have hne : tail e ≠ head e := by rw [ht2, hh0]; exact hv20
      rw [if_neg hne,
        hf01_out e (hnotB ht2 hh0 (by decide)),
        hf12_out e (hnotB ht2 hh0 (by decide))]
      simpa using hf20_bd e hin
    · have hin : e ∈ B12 := Finset.mem_filter.mpr ⟨Finset.mem_univ e, Or.inr ⟨ht2, hh1⟩⟩
      have hne : tail e ≠ head e := by rw [ht2, hh1]; exact hv12.symm
      rw [if_neg hne,
        hf01_out e (hnotB ht2 hh1 (by decide)),
        hf20_out e (hnotB ht2 hh1 (by decide))]
      simpa using hf12_bd e hin
    · rw [if_pos (ht2.trans hh2.symm),
        hf01_out e (hnotB ht2 hh2 (by decide)),
        hf12_out e (hnotB ht2 hh2 (by decide)),
        hf20_out e (hnotB ht2 hh2 (by decide))]
      norm_num
  · intro v
    dsimp only [f]
    rw [net_flow_add, net_flow_add, net_flow_add, net_flow_loops tail head v,
      hf01_net v, hf12_net v, hf20_net v]
    rcases hv_univ v with rfl | rfl | rfl
    · rw [if_neg hv01, if_pos rfl, if_neg hv20.symm, if_neg hv01, if_pos rfl]; ring
    · rw [if_pos rfl, if_neg hv12, if_pos rfl, if_neg hv01.symm, if_neg hv12]; ring
    · rw [if_neg hv12.symm, if_neg hv20, if_pos rfl, if_neg hv20, if_pos rfl]; ring

private lemma edgeConnected_nonloop_iff {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V) (k : ℕ) :
    EdgeConnected (fun e : {e : E // tail e ≠ head e} => tail e.1)
      (fun e : {e : E // tail e ≠ head e} => head e.1) k ↔
    EdgeConnected tail head k := by
  classical
  let E' : Type := {e : E // tail e ≠ head e}
  let tail' : E' → V := fun e => tail e.1
  let head' : E' → V := fun e => head e.1
  constructor
  · intro hconn' S hS u w
    let S' : Finset E' := Finset.univ.filter (fun e' : E' => e'.1 ∈ S)
    have hS'_sub : S'.image Subtype.val ⊆ S := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact (Finset.mem_filter.mp he').2
    have hS'_card : S'.card < k := by
      have hc : (S'.image Subtype.val).card = S'.card :=
        Finset.card_image_of_injective S' Subtype.val_injective
      exact lt_of_le_of_lt (hc ▸ Finset.card_le_card hS'_sub) hS
    have hr' := hconn' S' hS'_card u w
    induction hr' with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      obtain ⟨e', he'_not, hdir⟩ := hstep
      have he_notS : e'.1 ∉ S := fun hm =>
        he'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ e', hm⟩)
      exact ih.tail ⟨e'.1, he_notS, hdir⟩
  · intro hconn S' hS' u w
    let S : Finset E := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_card : S.card < k := by
      dsimp only [S]
      rw [Finset.card_map]
      exact hS'
    have hr := hconn S hS_card u w
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      obtain ⟨e, he_not, hdir⟩ := hstep
      by_cases hth : tail e = head e
      · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hth]; exact ih
        · rw [hth]; exact ih
      · let e' : E' := ⟨e, hth⟩
        have he'_not : e' ∉ S' := fun hm =>
          he_not (Finset.mem_map.mpr ⟨e', hm, rfl⟩)
        exact ih.tail ⟨e', he'_not, hdir⟩

private lemma extend_nonloop_flow {V E : Type} [Fintype E] [DecidableEq V]
    (tail head : E → V)
    (hex' : ∃ f' : {e : E // tail e ≠ head e} → ℤ,
      IsNowhereZeroFlow (fun e => tail e.1) (fun e => head e.1) 3 f') :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f := by
  classical
  rcases hex' with ⟨f', hf'_bd, hf'_cons⟩
  let E' : Type := {e : E // tail e ≠ head e}
  let f : E → ℤ := fun e => if hth : tail e ≠ head e then f' ⟨e, hth⟩ else 1
  refine ⟨f, ?_, flow_conservation_of_net_zero tail head f ?_⟩
  · intro e
    dsimp only [f]
    by_cases hth : tail e ≠ head e
    · rw [dif_pos hth]
      exact hf'_bd ⟨e, hth⟩
    · rw [dif_neg hth]
      norm_num
  · intro v
    let NL : Finset E := Finset.univ.filter (fun e => tail e ≠ head e)
    have hsplit : (∑ e : E, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) =
        (∑ e ∈ Finset.univ \ NL, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) +
        (∑ e ∈ NL, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) :=
      (Finset.sum_sdiff (Finset.subset_univ NL)).symm
    have hloops0 : (∑ e ∈ Finset.univ \ NL,
        ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hnot_ne : ¬ tail e ≠ head e := fun hne =>
        (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
      have heq_th : tail e = head e := Classical.not_not.mp hnot_ne
      rw [heq_th]
      simp
    let eqNL : NL ≃ E' :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ y.1, y.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hNL_eq : (∑ e ∈ NL, ((if head e = v then f e else 0) - (if tail e = v then f e else 0))) =
        ∑ e' : E', ((if head e'.1 = v then f' e' else 0) - (if tail e'.1 = v then f' e' else 0)) := by
      calc (∑ e ∈ NL, ((if head e = v then f e else 0) - (if tail e = v then f e else 0)))
          = ∑ x : NL, ((if head x.1 = v then f x.1 else 0) - (if tail x.1 = v then f x.1 else 0)) :=
            (Finset.sum_coe_sort NL
              (fun e => (if head e = v then f e else 0) - (if tail e = v then f e else 0))).symm
        _ = ∑ x : NL, ((if head (eqNL x).1 = v then f' (eqNL x) else 0) -
              (if tail (eqNL x).1 = v then f' (eqNL x) else 0)) := by
            refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => ?_
            have hth : tail e ≠ head e := (Finset.mem_filter.mp he).2
            have hfe : f e = f' ⟨e, hth⟩ := dif_pos hth
            rw [hfe]
            rfl
        _ = ∑ e' : E', ((if head e'.1 = v then f' e' else 0) -
              (if tail e'.1 = v then f' e' else 0)) :=
            Fintype.sum_equiv eqNL _
              (fun e' => (if head e'.1 = v then f' e' else 0) - (if tail e'.1 = v then f' e' else 0))
              (fun _ => rfl)
    have hE'0 : (∑ e' : E', ((if head e'.1 = v then f' e' else 0) -
        (if tail e'.1 = v then f' e' else 0))) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]
      exact hf'_cons v
    rw [hsplit, hloops0, zero_add, hNL_eq, hE'0]

/-- Tutte's `3`-flow conjecture for loopless multigraphs of exact edge-connectivity `4` (`4 ≤ |V|`, containing a simple edge). -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    4 ≤ Fintype.card V →
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 5 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

/-- Tutte's `3`-flow conjecture for loopless multigraphs of exact edge-connectivity `5` (`4 ≤ |V|`, containing a simple edge). -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    4 ≤ Fintype.card V →
    EdgeConnected tail head 5 → ¬ EdgeConnected tail head 6 →
    (∀ e : E, tail e ≠ head e) →
    (∃ e : E, ∀ e' : E, e' ≠ e →
      ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

theorem main : H1 → H2 → OMA.R_opg_3_flow_conjecture_R1.H1 := by
  intro h1 h2 V E _ _ _ tail head hV3 hconn4 hnot6
  by_cases hcard3 : Fintype.card V = 3
  · exact v_three_case tail head hcard3 hconn4
  · have hV4 : 4 ≤ Fintype.card V := by omega
    by_cases hsimp : ∃ e : E, tail e ≠ head e ∧ ∀ e' : E, e' ≠ e →
        ¬ ((tail e' = tail e ∧ head e' = head e) ∨ (tail e' = head e ∧ head e' = tail e))
    · apply extend_nonloop_flow tail head
      let E' : Type := {e : E // tail e ≠ head e}
      let tail' : E' → V := fun e => tail e.1
      let head' : E' → V := fun e => head e.1
      have hconn4' : EdgeConnected tail' head' 4 :=
        (edgeConnected_nonloop_iff tail head 4).mpr hconn4
      have hnot6' : ¬ EdgeConnected tail' head' 6 :=
        fun h6' => hnot6 ((edgeConnected_nonloop_iff tail head 6).mp h6')
      rcases hsimp with ⟨e₀, hne₀, hno_par⟩
      have hsimp' : ∃ e' : E', ∀ e'' : E', e'' ≠ e' →
          ¬ ((tail' e'' = tail' e' ∧ head' e'' = head' e') ∨
            (tail' e'' = head' e' ∧ head' e'' = tail' e')) :=
        ⟨⟨e₀, hne₀⟩, fun e'' he'' => hno_par e''.1 (fun h => he'' (Subtype.ext h))⟩
      by_cases hconn5' : EdgeConnected tail' head' 5
      · exact h2 V E' tail' head' hV4 hconn5' hnot6' (fun e' => e'.2) hsimp'
      · exact h1 V E' tail' head' hV4 hconn4' hconn5' (fun e' => e'.2) hsimp'
    · exact no_simple_edge_case tail head hsimp

end OMA.R_opg_3_flow_conjecture_R1_H1_R1
