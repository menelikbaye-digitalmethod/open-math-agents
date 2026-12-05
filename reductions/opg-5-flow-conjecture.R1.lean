import OMAStatements.S_opg_5_flow_conjecture

namespace OMA.R_opg_5_flow_conjecture_R1

open OMA.S_opg_5_flow_conjecture
open Classical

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
    ∃ g : Fin N → ℤ, (∀ i, 0 < |g i| ∧ |g i| < 5) ∧ (∑ i : Fin N, g i) = 0 := by
  by_cases heven : N % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, N = 2 * m := ⟨N / 2, by omega⟩
    subst hm
    refine ⟨fun i => if i.val % 2 = 0 then 1 else -1, ?_, sum_alt_even m⟩
    intro i; by_cases h : i.val % 2 = 0 <;> simp [h]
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
    · have h012 : ∀ (k : ℕ) (f : Fin (k + 3) → ℤ),
          (∑ i : Fin (k + 3), f i) =
            f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
            ∑ j : Fin k, f ⟨j.val + 3, by omega⟩ := by
        intro k f
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h1 : (Fin.succ (0 : Fin (k + 2)) : Fin (k + 3)) = ⟨1, by omega⟩ := rfl
        have h2 : (Fin.succ (Fin.succ (0 : Fin (k + 1))) : Fin (k + 3)) = ⟨2, by omega⟩ := rfl
        have h3 : ∀ j : Fin k, (j.succ.succ.succ : Fin (k + 3)) = ⟨j.val + 3, by omega⟩ :=
          fun j => Fin.ext (by simp)
        simp only [Fin.zero_eta, h1, h2, h3]
        ring
      rw [h012 (2 * m) g]
      have hg0 : g ⟨0, by omega⟩ = 2 := by dsimp only [g]; norm_num
      have hg1 : g ⟨1, by omega⟩ = -1 := by dsimp only [g]; norm_num
      have hg2 : g ⟨2, by omega⟩ = -1 := by dsimp only [g]; norm_num
      have hrest : (∑ j : Fin (2 * m), g ⟨j.val + 3, by omega⟩) =
          ∑ j : Fin (2 * m), (if j.val % 2 = 0 then (1 : ℤ) else -1) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [g]
        have hj0 : j.val + 3 ≠ 0 := by omega
        have hj1 : j.val + 3 ≠ 1 := by omega
        have hj2 : j.val + 3 ≠ 2 := by omega
        rw [if_neg hj0, if_neg hj1, if_neg hj2]
        simp only [Nat.add_sub_cancel]
      rw [hg0, hg1, hg2, hrest, sum_alt_even m]
      norm_num

private lemma v_le_one_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hV : Fintype.card V ≤ 1) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV
  refine ⟨fun _ => 1, fun _ => by norm_num, fun v => ?_⟩
  have h1 : Finset.univ.filter (fun e => head e = v) = Finset.univ := by
    ext e; simp [Subsingleton.elim (head e) v]
  have h2 : Finset.univ.filter (fun e => tail e = v) = Finset.univ := by
    ext e; simp [Subsingleton.elim (tail e) v]
  rw [h1, h2]

private lemma v_two_case {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (tail head : E → V) (hV : Fintype.card V = 2) (hbr : Bridgeless tail head) :
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f := by
  obtain ⟨v₀, v₁, hv_ne, hv_set⟩ := Finset.card_eq_two.mp (hV : (Finset.univ : Finset V).card = 2)
  have hv_univ : ∀ v : V, v = v₀ ∨ v = v₁ := by
    intro v
    have hv' : v ∈ ({v₀, v₁} : Finset V) := hv_set ▸ Finset.mem_univ v
    simpa [Finset.mem_insert, Finset.mem_singleton] using hv'
  let C : Finset E := Finset.univ.filter (fun e => tail e ≠ head e)
  have hC_ne1 : C.card ≠ 1 := by
    intro h1
    obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp h1
    have he₀_mem : e₀ ∈ C := he₀_eq ▸ Finset.mem_singleton_self e₀
    have he₀_ne : tail e₀ ≠ head e₀ := (Finset.mem_filter.mp he₀_mem).2
    have hreach := hbr e₀
    have hreach_eq : ∀ x y, Relation.ReflTransGen (AdjWithout tail head e₀) x y → x = y := by
      intro x y hr
      induction hr with
      | refl => rfl
      | @tail b c _ hstep ih =>
        obtain ⟨e', he'_ne, hdir⟩ := hstep
        have he'_notC : e' ∉ C := by
          rw [he₀_eq, Finset.mem_singleton]
          exact he'_ne
        have he'_eq : tail e' = head e' := by
          by_contra hne
          exact he'_notC (Finset.mem_filter.mpr ⟨Finset.mem_univ e', hne⟩)
        rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    have heq : tail e₀ = head e₀ := hreach_eq _ _ hreach
    exact he₀_ne heq
  by_cases hC0 : C.card = 0
  · have hC_empty : C = ∅ := Finset.card_eq_zero.mp hC0
    refine ⟨fun _ => 1, fun _ => by norm_num, fun v => ?_⟩
    have hloop : ∀ e : E, tail e = head e := by
      intro e
      by_contra hne
      have : e ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩
      rw [hC_empty] at this
      exact Finset.notMem_empty e this
    have heq : Finset.univ.filter (fun e => head e = v) =
        Finset.univ.filter (fun e => tail e = v) := by
      ext e; simp [hloop e]
    rw [heq]
  · have hC_ge : 2 ≤ C.card := by omega
    obtain ⟨g_fin, hg_bd, hg_sum⟩ := zero_sum_fin C.card hC_ge
    let eC : C ≃ Fin C.card := (Fintype.equivFin C).trans (Fin.castOrderIso (Fintype.card_coe C)).toEquiv
    let sgn : E → ℤ := fun e => if head e = v₀ then 1 else -1
    let f : E → ℤ := fun e =>
      if he : e ∈ C then sgn e * g_fin (eC ⟨e, he⟩) else 1
    refine ⟨f, ?_, ?_⟩
    · intro e
      dsimp only [f]
      by_cases he : e ∈ C
      · rw [dif_pos he]
        have hbd := hg_bd (eC ⟨e, he⟩)
        dsimp only [sgn]
        by_cases hh : head e = v₀
        · rw [if_pos hh, one_mul]; exact hbd
        · rw [if_neg hh, neg_one_mul, abs_neg]; exact hbd
      · rw [dif_neg he]; norm_num
    · have hsum_diff : (∑ e ∈ C, sgn e * f e) = 0 := by
        calc (∑ e ∈ C, sgn e * f e)
            = ∑ e : C, sgn e.1 * f e.1 := (Finset.sum_coe_sort C (fun e => sgn e * f e)).symm
          _ = ∑ e : C, g_fin (eC e) := by
            apply Finset.sum_congr rfl
            intro ⟨e, he⟩ _
            dsimp only [f]
            rw [dif_pos he]
            dsimp only [sgn]
            split_ifs <;> ring
          _ = ∑ i : Fin C.card, g_fin i := Fintype.sum_equiv eC _ g_fin (fun _ => rfl)
          _ = 0 := hg_sum
      have hbal_v0 : (∑ e ∈ Finset.univ.filter (fun e => head e = v₀), f e) =
          ∑ e ∈ Finset.univ.filter (fun e => tail e = v₀), f e := by
        rw [← sub_eq_zero]
        have h1 : (∑ e ∈ Finset.univ.filter (fun e => head e = v₀), f e) =
            ∑ e ∈ Finset.univ, (if head e = v₀ then f e else 0) :=
          Finset.sum_filter _ _
        have h2 : (∑ e ∈ Finset.univ.filter (fun e => tail e = v₀), f e) =
            ∑ e ∈ Finset.univ, (if tail e = v₀ then f e else 0) :=
          Finset.sum_filter _ _
        rw [h1, h2, ← Finset.sum_sub_distrib]
        have hsplit : (∑ e : E, ((if head e = v₀ then f e else 0) - (if tail e = v₀ then f e else 0))) =
            ∑ e ∈ C, ((if head e = v₀ then f e else 0) - (if tail e = v₀ then f e else 0)) +
            ∑ e ∈ Finset.univ \ C, ((if head e = v₀ then f e else 0) - (if tail e = v₀ then f e else 0)) :=
          (Finset.sum_sdiff (Finset.subset_univ C)).symm.trans (add_comm _ _)
        rw [hsplit]
        have hout : (∑ e ∈ Finset.univ \ C,
            ((if head e = v₀ then f e else 0) - (if tail e = v₀ then f e else 0))) = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          have heq : tail e = head e := by
            by_contra hne
            exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
          simp [heq]
        have hin : (∑ e ∈ C, ((if head e = v₀ then f e else 0) - (if tail e = v₀ then f e else 0))) =
            ∑ e ∈ C, sgn e * f e := by
          apply Finset.sum_congr rfl
          intro e he
          have hne : tail e ≠ head e := (Finset.mem_filter.mp he).2
          dsimp only [sgn]
          rcases hv_univ (head e) with hh | hh <;> rcases hv_univ (tail e) with ht | ht
          · exact absurd (ht.trans hh.symm) hne
          · simp [hh, ht, hv_ne.symm]
          · simp [hh, ht, hv_ne.symm]
          · exact absurd (ht.trans hh.symm) hne
        rw [hout, add_zero, hin, hsum_diff]
      intro v
      rcases hv_univ v with hv0 | hv1
      · rw [hv0]; exact hbal_v0
      · rw [hv1, ← sub_eq_zero]
        have h1 : (∑ e ∈ Finset.univ.filter (fun e => head e = v₁), f e) =
            ∑ e ∈ Finset.univ, (if head e = v₁ then f e else 0) :=
          Finset.sum_filter _ _
        have h2 : (∑ e ∈ Finset.univ.filter (fun e => tail e = v₁), f e) =
            ∑ e ∈ Finset.univ, (if tail e = v₁ then f e else 0) :=
          Finset.sum_filter _ _
        rw [h1, h2, ← Finset.sum_sub_distrib]
        have hneg : (∑ e : E, ((if head e = v₁ then f e else 0) - (if tail e = v₁ then f e else 0))) =
            - ∑ e : E, ((if head e = v₀ then f e else 0) - (if tail e = v₀ then f e else 0)) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro e _
          rcases hv_univ (head e) with hh | hh <;> rcases hv_univ (tail e) with ht | ht <;>
            simp [hh, ht, hv_ne, hv_ne.symm]
        rw [hneg]
        have h0' : (∑ e : E, ((if head e = v₀ then f e else 0) - (if tail e = v₀ then f e else 0))) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, sub_eq_zero]
          exact hbal_v0
        rw [h0', neg_zero]

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    3 ≤ Fintype.card V → Bridgeless tail head →
      (∀ v : V, (Finset.univ.filter (fun e => head e = v)).card +
        (Finset.univ.filter (fun e => tail e = v)).card ≤ 3) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    3 ≤ Fintype.card V → Bridgeless tail head →
      (∃ v : V, 4 ≤ (Finset.univ.filter (fun e => head e = v)).card +
        (Finset.univ.filter (fun e => tail e = v)).card) →
      ∃ f : E → ℤ, IsNowhereZeroFlow tail head 5 f

theorem main : H1 → H2 → type_of% @OMA.S_opg_5_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ tail head hbr
  by_cases hV1 : Fintype.card V ≤ 1
  · exact v_le_one_case tail head hV1
  · by_cases hV2 : Fintype.card V = 2
    · exact v_two_case tail head hV2 hbr
    · by_cases hdeg : ∀ v : V, (Finset.univ.filter (fun e => head e = v)).card +
          (Finset.univ.filter (fun e => tail e = v)).card ≤ 3
      · exact h1 V E tail head (by omega) hbr hdeg
      · push Not at hdeg
        exact h2 V E tail head (by omega) hbr hdeg

end OMA.R_opg_5_flow_conjecture_R1
