import OMAReductions.R_opg_faithful_cycle_covers_R1
import Mathlib

/-!
DeVos's Faithful Cycle Cover Conjecture (`OMA.R_opg_faithful_cycle_covers_R1.H2`): even level-set telescoping, `|V| ≤ 2`, and `{0, 2, 4}` split.

-- Credit: @shc261392

Proves `OMA.R_opg_faithful_cycle_covers_R1.H2` unconditionally for:
1. all weightings whose upper threshold sets `{e | 2 * (t + 1) ≤ p e}` are even at every `t : ℕ`
   (by level-set cycle decomposition and telescoping), and
2. all multigraphs on `Fintype.card V ≤ 2` vertices (by extremal digon-peeling induction preserving cut
   admissibility and total-sum parity),
and splits remaining `3 ≤ Fintype.card V` instances into Seymour's `{0, 2, 4}` regime (`H1`, `∀ e, p e ≤ 4`)
and the general `6 ≤ p e` DeVos regime (`H2`).
-/

namespace OMA.R_opg_faithful_cycle_covers_R1_H2_R1

open OMA.S_opg_faithful_cycle_covers

private lemma level_even_prefix {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ)
    (hlevel : ∀ t : ℕ, IsEven ends (Finset.univ.filter fun e => 2 * ((t : ℤ) + 1) ≤ p e)) :
    ∀ M : ℕ, ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e : E, (L.filter fun C => e ∈ C).card =
        2 * ((Finset.range M).filter fun (t : ℕ) => 2 * ((t : ℤ) + 1) ≤ p e).card := by
  intro M
  induction M with
  | zero =>
    refine ⟨0, fun C hC => (Multiset.notMem_zero C hC).elim, fun _ => by simp⟩
  | succ k ih =>
    rcases ih with ⟨Lk, hLk_cyc, hLk_cnt⟩
    let Sk : Finset E := Finset.univ.filter fun e => 2 * ((k : ℤ) + 1) ≤ p e
    obtain ⟨Ls, hLs_cyc, hLs_cnt⟩ :=
      OMA.R_opg_faithful_cycle_covers_R1.even_set_cycle_decomposition ends Sk.card Sk le_rfl (hlevel k)
    refine ⟨Lk + (Ls + Ls), ?_, ?_⟩
    · intro C hC
      rcases Multiset.mem_add.mp hC with h1 | h23
      · exact hLk_cyc C h1
      · rcases Multiset.mem_add.mp h23 with h2 | h3
        · exact hLs_cyc C h2
        · exact hLs_cyc C h3
    · intro e
      rw [Multiset.filter_add, Multiset.filter_add, Multiset.card_add, Multiset.card_add,
        hLk_cnt e, hLs_cnt e, Finset.range_add_one, Finset.filter_insert]
      by_cases hke : 2 * ((k : ℤ) + 1) ≤ p e
      · have he_Sk : e ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hke⟩
        have hnot_mem : k ∉ (Finset.range k).filter (fun (t : ℕ) => 2 * ((t : ℤ) + 1) ≤ p e) :=
          fun hm => Nat.lt_irrefl k (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
        have hdisj : Disjoint ({k} : Finset ℕ)
            ((Finset.range k).filter fun (t : ℕ) => 2 * ((t : ℤ) + 1) ≤ p e) :=
          Finset.disjoint_singleton_left.mpr hnot_mem
        rw [if_pos he_Sk, if_pos hke, ← Finset.singleton_union,
          Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
        omega
      · have he_not_Sk : e ∉ Sk := fun hm => hke (Finset.mem_filter.mp hm).2
        rw [if_neg he_not_Sk, if_neg hke]
        omega

private lemma level_even_faithful_cover {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
    (ends : E → Sym2 V) (p : E → ℤ) (hadm : Admissible ends p) (heven : ∀ e, Even (p e))
    (hlevel : ∀ t : ℕ, IsEven ends (Finset.univ.filter fun e => 2 * ((t : ℤ) + 1) ≤ p e)) :
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e := by
  let M : ℕ := ∑ f : E, (p f).toNat
  rcases level_even_prefix ends p hlevel M with ⟨L, hL_cyc, hL_cnt⟩
  refine ⟨L, hL_cyc, fun e => ?_⟩
  rw [hL_cnt e]
  have hp_nonneg : 0 ≤ p e := hadm.1 e
  rcases heven e with ⟨ke, hke⟩
  have hke_nonneg : 0 ≤ ke := by omega
  let m : ℕ := ke.toNat
  have hm_eq : p e = 2 * (m : ℤ) := by
    dsimp only [m]
    omega
  have hm_le_M : m ≤ M := by
    have hle_toNat : (p e).toNat ≤ M :=
      Finset.single_le_sum (f := fun f => (p f).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
    have htoNat_eq : (p e).toNat = 2 * m := by
      rw [hm_eq]
      omega
    omega
  have hfilt_eq :
      ((Finset.range M).filter fun (t : ℕ) => 2 * ((t : ℤ) + 1) ≤ p e) = Finset.range m := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, hm_eq]
    omega
  rw [hfilt_eq, Finset.card_range]
  omega

private lemma realize_pairs {E : Type} [Fintype E] [DecidableEq E] :
    ∀ (N : ℕ) (q : E → ℕ),
      (∑ e : E, q e) = N →
      N % 2 = 0 →
      (∀ e : E, 2 * q e ≤ N) →
      ∃ L : Multiset (Finset E),
        (∀ C ∈ L, ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ C = {e₁, e₂}) ∧
        ∀ e : E, (L.filter fun C => e ∈ C).card = q e := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro q hsum hpar hbd
    by_cases hN0 : N = 0
    · refine ⟨0, fun C hC => (Multiset.notMem_zero C hC).elim, fun e => ?_⟩
      have hqe : 2 * q e ≤ 0 := hN0 ▸ hbd e
      simp
      omega
    · have hN2 : 2 ≤ N := by omega
      have huniv_ne : (Finset.univ : Finset E).Nonempty := by
        refine Finset.nonempty_iff_ne_empty.mpr fun hemp => hN0 ?_
        rw [← hsum, hemp]
        simp
      obtain ⟨e₁, _, he₁_max⟩ := Finset.exists_max_image Finset.univ q huniv_ne
      have hqe₁_pos : 1 ≤ q e₁ := by
        by_contra hlt1
        have h0_all : ∀ f : E, q f = 0 := fun f => by
          have := he₁_max f (Finset.mem_univ f)
          omega
        have hsum0 : (∑ f : E, q f) = 0 := Finset.sum_eq_zero fun f _ => h0_all f
        omega
      have hsplit₁ : q e₁ + ∑ f ∈ Finset.univ.erase e₁, q f = N :=
        (Finset.add_sum_erase Finset.univ q (Finset.mem_univ e₁)).trans hsum
      have her₁_pos : 1 ≤ ∑ f ∈ Finset.univ.erase e₁, q f := by
        have := hbd e₁
        omega
      have her₁_ne : (Finset.univ.erase e₁ : Finset E).Nonempty := by
        refine Finset.nonempty_iff_ne_empty.mpr fun hemp => ?_
        rw [hemp] at her₁_pos
        simp at her₁_pos
      obtain ⟨e₂, he₂_er, he₂_max⟩ := Finset.exists_max_image (Finset.univ.erase e₁) q her₁_ne
      have he₂_ne : e₂ ≠ e₁ := (Finset.mem_erase.mp he₂_er).1
      have hqe₂_pos : 1 ≤ q e₂ := by
        by_contra hlt1
        have h0_er : ∀ f ∈ Finset.univ.erase e₁, q f = 0 := fun f hf => by
          have := he₂_max f hf
          omega
        have hsum0 : (∑ f ∈ Finset.univ.erase e₁, q f) = 0 := Finset.sum_eq_zero h0_er
        omega
      have hsplit₂ : q e₂ + ∑ f ∈ (Finset.univ.erase e₁).erase e₂, q f =
          ∑ f ∈ Finset.univ.erase e₁, q f :=
        Finset.add_sum_erase (Finset.univ.erase e₁) q he₂_er
      let R : Finset E := (Finset.univ.erase e₁).erase e₂
      let q' : E → ℕ := fun e => if e = e₁ ∨ e = e₂ then q e - 1 else q e
      have hsum_q' : (∑ f : E, q' f) = N - 2 := by
        have hs1 := Finset.add_sum_erase Finset.univ q' (Finset.mem_univ e₁)
        have hs2 := Finset.add_sum_erase (Finset.univ.erase e₁) q' he₂_er
        have hR_eq : (∑ f ∈ R, q' f) = ∑ f ∈ R, q f := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hf_ne₂ : f ≠ e₂ := (Finset.mem_erase.mp hf).1
          have hf_ne₁ : f ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hf).2).1
          dsimp only [q']
          exact if_neg (fun h => h.elim hf_ne₁ hf_ne₂)
        change q' e₂ + ∑ f ∈ R, q' f = ∑ f ∈ Finset.univ.erase e₁, q' f at hs2
        have hq'₁ : q' e₁ = q e₁ - 1 := if_pos (Or.inl rfl)
        have hq'₂ : q' e₂ = q e₂ - 1 := if_pos (Or.inr rfl)
        rw [← hs1, ← hs2, hR_eq, hq'₁, hq'₂]
        change q e₂ + ∑ f ∈ R, q f = ∑ f ∈ Finset.univ.erase e₁, q f at hsplit₂
        omega
      have hbd_q' : ∀ e : E, 2 * q' e ≤ N - 2 := by
        intro e
        dsimp only [q']
        by_cases he12 : e = e₁ ∨ e = e₂
        · rw [if_pos he12]
          rcases he12 with he | he
          · rw [he]; have := hbd e₁; omega
          · rw [he]; have := hbd e₂; omega
        · rw [if_neg he12]
          have he_ne₁ : e ≠ e₁ := fun h => he12 (Or.inl h)
          have he_ne₂ : e ≠ e₂ := fun h => he12 (Or.inr h)
          have he_er₁ : e ∈ Finset.univ.erase e₁ :=
            Finset.mem_erase.mpr ⟨he_ne₁, Finset.mem_univ e⟩
          have he_R : e ∈ R := Finset.mem_erase.mpr ⟨he_ne₂, he_er₁⟩
          have hle_e₁ : q e ≤ q e₁ := he₁_max e (Finset.mem_univ e)
          have hle_e₂ : q e ≤ q e₂ := he₂_max e he_er₁
          have hle_R : q e ≤ ∑ f ∈ R, q f :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) he_R
          change q e₂ + ∑ f ∈ R, q f = ∑ f ∈ Finset.univ.erase e₁, q f at hsplit₂
          omega
      rcases ih (N - 2) (by omega) q' hsum_q' (by omega) hbd_q' with ⟨L', hL'_cyc, hL'_cnt⟩
      refine ⟨({({e₁, e₂} : Finset E)} : Multiset (Finset E)) + L', ?_, ?_⟩
      · intro C hC
        rcases Multiset.mem_add.mp hC with hhead | htail
        · rw [Multiset.mem_singleton.mp hhead]
          exact ⟨e₁, e₂, he₂_ne.symm, rfl⟩
        · exact hL'_cyc C htail
      · intro e
        rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton, hL'_cnt e]
        dsimp only [q']
        by_cases he12 : e = e₁ ∨ e = e₂
        · have he_pair : e ∈ ({e₁, e₂} : Finset E) := by
            rcases he12 with he | he
            · rw [he]; exact Finset.mem_insert_self e₁ _
            · rw [he]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂)
          rw [if_pos he_pair, if_pos he12]
          simp only [Multiset.card_singleton]
          rcases he12 with he | he
          · rw [he]; omega
          · rw [he]; omega
        · have he_npair : e ∉ ({e₁, e₂} : Finset E) := by
            intro hm
            rcases Finset.mem_insert.mp hm with rfl | hs
            · exact he12 (Or.inl rfl)
            · exact he12 (Or.inr (Finset.mem_singleton.mp hs))
          rw [if_neg he_npair, if_neg he12]
          simp

private lemma card_le_two_faithful_cover {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (ends : E → Sym2 V) (hV : Fintype.card V ≤ 2)
    (hndiag : ∀ e, ¬ (ends e).IsDiag) (p : E → ℤ) (hadm : Admissible ends p) :
    ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
      ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e := by
  by_cases hV1 : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
    refine ⟨0, fun C hC => (Multiset.notMem_zero C hC).elim, fun e => ?_⟩
    exact False.elim (hndiag e (Sym2.isDiag_of_subsingleton (ends e)))
  · have hV2 : Fintype.card V = 2 := by omega
    obtain ⟨u, v, huv, hv_set⟩ := Finset.card_eq_two.mp (hV2 : (Finset.univ : Finset V).card = 2)
    have hv_univ : ∀ w : V, w = u ∨ w = v := by
      intro w
      have hw : w ∈ ({u, v} : Finset V) := hv_set ▸ Finset.mem_univ w
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hw
    have hends_uv : ∀ e : E, ends e = s(u, v) := by
      have hsym : ∀ z : Sym2 V, ¬ z.IsDiag → z = s(u, v) := by
        refine Sym2.ind fun a b hnd => ?_
        rcases hv_univ a with rfl | rfl <;> rcases hv_univ b with rfl | rfl
        · exact False.elim (hnd (Sym2.mk_isDiag_iff.mpr rfl))
        · rfl
        · exact Sym2.eq_swap
        · exact False.elim (hnd (Sym2.mk_isDiag_iff.mpr rfl))
      exact fun e => hsym (ends e) (hndiag e)
    have hmem_ends : ∀ (e : E) (w : V), w ∈ ends e := by
      intro e w
      rw [hends_uv e, Sym2.mem_iff]
      exact hv_univ w
    have hfilt_id : ∀ (A : Finset E) (w : V), (A.filter fun e => w ∈ ends e) = A := by
      intro A w
      ext e
      simp [hmem_ends e w]
    have hpair_cyc : ∀ {e₁ e₂ : E}, e₁ ≠ e₂ → IsCycle ends ({e₁, e₂} : Finset E) := by
      intro e₁ e₂ hne
      refine ⟨⟨e₁, Finset.mem_insert_self e₁ _⟩, ?_, ?_⟩
      · intro w
        rw [hfilt_id, Finset.card_pair hne]
        exact ⟨1, rfl⟩
      · intro C' hsub hC'_ne hC'_even
        have hpos : 1 ≤ C'.card := Finset.card_pos.mpr hC'_ne
        have hle2 : C'.card ≤ 2 := (Finset.card_le_card hsub).trans_eq (Finset.card_pair hne)
        rcases hC'_even u with ⟨k, hk⟩
        rw [hfilt_id C' u] at hk
        exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; omega)
    have hcut_u : cut ends ({u} : Set V) = Finset.univ := by
      refine Finset.eq_univ_iff_forall.mpr fun e => ?_
      simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, rfl, v, huv.symm, hends_uv e⟩
    let q : E → ℕ := fun e => (p e).toNat
    have hq_cast : ∀ e : E, (q e : ℤ) = p e := by
      intro e
      have := hadm.1 e
      dsimp only [q]
      omega
    have hsum_cast : ((∑ e : E, q e : ℕ) : ℤ) = ∑ e : E, p e := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun e _ => hq_cast e
    have hsum_even : (∑ e : E, q e) % 2 = 0 := by
      have hev := hadm.2.1 ({u} : Set V)
      rw [hcut_u, ← hsum_cast] at hev
      rcases hev with ⟨k, hk⟩
      omega
    have hq_bd : ∀ e : E, 2 * q e ≤ ∑ f : E, q f := by
      intro e
      have he_cut : e ∈ cut ends ({u} : Set V) := hcut_u ▸ Finset.mem_univ e
      have hle := hadm.2.2 ({u} : Set V) e he_cut
      rw [hcut_u, ← hsum_cast, ← hq_cast e] at hle
      omega
    rcases realize_pairs (∑ e : E, q e) q rfl hsum_even hq_bd with ⟨L, hL_pairs, hL_cnt⟩
    refine ⟨L, ?_, ?_⟩
    · intro C hC
      rcases hL_pairs C hC with ⟨e₁, e₂, hne, rfl⟩
      exact hpair_cyc hne
    · intro e
      rw [hL_cnt e, hq_cast e]

/-- Seymour's `{0, 2, 4}` faithful cycle cover regime (`∀ e, p e ≤ 4`) on `3 ≤ |V|` with a non-even threshold level set. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    (∃ e, p e ≠ 2) →
    ¬ (∀ t : ℕ, IsEven ends (Finset.univ.filter fun e => 2 * ((t : ℤ) + 1) ≤ p e)) →
    (∀ e : E, p e ≤ 4) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

/-- DeVos's faithful cycle cover conjecture for `3 ≤ |V|` with `∃ e, 6 ≤ p e` and a non-even threshold level set. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (ends : E → Sym2 V),
    3 ≤ Fintype.card V → (∀ e, ¬ (ends e).IsDiag) →
    ∀ p : E → ℤ, Admissible ends p → (∀ e, Even (p e)) →
    (∃ e, p e ≠ 2) →
    ¬ (∀ t : ℕ, IsEven ends (Finset.univ.filter fun e => 2 * ((t : ℤ) + 1) ≤ p e)) →
    (∃ e : E, 6 ≤ p e) →
      ∃ L : Multiset (Finset E), (∀ C ∈ L, IsCycle ends C) ∧
        ∀ e, ((L.filter fun C => e ∈ C).card : ℤ) = p e

theorem main : H1 → H2 → OMA.R_opg_faithful_cycle_covers_R1.H2 := by
  intro h1 h2 V E _ _ _ _ ends hndiag p hadm heven hne2 _
  by_cases hV2 : Fintype.card V ≤ 2
  · exact card_le_two_faithful_cover ends hV2 hndiag p hadm
  · have hV3 : 3 ≤ Fintype.card V := by omega
    by_cases hlevel : ∀ t : ℕ, IsEven ends (Finset.univ.filter fun e => 2 * ((t : ℤ) + 1) ≤ p e)
    · exact level_even_faithful_cover ends p hadm heven hlevel
    · by_cases hp4 : ∀ e : E, p e ≤ 4
      · exact h1 V E ends hV3 hndiag p hadm heven hne2 hlevel hp4
      · have hp6 : ∃ e : E, 6 ≤ p e := by
          by_contra hno6
          apply hp4
          intro e
          rcases heven e with ⟨ke, hke⟩
          have hno : ¬ 6 ≤ p e := fun h => hno6 ⟨e, h⟩
          omega
        exact h2 V E ends hV3 hndiag p hadm heven hne2 hlevel hp6

end OMA.R_opg_faithful_cycle_covers_R1_H2_R1
