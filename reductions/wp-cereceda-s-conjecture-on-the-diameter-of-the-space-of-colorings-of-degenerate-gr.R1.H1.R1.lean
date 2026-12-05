import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1
import Mathlib

/-!
Cereceda's conjecture on `Fin n` for `d = 1` (proved) and `d = 2` bipartite / non-bipartite split.

Proves the `d = 1` case (`3`-colorings of `1`-degenerate graphs on `Fin n`) unconditionally with
quadratic bound `1 * n ^ 2`, and splits the remaining `d = 2` (`4`-colorings of `2`-degenerate graphs)
into bipartite `2`-degenerate graphs (`H1`, solved by Bonamy–Bousquet / Bartier–Bousquet) and
non-bipartite `2`-degenerate graphs (`H2`, the open general `d = 2` case).
-/

namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

private lemma exists_peeling_order (n : ℕ) (G : SimpleGraph (Fin n)) (hdeg : IsDegenerate G 1) :
    ∃ v : Fin n ≃ Fin n,
      ∀ (i j₁ j₂ : Fin n), i < j₁ → i < j₂ → G.Adj (v i) (v j₁) → G.Adj (v i) (v j₂) → j₁ = j₂ := by
  classical
  have haux : ∀ (m : ℕ) (S : Finset (Fin n)), S.card = m →
      ∃ f : Fin m → Fin n, (∀ i, f i ∈ S) ∧ Function.Injective f ∧
        ∀ (i j₁ j₂ : Fin m), i < j₁ → i < j₂ → G.Adj (f i) (f j₁) → G.Adj (f i) (f j₂) → j₁ = j₂ := by
    intro m
    induction m with
    | zero =>
      intro S _
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ k ih =>
      intro S hScard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases hdeg S hSne with ⟨w, hwS, hw_deg⟩
      have hw_uniq : ∀ u₁ ∈ S, ∀ u₂ ∈ S, G.Adj w u₁ → G.Adj w u₂ → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ hadj₁ hadj₂
        by_contra hne
        have hsub : ({u₁, u₂} : Set (Fin n)) ⊆ (S : Set (Fin n)) ∩ G.neighborSet w := by
          intro x hx
          rcases Set.mem_insert_iff.mp hx with rfl | hx2
          · exact ⟨hu₁, hadj₁⟩
          · rw [Set.mem_singleton_iff.mp hx2]
            exact ⟨hu₂, hadj₂⟩
        have hfin : ((S : Set (Fin n)) ∩ G.neighborSet w).Finite := Set.toFinite _
        have hcard2 : ({u₁, u₂} : Set (Fin n)).ncard = 2 := Set.ncard_pair hne
        have hle : ({u₁, u₂} : Set (Fin n)).ncard ≤ ((S : Set (Fin n)) ∩ G.neighborSet w).ncard :=
          Set.ncard_le_ncard hsub hfin
        omega
      have hS'_card : (S.erase w).card = k := by
        rw [Finset.card_erase_of_mem hwS, hScard]
        simp
      rcases ih (S.erase w) hS'_card with ⟨f', hf'_mem, hf'_inj, hf'_uniq⟩
      let f : Fin (k + 1) → Fin n := Fin.cons w f'
      have hf_mem : ∀ i, f i ∈ S :=
        Fin.cases hwS (fun p => Finset.mem_of_mem_erase (hf'_mem p))
      have hf_inj : Function.Injective f := by
        intro a b hab
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ q =>
            simp [f] at hab
            exact absurd hab.symm (Finset.mem_erase.mp (hf'_mem q)).1
        | succ p =>
          cases b using Fin.cases with
          | zero =>
            simp [f] at hab
            exact absurd hab (Finset.mem_erase.mp (hf'_mem p)).1
          | succ q =>
            simp [f] at hab
            exact congrArg Fin.succ (hf'_inj hab)
      refine ⟨f, hf_mem, hf_inj, ?_⟩
      intro i j₁ j₂ hij₁ hij₂ hadj₁ hadj₂
      cases i using Fin.cases with
      | zero =>
        exact hf_inj (hw_uniq (f j₁) (hf_mem j₁) (f j₂) (hf_mem j₂) hadj₁ hadj₂)
      | succ i' =>
        cases j₁ using Fin.cases with
        | zero => exact absurd hij₁ (by simp)
        | succ j₁' =>
          cases j₂ using Fin.cases with
          | zero => exact absurd hij₂ (by simp)
          | succ j₂' =>
            have hi'₁ : i' < j₁' := Fin.succ_lt_succ_iff.mp hij₁
            have hi'₂ : i' < j₂' := Fin.succ_lt_succ_iff.mp hij₂
            exact congrArg Fin.succ (hf'_uniq i' j₁' j₂' hi'₁ hi'₂ hadj₁ hadj₂)
  rcases haux n Finset.univ (Finset.card_fin n) with ⟨f, _, hf_inj, hf_uniq⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  exact ⟨Equiv.ofBijective f hbij, hf_uniq⟩

private lemma cereceda_one (n : ℕ) (G : SimpleGraph (Fin n)) (hdeg : IsDegenerate G 1)
    (a b : G.Coloring (Fin 3)) :
    (recoloringGraph G 3).edist a b ≤ (1 * n ^ 2 : ℕ) := by
  classical
  rcases exists_peeling_order n G hdeg with ⟨v, hv_uniq⟩
  let step (r i : Fin n) : Fin n :=
    if h : ∃ j : Fin n, i < j ∧ j ≤ r ∧ G.Adj (v i) (v j) then Classical.choose h else i
  let anc (r : Fin n) : Fin n → Fin n := (step r)^[n]
  let Sub (r : Fin n) : Finset (Fin n) := Finset.univ.filter (fun i => anc r i = r)
  have hstep_le : ∀ r i : Fin n, i ≤ step r i ∧ (i ≤ r → step r i ≤ r) := by
    intro r i
    dsimp only [step]
    split_ifs with h
    · exact ⟨(Classical.choose_spec h).1.le, fun _ => (Classical.choose_spec h).2.1⟩
    · exact ⟨le_rfl, id⟩
  have hstep_eq_of_adj : ∀ {r i j : Fin n}, i < j → j ≤ r → G.Adj (v i) (v j) → step r i = j := by
    intro r i j hij hjr hadj
    have hex : ∃ j' : Fin n, i < j' ∧ j' ≤ r ∧ G.Adj (v i) (v j') := ⟨j, hij, hjr, hadj⟩
    have hdef : step r i = Classical.choose hex := dif_pos hex
    rw [hdef]
    exact hv_uniq i (Classical.choose hex) j
      (Classical.choose_spec hex).1 hij (Classical.choose_spec hex).2.2 hadj
  have hiter_bounds : ∀ (k : ℕ) (r i : Fin n),
      i ≤ (step r)^[k] i ∧ (i ≤ r → (step r)^[k] i ≤ r) := by
    intro k
    induction k with
    | zero => intro r i; exact ⟨le_rfl, id⟩
    | succ k ih =>
      intro r i
      rw [Function.iterate_succ_apply']
      rcases ih r i with ⟨h1, h2⟩
      rcases hstep_le r ((step r)^[k] i) with ⟨h3, h4⟩
      exact ⟨h1.trans h3, fun hir => h4 (h2 hir)⟩
  have hanc_bounds : ∀ r i : Fin n, i ≤ anc r i ∧ (i ≤ r → anc r i ≤ r) :=
    hiter_bounds n
  have hiter_fix : ∀ (m : ℕ) (r i : Fin n), n - i.val ≤ m →
      step r ((step r)^[m] i) = (step r)^[m] i := by
    intro m
    induction m with
    | zero =>
      intro r i hm
      have := i.isLt
      omega
    | succ m ih =>
      intro r i hm
      by_cases hs : step r i = i
      · rw [Function.iterate_fixed hs, hs]
      · have hle : i ≤ step r i := (hstep_le r i).1
        have hlt : i.val < (step r i).val := lt_of_le_of_ne hle (fun h => hs (Fin.ext h.symm))
        rw [Function.iterate_succ_apply]
        exact ih r (step r i) (by omega)
  have hanc_fix : ∀ r i : Fin n, step r (anc r i) = anc r i :=
    fun r i => hiter_fix n r i (Nat.sub_le n i.val)
  have hanc_step : ∀ r i : Fin n, anc r (step r i) = anc r i := by
    intro r i
    dsimp only [anc]
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hanc_fix r i
  have hSub_self : ∀ r : Fin n, r ∈ Sub r := by
    intro r
    have hno : ¬ ∃ j : Fin n, r < j ∧ j ≤ r ∧ G.Adj (v r) (v j) := by
      rintro ⟨j, h1, h2, _⟩
      exact lt_irrefl r (lt_of_lt_of_le h1 h2)
    have hsr : step r r = r := dif_neg hno
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, Function.iterate_fixed hsr n⟩
  have hSub_le : ∀ {r i : Fin n}, i ∈ Sub r → i ≤ r := by
    intro r i hi
    have heq : anc r i = r := (Finset.mem_filter.mp hi).2
    rw [← heq]
    exact (hanc_bounds r i).1
  have hanc_trans : ∀ {r₁ r₂ : Fin n}, r₁ ≤ r₂ → ∀ i : Fin n, anc r₁ i = r₁ → anc r₂ i = anc r₂ r₁ := by
    intro r₁ r₂ hr i hi₁
    have hir₁ : i ≤ r₁ := by rw [← hi₁]; exact (hanc_bounds r₁ i).1
    generalize hd : r₁.val - i.val = d
    induction d using Nat.strong_induction_on generalizing i with
    | h d ih =>
      by_cases hir_eq : i = r₁
      · subst hir_eq; rfl
      · have hs_ne : step r₁ i ≠ i := by
          intro hs
          have : anc r₁ i = i := Function.iterate_fixed hs n
          exact hir_eq (this.symm.trans hi₁)
        have hex : ∃ j : Fin n, i < j ∧ j ≤ r₁ ∧ G.Adj (v i) (v j) := by
          by_contra hno
          exact hs_ne (dif_neg hno)
        let j : Fin n := Classical.choose hex
        have hj_spec := Classical.choose_spec hex
        have hs1 : step r₁ i = j := dif_pos hex
        have hs2 : step r₂ i = j := hstep_eq_of_adj hj_spec.1 (hj_spec.2.1.trans hr) hj_spec.2.2
        have hj_anc1 : anc r₁ j = r₁ := by
          rw [← hs1, hanc_step r₁ i, hi₁]
        have hj_lt_d : r₁.val - j.val < d := by
          have : i.val < j.val := hj_spec.1
          have : j.val ≤ r₁.val := hj_spec.2.1
          omega
        calc anc r₂ i = anc r₂ (step r₂ i) := (hanc_step r₂ i).symm
          _ = anc r₂ j := by rw [hs2]
          _ = anc r₂ r₁ := ih (r₁.val - j.val) hj_lt_d j hj_anc1 hj_spec.2.1 rfl
  have hchild_sub : ∀ {c r : Fin n}, c < r → G.Adj (v c) (v r) → Sub c ⊆ (Sub r).erase r := by
    intro c r hcr hadj i hi
    have hic : anc c i = c := (Finset.mem_filter.mp hi).2
    have hile : i ≤ c := hSub_le hi
    have hsr_c : step r c = r := hstep_eq_of_adj hcr le_rfl hadj
    have hanc_rc : anc r c = r := by
      rw [← hanc_step r c, hsr_c]
      exact (Finset.mem_filter.mp (hSub_self r)).2
    have hanc_ri : anc r i = r := (hanc_trans hcr.le i hic).trans hanc_rc
    exact Finset.mem_erase.mpr ⟨ne_of_lt (lt_of_le_of_lt hile hcr),
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hanc_ri⟩⟩
  have hchild_disj_lt : ∀ {c₁ c₂ r : Fin n}, c₁ < c₂ → c₂ < r →
      G.Adj (v c₁) (v r) → Disjoint (Sub c₁) (Sub c₂) := by
    intro c₁ c₂ r hc₁₂ hc₂r hadj₁
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => ?_
    have hno : ¬ ∃ j : Fin n, c₁ < j ∧ j ≤ c₂ ∧ G.Adj (v c₁) (v j) := by
      rintro ⟨j, h1, h2, hadj_j⟩
      have hjr : j = r := hv_uniq c₁ j r h1 (lt_trans hc₁₂ hc₂r) hadj_j hadj₁
      subst hjr
      exact not_le_of_gt hc₂r h2
    have hs_c1 : step c₂ c₁ = c₁ := dif_neg hno
    have hanc_c1 : anc c₂ c₁ = c₁ := Function.iterate_fixed hs_c1 n
    have hic₁ : anc c₁ i = c₁ := (Finset.mem_filter.mp hi₁).2
    have hic₂ : anc c₂ i = c₂ := (Finset.mem_filter.mp hi₂).2
    have heq : c₁ = c₂ := hanc_c1.symm.trans ((hanc_trans hc₁₂.le i hic₁).symm.trans hic₂)
    exact ne_of_lt hc₁₂ heq
  have hchild_disj : ∀ {c₁ c₂ r : Fin n}, c₁ < r → c₂ < r → c₁ ≠ c₂ →
      G.Adj (v c₁) (v r) → G.Adj (v c₂) (v r) → Disjoint (Sub c₁) (Sub c₂) := by
    intro c₁ c₂ r hc₁r hc₂r hne hadj₁ hadj₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hchild_disj_lt hlt hc₂r hadj₁
    · exact (hchild_disj_lt hgt hc₁r hadj₂).symm
  have hrecolor_sub : ∀ (m : ℕ) (r : Fin n), (Sub r).card = m →
      ∀ (c₀ : G.Coloring (Fin 3)) (γ : Fin 3),
        (∀ j : Fin n, r < j → G.Adj (v r) (v j) → c₀ (v j) ≠ γ) →
        ∃ (c₁ : G.Coloring (Fin 3)) (p : (recoloringGraph G 3).Walk c₀ c₁),
          p.length ≤ m ∧ c₁ (v r) = γ ∧ ∀ u : Fin n, u ∉ Sub r → c₁ (v u) = c₀ (v u) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      intro r hrcard c₀ γ hpar
      by_cases hsame : c₀ (v r) = γ
      · exact ⟨c₀, SimpleGraph.Walk.nil, Nat.zero_le m, hsame, fun _ _ => rfl⟩
      · let δ : Fin 3 :=
          if (0 : Fin 3) ≠ c₀ (v r) ∧ (0 : Fin 3) ≠ γ then 0
          else if (1 : Fin 3) ≠ c₀ (v r) ∧ (1 : Fin 3) ≠ γ then 1
          else 2
        have hδ : δ ≠ c₀ (v r) ∧ δ ≠ γ := by
          have h1 := (c₀ (v r)).isLt
          have h2 := γ.isLt
          dsimp only [δ]
          split_ifs with ha hb
          · exact ha
          · exact hb
          · simp only [not_and_or, not_not, Fin.ext_iff] at ha hb
            simp only [ne_eq, Fin.ext_iff]
            omega
        let Ch : Finset (Fin n) := Finset.univ.filter (fun c : Fin n => c < r ∧ G.Adj (v c) (v r))
        have hCh_loop : ∀ S : Finset (Fin n), S ⊆ Ch →
            ∃ (c_S : G.Coloring (Fin 3)) (p_S : (recoloringGraph G 3).Walk c₀ c_S),
              p_S.length ≤ ∑ c ∈ S, (Sub c).card ∧
              (∀ c ∈ S, c_S (v c) = δ) ∧
              (∀ u : Fin n, u ∉ S.biUnion Sub → c_S (v u) = c₀ (v u)) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            intro _
            exact ⟨c₀, SimpleGraph.Walk.nil, le_rfl, fun _ h => absurd h (Finset.notMem_empty _),
              fun _ _ => rfl⟩
          | insert c S₀ hcS₀ ihS =>
            intro hS_sub
            have hcCh : c ∈ Ch := hS_sub (Finset.mem_insert_self c S₀)
            have hS₀_sub : S₀ ⊆ Ch := (Finset.subset_insert c S₀).trans hS_sub
            rcases ihS hS₀_sub with ⟨c_prev, p_prev, hlen_prev, hcol_prev, hout_prev⟩
            rcases (Finset.mem_filter.mp hcCh).2 with ⟨hcr, hadj_cr⟩
            have hsub_erase : Sub c ⊆ (Sub r).erase r := hchild_sub hcr hadj_cr
            have hcard_lt : (Sub c).card < m := by
              have hle_er : (Sub c).card ≤ ((Sub r).erase r).card := Finset.card_le_card hsub_erase
              have hr_mem : r ∈ Sub r := hSub_self r
              have her_card : ((Sub r).erase r).card = m - 1 := by
                rw [Finset.card_erase_of_mem hr_mem, hrcard]
              have hm_pos : 1 ≤ m := by
                rw [← hrcard]
                exact Finset.card_pos.mpr ⟨r, hr_mem⟩
              omega
            have hpar_c : ∀ j : Fin n, c < j → G.Adj (v c) (v j) → c_prev (v j) ≠ δ := by
              intro j hcj hadj_cj
              have hjr : j = r := hv_uniq c j r hcj hcr hadj_cj hadj_cr
              rw [hjr]
              have hr_not_bi : r ∉ S₀.biUnion Sub := by
                intro hmem
                rcases Finset.mem_biUnion.mp hmem with ⟨c', hc'S₀, hr_c'⟩
                rcases (Finset.mem_filter.mp (hS₀_sub hc'S₀)).2 with ⟨hc'r, hadj_c'r⟩
                exact (Finset.mem_erase.mp (hchild_sub hc'r hadj_c'r hr_c')).1 rfl
              rw [hout_prev r hr_not_bi]
              exact hδ.1.symm
            rcases ihm (Sub c).card hcard_lt c rfl c_prev δ hpar_c with
              ⟨c_nxt, p_nxt, hlen_nxt, hcol_nxt, hout_nxt⟩
            refine ⟨c_nxt, p_prev.append p_nxt, ?_, ?_, ?_⟩
            · rw [SimpleGraph.Walk.length_append, Finset.sum_insert hcS₀, add_comm]
              exact Nat.add_le_add hlen_nxt hlen_prev
            · intro c' hc'
              rcases Finset.mem_insert.mp hc' with rfl | hc'S₀
              · exact hcol_nxt
              · have hc'Ch : c' ∈ Ch := hS₀_sub hc'S₀
                rcases (Finset.mem_filter.mp hc'Ch).2 with ⟨hc'r, hadj_c'r⟩
                have hne_c : c ≠ c' := fun h => hcS₀ (h ▸ hc'S₀)
                have hdisj := hchild_disj hcr hc'r hne_c hadj_cr hadj_c'r
                have hc'_not : c' ∉ Sub c :=
                  Finset.disjoint_right.mp hdisj (hSub_self c')
                rw [hout_nxt c' hc'_not]
                exact hcol_prev c' hc'S₀
            · intro u hu
              rw [Finset.biUnion_insert, Finset.mem_union, not_or] at hu
              rw [hout_nxt u hu.1, hout_prev u hu.2]
        rcases hCh_loop Ch Finset.Subset.rfl with ⟨c_mid, p_mid, hlen_mid, hcol_mid, hout_mid⟩
        have hbi_sub : Ch.biUnion Sub ⊆ (Sub r).erase r :=
          Finset.biUnion_subset.mpr fun c hc =>
            hchild_sub (Finset.mem_filter.mp hc).2.1 (Finset.mem_filter.mp hc).2.2
        have hsum_eq_bi : ∑ c ∈ Ch, (Sub c).card = (Ch.biUnion Sub).card := by
          refine (Finset.card_biUnion ?_).symm
          intro c₁ hc₁ c₂ hc₂ hne
          exact hchild_disj (Finset.mem_filter.mp hc₁).2.1 (Finset.mem_filter.mp hc₂).2.1
            hne (Finset.mem_filter.mp hc₁).2.2 (Finset.mem_filter.mp hc₂).2.2
        have hm_pos : 1 ≤ m := by
          rw [← hrcard]
          exact Finset.card_pos.mpr ⟨r, hSub_self r⟩
        have hlen_mid_le : p_mid.length ≤ m - 1 := by
          calc p_mid.length ≤ ∑ c ∈ Ch, (Sub c).card := hlen_mid
            _ = (Ch.biUnion Sub).card := hsum_eq_bi
            _ ≤ ((Sub r).erase r).card := Finset.card_le_card hbi_sub
            _ = m - 1 := by rw [Finset.card_erase_of_mem (hSub_self r), hrcard]
        have hr_not_bi : r ∉ Ch.biUnion Sub :=
          fun hm => (Finset.mem_erase.mp (hbi_sub hm)).1 rfl
        have hmid_r : c_mid (v r) = c₀ (v r) := hout_mid r hr_not_bi
        let f' : Fin n → Fin 3 := fun x => if x = v r then γ else c_mid x
        have hf'_valid : ∀ {x y : Fin n}, G.Adj x y → f' x ≠ f' y := by
          intro x y hadj
          by_cases hx : x = v r
          · subst hx
            have hy : y ≠ v r := G.ne_of_adj hadj |>.symm
            dsimp only [f']
            rw [if_pos rfl, if_neg hy]
            let j : Fin n := v.symm y
            have hj_eq : v j = y := v.apply_symm_apply y
            have hj_ne : j ≠ r := fun h => hy (by rw [← hj_eq, h])
            have hadj_rj : G.Adj (v r) (v j) := by rwa [hj_eq]
            rcases lt_or_gt_of_ne hj_ne with hjr | hrj
            · have hjCh : j ∈ Ch :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr, hadj_rj.symm⟩
              rw [← hj_eq, hcol_mid j hjCh]
              exact hδ.2.symm
            · have hj_not_Sub : j ∉ Sub r := fun h => not_le_of_gt hrj (hSub_le h)
              have hj_not_bi : j ∉ Ch.biUnion Sub :=
                fun hm => hj_not_Sub (Finset.mem_of_mem_erase (hbi_sub hm))
              rw [← hj_eq, hout_mid j hj_not_bi]
              exact (hpar j hrj hadj_rj).symm
          · by_cases hy : y = v r
            · subst hy
              dsimp only [f']
              rw [if_neg hx, if_pos rfl]
              let j : Fin n := v.symm x
              have hj_eq : v j = x := v.apply_symm_apply x
              have hj_ne : j ≠ r := fun h => hx (by rw [← hj_eq, h])
              have hadj_jr : G.Adj (v j) (v r) := by rwa [hj_eq]
              rcases lt_or_gt_of_ne hj_ne with hjr | hrj
              · have hjCh : j ∈ Ch :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjr, hadj_jr⟩
                rw [← hj_eq, hcol_mid j hjCh]
                exact hδ.2
              · have hj_not_Sub : j ∉ Sub r := fun h => not_le_of_gt hrj (hSub_le h)
                have hj_not_bi : j ∉ Ch.biUnion Sub :=
                  fun hm => hj_not_Sub (Finset.mem_of_mem_erase (hbi_sub hm))
                rw [← hj_eq, hout_mid j hj_not_bi]
                exact hpar j hrj hadj_jr.symm
            · dsimp only [f']
              rw [if_neg hx, if_neg hy]
              exact c_mid.valid hadj
        let c₁ : G.Coloring (Fin 3) := SimpleGraph.Coloring.mk f' hf'_valid
        have hc₁_apply : ∀ x : Fin n, c₁ x = if x = v r then γ else c_mid x := fun _ => rfl
        have hadj_step : (recoloringGraph G 3).Adj c_mid c₁ := by
          refine ⟨?_, Or.inl ⟨v r, ?_, ?_⟩⟩
          · intro heq
            have h1 := congrArg (fun c => c (v r)) heq
            rw [hc₁_apply, if_pos rfl, hmid_r] at h1
            exact hsame h1
          · rw [hc₁_apply, if_pos rfl, hmid_r]
            exact hsame
          · intro w hw
            rw [hc₁_apply, if_neg hw]
        let p_tot := p_mid.append (SimpleGraph.Walk.cons hadj_step SimpleGraph.Walk.nil)
        refine ⟨c₁, p_tot, ?_, ?_, ?_⟩
        · dsimp only [p_tot]
          rw [SimpleGraph.Walk.length_append]
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
          omega
        · rw [hc₁_apply, if_pos rfl]
        · intro u hu
          have hur : u ≠ r := fun h => hu (h ▸ hSub_self r)
          have hv_ne : v u ≠ v r := v.injective.ne hur
          have hu_not_bi : u ∉ Ch.biUnion Sub :=
            fun hm => hu (Finset.mem_of_mem_erase (hbi_sub hm))
          rw [hc₁_apply, if_neg hv_ne, hout_mid u hu_not_bi]
  have houter : ∀ k : ℕ, k ≤ n →
      ∃ (c_k : G.Coloring (Fin 3)) (p_k : (recoloringGraph G 3).Walk a c_k),
        p_k.length ≤ k * n ∧ ∀ j : Fin n, n - k ≤ j.val → c_k (v j) = b (v j) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨a, SimpleGraph.Walk.nil, by simp, fun j hj => ?_⟩
      have := j.isLt
      omega
    | succ k ih =>
      intro hk1
      rcases ih (by omega) with ⟨c_k, p_k, hlen_k, hagree_k⟩
      let r : Fin n := ⟨n - (k + 1), by omega⟩
      have hpar_r : ∀ j : Fin n, r < j → G.Adj (v r) (v j) → c_k (v j) ≠ b (v r) := by
        intro j hrj hadj
        have hj_ge : n - k ≤ j.val := by
          have : r.val < j.val := hrj
          dsimp only [r] at this
          omega
        rw [hagree_k j hj_ge]
        exact b.valid hadj.symm
      rcases hrecolor_sub (Sub r).card r rfl c_k (b (v r)) hpar_r with
        ⟨c_nxt, p_step, hlen_step, hr_col, hout_col⟩
      have hcard_le_n : (Sub r).card ≤ n :=
        (Finset.card_le_univ (Sub r)).trans (by simp)
      refine ⟨c_nxt, p_k.append p_step, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_append, Nat.succ_mul]
        exact Nat.add_le_add hlen_k (hlen_step.trans hcard_le_n)
      · intro j hj
        by_cases hjr : j = r
        · subst hjr; exact hr_col
        · have hr_lt_j : r < j := by
            have hne_val : j.val ≠ r.val := fun h => hjr (Fin.ext h)
            dsimp only [r] at hne_val
            exact Fin.mk_lt_of_lt_val (by omega)
          have hj_not_Sub : j ∉ Sub r := fun h => not_le_of_gt hr_lt_j (hSub_le h)
          rw [hout_col j hj_not_Sub]
          exact hagree_k j (by
            have : r.val < j.val := hr_lt_j
            dsimp only [r] at this
            omega)
  rcases houter n le_rfl with ⟨c_fin, p_fin, hlen_fin, hagree_fin⟩
  have hc_eq_b : c_fin = b := by
    apply RelHom.ext
    intro x
    have hx : x = v (v.symm x) := (v.apply_symm_apply x).symm
    rw [hx]
    exact hagree_fin (v.symm x) (by simp)
  let p_ab : (recoloringGraph G 3).Walk a b := p_fin.copy rfl hc_eq_b
  have hlen_ab : p_ab.length ≤ 1 * n ^ 2 := by
    dsimp only [p_ab]
    rw [SimpleGraph.Walk.length_copy, one_mul, sq]
    exact hlen_fin
  exact le_trans (SimpleGraph.edist_le p_ab) (Nat.cast_le.mpr hlen_ab)

/-- Quadratic 4-coloring reconfiguration diameter for bipartite 2-degenerate graphs on `Fin n`. -/
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G 2 → G.Colorable 2 →
      ∀ a b : G.Coloring (Fin 4),
        (recoloringGraph G 4).edist a b ≤ (C * n ^ 2 : ℕ)

/-- Quadratic 4-coloring reconfiguration diameter for non-bipartite 2-degenerate graphs on `Fin n` (open). -/
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G 2 → ¬ G.Colorable 2 →
      ∀ a b : G.Coloring (Fin 4),
        (recoloringGraph G 4).edist a b ≤ (C * n ^ 2 : ℕ)

theorem main : H1 → H2 → OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1.H1 := by
  intro h1 h2 d hd
  rcases hd with rfl | rfl
  · exact ⟨1, zero_lt_one, fun n G hdeg a b => cereceda_one n G hdeg a b⟩
  · rcases h1 with ⟨C₁, hC₁, hb₁⟩
    rcases h2 with ⟨C₂, hC₂, hb₂⟩
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun n G hdeg a b => ?_⟩
    by_cases hcol : G.Colorable 2
    · exact le_trans (hb₁ n G hdeg hcol a b)
        (Nat.cast_le.mpr (Nat.mul_le_mul_right (n ^ 2) (le_max_left C₁ C₂)))
    · exact le_trans (hb₂ n G hdeg hcol a b)
        (Nat.cast_le.mpr (Nat.mul_le_mul_right (n ^ 2) (le_max_right C₁ C₂)))

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H1_R1
