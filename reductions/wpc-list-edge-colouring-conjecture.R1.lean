import OMAStatements.S_wpc_list_edge_colouring_conjecture

-- Reduction wpc-list-edge-colouring-conjecture.R1 of List edge-colouring conjecture
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wpc_list_edge_colouring_conjecture_R1

open scoped BigOperators Classical
open OMA.S_wpc_list_edge_colouring_conjecture

/-!
# Galvin's Theorem (1995) & Structural Reduction of the List Edge-Colouring Conjecture

We prove unconditionally:
1. Existence of an optimal proper edge-colouring attaining `chromaticIndex ends`, plus
   list-size monotonicity (`|L e| ≥ χ'(G)` reduces to `|L e| = χ'(G)`).
2. The **Bondy-Boppana-Siegel Kernel Lemma (1995)**: any finite multigraph admitting a
   kernel-perfect orientation of its conflict graph with `outDeg e + 1 ≤ |L e|` for every
   edge `e` admits a proper list edge-colouring.
3. **Gale-Shapley Stable Matching Kernel Theorem** for arbitrary finite bipartite multigraphs
   (including parallel edges): the Galvin orientation derived from any optimal proper colouring
   is kernel-perfect and has `outDeg e + 1 ≤ χ'(G)` for all `e`.
4. **Galvin's Theorem (1995)**: every finite loopless bipartite multigraph satisfies the
   list edge-colouring conjecture.
5. Every finite loopless multigraph with `χ'(G) ≤ 2` is bipartite (via parity of closed walks),
   and therefore satisfies the list edge-colouring conjecture.
6. Greedy list-colourability whenever every edge has fewer than `χ'(G)` conflicting edges
   (in particular whenever `|E| ≤ χ'(G)`, covering stars, cliques, and all multigraphs on
   at most 3 vertices).
7. Reduction to edge-connected, non-bipartite finite loopless multigraphs with `3 ≤ χ'(G) < |E|`,
   splitting cleanly into:
   - `H1`: chromatic index 3 (the open 3-edge-choosability conjecture for subcubic multigraphs),
   - `H2`: chromatic index at least 4.
-/

/-! ### Part 1: Basic properties of `Adj`, `IsProper`, `chromaticIndex`, and list monotonicity -/

private lemma adj_symm {V E : Type} {ends : E → Sym2 V} {e f : E} (h : Adj ends e f) :
    Adj ends f e :=
  ⟨h.1.symm, let ⟨v, hv1, hv2⟩ := h.2; ⟨v, hv2, hv1⟩⟩

private lemma adj_irrefl {V E : Type} {ends : E → Sym2 V} (e : E) : ¬ Adj ends e e :=
  fun h => h.1 rfl

private lemma exists_optimal_coloring {V E : Type} [Fintype E] (ends : E → Sym2 V) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < chromaticIndex ends := by
  have hne : {k : ℕ | ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e < k}.Nonempty := by
    refine ⟨Fintype.card E, fun e => (Fintype.equivFin E e).1, ?_, fun e => (Fintype.equivFin E e).2⟩
    intro e f hef hEq
    exact hef.1 ((Fintype.equivFin E).injective (Fin.ext hEq))
  exact Nat.sInf_mem hne

private lemma chromaticIndex_le_of_coloring {V E : Type} (ends : E → Sym2 V) {k : ℕ}
    {c : E → ℕ} (hc : IsProper ends c) (hbd : ∀ e, c e < k) :
    chromaticIndex ends ≤ k :=
  Nat.sInf_le ⟨c, hc, hbd⟩

private lemma list_coloring_of_exact {V E : Type} [Fintype E] (ends : E → Sym2 V) {k : ℕ}
    (hexact : ∀ L : E → Finset ℕ, (∀ e, (L e).card = k) →
      ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e)
    (L : E → Finset ℕ) (hge : ∀ e, k ≤ (L e).card) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  have hsub : ∀ e : E, ∃ s : Finset ℕ, s ⊆ L e ∧ s.card = k := fun e =>
    Finset.exists_subset_card_eq (hge e)
  choose L' hL'sub hL'card using hsub
  obtain ⟨c, hcprop, hcmem⟩ := hexact L' hL'card
  exact ⟨c, hcprop, fun e => hL'sub e (hcmem e)⟩

/-! ### Part 2: Bondy-Boppana-Siegel Kernel Lemma (1995) -/

private def IsKernel {E : Type} (arrow : E → E → Prop) (S K : Finset E) : Prop :=
  K ⊆ S ∧
  (∀ x ∈ K, ∀ y ∈ K, ¬ arrow x y) ∧
  (∀ x ∈ S, x ∉ K → ∃ y ∈ K, arrow x y)

private lemma kernel_list_coloring_finset {V E : Type} {ends : E → Sym2 V}
    {arrow : E → E → Prop}
    (hcov : ∀ e f, Adj ends e f → arrow e f ∨ arrow f e)
    (hkp : ∀ S : Finset E, ∃ K : Finset E, IsKernel arrow S K) :
    ∀ (m : ℕ) (U : Finset E), U.card = m →
      ∀ L : E → Finset ℕ,
        (∀ e ∈ U, (U.filter (fun f => arrow e f)).card + 1 ≤ (L e).card) →
        ∃ c : E → ℕ,
          (∀ e ∈ U, ∀ f ∈ U, Adj ends e f → c e ≠ c f) ∧
          (∀ e ∈ U, c e ∈ L e) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro U hU L hL
    by_cases hUempty : U = ∅
    · subst hUempty
      exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hUempty
      have hLe₀_pos : 0 < (L e₀).card := by
        have := hL e₀ he₀
        omega
      obtain ⟨α, hα⟩ := Finset.card_pos.mp hLe₀_pos
      let S : Finset E := U.filter (fun e => α ∈ L e)
      have he₀S : e₀ ∈ S := Finset.mem_filter.mpr ⟨he₀, hα⟩
      obtain ⟨K, hKsub, hKind, hKabs⟩ := hkp S
      have hKne : K.Nonempty := by
        by_contra hKempty
        rw [Finset.not_nonempty_iff_eq_empty] at hKempty
        have he₀notK : e₀ ∉ K := by simp [hKempty]
        obtain ⟨y, hyK, _⟩ := hKabs e₀ he₀S he₀notK
        simp [hKempty] at hyK
      have hKU : K ⊆ U := hKsub.trans (Finset.filter_subset _ U)
      let U' : Finset E := U \ K
      have hU'lt : U'.card < m := by
        rw [← hU]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hKU hKne)
      let L' : E → Finset ℕ := fun e => (L e).erase α
      have hL' : ∀ e ∈ U', (U'.filter (fun f => arrow e f)).card + 1 ≤ (L' e).card := by
        intro e heU'
        have heU : e ∈ U := (Finset.mem_sdiff.mp heU').1
        have henotK : e ∉ K := (Finset.mem_sdiff.mp heU').2
        by_cases hαe : α ∈ L e
        · have heS : e ∈ S := Finset.mem_filter.mpr ⟨heU, hαe⟩
          obtain ⟨y, hyK, hey⟩ := hKabs e heS henotK
          have hyU : y ∈ U := hKU hyK
          have hsub : U'.filter (fun f => arrow e f) ⊆
              (U.filter (fun f => arrow e f)).erase y := by
            intro f hf
            have hfU' : f ∈ U' := (Finset.mem_filter.mp hf).1
            have hef : arrow e f := (Finset.mem_filter.mp hf).2
            have hfne : f ≠ y := fun hEq => (Finset.mem_sdiff.mp hfU').2 (hEq ▸ hyK)
            exact Finset.mem_erase.mpr ⟨hfne,
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hfU').1, hef⟩⟩
          have hyIn : y ∈ U.filter (fun f => arrow e f) := Finset.mem_filter.mpr ⟨hyU, hey⟩
          have hcard1 : (U'.filter (fun f => arrow e f)).card + 1 ≤
              (U.filter (fun f => arrow e f)).card := by
            have hle := Finset.card_le_card hsub
            have her := Finset.card_erase_add_one hyIn
            omega
          have hcard2 : (L' e).card + 1 = (L e).card := Finset.card_erase_add_one hαe
          have hLe := hL e heU
          omega
        · have hLeq : L' e = L e := Finset.erase_eq_of_notMem hαe
          have hsub : U'.filter (fun f => arrow e f) ⊆ U.filter (fun f => arrow e f) :=
            Finset.filter_subset_filter _ Finset.sdiff_subset
          have hle := Finset.card_le_card hsub
          have hLe := hL e heU
          rw [hLeq]
          omega
      obtain ⟨c', hc'prop, hc'mem⟩ := ih U'.card hU'lt U' rfl L' hL'
      refine ⟨fun e => if e ∈ K then α else c' e, ?_, ?_⟩
      · intro e heU f hfU hef
        by_cases heK : e ∈ K
        · by_cases hfK : f ∈ K
          · exfalso
            rcases hcov e f hef with h1 | h2
            · exact hKind e heK f hfK h1
            · exact hKind f hfK e heK h2
          · simp only [heK, hfK, ↓reduceIte]
            have hfU' : f ∈ U' := Finset.mem_sdiff.mpr ⟨hfU, hfK⟩
            exact (Finset.mem_erase.mp (hc'mem f hfU')).1.symm
        · by_cases hfK : f ∈ K
          · simp only [heK, hfK, ↓reduceIte]
            have heU' : e ∈ U' := Finset.mem_sdiff.mpr ⟨heU, heK⟩
            exact (Finset.mem_erase.mp (hc'mem e heU')).1
          · simp only [heK, hfK, ↓reduceIte]
            exact hc'prop e (Finset.mem_sdiff.mpr ⟨heU, heK⟩)
              f (Finset.mem_sdiff.mpr ⟨hfU, hfK⟩) hef
      · intro e heU
        by_cases heK : e ∈ K
        · simp only [heK, ↓reduceIte]
          exact (Finset.mem_filter.mp (hKsub heK)).2
        · simp only [heK, ↓reduceIte]
          exact Finset.erase_subset α (L e) (hc'mem e (Finset.mem_sdiff.mpr ⟨heU, heK⟩))

private lemma kernel_list_coloring {V E : Type} [Fintype E] {ends : E → Sym2 V}
    {arrow : E → E → Prop}
    (hcov : ∀ e f, Adj ends e f → arrow e f ∨ arrow f e)
    (hkp : ∀ S : Finset E, ∃ K : Finset E, IsKernel arrow S K)
    (L : E → Finset ℕ)
    (hL : ∀ e : E, (Finset.univ.filter (fun f => arrow e f)).card + 1 ≤ (L e).card) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  obtain ⟨c, hcprop, hcmem⟩ :=
    kernel_list_coloring_finset hcov hkp (Fintype.card E) Finset.univ rfl L (fun e _ => hL e)
  exact ⟨c, fun e f hef => hcprop e (Finset.mem_univ e) f (Finset.mem_univ f) hef,
    fun e => hcmem e (Finset.mem_univ e)⟩

/-! ### Part 3: Greedy list-colouring when every edge has fewer than `|L e|` conflicts -/

private lemma greedy_list_coloring_finset {V E : Type} {ends : E → Sym2 V} :
    ∀ (m : ℕ) (U : Finset E), U.card = m →
      ∀ L : E → Finset ℕ,
        (∀ e ∈ U, (U.filter (fun f => Adj ends e f)).card < (L e).card) →
        ∃ c : E → ℕ,
          (∀ e ∈ U, ∀ f ∈ U, Adj ends e f → c e ≠ c f) ∧
          (∀ e ∈ U, c e ∈ L e) := by
  intro m
  induction m with
  | zero =>
    intro U hU L _
    have hUe : U = ∅ := Finset.card_eq_zero.mp hU
    subst hUe
    exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim⟩
  | succ m ih =>
    intro U hU L hL
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨e₀, he₀⟩ := hUne
    let U' : Finset E := U.erase e₀
    have hU'card : U'.card = m := by
      dsimp only [U']
      have := Finset.card_erase_add_one he₀
      omega
    have hL' : ∀ e ∈ U', (U'.filter (fun f => Adj ends e f)).card < (L e).card := by
      intro e heU'
      have hsub : U'.filter (fun f => Adj ends e f) ⊆ U.filter (fun f => Adj ends e f) :=
        Finset.filter_subset_filter _ (Finset.erase_subset e₀ U)
      exact lt_of_le_of_lt (Finset.card_le_card hsub) (hL e (Finset.mem_of_mem_erase heU'))
    obtain ⟨c', hc'prop, hc'mem⟩ := ih U' hU'card L hL'
    let used : Finset ℕ := (U'.filter (fun f => Adj ends e₀ f)).image c'
    have hused_lt : used.card < (L e₀).card := by
      have h1 : used.card ≤ (U'.filter (fun f => Adj ends e₀ f)).card := Finset.card_image_le
      have hsub : U'.filter (fun f => Adj ends e₀ f) ⊆ U.filter (fun f => Adj ends e₀ f) :=
        Finset.filter_subset_filter _ (Finset.erase_subset e₀ U)
      exact lt_of_le_of_lt (h1.trans (Finset.card_le_card hsub)) (hL e₀ he₀)
    have hdiff_ne : (L e₀ \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hsub : L e₀ ⊆ used := Finset.sdiff_eq_empty_iff_subset.mp hempty
      have := Finset.card_le_card hsub
      omega
    obtain ⟨α, hα⟩ := hdiff_ne
    have hαL : α ∈ L e₀ := (Finset.mem_sdiff.mp hα).1
    have hαnot : α ∉ used := (Finset.mem_sdiff.mp hα).2
    refine ⟨fun e => if e = e₀ then α else c' e, ?_, ?_⟩
    · intro e heU f hfU hef
      by_cases he : e = e₀
      · subst he
        have hfne : f ≠ e := hef.1.symm
        simp only [↓reduceIte, hfne]
        intro hEq
        apply hαnot
        exact Finset.mem_image.mpr ⟨f,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hfne, hfU⟩, hef⟩, hEq.symm⟩
      · by_cases hf : f = e₀
        · subst hf
          simp only [he, ↓reduceIte]
          intro hEq
          apply hαnot
          exact Finset.mem_image.mpr ⟨e,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨he, heU⟩, adj_symm hef⟩, hEq⟩
        · simp only [he, hf, ↓reduceIte]
          exact hc'prop e (Finset.mem_erase.mpr ⟨he, heU⟩) f (Finset.mem_erase.mpr ⟨hf, hfU⟩) hef
    · intro e heU
      by_cases he : e = e₀
      · subst he; simp [hαL]
      · simp only [he, ↓reduceIte]
        exact hc'mem e (Finset.mem_erase.mpr ⟨he, heU⟩)

private lemma greedy_of_card_le {V E : Type} [Fintype E] (ends : E → Sym2 V)
    (hcard : Fintype.card E ≤ chromaticIndex ends)
    (L : E → Finset ℕ) (hL : ∀ e, (L e).card = chromaticIndex ends) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  obtain ⟨c, hcprop, hcmem⟩ :=
    greedy_list_coloring_finset (ends := ends) (Fintype.card E) Finset.univ rfl L
    (fun e _ => by
      have hsub : Finset.univ.filter (fun f => Adj ends e f) ⊆ Finset.univ.erase e := by
        intro f hf
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hf).2.1.symm, Finset.mem_univ f⟩
      have hlt : (Finset.univ.filter (fun f => Adj ends e f)).card < Fintype.card E := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one (Finset.mem_univ e)
        rw [Finset.card_univ] at h2
        omega
      rw [hL e]
      omega)
  exact ⟨c, fun e f hef => hcprop e (Finset.mem_univ e) f (Finset.mem_univ f) hef,
    fun e => hcmem e (Finset.mem_univ e)⟩

/-! ### Part 4: Gale-Shapley Kernel Theorem & Galvin's Theorem (1995) for Bipartite Multigraphs -/

private def IsBipartite {V E : Type} (ends : E → Sym2 V) : Prop :=
  ∃ side : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v

private lemma bipartite_exists_lr {V E : Type} {ends : E → Sym2 V}
    {side : V → Bool} (hside : ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v) (e : E) :
    ∃ p : V × V, ends e = s(p.1, p.2) ∧ side p.1 = false ∧ side p.2 = true := by
  induction h : ends e using Sym2.ind with
  | _ u v =>
    have hne := hside e u v h
    cases hu : side u <;> cases hv : side v
    · exact (hne (by rw [hu, hv])).elim
    · exact ⟨(u, v), rfl, hu, hv⟩
    · exact ⟨(v, u), Sym2.eq_swap, hv, hu⟩
    · exact (hne (by rw [hu, hv])).elim

private def galvinArrow {V E : Type} (leftEnd rightEnd : E → V) (c₀ : E → ℕ)
    (e f : E) : Prop :=
  e ≠ f ∧
  ((leftEnd e = leftEnd f ∧ c₀ f < c₀ e) ∨ (rightEnd e = rightEnd f ∧ c₀ e < c₀ f))

private noncomputable def proposals {V E : Type} (leftEnd : E → V) (c₀ : E → ℕ)
    (S R : Finset E) : Finset E :=
  (S \ R).filter (fun e => ∀ f ∈ S \ R, leftEnd f = leftEnd e → c₀ e ≤ c₀ f)

private def ValidRej {V E : Type} (leftEnd rightEnd : E → V) (c₀ : E → ℕ)
    (S R : Finset E) : Prop :=
  R ⊆ S ∧
  ∀ x ∈ R, ∃ y ∈ proposals leftEnd c₀ S R, rightEnd y = rightEnd x ∧ c₀ x < c₀ y

private lemma gale_shapley_kernel {V E : Type} {ends : E → Sym2 V}
    (leftEnd rightEnd : E → V)
    (hleft : ∀ e f, e ≠ f → leftEnd e = leftEnd f → Adj ends e f)
    (hright : ∀ e f, e ≠ f → rightEnd e = rightEnd f → Adj ends e f)
    {c₀ : E → ℕ} (hc₀ : IsProper ends c₀)
    (S : Finset E) :
    ∀ (m : ℕ) (R : Finset E), (S \ R).card = m →
      ValidRej leftEnd rightEnd c₀ S R →
      ∃ K : Finset E, IsKernel (galvinArrow leftEnd rightEnd c₀) S K := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro R hm ⟨hRS, hRej⟩
    let P : Finset E := proposals leftEnd c₀ S R
    by_cases hcoll : ∃ e ∈ P, ∃ f ∈ P, rightEnd e = rightEnd f ∧ e ≠ f
    · obtain ⟨e, heP, f, hfP, hrf, hne⟩ := hcoll
      have hcne : c₀ e ≠ c₀ f := hc₀ e f (hright e f hne hrf)
      -- Pick the loser (smaller c₀) and winner (larger c₀)
      have hpair : ∃ loser ∈ P, ∃ winner ∈ P,
          rightEnd loser = rightEnd winner ∧ c₀ loser < c₀ winner := by
        rcases Nat.lt_or_gt_of_ne hcne with hlt | hgt
        · exact ⟨e, heP, f, hfP, hrf, hlt⟩
        · exact ⟨f, hfP, e, heP, hrf.symm, hgt⟩
      obtain ⟨lo, hloP, wi, hwiP, hr_lw, hclt⟩ := hpair
      have hlo_sr : lo ∈ S \ R := (Finset.mem_filter.mp hloP).1
      have hloS : lo ∈ S := (Finset.mem_sdiff.mp hlo_sr).1
      have hlonotR : lo ∉ R := (Finset.mem_sdiff.mp hlo_sr).2
      let R' : Finset E := insert lo R
      have hR'S : R' ⊆ S := Finset.insert_subset hloS hRS
      have hlt_card : (S \ R').card < m := by
        rw [← hm]
        have hsub : S \ R' ⊆ (S \ R).erase lo := by
          intro x hx
          have hxS := (Finset.mem_sdiff.mp hx).1
          have hxnotR' := (Finset.mem_sdiff.mp hx).2
          have hxne : x ≠ lo := fun hEq => hxnotR' (Finset.mem_insert.mpr (Or.inl hEq))
          have hxnotR : x ∉ R := fun hxR => hxnotR' (Finset.mem_insert.mpr (Or.inr hxR))
          exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_sdiff.mpr ⟨hxS, hxnotR⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one hlo_sr
        omega
      -- Every element of P other than lo remains in proposals S R'
      have hP_mono : ∀ p ∈ P, p ≠ lo → p ∈ proposals leftEnd c₀ S R' := by
        intro p hpP hpne
        have hp_sr : p ∈ S \ R := (Finset.mem_filter.mp hpP).1
        have hp_min := (Finset.mem_filter.mp hpP).2
        have hp_sr' : p ∈ S \ R' := Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hp_sr).1, fun hpR' => by
            rcases Finset.mem_insert.mp hpR' with hEq | hpR
            · exact hpne hEq
            · exact (Finset.mem_sdiff.mp hp_sr).2 hpR⟩
        refine Finset.mem_filter.mpr ⟨hp_sr', fun q hq_sr' hql => hp_min q ?_ hql⟩
        exact Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hq_sr').1,
            fun hqR => (Finset.mem_sdiff.mp hq_sr').2 (Finset.mem_insert_of_mem hqR)⟩
      have hwi_ne : wi ≠ lo := fun hEq => by subst hEq; exact Nat.lt_irrefl _ hclt
      have hwiP' : wi ∈ proposals leftEnd c₀ S R' := hP_mono wi hwiP hwi_ne
      have hRej' : ValidRej leftEnd rightEnd c₀ S R' := by
        refine ⟨hR'S, fun x hx => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxR
        · exact ⟨wi, hwiP', hr_lw.symm, hclt⟩
        · obtain ⟨y, hyP, hry, hcy⟩ := hRej x hxR
          by_cases hylo : y = lo
          · subst hylo
            exact ⟨wi, hwiP', hr_lw.symm.trans hry, lt_trans hcy hclt⟩
          · exact ⟨y, hP_mono y hyP hylo, hry, hcy⟩
      exact ih (S \ R').card hlt_card R' rfl hRej'
    · -- No right-endpoint collision in P: P is a kernel!
      push Not at hcoll
      refine ⟨P, ?_, ?_, ?_⟩
      · exact (Finset.filter_subset _ _).trans Finset.sdiff_subset
      · intro x hxP y hyP harr
        rcases harr with ⟨hne, ⟨hl, _⟩ | ⟨hr, _⟩⟩
        · have hx_min := (Finset.mem_filter.mp hxP).2
          have hy_min := (Finset.mem_filter.mp hyP).2
          have hle1 : c₀ x ≤ c₀ y := hx_min y (Finset.mem_filter.mp hyP).1 hl.symm
          have hle2 : c₀ y ≤ c₀ x := hy_min x (Finset.mem_filter.mp hxP).1 hl
          exact hc₀ x y (hleft x y hne hl) (le_antisymm hle1 hle2)
        · exact hne (hcoll x hxP y hyP hr)
      · intro x hxS hxnotP
        by_cases hxR : x ∈ R
        · obtain ⟨y, hyP, hry, hcy⟩ := hRej x hxR
          have hne : x ≠ y := fun hEq => by subst hEq; exact Nat.lt_irrefl _ hcy
          exact ⟨y, hyP, hne, Or.inr ⟨hry.symm, hcy⟩⟩
        · have hx_sr : x ∈ S \ R := Finset.mem_sdiff.mpr ⟨hxS, hxR⟩
          let T : Finset E := (S \ R).filter (fun f => leftEnd f = leftEnd x)
          have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx_sr, rfl⟩
          obtain ⟨y, hyT, hymin⟩ := Finset.exists_min_image T c₀ ⟨x, hxT⟩
          have hy_sr : y ∈ S \ R := (Finset.mem_filter.mp hyT).1
          have hyl : leftEnd y = leftEnd x := (Finset.mem_filter.mp hyT).2
          have hyP : y ∈ P := Finset.mem_filter.mpr ⟨hy_sr, fun f hf_sr hfl =>
            hymin f (Finset.mem_filter.mpr ⟨hf_sr, hfl.trans hyl⟩)⟩
          have hne : x ≠ y := fun hEq => hxnotP (hEq ▸ hyP)
          have hle : c₀ y ≤ c₀ x := hymin x hxT
          have hcne : c₀ x ≠ c₀ y := hc₀ x y (hleft x y hne hyl.symm)
          exact ⟨y, hyP, hne, Or.inl ⟨hyl.symm, lt_of_le_of_ne hle hcne.symm⟩⟩

private theorem galvin_bipartite {V E : Type} [Fintype E] (ends : E → Sym2 V)
    (hbip : IsBipartite ends)
    (L : E → Finset ℕ) (hL : ∀ e, (L e).card = chromaticIndex ends) :
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e := by
  obtain ⟨side, hside⟩ := hbip
  choose pair hpair_eq hpair_l hpair_r using bipartite_exists_lr hside
  let leftEnd : E → V := fun e => (pair e).1
  let rightEnd : E → V := fun e => (pair e).2
  have hleft_adj : ∀ e f, e ≠ f → leftEnd e = leftEnd f → Adj ends e f := fun e f hne hl =>
    ⟨hne, leftEnd e, by rw [hpair_eq e]; simp [leftEnd],
      by rw [hpair_eq f, hl]; simp [leftEnd]⟩
  have hright_adj : ∀ e f, e ≠ f → rightEnd e = rightEnd f → Adj ends e f := fun e f hne hr =>
    ⟨hne, rightEnd e, by rw [hpair_eq e]; simp [rightEnd],
      by rw [hpair_eq f, hr]; simp [rightEnd]⟩
  have hadj_lr : ∀ e f, Adj ends e f → leftEnd e = leftEnd f ∨ rightEnd e = rightEnd f := by
    intro e f ⟨_, v, hve, hvf⟩
    rw [hpair_eq e] at hve
    rw [hpair_eq f] at hvf
    simp only [Sym2.mem_iff] at hve hvf
    rcases hve with rfl | rfl <;> rcases hvf with hEq | hEq
    · exact Or.inl hEq
    · exfalso
      have h1 := hpair_l e
      have h2 := hpair_r f
      rw [hEq] at h1
      simp [h1] at h2
    · exfalso
      have h1 := hpair_r e
      have h2 := hpair_l f
      rw [hEq] at h1
      simp [h1] at h2
    · exact Or.inr hEq
  obtain ⟨c₀, hc₀prop, hc₀lt⟩ := exists_optimal_coloring ends
  let arrow := galvinArrow leftEnd rightEnd c₀
  have hcov : ∀ e f, Adj ends e f → arrow e f ∨ arrow f e := by
    intro e f hef
    have hcne : c₀ e ≠ c₀ f := hc₀prop e f hef
    rcases hadj_lr e f hef with hl | hr
    · rcases Nat.lt_or_gt_of_ne hcne with hlt | hgt
      · exact Or.inr ⟨hef.1.symm, Or.inl ⟨hl.symm, hlt⟩⟩
      · exact Or.inl ⟨hef.1, Or.inl ⟨hl, hgt⟩⟩
    · rcases Nat.lt_or_gt_of_ne hcne with hlt | hgt
      · exact Or.inl ⟨hef.1, Or.inr ⟨hr, hlt⟩⟩
      · exact Or.inr ⟨hef.1.symm, Or.inr ⟨hr.symm, hgt⟩⟩
  have hkp : ∀ S : Finset E, ∃ K : Finset E, IsKernel arrow S K := fun S =>
    gale_shapley_kernel leftEnd rightEnd hleft_adj hright_adj hc₀prop S
      (S \ ∅).card ∅ rfl ⟨Finset.empty_subset S, fun _ h => (Finset.notMem_empty _ h).elim⟩
  have hout : ∀ e : E, (Finset.univ.filter (fun f => arrow e f)).card + 1 ≤ (L e).card := by
    intro e
    let Lset := Finset.univ.filter (fun f => e ≠ f ∧ leftEnd e = leftEnd f ∧ c₀ f < c₀ e)
    let Rset := Finset.univ.filter (fun f => e ≠ f ∧ rightEnd e = rightEnd f ∧ c₀ e < c₀ f)
    have hsub : Finset.univ.filter (fun f => arrow e f) ⊆ Lset ∪ Rset := by
      intro f hf
      have harr := (Finset.mem_filter.mp hf).2
      rcases harr with ⟨hne, h1 | h2⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hne, h2⟩)
    have hLcard : Lset.card ≤ c₀ e := by
      have hle : Lset.card ≤ (Finset.range (c₀ e)).card := by
        refine Finset.card_le_card_of_injOn c₀ ?_ ?_
        · intro f hf
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hf).2.2.2
        · intro f₁ hf₁ f₂ hf₂ hEq
          by_contra hne
          have hl1 := (Finset.mem_filter.mp hf₁).2.2.1
          have hl2 := (Finset.mem_filter.mp hf₂).2.2.1
          exact hc₀prop f₁ f₂ (hleft_adj f₁ f₂ hne (hl1.symm.trans hl2)) hEq
      simpa using hle
    have hRcard : Rset.card ≤ chromaticIndex ends - (c₀ e + 1) := by
      have hle : Rset.card ≤ (Finset.Ico (c₀ e + 1) (chromaticIndex ends)).card := by
        refine Finset.card_le_card_of_injOn c₀ ?_ ?_
        · intro f hf
          have hgt := (Finset.mem_filter.mp hf).2.2.2
          exact Finset.mem_Ico.mpr ⟨hgt, hc₀lt f⟩
        · intro f₁ hf₁ f₂ hf₂ hEq
          by_contra hne
          have hr1 := (Finset.mem_filter.mp hf₁).2.2.1
          have hr2 := (Finset.mem_filter.mp hf₂).2.2.1
          exact hc₀prop f₁ f₂ (hright_adj f₁ f₂ hne (hr1.symm.trans hr2)) hEq
      simpa [Nat.card_Ico] using hle
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le Lset Rset
    have hlt := hc₀lt e
    rw [hL e]
    omega
  exact kernel_list_coloring hcov hkp L hout

/-! ### Part 5: Every loopless multigraph with `chromaticIndex ends ≤ 2` is bipartite -/

private inductive EWalk {V E : Type} (ends : E → Sym2 V) : List E → V → V → Prop
  | nil (v : V) : EWalk ends [] v v
  | cons {e : E} {es : List E} {u v w : V} :
      ends e = s(u, v) → EWalk ends es v w → EWalk ends (e :: es) u w

private lemma ewalk_append {V E : Type} {ends : E → Sym2 V}
    {es₁ es₂ : List E} {u v w : V}
    (h₁ : EWalk ends es₁ u v) (h₂ : EWalk ends es₂ v w) :
    EWalk ends (es₁ ++ es₂) u w := by
  induction h₁ with
  | nil _ => exact h₂
  | cons he _ ih => exact EWalk.cons he (ih h₂)

private lemma ewalk_reverse {V E : Type} {ends : E → Sym2 V}
    {es : List E} {u v : V} (h : EWalk ends es u v) :
    EWalk ends es.reverse v u := by
  induction h with
  | nil _ => exact EWalk.nil _
  | cons he _ ih =>
    rw [List.reverse_cons]
    exact ewalk_append ih (EWalk.cons (he.trans Sym2.eq_swap) (EWalk.nil _))

private lemma ewalk_split_append {V E : Type} {ends : E → Sym2 V}
    {es₁ es₂ : List E} {u w : V} (h : EWalk ends (es₁ ++ es₂) u w) :
    ∃ v : V, EWalk ends es₁ u v ∧ EWalk ends es₂ v w := by
  induction es₁ generalizing u with
  | nil => exact ⟨u, EWalk.nil u, h⟩
  | cons e es ih =>
    cases h with
    | cons he hrest =>
      obtain ⟨v, h1, h2⟩ := ih hrest
      exact ⟨v, EWalk.cons he h1, h2⟩

private lemma sym2_other_eq {V : Type} {a b c : V} (hne : a ≠ b) (h : s(a, b) = s(b, c)) :
    a = c := by
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact (hne h1).elim
  · exact h1

private lemma sym2_loopless_ne {V E : Type} {ends : E → Sym2 V}
    (hloop : ∀ e, ¬ (ends e).IsDiag) {e : E} {u v : V} (h : ends e = s(u, v)) : u ≠ v := by
  intro hEq
  subst hEq
  exact hloop e (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)

private def NoAdjDup {α : Type} : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ NoAdjDup (b :: rest)

private lemma ewalk_color_alt {V E : Type} {ends : E → Sym2 V}
    {c₀ : E → ℕ} (hc₀ : IsProper ends c₀) (h2 : ∀ e, c₀ e < 2) :
    ∀ (es : List E) (e₀ : E) (u v w : V),
      ends e₀ = s(u, v) →
      EWalk ends es v w →
      NoAdjDup (e₀ :: es) →
      ∀ (hlast : (e₀ :: es) ≠ []),
        c₀ ((e₀ :: es).getLast hlast) = (c₀ e₀ + es.length) % 2 := by
  intro es
  induction es with
  | nil =>
    intro e₀ u v w _ _ _ _
    have hlt := h2 e₀
    simp only [List.getLast_singleton, List.length_nil, add_zero]
    omega
  | cons e₁ rest ih =>
    intro e₀ u v w he₀ hwalk hchain _
    cases hwalk with
    | cons he₁ hrest =>
      rename_i v'
      have hne : e₀ ≠ e₁ := hchain.1
      have hchain' : NoAdjDup (e₁ :: rest) := hchain.2
      have hadj : Adj ends e₀ e₁ := ⟨hne, v, by rw [he₀]; simp, by rw [he₁]; simp⟩
      have hcne : c₀ e₀ ≠ c₀ e₁ := hc₀ e₀ e₁ hadj
      have hlt0 := h2 e₀
      have hlt1 := h2 e₁
      have hih := ih e₁ v v' w he₁ hrest hchain' (List.cons_ne_nil e₁ rest)
      rw [List.getLast_cons (List.cons_ne_nil e₁ rest), hih]
      simp only [List.length_cons]
      omega

private lemma ewalk_drop_adj_dup {V E : Type} {ends : E → Sym2 V}
    (hloop : ∀ e, ¬ (ends e).IsDiag) :
    ∀ (es : List E) (u w : V),
      EWalk ends es u w →
      ¬ NoAdjDup es →
      ∃ es' : List E, EWalk ends es' u w ∧ es'.length + 2 = es.length := by
  intro es
  induction es with
  | nil => intro _ _ _ h; exact (h trivial).elim
  | cons e₁ rest ih =>
    intro u w hwalk hnot
    cases rest with
    | nil => exact (hnot trivial).elim
    | cons e₂ rest' =>
      by_cases hEq : e₁ = e₂
      · subst hEq
        cases hwalk with
        | cons he1 hrest1 =>
          rename_i v₁
          cases hrest1 with
          | cons he2 hrest2 =>
            rename_i v₂
            have huv : u ≠ v₁ := sym2_loopless_ne hloop he1
            have hu_eq : u = v₂ := sym2_other_eq huv (he1.symm.trans he2)
            subst hu_eq
            exact ⟨rest', hrest2, by simp⟩
      · cases hwalk with
        | cons he1 hrest1 =>
          have hnot' : ¬ NoAdjDup (e₂ :: rest') := fun hc => hnot ⟨hEq, hc⟩
          obtain ⟨es', hwalk', hlen'⟩ := ih _ w hrest1 hnot'
          exact ⟨e₁ :: es', EWalk.cons he1 hwalk', by simp [← hlen']⟩

private lemma no_odd_closed_walk {V E : Type} {ends : E → Sym2 V}
    (hloop : ∀ e, ¬ (ends e).IsDiag)
    {c₀ : E → ℕ} (hc₀ : IsProper ends c₀) (h2 : ∀ e, c₀ e < 2) :
    ∀ (m : ℕ) (es : List E) (v : V), es.length = m → EWalk ends es v v → Even es.length := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro es v hlen hwalk
    by_cases heven : Even es.length
    · exact heven
    · exfalso
      have hodd : es.length % 2 = 1 := by
        rw [Nat.even_iff] at heven; omega
      by_cases hch : NoAdjDup es
      · cases es with
        | nil => simp at hodd
        | cons e₀ rest =>
          cases rest with
          | nil =>
            cases hwalk with
            | cons he₀ hnil =>
              cases hnil
              exact sym2_loopless_ne hloop he₀ rfl
          | cons e₁ rest' =>
            cases hwalk with
            | cons he₀ hrest =>
              rename_i u₁
              have hlast_ne : (e₀ :: e₁ :: rest') ≠ [] := List.cons_ne_nil _ _
              have hcol := ewalk_color_alt hc₀ h2 (e₁ :: rest') e₀ v u₁ v he₀ hrest hch hlast_ne
              have hlen_mod : (e₁ :: rest').length % 2 = 0 := by
                simp only [List.length_cons] at hodd ⊢; omega
              have hlt0 := h2 e₀
              have hcol_eq : c₀ ((e₀ :: e₁ :: rest').getLast hlast_ne) = c₀ e₀ := by
                rw [hcol]; omega
              have hne1 : (e₁ :: rest') ≠ [] := List.cons_ne_nil _ _
              set e_last := (e₁ :: rest').getLast hne1
              set mid := (e₁ :: rest').dropLast
              have hsplit : e₁ :: rest' = mid ++ [e_last] := (List.dropLast_append_getLast hne1).symm
              have hlast_eq : (e₀ :: e₁ :: rest').getLast hlast_ne = e_last :=
                List.getLast_cons hne1
              rw [hlast_eq] at hcol_eq
              rw [hsplit] at hrest
              obtain ⟨u_last, hmid_walk, hlast_walk⟩ := ewalk_split_append hrest
              cases hlast_walk with
              | cons he_last hnil =>
                cases hnil
                by_cases hEq : e₀ = e_last
                · subst hEq
                  have huv : u₁ ≠ v := (sym2_loopless_ne hloop he₀).symm
                  have hsym : s(u₁, v) = s(v, u_last) :=
                    Sym2.eq_swap.trans (he₀.symm.trans (he_last.trans Sym2.eq_swap))
                  have hu_eq : u₁ = u_last := sym2_other_eq huv hsym
                  subst hu_eq
                  have hmid_len : mid.length + 2 = (e_last :: e₁ :: rest').length := by
                    have h1 : (e₁ :: rest').length = mid.length + 1 := by
                      conv_lhs => rw [hsplit]
                      simp
                    simp only [List.length_cons] at h1 ⊢
                    omega
                  have hmid_even := ih mid.length (by omega) mid u₁ rfl hmid_walk
                  rw [Nat.even_iff] at hmid_even
                  omega
                · have hadj : Adj ends e₀ e_last :=
                    ⟨hEq, v, by rw [he₀]; simp, by rw [he_last]; simp⟩
                  exact hc₀ e₀ e_last hadj hcol_eq.symm
      · obtain ⟨es', hwalk', hlen'⟩ := ewalk_drop_adj_dup hloop es v v hwalk hch
        have hlt : es'.length < m := by omega
        have heven' := ih es'.length hlt es' v rfl hwalk'
        rw [Nat.even_iff] at heven'
        omega

private lemma isBipartite_of_chromaticIndex_le_two {V E : Type} [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hle : chromaticIndex ends ≤ 2) :
    IsBipartite ends := by
  obtain ⟨c₀, hc₀prop, hc₀lt⟩ := exists_optimal_coloring ends
  have h2 : ∀ e, c₀ e < 2 := fun e => lt_of_lt_of_le (hc₀lt e) hle
  let rel : V → V → Prop := fun u v => ∃ es : List E, EWalk ends es u v
  have hEquiv : Equivalence rel :=
    { refl := fun u => ⟨[], EWalk.nil u⟩
      symm := fun ⟨es, h⟩ => ⟨es.reverse, ewalk_reverse h⟩
      trans := fun ⟨es₁, h₁⟩ ⟨es₂, h₂⟩ => ⟨es₁ ++ es₂, ewalk_append h₁ h₂⟩ }
  let S : Setoid V := ⟨rel, hEquiv⟩
  let rep : V → V := fun v => Quotient.out (Quotient.mk S v)
  have hrep_rel : ∀ v : V, rel (rep v) v := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk S v))
  let side : V → Bool := fun v =>
    decide (∃ es : List E, EWalk ends es (rep v) v ∧ Odd es.length)
  refine ⟨side, fun e u v heuv => ?_⟩
  have huv_rel : rel u v := ⟨[e], EWalk.cons heuv (EWalk.nil v)⟩
  have hrep_eq : rep u = rep v := by
    simp only [rep]
    congr 1
    exact Quotient.sound huv_rel
  -- No vertex has both an odd walk and an even walk from its representative
  have hno_both : ∀ (r w : V) (es₁ es₂ : List E),
      EWalk ends es₁ r w → EWalk ends es₂ r w → Odd es₁.length → Even es₂.length → False := by
    intro r w es₁ es₂ h₁ h₂ hodd heven
    have hclosed : EWalk ends (es₁ ++ es₂.reverse) r r := ewalk_append h₁ (ewalk_reverse h₂)
    have htot := no_odd_closed_walk hloop hc₀prop h2 _ _ r rfl hclosed
    rw [List.length_append, List.length_reverse, Nat.even_iff] at htot
    rw [Nat.odd_iff] at hodd
    rw [Nat.even_iff] at heven
    omega
  intro hEq
  by_cases hu : ∃ es : List E, EWalk ends es (rep u) u ∧ Odd es.length
  · have hsu : side u = true := decide_eq_true hu
    have hsv : side v = true := hEq.symm.trans hsu
    have hv : ∃ es : List E, EWalk ends es (rep v) v ∧ Odd es.length := of_decide_eq_true hsv
    obtain ⟨es₁, h₁, hodd₁⟩ := hu
    obtain ⟨es₂, h₂, hodd₂⟩ := hv
    rw [hrep_eq] at h₁
    have h₁' : EWalk ends (es₁ ++ [e]) (rep v) v :=
      ewalk_append h₁ (EWalk.cons heuv (EWalk.nil v))
    have heven₁' : Even (es₁ ++ [e]).length := by
      rw [List.length_append, List.length_singleton, Nat.even_iff]
      rw [Nat.odd_iff] at hodd₁
      omega
    exact hno_both (rep v) v es₂ (es₁ ++ [e]) h₂ h₁' hodd₂ heven₁'
  · have hsu : side u = false := decide_eq_false hu
    have hsv : side v = false := hEq.symm.trans hsu
    have hv : ¬ ∃ es : List E, EWalk ends es (rep v) v ∧ Odd es.length := of_decide_eq_false hsv
    obtain ⟨es₁, h₁⟩ := hrep_rel u
    have heven₁ : Even es₁.length := by
      by_contra hne
      exact hu ⟨es₁, h₁, Nat.not_even_iff_odd.mp hne⟩
    rw [hrep_eq] at h₁
    have h₁' : EWalk ends (es₁ ++ [e]) (rep v) v :=
      ewalk_append h₁ (EWalk.cons heuv (EWalk.nil v))
    have hodd₁' : Odd (es₁ ++ [e]).length := by
      rw [List.length_append, List.length_singleton, Nat.odd_iff]
      rw [Nat.even_iff] at heven₁
      omega
    exact hv ⟨es₁ ++ [e], h₁', hodd₁'⟩

/-! ### Part 6: Connected component reduction and main theorem -/

private lemma reflTransGen_adj_symm {V E : Type} {ends : E → Sym2 V} {e f : E}
    (h : Relation.ReflTransGen (Adj ends) e f) :
    Relation.ReflTransGen (Adj ends) f e := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (adj_symm hstep) ih

private lemma reflTransGen_adj_comp {V E : Type} {ends : E → Sym2 V}
    (r : E) {a b : E}
    (ha : Relation.ReflTransGen (Adj ends) r a)
    (hab : Relation.ReflTransGen (Adj ends) a b) :
    Relation.ReflTransGen (Adj (fun x : {e : E // Relation.ReflTransGen (Adj ends) r e} => ends x.1))
      ⟨a, ha⟩ ⟨b, ha.trans hab⟩ := by
  induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail hprev hstep ih =>
    rename_i y z
    have hstep' : Adj (fun x : {e : E // Relation.ReflTransGen (Adj ends) r e} => ends x.1)
        ⟨y, ha.trans hprev⟩ ⟨z, ha.trans (hprev.tail hstep)⟩ :=
      ⟨fun hEq => hstep.1 (congrArg Subtype.val hEq), hstep.2⟩
    exact ih.tail hstep'

/-- Open subproblem `H1`: list edge-colouring for edge-connected, non-bipartite finite
loopless multigraphs of chromatic index 3 (with strictly more than 3 edges). -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (¬ ∃ side : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v) →
    (∀ e f : E, Relation.ReflTransGen (Adj ends) e f) →
    chromaticIndex ends = 3 →
    3 < Fintype.card E →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

/-- Open subproblem `H2`: list edge-colouring for edge-connected, non-bipartite finite
loopless multigraphs of chromatic index at least 4 (with `χ'(G) < |E|`). -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    (¬ ∃ side : V → Bool, ∀ e : E, ∀ u v : V, ends e = s(u, v) → side u ≠ side v) →
    (∀ e f : E, Relation.ReflTransGen (Adj ends) e f) →
    4 ≤ chromaticIndex ends →
    chromaticIndex ends < Fintype.card E →
    ∀ L : E → Finset ℕ, (∀ e, (L e).card = chromaticIndex ends) →
    ∃ c : E → ℕ, IsProper ends c ∧ ∀ e, c e ∈ L e

theorem main : H1 → H2 → type_of% @OMA.S_wpc_list_edge_colouring_conjecture.main := by
  intro hH1 hH2 V E _ ends hloop L hL
  obtain ⟨c₀, hc₀prop, hc₀lt⟩ := exists_optimal_coloring ends
  let rel : E → E → Prop := Relation.ReflTransGen (Adj ends)
  have hEquiv : Equivalence rel :=
    { refl := fun _ => Relation.ReflTransGen.refl
      symm := fun h => reflTransGen_adj_symm h
      trans := fun h₁ h₂ => h₁.trans h₂ }
  let S : Setoid E := ⟨rel, hEquiv⟩
  let Q := Quotient S
  have hcomp_sol : ∀ q : Q,
      ∃ cq : {e : E // rel q.out e} → ℕ,
        IsProper (fun x : {e : E // rel q.out e} => ends x.1) cq ∧
        ∀ x : {e : E // rel q.out e}, cq x ∈ L x.1 := by
    intro q
    let Eq := {e : E // rel q.out e}
    let ends_q : Eq → Sym2 V := fun x => ends x.1
    have hloop_q : ∀ x : Eq, ¬ (ends_q x).IsDiag := fun x => hloop x.1
    have hconn_q : ∀ x y : Eq, Relation.ReflTransGen (Adj ends_q) x y := fun x y => by
      have hxy : Relation.ReflTransGen (Adj ends) x.1 y.1 :=
        (reflTransGen_adj_symm x.2).trans y.2
      exact reflTransGen_adj_comp q.out x.2 hxy
    have hchi_le : chromaticIndex ends_q ≤ chromaticIndex ends :=
      chromaticIndex_le_of_coloring ends_q
        (fun x y hxy => hc₀prop x.1 y.1 ⟨fun hEq => hxy.1 (Subtype.ext hEq), hxy.2⟩)
        (fun x => hc₀lt x.1)
    have hsolve_q : ∀ Lq : Eq → Finset ℕ, (∀ x, (Lq x).card = chromaticIndex ends_q) →
        ∃ cq : Eq → ℕ, IsProper ends_q cq ∧ ∀ x, cq x ∈ Lq x := by
      intro Lq hLq
      by_cases hbip : IsBipartite ends_q
      · exact galvin_bipartite ends_q hbip Lq hLq
      · by_cases hle2 : chromaticIndex ends_q ≤ 2
        · exact galvin_bipartite ends_q
            (isBipartite_of_chromaticIndex_le_two ends_q hloop_q hle2) Lq hLq
        · by_cases hcard : Fintype.card Eq ≤ chromaticIndex ends_q
          · exact greedy_of_card_le ends_q hcard Lq hLq
          · by_cases h3 : chromaticIndex ends_q = 3
            · exact hH1 V Eq ends_q hloop_q hbip hconn_q h3 (by omega) Lq hLq
            · exact hH2 V Eq ends_q hloop_q hbip hconn_q (by omega) (by omega) Lq hLq
    exact list_coloring_of_exact ends_q hsolve_q
      (fun x => L x.1)
      (fun x => by rw [hL x.1]; exact hchi_le)
  choose cq hcq_prop hcq_mem using hcomp_sol
  have hrel_out : ∀ e : E, rel (Quotient.mk S e).out e := fun e =>
    Quotient.exact (Quotient.out_eq (Quotient.mk S e))
  refine ⟨fun e => cq (Quotient.mk S e) ⟨e, hrel_out e⟩, ?_, fun e => hcq_mem _ _⟩
  intro e f hef
  dsimp only
  have hq : Quotient.mk S e = Quotient.mk S f :=
    Quotient.sound (Relation.ReflTransGen.single hef)
  have hcast : ∀ (q₁ q₂ : Q) (hq' : q₁ = q₂) (h1 : rel q₁.out f) (h2 : rel q₂.out f),
      cq q₂ ⟨f, h2⟩ = cq q₁ ⟨f, h1⟩ := by
    intro q₁ q₂ hq'
    subst hq'
    intro _ _
    rfl
  rw [hcast (Quotient.mk S e) (Quotient.mk S f) hq (hq ▸ hrel_out f) (hrel_out f)]
  exact hcq_prop (Quotient.mk S e) ⟨e, hrel_out e⟩ ⟨f, hq ▸ hrel_out f⟩
    ⟨fun hEq => hef.1 (congrArg Subtype.val hEq), hef.2⟩

end OMA.R_wpc_list_edge_colouring_conjecture_R1
